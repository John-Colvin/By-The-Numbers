/-
How large can a binary B₃ code be?

Choose n-bit strings so that any three, repetitions allowed, can be uniquely recovered from the number of 1s in each bit position.

For sufficiently large n, fewer than 2^(0.49n) strings.

---

For n ≥ 2, a nonempty binary B₃ code C satisfies
log₂ |C| ≤ 0.4897n + 10 + 5 log₂(n + 1).

For the multiset convention and earlier asymptotic rate bounds, see
D'yachkov, §5.1, and Fan, Gu, Hachimori and Miao, Lemma 3.4.
https://arxiv.org/pdf/1401.7505#page=42
https://arxiv.org/pdf/1905.10180#page=8

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

namespace BinaryThree

/-- A binary word of length `N`. -/
abbrev Word (N : ℕ) := Fin N → Bool

/-- Equal sums of three words agree up to permutation. -/
def IsB3 {N : ℕ} (C : Finset (Word N)) : Prop :=
  ∀ f g : Fin 3 → Word N,
    (∀ t, f t ∈ C) →
    (∀ t, g t ∈ C) →
    (∀ j : Fin N, ∑ t : Fin 3, (f t j).toNat = ∑ t : Fin 3, (g t j).toNat) →
    ∃ σ : Equiv.Perm (Fin 3), ∀ t, g t = f (σ t)

def ThreeSumBound : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ C : Finset (Word n), IsB3 C →
    (C.card : ℝ) < (2 : ℝ) ^ ((49 / 100 : ℝ) * n)

def FiniteBound : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ C : Finset (Word n), C.Nonempty → IsB3 C →
    Real.logb 2 (C.card : ℝ) ≤ (4897 / 10000 : ℝ) * n + 10 + 5 * Real.logb 2 ((n : ℝ) + 1)

end BinaryThree

/-! ## Proofs -/

set_option maxHeartbeats 2000000

namespace BinaryThree

open Finset

set_option autoImplicit false

/-- A quadruple `(x₁, x₂, y, z)`, indexed by `Fin 4` in that order. -/
abbrev Quad (N : ℕ) := Fin 4 → Word N

lemma bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> simp

/-- Coordinate difference `x₁ + x₂ - y - z`. -/
def coordDiff {N : ℕ} (q : Quad N) (j : Fin N) : ℤ :=
  (q 0 j).toNat + (q 1 j).toNat - (q 2 j).toNat - (q 3 j).toNat

lemma coordDiff_natAbs_lt_three {N : ℕ} (q : Quad N) (j : Fin N) :
    (coordDiff q j).natAbs < 3 := by
  have h0 := bool_toNat_le_one (q 0 j)
  have h1 := bool_toNat_le_one (q 1 j)
  have h2 := bool_toNat_le_one (q 2 j)
  have h3 := bool_toNat_le_one (q 3 j)
  unfold coordDiff
  omega

/-- Absolute coordinate difference, as an element of `{0, 1, 2}`. -/
def absCoord {N : ℕ} (q : Quad N) (j : Fin N) : Fin 3 :=
  ⟨(coordDiff q j).natAbs, coordDiff_natAbs_lt_three q j⟩

def absPattern {N : ℕ} (q : Quad N) : Fin N → Fin 3 := fun j => absCoord q j

/-- The four words lie in `C`. -/
def memCode {N : ℕ} (C : Finset (Word N)) (q : Quad N) : Prop :=
  ∀ i : Fin 4, q i ∈ C

/-- `{x₁, x₂}` is disjoint from `{y, z}`. -/
def nondeg {N : ℕ} (q : Quad N) : Prop :=
  q 0 ≠ q 2 ∧ q 0 ≠ q 3 ∧ q 1 ≠ q 2 ∧ q 1 ≠ q 3

lemma sum_three_toNat {N : ℕ} (a b c : Word N) (j : Fin N) :
    ∑ t : Fin 3, (![a, b, c] t j).toNat = (a j).toNat + (b j).toNat + (c j).toNat := by
  simp [Fin.sum_univ_three]

/-- Equal three-word coordinate sums are a permutation, by `IsB3`. -/
lemma isB3_of_sum {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    {a b c a' b' c' : Word N}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (ha' : a' ∈ C) (hb' : b' ∈ C) (hc' : c' ∈ C)
    (hsum : ∀ j, (a j).toNat + (b j).toNat + (c j).toNat =
      (a' j).toNat + (b' j).toNat + (c' j).toNat) :
    ∃ σ : Equiv.Perm (Fin 3),
      a' = (![a, b, c] (σ 0)) ∧ b' = (![a, b, c] (σ 1)) ∧ c' = (![a, b, c] (σ 2)) := by
  let f : Fin 3 → Word N := ![a, b, c]
  let g : Fin 3 → Word N := ![a', b', c']
  have hf : ∀ t, f t ∈ C := by
    intro t; fin_cases t <;> simpa [f]
  have hg : ∀ t, g t ∈ C := by
    intro t; fin_cases t <;> simpa [g]
  have hcoord : ∀ j, ∑ t : Fin 3, (f t j).toNat = ∑ t : Fin 3, (g t j).toNat := by
    intro j
    exact (sum_three_toNat a b c j).trans ((hsum j).trans (sum_three_toNat a' b' c' j).symm)
  obtain ⟨σ, hσ⟩ := hC f g hf hg hcoord
  refine ⟨σ, ?_, ?_, ?_⟩
  · simpa [f, g] using hσ 0
  · simpa [f, g] using hσ 1
  · simpa [f, g] using hσ 2

/-- Lemma 2 for the anchor `z`: equal pair-sums force the same `y` and the same
unordered pair `{x₁, x₂}`. -/
lemma pair_sum_unique {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    {x1 x2 y x1' x2' y' : Word N}
    (hx1 : x1 ∈ C) (hx2 : x2 ∈ C) (hy : y ∈ C)
    (hx1' : x1' ∈ C) (hx2' : x2' ∈ C) (hy' : y' ∈ C)
    (hyn : y ≠ x1) (hyn2 : y ≠ x2) (hyn' : y' ≠ x1') (hyn2' : y' ≠ x2')
    (hv : ∀ j, ((x1 j).toNat : ℤ) + (x2 j).toNat - (y j).toNat =
      ((x1' j).toNat : ℤ) + (x2' j).toNat - (y' j).toNat) :
    y = y' ∧ ((x1 = x1' ∧ x2 = x2') ∨ (x1 = x2' ∧ x2 = x1')) := by
  have hnat : ∀ j, (x1 j).toNat + (x2 j).toNat + (y' j).toNat =
      (x1' j).toNat + (x2' j).toNat + (y j).toNat := by
    intro j
    have hvj := hv j
    have hcast : ((x1 j).toNat + (x2 j).toNat + (y' j).toNat : ℤ) =
        ((x1' j).toNat + (x2' j).toNat + (y j).toNat : ℤ) := by
      linarith
    exact Nat.cast_inj.mp hcast
  obtain ⟨σ, h0, h1, h2⟩ := isB3_of_sum hC hx1 hx2 hy' hx1' hx2' hy hnat
  -- `y = f (σ 2)` with `f = (x1, x2, y')`.
  have hyeq : y = ![x1, x2, y'] (σ 2) := by simpa using h2
  have hlt2 : (σ 2).1 < 3 := (σ 2).2
  interval_cases h2v : (σ 2).1
  · have hσ2 : σ 2 = 0 := Fin.ext (by simpa using h2v)
    have : y = x1 := by simpa [hσ2] using hyeq
    exact absurd this hyn
  · have hσ2 : σ 2 = 1 := Fin.ext (by simpa using h2v)
    have : y = x2 := by simpa [hσ2] using hyeq
    exact absurd this hyn2
  · have hσ2 : σ 2 = 2 := Fin.ext (by simpa using h2v)
    have hyy : y = y' := by simpa [hσ2] using hyeq
    subst hyy
    have hσ0ne : σ 0 ≠ 2 := by
      intro h02
      exact absurd (σ.injective (h02.trans hσ2.symm)) (by decide : (0 : Fin 3) ≠ 2)
    have hσ1ne : σ 1 ≠ 2 := by
      intro h12
      exact absurd (σ.injective (h12.trans hσ2.symm)) (by decide : (1 : Fin 3) ≠ 2)
    have hlt0 : (σ 0).1 < 3 := (σ 0).2
    interval_cases h0v : (σ 0).1
    · have hσ0 : σ 0 = 0 := Fin.ext (by simpa using h0v)
      have hσ1 : σ 1 = 1 := by
        have hlt1 : (σ 1).1 < 3 := (σ 1).2
        interval_cases h1v : (σ 1).1
        · exact absurd (σ.injective ((Fin.ext (by simpa using h1v)).trans hσ0.symm))
            (by decide : (1 : Fin 3) ≠ 0)
        · exact Fin.ext (by simpa using h1v)
        · exact absurd (Fin.ext (by simpa using h1v)) hσ1ne
      have hx1' : x1' = x1 := by simpa [hσ0] using h0
      have hx2' : x2' = x2 := by simpa [hσ1] using h1
      exact ⟨rfl, Or.inl ⟨hx1'.symm, hx2'.symm⟩⟩
    · have hσ0 : σ 0 = 1 := Fin.ext (by simpa using h0v)
      have hσ1 : σ 1 = 0 := by
        have hlt1 : (σ 1).1 < 3 := (σ 1).2
        interval_cases h1v : (σ 1).1
        · exact Fin.ext (by simpa using h1v)
        · exact absurd (σ.injective ((Fin.ext (by simpa using h1v)).trans hσ0.symm))
            (by decide : (1 : Fin 3) ≠ 0)
        · exact absurd (Fin.ext (by simpa using h1v)) hσ1ne
      have hx1' : x1' = x2 := by simpa [hσ0] using h0
      have hx2' : x2' = x1 := by simpa [hσ1] using h1
      exact ⟨rfl, Or.inr ⟨hx2'.symm, hx1'.symm⟩⟩
    · exact absurd (Fin.ext (by simpa using h0v)) hσ0ne

/-- Swap `x₁` with `x₂`. -/
def swapX {N : ℕ} (q : Quad N) : Quad N :=
  fun i => if i = 0 then q 1 else if i = 1 then q 0 else q i

/-- Swapping `x₁` and `x₂` does not change the coordinate difference. -/
lemma coordDiff_swap {N : ℕ} (q : Quad N) (j : Fin N) : coordDiff (swapX q) j = coordDiff q j := by
  unfold coordDiff swapX
  simp
  ring

open Classical in
/-- On nondegenerate code quadruples the map to `(z, D)` is at most two-to-one. -/
lemma card_anchorZ_fiber_le_two {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    (z : Word N) (d : Fin N → ℤ) :
    ((Finset.univ : Finset (Quad N)).filter fun q =>
      memCode C q ∧ nondeg q ∧ q 3 = z ∧ ∀ j, coordDiff q j = d j).card ≤ 2 := by
  classical
  set S := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 3 = z ∧ ∀ j, coordDiff q j = d j
  by_cases hS : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hS
    rcases (mem_filter.mp hq0).2 with ⟨hcode0, hnd0, hz0, hd0⟩
    rcases hnd0 with ⟨h02, _, h12, _⟩
    have hsub : S ⊆ insert q0 {swapX q0} := by
      intro q hq
      rcases (mem_filter.mp hq).2 with ⟨hcode, hnd, hz, hd⟩
      rcases hnd with ⟨g02, _, g12, _⟩
      have hpair := pair_sum_unique hC
        (hcode0 0) (hcode0 1) (hcode0 2) (hcode 0) (hcode 1) (hcode 2)
        (Ne.symm h02) (Ne.symm h12) (Ne.symm g02) (Ne.symm g12)
        (fun j => by
          have hzj : ((q 3 j).toNat : ℤ) = (q0 3 j).toNat := by
            rw [congrFun (hz.trans hz0.symm) j]
          unfold coordDiff at hd0 hd
          linarith [hd0 j, hd j, hzj])
      rcases hpair with ⟨hy, hor⟩
      rcases hor with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · refine mem_insert.mpr (Or.inl ?_)
        ext i j
        fin_cases i
        · exact congrFun hx1.symm j
        · exact congrFun hx2.symm j
        · exact congrFun hy.symm j
        · exact congrFun (hz.trans hz0.symm) j
      · refine mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))
        ext i j
        fin_cases i
        · simp [swapX]; exact congrFun hx2.symm j
        · simp [swapX]; exact congrFun hx1.symm j
        · simp [swapX]; exact congrFun hy.symm j
        · simp [swapX]; exact congrFun (hz.trans hz0.symm) j
    have hcard : S.card ≤ 2 := by
      have hle : S.card ≤ (insert q0 ({swapX q0} : Finset (Quad N))).card :=
        card_le_card hsub
      have hinsert := card_insert_le q0 ({swapX q0} : Finset (Quad N))
      have hsing : ({swapX q0} : Finset (Quad N)).card ≤ 1 := by simp
      omega
    exact hcard
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end BinaryThree

namespace BinaryThree

open Finset

set_option autoImplicit false

variable {N : ℕ}

/-- Absolute pattern of a pair of binary words. -/
def pairAbs (x z : Word N) : Fin N → Fin 3 :=
  fun j => ⟨((x j).toNat - (z j).toNat : ℤ).natAbs, by
    have hx := bool_toNat_le_one (x j)
    have hz := bool_toNat_le_one (z j)
    omega⟩

/-- Pair kernel sum `S = ∑_{x,z ∈ C} K(|x - z|)`. -/
def pairEnergy (C : Finset (Word N)) (K : (Fin N → Fin 3) → ℝ) : ℝ :=
  ∑ x ∈ C, ∑ z ∈ C, K (pairAbs x z)

/-- Quadruple kernel sum. -/
def quadEnergy (C : Finset (Word N)) (K : (Fin N → Fin 3) → ℝ) : ℝ :=
  ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C, K (absPattern ![x1, x2, y, z])

/-- Nondegenerate part of the quadruple sum. -/
def quadEnergyNd (C : Finset (Word N)) (K : (Fin N → Fin 3) → ℝ) : ℝ :=
  ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
    if x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z then K (absPattern ![x1, x2, y, z]) else 0

lemma quadEnergy_eq_add (C : Finset (Word N)) (K : (Fin N → Fin 3) → ℝ) :
    quadEnergy C K =
      quadEnergyNd C K +
        ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
          if ¬ (x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z) then K (absPattern ![x1, x2, y, z]) else 0 := by
  classical
  unfold quadEnergy quadEnergyNd
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ =>
    sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases h : x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z
  · simp [h]
  · simp [h]

/-- Degenerate quadruples are covered by the four equalities `x₁=y`, `x₁=z`, `x₂=y`, `x₂=z`. -/
lemma degenerate_indicator_le (x1 x2 y z : Word N) :
    (if ¬ (x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z) then (1 : ℝ) else 0) ≤
      (if x1 = y then 1 else 0) + (if x1 = z then 1 else 0) +
        (if x2 = y then 1 else 0) + (if x2 = z then 1 else 0) := by
  split_ifs <;> first | (norm_num; done) | (exfalso; tauto)

lemma absPattern_of_x1_eq_y (x1 x2 z : Word N) :
    absPattern ![x1, x2, x1, z] = pairAbs x2 z := by
  funext j
  apply Fin.ext
  unfold absPattern absCoord pairAbs coordDiff
  simp

private lemma sum_ite_eq_self {α : Type*} [DecidableEq α] (C : Finset α) {a : α} (ha : a ∈ C)
    (v : ℝ) : ∑ b ∈ C, (if a = b then v else 0) = v := by
  rw [sum_ite_eq C a (fun _ => v)]
  simp [ha]

/-- **Degenerate bound.** `E^{deg} ≤ 4 M S` when `K` is nonnegative. -/
theorem quadEnergy_degenerate_le (C : Finset (Word N)) (K : (Fin N → Fin 3) → ℝ)
    (hK : ∀ a, 0 ≤ K a) :
    quadEnergy C K ≤ quadEnergyNd C K + 4 * (C.card : ℝ) * pairEnergy C K := by
  classical
  rw [quadEnergy_eq_add]
  gcongr
  have hpt : ∀ x1 ∈ C, ∀ x2 ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      (if ¬ (x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z) then K (absPattern ![x1, x2, y, z]) else 0) ≤
        (if x1 = y then K (absPattern ![x1, x2, y, z]) else 0) +
        (if x1 = z then K (absPattern ![x1, x2, y, z]) else 0) +
        (if x2 = y then K (absPattern ![x1, x2, y, z]) else 0) +
        (if x2 = z then K (absPattern ![x1, x2, y, z]) else 0) := by
    intro x1 _ x2 _ y _ z _
    have hK0 : 0 ≤ K (absPattern ![x1, x2, y, z]) := hK _
    have hind := degenerate_indicator_le (x1 := x1) (x2 := x2) (y := y) (z := z)
    have hmul := mul_le_mul_of_nonneg_left hind hK0
    simpa [mul_add, mul_ite, mul_zero, mul_one] using hmul
  refine (sum_le_sum fun x1 hx1 => sum_le_sum fun x2 hx2 =>
    sum_le_sum fun y hy => sum_le_sum fun z hz => hpt x1 hx1 x2 hx2 y hy z hz).trans ?_
  simp_rw [sum_add_distrib]
  have e1 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
      (if x1 = y then K (absPattern ![x1, x2, y, z]) else 0) =
      (C.card : ℝ) * pairEnergy C K := by
    have h1 : ∀ x1 ∈ C, ∀ x2 ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        (if x1 = y then K (absPattern ![x1, x2, y, z]) else 0) =
        (if x1 = y then K (pairAbs x2 z) else 0) := by
      intro x1 _ x2 _ y _ z _
      split_ifs with h
      · subst h; rw [absPattern_of_x1_eq_y]
      · rfl
    have h2 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x1 = y then K (absPattern ![x1, x2, y, z]) else 0) =
        ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C, (if x1 = y then K (pairAbs x2 z) else 0) :=
      sum_congr rfl fun x1 hx1 => sum_congr rfl fun x2 hx2 =>
        sum_congr rfl fun y hy => sum_congr rfl fun z hz => h1 x1 hx1 x2 hx2 y hy z hz
    rw [h2]
    have h3 : ∀ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x1 = y then K (pairAbs x2 z) else 0) = pairEnergy C K := by
      intro x1 hx1
      unfold pairEnergy
      refine sum_congr rfl fun x2 _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_ite_eq_self C hx1 _
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  have e2 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
      (if x1 = z then K (absPattern ![x1, x2, y, z]) else 0) =
      (C.card : ℝ) * pairEnergy C K := by
    have h1 : ∀ x1 ∈ C, ∀ x2 ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        (if x1 = z then K (absPattern ![x1, x2, y, z]) else 0) =
        (if x1 = z then K (pairAbs x2 y) else 0) := by
      intro x1 _ x2 _ y _ z _
      split_ifs with h
      · subst h
        congr 1; funext j; apply Fin.ext
        unfold absPattern absCoord pairAbs coordDiff; simp; congr 1; ring
      · rfl
    have h2 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x1 = z then K (absPattern ![x1, x2, y, z]) else 0) =
        ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C, (if x1 = z then K (pairAbs x2 y) else 0) :=
      sum_congr rfl fun x1 hx1 => sum_congr rfl fun x2 hx2 =>
        sum_congr rfl fun y hy => sum_congr rfl fun z hz => h1 x1 hx1 x2 hx2 y hy z hz
    rw [h2]
    have h3 : ∀ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x1 = z then K (pairAbs x2 y) else 0) = pairEnergy C K := by
      intro x1 hx1
      unfold pairEnergy
      refine sum_congr rfl fun x2 _ => sum_congr rfl fun y _ => sum_ite_eq_self C hx1 _
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  have e3 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
      (if x2 = y then K (absPattern ![x1, x2, y, z]) else 0) =
      (C.card : ℝ) * pairEnergy C K := by
    have h1 : ∀ x1 ∈ C, ∀ x2 ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        (if x2 = y then K (absPattern ![x1, x2, y, z]) else 0) =
        (if x2 = y then K (pairAbs x1 z) else 0) := by
      intro x1 _ x2 _ y _ z _
      split_ifs with h
      · subst h
        congr 1; funext j; apply Fin.ext
        unfold absPattern absCoord pairAbs coordDiff; simp
      · rfl
    have h2 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x2 = y then K (absPattern ![x1, x2, y, z]) else 0) =
        ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C, (if x2 = y then K (pairAbs x1 z) else 0) :=
      sum_congr rfl fun x1 hx1 => sum_congr rfl fun x2 hx2 =>
        sum_congr rfl fun y hy => sum_congr rfl fun z hz => h1 x1 hx1 x2 hx2 y hy z hz
    rw [h2, sum_comm]
    have h3 : ∀ x2 ∈ C, ∑ x1 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x2 = y then K (pairAbs x1 z) else 0) = pairEnergy C K := by
      intro x2 hx2
      unfold pairEnergy
      refine sum_congr rfl fun x1 _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_ite_eq_self C hx2 _
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  have e4 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
      (if x2 = z then K (absPattern ![x1, x2, y, z]) else 0) =
      (C.card : ℝ) * pairEnergy C K := by
    have h1 : ∀ x1 ∈ C, ∀ x2 ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        (if x2 = z then K (absPattern ![x1, x2, y, z]) else 0) =
        (if x2 = z then K (pairAbs x1 y) else 0) := by
      intro x1 _ x2 _ y _ z _
      split_ifs with h
      · subst h
        congr 1; funext j; apply Fin.ext
        unfold absPattern absCoord pairAbs coordDiff; simp; congr 1; ring
      · rfl
    have h2 : ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x2 = z then K (absPattern ![x1, x2, y, z]) else 0) =
        ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C, (if x2 = z then K (pairAbs x1 y) else 0) :=
      sum_congr rfl fun x1 hx1 => sum_congr rfl fun x2 hx2 =>
        sum_congr rfl fun y hy => sum_congr rfl fun z hz => h1 x1 hx1 x2 hx2 y hy z hz
    rw [h2, sum_comm]
    have h3 : ∀ x2 ∈ C, ∑ x1 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        (if x2 = z then K (pairAbs x1 y) else 0) = pairEnergy C K := by
      intro x2 hx2
      unfold pairEnergy
      refine sum_congr rfl fun x1 _ => sum_congr rfl fun y _ => sum_ite_eq_self C hx2 _
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  linarith [e1, e2, e3, e4]

end BinaryThree

noncomputable section

namespace BinaryThree

open Finset Real

set_option autoImplicit false

/-- Base-2 logarithm. Mathlib sets `log 0 = 0`, so `blog 0 = 0`. -/
def blog (x : ℝ) : ℝ := log x / log 2

lemma log_two_pos : (0 : ℝ) < log 2 := log_pos (by norm_num)

@[simp] lemma blog_one : blog 1 = 0 := by simp [blog]

@[simp] lemma blog_two : blog 2 = 1 := by
  unfold blog
  exact div_self log_two_pos.ne'

lemma blog_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : blog (x * y) = blog x + blog y := by
  unfold blog
  rw [log_mul hx hy, add_div]

lemma blog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : blog x ≤ blog y := by
  have hy : 0 < y := hx.trans_le hxy
  unfold blog
  exact div_le_div_of_nonneg_right (log_le_log hx hxy) log_two_pos.le

lemma blog_nat_le_one_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2) : blog (n : ℝ) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
  calc blog (n : ℝ) ≤ blog 2 := blog_mono (by linarith) h2
    _ = 1 := blog_two

/-- `-x log₂ x`, with value `0` at `0`. -/
def hbit (x : ℝ) : ℝ := negMulLog x / log 2

@[simp] lemma hbit_zero : hbit 0 = 0 := by simp [hbit]

@[simp] lemma hbit_one : hbit 1 = 0 := by simp [hbit]

lemma hbit_eq_neg_mul_blog (x : ℝ) : hbit x = -x * blog x := by
  unfold hbit blog negMulLog
  rw [neg_mul, neg_div, mul_div_assoc, neg_mul]

lemma hbit_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ hbit x :=
  div_nonneg (negMulLog_nonneg hx0 hx1) log_two_pos.le

lemma hbit_mul (x y : ℝ) : hbit (x * y) = y * hbit x + x * hbit y := by
  unfold hbit
  rw [negMulLog_mul, add_div, mul_div_assoc, mul_div_assoc]

lemma mul_blog_div (a b : ℝ) : a * blog b = a * log b / log 2 := by
  unfold blog
  rw [mul_div_assoc]

/-- Summand `p log(q / p)`, interpreted as `0` when `p = 0`. -/
def klTerm (p q : ℝ) : ℝ := if p = 0 then 0 else p * log (q / p)

lemma klTerm_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsupp : p = 0 ∨ 0 < q) :
    klTerm p q ≤ q - p := by
  unfold klTerm
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte]
    linarith
  · have hq0 : 0 < q := by
      rcases hsupp with h | h
      · exact absurd h hp0
      · exact h
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    simp only [hp0, ↓reduceIte]
    have hlog := log_le_sub_one_of_pos (div_pos hq0 hp')
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    calc
      p * log (q / p) ≤ p * (q / p - 1) := hmul
      _ = q - p := by field_simp

lemma sum_klTerm_le {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hsupp : ∀ x ∈ s, p x = 0 ∨ 0 < q x) :
    ∑ x ∈ s, klTerm (p x) (q x) ≤ ∑ x ∈ s, q x - ∑ x ∈ s, p x := by
  calc
    ∑ x ∈ s, klTerm (p x) (q x) ≤ ∑ x ∈ s, (q x - p x) :=
      sum_le_sum fun x hx => klTerm_le (hp x hx) (hq x hx) (hsupp x hx)
    _ = ∑ x ∈ s, q x - ∑ x ∈ s, p x := by rw [sum_sub_distrib]

/-- Shannon entropy in bits of a weight on a finset. -/
def shannon {α : Type*} (s : Finset α) (p : α → ℝ) : ℝ := ∑ x ∈ s, hbit (p x)

@[simp] lemma shannon_empty {α : Type*} (p : α → ℝ) : shannon (∅ : Finset α) p = 0 := by
  simp [shannon]

lemma sum_div_const {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    ∑ x ∈ s, f x / c = (∑ x ∈ s, f x) / c := by
  calc
    ∑ x ∈ s, f x / c = ∑ x ∈ s, f x * c⁻¹ := by simp_rw [div_eq_mul_inv]
    _ = (∑ x ∈ s, f x) * c⁻¹ := (sum_mul s f c⁻¹).symm
    _ = (∑ x ∈ s, f x) / c := by rw [div_eq_mul_inv]

lemma shannon_eq_sum_negMulLog {α : Type*} (s : Finset α) (p : α → ℝ) :
    shannon s p = (∑ x ∈ s, negMulLog (p x)) / log 2 := by
  simp only [shannon, hbit]
  exact sum_div_const s (fun x => negMulLog (p x)) (log 2)

lemma shannon_nonneg {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hp1 : ∀ x ∈ s, p x ≤ 1) : 0 ≤ shannon s p :=
  sum_nonneg fun x hx => hbit_nonneg (hp0 x hx) (hp1 x hx)

private lemma kl_log_split {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hsupp : ∀ x ∈ s, p x = 0 ∨ 0 < q x) :
    ∑ x ∈ s, klTerm (p x) (q x) =
      ∑ x ∈ s, p x * log (q x) - ∑ x ∈ s, p x * log (p x) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  unfold klTerm
  by_cases hp0 : p x = 0
  · simp [hp0]
  · have hqpos : 0 < q x := by
      rcases hsupp x hx with h | h
      · exact absurd h hp0
      · exact h
    have hppos : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hp0)
    simp only [hp0, ↓reduceIte, log_div hqpos.ne' hppos.ne']
    rw [mul_sub]

private lemma sum_mul_log_eq_neg_negMulLog {α : Type*} (s : Finset α) (p : α → ℝ) :
    ∑ x ∈ s, p x * log (p x) = -∑ x ∈ s, negMulLog (p x) := by
  simp_rw [negMulLog, neg_mul]
  simp [sum_neg_distrib]

/-- **Gibbs.** For a probability `p` and a nonnegative weight `w` positive on the
support of `p`, `H(p) + 𝔼 log₂ w ≤ log₂ (∑ w)`. -/
theorem shannon_gibbs {α : Type*} (s : Finset α) (p w : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsupp : ∀ x ∈ s, p x = 0 ∨ 0 < w x)
    (hZ : 0 < ∑ x ∈ s, w x) :
    shannon s p + ∑ x ∈ s, p x * blog (w x) ≤ blog (∑ x ∈ s, w x) := by
  set Z : ℝ := ∑ x ∈ s, w x
  let q : α → ℝ := fun x => w x / Z
  have hq0 : ∀ x ∈ s, 0 ≤ q x := fun x hx => div_nonneg (hw x hx) hZ.le
  have hsumq : ∑ x ∈ s, q x = 1 := by
    simp only [q]
    rw [sum_div_const]
    have hZW : ∑ x ∈ s, w x = Z := rfl
    rw [hZW]
    exact div_self hZ.ne'
  have hsuppq : ∀ x ∈ s, p x = 0 ∨ 0 < q x := by
    intro x hx
    rcases hsupp x hx with h | h
    · exact Or.inl h
    · exact Or.inr (div_pos h hZ)
  have hkl : ∑ x ∈ s, klTerm (p x) (q x) ≤ 0 := by
    have h := sum_klTerm_le s p q hp hq0 hsuppq
    simpa [hsum, hsumq] using h
  rw [kl_log_split s p q hp hsuppq] at hkl
  have hexp : ∑ x ∈ s, p x * log (w x) = ∑ x ∈ s, p x * log (q x) + log Z := by
    have hterm : ∀ x ∈ s, p x * log (w x) = p x * log (q x) + p x * log Z := by
      intro x hx
      by_cases hp0 : p x = 0
      · simp [hp0]
      · have hwpos : 0 < w x := by
          rcases hsupp x hx with h | h
          · exact absurd h hp0
          · exact h
        have hZ0 : Z ≠ 0 := hZ.ne'
        have hqpos : 0 < q x := div_pos hwpos hZ
        have hwne : w x ≠ 0 := hwpos.ne'
        have hwx : w x = q x * Z := by
          simp only [q]
          exact (div_mul_cancel₀ (w x) hZ0).symm
        rw [hwx, log_mul hqpos.ne' hZ0]
        ring
    calc
      ∑ x ∈ s, p x * log (w x) = ∑ x ∈ s, (p x * log (q x) + p x * log Z) :=
        sum_congr rfl hterm
      _ = ∑ x ∈ s, p x * log (q x) + ∑ x ∈ s, p x * log Z := sum_add_distrib
      _ = ∑ x ∈ s, p x * log (q x) + (∑ x ∈ s, p x) * log Z := by rw [← sum_mul]
      _ = ∑ x ∈ s, p x * log (q x) + log Z := by simp [hsum]
  have hnat : ∑ x ∈ s, negMulLog (p x) + ∑ x ∈ s, p x * log (w x) ≤ log Z := by
    rw [hexp]
    have hlogp := sum_mul_log_eq_neg_negMulLog s p
    linarith
  rw [shannon_eq_sum_negMulLog]
  have hsumblog : ∑ x ∈ s, p x * blog (w x) =
      (∑ x ∈ s, p x * log (w x)) / log 2 := by
    simp_rw [mul_blog_div]
    exact sum_div_const s (fun x => p x * log (w x)) (log 2)
  rw [hsumblog, ← add_div, blog]
  exact div_le_div_of_nonneg_right hnat log_two_pos.le

/-- A probability on `s` has entropy at most `log₂ |s|`. -/
theorem shannon_le_blog_card {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1) :
    shannon s p ≤ blog (s.card : ℝ) := by
  have hne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hsum
  have hcardpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  let q : α → ℝ := fun _ => 1 / (s.card : ℝ)
  have hqpos : ∀ x ∈ s, 0 < q x := fun _ _ => div_pos one_pos hcardpos
  have hsumq : ∑ x ∈ s, q x = 1 := by
    simp only [q, sum_const, nsmul_eq_mul]
    field_simp
  have hkl : ∑ x ∈ s, klTerm (p x) (q x) ≤ 0 := by
    have h := sum_klTerm_le s p q hp (fun x hx => (hqpos x hx).le)
      (fun x hx => Or.inr (hqpos x hx))
    simpa [hsum, hsumq] using h
  rw [kl_log_split s p q hp (fun x hx => Or.inr (hqpos x hx))] at hkl
  have hlogq : ∀ x ∈ s, log (q x) = -log (s.card : ℝ) := by
    intro x hx
    have hcardne : (s.card : ℝ) ≠ 0 := hcardpos.ne'
    simp only [q, log_div one_ne_zero hcardne, log_one, zero_sub]
  have hleft : ∑ x ∈ s, p x * log (q x) = -log (s.card : ℝ) := by
    have hconst : ∀ x ∈ s, p x * log (q x) = p x * (-log (s.card : ℝ)) :=
      fun x hx => by rw [hlogq x hx]
    rw [sum_congr rfl hconst, ← sum_mul, hsum, one_mul]
  have hnat : ∑ x ∈ s, negMulLog (p x) ≤ log (s.card : ℝ) := by
    rw [sum_mul_log_eq_neg_negMulLog] at hkl
    rw [hleft] at hkl
    linarith
  rw [shannon_eq_sum_negMulLog, blog]
  exact div_le_div_of_nonneg_right hnat log_two_pos.le

/-- Entropy of a probability supported on at most two points is at most `1`. -/
theorem shannon_le_one_of_card_le_two {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1) (hcard : s.card ≤ 2) :
    shannon s p ≤ 1 := by
  have hcardpos : 0 < s.card := by
    by_contra h
    have hempty : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
    simp [hempty] at hsum
  have hle := shannon_le_blog_card s p hp hsum
  have hblog : blog (s.card : ℝ) ≤ 1 :=
    blog_nat_le_one_of_le_two (Nat.succ_le_of_lt hcardpos) hcard
  exact hle.trans hblog

/-- Mass of the fibre of `φ` over `y`. -/
def pushMass {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β) (y : β) : ℝ :=
  ∑ x ∈ s with φ x = y, p x

/-- Conditional weight on the fibre of `y`. It is `0` when the fibre has mass `0`. -/
def condProb {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β)
    (y : β) (x : α) : ℝ :=
  let P := pushMass s p φ y
  if P = 0 then 0 else p x / P

lemma pushMass_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β)
    (hp : ∀ x ∈ s, 0 ≤ p x) (y : β) : 0 ≤ pushMass s p φ y :=
  sum_nonneg fun x hx => hp x (mem_filter.mp hx).1

lemma pushMass_le_of_mem {α β : Type*} [DecidableEq β] (s : Finset α)
    (p : α → ℝ) (φ : α → β) (hp : ∀ x ∈ s, 0 ≤ p x) {x : α} (hx : x ∈ s) :
    p x ≤ pushMass s p φ (φ x) := by
  have hmem : x ∈ s.filter (fun z => φ z = φ x) := mem_filter.mpr ⟨hx, rfl⟩
  simpa [pushMass] using
    single_le_sum (s := s.filter (fun z => φ z = φ x))
      (f := p) (fun z hz => hp z (mem_filter.mp hz).1) hmem

lemma sum_pushMass {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β) :
    ∑ y ∈ s.image φ, pushMass s p φ y = ∑ x ∈ s, p x := by
  unfold pushMass
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem φ hx) p

lemma condProb_nonneg_of_mem {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ)
    (φ : α → β) (hp : ∀ x ∈ s, 0 ≤ p x) {y : β} {x : α}
    (hx : x ∈ s.filter (fun z => φ z = y)) : 0 ≤ condProb s p φ y x := by
  unfold condProb
  by_cases hP : pushMass s p φ y = 0
  · simp [hP]
  · simp only [hP, ↓reduceIte]
    exact div_nonneg (hp x (mem_filter.mp hx).1) (pushMass_nonneg s p φ hp y)

lemma condProb_le_one_of_mem {α β : Type*} [DecidableEq β] (s : Finset α)
    (p : α → ℝ) (φ : α → β) (hp : ∀ x ∈ s, 0 ≤ p x) {y : β} {x : α}
    (hx : x ∈ s.filter (fun z => φ z = y)) (hP : 0 < pushMass s p φ y) :
    condProb s p φ y x ≤ 1 := by
  have hx' : x ∈ s := (mem_filter.mp hx).1
  have hxy : φ x = y := (mem_filter.mp hx).2
  unfold condProb
  simp only [hP.ne', ↓reduceIte]
  rw [div_le_one hP]
  simpa [hxy] using pushMass_le_of_mem s p φ hp hx'

lemma condProb_sum {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β)
    (y : β) (hP : 0 < pushMass s p φ y) :
    ∑ x ∈ s.filter (fun z => φ z = y), condProb s p φ y x = 1 := by
  unfold condProb
  simp only [hP.ne', ↓reduceIte]
  rw [sum_div_const]
  exact div_self (by simpa [pushMass] using hP.ne')

lemma fiber_zero_of_pushMass_zero {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ)
    (φ : α → β) (hp : ∀ x ∈ s, 0 ≤ p x) {y : β} (hP : pushMass s p φ y = 0)
    {x : α} (hx : x ∈ s.filter (fun z => φ z = y)) : p x = 0 := by
  have hsum : ∑ z ∈ s.filter (fun w => φ w = y), p z = 0 := by
    simpa [pushMass] using hP
  exact (sum_eq_zero_iff_of_nonneg fun z hz => hp z (mem_filter.mp hz).1).mp hsum x hx

lemma fiber_hbit_eq {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β)
    (hp : ∀ x ∈ s, 0 ≤ p x) (y : β) :
    ∑ x ∈ s.filter (fun z => φ z = y), hbit (p x) =
      hbit (pushMass s p φ y) +
        pushMass s p φ y *
          shannon (s.filter (fun z => φ z = y)) (condProb s p φ y) := by
  set fiber := s.filter (fun z => φ z = y)
  by_cases hP : pushMass s p φ y = 0
  · have hzero : ∀ x ∈ fiber, p x = 0 := fun x hx => fiber_zero_of_pushMass_zero s p φ hp hP hx
    have hsum0 : ∑ x ∈ fiber, hbit (p x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      simp [hzero x hx]
    simp [shannon, hP, hsum0]
  · have hPpos : 0 < pushMass s p φ y :=
      lt_of_le_of_ne (pushMass_nonneg s p φ hp y) (Ne.symm hP)
    have hpx : ∀ x ∈ fiber, p x = condProb s p φ y x * pushMass s p φ y := by
      intro x hx
      unfold condProb
      simp only [hP, ↓reduceIte]
      field_simp
    have hpoint : ∀ x ∈ fiber, hbit (p x) =
        pushMass s p φ y * hbit (condProb s p φ y x) +
          condProb s p φ y x * hbit (pushMass s p φ y) := by
      intro x hx
      rw [hpx x hx, hbit_mul]
    have hsum1 : ∑ x ∈ fiber, hbit (p x) =
        ∑ x ∈ fiber, (pushMass s p φ y * hbit (condProb s p φ y x) +
          condProb s p φ y x * hbit (pushMass s p φ y)) := sum_congr rfl hpoint
    have hsum2 :
        ∑ x ∈ fiber, (pushMass s p φ y * hbit (condProb s p φ y x) +
          condProb s p φ y x * hbit (pushMass s p φ y)) =
        pushMass s p φ y * ∑ x ∈ fiber, hbit (condProb s p φ y x) +
          (∑ x ∈ fiber, condProb s p φ y x) * hbit (pushMass s p φ y) := by
      rw [sum_add_distrib, mul_sum, sum_mul]
    rw [hsum1, hsum2, condProb_sum s p φ y hPpos, one_mul]
    simp only [shannon]
    ring

/-- Fibre decomposition of Shannon entropy. -/
theorem shannon_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → ℝ) (φ : α → β)
    (hp : ∀ x ∈ s, 0 ≤ p x) :
    shannon s p =
      shannon (s.image φ) (pushMass s p φ) +
        ∑ y ∈ s.image φ, pushMass s p φ y *
          shannon (s.filter (fun z => φ z = y)) (condProb s p φ y) := by
  unfold shannon
  have hmap : ∀ x ∈ s, φ x ∈ s.image φ := fun x hx => mem_image_of_mem φ hx
  rw [← sum_fiberwise_of_maps_to hmap (fun x => hbit (p x))]
  have hinner : ∀ y ∈ s.image φ,
      ∑ x ∈ s with φ x = y, hbit (p x) =
        hbit (pushMass s p φ y) +
          pushMass s p φ y *
            shannon (s.filter (fun z => φ z = y)) (condProb s p φ y) :=
    fun y _ => fiber_hbit_eq s p φ hp y
  rw [sum_congr rfl hinner, sum_add_distrib]
  rfl

/-- Pushing a random variable forward does not increase entropy. -/
theorem shannon_push_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (p : α → ℝ) (φ : α → β) (hp : ∀ x ∈ s, 0 ≤ p x) :
    shannon (s.image φ) (pushMass s p φ) ≤ shannon s p := by
  rw [shannon_fiber s p φ hp]
  have hnn : 0 ≤ ∑ y ∈ s.image φ, pushMass s p φ y *
      shannon (s.filter (fun z => φ z = y)) (condProb s p φ y) := by
    refine sum_nonneg fun y hy => ?_
    by_cases hP : pushMass s p φ y = 0
    · simp [hP]
    · have hPpos : 0 < pushMass s p φ y :=
        lt_of_le_of_ne (pushMass_nonneg s p φ hp y) (Ne.symm hP)
      set fiber := s.filter (fun z => φ z = y)
      have hp0 : ∀ x ∈ fiber, 0 ≤ condProb s p φ y x :=
        fun x hx => condProb_nonneg_of_mem s p φ hp hx
      have hp1 : ∀ x ∈ fiber, condProb s p φ y x ≤ 1 :=
        fun x hx => condProb_le_one_of_mem s p φ hp hx hPpos
      exact mul_nonneg hPpos.le (shannon_nonneg fiber (condProb s p φ y) hp0 hp1)
  linarith

/-- If every fibre of `φ` has at most two points, entropy grows by at most one bit. -/
theorem shannon_of_fiber_card_le_two {α β : Type*} [DecidableEq β]
    (s : Finset α) (p : α → ℝ) (φ : α → β)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1)
    (hfib : ∀ y, (s.filter (fun z => φ z = y)).card ≤ 2) :
    shannon s p ≤ shannon (s.image φ) (pushMass s p φ) + 1 := by
  rw [shannon_fiber s p φ hp]
  have hle : ∑ y ∈ s.image φ, pushMass s p φ y *
      shannon (s.filter (fun z => φ z = y)) (condProb s p φ y) ≤
      ∑ y ∈ s.image φ, pushMass s p φ y := by
    refine sum_le_sum fun y hy => ?_
    by_cases hP : pushMass s p φ y = 0
    · simp [hP]
    · have hPpos : 0 < pushMass s p φ y :=
        lt_of_le_of_ne (pushMass_nonneg s p φ hp y) (Ne.symm hP)
      set fiber := s.filter (fun z => φ z = y)
      have hp0 : ∀ x ∈ fiber, 0 ≤ condProb s p φ y x :=
        fun x hx => condProb_nonneg_of_mem s p φ hp hx
      have hcond : ∑ x ∈ fiber, condProb s p φ y x = 1 := condProb_sum s p φ y hPpos
      have hsh : shannon fiber (condProb s p φ y) ≤ 1 :=
        shannon_le_one_of_card_le_two fiber (condProb s p φ y) hp0 hcond (hfib y)
      calc
        pushMass s p φ y * shannon fiber (condProb s p φ y) ≤ pushMass s p φ y * 1 :=
          mul_le_mul_of_nonneg_left hsh hPpos.le
        _ = pushMass s p φ y := mul_one _
  have hsumP : ∑ y ∈ s.image φ, pushMass s p φ y = 1 := by
    rw [sum_pushMass, hsum]
  linarith

/-- `log₂(∑ w) = H(w/∑ w) + 𝔼 log₂ w`, including the zero-weight atoms. -/
theorem shannon_log_weight {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hE : 0 < ∑ a ∈ s, w a) :
    blog (∑ a ∈ s, w a) =
      shannon s (fun a => w a / ∑ b ∈ s, w b) +
        ∑ a ∈ s, (w a / ∑ b ∈ s, w b) * blog (w a) := by
  classical
  set Z : ℝ := ∑ a ∈ s, w a
  let p : α → ℝ := fun a => w a / Z
  have hsump : ∑ a ∈ s, p a = 1 := by
    simp only [p]
    rw [sum_div_const, div_self hE.ne']
  have hpoint : ∀ a ∈ s, hbit (p a) = -(p a * blog (w a)) + p a * blog Z := by
    intro a ha
    by_cases hw0 : w a = 0
    · have hp0 : p a = 0 := by simp [p, hw0]
      simp [hp0]
    · have hpos : 0 < w a := lt_of_le_of_ne (hw a ha) (Ne.symm hw0)
      have hblog : blog (w a / Z) = blog (w a) - blog Z := by
        unfold blog
        rw [log_div hpos.ne' hE.ne']
        ring
      rw [hbit_eq_neg_mul_blog, hblog]
      simp only [p]
      ring
  calc
    blog Z = (∑ a ∈ s, p a) * blog Z := by simp [hsump]
    _ = ∑ a ∈ s, p a * blog Z := by rw [Finset.sum_mul]
    _ = ∑ a ∈ s, (hbit (p a) + p a * blog (w a)) := by
      refine sum_congr rfl fun a ha => ?_
      linarith [hpoint a ha]
    _ = shannon s p + ∑ a ∈ s, p a * blog (w a) := by
      rw [sum_add_distrib]
      simp [shannon]

end BinaryThree
end

namespace BinaryThree

open Finset Real

set_option autoImplicit false

/-! ### The sixteen maps on the eight odd patterns -/

def bit4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3

def pat8 : Fin 8 → Fin 4 → Bool
  | 0 => bit4 false false false true
  | 1 => bit4 false false true false
  | 2 => bit4 false true false false
  | 3 => bit4 false true true true
  | 4 => bit4 true false false false
  | 5 => bit4 true false true true
  | 6 => bit4 true true false true
  | 7 => bit4 true true true false

def encode4 (p : Fin 4 → Bool) : ℕ :=
  (p 0).toNat * 8 + (p 1).toNat * 4 + (p 2).toNat * 2 + (p 3).toNat

def indexOfEncode : ℕ → Fin 8
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 7 => 3
  | 8 => 4
  | 11 => 5
  | 13 => 6
  | 14 => 7
  | _ => 0

/-- Source coordinate of position `i` under permutation number `p`. -/
def src (p : Fin 8) (i : Fin 4) : Fin 4 :=
  match p, i with
  | 0, i => i
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 0
  | 1, 3 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 2
  | 2, 3 => 3
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 0
  | 3, 3 => 1
  | 4, 0 => 0
  | 4, 1 => 1
  | 4, 2 => 3
  | 4, 3 => 2
  | 5, 0 => 2
  | 5, 1 => 3
  | 5, 2 => 1
  | 5, 3 => 0
  | 6, 0 => 1
  | 6, 1 => 0
  | 6, 2 => 3
  | 6, 3 => 2
  | 7, 0 => 3
  | 7, 1 => 2
  | 7, 2 => 1
  | 7, 3 => 0

def groupInvVal : ℕ → ℕ
  | 6 => 10
  | 7 => 11
  | 10 => 6
  | 11 => 7
  | n => n

def groupInv (g : Fin 16) : Fin 16 :=
  ⟨groupInvVal g.val % 16, Nat.mod_lt _ (by decide)⟩

def applyG (g : Fin 16) (p : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => xor (g.val % 2 == 1) (p (src ⟨g.val / 2, by omega⟩ i))

def act (g : Fin 16) (i : Fin 8) : Fin 8 :=
  indexOfEncode (encode4 (applyG g (pat8 i)))

theorem groupInv_involutive (g : Fin 16) : groupInv (groupInv g) = g := by
  fin_cases g <;> rfl

theorem act_right_inv (g : Fin 16) (i : Fin 8) : act (groupInv g) (act g i) = i := by
  fin_cases g <;> fin_cases i <;> rfl

theorem act_balanced (i j : Fin 8) :
    ((Finset.univ : Finset (Fin 16)).filter fun g => act g i = j).card = 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Which anchor role a group element reproduces. `0 = z`, `1 = y`, `2 = x₁`, `3 = x₂`. -/
def whichRole (g : Fin 16) : Fin 4 :=
  match g.val / 2 with
  | 0 => 0
  | 1 => 3
  | 2 => 0
  | 3 => 3
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | _ => 0

def zPos0 : Finset (Fin 8) := {2, 4, 7}
def zNeg0 : Finset (Fin 8) := {1}
def zPos1 : Finset (Fin 8) := {6}
def zNeg1 : Finset (Fin 8) := {0, 3, 5}

def rolePos0 : Fin 4 → Finset (Fin 8)
  | 0 => {2, 4, 7}
  | 1 => {2, 4, 6}
  | 2 => {0, 1, 3}
  | 3 => {0, 1, 5}

def roleNeg0 : Fin 4 → Finset (Fin 8)
  | 0 => {1}
  | 1 => {0}
  | 2 => {2}
  | 3 => {4}

def rolePos1 : Fin 4 → Finset (Fin 8)
  | 0 => {6}
  | 1 => {7}
  | 2 => {5}
  | 3 => {3}

def roleNeg1 : Fin 4 → Finset (Fin 8)
  | 0 => {0, 3, 5}
  | 1 => {1, 3, 5}
  | 2 => {4, 6, 7}
  | 3 => {2, 6, 7}

def preimage (g : Fin 16) (s : Finset (Fin 8)) : Finset (Fin 8) :=
  (Finset.univ.filter fun i => act g i ∈ s)

theorem preimage_pos0 (g : Fin 16) :
    preimage g zPos0 =
      if g.val % 2 = 1 then roleNeg1 (whichRole g) else rolePos0 (whichRole g) := by
  fin_cases g <;> decide

theorem preimage_neg0 (g : Fin 16) :
    preimage g zNeg0 =
      if g.val % 2 = 1 then rolePos1 (whichRole g) else roleNeg0 (whichRole g) := by
  fin_cases g <;> decide

theorem preimage_pos1 (g : Fin 16) :
    preimage g zPos1 =
      if g.val % 2 = 1 then roleNeg0 (whichRole g) else rolePos1 (whichRole g) := by
  fin_cases g <;> decide

theorem preimage_neg1 (g : Fin 16) :
    preimage g zNeg1 =
      if g.val % 2 = 1 then rolePos0 (whichRole g) else roleNeg1 (whichRole g) := by
  fin_cases g <;> decide

/-! ### Binary mass entropy -/

noncomputable section

/-- `(a+b) h(a/(a+b))`, with value `0` at the origin. Natural logarithm. -/
def massH (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

lemma massH_comm (a b : ℝ) : massH a b = massH b a := by
  unfold massH
  ring_nf

lemma massH_zero_left (b : ℝ) : massH 0 b = 0 := by
  unfold massH
  rw [negMulLog_def]
  simp [log_zero]

lemma massH_zero_right (a : ℝ) : massH a 0 = 0 := by
  unfold massH
  rw [negMulLog_def]
  simp [log_zero, add_comm]

lemma massH_zero_zero : massH 0 0 = 0 := by simp [massH_zero_left]

lemma massH_eq_bin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    massH a b = (a + b) * binEntropy (a / (a + b)) := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rw [massH_zero_left, zero_add, zero_div, binEntropy_zero, mul_zero]
  rcases eq_or_lt_of_le hb with rfl | hb0
  · rw [massH_zero_right, add_zero, div_self ha0.ne', binEntropy_one, mul_zero]
  have hS : 0 < a + b := by linarith
  have hsplit : (1 : ℝ) - a / (a + b) = b / (a + b) := by
    field_simp [hS.ne']
    ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  unfold massH
  rw [negMulLog_def]
  dsimp only
  rw [log_div ha0.ne' hS.ne', hsplit, log_div hb0.ne' hS.ne']
  field_simp [hS.ne']
  ring

/-- Concavity of `massH` on the nonnegative quadrant. -/
lemma massH_combo (t a0 b0 a1 b1 : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) :
    t * massH a1 b1 + (1 - t) * massH a0 b0 ≤
      massH (t * a1 + (1 - t) * a0) (t * b1 + (1 - t) * b0) := by
  classical
  set S1 : ℝ := a1 + b1
  set S0 : ℝ := a0 + b0
  set A : ℝ := t * a1 + (1 - t) * a0
  set B : ℝ := t * b1 + (1 - t) * b0
  have hA : 0 ≤ A := by nlinarith
  have hB : 0 ≤ B := by nlinarith
  have hS1 : 0 ≤ S1 := by linarith
  have hS0 : 0 ≤ S0 := by linarith
  set S : ℝ := A + B
  have hSlin : S = t * S1 + (1 - t) * S0 := by ring
  have hSnn : 0 ≤ S := add_nonneg hA hB
  by_cases hSz : S = 0
  · have htS1 : t * S1 = 0 := by nlinarith [hSlin, hSz, hS0, hS1, ht0, ht1]
    have htS0 : (1 - t) * S0 = 0 := by nlinarith [hSlin, hSz, hS0, hS1, ht0, ht1]
    have hleft1 : t * massH a1 b1 = 0 := by
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp
      · have hS1z : S1 = 0 := by nlinarith
        have ha1z : a1 = 0 := by linarith
        have hb1z : b1 = 0 := by linarith
        simp [ha1z, hb1z, massH_zero_zero]
    have hleft0 : (1 - t) * massH a0 b0 = 0 := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr ht1) with h | h
      · have ht : t = 1 := by linarith
        simp [ht]
      · have hS0z : S0 = 0 := by nlinarith
        have ha0z : a0 = 0 := by linarith
        have hb0z : b0 = 0 := by linarith
        simp [ha0z, hb0z, massH_zero_zero]
    have hAz : A = 0 := by nlinarith [hSz, hA, hB]
    have hBz : B = 0 := by nlinarith [hSz, hA, hB]
    simp [hAz, hBz, massH_zero_zero, hleft1, hleft0]
  · have hSpos : 0 < S := lt_of_le_of_ne hSnn (Ne.symm hSz)
    let p1 : ℝ := if S1 = 0 then 0 else a1 / S1
    let p0 : ℝ := if S0 = 0 then 0 else a0 / S0
    have hp1 : p1 ∈ Set.Icc (0 : ℝ) 1 := by
      unfold p1
      split_ifs with h
      · exact Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
      · have hS1pos : 0 < S1 := lt_of_le_of_ne hS1 (Ne.symm h)
        refine ⟨div_nonneg ha1 hS1pos.le, ?_⟩
        rw [div_le_one hS1pos]
        linarith
    have hp0 : p0 ∈ Set.Icc (0 : ℝ) 1 := by
      unfold p0
      split_ifs with h
      · exact Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
      · have hS0pos : 0 < S0 := lt_of_le_of_ne hS0 (Ne.symm h)
        refine ⟨div_nonneg ha0 hS0pos.le, ?_⟩
        rw [div_le_one hS0pos]
        linarith
    set lam : ℝ := t * S1 / S
    have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg ht0 hS1) hSpos.le
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one hSpos]
      nlinarith
    have hone : 1 - lam = (1 - t) * S0 / S := by
      unfold lam
      field_simp [hSpos.ne']
      linear_combination hSlin * S
    have hmix : lam * p1 + (1 - lam) * p0 = A / S := by
      unfold lam p1 p0
      by_cases h1 : S1 = 0 <;> by_cases h0 : S0 = 0 <;> simp [h1, h0] <;>
        field_simp [hSpos.ne'] <;> nlinarith
    have hent : lam * binEntropy p1 + (1 - lam) * binEntropy p0 ≤
        binEntropy (lam * p1 + (1 - lam) * p0) := by
      simpa using
        (strictConcave_binEntropy.concaveOn).2 hp1 hp0 hlam0 (sub_nonneg.mpr hlam1) (by ring)
    have hleft : t * massH a1 b1 + (1 - t) * massH a0 b0 =
        S * (lam * binEntropy p1 + (1 - lam) * binEntropy p0) := by
      have h1 : t * massH a1 b1 = S * lam * binEntropy p1 := by
        by_cases hS1z : S1 = 0
        · have ha1z : a1 = 0 := by linarith
          have hb1z : b1 = 0 := by linarith
          simp [hS1z, ha1z, hb1z, massH_zero_zero, lam]
        · have hS1pos : 0 < S1 := lt_of_le_of_ne hS1 (Ne.symm hS1z)
          rw [massH_eq_bin a1 b1 ha1 hb1]
          simp [lam, p1, hS1z, div_eq_mul_inv]
          field_simp [hSpos.ne', hS1pos.ne']
          ring
      have h0 : (1 - t) * massH a0 b0 = S * (1 - lam) * binEntropy p0 := by
        by_cases hS0z : S0 = 0
        · have ha0z : a0 = 0 := by linarith
          have hb0z : b0 = 0 := by linarith
          simp [hS0z, ha0z, hb0z, massH_zero_zero, hone]
        · have hS0pos : 0 < S0 := lt_of_le_of_ne hS0 (Ne.symm hS0z)
          rw [massH_eq_bin a0 b0 ha0 hb0, hone]
          simp [p0, hS0z, div_eq_mul_inv]
          field_simp [hSpos.ne', hS0pos.ne']
          ring
      nlinarith
    calc
      t * massH a1 b1 + (1 - t) * massH a0 b0
          = S * (lam * binEntropy p1 + (1 - lam) * binEntropy p0) := hleft
      _ ≤ S * binEntropy (lam * p1 + (1 - lam) * p0) :=
        mul_le_mul_of_nonneg_left hent hSpos.le
      _ = S * binEntropy (A / S) := by rw [hmix]
      _ = massH A B := (massH_eq_bin A B hA hB).symm.trans (by rfl)

/-- `4 · 3^(-3/4) = 2^(h(1/4))`. -/
noncomputable def cEnt : ℝ := 4 * (3 : ℝ) ^ (-(3 / 4 : ℝ))

lemma cEnt_pos : 0 < cEnt := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hr : 0 < (3 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos h3 _
  unfold cEnt
  positivity

lemma log_cEnt : log cEnt = 2 * log 2 - (3 / 4) * log 3 := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hr : 0 < (3 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos h3 _
  unfold cEnt
  rw [log_mul (by norm_num) hr.ne', log_rpow h3]
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [h4]
  ring

lemma binEntropy_quarter : binEntropy (1 / 4) = 2 * log 2 - (3 / 4) * log 3 := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  dsimp only
  have h14 : log (1 / 4 : ℝ) = -(2 * log 2) := by
    rw [log_div (by norm_num) (by norm_num), log_one,
      show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  have h34 : log ((1 : ℝ) - 1 / 4) = log 3 - 2 * log 2 := by
    have : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [this, log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [h14, h34]
  ring_nf

lemma blog_cEnt : blog cEnt = binEntropy (1 / 4) / log 2 := by
  unfold blog
  rw [log_cEnt, binEntropy_quarter]

def fz (μ : Fin 8 → ℝ) : ℝ :=
  massH (μ 2 + μ 4 + μ 7) (μ 1) + massH (μ 6) (μ 0 + μ 3 + μ 5)

def fy (μ : Fin 8 → ℝ) : ℝ :=
  massH (μ 2 + μ 4 + μ 6) (μ 0) + massH (μ 7) (μ 1 + μ 3 + μ 5)

def fx1 (μ : Fin 8 → ℝ) : ℝ :=
  massH (μ 0 + μ 1 + μ 3) (μ 2) + massH (μ 5) (μ 4 + μ 6 + μ 7)

def fx2 (μ : Fin 8 → ℝ) : ℝ :=
  massH (μ 0 + μ 1 + μ 5) (μ 4) + massH (μ 3) (μ 2 + μ 6 + μ 7)

def push (g : Fin 16) (μ : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun j => μ (act (groupInv g) j)

def roleFun (r : Fin 4) (μ : Fin 8 → ℝ) : ℝ :=
  match r with
  | 0 => fz μ
  | 1 => fy μ
  | 2 => fx1 μ
  | 3 => fx2 μ

lemma sum_zPos0 (μ : Fin 8 → ℝ) : ∑ i ∈ zPos0, μ i = μ 2 + μ 4 + μ 7 := by
  simp [zPos0, sum_insert, sum_singleton, add_assoc]

lemma sum_zNeg0 (μ : Fin 8 → ℝ) : ∑ i ∈ zNeg0, μ i = μ 1 := by
  simp [zNeg0]

lemma sum_zPos1 (μ : Fin 8 → ℝ) : ∑ i ∈ zPos1, μ i = μ 6 := by
  simp [zPos1]

lemma sum_zNeg1 (μ : Fin 8 → ℝ) : ∑ i ∈ zNeg1, μ i = μ 0 + μ 3 + μ 5 := by
  simp [zNeg1, sum_insert, sum_singleton, add_assoc]

lemma sum_rolePos0 (r : Fin 4) (μ : Fin 8 → ℝ) :
    ∑ i ∈ rolePos0 r, μ i =
      match r with
      | 0 => μ 2 + μ 4 + μ 7
      | 1 => μ 2 + μ 4 + μ 6
      | 2 => μ 0 + μ 1 + μ 3
      | 3 => μ 0 + μ 1 + μ 5 := by
  fin_cases r <;> simp [rolePos0, sum_insert, sum_singleton, add_assoc]

lemma sum_roleNeg0 (r : Fin 4) (μ : Fin 8 → ℝ) :
    ∑ i ∈ roleNeg0 r, μ i =
      match r with
      | 0 => μ 1
      | 1 => μ 0
      | 2 => μ 2
      | 3 => μ 4 := by
  fin_cases r <;> simp [roleNeg0]

lemma sum_rolePos1 (r : Fin 4) (μ : Fin 8 → ℝ) :
    ∑ i ∈ rolePos1 r, μ i =
      match r with
      | 0 => μ 6
      | 1 => μ 7
      | 2 => μ 5
      | 3 => μ 3 := by
  fin_cases r <;> simp [rolePos1]

lemma sum_roleNeg1 (r : Fin 4) (μ : Fin 8 → ℝ) :
    ∑ i ∈ roleNeg1 r, μ i =
      match r with
      | 0 => μ 0 + μ 3 + μ 5
      | 1 => μ 1 + μ 3 + μ 5
      | 2 => μ 4 + μ 6 + μ 7
      | 3 => μ 2 + μ 6 + μ 7 := by
  fin_cases r <;> simp [roleNeg1, sum_insert, sum_singleton, add_assoc]

lemma act_left_inv (g : Fin 16) (j : Fin 8) :
    act g (act (groupInv g) j) = j := by
  simpa [groupInv_involutive] using act_right_inv (groupInv g) j

lemma sum_preimage (g : Fin 16) (s : Finset (Fin 8)) (μ : Fin 8 → ℝ) :
    ∑ j ∈ s, push g μ j = ∑ i ∈ preimage g s, μ i := by
  classical
  have hbij : preimage g s = s.image fun j => act (groupInv g) j := by
    ext i
    simp only [preimage, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi
      exact ⟨act g i, hi, act_right_inv g i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa [act_left_inv] using hj
  simp only [push]
  rw [hbij]
  refine (Finset.sum_image (f := μ) (g := fun j => act (groupInv g) j) ?_).symm
  intro j _ k _ h
  have h' := congrArg (act g) h
  simpa [act_left_inv] using h'

lemma fz_push (g : Fin 16) (μ : Fin 8 → ℝ) : fz (push g μ) = roleFun (whichRole g) μ := by
  have hp0 := preimage_pos0 g
  have hn0 := preimage_neg0 g
  have hp1 := preimage_pos1 g
  have hn1 := preimage_neg1 g
  rw [show fz (push g μ) =
      massH (∑ j ∈ zPos0, push g μ j) (∑ j ∈ zNeg0, push g μ j) +
        massH (∑ j ∈ zPos1, push g μ j) (∑ j ∈ zNeg1, push g μ j) by
    simp [fz, sum_zPos0, sum_zNeg0, sum_zPos1, sum_zNeg1]]
  rw [sum_preimage, sum_preimage, sum_preimage, sum_preimage, hp0, hn0, hp1, hn1]
  by_cases hflip : g.val % 2 = 1
  · simp only [hflip, ↓reduceIte, roleFun]
    rw [massH_comm (∑ i ∈ roleNeg1 (whichRole g), μ i) (∑ i ∈ rolePos1 (whichRole g), μ i),
      massH_comm (∑ i ∈ roleNeg0 (whichRole g), μ i) (∑ i ∈ rolePos0 (whichRole g), μ i)]
    fin_cases g <;> simp [whichRole, fz, fy, fx1, fx2, sum_rolePos0, sum_roleNeg0,
      sum_rolePos1, sum_roleNeg1, add_comm, add_assoc]
  · simp only [hflip, ↓reduceIte, roleFun]
    fin_cases g <;> simp [whichRole, fz, fy, fx1, fx2, sum_rolePos0, sum_roleNeg0,
      sum_rolePos1, sum_roleNeg1, add_comm, add_assoc]

theorem act_inv_balanced (j i : Fin 8) :
    ((Finset.univ : Finset (Fin 16)).filter fun g => act (groupInv g) j = i).card = 2 := by
  fin_cases j <;> fin_cases i <;> decide

lemma sum_push_coord (μ : Fin 8 → ℝ) (hsum : ∑ i, μ i = 1) (j : Fin 8) :
    ∑ g : Fin 16, push g μ j = 2 := by
  classical
  simp only [push]
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin 16)))
      (g := fun g => act (groupInv g) j) (f := fun g => μ (act (groupInv g) j))]
  have hfiber : ∀ i : Fin 8,
      ∑ g ∈ Finset.univ.filter fun g => act (groupInv g) j = i, μ (act (groupInv g) j) =
        2 * μ i := by
    intro i
    have hconst : ∀ g ∈ Finset.univ.filter fun g => act (groupInv g) j = i,
        μ (act (groupInv g) j) = μ i := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rw [hg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, act_inv_balanced]
    ring
  rw [Finset.sum_congr rfl fun i _ => hfiber i, ← Finset.mul_sum, hsum]
  norm_num

def nn8 : Set (Fin 8 → ℝ) := {μ | ∀ i, 0 ≤ μ i}

lemma nn8_convex : Convex ℝ nn8 := by
  intro μ hμ ν hν a b ha hb hab i
  have hμi := hμ i
  have hνi := hν i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  nlinarith

lemma fz_concaveOn : ConcaveOn ℝ nn8 fz := by
  refine ⟨nn8_convex, ?_⟩
  intro μ hμ ν hν a b ha hb hab
  have hμ0 : ∀ i, 0 ≤ μ i := hμ
  have hν0 : ∀ i, 0 ≤ ν i := hν
  have hpoint : ∀ i, (a • μ + b • ν) i = a * μ i + b * ν i := by
    intro i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [fz, hpoint]
  have hfirst := massH_combo a (ν 2 + ν 4 + ν 7) (ν 1) (μ 2 + μ 4 + μ 7) (μ 1)
      ha (by linarith) (by nlinarith [hν0 2, hν0 4, hν0 7]) (hν0 1)
      (by nlinarith [hμ0 2, hμ0 4, hμ0 7]) (hμ0 1)
  have hsecond := massH_combo a (ν 6) (ν 0 + ν 3 + ν 5) (μ 6) (μ 0 + μ 3 + μ 5)
      ha (by linarith) (hν0 6) (by nlinarith [hν0 0, hν0 3, hν0 5])
      (hμ0 6) (by nlinarith [hμ0 0, hμ0 3, hμ0 5])
  have hb' : b = 1 - a := by linarith
  simp only [smul_eq_mul, hb']
  have hpos0 :
      (a * μ 2 + (1 - a) * ν 2) + (a * μ 4 + (1 - a) * ν 4) + (a * μ 7 + (1 - a) * ν 7) =
        a * (μ 2 + μ 4 + μ 7) + (1 - a) * (ν 2 + ν 4 + ν 7) := by ring
  have hneg1 :
      (a * μ 0 + (1 - a) * ν 0) + (a * μ 3 + (1 - a) * ν 3) + (a * μ 5 + (1 - a) * ν 5) =
        a * (μ 0 + μ 3 + μ 5) + (1 - a) * (ν 0 + ν 3 + ν 5) := by ring
  have hdist :
      a * (massH (μ 2 + μ 4 + μ 7) (μ 1) + massH (μ 6) (μ 0 + μ 3 + μ 5)) +
          (1 - a) * (massH (ν 2 + ν 4 + ν 7) (ν 1) + massH (ν 6) (ν 0 + ν 3 + ν 5)) =
        (a * massH (μ 2 + μ 4 + μ 7) (μ 1) + (1 - a) * massH (ν 2 + ν 4 + ν 7) (ν 1)) +
          (a * massH (μ 6) (μ 0 + μ 3 + μ 5) + (1 - a) * massH (ν 6) (ν 0 + ν 3 + ν 5)) := by
    ring
  rw [hpos0, hneg1, hdist]
  exact add_le_add hfirst hsecond

lemma fz_uniform : fz (fun _ : Fin 8 => (1 / 8 : ℝ)) = binEntropy (1 / 4) := by
  have hpos : massH (3 / 8) (1 / 8) = (1 / 2) * binEntropy (3 / 4) := by
    rw [massH_eq_bin (3 / 8) (1 / 8) (by norm_num) (by norm_num)]
    norm_num
  have hneg : massH (1 / 8) (3 / 8) = (1 / 2) * binEntropy (1 / 4) := by
    rw [massH_eq_bin (1 / 8) (3 / 8) (by norm_num) (by norm_num)]
    norm_num
  have h34 : (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
  calc
    fz (fun _ : Fin 8 => (1 / 8 : ℝ))
        = massH ((1 / 8 : ℝ) + 1 / 8 + 1 / 8) (1 / 8) +
            massH (1 / 8) ((1 / 8 : ℝ) + 1 / 8 + 1 / 8) := by
      unfold fz
      dsimp only
    _ = massH (3 / 8) (1 / 8) + massH (1 / 8) (3 / 8) := by norm_num
    _ = (1 / 2) * binEntropy (3 / 4) + (1 / 2) * binEntropy (1 / 4) := by rw [hpos, hneg]
    _ = (1 / 2) * binEntropy (1 / 4) + (1 / 2) * binEntropy (1 / 4) := by
      rw [h34, binEntropy_one_sub]
    _ = binEntropy (1 / 4) := by ring

lemma sum_roleFun (μ : Fin 8 → ℝ) :
    ∑ g : Fin 16, roleFun (whichRole g) μ = 4 * (fz μ + fy μ + fx1 μ + fx2 μ) := by
  repeat rw [Fin.sum_univ_succ]
  simp [whichRole, roleFun]
  ring

/-- The sum of the four role entropies is at most `4 h(1/4)`, in nats. -/
theorem four_role_mass_le (μ : Fin 8 → ℝ) (h0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1) :
    fz μ + fy μ + fx1 μ + fx2 μ ≤ 4 * binEntropy (1 / 4) := by
  have hmem : ∀ g : Fin 16, push g μ ∈ nn8 := by
    intro g i
    simpa [push, nn8, Set.mem_ofPred_eq] using h0 _
  have havg : (∑ g : Fin 16, ((1 / 16 : ℝ) • push g μ)) = fun _ => (1 / 8 : ℝ) := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hcoord := sum_push_coord μ hsum j
    have : ∑ g : Fin 16, (1 / 16) * push g μ j = (1 / 16) * ∑ g : Fin 16, push g μ j := by
      simp [Finset.mul_sum]
    linarith
  have hsumw : ∑ g : Fin 16, (1 / 16 : ℝ) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hj := fz_concaveOn.le_map_sum (t := (Finset.univ : Finset (Fin 16)))
      (w := fun _ => (1 / 16 : ℝ)) (p := fun g => push g μ)
      (fun _ _ => by norm_num) hsumw (fun g _ => hmem g)
  have hleft : ∑ g : Fin 16, (1 / 16 : ℝ) * fz (push g μ) =
      (fz μ + fy μ + fx1 μ + fx2 μ) / 4 := by
    have hpush : ∀ g, fz (push g μ) = roleFun (whichRole g) μ := fun g => fz_push g μ
    simp only [hpush]
    have hmul : ∑ g : Fin 16, (1 / 16) * roleFun (whichRole g) μ =
        (1 / 16) * ∑ g : Fin 16, roleFun (whichRole g) μ := by
      simp [Finset.mul_sum]
    rw [hmul, sum_roleFun]
    ring
  have hright : fz (∑ g : Fin 16, (1 / 16 : ℝ) • push g μ) = binEntropy (1 / 4) := by
    rw [havg, fz_uniform]
  -- `hj` is `∑ w • fz(push) ≤ fz(∑ w • push)`.
  have hj' : ∑ g : Fin 16, (1 / 16 : ℝ) * fz (push g μ) ≤ binEntropy (1 / 4) := by
    have hstep : ∑ g : Fin 16, (1 / 16 : ℝ) * fz (push g μ) ≤
        fz (∑ g : Fin 16, (1 / 16 : ℝ) • push g μ) := by
      simpa [smul_eq_mul] using hj
    exact hstep.trans_eq hright
  linarith

end

end BinaryThree

namespace BinaryThree

open Finset

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

def reorder (σ : Fin 4 → Fin 4) (q : Quad N) : Quad N := fun i => q (σ i)

/-- Move `y` into the anchor slot.  The signed difference is unchanged. -/
def permY : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

/-- Move `x₁` into the anchor slot.  The signed difference changes sign. -/
def permX1 : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 0

/-- Move `x₂` into the anchor slot.  The signed difference changes sign. -/
def permX2 : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

def permYInv : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

def permX1Inv : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 1

def permX2Inv : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

lemma permY_left (i : Fin 4) : permY (permYInv i) = i := by fin_cases i <;> rfl

lemma permY_right (i : Fin 4) : permYInv (permY i) = i := by fin_cases i <;> rfl

lemma permX1_left (i : Fin 4) : permX1 (permX1Inv i) = i := by fin_cases i <;> rfl

lemma permX1_right (i : Fin 4) : permX1Inv (permX1 i) = i := by fin_cases i <;> rfl

lemma permX2_left (i : Fin 4) : permX2 (permX2Inv i) = i := by fin_cases i <;> rfl

lemma permX2_right (i : Fin 4) : permX2Inv (permX2 i) = i := by fin_cases i <;> rfl

lemma reorder_cancel {σ τ : Fin 4 → Fin 4} (h : ∀ i, τ (σ i) = i) (q : Quad N) :
    reorder σ (reorder τ q) = q := by
  ext i j
  simp [reorder, h i]

lemma coordDiff_permY (q : Quad N) (j : Fin N) :
    coordDiff (reorder permY q) j = coordDiff q j := by
  unfold coordDiff reorder permY
  simp
  ring

lemma coordDiff_permX1 (q : Quad N) (j : Fin N) :
    coordDiff (reorder permX1 q) j = -coordDiff q j := by
  unfold coordDiff reorder permX1
  simp
  ring

lemma coordDiff_permX2 (q : Quad N) (j : Fin N) :
    coordDiff (reorder permX2 q) j = -coordDiff q j := by
  unfold coordDiff reorder permX2
  simp
  ring

lemma nondeg_permY {q : Quad N} : nondeg (reorder permY q) ↔ nondeg q := by
  unfold nondeg reorder permY
  simp
  tauto

lemma nondeg_permX1 {q : Quad N} : nondeg (reorder permX1 q) ↔ nondeg q := by
  unfold nondeg reorder permX1
  simp
  tauto

lemma nondeg_permX2 {q : Quad N} : nondeg (reorder permX2 q) ↔ nondeg q := by
  unfold nondeg reorder permX2
  simp
  tauto

lemma memCode_reorder {σ : Fin 4 → Fin 4} {C : Finset (Word N)} {q : Quad N}
    (hσ : ∀ i, ∃ k, σ k = i) :
    memCode C (reorder σ q) ↔ memCode C q := by
  constructor
  · intro h i
    obtain ⟨k, hk⟩ := hσ i
    have := h k
    simpa [reorder, hk] using this
  · intro h i
    simpa [reorder] using h (σ i)

lemma memCode_permY {C : Finset (Word N)} {q : Quad N} :
    memCode C (reorder permY q) ↔ memCode C q :=
  memCode_reorder (fun i => ⟨permYInv i, permY_left i⟩)

lemma memCode_permX1 {C : Finset (Word N)} {q : Quad N} :
    memCode C (reorder permX1 q) ↔ memCode C q :=
  memCode_reorder (fun i => ⟨permX1Inv i, permX1_left i⟩)

lemma memCode_permX2 {C : Finset (Word N)} {q : Quad N} :
    memCode C (reorder permX2 q) ↔ memCode C q :=
  memCode_reorder (fun i => ⟨permX2Inv i, permX2_left i⟩)

/-- Anchor `y`: the fibre of `(y, coordDiff)` has size at most two. -/
theorem card_anchorY_fiber_le_two {C : Finset (Word N)} (hC : IsB3 C)
    (y : Word N) (d : Fin N → ℤ) :
    ((Finset.univ : Finset (Quad N)).filter fun q =>
      memCode C q ∧ nondeg q ∧ q 2 = y ∧ ∀ j, coordDiff q j = d j).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 2 = y ∧ ∀ j, coordDiff q j = d j
  let T := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 3 = y ∧ ∀ j, coordDiff q j = d j
  have hT : T.card ≤ 2 := card_anchorZ_fiber_le_two hC y d
  have hsub : S.image (reorder permY) ⊆ T := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rcases mem_filter.mp hp with ⟨_, hcode, hnd, hy, hd⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    refine ⟨(memCode_permY).mpr hcode, (nondeg_permY).mpr hnd, ?_, ?_⟩
    · simpa [reorder, permY] using hy
    · intro j
      rw [coordDiff_permY]
      exact hd j
  have hinj : Set.InjOn (reorder permY) (S : Set (Quad N)) := by
    intro p hp q hq h
    have hcancel := congrArg (reorder permYInv) h
    simpa [reorder_cancel permY_left] using hcancel
  exact (card_le_card_of_injOn (reorder permY)
    (fun p hp => hsub (mem_image_of_mem _ hp)) hinj).trans hT

/-- Anchor `x₁`. -/
theorem card_anchorX1_fiber_le_two {C : Finset (Word N)} (hC : IsB3 C)
    (x1 : Word N) (d : Fin N → ℤ) :
    ((Finset.univ : Finset (Quad N)).filter fun q =>
      memCode C q ∧ nondeg q ∧ q 0 = x1 ∧ ∀ j, coordDiff q j = d j).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 0 = x1 ∧ ∀ j, coordDiff q j = d j
  let T := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 3 = x1 ∧ ∀ j, coordDiff q j = -d j
  have hT : T.card ≤ 2 := card_anchorZ_fiber_le_two hC x1 (fun j => -d j)
  have hsub : S.image (reorder permX1) ⊆ T := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rcases mem_filter.mp hp with ⟨_, hcode, hnd, hx, hd⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    refine ⟨(memCode_permX1).mpr hcode, (nondeg_permX1).mpr hnd, ?_, ?_⟩
    · simpa [reorder, permX1] using hx
    · intro j
      rw [coordDiff_permX1, hd j]
  have hinj : Set.InjOn (reorder permX1) (S : Set (Quad N)) := by
    intro p hp q hq h
    have hcancel := congrArg (reorder permX1Inv) h
    simpa [reorder_cancel permX1_left] using hcancel
  exact (card_le_card_of_injOn (reorder permX1)
    (fun p hp => hsub (mem_image_of_mem _ hp)) hinj).trans hT

/-- Anchor `x₂`. -/
theorem card_anchorX2_fiber_le_two {C : Finset (Word N)} (hC : IsB3 C)
    (x2 : Word N) (d : Fin N → ℤ) :
    ((Finset.univ : Finset (Quad N)).filter fun q =>
      memCode C q ∧ nondeg q ∧ q 1 = x2 ∧ ∀ j, coordDiff q j = d j).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 1 = x2 ∧ ∀ j, coordDiff q j = d j
  let T := (Finset.univ : Finset (Quad N)).filter fun q =>
    memCode C q ∧ nondeg q ∧ q 3 = x2 ∧ ∀ j, coordDiff q j = -d j
  have hT : T.card ≤ 2 := card_anchorZ_fiber_le_two hC x2 (fun j => -d j)
  have hsub : S.image (reorder permX2) ⊆ T := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rcases mem_filter.mp hp with ⟨_, hcode, hnd, hx, hd⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    refine ⟨(memCode_permX2).mpr hcode, (nondeg_permX2).mpr hnd, ?_, ?_⟩
    · simpa [reorder, permX2] using hx
    · intro j
      rw [coordDiff_permX2, hd j]
  have hinj : Set.InjOn (reorder permX2) (S : Set (Quad N)) := by
    intro p hp q hq h
    have hcancel := congrArg (reorder permX2Inv) h
    simpa [reorder_cancel permX2_left] using hcancel
  exact (card_le_card_of_injOn (reorder permX2)
    (fun p hp => hsub (mem_image_of_mem _ hp)) hinj).trans hT

end BinaryThree

noncomputable section

namespace BinaryThree

open Finset Real

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

/-- Number of coordinates where `a j = 1`. -/
def countOnes {N : ℕ} (a : Fin N → Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin N => a j = 1).card

/-- Nondegenerate code quadruples with absolute difference pattern `a`. -/
def quadOfPattern {N : ℕ} (C : Finset (Word N)) (a : Fin N → Fin 3) : Finset (Quad N) :=
  Finset.univ.filter fun q : Quad N => memCode C q ∧ nondeg q ∧ absPattern q = a

/-- Anchor word slot for role `r : Fin 4` (`0 ↦ z`, `1 ↦ y`, `2 ↦ x₁`, `3 ↦ x₂`). -/
def anchorSlot : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 1

/-- The anchor-and-difference map for role `r`. -/
def anchorMap {N : ℕ} (r : Fin 4) (q : Quad N) : Word N × (Fin N → ℤ) :=
  (q (anchorSlot r), coordDiff q)

lemma card_anchorMap_fiber_le_two {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    (a : Fin N → Fin 3) (r : Fin 4) (y : Word N × (Fin N → ℤ)) :
    ((quadOfPattern C a).filter fun q => anchorMap r q = y).card ≤ 2 := by
  have hsub : ((quadOfPattern C a).filter fun q => anchorMap r q = y) ⊆
      (Finset.univ : Finset (Quad N)).filter fun q =>
        memCode C q ∧ nondeg q ∧ q (anchorSlot r) = y.1 ∧ ∀ j, coordDiff q j = y.2 j := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqQ, hmap⟩
    rcases mem_filter.mp hqQ with ⟨_, hcode, hnd, _⟩
    refine mem_filter.mpr ⟨mem_univ _, hcode, hnd, ?_, ?_⟩
    · exact congrArg Prod.fst hmap
    · intro j
      exact congrFun (congrArg Prod.snd hmap) j
  refine (card_le_card hsub).trans ?_
  fin_cases r
  · exact card_anchorZ_fiber_le_two hC y.1 y.2
  · exact card_anchorY_fiber_le_two hC y.1 y.2
  · exact card_anchorX1_fiber_le_two hC y.1 y.2
  · exact card_anchorX2_fiber_le_two hC y.1 y.2

/-! ### Bit-pattern arithmetic at a single coordinate -/

private def bitDiff (p : Fin 4 → Bool) : ℤ :=
  (p 0).toNat + (p 1).toNat - (p 2).toNat - (p 3).toNat

private lemma coordDiff_eq_bitDiff {N : ℕ} (q : Quad N) (j : Fin N) :
    coordDiff q j = bitDiff (fun i => q i j) := rfl

private lemma bitDiff_eq_zero_of_abs_zero (p : Fin 4 → Bool) (h : (bitDiff p).natAbs = 0) :
    bitDiff p = 0 := Int.natAbs_eq_zero.mp h

private lemma bitDiff_eq_of_abs_two (r : Fin 4) (p p' : Fin 4 → Bool)
    (hp : (bitDiff p).natAbs = 2) (hp' : (bitDiff p').natAbs = 2)
    (hanc : p (anchorSlot r) = p' (anchorSlot r)) :
    bitDiff p = bitDiff p' := by
  unfold bitDiff at hp hp' ⊢
  have h0 := bool_toNat_le_one (p 0)
  have h1 := bool_toNat_le_one (p 1)
  have h2 := bool_toNat_le_one (p 2)
  have h3 := bool_toNat_le_one (p 3)
  have g0 := bool_toNat_le_one (p' 0)
  have g1 := bool_toNat_le_one (p' 1)
  have g2 := bool_toNat_le_one (p' 2)
  have g3 := bool_toNat_le_one (p' 3)
  fin_cases r <;> simp only [anchorSlot] at hanc <;>
    have hanc' : (p _).toNat = (p' _).toNat := congrArg Bool.toNat hanc <;> omega

private lemma pat8_indexOfEncode (p : Fin 4 → Bool) (h : (bitDiff p).natAbs = 1) :
    pat8 (indexOfEncode (encode4 p)) = p := by
  have hp_eq : p = bit4 (p 0) (p 1) (p 2) (p 3) := by
    funext i; fin_cases i <;> rfl
  rw [hp_eq] at h ⊢
  revert h
  generalize p 0 = a0, p 1 = a1, p 2 = a2, p 3 = a3
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

private def roleSign (r : Fin 4) : ℤ :=
  if r = 0 ∨ r = 1 then 1 else -1

private lemma pat8_anchor_diff_classify (r : Fin 4) (k : Fin 8) :
    (pat8 k (anchorSlot r) = false ∧ bitDiff (pat8 k) = roleSign r ↔ k ∈ rolePos0 r) ∧
    (pat8 k (anchorSlot r) = false ∧ bitDiff (pat8 k) = -roleSign r ↔ k ∈ roleNeg0 r) ∧
    (pat8 k (anchorSlot r) = true ∧ bitDiff (pat8 k) = roleSign r ↔ k ∈ rolePos1 r) ∧
    (pat8 k (anchorSlot r) = true ∧ bitDiff (pat8 k) = -roleSign r ↔ k ∈ roleNeg1 r) := by
  fin_cases r <;> fin_cases k <;> decide

private lemma pat8_bitDiff_cases (k : Fin 8) :
    bitDiff (pat8 k) = 1 ∨ bitDiff (pat8 k) = -1 := by
  fin_cases k <;> decide

private lemma roleFun_eq_massH (r : Fin 4) (μ : Fin 8 → ℝ) :
    roleFun r μ =
      massH (∑ k ∈ rolePos0 r, μ k) (∑ k ∈ roleNeg0 r, μ k) +
      massH (∑ k ∈ rolePos1 r, μ k) (∑ k ∈ roleNeg1 r, μ k) := by
  fin_cases r <;> simp [roleFun, fz, fy, fx1, fx2, sum_rolePos0, sum_roleNeg0,
    sum_rolePos1, sum_roleNeg1]

/-! ### Conditional entropy identity for a binary variable -/

private lemma neg_mul_blog_pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(a * blog (a / (a + b)) + b * blog (b / (a + b))) = massH a b / log 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · simp [massH_zero_zero]
    · simp [massH_zero_left, div_self hb0.ne']
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · simp [massH_zero_right, div_self ha0.ne']
    · have hS : 0 < a + b := by linarith
      unfold blog massH
      rw [negMulLog_def]
      dsimp only
      rw [log_div ha0.ne' hS.ne', log_div hb0.ne' hS.ne']
      field_simp [log_two_pos.ne']
      ring

private lemma blog_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    blog (∏ i ∈ s, f i) = ∑ i ∈ s, blog (f i) := by
  unfold blog
  rw [log_prod (fun i hi => (hf i hi).ne'), sum_div_const]

/-! ### Core per-role entropy bound via Gibbs' inequality -/

private lemma role_entropy_bound {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    (a : Fin N → Fin 3) (hQ : (quadOfPattern C a).Nonempty) (r : Fin 4) :
    blog ((quadOfPattern C a).card : ℝ) ≤
      1 + blog (C.card : ℝ) +
        ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          roleFun r (pushMass (quadOfPattern C a)
            (fun _ => 1 / ((quadOfPattern C a).card : ℝ))
            (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2 := by
  set Q := quadOfPattern C a
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr hQ
  obtain ⟨q0, hq0⟩ := hQ
  have hCne : C.Nonempty := ⟨q0 0, (mem_filter.mp hq0).2.1 0⟩
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hCne
  let ν : Quad N → ℝ := fun _ => 1 / (Q.card : ℝ)
  have hν0 : ∀ q ∈ Q, 0 ≤ ν q := fun _ _ => div_nonneg zero_le_one hQpos.le
  have hνpos : ∀ q ∈ Q, 0 < ν q := fun _ _ => div_pos one_pos hQpos
  have hνsum : ∑ q ∈ Q, ν q = 1 := by
    simp only [ν, sum_const, nsmul_eq_mul]
    field_simp
  have hshQ : shannon Q ν = blog (Q.card : ℝ) := by
    unfold shannon
    have hpt : ∀ q ∈ Q, hbit (ν q) = blog (Q.card : ℝ) / (Q.card : ℝ) := by
      intro q _
      rw [hbit_eq_neg_mul_blog]
      simp only [ν, blog, log_div one_ne_zero hQpos.ne', log_one, zero_sub]
      ring
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
    field_simp
  -- Step 1: anchorMap r is at most 2-to-1 on Q
  set S := Q.image (anchorMap r)
  let P := pushMass Q ν (anchorMap r)
  have hstep1 : blog (Q.card : ℝ) ≤ shannon S P + 1 := by
    rw [← hshQ]
    exact shannon_of_fiber_card_le_two Q ν (anchorMap r) hν0 hνsum
      (card_anchorMap_fiber_le_two hC a r)
  -- Step 2: product conditional weight for Gibbs' inequality
  let jointM (j : Fin N) (b : Bool) (d : ℤ) : ℝ :=
    pushMass Q ν (fun q => (q (anchorSlot r) j, coordDiff q j)) (b, d)
  let bitM (j : Fin N) (b : Bool) : ℝ :=
    pushMass Q ν (fun q => q (anchorSlot r) j) b
  let condP (j : Fin N) (b : Bool) (d : ℤ) : ℝ :=
    if bitM j b = 0 then 0 else jointM j b d / bitM j b
  let w (p : Word N × (Fin N → ℤ)) : ℝ :=
    (1 / (C.card : ℝ)) * ∏ j : Fin N, condP j (p.1 j) (p.2 j)
  have hjoint_nn : ∀ j b d, 0 ≤ jointM j b d :=
    fun j b d => pushMass_nonneg Q ν _ hν0 (b, d)
  have hbit_nn : ∀ j b, 0 ≤ bitM j b :=
    fun j b => pushMass_nonneg Q ν _ hν0 b
  have hcond_nn : ∀ j b d, 0 ≤ condP j b d := by
    intro j b d
    dsimp only [condP]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hjoint_nn j b d) (hbit_nn j b)
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (div_nonneg zero_le_one hCpos.le) (prod_nonneg fun j _ => hcond_nn j _ _)
  -- Support positivity: every p ∈ S has w p > 0
  have hcond_pos_of_mem : ∀ q ∈ Q, ∀ j, 0 < condP j (q (anchorSlot r) j) (coordDiff q j) := by
    intro q hq j
    have hjm : 0 < jointM j (q (anchorSlot r) j) (coordDiff q j) :=
      (hνpos q hq).trans_le (pushMass_le_of_mem Q ν
        (fun q' => (q' (anchorSlot r) j, coordDiff q' j)) hν0 hq)
    have hbm : 0 < bitM j (q (anchorSlot r) j) :=
      (hνpos q hq).trans_le (pushMass_le_of_mem Q ν
        (fun q' => q' (anchorSlot r) j) hν0 hq)
    dsimp only [condP]
    rw [ite_eq_right hbm.ne']
    exact div_pos hjm hbm
  have hw_pos : ∀ p ∈ S, 0 < w p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact mul_pos (div_pos one_pos hCpos)
      (prod_pos fun j _ => hcond_pos_of_mem q hq j)
  -- Sum of w over S is at most 1 (and positive)
  let domD (j : Fin N) : Finset ℤ := {-(a j : ℤ), (a j : ℤ)}
  have hjoint_sum : ∀ j b, ∑ d ∈ domD j, jointM j b d = bitM j b := by
    intro j b
    dsimp only [jointM, bitM, pushMass]
    rw [← sum_biUnion]
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [mem_biUnion, mem_filter, domD, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨d, _, hqQ, hqb, _⟩
        exact ⟨hqQ, hqb⟩
      · rintro ⟨hqQ, hqb⟩
        have habs : (coordDiff q j).natAbs = (a j).val := by
          have haq := (mem_filter.mp hqQ).2.2.2
          have := congrFun haq j
          exact congrArg Fin.val this
        have hcases : coordDiff q j = -(a j : ℤ) ∨ coordDiff q j = (a j : ℤ) := by
          rcases Int.natAbs_eq (coordDiff q j) with h | h
          · right; omega
          · left; omega
        exact ⟨coordDiff q j, hcases, hqQ, hqb, rfl⟩
    · intro d1 _ d2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have e1 := (mem_filter.mp hq1).2
      have e2 := (mem_filter.mp hq2).2
      exact hne ((congrArg Prod.snd e1).symm.trans (congrArg Prod.snd e2))
  have hcond_sum_le : ∀ j b, ∑ d ∈ domD j, condP j b d ≤ 1 := by
    intro j b
    dsimp only [condP]
    split_ifs with h0
    · simp
    · rw [sum_div_const, hjoint_sum j b, div_self h0]
  have hS_sub : S ⊆ C ×ˢ Fintype.piFinset domD := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    rcases mem_filter.mp hq with ⟨_, hcode, _, haq⟩
    refine mem_product.mpr ⟨hcode (anchorSlot r), Fintype.mem_piFinset.mpr fun j => ?_⟩
    have habs : (coordDiff q j).natAbs = (a j).val := congrArg Fin.val (congrFun haq j)
    dsimp only [anchorMap]
    simp only [domD, mem_insert, mem_singleton]
    rcases Int.natAbs_eq (coordDiff q j) with h | h <;> omega
  have hZ_le : ∑ p ∈ S, w p ≤ 1 := by
    calc
      ∑ p ∈ S, w p ≤ ∑ p ∈ C ×ˢ Fintype.piFinset domD, w p :=
        sum_le_sum_of_subset_of_nonneg hS_sub (fun p _ _ => hw_nn p)
      _ = ∑ x ∈ C, ∑ d ∈ Fintype.piFinset domD,
            (1 / (C.card : ℝ)) * ∏ j : Fin N, condP j (x j) (d j) := by
          rw [sum_product]
      _ = (1 / (C.card : ℝ)) * ∑ x ∈ C,
            ∑ d ∈ Fintype.piFinset domD, ∏ j : Fin N, condP j (x j) (d j) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => (mul_sum _ _ _).symm
      _ = (1 / (C.card : ℝ)) * ∑ x ∈ C,
            ∏ j : Fin N, ∑ dj ∈ domD j, condP j (x j) dj := by
          congr 1
          refine sum_congr rfl fun x _ => (Finset.prod_univ_sum domD (fun j dj => condP j (x j) dj)).symm
      _ ≤ (1 / (C.card : ℝ)) * ∑ _x ∈ C, (1 : ℝ) := by
          gcongr with x _
          have hple : ∀ s : Finset (Fin N), ∏ j ∈ s, ∑ dj ∈ domD j, condP j (x j) dj ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [prod_insert hj]
              have hnn : 0 ≤ ∑ dj ∈ domD j, condP j (x j) dj :=
                sum_nonneg fun dj _ => hcond_nn j (x j) dj
              have hle1 : ∑ dj ∈ domD j, condP j (x j) dj ≤ 1 := hcond_sum_le j (x j)
              have ih0 : 0 ≤ ∏ k ∈ s, ∑ dj ∈ domD k, condP k (x k) dj :=
                prod_nonneg fun k _ => sum_nonneg fun dj _ => hcond_nn k (x k) dj
              nlinarith
          exact hple Finset.univ
      _ = 1 := by
          simp [sum_const, nsmul_eq_mul]
          field_simp [hCpos.ne']
  have hZ_pos : 0 < ∑ p ∈ S, w p :=
    sum_pos hw_pos ⟨anchorMap r q0, mem_image_of_mem _ hq0⟩
  -- Apply Gibbs' inequality
  have hP0 : ∀ p ∈ S, 0 ≤ P p := fun p _ => pushMass_nonneg Q ν (anchorMap r) hν0 p
  have hPsum : ∑ p ∈ S, P p = 1 := by
    dsimp only [S, P]
    rw [sum_pushMass, hνsum]
  have hgibbs := shannon_gibbs S P w hP0 hPsum (fun p _ => hw_nn p)
    (fun p hp => Or.inr (hw_pos p hp)) hZ_pos
  have hblogZ : blog (∑ p ∈ S, w p) ≤ 0 := by
    calc blog (∑ p ∈ S, w p) ≤ blog 1 := blog_mono hZ_pos hZ_le
      _ = 0 := blog_one
  -- Expand ∑ p ∈ S, P p * blog (w p)
  have hexp_w : ∑ p ∈ S, P p * blog (w p) =
      -blog (C.card : ℝ) +
        ∑ j : Fin N, ∑ q ∈ Q, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j)) := by
    have hpt : ∀ p ∈ S, P p * blog (w p) =
        P p * (-blog (C.card : ℝ)) +
          ∑ j : Fin N, P p * blog (condP j (p.1 j) (p.2 j)) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have hprod_pos : 0 < ∏ j : Fin N, condP j (q (anchorSlot r) j) (coordDiff q j) :=
        prod_pos fun j _ => hcond_pos_of_mem q hq j
      have hblogw : blog (w (anchorMap r q)) =
          -blog (C.card : ℝ) +
            ∑ j : Fin N, blog (condP j (q (anchorSlot r) j) (coordDiff q j)) := by
        dsimp only [w, anchorMap]
        rw [blog_mul (div_pos one_pos hCpos).ne' hprod_pos.ne',
          blog_prod_pos _ _ (fun j _ => hcond_pos_of_mem q hq j)]
        congr 1
        unfold blog
        rw [log_div one_ne_zero hCpos.ne', log_one, zero_sub, neg_div]
      rw [hblogw, mul_add, mul_sum]
      rfl
    rw [sum_congr rfl hpt, sum_add_distrib, ← sum_mul, hPsum, one_mul, sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    dsimp only [S, P, pushMass]
    have hfib : ∀ p ∈ Q.image (anchorMap r),
        (∑ q ∈ Q with anchorMap r q = p, ν q) * blog (condP j (p.1 j) (p.2 j)) =
          ∑ q ∈ Q with anchorMap r q = p, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j)) := by
      intro p _
      rw [sum_mul]
      refine sum_congr rfl fun q hq => ?_
      have heq := (mem_filter.mp hq).2
      have h1 : q (anchorSlot r) = p.1 := congrArg Prod.fst heq
      have h2 : coordDiff q = p.2 := congrArg Prod.snd heq
      rw [h1, h2]
    rw [sum_congr rfl hfib]
    exact sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem (anchorMap r) hq) _
  -- Evaluate each coordinate j
  have hcoord : ∀ j : Fin N,
      -(∑ q ∈ Q, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j))) =
        if a j = 1 then
          roleFun r (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2
        else 0 := by
    intro j
    have haj : (a j).val = 0 ∨ (a j).val = 1 ∨ (a j).val = 2 := by omega
    rcases haj with h0 | h1 | h2
    · have hne1 : a j ≠ 1 := by intro h; rw [h] at h0; simp at h0
      rw [ite_eq_right hne1]
      have hzero : ∀ q ∈ Q, blog (condP j (q (anchorSlot r) j) (coordDiff q j)) = 0 := by
        intro q hq
        have hbm : 0 < bitM j (q (anchorSlot r) j) :=
          (hνpos q hq).trans_le (pushMass_le_of_mem Q ν (fun q' => q' (anchorSlot r) j) hν0 hq)
        have heq_mass : jointM j (q (anchorSlot r) j) (coordDiff q j) = bitM j (q (anchorSlot r) j) := by
          dsimp only [jointM, bitM, pushMass]
          refine sum_congr ?_ (fun _ _ => rfl)
          ext q'
          simp only [mem_filter, Prod.mk.injEq, and_congr_right_iff]
          intro hq'
          have hdq : coordDiff q j = 0 := by
            rw [coordDiff_eq_bitDiff]
            apply bitDiff_eq_zero_of_abs_zero
            have := congrArg Fin.val (congrFun (mem_filter.mp hq).2.2.2 j)
            exact this.trans h0
          have hdq' : coordDiff q' j = 0 := by
            rw [coordDiff_eq_bitDiff]
            apply bitDiff_eq_zero_of_abs_zero
            have := congrArg Fin.val (congrFun (mem_filter.mp hq').2.2.2 j)
            exact this.trans h0
          simp [hdq, hdq']
        dsimp only [condP]
        rw [ite_eq_right hbm.ne', heq_mass, div_self hbm.ne', blog_one]
      have : ∑ q ∈ Q, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j)) = 0 :=
        sum_eq_zero fun q hq => by rw [hzero q hq, mul_zero]
      linarith
    · have ha1 : a j = 1 := Fin.ext h1
      rw [ite_eq_left ha1]
      let enc (q : Quad N) : Fin 8 := indexOfEncode (encode4 (fun i => q i j))
      let μ : Fin 8 → ℝ := pushMass Q ν enc
      have hμ0 : ∀ k, 0 ≤ μ k := fun k => pushMass_nonneg Q ν enc hν0 k
      have hpat : ∀ q ∈ Q, pat8 (enc q) = fun i => q i j := fun q hq =>
        pat8_indexOfEncode (fun i => q i j)
          ((congrArg Fin.val (congrFun (mem_filter.mp hq).2.2.2 j)).trans h1)
      have hjoint_eq : ∀ b : Bool, ∀ d : ℤ, d = 1 ∨ d = -1 →
          jointM j b d = ∑ k ∈ (Finset.univ : Finset (Fin 8)).filter
            (fun k => pat8 k (anchorSlot r) = b ∧ bitDiff (pat8 k) = d), μ k := by
        intro b d _
        dsimp only [jointM, μ, pushMass]
        rw [← sum_biUnion]
        · refine sum_congr ?_ (fun _ _ => rfl)
          ext q
          simp only [mem_filter, mem_biUnion, mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨hqQ, hqb, hqd⟩
            refine ⟨enc q, ⟨?_, ?_⟩, hqQ, rfl⟩
            · rw [hpat q hqQ]; exact hqb
            · rw [hpat q hqQ]; exact hqd
          · rintro ⟨k, ⟨hkb, hkd⟩, hqQ, rfl⟩
            refine ⟨hqQ, ?_, ?_⟩
            · rw [← hkb, hpat q hqQ]
            · rw [coordDiff_eq_bitDiff, ← hpat q hqQ, hkd]
        · intro k1 _ k2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          exact hne ((mem_filter.mp hq1).2.symm.trans (mem_filter.mp hq2).2)
      -- Express jointM for the four (b, d) pairs in terms of rolePos0/Neg0/Pos1/Neg1
      have hP0_eq : jointM j false (roleSign r) = ∑ k ∈ rolePos0 r, μ k := by
        rw [hjoint_eq false (roleSign r) (by fin_cases r <;> decide)]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp [(pat8_anchor_diff_classify r k).1]
      have hN0_eq : jointM j false (-roleSign r) = ∑ k ∈ roleNeg0 r, μ k := by
        rw [hjoint_eq false (-roleSign r) (by fin_cases r <;> decide)]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp [(pat8_anchor_diff_classify r k).2.1]
      have hP1_eq : jointM j true (roleSign r) = ∑ k ∈ rolePos1 r, μ k := by
        rw [hjoint_eq true (roleSign r) (by fin_cases r <;> decide)]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp [(pat8_anchor_diff_classify r k).2.2.1]
      have hN1_eq : jointM j true (-roleSign r) = ∑ k ∈ roleNeg1 r, μ k := by
        rw [hjoint_eq true (-roleSign r) (by fin_cases r <;> decide)]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp [(pat8_anchor_diff_classify r k).2.2.2]
      have hmass_symm0 : massH (jointM j false (roleSign r)) (jointM j false (-roleSign r)) =
          massH (jointM j false 1) (jointM j false (-1)) := by
        fin_cases r <;> simp [roleSign, massH_comm]
      have hmass_symm1 : massH (jointM j true (roleSign r)) (jointM j true (-roleSign r)) =
          massH (jointM j true 1) (jointM j true (-1)) := by
        fin_cases r <;> simp [roleSign, massH_comm]
      have hB0_eq : bitM j false = jointM j false 1 + jointM j false (-1) := by
        have h := hjoint_sum j false
        have hdom : domD j = {-1, 1} := by simp [domD, ha1]
        rw [hdom, sum_pair (by decide : (-1 : ℤ) ≠ 1)] at h
        linarith
      have hB1_eq : bitM j true = jointM j true 1 + jointM j true (-1) := by
        have h := hjoint_sum j true
        have hdom : domD j = {-1, 1} := by simp [domD, ha1]
        rw [hdom, sum_pair (by decide : (-1 : ℤ) ≠ 1)] at h
        linarith
      -- Group the Q sum by (q (anchorSlot r) j, coordDiff q j) ∈ {false, true} × {-1, 1}
      let pairF (q : Quad N) : Bool × ℤ := (q (anchorSlot r) j, coordDiff q j)
      have hmaps : ∀ q ∈ Q, pairF q ∈ ({(false, 1), (false, -1), (true, 1), (true, -1)} : Finset (Bool × ℤ)) := by
        intro q hq
        have hd : coordDiff q j = 1 ∨ coordDiff q j = -1 := by
          rw [coordDiff_eq_bitDiff, ← hpat q hq]
          exact pat8_bitDiff_cases (enc q)
        cases hb : q (anchorSlot r) j <;> rcases hd with hd | hd <;> simp [pairF, hb, hd]
      have hgroup : ∑ q ∈ Q, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j)) =
          jointM j false 1 * blog (condP j false 1) +
          jointM j false (-1) * blog (condP j false (-1)) +
          jointM j true 1 * blog (condP j true 1) +
          jointM j true (-1) * blog (condP j true (-1)) := by
        rw [← sum_fiberwise_of_maps_to hmaps]
        have hfib : ∀ bd : Bool × ℤ,
            ∑ q ∈ Q with pairF q = bd, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j)) =
              jointM j bd.1 bd.2 * blog (condP j bd.1 bd.2) := by
          intro bd
          dsimp only [jointM, pushMass]
          rw [sum_mul]
          refine sum_congr rfl fun q hq => ?_
          have heq := (mem_filter.mp hq).2
          have h1 : q (anchorSlot r) j = bd.1 := congrArg Prod.fst heq
          have h2 : coordDiff q j = bd.2 := congrArg Prod.snd heq
          rw [h1, h2]
        simp_rw [hfib]
        simp [sum_insert, sum_singleton, add_assoc]
      have hterm0 : -(jointM j false 1 * blog (condP j false 1) +
          jointM j false (-1) * blog (condP j false (-1))) =
          massH (jointM j false 1) (jointM j false (-1)) / log 2 := by
        have hc1 : jointM j false 1 * blog (condP j false 1) =
            jointM j false 1 * blog (jointM j false 1 / (jointM j false 1 + jointM j false (-1))) := by
          dsimp only [condP]
          rw [← hB0_eq]
          by_cases hbz : bitM j false = 0
          · have h1z : jointM j false 1 = 0 := by linarith [hjoint_nn j false 1, hjoint_nn j false (-1)]
            simp [hbz, h1z]
          · simp [hbz]
        have hc2 : jointM j false (-1) * blog (condP j false (-1)) =
            jointM j false (-1) * blog (jointM j false (-1) / (jointM j false 1 + jointM j false (-1))) := by
          dsimp only [condP]
          rw [← hB0_eq]
          by_cases hbz : bitM j false = 0
          · have h2z : jointM j false (-1) = 0 := by linarith [hjoint_nn j false 1, hjoint_nn j false (-1)]
            simp [hbz, h2z]
          · simp [hbz]
        rw [hc1, hc2]
        exact neg_mul_blog_pair _ _ (hjoint_nn j false 1) (hjoint_nn j false (-1))
      have hterm1 : -(jointM j true 1 * blog (condP j true 1) +
          jointM j true (-1) * blog (condP j true (-1))) =
          massH (jointM j true 1) (jointM j true (-1)) / log 2 := by
        have hc1 : jointM j true 1 * blog (condP j true 1) =
            jointM j true 1 * blog (jointM j true 1 / (jointM j true 1 + jointM j true (-1))) := by
          dsimp only [condP]
          rw [← hB1_eq]
          by_cases hbz : bitM j true = 0
          · have h1z : jointM j true 1 = 0 := by linarith [hjoint_nn j true 1, hjoint_nn j true (-1)]
            simp [hbz, h1z]
          · simp [hbz]
        have hc2 : jointM j true (-1) * blog (condP j true (-1)) =
            jointM j true (-1) * blog (jointM j true (-1) / (jointM j true 1 + jointM j true (-1))) := by
          dsimp only [condP]
          rw [← hB1_eq]
          by_cases hbz : bitM j true = 0
          · have h2z : jointM j true (-1) = 0 := by linarith [hjoint_nn j true 1, hjoint_nn j true (-1)]
            simp [hbz, h2z]
          · simp [hbz]
        rw [hc1, hc2]
        exact neg_mul_blog_pair _ _ (hjoint_nn j true 1) (hjoint_nn j true (-1))
      rw [hgroup, roleFun_eq_massH, ← hP0_eq, ← hN0_eq, ← hP1_eq, ← hN1_eq,
        hmass_symm0, hmass_symm1, add_div]
      linarith [hterm0, hterm1]
    · have hne1 : a j ≠ 1 := by intro h; rw [h] at h2; simp at h2
      rw [ite_eq_right hne1]
      have hzero : ∀ q ∈ Q, blog (condP j (q (anchorSlot r) j) (coordDiff q j)) = 0 := by
        intro q hq
        have hbm : 0 < bitM j (q (anchorSlot r) j) :=
          (hνpos q hq).trans_le (pushMass_le_of_mem Q ν (fun q' => q' (anchorSlot r) j) hν0 hq)
        have heq_mass : jointM j (q (anchorSlot r) j) (coordDiff q j) = bitM j (q (anchorSlot r) j) := by
          dsimp only [jointM, bitM, pushMass]
          refine sum_congr ?_ (fun _ _ => rfl)
          ext q'
          simp only [mem_filter, Prod.mk.injEq, and_congr_right_iff]
          intro hq'
          constructor
          · exact fun h => h.1
          · intro hanc
            refine ⟨hanc, ?_⟩
            have hq2 : (bitDiff (fun i => q i j)).natAbs = 2 :=
              (congrArg Fin.val (congrFun (mem_filter.mp hq).2.2.2 j)).trans h2
            have hq'2 : (bitDiff (fun i => q' i j)).natAbs = 2 :=
              (congrArg Fin.val (congrFun (mem_filter.mp hq').2.2.2 j)).trans h2
            exact bitDiff_eq_of_abs_two r (fun i => q' i j) (fun i => q i j) hq'2 hq2 hanc
        dsimp only [condP]
        rw [ite_eq_right hbm.ne', heq_mass, div_self hbm.ne', blog_one]
      have : ∑ q ∈ Q, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j)) = 0 :=
        sum_eq_zero fun q hq => by rw [hzero q hq, mul_zero]
      linarith
  -- Combine hstep1, hgibbs, hblogZ, hexp_w, hcoord
  have hsum_neg : -(∑ j : Fin N, ∑ q ∈ Q, ν q * blog (condP j (q (anchorSlot r) j) (coordDiff q j))) =
      ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
        roleFun r (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2 := by
    rw [← sum_neg_distrib]
    simp_rw [hcoord, sum_ite, sum_const_zero, add_zero]
  linarith [hstep1, hgibbs, hblogZ, hexp_w, hsum_neg]

/-- **Kernel-free Step (iv) of Theorem DK.** For every binary `B₃` code `C` and every
absolute difference pattern `a : Fin N → Fin 3`, the number of nondegenerate quadruples
with `|x₁ + x₂ - y - z| = a` is at most `2 |C| c^{n₁(a)}`. -/
theorem card_quadOfPattern_le {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    (a : Fin N → Fin 3) :
    ((quadOfPattern C a).card : ℝ) ≤ 2 * (C.card : ℝ) * cEnt ^ (countOnes a) := by
  by_cases hQ : (quadOfPattern C a).Nonempty
  · set Q := quadOfPattern C a
    have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr hQ
    obtain ⟨q0, hq0⟩ := hQ
    have hCne : C.Nonempty := ⟨q0 0, (mem_filter.mp hq0).2.1 0⟩
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hCne
    let ν : Quad N → ℝ := fun _ => 1 / (Q.card : ℝ)
    have hν0 : ∀ q ∈ Q, 0 ≤ ν q := fun _ _ => div_nonneg zero_le_one hQpos.le
    have hνsum : ∑ q ∈ Q, ν q = 1 := by
      simp only [ν, sum_const, nsmul_eq_mul]
      field_simp
    have h0 := role_entropy_bound hC a ⟨q0, hq0⟩ 0
    have h1 := role_entropy_bound hC a ⟨q0, hq0⟩ 1
    have h2 := role_entropy_bound hC a ⟨q0, hq0⟩ 2
    have h3 := role_entropy_bound hC a ⟨q0, hq0⟩ 3
    have hsum_roles :
        ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          (roleFun 0 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 1 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 2 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 3 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j))))) / log 2 ≤
        (countOnes a : ℝ) * (4 * binEntropy (1 / 4) / log 2) := by
      have hpt : ∀ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          (roleFun 0 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 1 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 2 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 3 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j))))) / log 2 ≤
          4 * binEntropy (1 / 4) / log 2 := by
        intro j _
        let enc (q : Quad N) : Fin 8 := indexOfEncode (encode4 (fun i => q i j))
        let μ : Fin 8 → ℝ := pushMass Q ν enc
        have hμ0 : ∀ k, 0 ≤ μ k := fun k => pushMass_nonneg Q ν enc hν0 k
        have hμsum : ∑ k : Fin 8, μ k = 1 := by
          have hsub : Q.image enc ⊆ Finset.univ := subset_univ _
          have hzero : ∀ k ∈ (Finset.univ : Finset (Fin 8)), k ∉ Q.image enc → μ k = 0 := by
            intro k _ hk
            dsimp only [μ, pushMass]
            refine sum_eq_zero fun q hq => ?_
            exfalso
            exact hk (mem_image.mpr ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)
          rw [← sum_subset hsub hzero, sum_pushMass, hνsum]
        have hfour := four_role_mass_le μ hμ0 hμsum
        exact div_le_div_of_nonneg_right (by simpa [roleFun] using hfour) log_two_pos.le
      calc
        ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
            (roleFun 0 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
             roleFun 1 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
             roleFun 2 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
             roleFun 3 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j))))) / log 2
            ≤ ∑ _j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
                4 * binEntropy (1 / 4) / log 2 := sum_le_sum hpt
        _ = (countOnes a : ℝ) * (4 * binEntropy (1 / 4) / log 2) := by
            simp [countOnes, sum_const, nsmul_eq_mul]
    have hsum_add :
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          roleFun 0 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2) +
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          roleFun 1 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2) +
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          roleFun 2 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2) +
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          roleFun 3 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) / log 2) =
        ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j => a j = 1),
          (roleFun 0 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 1 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 2 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j)))) +
           roleFun 3 (pushMass Q ν (fun q => indexOfEncode (encode4 (fun i => q i j))))) / log 2 := by
      simp only [← sum_add_distrib, ← add_div]
    have hblog_le : blog (Q.card : ℝ) ≤
        1 + blog (C.card : ℝ) + (countOnes a : ℝ) * blog cEnt := by
      rw [blog_cEnt]
      dsimp only [Q, ν] at hsum_roles hsum_add ⊢
      have h4eq : (countOnes a : ℝ) * (4 * binEntropy (1 / 4) / log 2) =
          4 * ((countOnes a : ℝ) * (binEntropy (1 / 4) / log 2)) := by ring
      linarith [h0, h1, h2, h3, hsum_roles, hsum_add, h4eq]
    have hrhs_pos : 0 < 2 * (C.card : ℝ) * cEnt ^ (countOnes a) := by
      have hc := cEnt_pos
      positivity
    have hblog_rhs : blog (2 * (C.card : ℝ) * cEnt ^ (countOnes a)) =
        1 + blog (C.card : ℝ) + (countOnes a : ℝ) * blog cEnt := by
      have hc := cEnt_pos
      rw [blog_mul (by positivity) (by positivity), blog_mul (by norm_num) hCpos.ne', blog_two]
      congr 1
      unfold blog
      rw [log_pow, mul_div_assoc]
    have hlog_le : log (Q.card : ℝ) ≤ log (2 * (C.card : ℝ) * cEnt ^ (countOnes a)) := by
      have h1' : blog (Q.card : ℝ) ≤ blog (2 * (C.card : ℝ) * cEnt ^ (countOnes a)) := by
        rw [hblog_rhs]; exact hblog_le
      unfold blog at h1'
      exact (div_le_div_iff_of_pos_right log_two_pos).mp h1'
    exact (log_le_log_iff hQpos hrhs_pos).mp hlog_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    simp only [hQ, card_empty, Nat.cast_zero]
    have hc := cEnt_pos
    positivity

/-- **Step (iv) of Theorem DK.** For every binary `B₃` code `C` and every nonnegative
pattern weight `K : (Fin N → Fin 3) → ℝ`, `E^nd ≤ 2 |C| ∑_a c^{n₁(a)} K(a)`. -/
theorem quadEnergyNd_le {N : ℕ} {C : Finset (Word N)} (hC : IsB3 C)
    (K : (Fin N → Fin 3) → ℝ) (hK : ∀ a, 0 ≤ K a) :
    quadEnergyNd C K ≤ 2 * (C.card : ℝ) * ∑ a : Fin N → Fin 3, cEnt ^ (countOnes a) * K a := by
  have hrewrite : quadEnergyNd C K =
      ∑ q ∈ (Finset.univ : Finset (Quad N)).filter (fun q => memCode C q ∧ nondeg q),
        K (absPattern q) := by
    unfold quadEnergyNd
    -- Express the four-fold sum over C as a sum over Quad N
    let e : (Word N × Word N × Word N × Word N) ≃ Quad N :=
      { toFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
        invFun := fun q => (q 0, q 1, q 2, q 3)
        left_inv := fun ⟨x1, x2, y, z⟩ => rfl
        right_inv := fun q => by funext i; fin_cases i <;> rfl }
    have hsum4 :
        (∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
          if x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z then K (absPattern ![x1, x2, y, z]) else 0) =
        ∑ q : Quad N, if memCode C q ∧ nondeg q then K (absPattern q) else 0 := by
      rw [← Fintype.sum_equiv e _ (fun q => if memCode C q ∧ nondeg q then K (absPattern q) else 0)
        (fun _ => rfl)]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ x1 : Word N,
          (if x1 ∈ C then ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
            if x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z then K (absPattern ![x1, x2, y, z]) else 0
           else 0) =
          ∑ x2 : Word N, ∑ y : Word N, ∑ z : Word N,
            if memCode C ![x1, x2, y, z] ∧ nondeg ![x1, x2, y, z] then
              K (absPattern ![x1, x2, y, z])
            else 0 := by
        intro x1
        by_cases hx1 : x1 ∈ C
        · simp only [hx1, ↓reduceIte]
          rw [← sum_subset (subset_univ C) (fun x2 _ hx2 => by
            refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
            have : ¬ memCode C ![x1, x2, y, z] := fun h => hx2 (h 1)
            simp [this])]
          refine sum_congr rfl fun x2 hx2 => ?_
          rw [← sum_subset (subset_univ C) (fun y _ hy => by
            refine sum_eq_zero fun z _ => ?_
            have : ¬ memCode C ![x1, x2, y, z] := fun h => hy (h 2)
            simp [this])]
          refine sum_congr rfl fun y hy => ?_
          rw [← sum_subset (subset_univ C) (fun z _ hz => by
            have : ¬ memCode C ![x1, x2, y, z] := fun h => hz (h 3)
            simp [this])]
          refine sum_congr rfl fun z hz => ?_
          have hmc : memCode C ![x1, x2, y, z] := fun i => by fin_cases i <;> assumption
          simp [hmc, nondeg]
        · simp only [hx1, ↓reduceIte]
          symm
          refine sum_eq_zero fun x2 _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
          have : ¬ memCode C ![x1, x2, y, z] := fun h => hx1 (h 0)
          simp [this]
      calc
        ∑ x1 ∈ C, ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
            (if x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z then K (absPattern ![x1, x2, y, z]) else 0)
            = ∑ x1 : Word N,
                if x1 ∈ C then ∑ x2 ∈ C, ∑ y ∈ C, ∑ z ∈ C,
                  if x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z then K (absPattern ![x1, x2, y, z]) else 0
                else 0 := by
              rw [← sum_filter]
              congr 1; ext x; simp
        _ = ∑ x1 : Word N, ∑ x2 : Word N, ∑ y : Word N, ∑ z : Word N,
              if memCode C ![x1, x2, y, z] ∧ nondeg ![x1, x2, y, z] then
                K (absPattern ![x1, x2, y, z])
              else 0 := sum_congr rfl fun x1 _ => h1 x1
    rw [hsum4, sum_filter]
  rw [hrewrite]
  rw [← sum_fiberwise_of_maps_to (g := absPattern) (t := Finset.univ)
    (fun _ _ => mem_univ _)]
  have hfib : ∀ a : Fin N → Fin 3,
      ∑ q ∈ ((Finset.univ : Finset (Quad N)).filter fun q => memCode C q ∧ nondeg q) with
          absPattern q = a, K (absPattern q) =
        ((quadOfPattern C a).card : ℝ) * K a := by
    intro a
    have hfilt : (((Finset.univ : Finset (Quad N)).filter fun q => memCode C q ∧ nondeg q).filter
        fun q => absPattern q = a) = quadOfPattern C a := by
      ext q; simp [quadOfPattern, and_assoc]
    rw [hfilt]
    have hpt : ∀ q ∈ quadOfPattern C a, K (absPattern q) = K a :=
      fun q hq => by rw [(mem_filter.mp hq).2.2.2]
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
  simp_rw [hfib]
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  calc
    ((quadOfPattern C a).card : ℝ) * K a
        ≤ (2 * (C.card : ℝ) * cEnt ^ (countOnes a)) * K a :=
      mul_le_mul_of_nonneg_right (card_quadOfPattern_le hC a) (hK a)
    _ = 2 * (C.card : ℝ) * (cEnt ^ (countOnes a) * K a) := by ring

end BinaryThree
end

namespace BinaryThree
lemma cEnt_sq_div_two_le : (cEnt / Real.sqrt 2) ^ 2 ≤ 153961 / 100000 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlhs : (cEnt / Real.sqrt 2) ^ 2 = 8 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    unfold cEnt
    rw [div_pow, mul_pow, hsq2, ← Real.rpow_natCast ((3 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hexp : -(3 / 4 : ℝ) * (2 : ℕ) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  rw [hlhs]
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3cube : ((3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 1 / 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = (-3 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast]
    norm_num
  have hcsq : (64 : ℝ) * 10 ^ 10 ≤ 27 * 153961 ^ 2 := by norm_num
  have hsq_le : (8 * (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ (153961 / 100000 : ℝ) ^ 2 := by
    have hL : (8 * (3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 64 / 27 := by
      rw [mul_pow, h3cube]; ring
    rw [hL]
    linarith [show (64 / 27 : ℝ) ≤ (153961 / 100000 : ℝ) ^ 2 by norm_num]
  nlinarith [h3pow_pos]

end BinaryThree

namespace BinaryThreeMixed
/-- A mixed word with `N1` binary coordinates and `N2` pair-block coordinates in `P' = {0, e1, e2}`. -/
abbrev MixedWord (N1 N2 : ℕ) := (Fin N1 → Bool) × (Fin N2 → Fin 3)

/-- A quadruple `(x₁, x₂, y, z)` of mixed words. -/
abbrev MixedQuad (N1 N2 : ℕ) := Fin 4 → MixedWord N1 N2

/-- Unimodular embedding of `P' = Fin 3` into `ℤ²`: `0 ↦ (0,0)`, `1 ↦ (1,0)`, `2 ↦ (0,1)`. -/
def letterVec : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)

/-- Mixed `B₃` property: equal 3-fold sums in `ℤ^{N1} × (ℤ²)^{N2}` are permutations. -/
def IsMixedB3 {N1 N2 : ℕ} (C : Finset (MixedWord N1 N2)) : Prop :=
  ∀ f g : Fin 3 → MixedWord N1 N2,
    (∀ t, f t ∈ C) →
    (∀ t, g t ∈ C) →
    (∀ j : Fin N1, ∑ t : Fin 3, ((f t).1 j).toNat = ∑ t : Fin 3, ((g t).1 j).toNat) →
    (∀ b : Fin N2,
      (∑ t : Fin 3, (letterVec ((f t).2 b)).1 = ∑ t : Fin 3, (letterVec ((g t).2 b)).1) ∧
      (∑ t : Fin 3, (letterVec ((f t).2 b)).2 = ∑ t : Fin 3, (letterVec ((g t).2 b)).2)) →
    ∃ σ : Equiv.Perm (Fin 3), ∀ t, g t = f (σ t)

end BinaryThreeMixed

namespace BinaryThree.DistanceShell

open Finset

variable {N : ℕ}

abbrev Kernel (N : ℕ) := (Fin N → Fin 3) → ℝ

noncomputable section

/-- The weighted degree of a word in the full code for this kernel. -/
def weightedDegree (C : Finset (Word N)) (K : Kernel N) (x : Word N) : ℝ :=
  ∑ y ∈ C, K (pairAbs x y)

/-- Pair energy for the difference between the two pair differences. -/
def crossEnergy (P : Finset (Word N × Word N)) (K : Kernel N) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, K (absPattern ![p.1, q.2, p.2, q.1])

private theorem pairAbs_flip (x y : Word N) : pairAbs x y = pairAbs y x := by
  funext j
  apply Fin.ext
  change ((x j).toNat - (y j).toNat : ℤ).natAbs =
    ((y j).toNat - (x j).toNat : ℤ).natAbs
  rw [← Int.natAbs_neg ((y j).toNat - (x j).toNat : ℤ), neg_sub]

private theorem absPattern_cancel_first (x y z : Word N) :
    absPattern ![x, z, y, x] = pairAbs y z := by
  rw [pairAbs_flip]
  funext j
  apply Fin.ext
  change ((x j).toNat + (z j).toNat - (y j).toNat - (x j).toNat : ℤ).natAbs =
    ((z j).toNat - (y j).toNat : ℤ).natAbs
  congr 1
  ring

private theorem absPattern_cancel_second (x y z : Word N) :
    absPattern ![x, y, y, z] = pairAbs x z := by
  funext j
  apply Fin.ext
  change ((x j).toNat + (y j).toNat - (y j).toNat - (z j).toNat : ℤ).natAbs =
    ((x j).toNat - (z j).toNat : ℤ).natAbs
  congr 1
  ring

/-- In a fixed projection fiber, the complementary projection is injective. -/
private theorem projection_fiber_bound
    {C : Finset (Word N)} {P : Finset (Word N × Word N)} {K : Kernel N}
    (hK : ∀ a, 0 ≤ K a) (fixed proj : Word N × Word N → Word N)
    (hinj : Function.Injective (fun q => (fixed q, proj q)))
    (hmem : ∀ q ∈ P, proj q ∈ C) (u v : Word N) :
    (∑ q ∈ P, if fixed q = u then K (pairAbs v (proj q)) else 0) ≤ weightedDegree C K v := by
  classical
  rw [← sum_filter, weightedDegree]
  apply sum_le_sum_of_injOn proj
  · intro a ha b hb hproj
    exact hinj (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hproj)
  · exact image_subset_iff.mpr fun q hq => hmem q (mem_filter.mp hq).1
  · intro q _
    rfl
  · intro y _ _
    exact hK (pairAbs v y)

private theorem nondegenerate_bound
    {C : Finset (Word N)} {P : Finset (Word N × Word N)} {K : Kernel N}
    (hP : P ⊆ C ×ˢ C) (hK : ∀ a, 0 ≤ K a) :
    (∑ p ∈ P, ∑ q ∈ P,
      if p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ q.2 ≠ p.2 ∧ q.2 ≠ q.1
      then K (absPattern ![p.1, q.2, p.2, q.1]) else 0) ≤ quadEnergyNd C K := by
  classical
  let f (p q : Word N × Word N) : ℝ :=
    if p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ q.2 ≠ p.2 ∧ q.2 ≠ q.1
    then K (absPattern ![p.1, q.2, p.2, q.1]) else 0
  have hf (p q : Word N × Word N) : 0 ≤ f p q := by
    unfold f
    split_ifs
    · exact hK _
    · exact le_rfl
  change (∑ p ∈ P, ∑ q ∈ P, f p q) ≤ _
  calc
    _ ≤ ∑ p ∈ C ×ˢ C, ∑ q ∈ C ×ˢ C, f p q :=
      (sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hP fun q _ _ => hf p q).trans
        (sum_le_sum_of_subset_of_nonneg hP fun p _ _ => sum_nonneg fun q _ => hf p q)
    _ = quadEnergyNd C K := by
      simp only [sum_product, quadEnergyNd]
      refine sum_congr rfl fun x _ => ?_
      change ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, f (x, y) (z, w) =
        ∑ w ∈ C, ∑ y ∈ C, ∑ z ∈ C, f (x, y) (z, w)
      calc
        _ = ∑ y ∈ C, ∑ w ∈ C, ∑ z ∈ C, f (x, y) (z, w) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm

/-- Restricting to non-diagonal pairs leaves only the two shared-endpoint
degeneracies. Each is controlled by the degree of the opposite endpoint. -/
theorem crossEnergy_le_of_degrees
    {C : Finset (Word N)} (hC : IsB3 C) {P : Finset (Word N × Word N)}
    (hP : P ⊆ C ×ˢ C) (hdiag : ∀ p ∈ P, p.1 ≠ p.2)
    (K : Kernel N) (hK : ∀ a, 0 ≤ K a) {Δ : ℝ}
    (hdeg : ∀ p ∈ P, weightedDegree C K p.1 ≤ Δ ∧ weightedDegree C K p.2 ≤ Δ) :
    crossEnergy P K ≤
      2 * (C.card : ℝ) * (∑ a : Fin N → Fin 3, cEnt ^ countOnes a * K a) +
        2 * Δ * (P.card : ℝ) := by
  classical
  let f (p q : Word N × Word N) : ℝ :=
    if p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ q.2 ≠ p.2 ∧ q.2 ≠ q.1
    then K (absPattern ![p.1, q.2, p.2, q.1]) else 0
  let g (p q : Word N × Word N) : ℝ :=
    if q.1 = p.1 then K (pairAbs p.2 q.2) else 0
  let h (p q : Word N × Word N) : ℝ :=
    if q.2 = p.2 then K (pairAbs p.1 q.1) else 0
  have hpoint (p q : Word N × Word N) (hp : p ∈ P) (hq : q ∈ P) :
      K (absPattern ![p.1, q.2, p.2, q.1]) ≤ f p q + g p q + h p q := by
    by_cases hfirst : q.1 = p.1 <;> by_cases hsecond : q.2 = p.2
    · simp [f, g, h, hfirst, hsecond, absPattern_cancel_first, hK]
    · simp [f, g, h, hfirst, hsecond, absPattern_cancel_first]
    · simp [f, g, h, hfirst, hsecond, absPattern_cancel_second]
    · simp [f, g, h, hfirst, hsecond, Ne.symm hfirst, hdiag p hp, Ne.symm (hdiag q hq)]
  have hg (p : Word N × Word N) (hp : p ∈ P) : (∑ q ∈ P, g p q) ≤ Δ :=
    (projection_fiber_bound hK Prod.fst Prod.snd (fun _ _ e => e)
      (fun q hq => (mem_product.mp (hP hq)).2) _ _).trans (hdeg p hp).2
  have hh (p : Word N × Word N) (hp : p ∈ P) : (∑ q ∈ P, h p q) ≤ Δ :=
    (projection_fiber_bound hK Prod.snd Prod.fst
      (fun a b e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
      (fun q hq => (mem_product.mp (hP hq)).1) _ _).trans (hdeg p hp).1
  unfold crossEnergy
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (f p q + g p q + h p q) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hpoint p q hp hq
    _ = (∑ p ∈ P, ∑ q ∈ P, f p q) + (∑ p ∈ P, ∑ q ∈ P, g p q) +
          (∑ p ∈ P, ∑ q ∈ P, h p q) := by simp only [sum_add_distrib]
    _ ≤ quadEnergyNd C K + (∑ _p ∈ P, Δ) + (∑ _p ∈ P, Δ) :=
      add_le_add (add_le_add (nondegenerate_bound hP hK) (sum_le_sum hg)) (sum_le_sum hh)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      linarith only [quadEnergyNd_le hC K hK]

/-- The weighted pattern sum in the nondegenerate DK estimate. -/
def patternMass (K : Kernel N) : ℝ :=
  ∑ a : Fin N → Fin 3, cEnt ^ countOnes a * K a

theorem patternMass_nonneg {K : Kernel N} (hK : ∀ a, 0 ≤ K a) :
    0 ≤ patternMass K :=
  sum_nonneg fun a _ => mul_nonneg (pow_nonneg cEnt_pos.le _) (hK a)

/-- The whole-code Gram lower test gives the mean-degree upper bound. -/
theorem pairEnergy_le_of_gram
    {C : Finset (Word N)} (hC : IsB3 C) (K : Kernel N) (hK : ∀ a, 0 ≤ K a)
    (hgram : pairEnergy C K ^ 2 ≤ quadEnergy C K) :
    pairEnergy C K ≤ 6 * ((C.card : ℝ) + patternMass K) := by
  let X := pairEnergy C K
  let M : ℝ := C.card
  let Y := patternMass K
  have hY : 0 ≤ Y := patternMass_nonneg hK
  have hM : 0 ≤ M := by positivity
  have hquad : X ^ 2 ≤ 2 * M * Y + 4 * M * X :=
    hgram.trans ((quadEnergy_degenerate_le C K hK).trans
      (add_le_add (quadEnergyNd_le hC K hK) le_rfl))
  by_contra! h
  change 6 * (M + Y) < X at h
  have hMX : M ≤ X := by linarith
  have hX : 0 < X := by linarith
  have hl := mul_lt_mul_of_pos_left h hX
  have hu := mul_le_mul_of_nonneg_right hMX hY
  nlinarith only [hquad, hl, hu, mul_nonneg hM hX.le, mul_nonneg hY hX.le]

/-- Simultaneous Markov pruning with all degrees evaluated in the original
code. Zero mean kernels are included. -/
theorem exists_pruned_of_means
    {ι : Type*} (I : Finset ι) (C : Finset (Word N)) (K : ι → Kernel N)
    (mean : ι → ℝ) (hK : ∀ i ∈ I, ∀ a, 0 ≤ K i a)
    (hmean₀ : ∀ i ∈ I, 0 ≤ mean i)
    (hmean : ∀ i ∈ I, pairEnergy C (K i) ≤ C.card * mean i) :
    ∃ C' ⊆ C, ((C.card : ℝ) / 2 ≤ C'.card) ∧
      ∀ i ∈ I, ∀ x ∈ C', weightedDegree C (K i) x ≤ 2 * I.card * mean i := by
  classical
  by_cases hI : I.Nonempty
  · let bad (i : ι) :=
      C.filter (fun x => (2 * (I.card : ℝ)) * mean i < weightedDegree C (K i) x)
    let removed := I.biUnion bad
    have hsub : removed ⊆ C := by
      intro x hx
      obtain ⟨i, _, hix⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hix).1
    have hbad (i : ι) (hi : i ∈ I) : (bad i).card * (2 * (I.card : ℝ)) ≤ C.card := by
      have hsum :
          (bad i).card * (2 * (I.card : ℝ)) * mean i ≤ pairEnergy C (K i) := by
        rw [mul_assoc, ← nsmul_eq_mul, ← sum_const, pairEnergy]
        exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
            sum_nonneg fun y _ => hK i hi _)
      by_cases hi₀ : mean i = 0
      · have hempty : bad i = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hxpos : 0 < weightedDegree C (K i) x := by
            simpa only [hi₀, mul_zero] using (mem_filter.mp hx).2
          have hxC := (mem_filter.mp hx).1
          have hXe : weightedDegree C (K i) x ≤ pairEnergy C (K i) :=
            single_le_sum (f := weightedDegree C (K i))
              (fun _ _ => sum_nonneg fun _ _ => hK i hi _) hxC
          have hzero : pairEnergy C (K i) ≤ 0 := by simpa [hi₀] using hmean i hi
          exact hxpos.not_ge (hXe.trans hzero)
        simp [hempty]
      · exact le_of_mul_le_mul_right (hsum.trans (hmean i hi))
          (lt_of_le_of_ne (hmean₀ i hi) (Ne.symm hi₀))
    have hI₀ : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hI
    have hremoved : (removed.card : ℝ) * (2 * (I.card : ℝ)) ≤ I.card * (C.card : ℝ) := by
      calc
        _ ≤ (∑ i ∈ I, ((bad i).card : ℝ)) * (2 * (I.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_biUnion_le : removed.card ≤ ∑ i ∈ I, (bad i).card)
        _ = ∑ i ∈ I, ((bad i).card : ℝ) * (2 * (I.card : ℝ)) := by rw [sum_mul]
        _ ≤ _ := by
          simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hbad
    have hhalf : 2 * (removed.card : ℝ) ≤ (C.card : ℝ) := by
      apply le_of_mul_le_mul_right _ hI₀
      convert hremoved using 1 <;> ring
    refine ⟨C \ removed, sdiff_subset, ?_, ?_⟩
    · have heq : ((C \ removed).card : ℝ) + (removed.card : ℝ) = (C.card : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      linarith
    · intro i hi x hx
      apply le_of_not_gt
      intro hgt
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i, hi,
        mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hgt⟩⟩)
  · refine ⟨C, Subset.rfl, by linarith [Nat.cast_nonneg (α := ℝ) C.card], ?_⟩
    intro i hi
    exact (hI ⟨i, hi⟩).elim

/-- The pruning thresholds used for the family of distance kernels. -/
theorem exists_pruned_of_gram
    {ι : Type*} (I : Finset ι) {C : Finset (Word N)} (hC : IsB3 C) (hC₀ : C.Nonempty)
    (K : ι → Kernel N) (hK : ∀ i ∈ I, ∀ a, 0 ≤ K i a)
    (hgram : ∀ i ∈ I, pairEnergy C (K i) ^ 2 ≤ quadEnergy C (K i)) :
    ∃ C' ⊆ C, ((C.card : ℝ) / 2 ≤ C'.card) ∧
      ∀ i ∈ I, ∀ x ∈ C',
        weightedDegree C (K i) x ≤ 12 * I.card * (1 + patternMass (K i) / C.card) := by
  have hM : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC₀
  let mean (i : ι) := 6 * (1 + patternMass (K i) / (C.card : ℝ))
  have hmean₀ (i : ι) (hi : i ∈ I) : 0 ≤ mean i := by
    dsimp [mean]
    positivity [patternMass_nonneg (hK i hi)]
  have hmean (i : ι) (hi : i ∈ I) : pairEnergy C (K i) ≤ C.card * mean i := by
    have H := pairEnergy_le_of_gram hC _ (hK i hi) (hgram i hi)
    convert H using 1
    dsimp [mean]
    field_simp
  obtain ⟨S, hS, hcard, hdegree⟩ := exists_pruned_of_means I C K mean hK hmean₀ hmean
  refine ⟨S, hS, hcard, fun i hi x hx => (hdegree i hi x hx).trans_eq ?_⟩
  dsimp [mean]
  ring

/-- The simplified energy budget for a shell of pruned words. The parameter
L is the number of kernels in the pruning family. -/
theorem pruned_crossEnergy
    {C : Finset (Word N)} (hC : IsB3 C) (hC₀ : C.Nonempty)
    {P : Finset (Word N × Word N)} (hP : P ⊆ C.offDiag)
    (K : Kernel N) (hK : ∀ a, 0 ≤ K a) {L : ℝ} (hL : 1 ≤ L)
    (hdeg : ∀ p ∈ P, weightedDegree C K p.1 ≤ 12 * L * (1 + patternMass K / C.card) ∧
      weightedDegree C K p.2 ≤ 12 * L * (1 + patternMass K / C.card)) :
    crossEnergy P K ≤ 26 * L * (P.card + (C.card : ℝ) * patternMass K) := by
  have hP' : P ⊆ C ×ˢ C := fun _ hx => mem_product.mpr
    ⟨(mem_offDiag.mp (hP hx)).1, (mem_offDiag.mp (hP hx)).2.1⟩
  have hM : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC₀
  have hY := patternMass_nonneg hK
  have hR : (P.card : ℝ) ≤ (C.card : ℝ) * C.card := by
    exact_mod_cast (card_le_card hP').trans_eq (card_product C C)
  have hRL : (P.card : ℝ) * (patternMass K / C.card) ≤
      (C.card : ℝ) * patternMass K := by
    calc
      _ ≤ ((C.card : ℝ) * C.card) * (patternMass K / C.card) :=
        mul_le_mul_of_nonneg_right hR (div_nonneg hY hM.le)
      _ = _ := by field_simp
  have h0 := crossEnergy_le_of_degrees hC hP'
    (fun _ hp => (mem_offDiag.mp (hP hp)).2.2) K hK hdeg
  change crossEnergy P K ≤
    2 * (C.card : ℝ) * patternMass K +
      2 * (12 * L * (1 + patternMass K / C.card)) * P.card at h0
  have hsum : 0 ≤ (P.card : ℝ) + C.card * patternMass K := by positivity
  have hscale := mul_le_mul_of_nonneg_left hRL (show 0 ≤ 24 * L by linarith)
  have haux := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * (C.card : ℝ) * patternMass K
    by positivity)
  nlinarith only [h0, hscale, haux, mul_nonneg (show 0 ≤ 2 * L by linarith) hsum]

/-- Select one of at most (n+1)(p+1) joint-distance shells while retaining
its share of the weighted mass. The distance maps can be evaluated on
mixed alphabets before flattening the words for the B₃ estimate. -/
theorem exists_weighted_distance_shell
    {α : Type*} (P : Finset α) {n p : ℕ} (D E : α → ℕ)
    (hD : ∀ x ∈ P, D x ≤ n) (hE : ∀ x ∈ P, E x ≤ p) (w : ℕ → ℕ → ℝ) :
    ∃ d ≤ n, ∃ e ≤ p, (∑ x ∈ P, w (D x) (E x)) ≤
      ((n : ℝ) + 1) * ((p : ℝ) + 1) *
        ((P.filter fun x => D x = d ∧ E x = e).card * w d e) := by
  classical
  let T := range (n + 1) ×ˢ range (p + 1)
  let f (a : ℕ × ℕ) := (P.filter fun x => (D x, E x) = a).card * w a.1 a.2
  have hT : T.Nonempty := ⟨(0, 0), by simp [T]⟩
  have hmap (x : α) (hx : x ∈ P) : (D x, E x) ∈ T :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hD x hx)),
      mem_range.mpr (Nat.lt_succ_of_le (hE x hx))⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image T f hT
  have hsum : (∑ x ∈ P, w (D x) (E x)) = ∑ b ∈ T, f b := by
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl
    intro b _
    have hconst (x : α) (hx : x ∈ P.filter (fun x => (D x, E x) = b)) :
        w (D x) (E x) = w b.1 b.2 := by
      have he := (mem_filter.mp hx).2
      exact congrArg (fun a : ℕ × ℕ => w a.1 a.2) he
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  refine ⟨a.1, Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp ha).1),
    a.2, Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp ha).2), ?_⟩
  rw [hsum]
  refine (sum_le_sum (fun _ hb => hmax _ hb)).trans_eq ?_
  have heq : (P.filter fun x => (D x, E x) = a) =
      P.filter fun x => D x = a.1 ∧ E x = a.2 := by
    ext x
    simp only [mem_filter, Prod.ext_iff]
  simp [T, f, heq]

open scoped InnerProductSpace

private theorem norm_sum_sq_eq_crossEnergy
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Finset (Word N × Word N)} {K : Kernel N} (F : Word N × Word N → V)
    (hGram : ∀ p ∈ P, ∀ q ∈ P,
      ⟪F p, F q⟫_ℝ = K (absPattern ![p.1, q.2, p.2, q.1])) :
    ‖∑ p ∈ P, F p‖ ^ 2 = crossEnergy P K := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, crossEnergy]
  exact sum_congr rfl fun p hp => (inner_sum _ _ _).trans
    (sum_congr rfl fun q hq => hGram p hp q hq)

/-- The constant-row Gram projection on an ambient shell, without assuming
that the chosen pairs fill the shell or have any symmetry. -/
theorem crossEnergy_lower_of_constant_ambient_rows
    {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Finset (Word N × Word N)} {K : Kernel N}
    (A : Finset α) (ψ : Word N × Word N → α) (F : α → V)
    (hψ : ∀ p ∈ P, ψ p ∈ A)
    (hGram : ∀ p ∈ P, ∀ q ∈ P,
      ⟪F (ψ p), F (ψ q)⟫_ℝ = K (absPattern ![p.1, q.2, p.2, q.1])) {Q : ℝ}
    (hQ : 0 ≤ Q) (hrow : ∀ a ∈ A, (∑ b ∈ A, ⟪F a, F b⟫_ℝ) = Q) :
    (P.card : ℝ) ^ 2 * Q ≤ (A.card : ℝ) * crossEnergy P K := by
  let g : V := ∑ a ∈ A, F a
  let v : V := ∑ p ∈ P, F (ψ p)
  have hg : ‖g‖ ^ 2 = (A.card : ℝ) * Q := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [g]
    rw [sum_inner]
    simp only [inner_sum]
    rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  have hv : ‖v‖ ^ 2 = crossEnergy P K := norm_sum_sq_eq_crossEnergy _ hGram
  have hvg : ⟪v, g⟫_ℝ = (P.card : ℝ) * Q := by
    dsimp [v, g]
    rw [sum_inner]
    simp only [inner_sum]
    rw [sum_congr rfl (fun p hp => hrow (ψ p) (hψ p hp)), sum_const, nsmul_eq_mul]
  by_cases hzero : Q = 0
  · rw [hzero, mul_zero, ← hv]
    positivity
  · have hQ₀ := lt_of_le_of_ne hQ (Ne.symm hzero)
    have hcs := real_inner_le_norm v g
    rw [hvg] at hcs
    have hs := pow_le_pow_left₀ (by positivity) hcs 2
    rw [mul_pow, mul_pow, hv, hg] at hs
    apply le_of_mul_le_mul_right _ hQ₀
    convert hs using 1 <;> ring

/-- Projection against a unit vector associated with the zero difference
supplies the whole-code Gram lower test used in simultaneous pruning. -/
theorem pairEnergy_sq_le_quadEnergy_of_projection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : Finset (Word N)) (K : Kernel N) (F : Word N × Word N → V) (g : V)
    (hK : ∀ a, 0 ≤ K a) (hg : ‖g‖ ≤ 1)
    (hGram : ∀ p ∈ C ×ˢ C, ∀ q ∈ C ×ˢ C,
      ⟪F p, F q⟫_ℝ = K (absPattern ![p.1, q.2, p.2, q.1]))
    (hproj : ∀ p ∈ C ×ˢ C, ⟪F p, g⟫_ℝ = K (pairAbs p.1 p.2)) :
    pairEnergy C K ^ 2 ≤ quadEnergy C K := by
  let v : V := ∑ p ∈ C ×ˢ C, F p
  have hve : ‖v‖ ^ 2 = quadEnergy C K := by
    rw [show ‖v‖ ^ 2 = crossEnergy (C ×ˢ C) K from norm_sum_sq_eq_crossEnergy _ hGram]
    simp only [crossEnergy, quadEnergy, sum_product]
    refine sum_congr rfl fun x _ => ?_
    let k (y z w : Word N) := K (absPattern ![x, w, y, z])
    change ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, k y z w = ∑ w ∈ C, ∑ y ∈ C, ∑ z ∈ C, k y z w
    calc
      _ = ∑ y ∈ C, ∑ w ∈ C, ∑ z ∈ C, k y z w :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have hvg : ⟪v, g⟫_ℝ = pairEnergy C K := by
    dsimp [v]
    rw [sum_inner, sum_congr rfl hproj, sum_product]
    rfl
  have hcs := (real_inner_le_norm v g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)
  rw [hvg] at hcs
  have hnn : 0 ≤ pairEnergy C K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hK _
  exact (pow_le_pow_left₀ hnn hcs 2).trans_eq hve

/-- A normalized physical Gram representation supplies its own vector
for the zero difference, using any diagonal pair. -/
theorem pairEnergy_sq_le_quadEnergy_of_normalized_gram
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : Finset (Word N)) (K : Kernel N) (F : Word N × Word N → V)
    (hK : ∀ a, 0 ≤ K a) (hunit : K 0 = 1)
    (hGram : ∀ p ∈ C ×ˢ C, ∀ q ∈ C ×ˢ C,
      ⟪F p, F q⟫_ℝ = K (absPattern ![p.1, q.2, p.2, q.1])) :
    pairEnergy C K ^ 2 ≤ quadEnergy C K := by
  by_cases hC : C.Nonempty
  · obtain ⟨z, hz⟩ := hC
    have hm : (z, z) ∈ C ×ˢ C := mem_product.mpr ⟨hz, hz⟩
    have hcancel (p : Word N × Word N) (hp : p ∈ C ×ˢ C) :
        ⟪F p, F (z, z)⟫_ℝ = K (pairAbs p.1 p.2) := by
      rw [hGram p hp (z, z) hm]
      congr 1
      funext j
      apply Fin.ext
      change ((p.1 j).toNat + (z j).toNat - (p.2 j).toNat - (z j).toNat : ℤ).natAbs =
        ((p.1 j).toNat - (p.2 j).toNat : ℤ).natAbs
      congr 1
      ring
    have hz0 : pairAbs z z = 0 := by
      funext j
      apply Fin.ext
      simp [pairAbs]
    have hnorm : ‖F (z, z)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hcancel (z, z) hm, hz0, hunit]
    have hl : ‖F (z, z)‖ ≤ 1 :=
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hnorm.le)
    exact pairEnergy_sq_le_quadEnergy_of_projection C K F (F (z, z)) hK hl hGram hcancel
  · simp [not_nonempty_iff_eq_empty.mp hC, pairEnergy, quadEnergy]

/-- Remove the diagonal and select a weighted shell in the large-code
branch. The weight is constant on each pair of distances. -/
theorem exists_frequent_offDiag_shell
    {α : Type*} {C S : Finset α} (hS : S ⊆ C)
    (hhalf : (C.card : ℝ) / 2 ≤ S.card) {n p : ℕ} (D E : α × α → ℕ)
    (hD : ∀ x ∈ S.offDiag, D x ≤ n) (hE : ∀ x ∈ S.offDiag, E x ≤ p)
    (w : ℕ → ℕ → ℝ) (hdiag : ∀ x ∈ S, w (D (x, x)) (E (x, x)) = 1) {U : ℝ}
    (hU : 0 ≤ U) (hlarge : 8 ≤ (C.card : ℝ) * U)
    (hmass : (S.card : ℝ) ^ 2 * U ≤ ∑ x ∈ S ×ˢ S, w (D x) (E x)) :
    ∃ d ≤ n, ∃ e ≤ p, (C.card : ℝ) ^ 2 * U / 8 ≤
      ((n : ℝ) + 1) * ((p : ℝ) + 1) *
        ((S.offDiag.filter fun x => D x = d ∧ E x = e).card * w d e) := by
  classical
  have hsum : (∑ x ∈ S ×ˢ S, w (D x) (E x)) =
      (S.card : ℝ) + ∑ x ∈ S.offDiag, w (D x) (E x) := by
    rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag S)]
    congr 1
    rw [diag, sum_map]
    simpa using sum_congr rfl hdiag
  have hM : 0 ≤ (C.card : ℝ) := by positivity
  have hM' : (S.card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hS
  have hmass' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hM (by norm_num)) hhalf 2) hU
  have hlarge' := mul_le_mul_of_nonneg_left hlarge hM
  have hoff : (C.card : ℝ) ^ 2 * U / 8 ≤ ∑ x ∈ S.offDiag, w (D x) (E x) := by
    rw [hsum] at hmass
    nlinarith only [hmass', hmass, hlarge', hM']
  obtain ⟨d, hd, e, he, h⟩ := exists_weighted_distance_shell S.offDiag D E hD hE w
  exact ⟨d, hd, e, he, hoff.trans h⟩

/-- The two alternatives obtained by comparing the projected lower energy
with the upper budget of the pruned shell. -/
theorem shell_energy_alternatives
    {C : Finset (Word N)} {P : Finset (Word N × Word N)} {K : Kernel N}
    {L lam : ℝ} (hL : 1 ≤ L)
    (hlo : (P.card : ℝ) ^ 2 * lam ≤ crossEnergy P K)
    (hup : crossEnergy P K ≤ 26 * L * (P.card + (C.card : ℝ) * patternMass K)) :
    (P.card : ℝ) * lam ≤ 52 * L ∨
      (P.card : ℝ) ^ 2 * lam ≤ 52 * L * (C.card : ℝ) * patternMass K := by
  by_contra! h
  by_cases hempty : P.card = 0
  · have hz : ((P.card : ℕ) : ℝ) = 0 := by exact_mod_cast hempty
    rw [hz, zero_mul] at h
    linarith only [h.1, hL]
  · have hR : 0 < (P.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hempty
    have hprod := mul_lt_mul_of_pos_left h.1 hR
    nlinarith only [hprod, hlo, hup, h.2]

end
end BinaryThree.DistanceShell

noncomputable section
namespace BinaryThree.DistanceShell
open Finset BinaryThreeMixed

variable {n p : ℕ}

def distance {α : Type} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  #{i | x i ≠ y i}

private def signBit (x b : Bool) : ℝ := if b && x then -1 else 1

private def bitWeight (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

private def centered (x : Fin 3) : Option (Fin 3) → ℝ
  | none => 1
  | some j => if x = j then 2 else -1

private def triWeight : Option (Fin 3) → ℝ
  | none => 38 / 75
  | some _ => 37 / 450

private theorem bit_identity (x y : Bool) :
    ∑ b, bitWeight b * signBit x b * signBit y b = if x ≠ y then 1 / 2 else 1 := by
  cases x <;> cases y <;> norm_num [bitWeight, signBit]

private theorem tri_identity (x y : Fin 3) :
    ∑ b, triWeight b * centered x b * centered y b = if x ≠ y then 13 / 50 else 1 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [Fintype.sum_option, Fin.sum_univ_three, triWeight, centered]

private abbrev Mode (n p : ℕ) := (Fin n → Bool) × (Fin p → Option (Fin 3))

private def modeWeight (s : Mode n p) : ℝ :=
  (∏ i, bitWeight (s.1 i)) * ∏ j, triWeight (s.2 j)

private def feature (x : MixedWord n p) (s : Mode n p) : ℝ :=
  (∏ i, signBit (x.1 i) (s.1 i)) * ∏ j, centered (x.2 j) (s.2 j)

private theorem expand_pair (x y : MixedWord n p) :
    (1 / 2 : ℝ) ^ distance x.1 y.1 * (13 / 50 : ℝ) ^ distance x.2 y.2 =
      ∑ s, modeWeight s * feature x s * feature y s := by
  let f (i : Fin n) (b : Bool) := bitWeight b * signBit (x.1 i) b * signBit (y.1 i) b
  let g (j : Fin p) (b : Option (Fin 3)) := triWeight b * centered (x.2 j) b * centered (y.2 j) b
  have hf : (∏ i, ∑ b, f i b) = (1 / 2 : ℝ) ^ distance x.1 y.1 := by
    simp only [f, bit_identity, prod_ite, prod_const, one_pow, mul_one, distance]
  have hg : (∏ j, ∑ b, g j b) = (13 / 50 : ℝ) ^ distance x.2 y.2 := by
    simp only [g, tri_identity, prod_ite, prod_const, one_pow, mul_one, distance]
  rw [← hf, ← hg, Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [f, g, prod_mul_distrib, modeWeight, feature]
  ring

/-- The constant term alone supplies the joint distance mass. -/
theorem mixed_distance_mass (S : Finset (MixedWord n p)) :
    (S.card : ℝ) ^ 2 * ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p) ≤
      ∑ z ∈ S ×ˢ S, (1 / 2 : ℝ) ^ distance z.1.1 z.2.1 *
        (13 / 50 : ℝ) ^ distance z.1.2 z.2.2 := by
  simp_rw [expand_pair]
  rw [sum_comm]
  let zero : Mode n p := (fun _ => false, fun _ => none)
  have he (s : Mode n p) :
      (∑ z ∈ S ×ˢ S, modeWeight s * feature z.1 s * feature z.2 s) =
        modeWeight s * (∑ x ∈ S, feature x s) ^ 2 := by
    rw [sum_product, sq, sum_mul, mul_sum]
    simp_rw [mul_sum, mul_assoc]
  simp_rw [he]
  apply le_trans _ (single_le_sum (f := fun s : Mode n p =>
    modeWeight s * (∑ x ∈ S, feature x s) ^ 2) _ (mem_univ zero))
  · simp [zero, feature, modeWeight, signBit, bitWeight, triWeight, centered, mul_comm, div_pow]
  · intro s _
    have hb (i : Fin n) : 0 ≤ bitWeight (s.1 i) := by unfold bitWeight; split <;> norm_num
    have ht (j : Fin p) : 0 ≤ triWeight (s.2 j) := by cases s.2 j <;> norm_num [triWeight]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hb i)
      (prod_nonneg fun j _ => ht j)) (sq_nonneg _)

/-- The large-code shell selection after simultaneous pruning, for the literal
ordinary and ternary distances and all aspect ratios. -/
theorem mixed_frequent_shell {C S : Finset (MixedWord n p)} (hS : S ⊆ C)
    (hhalf : (C.card : ℝ) / 2 ≤ S.card)
    (hlarge : 8 ≤ (C.card : ℝ) * ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p)) :
    ∃ d ≤ n, ∃ e ≤ p, (C.card : ℝ) ^ 2 * ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p) / 8 ≤
      ((n : ℝ) + 1) * ((p : ℝ) + 1) *
        ((S.offDiag.filter fun z => distance z.1.1 z.2.1 = d ∧
          distance z.1.2 z.2.2 = e).card * ((1 / 2 : ℝ) ^ d * (13 / 50 : ℝ) ^ e)) := by
  refine exists_frequent_offDiag_shell hS hhalf (fun z => distance z.1.1 z.2.1)
    (fun z => distance z.1.2 z.2.2) ?_ ?_ (fun d e => (1 / 2 : ℝ) ^ d * (13 / 50 : ℝ) ^ e)
    ?_ (by positivity) hlarge (mixed_distance_mass S)
  · exact fun _ _ => (card_filter_le _ _).trans (by simp)
  · exact fun _ _ => (card_filter_le _ _).trans (by simp)
  · simp [distance]

variable {N : ℕ}

open scoped symmDiff InnerProductSpace

/-- The sphere may be replaced by any nonempty family of subsets. -/
def overlap (A : Finset (Finset (Fin N))) (W : Finset (Fin N)) : ℝ :=
  ((A.filter fun a => a ∆ W ∈ A).card : ℝ) / A.card

def supportOf (p : Word N × Word N) := univ.filter fun i => p.1 i ≠ p.2 i

def changed (a : Fin N → Fin 3) := univ.filter fun i => a i = 1

def localValue (ordinary : Bool) (a : Fin 3) : ℝ :=
  if a = 0 then 1 else if ordinary && a == 1 then (Real.sqrt 2)⁻¹ else 0

/-- A product of the ordinary sign overlaps, with equality forced at all
remaining coordinates, times the normalized intersection of translates. -/
def sphereKernel (O : Finset (Fin N)) (A : Finset (Finset (Fin N))) : Kernel N :=
  fun a => (∏ i, localValue (decide (i ∈ O)) (a i)) * overlap A (changed a)

theorem sphereKernel_nonneg (O : Finset (Fin N)) (A : Finset (Finset (Fin N)))
    (a : Fin N → Fin 3) : 0 ≤ sphereKernel O A a := by
  refine mul_nonneg (prod_nonneg fun i _ => ?_) ?_
  · unfold localValue
    split_ifs <;> positivity
  · unfold overlap
    positivity

theorem sphereKernel_zero (O : Finset (Fin N)) {A : Finset (Finset (Fin N))}
    (hA : A.Nonempty) : sphereKernel O A 0 = 1 := by
  have hpos : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  have he (x : Finset (Fin N)) : x ∆ ∅ = x := by ext; simp [mem_symmDiff]
  simp [sphereKernel, changed, localValue, overlap, he, hpos]

def axis (ordinary x y : Bool) (b : Fin 3) : ℝ :=
  if x = y then
    if ordinary then (if b = 2 then 0 else (Real.sqrt 2)⁻¹)
    else if b = 2 then 1 else 0
  else if b = (if x then 1 else 0) then 1 else 0

private theorem axis_inner (o x y u v : Bool) (a : Fin 3)
    (ha : a.val = ((x.toNat : ℤ) + v.toNat - y.toNat - u.toNat).natAbs) :
    ∑ b, axis o x y b * axis o u v b = localValue o a := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num at ha <;>
    first | (have h : a = 0 := ha; rw [h])
          | (have h : a = 1 := Fin.ext ha; rw [h])
          | (have h : a = 2 := Fin.ext ha; rw [h])
  all_goals cases o <;> norm_num [axis, localValue, Fin.sum_univ_three, hs]

def translate (A : Finset (Finset (Fin N))) (U a : Finset (Fin N)) : ℝ :=
  if a ∆ U ∈ A then (Real.sqrt A.card)⁻¹ else 0

private theorem translates_inner (A : Finset (Finset (Fin N))) (U V : Finset (Fin N)) :
    ∑ a, translate A U a * translate A V a = overlap A (U ∆ V) := by
  let e : Equiv.Perm (Finset (Fin N)) :=
    ⟨fun a => a ∆ U, fun a => a ∆ U, fun _ => by simp, fun _ => by simp⟩
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, translate, symmDiff_symmDiff_cancel_right,
    symmDiff_assoc, ite_mul, zero_mul, mul_ite, mul_zero, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [← sum_filter, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, overlap, div_eq_mul_inv]
  congr 3
  ext
  simp [and_comm]

abbrev Features (N : ℕ) := (Fin N → Fin 3) × Finset (Fin N)

def sphereVector (O : Finset (Fin N)) (A : Finset (Finset (Fin N)))
    (p : Word N × Word N) : EuclideanSpace ℝ (Features N) :=
  WithLp.toLp 2 fun b =>
    (∏ i, axis (decide (i ∈ O)) (p.1 i) (p.2 i) (b.1 i)) * translate A (supportOf p) b.2

theorem sphereVector_inner (O : Finset (Fin N)) (A : Finset (Finset (Fin N)))
    (p q : Word N × Word N) :
    ⟪sphereVector O A p, sphereVector O A q⟫_ℝ =
      sphereKernel O A (absPattern ![p.1, q.2, p.2, q.1]) := by
  let a := absPattern ![p.1, q.2, p.2, q.1]
  have hw : changed a = supportOf p ∆ supportOf q := by
    ext i
    simp only [changed, supportOf, mem_symmDiff, mem_filter, mem_univ, true_and,
      a, absPattern, absCoord, coordDiff, Fin.ext_iff]
    change (((p.1 i).toNat : ℤ) + (q.2 i).toNat - (p.2 i).toNat -
      (q.1 i).toNat).natAbs = 1 ↔ _
    cases p.1 i <;> cases p.2 i <;> cases q.1 i <;> cases q.2 i <;> norm_num
  let f (p : Word N × Word N) (i : Fin N) := axis (decide (i ∈ O)) (p.1 i) (p.2 i)
  have hf (i : Fin N) : localValue (decide (i ∈ O)) (a i) =
      ∑ b, f p i b * f q i b := (axis_inner _ (p.1 i) (p.2 i) (q.1 i) (q.2 i) (a i) rfl).symm
  change _ = (∏ i, localValue (decide (i ∈ O)) (a i)) * overlap A (changed a)
  simp_rw [hf]
  rw [hw, ← translates_inner, Fintype.prod_sum, sum_mul, PiLp.inner_apply,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [sphereVector, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
    prod_mul_distrib, f]
  ring

theorem simultaneous_sphere_pruning (O : Finset (Fin N))
    {C : Finset (Word N)} (hC : IsB3 C) (hne : C.Nonempty) :
    ∃ S ⊆ C, ((C.card : ℝ) / 2 ≤ S.card) ∧
      ∀ t ∈ range (O.card + 1), ∀ x ∈ S,
        weightedDegree C (sphereKernel O (O.powersetCard t)) x ≤
          12 * ((O.card : ℝ) + 1) *
            (1 + patternMass (sphereKernel O (O.powersetCard t)) / C.card) := by
  have hgram (t : ℕ) (ht : t ∈ range (O.card + 1)) :
      pairEnergy C (sphereKernel O (O.powersetCard t)) ^ 2 ≤
        quadEnergy C (sphereKernel O (O.powersetCard t)) := by
    have ht' : t ≤ O.card := Nat.le_of_lt_succ (mem_range.mp ht)
    exact pairEnergy_sq_le_quadEnergy_of_normalized_gram C _ (sphereVector O _)
      (sphereKernel_nonneg _ _) (sphereKernel_zero _ (powersetCard_nonempty.mpr ht'))
      (fun p _ q _ => sphereVector_inner _ _ p q)
  simpa using exists_pruned_of_gram (range (O.card + 1)) hC hne
    (fun t => sphereKernel O (O.powersetCard t)) (fun _ _ => sphereKernel_nonneg _ _) hgram

private def charge (O U : Finset (Fin N)) (r : ℝ) (i : Fin N) (b : Fin 3) : ℝ :=
  (if b = 1 then cEnt else 1) * localValue (decide (i ∈ O)) b *
    (if (i ∈ U ∧ b ≠ 1) ∨ (i ∉ U ∧ b = 1) then r else 1)

private theorem charge_product (O U : Finset (Fin N)) (r : ℝ) (a : Fin N → Fin 3) :
    ∏ i, charge O U r i (a i) =
      cEnt ^ countOnes a * (∏ i, localValue (decide (i ∈ O)) (a i)) *
        r ^ (U ∆ changed a).card := by
  have he : (univ.filter fun i => (i ∈ U ∧ a i ≠ 1) ∨ (i ∉ U ∧ a i = 1)) =
      U ∆ changed a := by
    ext i
    simp [changed, mem_symmDiff, and_comm]
  simp only [charge, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, he, countOnes]

private theorem sum_charge (O U : Finset (Fin N)) (hU : U ⊆ O) (r : ℝ) :
    (∑ a : Fin N → Fin 3, ∏ i, charge O U r i (a i)) =
      (r + cEnt / Real.sqrt 2) ^ U.card *
        (1 + cEnt / Real.sqrt 2 * r) ^ (O.card - U.card) := by
  rw [← Fintype.prod_sum (charge O U r)]
  let f (i : Fin N) := ∑ b, charge O U r i b
  have hout (i : Fin N) (_ : i ∈ univ) (hi : i ∉ O) : f i = 1 := by
    have hn : i ∉ U := fun h => hi (hU h)
    simp [f, Fin.sum_univ_three, charge, localValue, hi, hn]
  have hright (i : Fin N) (hi : i ∈ O \ U) : f i = 1 + cEnt / Real.sqrt 2 * r := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    simp [f, Fin.sum_univ_three, charge, localValue, h₁, h₂, div_eq_mul_inv]
  have hleft (i : Fin N) (hi : i ∈ U) : f i = r + cEnt / Real.sqrt 2 := by
    simp [f, Fin.sum_univ_three, charge, localValue, hi, hU hi, div_eq_mul_inv]
  change (∏ i, f i) = _
  rw [← prod_subset (subset_univ O) hout, ← prod_sdiff hU,
    prod_congr rfl hright, prod_congr (s₁ := U) rfl hleft, prod_const, prod_const,
    card_sdiff_of_subset hU, mul_comm]

/-- Evaluate the nonnegative generating function before keeping the sphere
coefficient. This avoids an auxiliary binomial convolution. -/
theorem sphere_mass_bound (O : Finset (Fin N)) {t : ℕ} (ht : t ≤ O.card)
    {x : ℝ} (hx : 0 < x) :
    patternMass (sphereKernel O (O.powersetCard t)) * x ^ t ≤
      (1 + x) ^ t * (1 + 153961 / 100000 * x) ^ (O.card - t) := by
  let A := O.powersetCard t
  let z := cEnt / Real.sqrt 2
  have hz : 0 < z := div_pos cEnt_pos (by positivity)
  let r := z * x
  have hr : 0 < r := mul_pos hz hx
  have hA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr ht)
  have hinner (a : Fin N → Fin 3) :
      cEnt ^ countOnes a * sphereKernel O A a * r ^ t * A.card ≤
        ∑ U ∈ A, ∏ i, charge O U r i (a i) := by
    let S := A.filter fun U => U ∆ changed a ∈ A
    calc
      _ = ∑ _U ∈ S, cEnt ^ countOnes a *
          (∏ i, localValue (decide (i ∈ O)) (a i)) * r ^ t := by
        rw [sum_const, nsmul_eq_mul, sphereKernel, overlap]
        unfold S
        field_simp
      _ = ∑ U ∈ S, ∏ i, charge O U r i (a i) := by
        refine sum_congr rfl fun U hU => ?_
        rw [charge_product, (mem_powersetCard.mp (mem_filter.mp hU).2).2]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => ?_
        rw [charge_product]
        have hv : 0 ≤ ∏ i, localValue (decide (i ∈ O)) (a i) := by
          refine prod_nonneg fun i _ => ?_
          unfold localValue
          split_ifs <;> positivity
        positivity [cEnt_pos]
  have hs := sum_le_sum (s := univ) fun a _ => hinner a
  rw [← sum_mul, ← sum_mul, sum_comm] at hs
  have hsum (U : Finset (Fin N)) (hU : U ∈ A) :
      (∑ a : Fin N → Fin 3, ∏ i, charge O U r i (a i)) =
        (r + z) ^ t * (1 + z * r) ^ (O.card - t) := by
    rw [sum_charge O U (mem_powersetCard.mp hU).1, (mem_powersetCard.mp hU).2]
  rw [sum_congr rfl hsum, sum_const, nsmul_eq_mul, mul_comm (A.card : ℝ)] at hs
  have h := le_of_mul_le_mul_right hs hA
  rw [show r + z = z * (1 + x) by unfold r; ring,
    show z * r = z ^ 2 * x by unfold r; ring, mul_pow, mul_pow] at h
  change patternMass (sphereKernel O A) * _ ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + z ^ 2 * x)
      (add_le_add_right (mul_le_mul_of_nonneg_right cEnt_sq_div_two_le hx.le) 1) _)
    (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos hz t)
  unfold patternMass
  convert h using 1 <;> ring

end BinaryThree.DistanceShell
end

noncomputable section
namespace BinaryThree.DistanceShell
open Finset BinaryThreeMixed
open scoped symmDiff InnerProductSpace
variable {n p N : ℕ}

abbrev W (n p : ℕ) := Word (n + (p + p))
def flatten (x : MixedWord n p) : W n p :=
  Fin.append x.1 (Fin.append (fun j => decide (x.2 j = 1)) (fun j => decide (x.2 j = 2)))

theorem flat_inj : Function.Injective (flatten (n := n) (p := p)) := by
  intro x y h
  apply Prod.ext
  · funext i
    simpa [flatten] using congrFun h (Fin.castAdd (p + p) i)
  · funext i
    have h₁ := congrFun h (Fin.natAdd n (Fin.castAdd p i))
    have h₂ := congrFun h (Fin.natAdd n (Fin.natAdd p i))
    simp only [flatten, Fin.append_left, Fin.append_right] at h₁ h₂
    generalize x.2 i = a, y.2 i = b at *
    fin_cases a <;> fin_cases b <;> simp_all

theorem flat_B3 {C : Finset (MixedWord n p)} (hc : IsMixedB3 C) :
    IsB3 (C.image flatten) := by
  intro f g hf hg h
  choose F hF eF using fun t => mem_image.mp (hf t)
  choose G hG eG using fun t => mem_image.mp (hg t)
  have h1 (a : Fin 3) : (letterVec a).1 = ((decide (a = 1)).toNat : ℤ) := by
    fin_cases a <;> rfl
  have h2 (a : Fin 3) : (letterVec a).2 = ((decide (a = 2)).toNat : ℤ) := by
    fin_cases a <;> rfl
  simp_rw [← eF, ← eG, flatten] at h
  obtain ⟨σ,hσ⟩ := hc F G hF hG
    (fun i => by simpa using h (Fin.castAdd (p + p) i))
    (fun i => by
      simp_rw [h1, h2]
      constructor
      · exact_mod_cast (by
          simpa only [Fin.append_left, Fin.append_right] using h (Fin.natAdd n (Fin.castAdd p i)) :
          ∑ t, (decide ((F t).2 i = 1)).toNat = ∑ t, (decide ((G t).2 i = 1)).toNat)
      · exact_mod_cast (by
          simpa only [Fin.append_left, Fin.append_right] using h (Fin.natAdd n (Fin.natAdd p i)) :
          ∑ t, (decide ((F t).2 i = 2)).toNat = ∑ t, (decide ((G t).2 i = 2)).toNat))
  exact ⟨σ, fun t => by rw [← eG, ← eF, hσ]⟩

def ordinary (n p : ℕ) : Finset (Fin (n + (p + p))) :=
  univ.image (Fin.castAdd (p + p))

@[simp] theorem ordinary_card : (ordinary n p).card = n := by
  simp [ordinary, card_image_of_injective _ (Fin.castAdd_injective _ _)]

@[simp] theorem inOrd (i : Fin n) : Fin.castAdd (p + p) i ∈ ordinary n p :=
  mem_image_of_mem _ (mem_univ _)

@[simp] theorem outOrd (i : Fin (p + p)) : Fin.natAdd n i ∉ ordinary n p := by
  simp only [ordinary, mem_image, not_exists]
  rintro j ⟨_,h⟩
  have := congrArg Fin.val h
  simp at this
  omega

private abbrev Sign (n p : ℕ) := Fin (n + (p + p)) → Fin 3

private def assemble (n p : ℕ) :
    ((Fin n → Fin 3) × (Fin p → Fin 3 × Fin 3)) ≃ Sign n p :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.arrowProdEquivProdArrow _ _ _).trans
    (Fin.appendEquiv p p))).trans (Fin.appendEquiv n (p + p))

private def tag (y : ℝ) (a b : Fin 3) : ℝ :=
  if a = 2 ∧ b = 2 then 1 else if a = b then 0 else y

private def coeff (n p : ℕ) (y : ℝ) (b : Sign n p) : ℝ :=
  (∏ i : Fin n, axis true false false (b (Fin.castAdd (p + p) i))) *
    ∏ i : Fin p, tag y (b (Fin.natAdd n (Fin.castAdd p i))) (b (Fin.natAdd n (Fin.natAdd p i)))

private theorem sum_assemble (f : Fin n → Fin 3 → ℝ) (g : Fin p → Fin 3 × Fin 3 → ℝ)
    (w : Sign n p → ℝ)
    (hw : ∀ a (b : Fin p → Fin 3 × Fin 3),
        w (Fin.append a (Fin.append (fun i => (b i : Fin 3 × Fin 3).1)
        (fun i => (b i).2))) = (∏ i, f i (a i)) * ∏ i, g i (b i)) :
    ∑ z, w z = (∏ i, ∑ a, f i a) * ∏ i, ∑ b, g i b := by
  rw [← Equiv.sum_comp (assemble n p), Fintype.sum_prod_type,
    Fintype.prod_sum, Fintype.prod_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => hw a b

private theorem coeff_norm (y : ℝ) :
    ∑ b, coeff n p y b * coeff n p y b = (1 + 6 * y ^ 2) ^ p := by
  let f (_ : Fin n) (a : Fin 3) := axis true false false a * axis true false false a
  let g (_ : Fin p) (b : Fin 3 × Fin 3) := tag y b.1 b.2 * tag y b.1 b.2
  have hf (i : Fin n) : ∑ a, f i a = 1 := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num [f, Fin.sum_univ_three, axis, h]
  have hg (i : Fin p) : ∑ b, g i b = 1 + 6 * y ^ 2 := by
    norm_num [g, Fintype.sum_prod_type, Fin.sum_univ_three, tag]
    ring
  rw [sum_assemble f g]
  · simp [hf, hg]
  · intro a b
    simp only [coeff, f, g, Fin.append_left, Fin.append_right, prod_mul_distrib]
    ring
private def axes (O : Finset (Fin N)) (r : Word N × Word N) (b : Fin N → Fin 3) : ℝ :=
  ∏ i, axis (decide (i ∈ O)) (r.1 i) (r.2 i) (b i)

private theorem axes_inner (x z : MixedWord n p) (y : ℝ) :
    ∑ b, axes (ordinary n p) (flatten x, flatten z) b * coeff n p y b =
      (Real.sqrt 2)⁻¹ ^ distance x.1 z.1 * y ^ distance x.2 z.2 := by
  let f (i : Fin n) (a : Fin 3) := axis true (x.1 i) (z.1 i) a * axis true false false a
  let g (i : Fin p) (b : Fin 3 × Fin 3) :=
    axis false (decide (x.2 i = 1)) (decide (z.2 i = 1)) b.1 *
    axis false (decide (x.2 i = 2)) (decide (z.2 i = 2)) b.2 * tag y b.1 b.2
  have hf (i : Fin n) : ∑ a, f i a = if x.1 i ≠ z.1 i then (Real.sqrt 2)⁻¹ else 1 := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    unfold f
    cases x.1 i <;> cases z.1 i <;> norm_num [Fin.sum_univ_three, axis, h]
  have hg (i : Fin p) : ∑ b, g i b = if x.2 i ≠ z.2 i then y else 1 := by
    unfold g
    generalize x.2 i = a, z.2 i = b
    fin_cases a <;> fin_cases b <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, tag, axis]
  rw [sum_assemble f g]
  · simp only [hf, hg, prod_ite, prod_const, one_pow, mul_one, distance]
  · intro a b
    unfold axes
    rw [Fin.prod_univ_add, Fin.prod_univ_add (a := p) (b := p)]
    simp only [coeff, f, g, flatten, Fin.append_left, Fin.append_right, prod_mul_distrib,
      inOrd, outOrd, decide_true, decide_false]
    ring

private def mask (O : Finset (Fin N)) (b : Fin N → Fin 3) :=
  univ.filter fun i => i ∉ O ∧ b i ≠ 2

private theorem mask_eq {O : Finset (Fin N)} {r : Word N × Word N} {b : Fin N → Fin 3}
    (h : axes O r b ≠ 0) : mask O b = supportOf r \ O := by
  ext i
  simp only [mask, supportOf, mem_sdiff, mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ O
  · simp [hi]
  have ha : axis (decide (i ∈ O)) (r.1 i) (r.2 i) (b i) ≠ 0 :=
    fun he => h (prod_eq_zero (mem_univ i) he)
  simp only [hi, decide_false] at ha
  cases hx : r.1 i <;> cases hz : r.2 i <;> generalize hb : b i = a at * <;>
    fin_cases a <;> norm_num [hx, hz, axis, hi] at *

private theorem overlap_lower (O D : Finset (Fin N)) (u v : ℕ) :
    (O ∩ D).card.choose u * (O.card - (O ∩ D).card).choose v ≤
      ((O.powersetCard (u + v)).filter fun a =>
        a ∆ (O ∩ D) ∈ O.powersetCard ((O ∩ D).card - u + v)).card := by
  let S := O ∩ D
  have hs : S ⊆ O := inter_subset_left
  let A := S.powersetCard u ×ˢ (O \ S).powersetCard v
  let f := fun q : Finset (Fin N) × Finset (Fin N) => q.1 ∪ q.2
  have split (q) (hq : q ∈ A) :
      (f q ∩ S = q.1) ∧ (f q \ S = q.2) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hq
    have h := (mem_powersetCard.mp h₁).1
    have h' := (mem_powersetCard.mp h₂).1
    constructor <;> ext i <;> simp only [f, mem_inter, mem_sdiff, mem_union] <;>
      have hi : i ∈ q.1 → i ∈ S := fun e => h e
    all_goals
      have hj : i ∈ q.2 → i ∉ S := fun e => (mem_sdiff.mp (h' e)).2
      tauto
  have inj : Set.InjOn f ↑A := by
    intro a ha b hb he
    exact Prod.ext (by rw [← (split a ha).1, he, (split b hb).1])
      (by rw [← (split a ha).2, he, (split b hb).2])
  have hc : (A.image f).card = S.card.choose u * (O.card - S.card).choose v := by
    rw [card_image_of_injOn inj]
    simp [A, card_sdiff_of_subset hs]
  change S.card.choose u * (O.card - S.card).choose v ≤ _
  rw [← hc]
  apply card_le_card
  intro a ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨h₁,h₂⟩ := mem_product.mp hq
  obtain ⟨h₁,hc₁⟩ := mem_powersetCard.mp h₁
  obtain ⟨h₂,hc₂⟩ := mem_powersetCard.mp h₂
  have hdis (U) (hu : U ⊆ S) : Disjoint U q.2 :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (h₂ hj)).2 (hu hi)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (h₁.trans hs)
    (h₂.trans sdiff_subset), ?_⟩, ?_⟩
  · rw [show f q = q.1 ∪ q.2 from rfl, card_union_of_disjoint (hdis _ h₁), hc₁, hc₂]
  · have he : f q ∆ S = (S \ q.1) ∪ q.2 := by
      ext i
      have hi : i ∈ q.1 → i ∈ S := fun e => h₁ e
      have hj : i ∈ q.2 → i ∉ S := fun e => (mem_sdiff.mp (h₂ e)).2
      simp only [f, mem_symmDiff, mem_union, mem_sdiff]
      tauto
    change f q ∆ S ∈ O.powersetCard (S.card - u + v)
    rw [he]
    refine mem_powersetCard.mpr ⟨union_subset (sdiff_subset.trans hs)
      (h₂.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint (hdis _ sdiff_subset), card_sdiff_of_subset h₁, hc₁, hc₂]

private def probe (n p l : ℕ) (y : ℝ) : EuclideanSpace ℝ (Features (n + (p + p))) :=
  WithLp.toLp 2 fun b => if b.2 ∆ mask (ordinary n p) b.1 ∈ (ordinary n p).powersetCard l
    then coeff n p y b.1 else 0

private theorem probe_sq (l : ℕ) (y : ℝ) :
    ⟪probe n p l y, probe n p l y⟫_ℝ =
      (1 + 6 * y ^ 2) ^ p * n.choose l := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, ← coeff_norm (n := n), sum_mul]
  refine sum_congr rfl fun b _ => ?_
  let U := mask (ordinary n p) b
  let e : Equiv.Perm (Finset (Fin (n + (p + p)))) :=
    ⟨fun a => a ∆ U, fun a => a ∆ U, fun _ => by simp, fun _ => by simp⟩
  rw [← Equiv.sum_comp e]
  simp only [probe, e, U, Equiv.coe_fn_mk, WithLp.ofLp_toLp, RCLike.inner_apply,
    conj_trivial, symmDiff_symmDiff_cancel_right, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [← sum_filter, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, inter_self, sum_const, nsmul_eq_mul]
  simp [card_powersetCard, mul_comm]

private theorem probe_inner (r : W n p × W n p) (l t : ℕ) (y : ℝ) :
    let O := ordinary n p
    let A := O.powersetCard t
    ⟪sphereVector O A r, probe n p l y⟫_ℝ =
      (∑ b, axes O r b * coeff n p y b) *
      ((A.filter fun a => a ∆ (O ∩ supportOf r) ∈ O.powersetCard l).card *
        (Real.sqrt A.card)⁻¹) := by
  intro O A
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  let U := supportOf r
  let e : Equiv.Perm (Finset (Fin (n + (p + p)))) :=
    ⟨fun a => a ∆ U, fun a => a ∆ U, fun _ => by simp, fun _ => by simp⟩
  rw [← Equiv.sum_comp e]
  simp only [sphereVector, probe, e, U, Equiv.coe_fn_mk, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, translate, symmDiff_symmDiff_cancel_right]
  by_cases h : axes O r b = 0
  · unfold axes at h
    simp [h, axes]
  have he : supportOf r ∆ mask (ordinary n p) b = O ∩ supportOf r := by
    rw [mask_eq h]
    ext i
    simp only [mem_symmDiff, mem_sdiff, mem_inter]
    tauto
  simp only [symmDiff_assoc, he, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [← sum_filter, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  unfold axes O A
  ring

private theorem flat_card (x z : MixedWord n p) :
    (ordinary n p ∩ supportOf (flatten x, flatten z)).card = distance x.1 z.1 := by
  have he : ordinary n p ∩ supportOf (flatten x, flatten z) =
      (ordinary n p).filter fun i => flatten x i ≠ flatten z i := by
    ext i
    simp [supportOf]
  rw [he, ordinary, filter_image, card_image_of_injective _ (Fin.castAdd_injective _ _)]
  simp [flatten, distance]

/-- Lower bound from projecting the sphere translate onto one layer,
with a free positive weight on nonzero ternary differences. -/
def layerRatio (n p d e u v : ℕ) (y : ℝ) : ℝ :=
  ((d.choose u : ℝ) * (n - d).choose v) ^ 2 * (y ^ 2) ^ e /
    ((2 : ℝ) ^ d * n.choose (u + v) * n.choose (d - u + v) * (1 + 6 * y ^ 2) ^ p)

theorem layer_energy {d e : ℕ} (hd : d ≤ n) (P : Finset (W n p × W n p))
    (hP : ∀ r ∈ P, ∃ x z : MixedWord n p, r = (flatten x, flatten z) ∧
      distance x.1 z.1 = d ∧ distance x.2 z.2 = e)
    {u v : ℕ} (hu : u ≤ d) (hv : v ≤ n - d) {y : ℝ} (hy : 0 < y) :
    (P.card : ℝ) ^ 2 * layerRatio n p d e u v y ≤
      crossEnergy P (sphereKernel (ordinary n p) ((ordinary n p).powersetCard (u + v))) := by
  let O := ordinary n p
  let A := O.powersetCard (u + v)
  let F := sphereVector O A
  let g := probe n p (d - u + v) y
  let c := (Real.sqrt 2)⁻¹ ^ d * y ^ e *
    (((d.choose u : ℝ) * (n - d).choose v) * (Real.sqrt (n.choose (u + v)))⁻¹)
  have hc : 0 ≤ c := by unfold c; positivity
  have hp (r) (hr : r ∈ P) : c ≤ ⟪F r,g⟫_ℝ := by
    obtain ⟨x,z,rfl,h₁,h₂⟩ := hP r hr
    dsimp only [F, g, A, O]
    rw [probe_inner]
    rw [axes_inner, h₁, h₂, card_powersetCard, ordinary_card]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := overlap_lower (ordinary n p) (supportOf (flatten x, flatten z)) u v
    rw [flat_card, h₁, ordinary_card] at h
    exact_mod_cast h
  have hh : (P.card : ℝ) * c ≤ ⟪∑ r ∈ P, F r,g⟫_ℝ := by
    rw [sum_inner]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hp
  have hsum : ⟪∑ r ∈ P, F r,∑ r ∈ P, F r⟫_ℝ =
      crossEnergy P (sphereKernel O A) := by
    simp only [sum_inner, inner_sum, F, sphereVector_inner, crossEnergy]
    rw [sum_comm]
  have hcs := real_inner_mul_inner_self_le (∑ r ∈ P, F r) g
  rw [hsum, show g = probe n p (d - u + v) y from rfl, probe_sq, ← sq] at hcs
  have h := (pow_le_pow_left₀ (by positivity) hh 2).trans hcs
  have h₁ : 0 < (n.choose (u + v) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h₂ : 0 < (n.choose (d - u + v) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : c ^ 2 = (2 : ℝ)⁻¹ ^ d * (y ^ 2) ^ e *
      (((d.choose u : ℝ) * (n - d).choose v) ^ 2 * (n.choose (u + v) : ℝ)⁻¹) := by
    unfold c
    rw [mul_pow, mul_pow, mul_pow _ (Real.sqrt _)⁻¹,
      ← pow_mul, mul_comm d, pow_mul, inv_pow, Real.sq_sqrt (by norm_num),
      ← pow_mul, mul_comm e, pow_mul, inv_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  rw [mul_pow, hc2] at h
  change _ ≤ crossEnergy P (sphereKernel O A)
  apply le_of_mul_le_mul_right _ (show 0 < (1 + 6 * y ^ 2) ^ p *
    (n.choose (d - u + v) : ℝ) by positivity)
  refine le_trans (le_of_eq ?_) h
  unfold layerRatio
  rw [inv_pow]
  field_simp

/-- Simultaneous finite shell bound. The same shell works for every choice of
the two overlap counts and both positive parameters. -/
theorem mixed_layer_alternative {C : Finset (MixedWord n p)}
    (hc : IsMixedB3 C) (hne : C.Nonempty)
    (hlarge : 8 ≤ (C.card : ℝ) * ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p)) :
    ∃ d ≤ n, ∃ e ≤ p, ∃ R : ℕ,
      (C.card : ℝ) ^ 2 * ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p) / 8 ≤
        ((n : ℝ) + 1) * ((p : ℝ) + 1) *
          (R * ((1 / 2 : ℝ) ^ d * (13 / 50 : ℝ) ^ e)) ∧
      ∀ u ≤ d, ∀ v ≤ n - d, ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y →
        (R : ℝ) * layerRatio n p d e u v y ≤ 52 * (n + 1 : ℝ) ∨
        (R : ℝ) ^ 2 * layerRatio n p d e u v y ≤ 52 * (n + 1 : ℝ) * C.card *
          ((1 + x) ^ (u + v) * (1 + 153961 / 100000 * x) ^ (n - (u + v)) / x ^ (u + v)) := by
  let O := ordinary n p
  have hf := flat_B3 hc
  have hn := hne.image flatten
  obtain ⟨S,hS,hhalf,hdeg⟩ := simultaneous_sphere_pruning O hf hn
  let B := C.filter fun z => flatten z ∈ S
  have hB : B.image flatten = S := by
    ext w
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hz).2
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (hS h)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,h⟩)
  have hcard : B.card = S.card := by rw [← hB, card_image_of_injective _ flat_inj]
  rw [card_image_of_injective _ flat_inj, ← hcard] at hhalf
  obtain ⟨d,hd,e,he,hm⟩ := mixed_frequent_shell (show B ⊆ C from filter_subset _ _) hhalf hlarge
  let Q := B.offDiag.filter fun z => distance z.1.1 z.2.1 = d ∧ distance z.1.2 z.2.2 = e
  let f := Prod.map (flatten (n := n) (p := p)) (flatten (n := n) (p := p))
  let P := Q.image f
  have hpc : P.card = Q.card :=
    card_image_of_injective _ (Prod.map_injective.mpr ⟨flat_inj, flat_inj⟩)
  have hp (r) (hr : r ∈ P) : r ∈ (C.image flatten).offDiag ∧ r.1 ∈ S ∧ r.2 ∈ S ∧
      ∃ x z : MixedWord n p, r = (flatten x, flatten z) ∧
        distance x.1 z.1 = d ∧ distance x.2 z.2 = e := by
    obtain ⟨⟨x,z⟩,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨ho,hdz⟩ := mem_filter.mp hq
    obtain ⟨hx,hz,hne⟩ := mem_offDiag.mp ho
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hz,h₂⟩ := mem_filter.mp hz
    refine ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hz,
      fun h => hne (flat_inj h)⟩, h₁,h₂,x,z,rfl,hdz⟩
  refine ⟨d,hd,e,he,P.card,by rw [hpc]; exact hm,?_⟩
  intro u hu v hv x hx y hy
  have ht : u + v ≤ O.card := by rw [ordinary_card]; omega
  have hl := layer_energy hd P (fun r hr => (hp r hr).2.2.2) hu hv hy
  have hdg := hdeg (u + v) (mem_range.mpr (Nat.lt_succ_of_le ht))
  have hupp := pruned_crossEnergy hf hn (P := P) (fun r hr => (hp r hr).1)
    (sphereKernel O (O.powersetCard (u + v))) (sphereKernel_nonneg _ _)
    (L := (O.card : ℝ) + 1) (by simp) (fun r hr =>
      ⟨hdg _ (hp r hr).2.1, hdg _ (hp r hr).2.2.1⟩)
  have h := shell_energy_alternatives (by simp) hl hupp
  have hyb := (le_div_iff₀ (pow_pos hx _)).mpr (sphere_mass_bound O ht hx)
  rw [card_image_of_injective _ flat_inj, show O.card = n from ordinary_card] at h
  rw [show O.card = n from ordinary_card] at hyb
  exact h.imp_right fun hb => hb.trans (mul_le_mul_of_nonneg_left hyb (by positivity))

open Real

def rowCost (n p d e : ℕ) : ℝ :=
  logb 2 ((1 / 2 : ℝ) ^ d * (13 / 50 : ℝ) ^ e) -
  logb 2 ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p)

/-- Scalar certificate at the actual integer lengths. -/
def LayerCertificate (n p : ℕ) (B : ℝ) : Prop :=
  rowCost n p 0 0 ≤ B * n ∧
  ∀ d ≤ n, ∀ e ≤ p, ∃ u ≤ d, ∃ v ≤ n - d, ∃ x : ℝ, 0 < x ∧ ∃ y : ℝ, 0 < y ∧
    rowCost n p d e - logb 2 (layerRatio n p d e u v y) ≤
      2 * (B * n) + 8 + 7 * logb 2 ((n : ℝ) + 1) ∧
    2 * rowCost n p d e - logb 2 (layerRatio n p d e u v y) +
      logb 2 ((1 + x) ^ (u + v) * (1 + 153961 / 100000 * x) ^ (n - (u + v)) /
        x ^ (u + v)) ≤ 3 * (B * n) + 8 + 7 * logb 2 ((n : ℝ) + 1)

private theorem numeric_rate {M R U V L H A Y b : ℝ}
    (hm : 0 < M) (hu : 0 < U) (hv : 0 < V) (hl : 1 ≤ L)
    (hh : 0 < H) (hh' : H ≤ L) (ha : 0 < A) (hy : 0 < Y)
    (hr : M ^ 2 * U / 8 ≤ L * H * (R * V))
    (h : R * A ≤ 52 * L ∨ R ^ 2 * A ≤ 52 * L * M * Y)
    (h₁ : logb 2 V - logb 2 U - logb 2 A ≤ 2 * b + 8 + 7 * logb 2 L)
    (h₂ : 2 * (logb 2 V - logb 2 U) - logb 2 A + logb 2 Y ≤ 3 * b + 8 + 7 * logb 2 L) :
    logb 2 M ≤ b + 10 + 5 * logb 2 L := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hL : 0 < L := by linarith
  have hR : 0 < R := by
    by_contra! hR
    exact (not_lt_of_ge ((hr.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hR hv.le))))) (by positivity)
  have ht := logb_le_logb_of_le hb (by positivity) hr
  have h8 : logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, logb_pow, logb_self_eq_one hb]; norm_num
  have h52 : logb 2 52 ≤ 6 := by
    have ht' := logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 52)
      (by norm_num : (52 : ℝ) ≤ 2 ^ 6)
    rw [logb_pow, logb_self_eq_one hb] at ht'
    norm_num at ht'
    exact ht'
  have hhl := logb_le_logb_of_le hb hh hh'
  have hll := logb_nonneg hb hl
  rw [logb_div (by positivity) (by positivity), logb_mul (by positivity) hu.ne',
    logb_pow, Nat.cast_ofNat, h8, logb_mul (by positivity) (by positivity),
    logb_mul hL.ne' hh.ne', logb_mul hR.ne' hv.ne'] at ht
  rcases h with h | h
  · have ht' := logb_le_logb_of_le hb (by positivity) h
    rw [logb_mul hR.ne' ha.ne', logb_mul (by positivity) hL.ne'] at ht'
    linarith only [ht,ht',hhl,h₁,h52,hll]
  · have ht' := logb_le_logb_of_le hb (by positivity) h
    rw [logb_mul (by positivity) ha.ne', logb_pow, Nat.cast_ofNat,
      logb_mul (by positivity) hy.ne', logb_mul (by positivity) hm.ne',
      logb_mul (by positivity) hL.ne'] at ht'
    linarith only [ht,ht',hhl,h₂,h52,hll]

theorem mixed_rate_of_certificate {C : Finset (MixedWord n p)}
    (hc : IsMixedB3 C) (hne : C.Nonempty) (hp : p ≤ n)
    {B : ℝ} (h : LayerCertificate n p B) :
    logb 2 (C.card : ℝ) ≤ B * n + 10 + 5 * logb 2 ((n : ℝ) + 1) := by
  have hm : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  by_cases hl : 8 ≤ (C.card : ℝ) * ((3 / 4 : ℝ) ^ n * (38 / 75 : ℝ) ^ p)
  · obtain ⟨d,hd,e,he,R,hr,ha⟩ := mixed_layer_alternative hc hne hl
    obtain ⟨u,hu,v,hv,x,hx,y,hy,h₁,h₂⟩ := h.2 d hd e he
    refine numeric_rate hm (by positivity) (by positivity) (by simp) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hp 1) ?_ (by positivity)
      hr (ha u hu v hv x hx y hy) h₁ h₂
    have h₃ := Nat.choose_pos hu
    have h₄ := Nat.choose_pos hv
    have h₅ := Nat.choose_pos (show u + v ≤ n by omega)
    have h₆ := Nat.choose_pos (show d - u + v ≤ n by omega)
    unfold layerRatio
    positivity
  · have hb : (1 : ℝ) < 2 := by norm_num
    have ht := logb_le_logb_of_le hb (by positivity) (le_of_not_ge hl)
    rw [logb_mul hm.ne' (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num,
      logb_pow, logb_self_eq_one hb] at ht
    have h₀ := h.1
    simp only [rowCost, pow_zero, mul_one, logb_one] at h₀
    norm_num at ht
    linarith only [h₀,ht,logb_nonneg hb (show 1 ≤ (n : ℝ) + 1 by simp)]

end BinaryThree.DistanceShell
end

namespace BinaryThree.DistanceShell
open Finset
/-- The exact binomial-mode inequality, in natural numbers. -/
theorem mode_bound (k j : ℕ) (hj : j ≤ k) :
    k^k ≤ (k+1) * (k.choose j * j^j * (k-j)^(k-j)) := by
  let f : ℕ → ℕ := fun i => k.choose i * j^i * (k-j)^(k-i)
  have hup : ∀ i, i < j → f i ≤ f (i+1) := by
    intro i hi
    have hik : i < k := by omega
    have hc := Nat.choose_succ_right_eq k i
    simp only [f]
    have e1 : (k-j)^(k-i) = (k-j)^(k-(i+1)) * (k-j) := by
      rw [← pow_succ]; congr 1; omega
    rw [e1, pow_succ]
    have key : (k-j)*(i+1) ≤ (k-i)*j := by
      obtain ⟨a, rfl⟩ : ∃ a, k = j + a := ⟨k-j, by omega⟩
      have : j + a - j = a := by omega
      rw [this]
      have : j + a - i = (j - i) + a := by omega
      rw [this]
      have hji : i + 1 ≤ j := hi
      nlinarith
    have hpos : 0 < i+1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc k.choose i * j^i * ((k-j)^(k-(i+1)) * (k-j)) * (i+1)
        = k.choose i * j^i * (k-j)^(k-(i+1)) * ((k-j)*(i+1)) := by ring
      _ ≤ k.choose i * j^i * (k-j)^(k-(i+1)) * ((k-i)*j) := Nat.mul_le_mul_left _ key
      _ = (k.choose i * (k-i)) * (j^i * j) * (k-j)^(k-(i+1)) := by ring
      _ = (k.choose (i+1) * (i+1)) * (j^i * j) * (k-j)^(k-(i+1)) := by rw [hc]
      _ = k.choose (i+1) * (j^i * j) * (k-j)^(k-(i+1)) * (i+1) := by ring
  have hdown : ∀ i, j ≤ i → i < k → f (i+1) ≤ f i := by
    intro i hji hik
    have hc := Nat.choose_succ_right_eq k i
    simp only [f]
    have e1 : (k-j)^(k-i) = (k-j)^(k-(i+1)) * (k-j) := by
      rw [← pow_succ]; congr 1; omega
    rw [e1, pow_succ]
    have key : (k-i)*j ≤ (i+1)*(k-j) := by
      obtain ⟨b, rfl⟩ : ∃ b, k = i + b := ⟨k-i, by omega⟩
      have : i + b - i = b := by omega
      rw [this]
      have : i + b - j = (i - j) + b := by omega
      rw [this]
      nlinarith
    have hpos : 0 < i+1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc k.choose (i+1) * (j^i * j) * (k-j)^(k-(i+1)) * (i+1)
        = (k.choose (i+1) * (i+1)) * j^i * (k-j)^(k-(i+1)) * j := by ring
      _ = (k.choose i * (k-i)) * j^i * (k-j)^(k-(i+1)) * j := by rw [hc]
      _ = k.choose i * j^i * (k-j)^(k-(i+1)) * ((k-i)*j) := by ring
      _ ≤ k.choose i * j^i * (k-j)^(k-(i+1)) * ((i+1)*(k-j)) := Nat.mul_le_mul_left _ key
      _ = k.choose i * j^i * ((k-j)^(k-(i+1)) * (k-j)) * (i+1) := by ring
  have hinc : ∀ d i, i + d ≤ j → f i ≤ f (i+d) := by
    intro d
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i h
      exact (ih i (by omega)).trans (hup (i+d) (by omega))
  have hdec : ∀ d i, j ≤ i → i + d ≤ k → f (i+d) ≤ f i := by
    intro d
    induction d with
    | zero => intro i _ _; simp
    | succ d ih =>
      intro i hi hk
      exact (hdown (i+d) (by omega) (by omega)).trans (ih i hi (by omega))
  have hmax : ∀ i, i ≤ k → f i ≤ f j := by
    intro i hi
    rcases Nat.le_total i j with h | h
    · have := hinc (j-i) i (by omega)
      rwa [Nat.add_sub_cancel' h] at this
    · have := hdec (i-j) j le_rfl (by omega)
      rwa [Nat.add_sub_cancel' h] at this
  have hsum : k^k = ∑ m ∈ Finset.range (k+1), f m := by
    have h := add_pow j (k-j) k
    rw [Nat.add_sub_cancel' hj] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro m _
    simp only [f, Nat.cast_id]; ring
  rw [hsum]
  calc ∑ m ∈ Finset.range (k+1), f m ≤ ∑ m ∈ Finset.range (k+1), f j :=
        Finset.sum_le_sum (fun m hm => hmax m (by have := Finset.mem_range.mp hm; omega))
    _ = (k+1) * (k.choose j * j^j * (k-j)^(k-j)) := by simp [f]

end BinaryThree.DistanceShell

noncomputable section
namespace BinaryThree.DistanceShell
open Real Finset
set_option linter.style.longLine false

def bits (x : ℝ) := logb 2 x

def H (x c : ℝ) := c * bits c - x * bits x - (c - x) * bits (c - x)

def tangent (x c r : ℝ) := -x * bits r - (c - x) * bits (1 - r)

private theorem bmul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x * y) = bits x + bits y := logb_mul hx.ne' hy.ne'

private theorem bdiv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x / y) = bits x - bits y := logb_div hx.ne' hy.ne'

private theorem bmono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    bits x ≤ bits y := logb_le_logb_of_le (by norm_num) hx h

private theorem bpow (x : ℝ) (k : ℕ) : bits (x ^ k) = k * bits x := logb_pow 2 x k

private theorem b2 : bits 2 = 1 := logb_self_eq_one (by norm_num)

private theorem b1 : bits 1 = 0 := logb_one

private theorem weighted_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * bits y - x * bits x ≤ (y - x) / log 2 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [zero_mul, sub_zero]
    positivity
  have ht := div_le_div_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy h))
    (show 0 ≤ log 2 by positivity)
  rw [log_div hy.ne' h.ne'] at ht
  have hv := mul_le_mul_of_nonneg_left ht h.le
  unfold bits logb
  convert hv using 1
  · ring
  · field_simp

theorem H_tangent {x c r : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hr : 0 < r) (hr' : r < 1) :
    H x c ≤ tangent x c r := by
  rcases (hx.trans hxc).eq_or_lt with h|h
  · have : x = 0 := by linarith
    simp [H,tangent,this,← h]
  have h1 := weighted_log hx (mul_pos h hr)
  have h2 := weighted_log (sub_nonneg.mpr hxc) (mul_pos h (sub_pos.mpr hr'))
  rw [bmul h hr] at h1
  rw [bmul h (sub_pos.mpr hr')] at h2
  unfold H tangent
  have hs := add_le_add h1 h2
  rw [← add_div, show c*r-x+(c*(1-r)-(c-x)) = 0 by ring, zero_div] at hs
  linarith only [hs]

private theorem H_at {x c : ℝ} (hx : 0 < x) (hxc : x < c) :
    H x c = tangent x c (x / c) := by
  have hc := hx.trans hxc
  unfold H tangent
  rw [show 1 - x / c = (c - x) / c by field_simp, bdiv hx hc, bdiv (sub_pos.mpr hxc) hc]
  ring

theorem H_scale {x c a : ℝ} (ha : 0 ≤ a) : H (a*x) (a*c) = a * H x c := by
  have hh (w : ℝ) : a*w * bits (a*w) = a*w*(bits a + bits w) := by
    by_cases hw : w = 0
    · simp [hw]
    rcases ha.eq_or_lt with h|h
    · simp [← h]
    rw [bits, logb_mul h.ne' hw]
    rfl
  unfold H
  rw [← mul_sub, hh, hh, hh]
  ring

theorem H_add {x c z d : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hz : 0 ≤ z) (hzd : z ≤ d) :
    H x c + H z d ≤ H (x + z) (c + d) := by
  by_cases h0 : x + z = 0
  · have hx0 : x = 0 := by linarith
    have hz0 : z = 0 := by linarith
    simp [H, hx0,hz0]
  by_cases h1 : x + z = c + d
  · have hx1 : x = c := by linarith
    have hz1 : z = d := by linarith
    simp [H,hx1,hz1]
  have h : 0 < x + z := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have h' : x + z < c + d := lt_of_le_of_ne (add_le_add hxc hzd) h1
  have hr := div_pos h (h.trans h')
  have hr' := (div_lt_one (h.trans h')).mpr h'
  rw [H_at h h']
  apply le_trans (add_le_add (H_tangent hx hxc hr hr') (H_tangent hz hzd hr hr'))
  unfold tangent
  exact le_of_eq (by ring)

private theorem choose_lower {m k : ℕ} (hk : k ≤ m) :
    H k m ≤ bits (m.choose k) + bits (m + 1) := by
  have hlog : 0 ≤ bits (m + 1) := logb_nonneg (by norm_num) (by simp)
  by_cases h₁ : k = 0
  · simpa [H,h₁,b1] using hlog
  by_cases h₂ : k = m
  · simpa [H,h₂,b1] using hlog
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (k : ℝ) < m := by exact_mod_cast (show k < m by omega)
  have hm := hk'.trans hm'
  have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  have h : (m : ℝ)^m ≤ (m + 1 : ℝ) * ((m.choose k : ℝ) * (k : ℝ)^k *
      ((m-k : ℕ) : ℝ)^(m-k)) := by exact_mod_cast mode_bound m k hk
  rw [Nat.cast_sub hk] at h
  have ht := bmono (by positivity) h
  have hmk := sub_pos.mpr hm'
  rw [bpow, bmul (by positivity) (by positivity), bmul (by positivity) (by positivity),
    bmul hc (by positivity), bpow, bpow, Nat.cast_sub hk] at ht
  unfold H
  linarith only [ht]

private theorem choose_upper {m k : ℕ} (hk : k ≤ m) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    bits (m.choose k) ≤ tangent k m r := by
  have hs := sub_pos.mpr hr'
  have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  have h : r^k * (1-r)^(m-k) * (m.choose k : ℝ) ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ range (m+1), r^j * (1-r)^(m-j) * (m.choose j : ℝ) :=
        single_le_sum (f := fun j => r^j * (1-r)^(m-j) * (m.choose j : ℝ))
          (fun j _ => by positivity) (mem_range.mpr (by omega))
      _ = 1 := by rw [← add_pow]; simp
  have ht := bmono (by positivity) h
  rw [bmul (by positivity) hc, bmul (by positivity) (by positivity),
    bpow, bpow, Nat.cast_sub hk, b1] at ht
  unfold tangent
  linarith only [ht]

private theorem endpoint {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) :
    H x c ≤ x * bits (c+1) + 3/2 := by
  rcases (hx.trans hxc).eq_or_lt with h|h
  · have : x = 0 := by linarith
    norm_num [H,this,← h]
  have hs := add_le_add (weighted_log hx zero_lt_one) (weighted_log (sub_nonneg.mpr hxc) h)
  rw [b1, ← add_div, show 1 - x + (c - (c - x)) = 1 by ring] at hs
  have ht : 1 / log 2 ≤ 3/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [log_two_gt_d9])
  have hu := mul_le_mul_of_nonneg_left (bmono h (show c ≤ c + 1 by linarith)) hx
  unfold H
  linarith only [hs, ht, hu]

private theorem rounded {m k : ℕ} {x : ℝ} (hk : k ≤ m) (hx : 0 ≤ x) (hxm : x ≤ m) :
    H x m ≤ H k m + |x-k| * bits (m+1) + 3/2 := by
  by_cases h₁ : k = 0
  · simpa [H,h₁,abs_of_nonneg hx] using endpoint hx hxm
  by_cases h₂ : k = m
  · have h := endpoint (sub_nonneg.mpr hxm) (show (m : ℝ) - x ≤ m by linarith)
    rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ (k : ℝ)-x by rw [h₂]; linarith), h₂]
    unfold H at *
    rw [sub_sub_cancel] at h
    simp only [sub_self, zero_mul]
    linarith only [h]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k + 1 ≤ m by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hkm : (k : ℝ) < m := by linarith
  have hm := hk0.trans hkm
  have hmk := sub_pos.mpr hkm
  have ht := H_tangent hx hxm (div_pos hk0 hm) ((div_lt_one hm).mpr hkm)
  unfold tangent at ht
  rw [show 1 - (k : ℝ)/m = ((m : ℝ)-k)/m by field_simp,
    bdiv hk0 hm, bdiv hmk hm] at ht
  have hklo := bmono zero_lt_one hk'
  have hmlo := bmono zero_lt_one (show (1 : ℝ) ≤ m-k by linarith)
  rw [b1] at hklo hmlo
  have hkhi := bmono hk0 (show (k : ℝ) ≤ m + 1 by linarith)
  have hmhi := bmono hmk (show (m : ℝ) - k ≤ m + 1 by linarith)
  have hw : |bits ((m : ℝ) - k) - bits k| ≤ bits (m+1) := abs_le.mpr (by constructor <;> linarith)
  have hu := mul_le_mul_of_nonneg_left hw (abs_nonneg (x-k))
  rw [← abs_mul] at hu
  unfold H at ht ⊢
  linarith only [ht, (le_abs_self _).trans hu]

private theorem rounding {a b : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hxa : x ≤ a) (hy : 0 ≤ y) (hyb : y ≤ b) :
    ∃ i ≤ a, ∃ j ≤ b, (i : ℝ) + j ≤ x+y ∧ |x-i| + |y-j| ≤ 1 := by
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  have hi : (i : ℝ) ≤ x := Nat.floor_le hx
  have hj : (j : ℝ) ≤ y := Nat.floor_le hy
  have hxi : x < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hyj : y < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hia : i ≤ a := Nat.floor_le_of_le hxa
  have hjb : j ≤ b := Nat.floor_le_of_le hyb
  by_cases h : x-i + (y-j) ≤ 1
  · exact ⟨i,hia,j,hjb,add_le_add hi hj,by rwa [abs_of_nonneg (sub_nonneg.mpr hi),
      abs_of_nonneg (sub_nonneg.mpr hj)]⟩
  by_cases h' : x-i ≤ y-j
  · have hlt : j < b := by exact_mod_cast (show (j : ℝ) < b by linarith)
    refine ⟨i,hia,j+1,hlt,?_ ,?_⟩
    · push_cast; linarith
    · push_cast
      rw [abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonpos (by linarith)]
      linarith
  · have hlt : i < a := by exact_mod_cast (show (i : ℝ) < a by linarith)
    refine ⟨i+1,hlt,j,hjb,?_ ,?_⟩
    · push_cast; linarith
    · push_cast
      rw [abs_of_nonpos (by linarith),abs_of_nonneg (sub_nonneg.mpr hj)]
      linarith

private theorem rounded_lower {n m k : ℕ} {x : ℝ} (hm : m ≤ n) (hk : k ≤ m)
    (hx : 0 ≤ x) (hxm : x ≤ m) :
    H x m ≤ bits (m.choose k) + (1 + |x-k|) * bits (n+1) + 3/2 := by
  have hb := bmono (show 0 < (m : ℝ) + 1 by positivity)
    (show (m : ℝ) + 1 ≤ n + 1 by exact_mod_cast Nat.add_le_add_right hm 1)
  linarith only [rounded hk hx hxm, choose_lower hk, hb,
    mul_le_mul_of_nonneg_left hb (abs_nonneg (x-k))]

def cost (n p d e : ℝ) := n * bits (4/3) - d + p * bits (75/38) + e * bits (13/50)

def budget (n t x : ℝ) := t * bits (1+x) + (n-t) * bits (1+153961/100000*x) - t * bits x

def loss (n p d e u v r l w : ℝ) :=
  d + tangent (u+v) n r + tangent (d-u+v) n l +
    p * bits (1+6*w) - e * bits w - 2 * (H u d + H v (n-d))

structure Parameters where
  r : ℝ
  l : ℝ
  w : ℝ
  x : ℝ

def Parameters.valid (z : Parameters) : Prop :=
  0 < z.r ∧ z.r ≤ 1/2 ∧ 1/5 ≤ z.l ∧ z.l ≤ 4/5 ∧ 0 < z.w ∧ 0 < z.x ∧
    z.x * (1 + 153961/100000*z.x) ≤ 1+z.x

def feasible (z : Parameters) (B n p d e : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ d ∧ 0 ≤ v ∧ v ≤ n-d ∧
    cost n p d e + loss n p d e u v z.r z.l z.w ≤ 2*(B*n) ∧
    2 * cost n p d e + loss n p d e u v z.r z.l z.w +
      budget n (u+v) z.x ≤ 3*(B*n)

private theorem tan_bound {t t' n r : ℝ} (ht : t ≤ t') (hr : 0 < r) (hr' : r ≤ 1/2) :
    tangent t n r ≤ tangent t' n r := by
  have h := mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (bmono hr (show r ≤ 1-r by linarith)))
  unfold tangent
  linarith only [h]

private theorem tan_shift {t t' n l : ℝ} (ht : |t - t'| ≤ 1)
    (hl : 1/5 ≤ l) (hl' : l ≤ 4/5) :
    tangent t n l ≤ tangent t' n l + 2 := by
  have hp : 0 < l := by linarith
  have hq : 0 < 1-l := by linarith
  have h4 : bits 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, bpow,b2]; norm_num
  have hb : |bits (1-l) - bits l| ≤ 2 := by
    have h₁ := bmono hp (show l ≤ 4*(1-l) by linarith)
    have h₂ := bmono hq (show 1-l ≤ 4*l by linarith)
    rw [bmul (by norm_num) hq,h4] at h₁
    rw [bmul (by norm_num) hp,h4] at h₂
    exact abs_le.mpr (by constructor <;> linarith)
  have h := mul_le_mul ht hb (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h
  unfold tangent
  linarith only [(le_abs_self _).trans h]

private theorem budget_mono {t t' n x : ℝ} (ht : t ≤ t') (hx : 0 < x)
    (hx' : x * (1+153961/100000*x) ≤ 1+x) : budget n t x ≤ budget n t' x := by
  have h := bmono (by positivity) hx'
  rw [bmul hx (by positivity)] at h
  have h' := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
  unfold budget
  linarith only [h']

private theorem row_eq (n p d e : ℕ) : rowCost n p d e = cost n p d e := by
  change bits _ - bits _ = _
  have h1 : bits (1/2) = -1 := by rw [bdiv (by norm_num) (by norm_num), b1, b2]; norm_num
  have h2 : bits (4/3) = - bits (3/4) := by
    rw [bdiv (by norm_num) (by norm_num), bdiv (by norm_num) (by norm_num)]; ring
  have h3 : bits (75/38) = - bits (38/75) := by
    rw [bdiv (by norm_num) (by norm_num), bdiv (by norm_num) (by norm_num)]; ring
  unfold cost
  rw [bmul (by positivity) (by positivity), bmul (by positivity) (by positivity),
    bpow,bpow,bpow,bpow,h1,h2,h3]
  ring

private theorem layer_bits {n p d e i j : ℕ} (hd : d ≤ n) (hi : i ≤ d) (hj : j ≤ n-d)
    {w : ℝ} (hw : 0 < w) :
    -bits (layerRatio n p d e i j (sqrt w)) =
    d + bits (n.choose (i+j)) + bits (n.choose (d-i+j)) +
      p * bits (1+6*w) - e * bits w -
        2 * (bits (d.choose i) + bits ((n-d).choose j)) := by
  have h1 := Nat.choose_pos hi
  have h2 := Nat.choose_pos hj
  have h3 := Nat.choose_pos (show i+j ≤ n by omega)
  have h4 := Nat.choose_pos (show d-i+j ≤ n by omega)
  unfold layerRatio
  rw [Real.sq_sqrt hw.le, bdiv (by positivity) (by positivity),
    bmul (by positivity) (by positivity), bpow, bmul (by positivity) (by positivity),
    bpow, bmul (by positivity) (by positivity), bmul (by positivity) (by positivity),
    bmul (by positivity) (by positivity), bpow, bpow, b2, Nat.cast_ofNat]
  ring

private theorem budget_eq {n i j : ℕ} (h : i+j ≤ n) {x : ℝ} (hx : 0 < x) :
    bits ((1 + x) ^ (i + j) * (1 + 153961/100000*x) ^ (n - (i + j)) / x ^ (i + j)) =
      budget n (i+j) x := by
  unfold budget
  rw [bdiv (by positivity) (by positivity), bmul (by positivity) (by positivity),
    bpow, bpow, bpow, Nat.cast_sub h, Nat.cast_add]

private theorem rounding_loss {n p d e i j : ℕ} (hd : d ≤ n) (hi : i ≤ d) (hj : j ≤ n-d)
    {z : Parameters} (hz : z.valid) {u v : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ d) (hv : 0 ≤ v) (hvn : v ≤ (n : ℝ)-d)
    (hij : (i : ℝ) + j ≤ u+v) (he : |u-i| + |v-j| ≤ 1) :
    -bits (layerRatio n p d e i j (sqrt z.w)) ≤
      loss n p d e u v z.r z.l z.w + 8 + 7 * bits (n+1) := by
  obtain ⟨hr,hr',hl,hl',hw,_⟩ := hz
  have h₁ := rounded_lower hd hi hu hud
  have h₂ := rounded_lower (Nat.sub_le n d) hj hv (by rwa [Nat.cast_sub hd])
  rw [Nat.cast_sub hd] at h₂
  have hs := mul_le_mul_of_nonneg_right he
    (show 0 ≤ bits (n+1) from logb_nonneg (by norm_num) (by simp))
  have ht := choose_upper (show i+j ≤ n by omega) hr (by linarith)
  rw [Nat.cast_add] at ht
  have ht' := ht.trans (tan_bound hij hr hr')
  have hq := choose_upper (show d-i+j ≤ n by omega) (show 0 < z.l by linarith) (by linarith)
  rw [Nat.cast_add, Nat.cast_sub hi] at hq
  have ha : |(d : ℝ)-i+j-(d-u+v)| ≤ 1 := by
    rw [show (d : ℝ)-i+j-(d-u+v) = (u-i) - (v-j) by ring]
    exact (abs_sub _ _).trans he
  have hq' := hq.trans (tan_shift ha hl hl')
  rw [layer_bits hd hi hj hw]
  unfold loss
  have hn : 0 ≤ bits (n+1) := logb_nonneg (by norm_num) (by simp)
  linarith only [h₁,h₂,hs,ht',hq',hn]

theorem discrete_certificate {n p : ℕ} {B : ℝ} (h0 : cost n p 0 0 ≤ B*n)
    (h : ∀ d ≤ n, ∀ e ≤ p, ∃ z : Parameters, z.valid ∧ feasible z B n p d e) :
    LayerCertificate n p B := by
  refine ⟨by rw [row_eq, Nat.cast_zero]; exact h0,?_⟩
  intro d hd e he
  obtain ⟨z,hz,u,v,hu,hud,hv,hvn,h₁,h₂⟩ := h d hd e he
  obtain ⟨i,hi,j,hj,hij,ha⟩ := rounding (a := d) (b := n-d) hu hud hv (by rwa [Nat.cast_sub hd])
  have hl := rounding_loss (p := p) (e := e) hd hi hj hz hu hud hv hvn hij ha
  obtain ⟨_,_,_,_,hw,hx,hx'⟩ := hz
  refine ⟨i,hi,j,hj,z.x,hx,sqrt z.w,by positivity,?_⟩
  rw [row_eq]
  change cost _ _ _ _ - bits _ ≤ _ + 7 * bits _ ∧
    2 * cost _ _ _ _ - bits _ + bits _ ≤ _ + 7 * bits _
  rw [budget_eq (by omega) hx]
  constructor
  · linarith only [h₁,hl]
  · linarith only [h₂,hl, budget_mono (n := n) hij hx hx']

theorem feasible_scale {z : Parameters} {B n p d e a : ℝ}
    (h : feasible z B n p d e) (ha : 0 ≤ a) :
    feasible z B (a*n) (a*p) (a*d) (a*e) := by
  obtain ⟨u,v,hu,hud,hv,hvn,h₁,h₂⟩ := h
  refine ⟨a*u,a*v,mul_nonneg ha hu,mul_le_mul_of_nonneg_left hud ha,
    mul_nonneg ha hv,by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hvn ha,?_⟩
  unfold cost loss budget tangent at *
  rw [← mul_sub a n d,H_scale ha,H_scale ha]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ ha]
  · linarith only [mul_le_mul_of_nonneg_left h₂ ha]

theorem feasible_add {z : Parameters} {B n p d e n' p' d' e' : ℝ}
    (h : feasible z B n p d e) (h' : feasible z B n' p' d' e') :
    feasible z B (n+n') (p+p') (d+d') (e+e') := by
  obtain ⟨u,v,hu,hud,hv,hvn,h₁,h₂⟩ := h
  obtain ⟨u',v',hu',hud',hv',hvn',h₁',h₂'⟩ := h'
  refine ⟨u+u',v+v',add_nonneg hu hu',add_le_add hud hud',
    add_nonneg hv hv',by linarith only [hvn,hvn'],?_⟩
  have ht := H_add hu hud hu' hud'
  have ht' := H_add hv hvn hv' hvn'
  unfold cost loss budget tangent at *
  rw [show n+n'-(d+d') = (n-d)+(n'-d') by ring]
  constructor
  · linarith only [h₁,h₁',ht,ht']
  · linarith only [h₂,h₂',ht,ht']

def covers (B n p a b c f : ℝ) : Prop :=
  ∀ d : ℝ, a ≤ d → d ≤ b → ∀ e : ℝ, c ≤ e → e ≤ f →
    ∃ z : Parameters, z.valid ∧ feasible z B n p d e

theorem split_d {B n p a b c f m : ℝ} (h : covers B n p a m c f)
    (h' : covers B n p m b c f) : covers B n p a b c f := by
  intro d ha hb
  rcases le_total d m with hd | hd
  · exact h d ha hd
  · exact h' d hd hb

theorem split_e {B n p a b c f m : ℝ} (h : covers B n p a b c m)
    (h' : covers B n p a b m f) : covers B n p a b c f := by
  intro d ha hb e hc hf
  rcases le_total e m with he | he
  · exact h d ha hb e hc he
  · exact h' d ha hb e he hf

private theorem segment {a b d : ℝ} (ha : a ≤ d) (hb : d ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a + t*b = d := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have h' := sub_pos.mpr h
  exact ⟨(d-a)/(b-a), div_nonneg (sub_nonneg.mpr ha) h'.le,
    (div_le_one h').mpr (by linarith), by field_simp; ring⟩

private theorem convex_points {z : Parameters} {B n p d e d' e' t : ℝ}
    (h : feasible z B n p d e) (h' : feasible z B n p d' e')
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    feasible z B n p ((1-t)*d + t*d') ((1-t)*e + t*e') := by
  have hh := feasible_add (feasible_scale h (sub_nonneg.mpr ht')) (feasible_scale h' ht)
  rw [show (1-t)*n+t*n = n by ring, show (1-t)*p+t*p = p by ring] at hh
  exact hh

theorem rectangle {z : Parameters} {B n p a b c f : ℝ}
    (hz : z.valid) (hac : feasible z B n p a c) (haf : feasible z B n p a f)
    (hbc : feasible z B n p b c) (hbf : feasible z B n p b f) :
    covers B n p a b c f := by
  intro d ha hb e hc hf
  obtain ⟨s,hs,hs',hsd⟩ := segment ha hb
  obtain ⟨t,ht,ht',hte⟩ := segment hc hf
  have h₁ := convex_points hac haf ht ht'
  have h₂ := convex_points hbc hbf ht ht'
  rw [show (1-t)*a+t*a = a by ring, hte] at h₁
  rw [show (1-t)*b+t*b = b by ring, hte] at h₂
  have h := convex_points h₁ h₂ hs hs'
  rw [hsd, show (1-s)*e+s*e = e by ring] at h
  exact ⟨z,hz,h⟩

theorem certificate_of_cover {N P B : ℝ} (hN : 0 < N)
    (h₀ : cost N P 0 0 ≤ B*N) (hc : covers B N P 0 N 0 P)
    {n p : ℕ} (hn : 0 < n) (hp : N*p = P*n) : LayerCertificate n p B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hNn := div_pos hN hn'
  have hnN := div_pos hn' hN
  have hn₁ : N/n * n = N := by field_simp
  have hp₁ : N/n * p = P := by field_simp; linarith only [hp]
  have hn₂ : n/N * N = n := by field_simp
  have hp₂ : n/N * P = p := by field_simp; linarith only [hp]
  apply discrete_certificate
  · have ht := mul_le_mul_of_nonneg_left h₀ hnN.le
    unfold cost at *
    rw [show (n : ℝ)/N * (B*N) = B*n by field_simp] at ht
    simp only [sub_zero, zero_mul, add_zero, mul_add, ← mul_assoc, hn₂,hp₂] at ht ⊢
    exact ht
  intro d hd e he
  have h₁ := mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ n by exact_mod_cast hd) hNn.le
  have h₂ := mul_le_mul_of_nonneg_left (show (e : ℝ) ≤ p by exact_mod_cast he) hNn.le
  rw [hn₁] at h₁
  rw [hp₁] at h₂
  obtain ⟨z,hz,h⟩ := hc _ (by positivity) h₁ _ (by positivity) h₂
  have ht := feasible_scale h hnN.le
  rw [hn₂,hp₂,show (n : ℝ)/N*(N/n*d) = d by field_simp,
    show (n : ℝ)/N*(N/n*e) = e by field_simp] at ht
  exact ⟨z,hz,ht⟩

end BinaryThree.DistanceShell
end

namespace BinaryThree.DistanceShell.Fixed
open Real
set_option linter.style.longLine false
set_option linter.style.whitespace false

def unit : ℕ := 2 ^ 58
def prec : ℕ := 26
def scale : ℕ := 2 ^ prec

def digits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if 2 * unit ≤ x then
      2 ^ (k+1) + digits k (x ^ 2 / (4 * unit))
    else digits k (x ^ 2 / unit)

def lo (m : ℕ) := scale * m.log2 + digits prec (unit * m / 2 ^ m.log2)
def hi (m : ℕ) := scale * (m.log2 + 1) - digits prec (unit * 2 ^ (m.log2 + 1) / m)

private theorem up : 0 < unit := by unfold unit; positivity
theorem sp : 0 < scale := by unfold scale; positivity

private theorem ratio {x y : ℕ} (hy : 0 < y) (h : y ≤ x) :
    unit ≤ unit*x/y ∧ logb 2 (((unit*x/y : ℕ) : ℝ)/unit) ≤ logb 2 ((x : ℝ)/y) := by
  have hu : (0 : ℝ) < unit := by exact_mod_cast up
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hh : unit ≤ unit*x/y :=
    (Nat.le_div_iff_mul_le hy).mpr (Nat.mul_le_mul_left unit h)
  have hp : (0 : ℝ) < ((unit*x/y : ℕ) : ℝ) := by exact_mod_cast up.trans_le hh
  refine ⟨hh, logb_le_logb_of_le (by norm_num) (by positivity) ?_⟩
  rw [div_le_div_iff₀ hu hy',mul_comm (x : ℝ)]
  exact_mod_cast Nat.div_mul_le_self (unit*x) y

private theorem step {x c : ℕ} (hc : 0 < c) (h : c * unit ≤ x) :
    unit ≤ x ^ 2 / (c ^ 2 * unit) ∧
    logb 2 (((x ^ 2 / (c ^ 2 * unit) : ℕ) : ℝ)/unit) ≤
      2 * (logb 2 ((x : ℝ)/unit) - logb 2 c) := by
  have hu : (0 : ℝ) < unit := by exact_mod_cast up
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hx : (0 : ℝ) < x := by exact_mod_cast (Nat.mul_pos hc up).trans_le h
  have hh := ratio (x := x^2) (y := (c*unit)^2) (by positivity [up]) (Nat.pow_le_pow_left h _)
  rw [mul_pow, pow_two unit, ← mul_assoc, mul_comm (c ^ 2 * unit) unit, Nat.mul_div_mul_left _ _ up] at hh
  refine hh.imp_right (fun ht => ht.trans_eq ?_)
  push_cast
  rw [logb_div (by positivity) (by positivity), logb_pow,
    logb_mul hu.ne' (by positivity), logb_mul (by positivity) hu.ne',
    logb_pow, logb_div hx.ne' hu.ne']
  norm_num
  ring

private theorem digits_le (k x : ℕ) (h : unit ≤ x) :
    (digits k x : ℝ) ≤ 2 ^ k * logb 2 ((x : ℝ)/unit) := by
  induction k generalizing x with
  | zero =>
    simp only [digits,Nat.cast_zero,pow_zero,one_mul]
    apply logb_nonneg (by norm_num)
    exact (one_le_div (by exact_mod_cast up)).mpr (by exact_mod_cast h)
  | succ k ih =>
    rw [digits]
    split
    · rename_i he
      have hs := step (by decide : 0 < 2) he
      norm_num only [show (2:ℕ)^2 = 4 by decide, Nat.cast_ofNat,
        logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hs
      have ht := (ih _ hs.1).trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      push_cast
      rw [pow_succ]
      linarith only [ht]
    · have hs := step (by decide : 0 < 1) (show 1 * unit ≤ x by simpa)
      simp only [one_pow, one_mul, Nat.cast_one, logb_one, sub_zero] at hs
      have ht := (ih _ hs.1).trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      rw [pow_succ (2:ℝ) k]
      linarith only [ht]

theorem lo_le {m : ℕ} (hm : 0 < m) : (lo m : ℝ) ≤ scale * logb 2 m := by
  have h := ratio (by positivity) (Nat.log2_self_le hm.ne')
  have ht := (digits_le prec _ h.1).trans (mul_le_mul_of_nonneg_left h.2 (by positivity))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [logb_div hm'.ne' (by positivity), Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ)<2)] at ht
  unfold lo scale
  push_cast
  linarith only [ht]

theorem le_hi {m : ℕ} (hm : 0 < m) : (scale : ℝ) * logb 2 m ≤ hi m := by
  have h := ratio hm (Nat.lt_log2_self.le)
  have ht := (digits_le prec _ h.1).trans (mul_le_mul_of_nonneg_left h.2 (by positivity))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [logb_div (by positivity) hm'.ne', Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ)<2),Nat.cast_add,Nat.cast_one] at ht
  unfold hi
  have ht2 (a b : ℕ) : (a : ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show a ≤ a-b+b by omega)
  apply le_trans _ (ht2 _ _)
  unfold scale
  push_cast
  linarith only [ht]

def Q : ℕ := 400000000

def ub (a b : ℕ) : ℤ := (hi a : ℤ) - lo b

def costI (n p d e : ℕ) : ℤ :=
  n * ub 4 3 - (d : ℤ)*scale + p * ub 75 38 + e * ub 13 50

def tangentI (t n r : ℕ) : ℤ :=
  t * ub Q r + (n-t : ℕ) * ub Q (Q-r)

def negHI (u d : ℕ) : ℤ :=
  (u : ℤ)*hi u + ((d-u : ℕ) : ℤ)*hi (d-u) - (d : ℤ)*lo d

structure Data where
  r : ℕ
  l : ℕ
  w : ℕ
  x : ℕ

def lossI (n p d e u v : ℕ) (z : Data) : ℤ :=
  (d : ℤ)*scale + tangentI (u+v) n z.r + tangentI (d-u+v) n z.l +
    p * ub (Q+6*z.w) Q + e * ub Q z.w + 2 * (negHI u d + negHI v (n-d))

def budgetI (n t x : ℕ) : ℤ :=
  t * ub (Q+x) x + (n-t : ℕ) * ub (100000*Q+153961*x) (100000*Q)

def Data.good (z : Data) : Prop :=
  0 < z.r ∧ 2*z.r ≤ Q ∧ Q ≤ 5*z.l ∧ 5*z.l ≤ 4*Q ∧ 0 < z.w ∧ 0 < z.x ∧
    153961*z.x*z.x ≤ 100000*Q*Q

def ok (n p b d e u v : ℕ) (z : Data) : Prop :=
  d ≤ n ∧ u ≤ d ∧ v ≤ n-d ∧
    costI n p d e + lossI n p d e u v z ≤ 2 * (b : ℤ) * scale ∧
    2 * costI n p d e + lossI n p d e u v z + budgetI n (u+v) z.x ≤ 3 * (b : ℤ) * scale

instance (z : Data) : Decidable z.good := by unfold Data.good; infer_instance
instance (n p b d e u v : ℕ) (z : Data) : Decidable (ok n p b d e u v z) := by
  unfold ok; infer_instance

private theorem qp : 0 < Q := by decide
private theorem qr : (0 : ℝ) < Q := by exact_mod_cast qp
private theorem sr : (0 : ℝ) < scale := by exact_mod_cast sp

private theorem ub_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (scale : ℝ) * (bits a - bits b) ≤ ub a b := by
  unfold ub bits
  push_cast
  rw [mul_sub]
  exact sub_le_sub (le_hi ha) (lo_le hb)

private theorem rub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (scale : ℝ) * bits ((a : ℝ)/b) ≤ ub a b := by
  have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  unfold bits
  rw [logb_div h₁.ne' h₂.ne']
  exact ub_le ha hb

theorem costI_bound (n p d e : ℕ) : (scale : ℝ) * cost n p d e ≤ costI n p d e := by
  have h₁ := mul_le_mul_of_nonneg_left (rub (by decide : 0 < 4) (by decide : 0 < 3)) (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (rub (by decide : 0 < 75) (by decide : 0 < 38)) (Nat.cast_nonneg (α := ℝ) p)
  have h₃ := mul_le_mul_of_nonneg_left (rub (by decide : 0 < 13) (by decide : 0 < 50)) (Nat.cast_nonneg (α := ℝ) e)
  unfold costI cost
  push_cast at *
  linarith only [h₁,h₂,h₃]

theorem tangentI_bound {t n r : ℕ} (ht : t ≤ n) (hr : 0 < r) (hr' : r < Q) :
    (scale : ℝ) * tangent t n ((r : ℝ)/Q) ≤ tangentI t n r := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hr₁ : (r : ℝ) < Q := by exact_mod_cast hr'
  have h₁ := mul_le_mul_of_nonneg_left (ub_le qp hr) (Nat.cast_nonneg (α := ℝ) t)
  have h₂ := mul_le_mul_of_nonneg_left (ub_le qp (Nat.sub_pos_of_lt hr')) (Nat.cast_nonneg (α := ℝ) (n-t))
  unfold tangentI tangent bits
  unfold bits at h₁ h₂
  push_cast [Nat.cast_sub ht,Nat.cast_sub hr'.le] at *
  rw [show 1-(r:ℝ)/Q = ((Q:ℝ)-r)/Q by field_simp [qr.ne'],
    logb_div hr₀.ne' qr.ne', logb_div (sub_pos.mpr hr₁).ne' qr.ne']
  linarith only [h₁,h₂]

private theorem hi_weight (a : ℕ) : (scale : ℝ) * (a * bits a) ≤ (a : ℝ) * hi a := by
  rcases Nat.eq_zero_or_pos a with h|h
  · simp [h]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_hi h) (by positivity)

private theorem lo_weight (a : ℕ) : (a : ℝ) * lo a ≤ (scale : ℝ) * (a * bits a) := by
  rcases Nat.eq_zero_or_pos a with h|h
  · simp [h]
  rw [mul_left_comm (scale : ℝ)]
  exact mul_le_mul_of_nonneg_left (lo_le h) (by positivity)

theorem negHI_bound {u d : ℕ} (hu : u ≤ d) : -(scale : ℝ)* H u d ≤ negHI u d := by
  have h₁ := hi_weight u
  have h₂ := hi_weight (d-u)
  have h₃ := lo_weight d
  unfold H negHI
  push_cast [Nat.cast_sub hu] at *
  linarith only [h₁,h₂,h₃]

noncomputable def Data.real (z : Data) : Parameters :=
  ⟨z.r/Q,z.l/Q,z.w/Q,z.x/Q⟩

theorem valid {z : Data} (hz : z.good) : z.real.valid := by
  obtain ⟨hr,hr',hl,hl',hw,hx,hx'⟩ := hz
  have hr₁ : 2 * (z.r : ℝ) ≤ Q := by exact_mod_cast hr'
  have hl₁ : (Q : ℝ) ≤ 5*z.l := by exact_mod_cast hl
  have hl₂ : 5*(z.l : ℝ) ≤ 4*Q := by exact_mod_cast hl'
  have hx₁ : 153961*(z.x : ℝ)*z.x ≤ 100000*Q*Q := by exact_mod_cast hx'
  have hq := qr
  unfold Data.real Parameters.valid
  dsimp only
  refine ⟨by positivity,?_,?_,?_,by positivity,by positivity,?_⟩ <;> field_simp <;> linarith

theorem budgetI_bound {t n x : ℕ} (ht : t ≤ n) (hx : 0 < x) :
    (scale : ℝ) * budget n t ((x : ℝ)/Q) ≤ budgetI n t x := by
  have hq := qr
  have hx₀ : (0 : ℝ) < x := by exact_mod_cast hx
  have h₁ := mul_le_mul_of_nonneg_left (rub (by positivity : 0 < Q+x) hx)
    (Nat.cast_nonneg (α := ℝ) t)
  have h₂ := mul_le_mul_of_nonneg_left (rub (by positivity : 0 < 100000*Q+153961*x)
    (by positivity [qp] : 0 < 100000*Q)) (Nat.cast_nonneg (α := ℝ) (n-t))
  unfold budgetI budget
  push_cast [Nat.cast_sub ht] at *
  have he : bits (((Q:ℝ)+x)/x) = bits (1+x/(Q:ℝ)) - bits (x/(Q:ℝ)) := by
    unfold bits
    rw [← logb_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he] at h₁
  rw [show (100000*(Q:ℝ)+153961*x)/(100000*Q) = 1+153961/100000*(x/(Q:ℝ)) by field_simp] at h₂
  linarith only [h₁,h₂]

theorem lossI_bound {n p d e u v : ℕ} (hd : d ≤ n) (hu : u ≤ d) (hv : v ≤ n-d)
    {z : Data} (hz : z.good) :
    (scale : ℝ) * loss n p d e u v z.real.r z.real.l z.real.w ≤ lossI n p d e u v z := by
  obtain ⟨hr,hr',hl,hl',hw,_⟩ := hz
  have hq := qp
  have h₁ := tangentI_bound (show u+v ≤ n by omega) hr (by omega)
  have h₂ := tangentI_bound (show d-u+v ≤ n by omega) (show 0 < z.l by omega) (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (rub (by positivity : 0 < Q+6*z.w) qp)
    (Nat.cast_nonneg (α := ℝ) p)
  have h₄ := mul_le_mul_of_nonneg_left (ub_le qp hw) (Nat.cast_nonneg (α := ℝ) e)
  have h₅ := negHI_bound hu
  have h₆ := negHI_bound hv
  unfold lossI loss Data.real
  dsimp only
  push_cast [Nat.cast_sub hu,Nat.cast_sub hd] at *
  rw [show ((Q:ℝ)+6*z.w)/Q = 1+6*(z.w/(Q:ℝ)) by field_simp] at h₃
  have he : bits ((z.w:ℝ)/Q) = bits z.w - bits Q := logb_div (by positivity) (by positivity)
  rw [he]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem checked {n p b d e u v : ℕ} (hn : 0 < n) {z : Data} (hz : z.good)
    (hok : ok n p b d e u v z) :
    feasible z.real ((b:ℝ)/n) n p d e := by
  obtain ⟨hd,hu,hv,h₁,h₂⟩ := hok
  have ht := budgetI_bound (show u+v ≤ n by omega) hz.2.2.2.2.2.1
  have hl := lossI_bound (p := p) (e := e) hd hu hv hz
  have hc := costI_bound n p d e
  have hr₁ := Int.cast_le (R := ℝ) |>.mpr h₁
  have hr₂ := Int.cast_le (R := ℝ) |>.mpr h₂
  have hv' : (v:ℝ) ≤ ((n-d:ℕ):ℝ) := by exact_mod_cast hv
  rw [Nat.cast_sub hd] at hv'
  refine ⟨u,v,by positivity,by exact_mod_cast hu,by positivity,hv',?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  push_cast at ht hr₁ hr₂
  change (scale:ℝ) * budget n (u+v) z.real.x ≤ _ at ht
  constructor
  · apply le_of_mul_le_mul_left _ sr
    linarith only [hc,hl,hr₁]
  · apply le_of_mul_le_mul_left _ sr
    linarith only [hc,hl,ht,hr₂]

def box (n p b a h c f : ℕ) := covers ((b:ℝ)/n) n p a h c f

theorem cell {n p b a h c f : ℕ} (z : Data)
    (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ)
    (hc : 0 < n ∧ z.good ∧ ok n p b a c u₁ v₁ z ∧ ok n p b a f u₂ v₂ z ∧
        ok n p b h c u₃ v₃ z ∧ ok n p b h f u₄ v₄ z) : box n p b a h c f := by
  obtain ⟨hn,hz,h₁,h₂,h₃,h₄⟩ := hc
  exact rectangle (valid hz) (checked hn hz h₁) (checked hn hz h₂)
    (checked hn hz h₃) (checked hn hz h₄)

theorem cutD {n p b a h c f : ℕ} (m : ℕ)
    (hd : box n p b a m c f) (hd' : box n p b m h c f) : box n p b a h c f :=
  split_d hd hd'

theorem cutE {n p b a h c f : ℕ} (m : ℕ)
    (he : box n p b a h c m) (he' : box n p b a h m f) : box n p b a h c f :=
  split_e he he'

theorem cert {N P b : ℕ} (h : box N P b 0 N 0 P)
    (h₀ : 0 < N ∧ costI N P 0 0 ≤ (b:ℤ)*scale)
    {n p : ℕ} (hn : 0 < n) (hp : N*p = P*n) : LayerCertificate n p ((b:ℝ)/N) := by
  have hN : (0:ℝ) < N := by exact_mod_cast h₀.1
  unfold box at h
  rw [Nat.cast_zero] at h
  apply certificate_of_cover hN _ h hn (by exact_mod_cast hp)
  have h₁ := costI_bound N P 0 0
  have h₂ := Int.cast_le (R := ℝ) |>.mpr h₀.2
  rw [div_mul_cancel₀ _ hN.ne']
  push_cast at h₁ h₂
  refine le_of_mul_le_mul_left ?_ sr
  linarith only [h₁,h₂]

end BinaryThree.DistanceShell.Fixed

namespace BinaryThree.DistanceShell.Fixed
open Finset BinaryThreeMixed
set_option linter.style.longLine false

private theorem row4897_0 : box 691200000000 0 338480640000 0 86400000000 0 0 :=
  cell ⟨7209140,80000000,66666667,4798888⟩
    0 5758179840 0 5758179840 9063774720 10092833280 9063774720 10092833280 (by decide +kernel)

private theorem row4897_1 : box 691200000000 0 338480640000 86400000000 172800000000 0 0 :=
  cell ⟨15894620,80000000,66666667,10904964⟩
    9063774720 10092833280 9063774720 10092833280 17180750592 18594448128 17180750592 18594448128 (by decide +kernel)

private theorem row4897_2 : box 691200000000 0 338480640000 172800000000 194400000000 0 0 :=
  cell ⟨22042740,107085392,66666667,15456256⟩
    17180750592 18594448128 17180750592 18594448128 19465546752 20938963968 19465546752 20938963968 (by decide +kernel)

private theorem row4897_3 : box 691200000000 0 338480640000 194400000000 216000000000 0 0 :=
  cell ⟨24777560,119610548,66666667,17545120⟩
    19465546752 20938963968 19465546752 20938963968 21863049984 23363686656 21863049984 23363686656 (by decide +kernel)

private theorem row4897_4 : box 691200000000 0 338480640000 216000000000 221400000000 0 0 :=
  cell ⟨26530560,127431032,66666667,18905592⟩
    21863049984 23363686656 21863049984 23363686656 22480934400 23981944320 22480934400 23981944320 (by decide +kernel)

private theorem row4897_5 : box 691200000000 0 338480640000 221400000000 226800000000 0 0 :=
  cell ⟨27249500,130555384,66666667,19468492⟩
    22480934400 23981944320 22480934400 23981944320 23106498048 24604895232 23106498048 24604895232 (by decide +kernel)

private theorem row4897_6 : box 691200000000 0 338480640000 226800000000 232200000000 0 0 :=
  cell ⟨27975620,133677940,66666667,20039960⟩
    23106498048 24604895232 23106498048 24604895232 23739892992 25232456448 23739892992 25232456448 (by decide +kernel)

private theorem row4897_7 : box 691200000000 0 338480640000 232200000000 237600000000 0 0 :=
  cell ⟨28708980,136798564,66666667,20620152⟩
    23739892992 25232456448 23739892992 25232456448 24381305856 25864579584 24381305856 25864579584 (by decide +kernel)

private theorem row4897_8 : box 691200000000 0 338480640000 237600000000 248400000000 0 0 :=
  cell ⟨29825440,141474692,66666667,21509316⟩
    24381305856 25864579584 24381305856 25864579584 25688786688 27142048512 25688786688 27142048512 (by decide +kernel)

private theorem row4897_9 : box 691200000000 0 338480640000 248400000000 259200000000 0 0 :=
  cell ⟨31336240,147702356,66666667,22723968⟩
    25688786688 27142048512 25688786688 27142048512 27030564864 28436645376 27030564864 28436645376 (by decide +kernel)

private theorem row4897_10 : box 691200000000 0 338480640000 259200000000 302400000000 0 0 :=
  cell ⟨35304300,163192604,66666667,25978128⟩
    27030564864 28436645376 27030564864 28436645376 32778445824 33766004736 32778445824 33766004736 (by decide +kernel)

private theorem row4897_11 : box 691200000000 0 338480640000 302400000000 345600000000 0 0 :=
  cell ⟨41977400,187785752,66666667,31667584⟩
    32778445824 33766004736 32778445824 33766004736 39264721920 39264721920 39264721920 39264721920 (by decide +kernel)

private theorem row4897_12 : box 691200000000 0 338480640000 345600000000 518400000000 0 0 :=
  cell ⟨62711820,241809996,66666667,51266900⟩
    39264721920 39264721920 39264721920 39264721920 83253629952 54948976128 83253629952 54948976128 (by decide +kernel)

private theorem row4897_13 : box 691200000000 0 338480640000 518400000000 691200000000 0 0 :=
  cell ⟨85989180,295809996,66666667,77367744⟩
    83253629952 54948976128 83253629952 54948976128 158976000000 0 158976000000 0 (by decide +kernel)

private theorem row4897 : box 691200000000 0 338480640000 0 691200000000 0 0 :=
  (cutD 345600000000
    (cutD 172800000000
    (cutD 86400000000
    row4897_0
    row4897_1)
    (cutD 259200000000
    (cutD 216000000000
    (cutD 194400000000
    row4897_2
    row4897_3)
    (cutD 237600000000
    (cutD 226800000000
    (cutD 221400000000
    row4897_4
    row4897_5)
    (cutD 232200000000
    row4897_6
    row4897_7))
    (cutD 248400000000
    row4897_8
    row4897_9)))
    (cutD 302400000000
    row4897_10
    row4897_11)))
    (cutD 518400000000
    row4897_12
    row4897_13))

theorem certificate_4897 {n p : ℕ} (hn : 0 < n)
    (hp : 1 * p = 0 * n) :
    LayerCertificate n p (4897 / 10000) := by
  rw [show (4897 / 10000 : ℝ) = ((338480640000 : ℕ) : ℝ) / ((691200000000 : ℕ) : ℝ) by norm_num]
  exact cert row4897 (by decide +kernel) hn (by omega)

theorem binary_rate_4897 {n : ℕ} {C : Finset (Word n)}
    (hn : 2 ≤ n) (hne : C.Nonempty) (hc : IsB3 C) :
    Real.logb 2 (C.card : ℝ) ≤ (4897 / 10000 : ℝ) * n + 10 + 5 * Real.logb 2 ((n:ℝ) + 1) := by
  let f : Word n → MixedWord n 0 := fun x => (x, fun _ => 0)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have h : IsMixedB3 (C.image f) := by
    intro a b ha hb hsum _
    have hm (x : MixedWord n 0) (hx : x ∈ C.image f) : x.1 ∈ C := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact hz
    obtain ⟨σ,hσ⟩ := hc (fun t => (a t).1) (fun t => (b t).1)
      (fun t => hm _ (ha t)) (fun t => hm _ (hb t)) hsum
    exact ⟨σ,fun t => Prod.ext (hσ t) (funext fun i => Fin.elim0 i)⟩
  have ht := mixed_rate_of_certificate h (hne.image f) (by omega)
    (certificate_4897 (by omega : 0 < n) (by simp : 1 * 0 = 0 * n))
  rwa [card_image_of_injective _ hi] at ht

end BinaryThree.DistanceShell.Fixed

namespace BinaryThree
open Filter

theorem finiteBound : FiniteBound :=
  fun _ hn _ hne hc => DistanceShell.Fixed.binary_rate_4897 hn hne hc

theorem threeSumBound : ThreeSumBound := by
  have hsmall : ∀ᶠ x : ℝ in atTop, ‖Real.logb 2 x‖ ≤ (1 / 50000 : ℝ) * ‖x‖ :=
    (Real.isLittleO_logb_id_atTop (b := 2)).bound (by norm_num : (0 : ℝ) < 1 / 50000)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hsmall
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine ⟨max N 100000, ?_⟩
  intro n hn C hc
  have hn' : (100000 : ℝ) ≤ n := by exact_mod_cast (show 100000 ≤ n by omega)
  have hm : M ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    linarith
  have h := hM _ hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)] at h
  rcases C.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  have hpos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hne
  apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp
  linarith only [finiteBound n (by omega) C hne hc, (le_abs_self _).trans h, hn']

#print axioms finiteBound
#print axioms threeSumBound

end BinaryThree
