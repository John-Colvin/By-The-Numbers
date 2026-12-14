/-
How large can a binary Bₕ code be?

Choose n-bit strings so that any h, repetitions allowed, can be uniquely recovered from the number of 1s in each bit position.

Upper bounds for every n
B₅ ≤ 32 × 2^(0.359n)
B₆ ≤ 64 × 2^(0.306n)
B₇ ≤ 64 × 2^(0.284n)
B₈ ≤ 512 × 2^(0.252n)

---

Here Bₕ denotes the maximum size of such a code at length n.
Sums are taken in the integers and the order of the h strings is immaterial.

For the multiset convention and earlier rate bounds, see D'yachkov, §5.1,
and Fan, Gu, Hachimori and Miao, Lemma 3.4.
https://arxiv.org/pdf/1401.7505#page=42
https://arxiv.org/pdf/1905.10180#page=8

For the related convention using subsets of up to h strings, see Gabrys,
Pattabiraman and Milenkovic, pp. 3 and 10.
https://arxiv.org/pdf/2110.02352#page=10

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BinarySums

/-- A binary word of length `N`, valued in `Fin 2`. -/
abbrev Word (N : ℕ) := Fin N → Fin 2

/-- A binary `B_q` code `C ⊆ {0, 1}^N`: equal `q`-tuple sums in `ℤ^N` arise only from
permutations of the `q`-tuple (i.e., injectivity of `q`-multiset sums with repetition). -/
def IsBqCode (q N : ℕ) (C : Finset (Word N)) : Prop :=
  ∀ f g : Fin q → Word N,
    (∀ t, f t ∈ C) →
    (∀ t, g t ∈ C) →
    (∀ j : Fin N, ∑ t : Fin q, ((f t j).val : ℤ) = ∑ t : Fin q, ((g t j).val : ℤ)) →
    ∃ σ : Equiv.Perm (Fin q), ∀ t, g t = f (σ t)

def SizeBound (h : ℕ) (A rate : ℝ) : Prop :=
  ∀ (n : ℕ) (C : Finset (Word n)), IsBqCode h n C →
    (C.card : ℝ) ≤ A * (2 : ℝ) ^ (rate * n)

def Bounds : Prop :=
  SizeBound 5 32 (359 / 1000) ∧
  SizeBound 6 64 (153 / 500) ∧
  SizeBound 7 64 (71 / 250) ∧
  SizeBound 8 512 (63 / 250)

end BinarySums

/-! ## Proofs -/

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 5000000

namespace BinarySums

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option linter.style.longLine false

attribute [local instance] Classical.propDecidable

/-- Coordinate difference `∑ a, f a - ∑ b, g b` in `Fin N → ℤ`. -/
def tupleDiff {r N : ℕ} (f g : Fin r → Word N) (j : Fin N) : ℤ :=
  ∑ a : Fin r, ((f a j).val : ℤ) - ∑ b : Fin r, ((g b j).val : ℤ)

/-- Nondegeneracy: the multisets of `f` and `g` are disjoint (`∀ a b, f a ≠ g b`). -/
def Nondeg {r N : ℕ} (f g : Fin r → Word N) : Prop :=
  ∀ a b : Fin r, f a ≠ g b

lemma word_val_le_one {N : ℕ} (x : Word N) (j : Fin N) : (x j).val ≤ 1 := by
  have := (x j).isLt; omega

lemma tupleDiff_abs_le {r N : ℕ} (f g : Fin r → Word N) (j : Fin N) :
    |tupleDiff f g j| ≤ (r : ℤ) := by
  unfold tupleDiff
  have h1 : (0 : ℤ) ≤ ∑ a : Fin r, ((f a j).val : ℤ) :=
    Finset.sum_nonneg (fun a _ => by positivity)
  have h2 : (0 : ℤ) ≤ ∑ b : Fin r, ((g b j).val : ℤ) :=
    Finset.sum_nonneg (fun b _ => by positivity)
  have h3 : ∑ a : Fin r, ((f a j).val : ℤ) ≤ (r : ℤ) := by
    calc ∑ a : Fin r, ((f a j).val : ℤ)
        ≤ ∑ _a : Fin r, (1 : ℤ) := Finset.sum_le_sum (fun a _ => by exact_mod_cast word_val_le_one (f a) j)
      _ = (r : ℤ) := by simp
  have h4 : ∑ b : Fin r, ((g b j).val : ℤ) ≤ (r : ℤ) := by
    calc ∑ b : Fin r, ((g b j).val : ℤ)
        ≤ ∑ _b : Fin r, (1 : ℤ) := Finset.sum_le_sum (fun b _ => by exact_mod_cast word_val_le_one (g b) j)
      _ = (r : ℤ) := by simp
  rw [abs_le]; constructor <;> linarith

/-- Helper: concatenate two tuples `Fin m → α` and `Fin n → α` into `Fin (m + n) → α`. -/
def concatFin {m n : ℕ} {α : Type*} (u : Fin m → α) (v : Fin n → α) : Fin (m + n) → α :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else v ⟨i.val - m, by omega⟩

lemma sum_concatFin {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    ∑ i : Fin (m + n), concatFin u v i = (∑ a : Fin m, u a) + (∑ b : Fin n, v b) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [concatFin, a.isLt]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [concatFin]

/-- Restricting a permutation of `Fin (m + n)` that maps the right block into the right block
yields permutations of `Fin m` and `Fin n`. -/
lemma perm_split_blocks {m n : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (hright : ∀ b : Fin n, m ≤ (σ ⟨m + b.val, by omega⟩).val) :
    ∃ (σ₁ : Equiv.Perm (Fin m)) (σ₂ : Equiv.Perm (Fin n)),
      (∀ a : Fin m, (σ ⟨a.val, by omega⟩).val = (σ₁ a).val) ∧
      (∀ b : Fin n, (σ ⟨m + b.val, by omega⟩).val = m + (σ₂ b).val) := by
  -- First build injective map `φ₂ : Fin n → Fin n` from the right block.
  let φ₂ : Fin n → Fin n := fun b =>
    ⟨(σ ⟨m + b.val, by omega⟩).val - m, by
      have hlt := (σ ⟨m + b.val, by omega⟩).isLt
      have hge := hright b
      omega⟩
  have hφ₂_inj : Function.Injective φ₂ := by
    intro b₁ b₂ h
    have hval : (σ ⟨m + b₁.val, by omega⟩).val - m = (σ ⟨m + b₂.val, by omega⟩).val - m := by
      simpa [φ₂] using congrArg Fin.val h
    have hge1 := hright b₁
    have hge2 := hright b₂
    have heq : σ ⟨m + b₁.val, by omega⟩ = σ ⟨m + b₂.val, by omega⟩ := Fin.ext (by omega)
    have heq' := σ.injective heq
    have hval' : m + b₁.val = m + b₂.val := by simpa using congrArg Fin.val heq'
    exact Fin.ext (by omega)
  let σ₂ : Equiv.Perm (Fin n) := Equiv.ofBijective φ₂ (Finite.injective_iff_bijective.mp hφ₂_inj)
  -- Since `σ` maps the right block bijectively onto the right block, it maps the left block into the left block.
  have hleft : ∀ a : Fin m, (σ ⟨a.val, by omega⟩).val < m := by
    intro a
    by_contra hge
    push Not at hge
    let b' : Fin n := ⟨(σ ⟨a.val, by omega⟩).val - m, by
      have := (σ ⟨a.val, by omega⟩).isLt; omega⟩
    obtain ⟨b, hb⟩ := σ₂.surjective b'
    have hval : (σ ⟨m + b.val, by omega⟩).val - m = (σ ⟨a.val, by omega⟩).val - m := by
      simpa [σ₂, φ₂, b'] using congrArg Fin.val hb
    have hge_b := hright b
    have heq : σ ⟨m + b.val, by omega⟩ = σ ⟨a.val, by omega⟩ := Fin.ext (by omega)
    have heq' := σ.injective heq
    have hval' : m + b.val = a.val := by simpa using congrArg Fin.val heq'
    have ha := a.isLt
    omega
  let φ₁ : Fin m → Fin m := fun a => ⟨(σ ⟨a.val, by omega⟩).val, hleft a⟩
  have hφ₁_inj : Function.Injective φ₁ := by
    intro a₁ a₂ h
    have hval : (σ ⟨a₁.val, by omega⟩).val = (σ ⟨a₂.val, by omega⟩).val := by
      simpa [φ₁] using congrArg Fin.val h
    have heq := σ.injective (Fin.ext hval)
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  let σ₁ : Equiv.Perm (Fin m) := Equiv.ofBijective φ₁ (Finite.injective_iff_bijective.mp hφ₁_inj)
  refine ⟨σ₁, σ₂, ?_, ?_⟩
  · intro a; rfl
  · intro b
    have hge := hright b
    change (σ ⟨m + b.val, by omega⟩).val = m + ((σ ⟨m + b.val, by omega⟩).val - m)
    omega

/-- Even `B_{2r}` uniqueness: two nondegenerate `r`-pairs with equal difference differ by
independent permutations of `Fin r`. -/
lemma bq_even_nondeg_eq_perm {r N : ℕ} {C : Finset (Word N)} (hC : IsBqCode (2 * r) N C)
    {f g f' g' : Fin r → Word N}
    (hf : ∀ a, f a ∈ C) (hg : ∀ b, g b ∈ C) (hf' : ∀ a, f' a ∈ C) (hg' : ∀ b, g' b ∈ C)
    (hnd : Nondeg f g)
    (hdiff : tupleDiff f g = tupleDiff f' g') :
    ∃ (σ₁ σ₂ : Equiv.Perm (Fin r)),
      (∀ a, f' a = f (σ₁ a)) ∧ (∀ b, g b = g' (σ₂ b)) := by
  have h2r : r + r = 2 * r := by omega
  let u : Fin (2 * r) → Word N := fun i => concatFin f g' ⟨i.val, by omega⟩
  let v : Fin (2 * r) → Word N := fun i => concatFin f' g ⟨i.val, by omega⟩
  have hu : ∀ t, u t ∈ C := by
    intro t; dsimp [u, concatFin]; split_ifs
    · exact hf _
    · exact hg' _
  have hv : ∀ t, v t ∈ C := by
    intro t; dsimp [v, concatFin]; split_ifs
    · exact hf' _
    · exact hg _
  have hsum : ∀ j : Fin N, ∑ t : Fin (2 * r), ((u t j).val : ℤ) =
      ∑ t : Fin (2 * r), ((v t j).val : ℤ) := by
    intro j
    have hd := congrFun hdiff j
    unfold tupleDiff at hd
    have h1 : ∑ t : Fin (2 * r), ((u t j).val : ℤ) =
        (∑ a : Fin r, ((f a j).val : ℤ)) + (∑ b : Fin r, ((g' b j).val : ℤ)) := by
      rw [← sum_concatFin (fun a => ((f a j).val : ℤ)) (fun b => ((g' b j).val : ℤ))]
      refine Fintype.sum_equiv (finCongr h2r.symm) _ _ (fun t => ?_)
      simp only [u, concatFin, finCongr]; dsimp; by_cases h : t.val < r <;> simp [h]
    have h2 : ∑ t : Fin (2 * r), ((v t j).val : ℤ) =
        (∑ a : Fin r, ((f' a j).val : ℤ)) + (∑ b : Fin r, ((g b j).val : ℤ)) := by
      rw [← sum_concatFin (fun a => ((f' a j).val : ℤ)) (fun b => ((g b j).val : ℤ))]
      refine Fintype.sum_equiv (finCongr h2r.symm) _ _ (fun t => ?_)
      simp only [v, concatFin, finCongr]; dsimp; by_cases h : t.val < r <;> simp [h]
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hC u v hu hv hsum
  let σ : Equiv.Perm (Fin (r + r)) := (finCongr h2r).trans (σ₀.trans (finCongr h2r).symm)
  have hσ_app : ∀ t : Fin (r + r), concatFin f' g t = concatFin f g' (σ t) := by
    intro t
    have h := hσ₀ (finCongr h2r t)
    exact h
  have hright : ∀ b : Fin r, r ≤ (σ ⟨r + b.val, by omega⟩).val := by
    intro b
    by_contra hlt
    push Not at hlt
    have h := hσ_app ⟨r + b.val, by omega⟩
    have hlhs : concatFin f' g ⟨r + b.val, by omega⟩ = g b := by
      simp [concatFin]
    have hrhs : concatFin f g' (σ ⟨r + b.val, by omega⟩) = f ⟨(σ ⟨r + b.val, by omega⟩).val, hlt⟩ := by
      simp [concatFin, hlt]
    rw [hlhs, hrhs] at h
    exact hnd ⟨(σ ⟨r + b.val, by omega⟩).val, hlt⟩ b h.symm
  obtain ⟨σ₁, σ₂, h1, h2⟩ := perm_split_blocks σ hright
  refine ⟨σ₁, σ₂, ?_, ?_⟩
  · intro a
    have h := hσ_app ⟨a.val, by omega⟩
    have hlhs : concatFin f' g ⟨a.val, by omega⟩ = f' a := by simp [concatFin, a.isLt]
    have hlt : (σ ⟨a.val, by omega⟩).val < r := by rw [h1 a]; exact (σ₁ a).isLt
    have hrhs : concatFin f g' (σ ⟨a.val, by omega⟩) = f (σ₁ a) := by
      simp only [concatFin, hlt, dite_true]
      congr 1; exact Fin.ext (h1 a)
    rw [hlhs, hrhs] at h; exact h
  · intro b
    have h := hσ_app ⟨r + b.val, by omega⟩
    have hlhs : concatFin f' g ⟨r + b.val, by omega⟩ = g b := by simp [concatFin]
    have hge : ¬ (σ ⟨r + b.val, by omega⟩).val < r := by rw [h2 b]; omega
    have hrhs : concatFin f g' (σ ⟨r + b.val, by omega⟩) = g' (σ₂ b) := by
      simp only [concatFin, hge, dite_false]
      congr 1; exact Fin.ext (by dsimp; have := h2 b; omega)
    rw [hlhs, hrhs] at h; exact h

/-- Unified even-`B_{2r}` nondegenerate fiber bound: at most `(r!)^2` ordered tuples in `C^r × C^r`
map to any difference `D : Fin N → ℤ`. -/
theorem bq_even_nondeg_fiber_card_le {r N : ℕ} {C : Finset (Word N)}
    (hC : IsBqCode (2 * r) N C) (D : Fin N → ℤ) :
    ((Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
      (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D)).card ≤ (Nat.factorial r) ^ 2 := by
  set S := (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
      (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D)
  by_cases hne : S.Nonempty
  · obtain ⟨⟨f₀, g₀⟩, hmem₀⟩ := hne
    simp only [S, mem_filter, mem_product, Fintype.mem_piFinset] at hmem₀
    have hsub : S ⊆ Finset.univ.image
        (fun σ : Equiv.Perm (Fin r) × Equiv.Perm (Fin r) => (f₀ ∘ σ.1, g₀ ∘ σ.2)) := by
      intro ⟨f, g⟩ hmem
      simp only [S, mem_filter, mem_product, Fintype.mem_piFinset] at hmem
      have hdiff : tupleDiff f₀ g₀ = tupleDiff f g := hmem₀.2.2.trans hmem.2.2.symm
      obtain ⟨σ₁, σ₂, h1, h2⟩ := bq_even_nondeg_eq_perm hC hmem₀.1.1 hmem₀.1.2 hmem.1.1 hmem.1.2
        hmem₀.2.1 hdiff
      rw [mem_image]
      refine ⟨(σ₁, σ₂.symm), mem_univ _, ?_⟩
      refine Prod.ext (funext fun a => (h1 a).symm) (funext fun a => ?_)
      have hb := h2 (σ₂.symm a)
      simp only [Equiv.apply_symm_apply] at hb
      exact hb
    calc S.card
        ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin r) × Equiv.Perm (Fin r) =>
            (f₀ ∘ σ.1, g₀ ∘ σ.2))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin r) × Equiv.Perm (Fin r))).card :=
            Finset.card_image_le
      _ = (Nat.factorial r) ^ 2 := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Odd `B_{2r - 1}` uniqueness (1 anchor): fixing `g (r - 1) = g' (r - 1)`, two nondegenerate
`r`-pairs with equal difference differ by permutations of `Fin r` and `Fin (r - 1)`. -/
lemma bq_odd_nondeg_eq_perm {r N : ℕ} (hr : 1 ≤ r) {C : Finset (Word N)}
    (hC : IsBqCode (2 * r - 1) N C)
    {f g f' g' : Fin r → Word N}
    (hf : ∀ a, f a ∈ C) (hg : ∀ b, g b ∈ C) (hf' : ∀ a, f' a ∈ C) (hg' : ∀ b, g' b ∈ C)
    (hnd : Nondeg f g)
    (hanchor : g ⟨r - 1, by omega⟩ = g' ⟨r - 1, by omega⟩)
    (hdiff : tupleDiff f g = tupleDiff f' g') :
    ∃ (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin (r - 1))),
      (∀ a : Fin r, f' a = f (σ₁ a)) ∧
      (∀ b : Fin (r - 1), g ⟨b.val, by omega⟩ = g' ⟨(σ₂ b).val, by omega⟩) := by
  have h2r1 : r + (r - 1) = 2 * r - 1 := by omega
  let g_init : Fin (r - 1) → Word N := fun b => g ⟨b.val, by omega⟩
  let g'_init : Fin (r - 1) → Word N := fun b => g' ⟨b.val, by omega⟩
  let u : Fin (2 * r - 1) → Word N := fun i => concatFin f g'_init ⟨i.val, by omega⟩
  let v : Fin (2 * r - 1) → Word N := fun i => concatFin f' g_init ⟨i.val, by omega⟩
  have hu : ∀ t, u t ∈ C := by
    intro t; dsimp [u, concatFin]; split_ifs
    · exact hf _
    · exact hg' _
  have hv : ∀ t, v t ∈ C := by
    intro t; dsimp [v, concatFin]; split_ifs
    · exact hf' _
    · exact hg _
  have hsum_split : ∀ (h : Fin r → ℤ),
      ∑ b : Fin r, h b = (∑ b : Fin (r - 1), h ⟨b.val, by omega⟩) + h ⟨r - 1, by omega⟩ := by
    intro h
    have hr' : r = (r - 1) + 1 := by omega
    calc ∑ b : Fin r, h b
        = ∑ i : Fin ((r - 1) + 1), h ⟨i.val, by omega⟩ := by
          refine Fintype.sum_equiv (finCongr hr') _ _ (fun i => by simp [finCongr])
      _ = (∑ b : Fin (r - 1), h ⟨b.castSucc.val, by omega⟩) + h ⟨(Fin.last (r - 1)).val, by omega⟩ :=
          Fin.sum_univ_castSucc _
      _ = (∑ b : Fin (r - 1), h ⟨b.val, by omega⟩) + h ⟨r - 1, by omega⟩ := rfl
  have hsum : ∀ j : Fin N, ∑ t : Fin (2 * r - 1), ((u t j).val : ℤ) =
      ∑ t : Fin (2 * r - 1), ((v t j).val : ℤ) := by
    intro j
    have hd := congrFun hdiff j
    unfold tupleDiff at hd
    rw [hsum_split (fun b => ((g b j).val : ℤ)), hsum_split (fun b => ((g' b j).val : ℤ)),
      hanchor] at hd
    have h1 : ∑ t : Fin (2 * r - 1), ((u t j).val : ℤ) =
        (∑ a : Fin r, ((f a j).val : ℤ)) + (∑ b : Fin (r - 1), ((g'_init b j).val : ℤ)) := by
      rw [← sum_concatFin (fun a => ((f a j).val : ℤ)) (fun b => ((g'_init b j).val : ℤ))]
      refine Fintype.sum_equiv (finCongr h2r1.symm) _ _ (fun t => ?_)
      simp only [u, concatFin, finCongr]; dsimp; by_cases h : t.val < r <;> simp [h]
    have h2 : ∑ t : Fin (2 * r - 1), ((v t j).val : ℤ) =
        (∑ a : Fin r, ((f' a j).val : ℤ)) + (∑ b : Fin (r - 1), ((g_init b j).val : ℤ)) := by
      rw [← sum_concatFin (fun a => ((f' a j).val : ℤ)) (fun b => ((g_init b j).val : ℤ))]
      refine Fintype.sum_equiv (finCongr h2r1.symm) _ _ (fun t => ?_)
      simp only [v, concatFin, finCongr]; dsimp; by_cases h : t.val < r <;> simp [h]
    dsimp [g_init, g'_init] at h1 h2
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hC u v hu hv hsum
  let σ : Equiv.Perm (Fin (r + (r - 1))) := (finCongr h2r1).trans (σ₀.trans (finCongr h2r1).symm)
  have hσ_app : ∀ t : Fin (r + (r - 1)), concatFin f' g_init t = concatFin f g'_init (σ t) := by
    intro t
    have h := hσ₀ (finCongr h2r1 t)
    exact h
  have hright : ∀ b : Fin (r - 1), r ≤ (σ ⟨r + b.val, by omega⟩).val := by
    intro b
    by_contra hlt
    push Not at hlt
    have h := hσ_app ⟨r + b.val, by omega⟩
    have hlhs : concatFin f' g_init ⟨r + b.val, by omega⟩ = g ⟨b.val, by omega⟩ := by
      simp [concatFin, g_init]
    have hrhs : concatFin f g'_init (σ ⟨r + b.val, by omega⟩) =
        f ⟨(σ ⟨r + b.val, by omega⟩).val, hlt⟩ := by
      simp [concatFin, hlt]
    rw [hlhs, hrhs] at h
    exact hnd ⟨(σ ⟨r + b.val, by omega⟩).val, hlt⟩ ⟨b.val, by omega⟩ h.symm
  obtain ⟨σ₁, σ₂, h1, h2⟩ := perm_split_blocks σ hright
  refine ⟨σ₁, σ₂, ?_, ?_⟩
  · intro a
    have h := hσ_app ⟨a.val, by omega⟩
    have hlhs : concatFin f' g_init ⟨a.val, by omega⟩ = f' a := by simp [concatFin, a.isLt]
    have hlt : (σ ⟨a.val, by omega⟩).val < r := by rw [h1 a]; exact (σ₁ a).isLt
    have hrhs : concatFin f g'_init (σ ⟨a.val, by omega⟩) = f (σ₁ a) := by
      simp only [concatFin, hlt, dite_true]; congr 1; exact Fin.ext (h1 a)
    rw [hlhs, hrhs] at h; exact h
  · intro b
    have h := hσ_app ⟨r + b.val, by omega⟩
    have hlhs : concatFin f' g_init ⟨r + b.val, by omega⟩ = g ⟨b.val, by omega⟩ := by
      simp [concatFin, g_init]
    have hge : ¬ (σ ⟨r + b.val, by omega⟩).val < r := by rw [h2 b]; omega
    have hrhs : concatFin f g'_init (σ ⟨r + b.val, by omega⟩) = g' ⟨(σ₂ b).val, by omega⟩ := by
      simp only [concatFin, hge, dite_false, g'_init]
      congr 1; exact Fin.ext (by dsimp; have := h2 b; omega)
    rw [hlhs, hrhs] at h; exact h

/-- Unified odd-`B_{2r - 1}` nondegenerate fiber bound: for each fixed anchor `y₀` and difference
`D : Fin N → ℤ`, at most `r! * (r - 1)!` ordered tuples in `C^r × C^r` match `(D, y₀)`. -/
theorem bq_odd_nondeg_fiber_card_le {r N : ℕ} (hr : 1 ≤ r) {C : Finset (Word N)}
    (hC : IsBqCode (2 * r - 1) N C) (D : Fin N → ℤ) (y₀ : Word N) :
    ((Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
      (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D ∧ p.2 ⟨r - 1, by omega⟩ = y₀)).card ≤
      Nat.factorial r * Nat.factorial (r - 1) := by
  set S := (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
      (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D ∧ p.2 ⟨r - 1, by omega⟩ = y₀)
  by_cases hne : S.Nonempty
  · obtain ⟨⟨f₀, g₀⟩, hmem₀⟩ := hne
    simp only [S, mem_filter, mem_product, Fintype.mem_piFinset] at hmem₀
    let liftG : Equiv.Perm (Fin (r - 1)) → (Fin r → Word N) := fun σ₂ b =>
      if hb : b.val < r - 1 then g₀ ⟨(σ₂ ⟨b.val, hb⟩).val, by omega⟩ else y₀
    have hsub : S ⊆ Finset.univ.image
        (fun σ : Equiv.Perm (Fin r) × Equiv.Perm (Fin (r - 1)) => (f₀ ∘ σ.1, liftG σ.2)) := by
      intro ⟨f, g⟩ hmem
      simp only [S, mem_filter, mem_product, Fintype.mem_piFinset] at hmem
      have hdiff : tupleDiff f₀ g₀ = tupleDiff f g := hmem₀.2.2.1.trans hmem.2.2.1.symm
      have hanc : g₀ ⟨r - 1, by omega⟩ = g ⟨r - 1, by omega⟩ := hmem₀.2.2.2.trans hmem.2.2.2.symm
      obtain ⟨σ₁, σ₂, h1, h2⟩ := bq_odd_nondeg_eq_perm hr hC hmem₀.1.1 hmem₀.1.2 hmem.1.1 hmem.1.2
        hmem₀.2.1 hanc hdiff
      rw [mem_image]
      refine ⟨(σ₁, σ₂.symm), mem_univ _, ?_⟩
      refine Prod.ext (funext fun a => (h1 a).symm) (funext fun a => ?_)
      dsimp [liftG]
      split_ifs with ha
      · have hb := h2 (σ₂.symm ⟨a.val, ha⟩)
        simp only [Equiv.apply_symm_apply] at hb
        exact hb
      · have ha_eq : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
        rw [ha_eq, hmem.2.2.2]
    calc S.card
        ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin r) × Equiv.Perm (Fin (r - 1)) =>
            (f₀ ∘ σ.1, liftG σ.2))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin r) × Equiv.Perm (Fin (r - 1)))).card :=
            Finset.card_image_le
      _ = Nat.factorial r * Nat.factorial (r - 1) := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
              Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

end BinarySums

noncomputable section

namespace BinarySums

open scoped BigOperators
open Finset Real Complex

set_option autoImplicit false
set_option linter.style.longLine false

attribute [local instance] Classical.propDecidable

/-! ## Finite Phase-Space Probability Law and `2r`-th Moment Energy -/

/-- A finite probability distribution on phase vectors `Fin N → ℝ`. -/
structure PhaseLaw (N : ℕ) where
  Ω : Type
  [fintype : Fintype Ω]
  w : Ω → ℝ
  θ : Ω → Fin N → ℝ
  hw_nonneg : ∀ ω, 0 ≤ w ω
  hw_sum : ∑ ω : Ω, w ω = 1

attribute [instance] PhaseLaw.fintype

/-- Exponential sum `F_C(φ) = ∑_{x ∈ C} exp(i ∑_j φ_j x_j)`. -/
def codeExpSum {N : ℕ} (C : Finset (Word N)) (φ : Fin N → ℝ) : ℂ :=
  ∑ x ∈ C, Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((x j).val : ℂ))

/-- `2r`-th moment energy `E_{2r}(C) = ∑ ω, w ω * ‖F_C(θ ω)‖^(2r)`. -/
def momentEnergy {N : ℕ} (L : PhaseLaw N) (r : ℕ) (C : Finset (Word N)) : ℝ :=
  ∑ ω : L.Ω, L.w ω * ‖codeExpSum C (L.θ ω)‖ ^ (2 * r)

/-- Real Fourier kernel `K(D) = ∑ ω, w ω * Re(exp(i ∑_j θ ω j * D j))`. -/
def phaseKernel {N : ℕ} (L : PhaseLaw N) (D : Fin N → ℤ) : ℝ :=
  ∑ ω : L.Ω, L.w ω * (Complex.exp (Complex.I * ∑ j : Fin N, ((L.θ ω j : ℝ) : ℂ) * (D j : ℂ))).re

/-- Uniform-measure lower bound factor `Λ_{2r}(L) = ∑ ω, w ω * ∏_j ((1 + cos(θ ω j)) / 2)^r`. -/
def phaseLambda {N : ℕ} (L : PhaseLaw N) (r : ℕ) : ℝ :=
  ∑ ω : L.Ω, L.w ω * ∏ j : Fin N, ((1 + Real.cos (L.θ ω j)) / 2) ^ r

/-- Coordinate-evenness of the kernel `K`. -/
def KernelEven {N : ℕ} (K : (Fin N → ℤ) → ℝ) : Prop :=
  ∀ (D : Fin N → ℤ) (s : Fin N → Fin 2),
    K (fun j => if s j = 1 then -D j else D j) = K D

lemma momentEnergy_nonneg {N : ℕ} (L : PhaseLaw N) (r : ℕ) (C : Finset (Word N)) :
    0 ≤ momentEnergy L r C :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (L.hw_nonneg ω) (pow_nonneg (norm_nonneg _) _))

/-! ## Expansion of `E_{2r}(C)` in terms of `phaseKernel` -/

lemma norm_codeExpSum_pow_two_mul {N : ℕ} (C : Finset (Word N)) (φ : Fin N → ℝ) (r : ℕ) :
    (‖codeExpSum C φ‖ ^ (2 * r) : ℝ) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C),
        (Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * (tupleDiff p.1 p.2 j : ℂ))).re := by
  have hsq : ((‖codeExpSum C φ‖ ^ (2 * r) : ℝ) : ℂ) =
      (codeExpSum C φ) ^ r * (starRingEnd ℂ (codeExpSum C φ)) ^ r := by
    rw [pow_mul, ← mul_pow]
    push_cast
    congr 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h1 : (codeExpSum C φ) ^ r =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => C),
        Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * (∑ a : Fin r, ((f a j).val : ℂ))) := by
    unfold codeExpSum
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [← Complex.exp_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : (starRingEnd ℂ (codeExpSum C φ)) ^ r =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin r => C),
        Complex.exp (-(Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * (∑ b : Fin r, ((g b j).val : ℂ)))) := by
    have hconj : starRingEnd ℂ (codeExpSum C φ) =
        ∑ x ∈ C, Complex.exp (-(Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((x j).val : ℂ))) := by
      unfold codeExpSum
      rw [map_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Complex.exp_conj]
      congr 1
      rw [map_mul, Complex.conj_I, map_sum]
      simp_rw [map_mul, Complex.conj_ofReal, map_natCast]
      ring
    rw [hconj, Finset.sum_pow']
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hprod : ((‖codeExpSum C φ‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C),
        Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * (tupleDiff p.1 p.2 j : ℂ)) := by
    rw [hsq, h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Complex.exp_add]
    congr 1
    unfold tupleDiff
    simp_rw [Int.cast_sub, Int.cast_sum, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib]
    ring
  have hre := congrArg Complex.re hprod
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

theorem momentEnergy_eq_sum_kernel {N : ℕ} (L : PhaseLaw N) (r : ℕ) (C : Finset (Word N)) :
    momentEnergy L r C =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C),
        phaseKernel L (tupleDiff p.1 p.2) := by
  unfold momentEnergy phaseKernel
  simp_rw [norm_codeExpSum_pow_two_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ## Hölder Inequality: `E_{2r - 2}^r ≤ E_{2r}^{r - 1}` -/

theorem momentEnergy_holder_le {N : ℕ} (L : PhaseLaw N) {r : ℕ} (hr : 2 ≤ r)
    (C : Finset (Word N)) :
    momentEnergy L (r - 1) C ^ r ≤ momentEnergy L r C ^ (r - 1) := by
  have hr1_pos : (0 : ℝ) < (r - 1 : ℕ) := by
    have : 0 < r - 1 := by omega
    exact_mod_cast this
  have hq_ge : (1 : ℝ) ≤ (r : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    rw [one_le_div hr1_pos]
    exact_mod_cast (show r - 1 ≤ r by omega)
  have hconv := convexOn_rpow hq_ge
  let a : L.Ω → ℝ := fun ω => ‖codeExpSum C (L.θ ω)‖ ^ (2 * (r - 1))
  have ha_nn : ∀ ω ∈ (Finset.univ : Finset L.Ω), a ω ∈ Set.Ici (0 : ℝ) :=
    fun ω _ => pow_nonneg (norm_nonneg _) _
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := L.w) (p := a)
    (fun ω _ => L.hw_nonneg ω) L.hw_sum ha_nn
  simp only [smul_eq_mul] at hjensen
  have hrhs : ∑ ω : L.Ω, L.w ω * (a ω) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) = momentEnergy L r C := by
    unfold momentEnergy
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    congr 1
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have hexp : ((2 * (r - 1) : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) = ((2 * r : ℕ) : ℝ) := by
      push_cast
      have hne : ((r - 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_natCast]
  rw [hrhs] at hjensen
  -- Raise both sides to the `(r - 1)`-th power.
  have hE_nn : 0 ≤ momentEnergy L (r - 1) C := momentEnergy_nonneg L (r - 1) C
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hE_nn _) hjensen (r - 1)
  have hlhs : ((momentEnergy L (r - 1) C) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ))) ^ (r - 1) =
      momentEnergy L (r - 1) C ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE_nn]
    have hexp : ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * ((r - 1 : ℕ) : ℝ) = (r : ℝ) := by
      have hne : ((r - 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_natCast]
  have hpow' : ((momentEnergy L (r - 1) C) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ))) ^ (r - 1) ≤
      (momentEnergy L r C) ^ (r - 1) := hpow
  rwa [hlhs] at hpow'

/-! ## Degenerate Union Bound: `E_{2r}^deg ≤ r^2 * M * E_{2r - 2}` -/

lemma dropFin_sum {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℤ) (a : Fin r) :
    ∑ i : Fin r, u i = u a + ∑ j : Fin (r - 1), u (Fin.succAbove (a.cast (by omega)) j |>.cast (by omega)) := by
  have hr' : (r - 1) + 1 = r := by omega
  let e : Fin ((r - 1) + 1) ≃ Fin r := finCongr hr'
  have h1 : ∑ i : Fin r, u i = ∑ i : Fin ((r - 1) + 1), u (e i) :=
    (Fintype.sum_equiv e (fun i => u (e i)) u (fun _ => rfl)).symm
  rw [h1, Fin.sum_univ_succAbove _ (e.symm a)]
  simp [e]

/-- Dropping one matching index pair `(a, b)` with `f a = g b` preserves `tupleDiff`. -/
lemma tupleDiff_drop_eq {r N : ℕ} (hr : 1 ≤ r) {f g : Fin r → Word N} {a b : Fin r}
    (heq : f a = g b) :
    tupleDiff f g =
      tupleDiff
        (fun i : Fin (r - 1) => f ((Fin.succAbove (a.cast (by omega)) i).cast (by omega)))
        (fun i : Fin (r - 1) => g ((Fin.succAbove (b.cast (by omega)) i).cast (by omega))) := by
  funext j
  unfold tupleDiff
  rw [dropFin_sum hr (fun i => ((f i j).val : ℤ)) a,
    dropFin_sum hr (fun i => ((g i j).val : ℤ)) b, heq]
  ring

theorem energy_deg_le {N : ℕ} (L : PhaseLaw N) {r : ℕ} (hr : 1 ≤ r) (C : Finset (Word N))
    (hK_nn : ∀ D, (∀ j, |D j| ≤ (r : ℤ)) → 0 ≤ phaseKernel L D) :
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
        (fun p => ¬ Nondeg p.1 p.2),
      phaseKernel L (tupleDiff p.1 p.2) ≤
    (r : ℝ) ^ 2 * (C.card : ℝ) * momentEnergy L (r - 1) C := by
  set P := Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)
  set P' := Fintype.piFinset (fun _ : Fin (r - 1) => C) ×ˢ Fintype.piFinset (fun _ : Fin (r - 1) => C)
  -- Each degenerate pair `(f, g)` belongs to at least one slice `{(a, b) : f a = g b}`.
  have hcover : ∑ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2) ≤
      ∑ ab : Fin r × Fin r, ∑ p ∈ P.filter (fun p => p.1 ab.1 = p.2 ab.2),
        phaseKernel L (tupleDiff p.1 p.2) := by
    have hpt : ∀ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2),
        phaseKernel L (tupleDiff p.1 p.2) ≤
          ∑ ab : Fin r × Fin r, if p.1 ab.1 = p.2 ab.2 then phaseKernel L (tupleDiff p.1 p.2) else 0 := by
      intro p hp
      have hnd := (Finset.mem_filter.mp hp).2
      unfold Nondeg at hnd
      push Not at hnd
      obtain ⟨a, b, hab⟩ := hnd
      have hle := Finset.single_le_sum
        (f := fun ab : Fin r × Fin r => if p.1 ab.1 = p.2 ab.2 then phaseKernel L (tupleDiff p.1 p.2) else 0)
        (fun ab _ => by
          split_ifs
          · exact hK_nn _ (tupleDiff_abs_le p.1 p.2)
          · exact le_rfl)
        (Finset.mem_univ (a, b))
      simpa [hab] using hle
    calc ∑ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2)
        ≤ ∑ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2),
            ∑ ab : Fin r × Fin r, if p.1 ab.1 = p.2 ab.2 then phaseKernel L (tupleDiff p.1 p.2) else 0 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ P,
            ∑ ab : Fin r × Fin r, if p.1 ab.1 = p.2 ab.2 then phaseKernel L (tupleDiff p.1 p.2) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ =>
            Finset.sum_nonneg (fun _ _ => by
              split_ifs
              · exact hK_nn _ (tupleDiff_abs_le p.1 p.2)
              · exact le_rfl))
      _ = ∑ ab : Fin r × Fin r, ∑ p ∈ P.filter (fun p => p.1 ab.1 = p.2 ab.2),
            phaseKernel L (tupleDiff p.1 p.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ab _ => ?_)
          rw [Finset.sum_filter]
  -- Each slice `(a, b)` equals `|C| * E_{2r - 2}(C)` via bijection with `C × P'`.
  have hslice : ∀ ab : Fin r × Fin r,
      ∑ p ∈ P.filter (fun p => p.1 ab.1 = p.2 ab.2), phaseKernel L (tupleDiff p.1 p.2) =
        (C.card : ℝ) * momentEnergy L (r - 1) C := by
    intro ⟨a, b⟩
    rw [momentEnergy_eq_sum_kernel]
    have hcard_mul : (C.card : ℝ) * ∑ q ∈ P', phaseKernel L (tupleDiff q.1 q.2) =
        ∑ x ∈ C ×ˢ P', phaseKernel L (tupleDiff x.2.1 x.2.2) := by
      symm
      rw [Finset.sum_product]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_mul]
    let dropF : (Fin r → Word N) → (Fin (r - 1) → Word N) :=
      fun f i => f ((Fin.succAbove (a.cast (by omega)) i).cast (by omega))
    let dropG : (Fin r → Word N) → (Fin (r - 1) → Word N) :=
      fun g i => g ((Fin.succAbove (b.cast (by omega)) i).cast (by omega))
    let insF : Word N → (Fin (r - 1) → Word N) → (Fin r → Word N) := fun x f i =>
      Fin.insertNth (α := fun _ => Word N) (a.cast (by omega)) x f (i.cast (by omega))
    let insG : Word N → (Fin (r - 1) → Word N) → (Fin r → Word N) := fun x g i =>
      Fin.insertNth (α := fun _ => Word N) (b.cast (by omega)) x g (i.cast (by omega))
    refine Finset.sum_nbij' (fun p => (p.1 a, (dropF p.1, dropG p.2)))
      (fun x => (insF x.1 x.2.1, insG x.1 x.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, P, Finset.mem_product, Fintype.mem_piFinset] at hp
      simp only [Finset.mem_product, P', Fintype.mem_piFinset, dropF, dropG]
      exact ⟨hp.1.1 a, fun i => hp.1.1 _, fun i => hp.1.2 _⟩
    · intro x hx
      simp only [Finset.mem_product, P', Fintype.mem_piFinset] at hx
      simp only [Finset.mem_filter, P, Finset.mem_product, Fintype.mem_piFinset,
        insF, insG]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.succAboveCases (a.cast (by omega)) ?_ ?_ (i.cast (by omega))
        · simpa using hx.1
        · intro j; simpa using hx.2.1 j
      · intro i
        refine Fin.succAboveCases (b.cast (by omega)) ?_ ?_ (i.cast (by omega))
        · simpa using hx.1
        · intro j; simpa using hx.2.2 j
      · simp
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · dsimp [insF, dropF]
        have hi : i = (i.cast (by omega : r = (r - 1) + 1)).cast (by omega) := rfl
        conv_rhs => rw [hi]
        refine Fin.succAboveCases (a.cast (by omega)) ?_ ?_ (i.cast (by omega))
        · simp
        · intro k; simp
      · dsimp [insG, dropG]
        have hi : i = (i.cast (by omega : r = (r - 1) + 1)).cast (by omega) := rfl
        conv_rhs => rw [hi]
        refine Fin.succAboveCases (b.cast (by omega)) ?_ ?_ (i.cast (by omega))
        · simp [hp.2]
        · intro k; simp
    · intro x _
      refine Prod.ext (by simp [insF]) (Prod.ext (funext fun k => by simp [insF, dropF])
        (funext fun k => by simp [insG, dropG]))
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      rw [tupleDiff_drop_eq hr heq]
  calc ∑ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2)
      ≤ ∑ ab : Fin r × Fin r, (C.card : ℝ) * momentEnergy L (r - 1) C := by
        calc _ ≤ ∑ ab : Fin r × Fin r, ∑ p ∈ P.filter (fun p => p.1 ab.1 = p.2 ab.2),
                  phaseKernel L (tupleDiff p.1 p.2) := hcover
          _ = _ := Finset.sum_congr rfl (fun ab _ => hslice ab)
    _ = (r : ℝ) ^ 2 * (C.card : ℝ) * momentEnergy L (r - 1) C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ## `ℤ₂^N`-Symmetrization Lower Bound: `M^{2r} * Λ_{2r}(L) ≤ E_{2r}(C)` -/

/-- Coordinate XOR on `Word N = Fin N → Fin 2`. -/
def wordXor {N : ℕ} (g x : Word N) : Word N :=
  fun j => if g j = 1 then ⟨1 - (x j).val, by have := (x j).isLt; omega⟩ else x j

lemma wordXor_involutive {N : ℕ} (g : Word N) : Function.Involutive (wordXor g) := by
  intro x; funext j; unfold wordXor
  split_ifs
  · ext; dsimp; have := (x j).isLt; omega
  · rfl

lemma tupleDiff_wordXor {r N : ℕ} (g : Word N) (f h : Fin r → Word N) :
    tupleDiff (fun a => wordXor g (f a)) (fun b => wordXor g (h b)) =
      fun j => if g j = 1 then -tupleDiff f h j else tupleDiff f h j := by
  funext j
  unfold tupleDiff wordXor
  split_ifs with hg
  · have h1 : ∀ u : Fin r → Word N,
        ∑ a : Fin r, ((1 - (u a j).val : ℕ) : ℤ) = (r : ℤ) - ∑ a : Fin r, ((u a j).val : ℤ) := by
      intro u
      have hpt : ∀ a : Fin r, ((1 - (u a j).val : ℕ) : ℤ) = 1 - ((u a j).val : ℤ) := by
        intro a; have := word_val_le_one (u a) j; omega
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    simp only [hg, ↓reduceIte]
    rw [h1 f, h1 h]
    ring
  · simp only [hg, ↓reduceIte]

/-- Coordinate-evenness of `phaseKernel` implies `E_{2r}(C ⊕ g) = E_{2r}(C)`. -/
lemma momentEnergy_image_wordXor {N : ℕ} (L : PhaseLaw N) (r : ℕ) (C : Finset (Word N))
    (hEven : KernelEven (phaseKernel L)) (g : Word N) :
    momentEnergy L r (C.image (wordXor g)) = momentEnergy L r C := by
  rw [momentEnergy_eq_sum_kernel, momentEnergy_eq_sum_kernel]
  let φ : (Fin r → Word N) × (Fin r → Word N) → (Fin r → Word N) × (Fin r → Word N) :=
    fun p => (fun a => wordXor g (p.1 a), fun b => wordXor g (p.2 b))
  refine Finset.sum_nbij' φ φ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_image] at hp ⊢
    refine ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨x, hx, hxe⟩ := hp.1 a
      simpa [φ, ← hxe, wordXor_involutive g x] using hx
    · obtain ⟨x, hx, hxe⟩ := hp.2 b
      simpa [φ, ← hxe, wordXor_involutive g x] using hx
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_image] at hp ⊢
    exact ⟨fun a => ⟨p.1 a, hp.1 a, rfl⟩, fun b => ⟨p.2 b, hp.2 b, rfl⟩⟩
  · intro p _; exact Prod.ext (funext fun a => wordXor_involutive g (p.1 a))
      (funext fun b => wordXor_involutive g (p.2 b))
  · intro p _; exact Prod.ext (funext fun a => wordXor_involutive g (p.1 a))
      (funext fun b => wordXor_involutive g (p.2 b))
  · intro p _
    dsimp [φ]
    rw [tupleDiff_wordXor, hEven]

lemma norm_one_add_exp_I_sq (t : ℝ) :
    ‖(1 + Complex.exp (Complex.I * t)) / 2‖ ^ 2 = (1 + Real.cos t) / 2 := by
  rw [norm_div, div_pow, Complex.norm_ofNat]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  have hre : (Complex.exp (Complex.I * t)).re = Real.cos t := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.exp (Complex.I * t)).im = Real.sin t := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [hre, him]
  have hcs := Real.cos_sq_add_sin_sq t
  nlinarith

lemma sum_codeExpSum_wordXor {N : ℕ} (C : Finset (Word N)) (φ : Fin N → ℝ) :
    ∑ g : Word N, codeExpSum (C.image (wordXor g)) φ =
      (C.card : ℂ) * (2 : ℂ) ^ N * ∏ j : Fin N, ((1 + Complex.exp (Complex.I * (φ j : ℂ))) / 2) := by
  have h_each : ∀ g : Word N, codeExpSum (C.image (wordXor g)) φ =
      ∑ x ∈ C, Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((wordXor g x j).val : ℂ)) := by
    intro g
    unfold codeExpSum
    rw [Finset.sum_image (fun x _ y _ h => (wordXor_involutive g).injective h)]
  simp_rw [h_each]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ C,
      ∑ g : Word N, Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((wordXor g x j).val : ℂ)) =
        (2 : ℂ) ^ N * ∏ j : Fin N, ((1 + Complex.exp (Complex.I * (φ j : ℂ))) / 2) := by
    intro x _
    have hsym : ∀ g : Word N, wordXor g x = wordXor x g := by
      intro g; funext j; unfold wordXor
      have hgv := (g j).isLt; have hxv := (x j).isLt
      by_cases h1 : g j = 1 <;> by_cases h2 : x j = 1
      · ext; simp [h1, h2]
      · have hx0 : (x j).val = 0 := by
          by_contra hne; exact h2 (Fin.ext (by omega))
        ext; simp [h1, h2, hx0]
      · have hg0 : (g j).val = 0 := by
          by_contra hne; exact h1 (Fin.ext (by omega))
        ext; simp [h1, h2, hg0]
      · have hg0 : (g j).val = 0 := by
          by_contra hne; exact h1 (Fin.ext (by omega))
        have hx0 : (x j).val = 0 := by
          by_contra hne; exact h2 (Fin.ext (by omega))
        ext; simp [h1, h2, hg0, hx0]
    have hbij : ∑ g : Word N, Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((wordXor g x j).val : ℂ)) =
        ∑ y : Word N, Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((y j).val : ℂ)) := by
      refine Fintype.sum_equiv (Equiv.ofBijective (fun g => wordXor g x)
        (by
          have hinj : Function.Injective (fun g => wordXor g x) := by
            intro g₁ g₂ h
            dsimp only at h
            rw [hsym g₁, hsym g₂] at h
            exact (wordXor_involutive x).injective h
          exact Finite.injective_iff_bijective.mp hinj)) _ _ (fun _ => rfl)
    rw [hbij]
    have hprod : ∑ y : Word N, Complex.exp (Complex.I * ∑ j : Fin N, ((φ j : ℝ) : ℂ) * ((y j).val : ℂ)) =
        ∏ j : Fin N, (1 + Complex.exp (Complex.I * (φ j : ℂ))) := by
      simp_rw [Finset.mul_sum, Complex.exp_sum]
      rw [← Fintype.prod_sum (fun (j : Fin N) (b : Fin 2) =>
        Complex.exp (Complex.I * (((φ j : ℝ) : ℂ) * (b.val : ℂ))))]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Fin.sum_univ_two]
      simp
    rw [hprod]
    have hdiv : ∏ j : Fin N, ((1 + Complex.exp (Complex.I * (φ j : ℂ))) / 2) =
        (∏ j : Fin N, (1 + Complex.exp (Complex.I * (φ j : ℂ)))) / (2 : ℂ) ^ N := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hdiv]
    have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    field_simp [h2ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- `ℤ₂^N`-symmetrization lower bound: `|C|^{2r} * Λ_{2r}(L) ≤ E_{2r}(C)`. -/
theorem momentEnergy_symmetrization_ge {N : ℕ} (L : PhaseLaw N) {r : ℕ} (hr : 1 ≤ r)
    (C : Finset (Word N)) (hEven : KernelEven (phaseKernel L)) :
    (C.card : ℝ) ^ (2 * r) * phaseLambda L r ≤ momentEnergy L r C := by
  have havg : momentEnergy L r C =
      (1 / (2 : ℝ) ^ N) * ∑ g : Word N, momentEnergy L r (C.image (wordXor g)) := by
    simp_rw [momentEnergy_image_wordXor L r C hEven, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have h2ne : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    field_simp [h2ne]
  rw [havg]
  unfold momentEnergy phaseLambda
  rw [Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 / (2 : ℝ) ^ N)), mul_assoc]
  have hpt : (C.card : ℝ) ^ (2 * r) * ∏ j : Fin N, ((1 + Real.cos (L.θ ω j)) / 2) ^ r ≤
      (1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ^ (2 * r) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    -- Triangle inequality + Jensen on `t ↦ t ^ (2 * r)`.
    have htri : ‖(1 / (2 : ℝ) ^ N : ℂ) * ∑ g : Word N, codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ≤
        (1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖ := by
      rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hnorm_lhs :
        ‖(1 / (2 : ℝ) ^ N : ℂ) * ∑ g : Word N, codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ^ (2 * r) =
          (C.card : ℝ) ^ (2 * r) * ∏ j : Fin N, ((1 + Real.cos (L.θ ω j)) / 2) ^ r := by
      rw [sum_codeExpSum_wordXor]
      have hsimp : (1 / (2 : ℝ) ^ N : ℂ) * ((C.card : ℂ) * (2 : ℂ) ^ N *
          ∏ j : Fin N, ((1 + Complex.exp (Complex.I * (L.θ ω j : ℂ))) / 2)) =
          (C.card : ℂ) * ∏ j : Fin N, ((1 + Complex.exp (Complex.I * (L.θ ω j : ℂ))) / 2) := by
        push_cast
        have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
        field_simp [h2ne]
      rw [hsimp, norm_mul, Complex.norm_natCast, norm_prod, mul_pow, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [pow_mul, norm_one_add_exp_I_sq]
    have hjensen : ((1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖) ^ (2 * r) ≤
        (1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ^ (2 * r) := by
      have hconv := convexOn_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * r) : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ))
      have hw_sum : ∑ _g : Word N, (1 / (2 : ℝ) ^ N) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [h2pos.ne']
      have hj := hconv.map_sum_le (t := Finset.univ)
        (w := fun _ : Word N => (1 / (2 : ℝ) ^ N))
        (p := fun g => ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖)
        (fun _ _ => by positivity) hw_sum (fun _ _ => norm_nonneg _)
      simp only [smul_eq_mul, Real.rpow_natCast] at hj
      simpa only [Finset.mul_sum] using hj
    calc (C.card : ℝ) ^ (2 * r) * ∏ j : Fin N, ((1 + Real.cos (L.θ ω j)) / 2) ^ r
        = ‖(1 / (2 : ℝ) ^ N : ℂ) * ∑ g : Word N, codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ^ (2 * r) :=
            hnorm_lhs.symm
      _ ≤ ((1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖) ^ (2 * r) :=
            pow_le_pow_left₀ (norm_nonneg _) htri (2 * r)
      _ ≤ (1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ^ (2 * r) :=
            hjensen
  have hcomm : (C.card : ℝ) ^ (2 * r) * (L.w ω * ∏ j : Fin N, ((1 + Real.cos (L.θ ω j)) / 2) ^ r) =
      L.w ω * ((C.card : ℝ) ^ (2 * r) * ∏ j : Fin N, ((1 + Real.cos (L.θ ω j)) / 2) ^ r) := by ring
  have hcomm2 : (L.w ω * ∑ i : Word N, ‖codeExpSum (C.image (wordXor i)) (L.θ ω)‖ ^ (2 * r)) * (1 / (2 : ℝ) ^ N) =
      L.w ω * ((1 / (2 : ℝ) ^ N) * ∑ g : Word N, ‖codeExpSum (C.image (wordXor g)) (L.θ ω)‖ ^ (2 * r)) := by ring
  rw [hcomm, hcomm2]
  exact mul_le_mul_of_nonneg_left hpt (L.hw_nonneg ω)

/-! ## Unified Dichotomies for `B_{2r}` (0 anchors) and `B_{2r-1}` (1 anchor) -/

/-- General algebraic dichotomy helper: if `0 ≤ E`, `M^{2r} Λ ≤ E`, and
`E ≤ A * M * E^{(r-1)/r} + B` (expressed without fractional powers via `E_prev^r ≤ E^{r-1}`),
then for any `α ∈ (0, 1)`, either `M^r Λ ≤ (A / α)^r` or `M^{2r} Λ ≤ B / (1 - α)`. -/
lemma dichotomy_of_holder_split {r : ℕ} (hr : 2 ≤ r)
    {M E Eprev Λ A B α : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E) (_hEprev : 0 ≤ Eprev) (hA : 0 ≤ A) (hα0 : 0 < α) (hα1 : α < 1)
    (hlow : M ^ (2 * r) * Λ ≤ E)
    (hholder : Eprev ^ r ≤ E ^ (r - 1))
    (hup : E ≤ A * M * Eprev + B) :
    M ^ r * Λ ≤ (A / α) ^ r ∨ M ^ (2 * r) * Λ ≤ B / (1 - α) := by
  by_cases hbranch : α * E ≤ A * M * Eprev
  · left
    by_cases hE0 : E = 0
    · rw [hE0] at hlow
      by_cases hM0 : M = 0
      · rw [hM0, zero_pow (by omega : r ≠ 0), zero_mul]; positivity
      · have hΛle : Λ ≤ 0 := nonpos_of_mul_nonpos_right hlow (pow_pos (lt_of_le_of_ne hM (Ne.symm hM0)) _)
        exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hM r) hΛle).trans (by positivity)
    · have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hE0)
      have h1 : E ≤ (A / α) * M * Eprev := by
        have := (le_div_iff₀ hα0).mpr (show E * α ≤ A * M * Eprev by linarith)
        calc E ≤ (A * M * Eprev) / α := this
          _ = (A / α) * M * Eprev := by ring
      have hpow : E ^ r ≤ ((A / α) * M) ^ r * Eprev ^ r := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hE h1 r
      have hpow2 : E ^ r ≤ ((A / α) * M) ^ r * E ^ (r - 1) :=
        hpow.trans (mul_le_mul_of_nonneg_left hholder (by positivity))
      have hsplit : E ^ r = E * E ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
      rw [hsplit] at hpow2
      have hEle : E ≤ ((A / α) * M) ^ r := le_of_mul_le_mul_right hpow2 (pow_pos hEpos (r - 1))
      rw [mul_pow] at hEle
      have hM2r : M ^ (2 * r) * Λ ≤ (A / α) ^ r * M ^ r := hlow.trans hEle
      by_cases hM0 : M = 0
      · rw [hM0, zero_pow (by omega : r ≠ 0), zero_mul]; positivity
      · have hMr_pos : 0 < M ^ r := pow_pos (lt_of_le_of_ne hM (Ne.symm hM0)) r
        have hM2r' : M ^ r * Λ * M ^ r ≤ (A / α) ^ r * M ^ r := by
          have : M ^ (2 * r) = M ^ r * M ^ r := by rw [two_mul, pow_add]
          rw [this] at hM2r
          linarith
        exact le_of_mul_le_mul_right hM2r' hMr_pos
  · right
    push Not at hbranch
    have h1 : (1 - α) * E ≤ B := by linarith
    have h2 : E ≤ B / (1 - α) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact hlow.trans h2

/-- Unified nondegenerate sum bound for `B_{2r}` (0 anchors) over any finite superset `Supp`
of the support of `K` on `[-r, r]^N`. -/
theorem energy_nondeg_le_even {r N : ℕ} (L : PhaseLaw N) {C : Finset (Word N)}
    (hC : IsBqCode (2 * r) N C)
    (hK_nn : ∀ D, (∀ j, |D j| ≤ (r : ℤ)) → 0 ≤ phaseKernel L D)
    (Supp : Finset (Fin N → ℤ))
    (hSupp_bd : ∀ D ∈ Supp, ∀ j, |D j| ≤ (r : ℤ))
    (hSupp : ∀ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)),
      phaseKernel L (tupleDiff p.1 p.2) ≠ 0 → tupleDiff p.1 p.2 ∈ Supp) :
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
        (fun p => Nondeg p.1 p.2),
      phaseKernel L (tupleDiff p.1 p.2) ≤
    ((Nat.factorial r : ℝ) ^ 2) * ∑ D ∈ Supp, phaseKernel L D := by
  set P := Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)
  have hfiber : ∑ p ∈ P.filter (fun p => Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2) =
      ∑ D ∈ Supp, ∑ p ∈ P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D),
        phaseKernel L (tupleDiff p.1 p.2) := by
    have hzero : ∀ p ∈ P.filter (fun p => Nondeg p.1 p.2),
        tupleDiff p.1 p.2 ∉ Supp → phaseKernel L (tupleDiff p.1 p.2) = 0 := by
      intro p hp hnot
      by_contra hne
      exact hnot (hSupp p (Finset.mem_filter.mp hp).1 hne)
    rw [← Finset.sum_filter_of_ne (p := fun p => tupleDiff p.1 p.2 ∈ Supp) (fun p hp hne => by
      by_contra hnot; exact hne (hzero p hp hnot))]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Supp)
      (g := fun p : (Fin r → Word N) × (Fin r → Word N) => tupleDiff p.1 p.2)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl (fun D hD => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hpP, hnd⟩, _⟩, hD'⟩; exact ⟨hpP, hnd, hD'⟩
    · rintro ⟨hpP, hnd, hD'⟩
      exact ⟨⟨⟨hpP, hnd⟩, by rw [hD']; exact hD⟩, hD'⟩
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_le_sum (fun D hD => ?_)
  have hconst : ∑ p ∈ P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D),
      phaseKernel L (tupleDiff p.1 p.2) =
      ((P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D)).card : ℝ) * phaseKernel L D := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard : ((P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D)).card : ℝ) ≤
      (Nat.factorial r : ℝ) ^ 2 := by
    exact_mod_cast bq_even_nondeg_fiber_card_le hC D
  exact mul_le_mul_of_nonneg_right hcard (hK_nn D (hSupp_bd D hD))

/-- Unified nondegenerate sum bound for `B_{2r-1}` (1 anchor). -/
theorem energy_nondeg_le_odd {r N : ℕ} (hr : 1 ≤ r) (L : PhaseLaw N) {C : Finset (Word N)}
    (hC : IsBqCode (2 * r - 1) N C)
    (hK_nn : ∀ D, (∀ j, |D j| ≤ (r : ℤ)) → 0 ≤ phaseKernel L D)
    (Supp : Finset (Fin N → ℤ))
    (hSupp_bd : ∀ D ∈ Supp, ∀ j, |D j| ≤ (r : ℤ))
    (hSupp : ∀ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)),
      phaseKernel L (tupleDiff p.1 p.2) ≠ 0 → tupleDiff p.1 p.2 ∈ Supp) :
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)).filter
        (fun p => Nondeg p.1 p.2),
      phaseKernel L (tupleDiff p.1 p.2) ≤
    ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ)) * (C.card : ℝ) *
      ∑ D ∈ Supp, phaseKernel L D := by
  set P := Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)
  have hfiber : ∑ p ∈ P.filter (fun p => Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2) =
      ∑ y₀ ∈ C, ∑ D ∈ Supp,
        ∑ p ∈ P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D ∧ p.2 ⟨r - 1, by omega⟩ = y₀),
          phaseKernel L (tupleDiff p.1 p.2) := by
    have hzero : ∀ p ∈ P.filter (fun p => Nondeg p.1 p.2),
        tupleDiff p.1 p.2 ∉ Supp → phaseKernel L (tupleDiff p.1 p.2) = 0 := by
      intro p hp hnot
      by_contra hne
      exact hnot (hSupp p (Finset.mem_filter.mp hp).1 hne)
    rw [← Finset.sum_filter_of_ne (p := fun p => tupleDiff p.1 p.2 ∈ Supp) (fun p hp hne => by
      by_contra hnot; exact hne (hzero p hp hnot))]
    rw [← Finset.sum_fiberwise_of_maps_to (t := C)
      (g := fun p : (Fin r → Word N) × (Fin r → Word N) => p.2 ⟨r - 1, by omega⟩)
      (fun p hp => by
        have hpP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact (Fintype.mem_piFinset.mp (Finset.mem_product.mp hpP).2) ⟨r - 1, by omega⟩)]
    refine Finset.sum_congr rfl (fun y₀ _ => ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (t := Supp)
      (g := fun p : (Fin r → Word N) × (Fin r → Word N) => tupleDiff p.1 p.2)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)]
    refine Finset.sum_congr rfl (fun D hD => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hpP, hnd⟩, _⟩, hy₀⟩, hD'⟩; exact ⟨hpP, hnd, hD', hy₀⟩
    · rintro ⟨hpP, hnd, hD', hy₀⟩
      exact ⟨⟨⟨⟨hpP, hnd⟩, by rw [hD']; exact hD⟩, hy₀⟩, hD'⟩
  rw [hfiber]
  have hrhs_eq : ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ)) * (C.card : ℝ) *
      ∑ D ∈ Supp, phaseKernel L D =
      ∑ _y₀ ∈ C, ∑ D ∈ Supp,
        ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ)) * phaseKernel L D := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [hrhs_eq]
  refine Finset.sum_le_sum (fun y₀ _ => Finset.sum_le_sum (fun D hD => ?_))
  have hconst : ∑ p ∈ P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D ∧ p.2 ⟨r - 1, by omega⟩ = y₀),
      phaseKernel L (tupleDiff p.1 p.2) =
      ((P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D ∧ p.2 ⟨r - 1, by omega⟩ = y₀)).card : ℝ) *
        phaseKernel L D := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2.1]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard : ((P.filter (fun p => Nondeg p.1 p.2 ∧ tupleDiff p.1 p.2 = D ∧ p.2 ⟨r - 1, by omega⟩ = y₀)).card : ℝ) ≤
      (Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) := by
    exact_mod_cast bq_odd_nondeg_fiber_card_le hr hC D y₀
  exact mul_le_mul_of_nonneg_right hcard (hK_nn D (hSupp_bd D hD))

/-- **Unified `B_{2r}` Dichotomy (all `r ≥ 2`, arbitrary split `α ∈ (0, 1)`):**
`M^r * Λ ≤ (r^2 / α)^r` OR `M^{2r} * Λ ≤ ((r!)^2 / (1 - α)) * Y`. -/
theorem bq_even_dichotomy {r N : ℕ} (hr : 2 ≤ r) (L : PhaseLaw N) {C : Finset (Word N)}
    (hC : IsBqCode (2 * r) N C)
    (hK_nn : ∀ D, (∀ j, |D j| ≤ (r : ℤ)) → 0 ≤ phaseKernel L D)
    (hEven : KernelEven (phaseKernel L))
    (Supp : Finset (Fin N → ℤ))
    (hSupp_bd : ∀ D ∈ Supp, ∀ j, |D j| ≤ (r : ℤ))
    (hSupp : ∀ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)),
      phaseKernel L (tupleDiff p.1 p.2) ≠ 0 → tupleDiff p.1 p.2 ∈ Supp)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (C.card : ℝ) ^ r * phaseLambda L r ≤ ((r : ℝ) ^ 2 / α) ^ r ∨
    (C.card : ℝ) ^ (2 * r) * phaseLambda L r ≤
      ((Nat.factorial r : ℝ) ^ 2 / (1 - α)) * ∑ D ∈ Supp, phaseKernel L D := by
  set P := Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)
  have hsplit : momentEnergy L r C =
      (∑ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2)) +
      (∑ p ∈ P.filter (fun p => Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2)) := by
    rw [momentEnergy_eq_sum_kernel, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => Nondeg p.1 p.2) _).symm
  have hup : momentEnergy L r C ≤
      (r : ℝ) ^ 2 * (C.card : ℝ) * momentEnergy L (r - 1) C +
      ((Nat.factorial r : ℝ) ^ 2) * ∑ D ∈ Supp, phaseKernel L D := by
    rw [hsplit]
    exact add_le_add (energy_deg_le L (by omega) C hK_nn)
      (energy_nondeg_le_even L hC hK_nn Supp hSupp_bd hSupp)
  have hres := dichotomy_of_holder_split hr (Nat.cast_nonneg C.card)
    (momentEnergy_nonneg L r C) (momentEnergy_nonneg L (r - 1) C) (by positivity) hα0 hα1
    (momentEnergy_symmetrization_ge L (by omega) C hEven)
    (momentEnergy_holder_le L hr C) hup
  rcases hres with h1 | h2
  · exact Or.inl h1
  · right; simpa only [mul_div_right_comm] using h2

/-- **Unified `B_{2r - 1}` Dichotomy (all `r ≥ 2`, 1 anchor, arbitrary split `α ∈ (0, 1)`):**
`M^r * Λ ≤ (r^2 / α)^r` OR `M^{2r - 1} * Λ ≤ (r! * (r - 1)! / (1 - α)) * Y`. -/
theorem bq_odd_dichotomy {r N : ℕ} (hr : 2 ≤ r) (L : PhaseLaw N) {C : Finset (Word N)}
    (hC : IsBqCode (2 * r - 1) N C)
    (hK_nn : ∀ D, (∀ j, |D j| ≤ (r : ℤ)) → 0 ≤ phaseKernel L D)
    (hEven : KernelEven (phaseKernel L))
    (Supp : Finset (Fin N → ℤ))
    (hSupp_bd : ∀ D ∈ Supp, ∀ j, |D j| ≤ (r : ℤ))
    (hSupp : ∀ p ∈ (Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)),
      phaseKernel L (tupleDiff p.1 p.2) ≠ 0 → tupleDiff p.1 p.2 ∈ Supp)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (C.card : ℝ) ^ r * phaseLambda L r ≤ ((r : ℝ) ^ 2 / α) ^ r ∨
    (C.card : ℝ) ^ (2 * r - 1) * phaseLambda L r ≤
      ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) / (1 - α)) *
        ∑ D ∈ Supp, phaseKernel L D := by
  by_cases hM0 : C.card = 0
  · left; rw [hM0, Nat.cast_zero, zero_pow (by omega : r ≠ 0), zero_mul]; positivity
  have hMpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  set P := Fintype.piFinset (fun _ : Fin r => C) ×ˢ Fintype.piFinset (fun _ : Fin r => C)
  have hsplit : momentEnergy L r C =
      (∑ p ∈ P.filter (fun p => ¬ Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2)) +
      (∑ p ∈ P.filter (fun p => Nondeg p.1 p.2), phaseKernel L (tupleDiff p.1 p.2)) := by
    rw [momentEnergy_eq_sum_kernel, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => Nondeg p.1 p.2) _).symm
  have hup : momentEnergy L r C ≤
      (r : ℝ) ^ 2 * (C.card : ℝ) * momentEnergy L (r - 1) C +
      ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ)) * (C.card : ℝ) *
        ∑ D ∈ Supp, phaseKernel L D := by
    rw [hsplit]
    exact add_le_add (energy_deg_le L (by omega) C hK_nn)
      (energy_nondeg_le_odd (by omega) L hC hK_nn Supp hSupp_bd hSupp)
  have hres := dichotomy_of_holder_split hr hMpos.le
    (momentEnergy_nonneg L r C) (momentEnergy_nonneg L (r - 1) C) (by positivity) hα0 hα1
    (momentEnergy_symmetrization_ge L (by omega) C hEven)
    (momentEnergy_holder_le L hr C) hup
  rcases hres with h1 | h2
  · exact Or.inl h1
  · right
    have hpow : (C.card : ℝ) ^ (2 * r) = (C.card : ℝ) * (C.card : ℝ) ^ (2 * r - 1) := by
      conv_lhs => rw [show 2 * r = 1 + (2 * r - 1) by omega, pow_add, pow_one]
    rw [hpow] at h2
    have h2' : (C.card : ℝ) * ((C.card : ℝ) ^ (2 * r - 1) * phaseLambda L r) ≤
        (C.card : ℝ) * (((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) / (1 - α)) *
          ∑ D ∈ Supp, phaseKernel L D) := by
      have : ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) * (C.card : ℝ) *
          ∑ D ∈ Supp, phaseKernel L D) / (1 - α) =
          (C.card : ℝ) * (((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) / (1 - α)) *
            ∑ D ∈ Supp, phaseKernel L D) := by ring
      linarith
    exact le_of_mul_le_mul_left h2' hMpos

end BinarySums
end

noncomputable section

namespace BinarySums

open scoped BigOperators
open Finset Real Complex

set_option autoImplicit false
set_option linter.style.longLine false

attribute [local instance] Classical.propDecidable

/-! ## 1D Angle Probability Law and Cosine-Power Identity -/

/-- A finite probability distribution on angles `a : ι → ℝ`. -/
structure AngleLaw where
  ι : Type
  [fintype : Fintype ι]
  w : ι → ℝ
  a : ι → ℝ
  hw_nn : ∀ i, 0 ≤ w i
  hw_sum : ∑ i : ι, w i = 1

attribute [instance] AngleLaw.fintype

/-- The `k`-th cosine moment `c_k(ρ) = ∑ i, ρ.w i * cos (k * ρ.a i)`. -/
def cosMoment (ρ : AngleLaw) (k : ℕ) : ℝ :=
  ∑ i : ρ.ι, ρ.w i * Real.cos ((k : ℝ) * ρ.a i)

lemma cosMoment_zero (ρ : AngleLaw) : cosMoment ρ 0 = 1 := by
  unfold cosMoment
  simp [ρ.hw_sum]

/-- Exact cosine-power expansion for every `r : ℕ`:
`((1 + cos θ) / 2)^r = (1 / 4^r) * (C(2r, r) + 2 * ∑_{k=1}^r C(2r, r - k) * cos (k * θ))`. -/
theorem one_add_cos_div_two_pow (r : ℕ) (θ : ℝ) :
    ((1 + Real.cos θ) / 2) ^ r =
      (1 / (4 : ℝ) ^ r) *
        ((Nat.choose (2 * r) r : ℝ) +
          2 * ∑ k ∈ Finset.Icc 1 r, (Nat.choose (2 * r) (r - k) : ℝ) * Real.cos ((k : ℝ) * θ)) := by
  -- Use `((1 + cos θ) / 2)^r = Re(e^{-i r θ} (1 + e^{i θ})^{2r}) / 4^r`.
  have h1 : (((1 + Real.cos θ) / 2) ^ r : ℝ) =
      (1 / (4 : ℝ) ^ r) *
        (Complex.exp (-(Complex.I * ((r : ℝ) * (θ : ℂ)))) * (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * r)).re := by
    have hbase : ((1 + Real.cos θ) / 2 : ℂ) =
        (1 / 4 : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ 2) := by
      have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) * (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ 2 =
          Complex.exp (-(Complex.I * (θ : ℂ))) + 2 + Complex.exp (Complex.I * (θ : ℂ)) := by
        have hmul : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        linear_combination (Complex.exp (Complex.I * (θ : ℂ)) + 2) * hmul
      rw [hexp]
      have hcos : (Real.cos θ : ℂ) = (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        congr 1; congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hcos]; ring
    have hpow : ((((1 + Real.cos θ) / 2) ^ r : ℝ) : ℂ) =
        (1 / (4 : ℂ) ^ r) *
          (Complex.exp (-(Complex.I * ((r : ℝ) * (θ : ℂ)))) * (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * r)) := by
      push_cast
      rw [← Complex.ofReal_cos, hbase, mul_pow, one_div_pow, mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm 2 r]
      congr 2; congr 1; ring
    have hre := congrArg Complex.re hpow
    have h4 : ((1 / (4 : ℂ) ^ r) : ℂ) = (((1 / (4 : ℝ) ^ r : ℝ) : ℂ)) := by push_cast; rfl
    rw [Complex.ofReal_re, h4, Complex.re_ofReal_mul] at hre
    exact hre
  rw [h1]
  congr 1
  -- Expand `(1 + e^{i θ})^{2r}` by `add_pow`.
  rw [add_comm (1 : ℂ), add_pow]
  rw [Finset.mul_sum, Complex.re_sum]
  have hterm : ∀ j ∈ Finset.range (2 * r + 1),
      (Complex.exp (-(Complex.I * ((r : ℝ) * (θ : ℂ)))) *
        (Complex.exp (Complex.I * (θ : ℂ)) ^ j * 1 ^ (2 * r - j) * (Nat.choose (2 * r) j : ℂ))).re =
      (Nat.choose (2 * r) j : ℝ) * Real.cos (((j : ℤ) - (r : ℤ) : ℝ) * θ) := by
    intro j _
    rw [one_pow, mul_one, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
    have harg : -(Complex.I * ((r : ℝ) * (θ : ℂ))) + (j : ℂ) * (Complex.I * (θ : ℂ)) =
        ((((((j : ℤ) - (r : ℤ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hc : ((Nat.choose (2 * r) j : ℂ)) = (((Nat.choose (2 * r) j : ℝ) : ℂ)) := by push_cast; rfl
    rw [hc, mul_comm _ (((Nat.choose (2 * r) j : ℝ) : ℂ)), Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, sub_zero, add_zero]
  rw [Finset.sum_congr rfl hterm]
  -- Split `range (2r + 1)` into `j < r`, `j = r`, and `j > r`.
  have hsplit : Finset.range (2 * r + 1) =
      Finset.range r ∪ {r} ∪ Finset.Icc (r + 1) (2 * r) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_singleton, sub_self, zero_mul, Real.cos_zero, mul_one]
    have hleft : ∑ j ∈ Finset.range r, (Nat.choose (2 * r) j : ℝ) * Real.cos (((j : ℤ) - (r : ℤ) : ℝ) * θ) =
        ∑ k ∈ Finset.Icc 1 r, (Nat.choose (2 * r) (r - k) : ℝ) * Real.cos ((k : ℝ) * θ) := by
      refine Finset.sum_nbij' (fun j => r - j) (fun k => r - k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range] at hj; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        have hsub : r - (r - j) = j := by omega
        rw [hsub]
        congr 1
        rw [← Real.cos_neg]
        congr 1
        have hcast : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hj.le]
        rw [hcast]; push_cast; ring
    have hright : ∑ j ∈ Finset.Icc (r + 1) (2 * r), (Nat.choose (2 * r) j : ℝ) * Real.cos (((j : ℤ) - (r : ℤ) : ℝ) * θ) =
        ∑ k ∈ Finset.Icc 1 r, (Nat.choose (2 * r) (r - k) : ℝ) * Real.cos ((k : ℝ) * θ) := by
      refine Finset.sum_nbij' (fun j => j - r) (fun k => r + k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hch : Nat.choose (2 * r) j = Nat.choose (2 * r) (r - (j - r)) := by
          rw [← Nat.choose_symm hj.2]
          congr 1; omega
        rw [hch]
        congr 1; congr 1
        have hcast : ((j - r : ℕ) : ℝ) = (j : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
        rw [hcast]; push_cast; rfl
    rw [hleft, hright]; ring
  · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  · rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at ha
    simp only [Finset.mem_Icc] at hb
    omega

/-! ## Walsh Characters and Hamming Spheres on `Word n` -/

/-- Hamming weight of `u : Word n`. -/
def wordWeight {n : ℕ} (u : Word n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => u j = 1).card

/-- Hamming sphere `S(n, t) = {u : Word n | wordWeight u = t}`. -/
def hammingSphere (n t : ℕ) : Finset (Word n) :=
  Finset.univ.filter fun u : Word n => wordWeight u = t

/-- Walsh character `χ_u(ξ) = ∏_j (-1)^{u_j ξ_j}`. -/
def walsh {n : ℕ} (u ξ : Word n) : ℝ :=
  ∏ j : Fin n, if u j = 1 ∧ ξ j = 1 then (-1 : ℝ) else 1

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma walsh_mul {n : ℕ} (u v ξ : Word n) :
    walsh u ξ * walsh v ξ = walsh (wordXor u v) ξ := by
  unfold walsh wordXor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rcases fin2_eq_zero_or_one (u j) with hu | hu <;>
    rcases fin2_eq_zero_or_one (v j) with hv | hv <;>
    rcases fin2_eq_zero_or_one (ξ j) with hξ | hξ <;>
    simp [hu, hv, hξ]

lemma wordXor_comm {n : ℕ} (u v : Word n) : wordXor u v = wordXor v u := by
  funext j; unfold wordXor
  rcases fin2_eq_zero_or_one (u j) with hu | hu <;>
    rcases fin2_eq_zero_or_one (v j) with hv | hv <;>
    simp [hu, hv]

lemma wordXor_eq_zero_iff {n : ℕ} (u v : Word n) :
    wordXor u v = (fun _ => 0) ↔ u = v := by
  constructor
  · intro h; funext j; have hj := congrFun h j; unfold wordXor at hj
    rcases fin2_eq_zero_or_one (u j) with hu | hu <;>
      rcases fin2_eq_zero_or_one (v j) with hv | hv <;> simp_all
  · rintro rfl; funext j; unfold wordXor
    rcases fin2_eq_zero_or_one (u j) with hu | hu <;> simp [hu]

lemma sum_walsh {n : ℕ} (v : Word n) :
    ∑ ξ : Word n, walsh v ξ = if v = (fun _ => 0) then (2 : ℝ) ^ n else 0 := by
  unfold walsh
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Fin 2) => if v j = 1 ∧ b = 1 then (-1 : ℝ) else 1)]
  by_cases hv : v = (fun _ => 0)
  · subst hv
    simp only [↓reduceIte]
    have hpt : ∑ b : Fin 2, (if (0 : Fin 2) = 1 ∧ b = 1 then (-1 : ℝ) else 1) = 2 := by
      rw [Fin.sum_univ_two]; norm_num
    simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ j : Fin n, v j = 1 := by
      by_contra hall; push Not at hall; apply hv; funext j
      rcases fin2_eq_zero_or_one (v j) with h | h
      · exact h
      · exact absurd h (hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Fin.sum_univ_two, hj₀]; norm_num

lemma hammingSphere_card (n t : ℕ) : (hammingSphere n t).card = Nat.choose n t := by
  unfold hammingSphere wordWeight
  have hbij : (Finset.univ.filter fun u : Word n => (Finset.univ.filter fun j : Fin n => u j = 1).card = t).card =
      ((Finset.univ : Finset (Fin n)).powersetCard t).card := by
    refine Finset.card_bij (fun u _ => Finset.univ.filter fun j : Fin n => u j = 1) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      funext j
      have hj : j ∈ (Finset.univ.filter fun j : Fin n => u₁ j = 1) ↔
          j ∈ (Finset.univ.filter fun j : Fin n => u₂ j = 1) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases fin2_eq_zero_or_one (u₁ j) with h1 | h1 <;>
        rcases fin2_eq_zero_or_one (u₂ j) with h2 | h2 <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun j => if j ∈ s then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (Finset.univ.filter fun j : Fin n => (if j ∈ s then (1 : Fin 2) else 0) = 1) = s := by
          ext j; simp
        rw [heq, hs.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma hammingSphere_nonempty {n t : ℕ} (ht : t ≤ n) : (hammingSphere n t).Nonempty := by
  rw [← Finset.card_pos, hammingSphere_card]
  exact Nat.choose_pos ht

/-- Walsh-squared probability distribution `p_S(ξ)` on `Word n` for `S = hammingSphere n t`. -/
def sphereWalshProb (n t : ℕ) (ξ : Word n) : ℝ :=
  (∑ u ∈ hammingSphere n t, walsh u ξ) ^ 2 / ((2 : ℝ) ^ n * ((hammingSphere n t).card : ℝ))

/-- Sphere autocorrelation `m_S(A) = #{(u, v) ∈ S^2 : u ⊕ v = A} / |S|`. -/
def sphereAutoCorr (n t : ℕ) (A : Word n) : ℝ :=
  (((hammingSphere n t ×ˢ hammingSphere n t).filter (fun p => wordXor p.1 p.2 = A)).card : ℝ) /
    ((hammingSphere n t).card : ℝ)

lemma sphereWalshProb_nonneg (n t : ℕ) (ξ : Word n) : 0 ≤ sphereWalshProb n t ξ := by
  unfold sphereWalshProb; positivity

lemma sphereAutoCorr_nonneg (n t : ℕ) (A : Word n) : 0 ≤ sphereAutoCorr n t A := by
  unfold sphereAutoCorr; positivity

/-- Walsh transform identity: `∑_ξ p_S(ξ) * χ_A(ξ) = m_S(A)`. -/
lemma sum_sphereWalshProb_walsh {n t : ℕ} (ht : t ≤ n) (A : Word n) :
    ∑ ξ : Word n, sphereWalshProb n t ξ * walsh A ξ = sphereAutoCorr n t A := by
  have hcard_pos : (0 : ℝ) < ((hammingSphere n t).card : ℝ) := by
    rw [hammingSphere_card]; exact_mod_cast Nat.choose_pos ht
  unfold sphereWalshProb sphereAutoCorr
  have h1 : ∑ ξ : Word n, (∑ u ∈ hammingSphere n t, walsh u ξ) ^ 2 /
      ((2 : ℝ) ^ n * ((hammingSphere n t).card : ℝ)) * walsh A ξ =
      (1 / ((2 : ℝ) ^ n * ((hammingSphere n t).card : ℝ))) *
        ∑ p ∈ hammingSphere n t ×ˢ hammingSphere n t, ∑ ξ : Word n, walsh (wordXor (wordXor p.1 p.2) A) ξ := by
    have hsq : ∀ ξ : Word n, (∑ u ∈ hammingSphere n t, walsh u ξ) ^ 2 * walsh A ξ =
        ∑ p ∈ hammingSphere n t ×ˢ hammingSphere n t, walsh (wordXor (wordXor p.1 p.2) A) ξ := by
      intro ξ
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [walsh_mul, walsh_mul]
    calc ∑ ξ : Word n, (∑ u ∈ hammingSphere n t, walsh u ξ) ^ 2 /
            ((2 : ℝ) ^ n * ((hammingSphere n t).card : ℝ)) * walsh A ξ
        = (1 / ((2 : ℝ) ^ n * ((hammingSphere n t).card : ℝ))) *
            ∑ ξ : Word n, (∑ u ∈ hammingSphere n t, walsh u ξ) ^ 2 * walsh A ξ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ξ _ => by ring)
      _ = (1 / ((2 : ℝ) ^ n * ((hammingSphere n t).card : ℝ))) *
            ∑ ξ : Word n, ∑ p ∈ hammingSphere n t ×ˢ hammingSphere n t,
              walsh (wordXor (wordXor p.1 p.2) A) ξ := by
          simp_rw [hsq]
      _ = _ := by rw [Finset.sum_comm]
  rw [h1]
  simp_rw [sum_walsh, wordXor_eq_zero_iff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne, hcard_pos.ne']

lemma sum_sphereWalshProb {n t : ℕ} (ht : t ≤ n) :
    ∑ ξ : Word n, sphereWalshProb n t ξ = 1 := by
  have h := sum_sphereWalshProb_walsh ht (fun _ => 0)
  have hw0 : ∀ ξ : Word n, walsh (fun _ => 0) ξ = 1 := by
    intro ξ; unfold walsh; simp
  simp_rw [hw0, mul_one] at h
  rw [h]
  unfold sphereAutoCorr
  have hfilt : ((hammingSphere n t ×ˢ hammingSphere n t).filter
      (fun p => wordXor p.1 p.2 = fun _ => 0)).card = (hammingSphere n t).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ h1
      have e1 := (wordXor_eq_zero_iff p₁.1 p₁.2).mp (Finset.mem_filter.mp hp₁).2
      have e2 := (wordXor_eq_zero_iff p₂.1 p₂.2).mp (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h1 (by rw [← e1, ← e2, h1])
    · intro u hu
      exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩,
        (wordXor_eq_zero_iff u u).mpr rfl⟩, rfl⟩
  rw [hfilt]
  have hcard_pos : (0 : ℝ) < ((hammingSphere n t).card : ℝ) := by
    rw [hammingSphere_card]; exact_mod_cast Nat.choose_pos ht
  exact div_self hcard_pos.ne'

/-- Exact sphere distance-enumerator identity:
`∑ A : Word n, x^(wordWeight A) * m_S(A) = ∑_{i=0}^{min(t, n-t)} C(t, i) C(n - t, i) (x^2)^i`. -/
theorem sum_sphereAutoCorr_pow {n t : ℕ} (ht : t ≤ n) (x : ℝ) :
    ∑ A : Word n, x ^ (wordWeight A) * sphereAutoCorr n t A =
      ∑ i ∈ Finset.range (min t (n - t) + 1),
        (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * (x ^ 2) ^ i := by
  have hcard_pos : (0 : ℝ) < ((hammingSphere n t).card : ℝ) := by
    rw [hammingSphere_card]; exact_mod_cast Nat.choose_pos ht
  -- Rewrite LHS as `(1 / |S|) * ∑ u ∈ S, ∑ v ∈ S, x^(wordWeight (u ⊕ v))`.
  have hlhs : ∑ A : Word n, x ^ (wordWeight A) * sphereAutoCorr n t A =
      (1 / ((hammingSphere n t).card : ℝ)) *
        ∑ u ∈ hammingSphere n t, ∑ v ∈ hammingSphere n t, x ^ (wordWeight (wordXor u v)) := by
    unfold sphereAutoCorr
    have h1 : ∑ A : Word n, x ^ (wordWeight A) *
        (((hammingSphere n t ×ˢ hammingSphere n t).filter (fun p => wordXor p.1 p.2 = A)).card : ℝ) =
        ∑ p ∈ hammingSphere n t ×ˢ hammingSphere n t, x ^ (wordWeight (wordXor p.1 p.2)) := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Word n)))
        (g := fun p : Word n × Word n => wordXor p.1 p.2) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ A : Word n, x ^ (wordWeight A) *
            ((((hammingSphere n t ×ˢ hammingSphere n t).filter (fun p => wordXor p.1 p.2 = A)).card : ℝ) /
              ((hammingSphere n t).card : ℝ))
        = (1 / ((hammingSphere n t).card : ℝ)) *
            ∑ A : Word n, x ^ (wordWeight A) *
              (((hammingSphere n t ×ˢ hammingSphere n t).filter (fun p => wordXor p.1 p.2 = A)).card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun A _ => by ring)
      _ = (1 / ((hammingSphere n t).card : ℝ)) *
            ∑ p ∈ hammingSphere n t ×ˢ hammingSphere n t, x ^ (wordWeight (wordXor p.1 p.2)) := by
          rw [h1]
      _ = _ := by rw [Finset.sum_product]
  rw [hlhs]
  -- For every fixed `u ∈ S(n, t)`, the inner sum over `v ∈ S(n, t)` equals the RHS!
  have hinner : ∀ u ∈ hammingSphere n t,
      ∑ v ∈ hammingSphere n t, x ^ (wordWeight (wordXor u v)) =
        ∑ i ∈ Finset.range (min t (n - t) + 1),
          (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * (x ^ 2) ^ i := by
    intro u hu
    have hu_wt : wordWeight u = t := (Finset.mem_filter.mp hu).2
    let U1 : Finset (Fin n) := Finset.univ.filter fun j => u j = 1
    let U0 : Finset (Fin n) := Finset.univ.filter fun j => u j = 0
    have hU1_card : U1.card = t := hu_wt
    have hU0_card : U0.card = n - t := by
      have hdisj : Disjoint U1 U0 := Finset.disjoint_filter.mpr (fun j _ h1 h0 => by rw [h1] at h0; cases h0)
      have hunion : U1 ∪ U0 = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U1, U0]
        rcases fin2_eq_zero_or_one (u j) with h | h <;> simp [h]
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hU1_card] at hadd
      omega
    -- Partition `v ∈ S(n, t)` by `i = #(j ∈ U1 : v j = 0)`.
    let flip1 : Word n → ℕ := fun v => (U1.filter fun j => v j = 0).card
    have hflip_eq : ∀ v ∈ hammingSphere n t,
        (U0.filter fun j => v j = 1).card = flip1 v ∧
        wordWeight (wordXor u v) = 2 * flip1 v ∧
        flip1 v < min t (n - t) + 1 := by
      intro v hv
      have hv_wt : wordWeight v = t := (Finset.mem_filter.mp hv).2
      have hU1_split : (U1.filter fun j => v j = 1).card + (U1.filter fun j => v j = 0).card = t := by
        have hdisj : Disjoint (U1.filter fun j => v j = 1) (U1.filter fun j => v j = 0) :=
          Finset.disjoint_filter.mpr (fun j _ h1 h0 => by rw [h1] at h0; cases h0)
        have hunion : (U1.filter fun j => v j = 1) ∪ (U1.filter fun j => v j = 0) = U1 := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases fin2_eq_zero_or_one (v j) with hvj | hvj <;> simp [h, hvj]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hU1_card]
      have hV1_split : (U1.filter fun j => v j = 1).card + (U0.filter fun j => v j = 1).card = t := by
        have hdisj : Disjoint (U1.filter fun j => v j = 1) (U0.filter fun j => v j = 1) := by
          rw [Finset.disjoint_iff_ne]
          intro a ha b hb hab; subst hab
          simp only [Finset.mem_filter, U1, U0] at ha hb
          rw [ha.1.2] at hb; exact absurd hb.1.2 (by decide)
        have hunion : (U1.filter fun j => v j = 1) ∪ (U0.filter fun j => v j = 1) =
            Finset.univ.filter fun j => v j = 1 := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U1, U0]
          rcases fin2_eq_zero_or_one (u j) with huj | huj <;> simp [huj]
        rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hv_wt
      have heq01 : (U0.filter fun j => v j = 1).card = flip1 v := by dsimp [flip1]; omega
      have hxor_wt : wordWeight (wordXor u v) = 2 * flip1 v := by
        unfold wordWeight
        have hunion : (Finset.univ.filter fun j => wordXor u v j = 1) =
            (U1.filter fun j => v j = 0) ∪ (U0.filter fun j => v j = 1) := by
          ext j
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, U0, Finset.mem_filter, wordXor]
          rcases fin2_eq_zero_or_one (u j) with huj | huj <;>
            rcases fin2_eq_zero_or_one (v j) with hvj | hvj <;>
            simp [huj, hvj]
        have hdisj : Disjoint (U1.filter fun j => v j = 0) (U0.filter fun j => v j = 1) := by
          rw [Finset.disjoint_iff_ne]; intro a ha b hb hab; subst hab
          simp only [Finset.mem_filter, U1, U0] at ha hb
          rw [ha.1.2] at hb; exact absurd hb.1.2 (by decide)
        rw [hunion, Finset.card_union_of_disjoint hdisj, heq01]; dsimp [flip1]; omega
      have hle1 : flip1 v ≤ t := by
        calc flip1 v ≤ U1.card := Finset.card_filter_le _ _
          _ = t := hU1_card
      have hle2 : flip1 v ≤ n - t := by
        rw [← heq01]
        calc (U0.filter fun j => v j = 1).card ≤ U0.card := Finset.card_filter_le _ _
          _ = n - t := hU0_card
      exact ⟨heq01, hxor_wt, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (min t (n - t) + 1)) (g := flip1)
      (fun v hv => Finset.mem_range.mpr (hflip_eq v hv).2.2)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_le : i ≤ t ∧ i ≤ n - t := by
      have := Finset.mem_range.mp hi; omega
    have hconst : ∑ v ∈ (hammingSphere n t).filter (fun v => flip1 v = i), x ^ (wordWeight (wordXor u v)) =
        (((hammingSphere n t).filter (fun v => flip1 v = i)).card : ℝ) * (x ^ 2) ^ i := by
      rw [Finset.sum_congr rfl (fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        rw [(hflip_eq v hv'.1).2.1, hv'.2, pow_mul])]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    -- Count `v ∈ S(n, t)` with `flip1 v = i`: bijection with `powersetCard i U1 × powersetCard i U0`.
    have hcard_eq : ((hammingSphere n t).filter (fun v => flip1 v = i)).card =
        Nat.choose t i * Nat.choose (n - t) i := by
      have hbij : ((hammingSphere n t).filter (fun v => flip1 v = i)).card =
          (U1.powersetCard i ×ˢ U0.powersetCard i).card := by
        refine Finset.card_bij (fun v _ => (U1.filter fun j => v j = 0, U0.filter fun j => v j = 1))
          ?_ ?_ ?_
        · intro v hv
          have hv' := Finset.mem_filter.mp hv
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          exact ⟨⟨Finset.filter_subset _ _, hv'.2⟩, ⟨Finset.filter_subset _ _, by rw [(hflip_eq v hv'.1).1, hv'.2]⟩⟩
        · intro v₁ _ v₂ _ h
          have h1 := congrArg Prod.fst h; dsimp at h1
          have h2 := congrArg Prod.snd h; dsimp at h2
          funext j
          rcases fin2_eq_zero_or_one (u j) with huj | huj
          · have hj : j ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩
            have hiff : j ∈ U0.filter (fun j => v₁ j = 1) ↔ j ∈ U0.filter (fun j => v₂ j = 1) := by rw [h2]
            simp only [Finset.mem_filter, hj, true_and] at hiff
            rcases fin2_eq_zero_or_one (v₁ j) with hv1 | hv1 <;>
              rcases fin2_eq_zero_or_one (v₂ j) with hv2 | hv2 <;> simp_all
          · have hj : j ∈ U1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩
            have hiff : j ∈ U1.filter (fun j => v₁ j = 0) ↔ j ∈ U1.filter (fun j => v₂ j = 0) := by rw [h1]
            simp only [Finset.mem_filter, hj, true_and] at hiff
            rcases fin2_eq_zero_or_one (v₁ j) with hv1 | hv1 <;>
              rcases fin2_eq_zero_or_one (v₂ j) with hv2 | hv2 <;> simp_all
        · intro ⟨s1, s0⟩ hs
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hs
          let v : Word n := fun j => if j ∈ s1 then 0 else if j ∈ s0 then 1 else u j
          have hs1_eq : U1.filter (fun j => v j = 0) = s1 := by
            ext j; simp only [Finset.mem_filter, v, U1, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hu1, hv0⟩
              by_cases h1 : j ∈ s1
              · exact h1
              · simp only [h1, ↓reduceIte] at hv0
                by_cases h0 : j ∈ s0
                · simp only [h0, ↓reduceIte] at hv0; cases hv0
                · simp only [h0, ↓reduceIte, hu1] at hv0; cases hv0
            · intro h1
              have hu1 := (Finset.mem_filter.mp (hs.1.1 h1)).2
              exact ⟨hu1, by simp only [h1, ↓reduceIte]⟩
          have hs0_eq : U0.filter (fun j => v j = 1) = s0 := by
            ext j; simp only [Finset.mem_filter, v, U0, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hu0, hv1⟩
              by_cases h1 : j ∈ s1
              · have hu1 := (Finset.mem_filter.mp (hs.1.1 h1)).2
                rw [hu0] at hu1; cases hu1
              · simp only [h1, ↓reduceIte] at hv1
                by_cases h0 : j ∈ s0
                · exact h0
                · simp only [h0, ↓reduceIte, hu0] at hv1; cases hv1
            · intro h0
              have hu0 := (Finset.mem_filter.mp (hs.2.1 h0)).2
              have h1 : j ∉ s1 := fun h1 => by
                have hu1 := (Finset.mem_filter.mp (hs.1.1 h1)).2
                rw [hu0] at hu1; cases hu1
              exact ⟨hu0, by simp only [h1, h0, ↓reduceIte]⟩
          have hv_mem : v ∈ hammingSphere n t := by
            rw [hammingSphere, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            unfold wordWeight
            have hset : (Finset.univ.filter fun j => v j = 1) = (U1 \ s1) ∪ s0 := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_sdiff, U1, v]
              by_cases h1 : j ∈ s1
              · have hu1 := (Finset.mem_filter.mp (hs.1.1 h1)).2
                have h0 : j ∉ s0 := fun h0 => by
                  have hu0 := (Finset.mem_filter.mp (hs.2.1 h0)).2
                  rw [hu1] at hu0; cases hu0
                simp [h1, h0]
              · by_cases h0 : j ∈ s0
                · simp [h1, h0]
                · simp [h1, h0]
            have hdisj : Disjoint (U1 \ s1) s0 := by
              rw [Finset.disjoint_iff_ne]; intro a ha b hb hab; subst hab
              have hu1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
              have hu0 := (Finset.mem_filter.mp (hs.2.1 hb)).2
              rw [hu1] at hu0; cases hu0
            rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hs.1.1,
              hU1_card, hs.1.2, hs.2.2]
            omega
          refine ⟨v, Finset.mem_filter.mpr ⟨hv_mem, by dsimp [flip1]; rw [hs1_eq, hs.1.2]⟩, ?_⟩
          exact Prod.ext hs1_eq hs0_eq
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        hU1_card, hU0_card]
    rw [hcard_eq]; push_cast; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

/-! ## Coupled Sphere-Block Phase Law -/

/-- Coupled sphere-block phase law `μ(n, t, ρ)` on `Fin n → ℝ`. -/
def spherePhaseLaw (n t : ℕ) (ht : t ≤ n) (ρ : AngleLaw) : PhaseLaw n where
  Ω := Word n × (Fin n → ρ.ι) × Word n
  w := fun ω => sphereWalshProb n t ω.1 * (∏ j : Fin n, ρ.w (ω.2.1 j)) * (1 / (2 : ℝ) ^ n)
  θ := fun ω j =>
    (if ω.2.2 j = 1 then (-1 : ℝ) else 1) *
      (if ω.1 j = 1 then Real.pi - ρ.a (ω.2.1 j) else ρ.a (ω.2.1 j))
  hw_nonneg := fun ω => by
    have h1 := sphereWalshProb_nonneg n t ω.1
    have h2 : 0 ≤ ∏ j : Fin n, ρ.w (ω.2.1 j) := Finset.prod_nonneg (fun j _ => ρ.hw_nn _)
    positivity
  hw_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner1 : ∀ (ξ : Word n) (iv : Fin n → ρ.ι),
        ∑ σ : Word n, sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) * (1 / (2 : ℝ) ^ n) =
          sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) := by
      intro ξ iv
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2ne]
    simp_rw [hinner1, ← Finset.mul_sum]
    have hprod : ∑ iv : Fin n → ρ.ι, ∏ j : Fin n, ρ.w (iv j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ρ.ι) => ρ.w i)]
      simp [ρ.hw_sum]
    simp_rw [hprod, mul_one]
    exact sum_sphereWalshProb ht

/-- Helper: sign-averaged complex exponential equals cosine. -/
lemma avg_sign_exp (x : ℝ) :
    (1 / 2 : ℝ) * (Complex.exp (Complex.I * x) + Complex.exp (Complex.I * (-x))).re = Real.cos x := by
  rw [Complex.add_re]
  have h1 : (Complex.exp (Complex.I * x)).re = Real.cos x := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
  have h2 : (Complex.exp (Complex.I * (-x))).re = Real.cos x := by
    rw [show Complex.I * (-x : ℂ) = (((-x : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]
  rw [h1, h2]; ring

/-- Closed-form kernel of `spherePhaseLaw n t ht ρ` for ANY `D : Fin n → ℤ`. -/
theorem phaseKernel_spherePhaseLaw {n t : ℕ} (ht : t ≤ n) (ρ : AngleLaw) (D : Fin n → ℤ) :
    phaseKernel (spherePhaseLaw n t ht ρ) D =
      (∏ j : Fin n, cosMoment ρ (D j).natAbs) *
        sphereAutoCorr n t (fun j => if Odd (D j) then 1 else 0) := by
  unfold phaseKernel spherePhaseLaw
  dsimp only
  -- Factor the sum over `σ`, then over `iv`, then over `ξ`.
  rw [Fintype.sum_prod_type]
  have hinner : ∀ ξ : Word n,
      ∑ p : (Fin n → ρ.ι) × Word n,
        sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (p.1 j)) * (1 / (2 : ℝ) ^ n) *
          (Complex.exp (Complex.I * ∑ j : Fin n,
            (((if p.2 j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (p.1 j) else ρ.a (p.1 j)) : ℝ) : ℂ) * (D j : ℂ))).re =
      sphereWalshProb n t ξ * (∏ j : Fin n, cosMoment ρ (D j).natAbs) *
        walsh (fun j => if Odd (D j) then 1 else 0) ξ := by
    intro ξ
    rw [Fintype.sum_prod_type]
    -- First sum over `σ : Word n` inside `Re(...)`!
    have hsum_σ : ∀ iv : Fin n → ρ.ι,
        ∑ σ : Word n, (1 / (2 : ℝ) ^ n) *
          (Complex.exp (Complex.I * ∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).re =
        ∏ j : Fin n, Real.cos ((if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) * (D j : ℝ)) := by
      intro iv
      let α : Fin n → ℝ := fun j => (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) * (D j : ℝ)
      have h1 : ∑ σ : Word n,
          Complex.exp (Complex.I * ∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ)) =
          (2 : ℂ) ^ n * ∏ j : Fin n, (Real.cos (α j) : ℂ) := by
        have hexp : ∀ σ : Word n,
            Complex.exp (Complex.I * ∑ j : Fin n,
              (((if σ j = 1 then (-1 : ℝ) else 1) *
                (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ)) =
            ∏ j : Fin n, Complex.exp (Complex.I * ((if σ j = 1 then (-1 : ℝ) else 1) * (α j : ℝ) : ℝ)) := by
          intro σ
          rw [Finset.mul_sum, Complex.exp_sum]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          congr 1; dsimp [α]; push_cast; ring
        simp_rw [hexp]
        rw [← Fintype.prod_sum (fun (j : Fin n) (b : Fin 2) =>
          Complex.exp (Complex.I * ((if b = 1 then (-1 : ℝ) else 1) * (α j : ℝ) : ℝ)))]
        have hfac : ∀ j : Fin n,
            ∑ b : Fin 2, Complex.exp (Complex.I * ((if b = 1 then (-1 : ℝ) else 1) * (α j : ℝ) : ℝ)) =
              2 * (Real.cos (α j) : ℂ) := by
          intro j
          rw [Fin.sum_univ_two]
          simp only [Fin.isValue, Fin.zero_ne_one, ↓reduceIte, one_mul, neg_mul, Complex.ofReal_neg]
          rw [Complex.ofReal_cos, Complex.cos]
          have h1 : Complex.I * (α j : ℂ) = (α j : ℂ) * Complex.I := mul_comm _ _
          have h2 : Complex.I * -(α j : ℂ) = -(α j : ℂ) * Complex.I := by ring
          rw [h1, h2]; ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum] at hre
      have hrhs_re : ((2 : ℂ) ^ n * ∏ j : Fin n, (Real.cos (α j) : ℂ)).re =
          (2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (α j) := by
        have hcast : ((2 : ℂ) ^ n * ∏ j : Fin n, (Real.cos (α j) : ℂ)) =
            ((((2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (α j) : ℝ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      rw [hrhs_re] at hre
      rw [← Finset.mul_sum, hre]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2ne]; rfl
    -- Substitute `hsum_σ` and factor over `iv : Fin n → ρ.ι`.
    have hstep : ∑ iv : Fin n → ρ.ι, ∑ σ : Word n,
        sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) * (1 / (2 : ℝ) ^ n) *
          (Complex.exp (Complex.I * ∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).re =
        sphereWalshProb n t ξ * ∑ iv : Fin n → ρ.ι,
          ∏ j : Fin n, (ρ.w (iv j) * Real.cos ((if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) * (D j : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun iv _ => ?_)
      have hrearr : ∑ σ : Word n,
          sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) * (1 / (2 : ℝ) ^ n) *
            (Complex.exp (Complex.I * ∑ j : Fin n,
              (((if σ j = 1 then (-1 : ℝ) else 1) *
                (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).re =
          sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) *
            ∑ σ : Word n, (1 / (2 : ℝ) ^ n) *
              (Complex.exp (Complex.I * ∑ j : Fin n,
                (((if σ j = 1 then (-1 : ℝ) else 1) *
                  (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun σ _ => by ring)
      rw [hrearr, hsum_σ iv, mul_assoc, ← Finset.prod_mul_distrib]
    rw [hstep]
    rw [← Fintype.prod_sum (fun (j : Fin n) (i : ρ.ι) =>
      ρ.w i * Real.cos ((if ξ j = 1 then Real.pi - ρ.a i else ρ.a i) * (D j : ℝ)))]
    -- Simplify `cos((π - a) * d) = (-1)^d * cos(|d| * a)`.
    have hcos_coord : ∀ (j : Fin n),
        ∑ i : ρ.ι, ρ.w i * Real.cos ((if ξ j = 1 then Real.pi - ρ.a i else ρ.a i) * (D j : ℝ)) =
          cosMoment ρ (D j).natAbs * (if (if Odd (D j) then (1 : Fin 2) else 0) = 1 ∧ ξ j = 1 then (-1 : ℝ) else 1) := by
      intro j
      unfold cosMoment
      have habs : ∀ a : ℝ, Real.cos (a * (D j : ℝ)) = Real.cos (((D j).natAbs : ℝ) * a) := by
        intro a
        rcases Int.natAbs_eq (D j) with h | h
        · have h' : (D j : ℝ) = ((D j).natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact congrArg (Int.cast (R := ℝ)) h
          rw [h', mul_comm]
        · have h' : (D j : ℝ) = -((D j).natAbs : ℝ) := by
            rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (Int.cast (R := ℝ)) h
          rw [h', mul_neg, Real.cos_neg, mul_comm]
      by_cases hξ : ξ j = 1
      · simp only [hξ, ↓reduceIte]
        have hpi : ∀ a : ℝ, Real.cos ((Real.pi - a) * (D j : ℝ)) =
            (if Odd (D j) then (-1 : ℝ) else 1) * Real.cos (((D j).natAbs : ℝ) * a) := by
          intro a
          have hsub : (Real.pi - a) * (D j : ℝ) = (D j : ℝ) * Real.pi - a * (D j : ℝ) := by ring
          rw [hsub, Real.cos_sub, Real.sin_int_mul_pi, zero_mul, add_zero, Real.cos_int_mul_pi,
            habs a]
          rcases Int.even_or_odd (D j) with he | ho
          · simp only [Int.not_odd_iff_even.mpr he, ↓reduceIte, he.neg_one_zpow]
          · simp only [ho, ↓reduceIte, ho.neg_one_zpow]
        simp_rw [hpi]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs with h1 h2 <;> simp_all
      · simp only [hξ, ↓reduceIte, and_false, mul_one]
        simp_rw [habs]
    simp_rw [hcos_coord, Finset.prod_mul_distrib]
    unfold walsh; ring
  simp_rw [hinner]
  have hpull : ∑ ξ : Word n, sphereWalshProb n t ξ * (∏ j : Fin n, cosMoment ρ (D j).natAbs) *
      walsh (fun j => if Odd (D j) then 1 else 0) ξ =
      (∏ j : Fin n, cosMoment ρ (D j).natAbs) *
        ∑ ξ : Word n, sphereWalshProb n t ξ * walsh (fun j => if Odd (D j) then 1 else 0) ξ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ξ _ => by ring)
  rw [hpull, sum_sphereWalshProb_walsh ht]

/-- `phaseKernel` of `spherePhaseLaw` is always coordinate-even! -/
lemma kernelEven_spherePhaseLaw {n t : ℕ} (ht : t ≤ n) (ρ : AngleLaw) :
    KernelEven (phaseKernel (spherePhaseLaw n t ht ρ)) := by
  intro D s
  rw [phaseKernel_spherePhaseLaw, phaseKernel_spherePhaseLaw]
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs <;> simp [Int.natAbs_neg]
  · congr 1; funext j
    have hodd : ∀ z : ℤ, Odd (-z) ↔ Odd z := fun z =>
      ⟨fun ⟨k, hk⟩ => ⟨-k - 1, by linarith⟩, fun ⟨k, hk⟩ => ⟨-k - 1, by linarith⟩⟩
    by_cases h : s j = 1
    · simp only [h, ↓reduceIte, hodd]
    · simp only [h, ↓reduceIte]

/-- When `cosMoment ρ k ≥ 0` for all `k` (or for all `k` attained), `phaseKernel ≥ 0`. -/
lemma phaseKernel_spherePhaseLaw_nonneg {n t : ℕ} (ht : t ≤ n) (ρ : AngleLaw)
    (hc_nn : ∀ k : ℕ, 0 ≤ cosMoment ρ k) (D : Fin n → ℤ) :
    0 ≤ phaseKernel (spherePhaseLaw n t ht ρ) D := by
  rw [phaseKernel_spherePhaseLaw]
  exact mul_nonneg (Finset.prod_nonneg (fun j _ => hc_nn _)) (sphereAutoCorr_nonneg n t _)

/-- When `c_1 ≥ 0` and `c_2 = ... = c_r = 0`, `phaseKernel` is nonnegative on `[-r, r]^n` and
vanishes outside `{-1, 0, 1}^n`. -/
lemma phaseKernel_spherePhaseLaw_restricted {n t r : ℕ} (ht : t ≤ n) (ρ : AngleLaw)
    (hc1 : 0 ≤ cosMoment ρ 1) (hcz : ∀ k, 2 ≤ k → k ≤ r → cosMoment ρ k = 0)
    (D : Fin n → ℤ) (hDr : ∀ j, |D j| ≤ (r : ℤ)) :
    0 ≤ phaseKernel (spherePhaseLaw n t ht ρ) D ∧
    ((∃ j, 2 ≤ (D j).natAbs) → phaseKernel (spherePhaseLaw n t ht ρ) D = 0) := by
  rw [phaseKernel_spherePhaseLaw]
  by_cases h2 : ∃ j, 2 ≤ (D j).natAbs
  · obtain ⟨j₀, hj₀⟩ := h2
    have hle : (D j₀).natAbs ≤ r :=
      Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hDr j₀)
    have hzero : ∏ j : Fin n, cosMoment ρ (D j).natAbs = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (hcz _ hj₀ hle)
    rw [hzero, zero_mul]
    exact ⟨le_rfl, fun _ => rfl⟩
  · push Not at h2
    have hprod_nn : 0 ≤ ∏ j : Fin n, cosMoment ρ (D j).natAbs := by
      refine Finset.prod_nonneg (fun j _ => ?_)
      have hj := h2 j
      interval_cases (D j).natAbs
      · rw [cosMoment_zero]; norm_num
      · exact hc1
    exact ⟨mul_nonneg hprod_nn (sphereAutoCorr_nonneg n t _), fun h => absurd h (by push Not; exact h2)⟩

/-- Closed-form `phaseLambda` of `spherePhaseLaw n t ht ρ` when `c_2 = ... = c_r = 0`. -/
theorem phaseLambda_spherePhaseLaw {n t r : ℕ} (hr : 1 ≤ r) (ht : t ≤ n) (ρ : AngleLaw)
    (hcz : ∀ k, 2 ≤ k → k ≤ r → cosMoment ρ k = 0) :
    phaseLambda (spherePhaseLaw n t ht ρ) r =
      ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ n *
        ∑ i ∈ Finset.range (min t (n - t) + 1),
          (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) *
            (((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) ^ 2) ^ i := by
  unfold phaseLambda spherePhaseLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  -- For fixed `ξ`, average over `(iv, σ)` coordinate-by-coordinate.
  have hinner : ∀ ξ : Word n,
      ∑ p : (Fin n → ρ.ι) × Word n,
        sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (p.1 j)) * (1 / (2 : ℝ) ^ n) *
          ∏ j : Fin n, ((1 + Real.cos ((if p.2 j = 1 then (-1 : ℝ) else 1) *
            (if ξ j = 1 then Real.pi - ρ.a (p.1 j) else ρ.a (p.1 j)))) / 2) ^ r =
      sphereWalshProb n t ξ * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ n *
        ∏ j : Fin n, (1 + ((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) *
          (if ξ j = 1 then (-1 : ℝ) else 1)) := by
    intro ξ
    -- Note `cos(-x) = cos(x)`, so the `σ` factor is constant and sums to `1`!
    rw [Fintype.sum_prod_type]
    have hcos_σ : ∀ (iv : Fin n → ρ.ι) (σ : Word n) (j : Fin n),
        Real.cos ((if σ j = 1 then (-1 : ℝ) else 1) *
          (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j))) =
        Real.cos (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) := by
      intro iv σ j; split_ifs <;> simp [Real.cos_neg]
    simp_rw [hcos_σ]
    have hsum_σ : ∀ iv : Fin n → ρ.ι,
        ∑ _σ : Word n, sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) * (1 / (2 : ℝ) ^ n) *
          ∏ j : Fin n, ((1 + Real.cos (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j))) / 2) ^ r =
        sphereWalshProb n t ξ * ∏ j : Fin n,
          (ρ.w (iv j) * ((1 + Real.cos (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j))) / 2) ^ r) := by
      intro iv
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.prod_mul_distrib]
      push_cast
      have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2ne]
    simp_rw [hsum_σ, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (j : Fin n) (i : ρ.ι) =>
      ρ.w i * ((1 + Real.cos (if ξ j = 1 then Real.pi - ρ.a i else ρ.a i)) / 2) ^ r)]
    have hcoord : ∀ j : Fin n,
        ∑ i : ρ.ι, ρ.w i * ((1 + Real.cos (if ξ j = 1 then Real.pi - ρ.a i else ρ.a i)) / 2) ^ r =
          ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) *
            (1 + ((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) * (if ξ j = 1 then (-1 : ℝ) else 1)) := by
      intro j
      simp_rw [one_add_cos_div_two_pow r]
      have hsum_k : ∀ (k : ℕ), k ∈ Finset.Icc 1 r →
          ∑ i : ρ.ι, ρ.w i * Real.cos ((k : ℝ) * (if ξ j = 1 then Real.pi - ρ.a i else ρ.a i)) =
            (if ξ j = 1 then (-1 : ℝ) ^ k else 1) * cosMoment ρ k := by
        intro k _
        unfold cosMoment
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hξ : ξ j = 1
        · simp only [hξ, ↓reduceIte]
          have hsub : (k : ℝ) * (Real.pi - ρ.a i) = (k : ℝ) * Real.pi - (k : ℝ) * ρ.a i := by ring
          rw [hsub, Real.cos_sub, Real.sin_nat_mul_pi, zero_mul, add_zero, Real.cos_nat_mul_pi]
          ring
        · simp only [hξ, ↓reduceIte, one_mul]
      -- Pull constants out of `∑ i : ρ.ι`.
      have hrearr : ∑ i : ρ.ι, ρ.w i * ((1 / (4 : ℝ) ^ r) *
          ((Nat.choose (2 * r) r : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 r,
            (Nat.choose (2 * r) (r - k) : ℝ) * Real.cos ((k : ℝ) * (if ξ j = 1 then Real.pi - ρ.a i else ρ.a i)))) =
          (1 / (4 : ℝ) ^ r) * ((Nat.choose (2 * r) r : ℝ) * (∑ i : ρ.ι, ρ.w i) +
            2 * ∑ k ∈ Finset.Icc 1 r, (Nat.choose (2 * r) (r - k) : ℝ) *
              ∑ i : ρ.ι, ρ.w i * Real.cos ((k : ℝ) * (if ξ j = 1 then Real.pi - ρ.a i else ρ.a i))) := by
        simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hrearr, ρ.hw_sum, mul_one]
      have honly1 : ∑ k ∈ Finset.Icc 1 r, (Nat.choose (2 * r) (r - k) : ℝ) *
          ∑ i : ρ.ι, ρ.w i * Real.cos ((k : ℝ) * (if ξ j = 1 then Real.pi - ρ.a i else ρ.a i)) =
          (Nat.choose (2 * r) (r - 1) : ℝ) * ((if ξ j = 1 then (-1 : ℝ) else 1) * cosMoment ρ 1) := by
        rw [Finset.sum_eq_single 1]
        · rw [hsum_k 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩), pow_one]
        · intro k hk hne
          rw [hsum_k k hk, hcz k (by have := (Finset.mem_Icc.mp hk).1; omega) (Finset.mem_Icc.mp hk).2,
            mul_zero, mul_zero]
        · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩) h1
      rw [honly1]
      -- Use `C(2r, r - 1) * (r + 1) = C(2r, r) * r`.
      have hch_rel : (Nat.choose (2 * r) (r - 1) : ℝ) * ((r : ℝ) + 1) =
          (Nat.choose (2 * r) r : ℝ) * (r : ℝ) := by
        have hnat : Nat.choose (2 * r) (r - 1) * (r + 1) = Nat.choose (2 * r) r * r := by
          have h := Nat.choose_succ_right_eq (2 * r) (r - 1)
          have h1 : r - 1 + 1 = r := by omega
          have h2 : 2 * r - (r - 1) = r + 1 := by omega
          rw [h1, h2] at h; exact h.symm
        exact_mod_cast hnat
      have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
      have hch_div : (Nat.choose (2 * r) (r - 1) : ℝ) =
          (Nat.choose (2 * r) r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) := by
        rw [mul_div_assoc', eq_div_iff hr1_ne]; exact hch_rel
      rw [hch_div]; ring
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hinner]
  -- Expand `∏_j (1 + x * (-1)^{ξ_j}) = ∑_{A : Word n} x^{|A|} χ_A(ξ)`.
  set x : ℝ := (2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1
  have hexp_prod : ∀ ξ : Word n,
      ∏ j : Fin n, (1 + x * (if ξ j = 1 then (-1 : ℝ) else 1)) =
        ∑ A : Word n, x ^ (wordWeight A) * walsh A ξ := by
    intro ξ
    have hpt : ∀ j : Fin n, 1 + x * (if ξ j = 1 then (-1 : ℝ) else 1) =
        ∑ b : Fin 2, (if b = 1 then x else 1) * (if b = 1 ∧ ξ j = 1 then (-1 : ℝ) else 1) := by
      intro j; rw [Fin.sum_univ_two]
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (ξ j) with h | h <;> rw [h] <;> simp
    simp_rw [hpt]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold wordWeight
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hexp_prod]
  have hrearr2 : ∑ ξ : Word n, sphereWalshProb n t ξ * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ n *
      ∑ A : Word n, x ^ (wordWeight A) * walsh A ξ =
      ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ n *
        ∑ A : Word n, x ^ (wordWeight A) * ∑ ξ : Word n, sphereWalshProb n t ξ * walsh A ξ := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    refine Finset.sum_congr rfl (fun ξ _ => by ring)
  rw [hrearr2]
  simp_rw [sum_sphereWalshProb_walsh ht]
  rw [sum_sphereAutoCorr_pow ht x]

/-- Closed-form `Y = ∑_{D ∈ {-1, 0, 1}^n} K(D)` of `spherePhaseLaw n t ht ρ`. -/
theorem sum_phaseKernel_pm1_spherePhaseLaw {n t : ℕ} (ht : t ≤ n) (ρ : AngleLaw) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ)),
      phaseKernel (spherePhaseLaw n t ht ρ) D =
      ∑ i ∈ Finset.range (min t (n - t) + 1),
        (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * (4 * (cosMoment ρ 1) ^ 2) ^ i := by
  have hpt : ∀ D ∈ Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ)),
      phaseKernel (spherePhaseLaw n t ht ρ) D =
        (cosMoment ρ 1) ^ (wordWeight (fun j => if Odd (D j) then 1 else 0)) *
          sphereAutoCorr n t (fun j => if Odd (D j) then 1 else 0) := by
    intro D hD
    rw [phaseKernel_spherePhaseLaw]
    congr 1
    have hprod : ∏ j : Fin n, cosMoment ρ (D j).natAbs =
        ∏ j : Fin n, (if (if Odd (D j) then (1 : Fin 2) else 0) = 1 then cosMoment ρ 1 else 1) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hj := Fintype.mem_piFinset.mp hD j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h | h <;> rw [h] <;> simp [cosMoment_zero]
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
  rw [Finset.sum_congr rfl hpt]
  -- Group by support `A : Word n` (each `A` has `2^{|A|}` sign vectors `D ∈ {-1, 0, 1}^n`).
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Word n)))
    (g := fun D => fun j => if Odd (D j) then (1 : Fin 2) else 0) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ A : Word n,
      ∑ D ∈ (Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))).filter
          (fun D => (fun j => if Odd (D j) then (1 : Fin 2) else 0) = A),
        (cosMoment ρ 1) ^ (wordWeight (fun j => if Odd (D j) then 1 else 0)) *
          sphereAutoCorr n t (fun j => if Odd (D j) then 1 else 0) =
      (2 * cosMoment ρ 1) ^ (wordWeight A) * sphereAutoCorr n t A := by
    intro A
    rw [Finset.sum_congr rfl (fun D hD => by rw [(Finset.mem_filter.mp hD).2])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
    have hcard : ((Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))).filter
        (fun D => (fun j => if Odd (D j) then (1 : Fin 2) else 0) = A)).card =
        2 ^ (wordWeight A) := by
      have hset : (Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))).filter
          (fun D => (fun j => if Odd (D j) then (1 : Fin 2) else 0) = A) =
          Fintype.piFinset (fun j : Fin n => if A j = 1 then ({-1, 1} : Finset ℤ) else {0}) := by
        ext D
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hD, hA⟩ j
          have hj := hD j
          have hAj := congrFun hA j
          rw [← hAj]
          rcases hj with h | h | h <;> rw [h] <;> simp
        · intro h
          refine ⟨fun j => ?_, funext fun j => ?_⟩
          · have hj := h j
            split_ifs at hj
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with h1 | h1 <;> simp [h1]
            · simp only [Finset.mem_singleton] at hj; simp [hj]
          · have hj := h j
            split_ifs at hj with hA
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rw [hA]
              rcases hj with h1 | h1 <;> rw [h1] <;> decide
            · simp only [Finset.mem_singleton] at hj
              rw [hj]
              have hA0 : A j = 0 := by
                have h01 : A j = 0 ∨ A j = 1 := by
                  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (A j) with h0 | h1
                  · exact Or.inl h0
                  · exact Or.inr h1
                rcases h01 with h0 | h1
                · exact h0
                · exact absurd h1 hA
              rw [hA0]; decide
      rw [hset, Fintype.card_piFinset]
      have hptc : ∀ j : Fin n, (if A j = 1 then ({-1, 1} : Finset ℤ) else {0}).card =
          if A j = 1 then 2 else 1 := by
        intro j; split_ifs <;> decide
      rw [Finset.prod_congr rfl (fun j _ => hptc j), Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
      rfl
    rw [hcard]; push_cast; ring
  simp_rw [hfib]
  have h4 : (2 * cosMoment ρ 1) ^ 2 = 4 * (cosMoment ρ 1) ^ 2 := by ring
  simpa only [h4] using sum_sphereAutoCorr_pow ht (2 * cosMoment ρ 1)

/-! ## Product of Phase Laws Across Concatenated Blocks -/

/-- Product (concatenation) of two independent phase laws on `Fin n₁` and `Fin n₂`. -/
def prodPhaseLaw {n₁ n₂ : ℕ} (L₁ : PhaseLaw n₁) (L₂ : PhaseLaw n₂) : PhaseLaw (n₁ + n₂) where
  Ω := L₁.Ω × L₂.Ω
  w := fun ω => L₁.w ω.1 * L₂.w ω.2
  θ := fun ω j => if h : j.val < n₁ then L₁.θ ω.1 ⟨j.val, h⟩ else L₂.θ ω.2 ⟨j.val - n₁, by omega⟩
  hw_nonneg := fun ω => mul_nonneg (L₁.hw_nonneg ω.1) (L₂.hw_nonneg ω.2)
  hw_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, L₂.hw_sum, mul_one, L₁.hw_sum]

/-- Trivial phase law on `Fin 0`. -/
def emptyPhaseLaw : PhaseLaw 0 where
  Ω := Unit
  w := fun _ => 1
  θ := fun _ j => Fin.elim0 j
  hw_nonneg := fun _ => zero_le_one
  hw_sum := by simp

/-- Imaginary-part vanishing (e.g. from uniform sign flips): `∑ ω, w ω * Im(e^{i θ·D}) = 0`. -/
def LawImZero {N : ℕ} (L : PhaseLaw N) : Prop :=
  ∀ D : Fin N → ℤ,
    ∑ ω : L.Ω, L.w ω * (Complex.exp (Complex.I * ∑ j : Fin N, ((L.θ ω j : ℝ) : ℂ) * (D j : ℂ))).im = 0

lemma lawImZero_emptyPhaseLaw : LawImZero emptyPhaseLaw := by
  intro D; unfold emptyPhaseLaw; simp

lemma lawImZero_spherePhaseLaw {n t : ℕ} (ht : t ≤ n) (ρ : AngleLaw) :
    LawImZero (spherePhaseLaw n t ht ρ) := by
  unfold LawImZero spherePhaseLaw
  intro D
  dsimp only
  have hgoal : ∑ ω : Word n × (Fin n → ρ.ι) × Word n,
      sphereWalshProb n t ω.1 * (∏ j : Fin n, ρ.w (ω.2.1 j)) * (1 / (2 : ℝ) ^ n) *
        (Complex.exp (Complex.I * ∑ j : Fin n,
          (((if ω.2.2 j = 1 then (-1 : ℝ) else 1) *
            (if ω.1 j = 1 then Real.pi - ρ.a (ω.2.1 j) else ρ.a (ω.2.1 j)) : ℝ) : ℂ) * (D j : ℂ))).im = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun ξ _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun iv _ => ?_)
    let neg : Word n → Word n := fun σ j => ⟨1 - (σ j).val, by have := (σ j).isLt; omega⟩
    have hneg_inv : Function.Involutive neg := fun σ => by
      funext j; ext; dsimp [neg]; have := (σ j).isLt; omega
    have hsum_neg : ∑ σ : Word n,
        sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) * (1 / (2 : ℝ) ^ n) *
          (Complex.exp (Complex.I * ∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).im =
        -(∑ σ : Word n,
          sphereWalshProb n t ξ * (∏ j : Fin n, ρ.w (iv j)) * (1 / (2 : ℝ) ^ n) *
            (Complex.exp (Complex.I * ∑ j : Fin n,
              (((if σ j = 1 then (-1 : ℝ) else 1) *
                (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).im) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.ofBijective neg (Finite.injective_iff_bijective.mp hneg_inv.injective))
        _ _ (fun σ => ?_)
      have harg : ∑ j : Fin n,
          (((if neg σ j = 1 then (-1 : ℝ) else 1) *
            (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ) =
          -(∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hneg_sign : (if neg σ j = 1 then (-1 : ℝ) else 1) =
            -(if σ j = 1 then (-1 : ℝ) else 1) := by
          dsimp [neg]
          rcases fin2_eq_zero_or_one (σ j) with h | h <;> simp [h]
        rw [hneg_sign]; push_cast; ring
      simp only [Equiv.ofBijective_apply]
      rw [harg]
      have him : (Complex.exp (Complex.I * -(∑ j : Fin n,
          (((if σ j = 1 then (-1 : ℝ) else 1) *
            (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ)))).im =
          -(Complex.exp (Complex.I * ∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ))).im := by
        set s : ℝ := ∑ j : Fin n,
          ((if σ j = 1 then (-1 : ℝ) else 1) *
            (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j))) * (D j : ℝ)
        have hs : ∑ j : Fin n,
            (((if σ j = 1 then (-1 : ℝ) else 1) *
              (if ξ j = 1 then Real.pi - ρ.a (iv j) else ρ.a (iv j)) : ℝ) : ℂ) * (D j : ℂ) = (s : ℂ) := by
          dsimp [s]; push_cast; rfl
        rw [hs, show Complex.I * -(s : ℂ) = (((-s : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          show Complex.I * (s : ℂ) = (s : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp
      rw [him]; ring
    linarith
  exact hgoal

lemma lawImZero_prodPhaseLaw {n₁ n₂ : ℕ} {L₁ : PhaseLaw n₁} {L₂ : PhaseLaw n₂}
    (h1 : LawImZero L₁) (h2 : LawImZero L₂) :
    LawImZero (prodPhaseLaw L₁ L₂) := by
  intro D
  unfold prodPhaseLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ (ω₁ : L₁.Ω) (ω₂ : L₂.Ω),
      (Complex.exp (Complex.I * ∑ j : Fin (n₁ + n₂),
        (((if h : j.val < n₁ then L₁.θ ω₁ ⟨j.val, h⟩ else L₂.θ ω₂ ⟨j.val - n₁, by omega⟩) : ℝ) : ℂ) * (D j : ℂ))).im =
      (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).re *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im +
      (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).re := by
    intro ω₁ ω₂
    have hsum : ∑ j : Fin (n₁ + n₂),
        (((if h : j.val < n₁ then L₁.θ ω₁ ⟨j.val, h⟩ else L₂.θ ω₂ ⟨j.val - n₁, by omega⟩) : ℝ) : ℂ) * (D j : ℂ) =
        (∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ)) +
        (∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => by simp only [Fin.val_castAdd, j.isLt, dite_true]; rfl)
      · refine Finset.sum_congr rfl (fun j _ => by
          have hge : ¬ n₁ + j.val < n₁ := by omega
          simp only [Fin.val_natAdd, hge, dite_false, Nat.add_sub_cancel_left]; rfl)
    rw [hsum, mul_add, Complex.exp_add, Complex.mul_im]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hA : ∑ ω₁ : L₁.Ω, ∑ ω₂ : L₂.Ω, L₁.w ω₁ * L₂.w ω₂ *
      ((Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).re *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im) = 0 := by
    refine Finset.sum_eq_zero (fun ω₁ _ => ?_)
    have hpull : ∑ ω₂ : L₂.Ω, L₁.w ω₁ * L₂.w ω₂ *
        ((Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).re *
          (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im) =
        L₁.w ω₁ * (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).re *
          ∑ ω₂ : L₂.Ω, L₂.w ω₂ *
            (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im := by
      symm
      exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun ω₂ _ => by ring))
    rw [hpull, h2 _, mul_zero]
  have hB : ∑ ω₁ : L₁.Ω, ∑ ω₂ : L₂.Ω, L₁.w ω₁ * L₂.w ω₂ *
      ((Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).re) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun ω₂ _ => ?_)
    have hpull : ∑ ω₁ : L₁.Ω, L₁.w ω₁ * L₂.w ω₂ *
        ((Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
          (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).re) =
        L₂.w ω₂ * (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).re *
          ∑ ω₁ : L₁.Ω, L₁.w ω₁ *
            (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im := by
      symm
      exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun ω₁ _ => by ring))
    rw [hpull, h1 _, mul_zero]
  rw [hA, hB, add_zero]

lemma phaseKernel_prodPhaseLaw {n₁ n₂ : ℕ} {L₁ : PhaseLaw n₁} {L₂ : PhaseLaw n₂}
    (_h1 : LawImZero L₁) (h2 : LawImZero L₂) (D : Fin (n₁ + n₂) → ℤ) :
    phaseKernel (prodPhaseLaw L₁ L₂) D =
      phaseKernel L₁ (fun j => D ⟨j.val, by omega⟩) *
        phaseKernel L₂ (fun j => D ⟨n₁ + j.val, by omega⟩) := by
  unfold phaseKernel prodPhaseLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ (ω₁ : L₁.Ω) (ω₂ : L₂.Ω),
      (Complex.exp (Complex.I * ∑ j : Fin (n₁ + n₂),
        (((if h : j.val < n₁ then L₁.θ ω₁ ⟨j.val, h⟩ else L₂.θ ω₂ ⟨j.val - n₁, by omega⟩) : ℝ) : ℂ) * (D j : ℂ))).re =
      (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).re *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).re -
      (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im := by
    intro ω₁ ω₂
    have hsum : ∑ j : Fin (n₁ + n₂),
        (((if h : j.val < n₁ then L₁.θ ω₁ ⟨j.val, h⟩ else L₂.θ ω₂ ⟨j.val - n₁, by omega⟩) : ℝ) : ℂ) * (D j : ℂ) =
        (∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ)) +
        (∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => by simp only [Fin.val_castAdd, j.isLt, dite_true]; rfl)
      · refine Finset.sum_congr rfl (fun j _ => by
          have hge : ¬ n₁ + j.val < n₁ := by omega
          simp only [Fin.val_natAdd, hge, dite_false, Nat.add_sub_cancel_left]; rfl)
    rw [hsum, mul_add, Complex.exp_add, Complex.mul_re]
  simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
  have hB : ∑ ω₁ : L₁.Ω, ∑ ω₂ : L₂.Ω, L₁.w ω₁ * L₂.w ω₂ *
      ((Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
        (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im) = 0 := by
    refine Finset.sum_eq_zero (fun ω₁ _ => ?_)
    have hpull : ∑ ω₂ : L₂.Ω, L₁.w ω₁ * L₂.w ω₂ *
        ((Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
          (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im) =
        L₁.w ω₁ * (Complex.exp (Complex.I * ∑ j : Fin n₁, ((L₁.θ ω₁ j : ℝ) : ℂ) * (D ⟨j.val, by omega⟩ : ℂ))).im *
          ∑ ω₂ : L₂.Ω, L₂.w ω₂ *
            (Complex.exp (Complex.I * ∑ j : Fin n₂, ((L₂.θ ω₂ j : ℝ) : ℂ) * (D ⟨n₁ + j.val, by omega⟩ : ℂ))).im := by
      symm
      exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun ω₂ _ => by ring))
    rw [hpull, h2 _, mul_zero]
  rw [hB, sub_zero, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun ω₁ _ => Finset.sum_congr rfl (fun ω₂ _ => by ring))

lemma phaseLambda_prodPhaseLaw {n₁ n₂ : ℕ} (L₁ : PhaseLaw n₁) (L₂ : PhaseLaw n₂) (r : ℕ) :
    phaseLambda (prodPhaseLaw L₁ L₂) r = phaseLambda L₁ r * phaseLambda L₂ r := by
  unfold phaseLambda prodPhaseLaw
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun ω₁ _ => Finset.sum_congr rfl (fun ω₂ _ => ?_))
  rw [Fin.prod_univ_add]
  have h1 : ∏ i : Fin n₁,
      ((1 + Real.cos (if h : (Fin.castAdd n₂ i).val < n₁ then L₁.θ ω₁ ⟨(Fin.castAdd n₂ i).val, h⟩
        else L₂.θ ω₂ ⟨(Fin.castAdd n₂ i).val - n₁, by omega⟩)) / 2) ^ r =
      ∏ i : Fin n₁, ((1 + Real.cos (L₁.θ ω₁ i)) / 2) ^ r := by
    refine Finset.prod_congr rfl (fun i _ => by simp [i.isLt])
  have h2 : ∏ i : Fin n₂,
      ((1 + Real.cos (if h : (Fin.natAdd n₁ i).val < n₁ then L₁.θ ω₁ ⟨(Fin.natAdd n₁ i).val, h⟩
        else L₂.θ ω₂ ⟨(Fin.natAdd n₁ i).val - n₁, by omega⟩)) / 2) ^ r =
      ∏ i : Fin n₂, ((1 + Real.cos (L₂.θ ω₂ i)) / 2) ^ r := by
    refine Finset.prod_congr rfl (fun i _ => by simp)
  rw [h1, h2]; ring

lemma phaseLambda_emptyPhaseLaw (r : ℕ) : phaseLambda emptyPhaseLaw r = 1 := by
  unfold phaseLambda emptyPhaseLaw; simp

lemma phaseKernel_emptyPhaseLaw (D : Fin 0 → ℤ) : phaseKernel emptyPhaseLaw D = 1 := by
  unfold phaseKernel emptyPhaseLaw; simp

lemma sum_pm1_prodPhaseLaw {n₁ n₂ : ℕ} {L₁ : PhaseLaw n₁} {L₂ : PhaseLaw n₂}
    (h1 : LawImZero L₁) (h2 : LawImZero L₂) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin (n₁ + n₂) => ({-1, 0, 1} : Finset ℤ)),
      phaseKernel (prodPhaseLaw L₁ L₂) D =
      (∑ D ∈ Fintype.piFinset (fun _ : Fin n₁ => ({-1, 0, 1} : Finset ℤ)), phaseKernel L₁ D) *
      (∑ D ∈ Fintype.piFinset (fun _ : Fin n₂ => ({-1, 0, 1} : Finset ℤ)), phaseKernel L₂ D) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun D => (fun j : Fin n₁ => D ⟨j.val, by omega⟩, fun j : Fin n₂ => D ⟨n₁ + j.val, by omega⟩))
    (fun p j => if h : j.val < n₁ then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - n₁, by omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hD ⊢
    exact ⟨fun j => hD _, fun j => hD _⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro j; split_ifs
    · exact hp.1 _
    · exact hp.2 _
  · intro D _; funext j; split_ifs with h
    · rfl
    · exact congrArg D (Fin.ext (by simp only; omega))
  · intro p _; exact Prod.ext (funext fun j => by simp [j.isLt]) (funext fun j => by simp)
  · intro D _; exact phaseKernel_prodPhaseLaw h1 h2 D

/-- Cast a `PhaseLaw n` along an equality `n = m`. -/
def castPhaseLaw {n m : ℕ} (h : n = m) (L : PhaseLaw n) : PhaseLaw m where
  Ω := L.Ω
  w := L.w
  θ := fun ω j => L.θ ω (j.cast h.symm)
  hw_nonneg := L.hw_nonneg
  hw_sum := L.hw_sum

/-- Definitionally-unfolding sum of block lengths (`abbrev` for implicit transparency). -/
abbrev blockLenSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n, _) :: rest => n + blockLenSum rest

lemma blockLenSum_eq (blocks : List (ℕ × ℕ)) : blockLenSum blocks = (blocks.map Prod.fst).sum := by
  induction blocks with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨n, t⟩; simp [blockLenSum, ih]

/-- Build a coupled sphere-block `PhaseLaw` from a list of blocks `(n_ℓ, t_ℓ)` with
`∀ b ∈ blocks, b.2 ≤ b.1`. -/
def blocksPhaseLawRaw (ρ : AngleLaw) : (blocks : List (ℕ × ℕ)) →
    (∀ b ∈ blocks, b.2 ≤ b.1) → PhaseLaw (blockLenSum blocks)
  | [], _ => emptyPhaseLaw
  | (n, t) :: rest, h =>
      prodPhaseLaw (spherePhaseLaw n t (h (n, t) (by simp)) ρ)
        (blocksPhaseLawRaw ρ rest (fun b hb => h b (by simp [hb])))

lemma blocksPhaseLawRaw_lawImZero (ρ : AngleLaw) :
    ∀ (blocks : List (ℕ × ℕ)) (h : ∀ b ∈ blocks, b.2 ≤ b.1),
      LawImZero (blocksPhaseLawRaw ρ blocks h)
  | [], _ => lawImZero_emptyPhaseLaw
  | (_n, _t) :: rest, _h =>
      lawImZero_prodPhaseLaw (lawImZero_spherePhaseLaw _ ρ)
        (blocksPhaseLawRaw_lawImZero ρ rest _)

lemma blocksPhaseLawRaw_kernelEven (ρ : AngleLaw) :
    ∀ (blocks : List (ℕ × ℕ)) (h : ∀ b ∈ blocks, b.2 ≤ b.1),
      KernelEven (phaseKernel (blocksPhaseLawRaw ρ blocks h))
  | [], _ => fun _ _ => by simp only [blocksPhaseLawRaw, phaseKernel_emptyPhaseLaw]
  | (n, t) :: rest, h => by
      intro D s
      change phaseKernel (prodPhaseLaw _ _) _ = phaseKernel (prodPhaseLaw _ _) _
      rw [phaseKernel_prodPhaseLaw (lawImZero_spherePhaseLaw _ ρ) (blocksPhaseLawRaw_lawImZero ρ rest _),
        phaseKernel_prodPhaseLaw (lawImZero_spherePhaseLaw _ ρ) (blocksPhaseLawRaw_lawImZero ρ rest _)]
      congr 1
      · exact kernelEven_spherePhaseLaw _ ρ _ (fun j => s ⟨j.val, by dsimp [blockLenSum]; omega⟩)
      · exact blocksPhaseLawRaw_kernelEven ρ rest _ _ (fun j => s ⟨n + j.val, by dsimp [blockLenSum]; omega⟩)

lemma blocksPhaseLawRaw_restricted (ρ : AngleLaw) {r : ℕ}
    (hc1 : 0 ≤ cosMoment ρ 1) (hcz : ∀ k, 2 ≤ k → k ≤ r → cosMoment ρ k = 0) :
    ∀ (blocks : List (ℕ × ℕ)) (h : ∀ b ∈ blocks, b.2 ≤ b.1)
      (D : Fin (blockLenSum blocks) → ℤ),
      (∀ j, |D j| ≤ (r : ℤ)) →
      0 ≤ phaseKernel (blocksPhaseLawRaw ρ blocks h) D ∧
      ((∃ j, 2 ≤ (D j).natAbs) → phaseKernel (blocksPhaseLawRaw ρ blocks h) D = 0)
  | [], _, D, _ => ⟨by simp only [blocksPhaseLawRaw, phaseKernel_emptyPhaseLaw]; exact zero_le_one,
      fun ⟨j, _⟩ => Fin.elim0 j⟩
  | (n, t) :: rest, h, D, hDr => by
      change 0 ≤ phaseKernel (prodPhaseLaw _ _) D ∧ _
      rw [phaseKernel_prodPhaseLaw (lawImZero_spherePhaseLaw _ ρ) (blocksPhaseLawRaw_lawImZero ρ rest _)]
      have h1 := phaseKernel_spherePhaseLaw_restricted (h (n, t) (by simp)) ρ hc1 hcz
        (fun j => D ⟨j.val, by dsimp [blockLenSum]; omega⟩) (fun j => hDr _)
      have h2 := blocksPhaseLawRaw_restricted ρ hc1 hcz rest (fun b hb => h b (by simp [hb]))
        (fun j => D ⟨n + j.val, by dsimp [blockLenSum]; omega⟩) (fun j => hDr _)
      refine ⟨mul_nonneg h1.1 h2.1, ?_⟩
      rintro ⟨j, hj⟩
      change phaseKernel (prodPhaseLaw _ _) D = 0
      rw [phaseKernel_prodPhaseLaw (lawImZero_spherePhaseLaw _ ρ) (blocksPhaseLawRaw_lawImZero ρ rest _)]
      by_cases hlt : j.val < n
      · rw [h1.2 ⟨⟨j.val, hlt⟩, hj⟩, zero_mul]
      · have hjlt : j.val - n < blockLenSum rest := by
          have := j.isLt; dsimp [blockLenSum] at this; omega
        have hj_eq : (⟨n + (j.val - n), by dsimp [blockLenSum]; omega⟩ : Fin (blockLenSum ((n, t) :: rest))) = j :=
          Fin.ext (by dsimp; omega)
        rw [h2.2 ⟨⟨j.val - n, hjlt⟩, by rwa [hj_eq]⟩, mul_zero]

lemma blocksPhaseLawRaw_lambda (ρ : AngleLaw) {r : ℕ} (hr : 1 ≤ r)
    (hcz : ∀ k, 2 ≤ k → k ≤ r → cosMoment ρ k = 0) :
    ∀ (blocks : List (ℕ × ℕ)) (h : ∀ b ∈ blocks, b.2 ≤ b.1),
      phaseLambda (blocksPhaseLawRaw ρ blocks h) r =
        (blocks.map (fun b =>
          ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ b.1 *
            ∑ i ∈ Finset.range (min b.2 (b.1 - b.2) + 1),
              (Nat.choose b.2 i : ℝ) * (Nat.choose (b.1 - b.2) i : ℝ) *
                (((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) ^ 2) ^ i)).prod
  | [], _ => by simp only [blocksPhaseLawRaw, phaseLambda_emptyPhaseLaw, List.map_nil, List.prod_nil]
  | (n, t) :: rest, h => by
      change phaseLambda (prodPhaseLaw (spherePhaseLaw n t (h (n, t) (by simp)) ρ)
        (blocksPhaseLawRaw ρ rest (fun b hb => h b (by simp [hb])))) r = _
      rw [phaseLambda_prodPhaseLaw, phaseLambda_spherePhaseLaw hr _ ρ hcz,
        blocksPhaseLawRaw_lambda ρ hr hcz rest _]
      simp

lemma blocksPhaseLawRaw_sum_pm1 (ρ : AngleLaw) :
    ∀ (blocks : List (ℕ × ℕ)) (h : ∀ b ∈ blocks, b.2 ≤ b.1),
      ∑ D ∈ Fintype.piFinset (fun _ : Fin (blockLenSum blocks) => ({-1, 0, 1} : Finset ℤ)),
        phaseKernel (blocksPhaseLawRaw ρ blocks h) D =
        (blocks.map (fun b =>
          ∑ i ∈ Finset.range (min b.2 (b.1 - b.2) + 1),
            (Nat.choose b.2 i : ℝ) * (Nat.choose (b.1 - b.2) i : ℝ) *
              (4 * (cosMoment ρ 1) ^ 2) ^ i)).prod
  | [], _ => by
      have hcard : (Fintype.piFinset (fun _ : Fin 0 => ({-1, 0, 1} : Finset ℤ))).card = 1 := by
        rw [Fintype.card_piFinset]; simp
      simp only [blocksPhaseLawRaw, blockLenSum, List.map_nil, List.prod_nil]
      simp_rw [phaseKernel_emptyPhaseLaw]
      rw [Finset.sum_const, hcard, one_smul]
  | (n, t) :: rest, h => by
      change ∑ D ∈ Fintype.piFinset (fun _ : Fin (n + blockLenSum rest) => ({-1, 0, 1} : Finset ℤ)),
        phaseKernel (prodPhaseLaw (spherePhaseLaw n t (h (n, t) (by simp)) ρ)
          (blocksPhaseLawRaw ρ rest (fun b hb => h b (by simp [hb])))) D = _
      rw [sum_pm1_prodPhaseLaw (lawImZero_spherePhaseLaw _ ρ) (blocksPhaseLawRaw_lawImZero ρ rest _),
        sum_phaseKernel_pm1_spherePhaseLaw _ ρ, blocksPhaseLawRaw_sum_pm1 ρ rest _]
      simp

end BinarySums
end

namespace BinarySums

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option linter.style.longLine false

/-! ## Exact Integer Sphere-Sum Recurrence -/

/-- Tail-recursive integer step for `∑_{i=0}^{min(t, n-t)} C(t,i) C(n-t,i) p^i q^{m-i}`. -/
def sphereSumAux (n t p q fuel i term acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let f := (t - i) * (n - t - i)
    let g := (i + 1) * (i + 1)
    let term' := term / q * f / g * p
    sphereSumAux n t p q fuel (i + 1) term' (acc + term')

/-- Exact scaled integer sphere sum `∑_{i=0}^m C(t, i) C(n - t, i) p^i q^{m - i}` where
`m = min t (n - t)`. -/
def sphereSumNat (n t p q : Nat) : Nat :=
  let m := min t (n - t)
  let t0 := q ^ m
  sphereSumAux n t p q m 0 t0 t0

/-- Closed-form term `T(i) = C(t, i) C(n - t, i) p^i q^{m - i}`. -/
def sphereTermNat (n t p q i : Nat) : Nat :=
  Nat.choose t i * Nat.choose (n - t) i * p ^ i * q ^ (min t (n - t) - i)

private lemma choose_mul_sub_eq (a i : ℕ) :
    Nat.choose a i * (a - i) = Nat.choose a (i + 1) * (i + 1) := by
  have h := Nat.choose_succ_right_eq a i
  linarith

private lemma sphereTermNat_step {n t p q i : ℕ} (hq : 0 < q) (hi : i < min t (n - t)) :
    sphereTermNat n t p q i / q * ((t - i) * (n - t - i)) / ((i + 1) * (i + 1)) * p =
      sphereTermNat n t p q (i + 1) := by
  set m := min t (n - t)
  have hmi : m - i = (m - (i + 1)) + 1 := by omega
  have hdivq : sphereTermNat n t p q i / q =
      Nat.choose t i * Nat.choose (n - t) i * p ^ i * q ^ (m - (i + 1)) := by
    unfold sphereTermNat
    change (Nat.choose t i * Nat.choose (n - t) i * p ^ i * q ^ (m - i)) / q = _
    rw [hmi, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hq]
  rw [hdivq]
  have hnum : Nat.choose t i * Nat.choose (n - t) i * p ^ i * q ^ (m - (i + 1)) *
      ((t - i) * (n - t - i)) =
      (Nat.choose t (i + 1) * Nat.choose (n - t) (i + 1) * p ^ i * q ^ (m - (i + 1))) *
        ((i + 1) * (i + 1)) := by
    have h1 := choose_mul_sub_eq t i
    have h2 := choose_mul_sub_eq (n - t) i
    calc Nat.choose t i * Nat.choose (n - t) i * p ^ i * q ^ (m - (i + 1)) * ((t - i) * (n - t - i))
        = (Nat.choose t i * (t - i)) * (Nat.choose (n - t) i * (n - t - i)) *
            (p ^ i * q ^ (m - (i + 1))) := by ring
      _ = (Nat.choose t (i + 1) * (i + 1)) * (Nat.choose (n - t) (i + 1) * (i + 1)) *
            (p ^ i * q ^ (m - (i + 1))) := by rw [h1, h2]
      _ = (Nat.choose t (i + 1) * Nat.choose (n - t) (i + 1) * p ^ i * q ^ (m - (i + 1))) *
            ((i + 1) * (i + 1)) := by ring
  rw [hnum, Nat.mul_div_cancel _ (by positivity)]
  unfold sphereTermNat
  change Nat.choose t (i + 1) * Nat.choose (n - t) (i + 1) * p ^ i * q ^ (m - (i + 1)) * p =
    Nat.choose t (i + 1) * Nat.choose (n - t) (i + 1) * p ^ (i + 1) * q ^ (m - (i + 1))
  rw [pow_succ]; ring

private lemma sphereSumAux_eq {n t p q : ℕ} (hq : 0 < q) :
    ∀ (fuel i acc : ℕ), i + fuel = min t (n - t) →
      sphereSumAux n t p q fuel i (sphereTermNat n t p q i) acc =
        acc + ∑ k ∈ Finset.Icc (i + 1) (min t (n - t)), sphereTermNat n t p q k
  | 0, i, acc, h => by
      have hempty : Finset.Icc (i + 1) (min t (n - t)) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [sphereSumAux, hempty]
  | fuel + 1, i, acc, h => by
      unfold sphereSumAux
      dsimp only
      have hi : i < min t (n - t) := by omega
      rw [sphereTermNat_step hq hi]
      rw [sphereSumAux_eq hq fuel (i + 1) (acc + sphereTermNat n t p q (i + 1)) (by omega)]
      have hsplit : Finset.Icc (i + 1) (min t (n - t)) =
          insert (i + 1) (Finset.Icc (i + 2) (min t (n - t))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring

/-- Exact identification of `sphereSumNat n t p q` with the binomial sum. -/
theorem sphereSumNat_eq_sum {n t p q : ℕ} (hq : 0 < q) :
    sphereSumNat n t p q =
      ∑ i ∈ Finset.range (min t (n - t) + 1),
        Nat.choose t i * Nat.choose (n - t) i * p ^ i * q ^ (min t (n - t) - i) := by
  unfold sphereSumNat
  dsimp only
  have h0 : q ^ min t (n - t) = sphereTermNat n t p q 0 := by
    unfold sphereTermNat; simp
  rw [h0, sphereSumAux_eq hq (min t (n - t)) 0 (sphereTermNat n t p q 0) (by omega)]
  have hsplit : Finset.range (min t (n - t) + 1) =
      insert 0 (Finset.Icc 1 (min t (n - t))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  rfl

/-- Real-valued form of `sphereSumNat_eq_sum`. -/
theorem sphereSumNat_div_eq {n t p q : ℕ} (hq : 0 < q) :
    (sphereSumNat n t p q : ℝ) / (q : ℝ) ^ (min t (n - t)) =
      ∑ i ∈ Finset.range (min t (n - t) + 1),
        (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i := by
  rw [sphereSumNat_eq_sum hq]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  push_cast
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← div_eq_mul_inv]
  have him : i ≤ min t (n - t) := by have := Finset.mem_range.mp hi; omega
  have hqpow : (q : ℝ) ^ (min t (n - t)) = (q : ℝ) ^ i * (q : ℝ) ^ (min t (n - t) - i) := by
    rw [← pow_add, Nat.add_sub_of_le him]
  rw [hqpow, div_pow]
  have hq1 : (q : ℝ) ^ i ≠ 0 := pow_ne_zero i hqR.ne'
  have hq2 : (q : ℝ) ^ (min t (n - t) - i) ≠ 0 := pow_ne_zero _ hqR.ne'
  field_simp [hq1, hq2]

/-! ## Base-2 Remainder Decomposition & All-`N` Block Combiner -/

/-- Given `K` binary remainder weights `ts : Fin K → ℕ` (with `ts b ≤ 2^b`) and a remainder `rem : ℕ`,
extract the sublist of `(2^b, ts b)` for the set bits of `rem` below `K`. -/
def base2RemBlocks : (K : ℕ) → (Fin K → ℕ) → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | K + 1, ts, rem =>
    let rest := base2RemBlocks K (fun b => ts ⟨b.val, by omega⟩) rem
    if (rem / 2 ^ K) % 2 = 1 then (2 ^ K, ts ⟨K, by omega⟩) :: rest else rest

lemma base2RemBlocks_sum : ∀ (K : ℕ) (ts : Fin K → ℕ) (rem : ℕ),
    ((base2RemBlocks K ts rem).map Prod.fst).sum = rem % 2 ^ K
  | 0, _, rem => by simp [base2RemBlocks, Nat.mod_one]
  | K + 1, ts, rem => by
      unfold base2RemBlocks
      dsimp only
      have ih := base2RemBlocks_sum K (fun b => ts ⟨b.val, by omega⟩) rem
      have hdiv : rem % 2 ^ (K + 1) = (rem / 2 ^ K % 2) * 2 ^ K + rem % 2 ^ K := by
        have h1 := Nat.div_add_mod rem (2 ^ K)
        have h2 := Nat.div_add_mod (rem / 2 ^ K) 2
        have h3 : rem = (rem / 2 ^ K / 2) * 2 ^ (K + 1) + ((rem / 2 ^ K % 2) * 2 ^ K + rem % 2 ^ K) := by
          rw [pow_succ]
          calc rem = 2 ^ K * (rem / 2 ^ K) + rem % 2 ^ K := h1.symm
            _ = 2 ^ K * (2 * (rem / 2 ^ K / 2) + rem / 2 ^ K % 2) + rem % 2 ^ K := by rw [h2]
            _ = (rem / 2 ^ K / 2) * (2 ^ K * 2) + ((rem / 2 ^ K % 2) * 2 ^ K + rem % 2 ^ K) := by ring
        have hlt : (rem / 2 ^ K % 2) * 2 ^ K + rem % 2 ^ K < 2 ^ (K + 1) := by
          have ha : rem / 2 ^ K % 2 ≤ 1 := by omega
          have hb : rem % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
          have hmul : (rem / 2 ^ K % 2) * 2 ^ K ≤ 1 * 2 ^ K := Nat.mul_le_mul_right _ ha
          rw [pow_succ]; omega
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      split_ifs with hbit
      · simp only [List.map_cons, List.sum_cons, ih, hdiv, hbit, one_mul]
      · have h0 : rem / 2 ^ K % 2 = 0 := by omega
        simp only [ih, hdiv, h0, zero_mul, zero_add]

lemma base2RemBlocks_mem_iff : ∀ (K : ℕ) (ts : Fin K → ℕ) (rem : ℕ) (x : ℕ × ℕ),
    x ∈ base2RemBlocks K ts rem → ∃ b : Fin K, x = (2 ^ b.val, ts b)
  | 0, _, _, _, hx => by simp [base2RemBlocks] at hx
  | K + 1, ts, rem, x, hx => by
      unfold base2RemBlocks at hx
      dsimp only at hx
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨⟨K, by omega⟩, rfl⟩
        · obtain ⟨b, hb⟩ := base2RemBlocks_mem_iff K _ rem x hrest
          exact ⟨⟨b.val, by omega⟩, hb⟩
      · obtain ⟨b, hb⟩ := base2RemBlocks_mem_iff K _ rem x hx
        exact ⟨⟨b.val, by omega⟩, hb⟩

/-- Product of `f` over `base2RemBlocks K ts rem` is bounded by `∏ b : Fin K, max 1 (f (2^b, ts b))`
whenever `f ≥ 0`. -/
lemma prod_base2RemBlocks_le (f : ℕ × ℕ → ℝ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∀ (K : ℕ) (ts : Fin K → ℕ) (rem : ℕ),
      ((base2RemBlocks K ts rem).map f).prod ≤
        ∏ b : Fin K, max 1 (f (2 ^ b.val, ts b))
  | 0, _, _ => by simp [base2RemBlocks]
  | K + 1, ts, rem => by
      unfold base2RemBlocks
      dsimp only
      rw [Fin.prod_univ_castSucc]
      have ih := prod_base2RemBlocks_le f hf_nn K (fun b => ts ⟨b.val, by omega⟩) rem
      have hprod_nn : 0 ≤ ((base2RemBlocks K (fun b => ts ⟨b.val, by omega⟩) rem).map f).prod :=
        List.prod_nonneg (fun x hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hf_nn y)
      have hlast_ge1 : 1 ≤ max 1 (f (2 ^ K, ts ⟨K, by omega⟩)) := le_max_left _ _
      split_ifs
      · simp only [List.map_cons, List.prod_cons]
        have hle_last : f (2 ^ K, ts ⟨K, by omega⟩) ≤ max 1 (f (2 ^ K, ts ⟨K, by omega⟩)) :=
          le_max_right _ _
        calc f (2 ^ K, ts ⟨K, by omega⟩) * ((base2RemBlocks K _ rem).map f).prod
            ≤ max 1 (f (2 ^ K, ts ⟨K, by omega⟩)) *
                ∏ b : Fin K, max 1 (f (2 ^ b.val, ts ⟨b.val, by omega⟩)) :=
              mul_le_mul hle_last ih hprod_nn (by linarith)
          _ = _ := by rw [mul_comm]; rfl
      · calc ((base2RemBlocks K _ rem).map f).prod
            ≤ (∏ b : Fin K, max 1 (f (2 ^ b.val, ts ⟨b.val, by omega⟩))) * 1 := by
              rw [mul_one]; exact ih
          _ ≤ (∏ b : Fin K, max 1 (f (2 ^ b.val, ts ⟨b.val, by omega⟩))) *
                max 1 (f (2 ^ K, ts ⟨K, by omega⟩)) := by
              apply mul_le_mul_of_nonneg_left hlast_ge1
              exact Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (le_max_left 1 _))

/-- Full block list for `N`: `N / n0` copies of `(n0, t0)` plus `base2RemBlocks K ts (N % n0)`. -/
def fullBlockList (n0 t0 K : ℕ) (ts : Fin K → ℕ) (N : ℕ) : List (ℕ × ℕ) :=
  List.replicate (N / n0) (n0, t0) ++ base2RemBlocks K ts (N % n0)

lemma fullBlockList_sum {n0 t0 K : ℕ} (hn0 : 0 < n0) (hK : n0 ≤ 2 ^ K)
    (ts : Fin K → ℕ) (N : ℕ) :
    ((fullBlockList n0 t0 K ts N).map Prod.fst).sum = N := by
  unfold fullBlockList
  rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    smul_eq_mul, base2RemBlocks_sum]
  have hmod : N % n0 % 2 ^ K = N % n0 := Nat.mod_eq_of_lt ((Nat.mod_lt N hn0).trans_le hK)
  rw [hmod, mul_comm]
  exact Nat.div_add_mod N n0

lemma fullBlockList_valid {n0 t0 K : ℕ} (ht0 : t0 ≤ n0)
    (ts : Fin K → ℕ) (hts : ∀ b : Fin K, ts b ≤ 2 ^ b.val) (N : ℕ) :
    ∀ x ∈ fullBlockList n0 t0 K ts N, x.2 ≤ x.1 := by
  intro x hx
  unfold fullBlockList at hx
  rcases List.mem_append.mp hx with hrep | hrem
  · rw [List.mem_replicate] at hrep
    rw [hrep.2]; exact ht0
  · obtain ⟨b, rfl⟩ := base2RemBlocks_mem_iff K ts (N % n0) x hrem
    exact hts b

end BinarySums

section
set_option maxRecDepth 5000000
namespace BinarySums

set_option autoImplicit false
set_option linter.style.longLine false

/-- Exact integer certificate predicate for a sphere block `(n, t)` with rational base `c_num/c_den`,
squared parameters `rp/rq` (for `Λ`) and `sp/sq` (for `Y`), power denominator `D`, and integer
log₂-bounds `u` (for `1 / Λ`) and `w` (for `Y / Λ`). -/
def blockCertOk (c_num c_den rp rq sp sq n t D u w : Nat) : Bool :=
  let m := min t (n - t)
  let sL := sphereSumNat n t rp rq
  let sY := sphereSumNat n t sp sq
  let numL := c_den ^ n * rq ^ m
  let denL := c_num ^ n * sL
  let numY := sY * numL
  let denY := sq ^ m * denL
  decide (numL ^ D ≤ denL ^ D * 2 ^ u) && decide (numY ^ D ≤ denY ^ D * 2 ^ w)

/-- Check a list of `(n, t, u, w)` remainder rows. -/
def blockCertListOk (c_num c_den rp rq sp sq D : Nat) (rows : List (Nat × Nat × Nat × Nat)) : Bool :=
  rows.all fun (n, t, u, w) => blockCertOk c_num c_den rp rq sp sq n t D u w

/-! ## 3. Theorem `K_6` Golden Pentagon (`c = 5/16`, `r_6^2 ≥ 859423/10^6`, `s_6^2 ≤ 1527865/10^6`) -/

theorem k6_gp_b6_big :
    blockCertOk 5 16 859423 1000000 1527865 1000000 4000 976 1 3672 7344 = true := by decide

def k6_gp_b6_remRows : List (Nat × Nat × Nat × Nat) :=
  [(1, 0, 2, 2), (2, 1, 3, 4), (4, 1, 5, 8), (8, 4, 8, 16),
   (16, 6, 15, 31), (32, 11, 29, 60), (64, 19, 58, 119), (128, 34, 117, 237),
   (256, 65, 235, 471), (512, 128, 470, 941), (1024, 253, 939, 1881), (2048, 502, 1879, 3759)]

theorem k6_gp_b6_rem :
    blockCertListOk 5 16 859423 1000000 1527865 1000000 1 k6_gp_b6_remRows = true := by decide

theorem k6_gp_b5_big :
    blockCertOk 5 16 859423 1000000 1527865 1000000 4000 640 1 4308 7180 = true := by decide

def k6_gp_b5_remRows : List (Nat × Nat × Nat × Nat) :=
  [(1, 0, 2, 2), (2, 1, 3, 4), (4, 1, 5, 8), (8, 4, 8, 16),
   (16, 4, 17, 30), (32, 7, 34, 59), (64, 12, 68, 116), (128, 23, 136, 231),
   (256, 43, 275, 460), (512, 84, 550, 919), (1024, 165, 1101, 1836), (2048, 327, 2205, 3669)]

theorem k6_gp_b5_rem :
    blockCertListOk 5 16 859423 1000000 1527865 1000000 1 k6_gp_b5_remRows = true := by decide

/-! ## 4. Theorem `K_8` Purely Rational (`c = 35/128`, `r_8^2 = 64/75`, `s_8^2 = 4/3`) -/

theorem k8_b8_63_big :
    blockCertOk 35 128 64 75 4 3 8000 2628 1 8064 16128 = true := by decide

def k8_b8_63_remRows : List (Nat × Nat × Nat × Nat) :=
  [(1, 0, 2, 2), (2, 1, 3, 5), (4, 1, 6, 8), (8, 3, 10, 17),
   (16, 6, 18, 33), (32, 14, 33, 66), (64, 27, 64, 130), (128, 47, 129, 259),
   (256, 89, 258, 517), (512, 173, 516, 1033), (1024, 341, 1032, 2065),
   (2048, 677, 2064, 4128), (4096, 1349, 4128, 8254)]

theorem k8_b8_63_rem :
    blockCertListOk 35 128 64 75 4 3 1 k8_b8_63_remRows = true := by decide

theorem k8_b7_71_big :
    blockCertOk 35 128 64 75 4 3 4000 916 1 4544 7952 = true := by decide

def k8_b7_71_remRows : List (Nat × Nat × Nat × Nat) :=
  [(1, 0, 2, 2), (2, 1, 3, 5), (4, 1, 6, 8), (8, 3, 10, 17),
   (16, 6, 18, 33), (32, 10, 36, 65), (64, 18, 71, 129), (128, 32, 145, 256),
   (256, 62, 290, 510), (512, 120, 581, 1018), (1024, 237, 1163, 2035), (2048, 471, 2326, 4068)]

theorem k8_b7_71_rem :
    blockCertListOk 35 128 64 75 4 3 1 k8_b7_71_remRows = true := by decide

end BinarySums
end

noncomputable section

namespace BinarySums.Proof

open scoped BigOperators
open Finset Real BinarySums

set_option autoImplicit false
set_option linter.style.longLine false
set_option exponentiation.threshold 5000000

attribute [local instance] Classical.propDecidable

/-! ## Part 1: Master Sphere-Block Certificate Combiner -/

/-- Exact sphere-block `Λ_{2r}(n, t; r2)`. -/
def blockLambda (r n t : ℕ) (r2 : ℝ) : ℝ :=
  ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ n *
    ∑ i ∈ Finset.range (min t (n - t) + 1),
      (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * r2 ^ i

/-- Exact sphere-block `Y_{2r}(n, t; s2)`. -/
def blockY (n t : ℕ) (s2 : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (min t (n - t) + 1),
    (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * s2 ^ i

lemma blockLambda_pos {r n t : ℕ} (hr : 1 ≤ r) {r2 : ℝ} (hr2 : 0 ≤ r2) :
    0 < blockLambda r n t r2 := by
  unfold blockLambda
  have hch : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ 2 * r)
  have hsum : (1 : ℝ) ≤ ∑ i ∈ Finset.range (min t (n - t) + 1),
      (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * r2 ^ i := by
    have h0 := Finset.single_le_sum
      (f := fun i => (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * r2 ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ (min t (n - t))))
    simpa using h0
  positivity

lemma blockY_pos {n t : ℕ} {s2 : ℝ} (hs2 : 0 ≤ s2) : 0 < blockY n t s2 := by
  unfold blockY
  have h0 := Finset.single_le_sum
    (f := fun i => (Nat.choose t i : ℝ) * (Nat.choose (n - t) i : ℝ) * s2 ^ i)
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ (min t (n - t))))
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h0
  linarith

lemma blockLambda_mono {r n t : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    blockLambda r n t a ≤ blockLambda r n t b := by
  unfold blockLambda
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i) (by positivity)

lemma blockY_mono {n t : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    blockY n t a ≤ blockY n t b := by
  unfold blockY
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i) (by positivity)

private lemma real_le_mul_rpow_of_nat_pow {a b : ℝ} {D u : ℕ}
    (_ha : 0 ≤ a) (hb : 0 < b) (hD : 0 < D) (h : a ^ D ≤ b ^ D * (2 : ℝ) ^ u) :
    a ≤ b * (2 : ℝ) ^ ((u : ℝ) / (D : ℝ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hrhs : b ^ D * (2 : ℝ) ^ u = (b * (2 : ℝ) ^ ((u : ℝ) / (D : ℝ))) ^ D := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((u : ℝ) / (D : ℝ))), ← Real.rpow_mul h2pos.le]
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [div_mul_cancel₀ _ hDne, Real.rpow_natCast]
  rw [hrhs] at h
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt (by positivity) hD.ne'
  linarith

/-- Convert `blockCertOk ... = true` into the real inequalities
`1 / blockLambda ≤ 2^(u / D)` and `blockY / blockLambda ≤ 2^(w / D)`. -/
lemma blockCertOk_implies_bounds {r c_num c_den rp rq sp sq n t D u w : ℕ}
    (hr : 1 ≤ r) (hc_num : 0 < c_num) (hc_den : 0 < c_den) (hrq : 0 < rq) (hsq : 0 < sq) (hD : 0 < D)
    (hc_eq : (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r = (c_num : ℝ) / (c_den : ℝ))
    (hcert : blockCertOk c_num c_den rp rq sp sq n t D u w = true) :
    (1 : ℝ) / blockLambda r n t ((rp : ℝ) / (rq : ℝ)) ≤ (2 : ℝ) ^ ((u : ℝ) / (D : ℝ)) ∧
    blockY n t ((sp : ℝ) / (sq : ℝ)) / blockLambda r n t ((rp : ℝ) / (rq : ℝ)) ≤
      (2 : ℝ) ^ ((w : ℝ) / (D : ℝ)) := by
  unfold blockCertOk at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨h1, h2⟩ := hcert
  set m := min t (n - t)
  have hL_eq : blockLambda r n t ((rp : ℝ) / (rq : ℝ)) =
      ((c_num : ℝ) ^ n * (sphereSumNat n t rp rq : ℝ)) / ((c_den : ℝ) ^ n * (rq : ℝ) ^ m) := by
    unfold blockLambda
    rw [hc_eq, ← sphereSumNat_div_eq hrq, div_pow]
    ring
  have hY_eq : blockY n t ((sp : ℝ) / (sq : ℝ)) =
      (sphereSumNat n t sp sq : ℝ) / (sq : ℝ) ^ m := by
    unfold blockY
    exact (sphereSumNat_div_eq hsq).symm
  have hL_pos : 0 < blockLambda r n t ((rp : ℝ) / (rq : ℝ)) := blockLambda_pos hr (by positivity)
  have hdenL_pos : (0 : ℝ) < (c_num : ℝ) ^ n * (sphereSumNat n t rp rq : ℝ) := by
    have hnum_pos : (0 : ℝ) < (c_den : ℝ) ^ n * (rq : ℝ) ^ m := by positivity
    rw [hL_eq, div_pos_iff_of_pos_right hnum_pos] at hL_pos
    exact hL_pos
  constructor
  · have h1R : ((c_den : ℝ) ^ n * (rq : ℝ) ^ m) ^ D ≤
        ((c_num : ℝ) ^ n * (sphereSumNat n t rp rq : ℝ)) ^ D * (2 : ℝ) ^ u := by
      exact_mod_cast h1
    have hle := real_le_mul_rpow_of_nat_pow (by positivity) hdenL_pos hD h1R
    rw [hL_eq, one_div, inv_div, div_le_iff₀ hdenL_pos]
    linarith
  · have h2R : ((sphereSumNat n t sp sq : ℝ) * ((c_den : ℝ) ^ n * (rq : ℝ) ^ m)) ^ D ≤
        ((sq : ℝ) ^ m * ((c_num : ℝ) ^ n * (sphereSumNat n t rp rq : ℝ))) ^ D * (2 : ℝ) ^ w := by
      exact_mod_cast h2
    have hdenY_pos : (0 : ℝ) < (sq : ℝ) ^ m * ((c_num : ℝ) ^ n * (sphereSumNat n t rp rq : ℝ)) := by
      positivity
    have hle := real_le_mul_rpow_of_nat_pow (by positivity) hdenY_pos hD h2R
    have hratio : blockY n t ((sp : ℝ) / (sq : ℝ)) / blockLambda r n t ((rp : ℝ) / (rq : ℝ)) =
        ((sphereSumNat n t sp sq : ℝ) * ((c_den : ℝ) ^ n * (rq : ℝ) ^ m)) /
          ((sq : ℝ) ^ m * ((c_num : ℝ) ^ n * (sphereSumNat n t rp rq : ℝ))) := by
      rw [hY_eq, hL_eq]; field_simp [hdenL_pos.ne']
    rw [hratio, div_le_iff₀ hdenY_pos]
    linarith

/-- Cast an `IsBqCode` across `N₁ = N₂`. -/
private lemma isBqCode_cast {q N₁ N₂ : ℕ} (h : N₁ = N₂) {C : Finset (Word N₁)}
    (hC : IsBqCode q N₁ C) :
    IsBqCode q N₂ (C.image (fun (x : Word N₁) (j : Fin N₂) => x (j.cast h.symm))) ∧
    (C.image (fun (x : Word N₁) (j : Fin N₂) => x (j.cast h.symm))).card = C.card := by
  subst h
  have himg : C.image (fun (x : Word N₁) (j : Fin N₁) => x (j.cast rfl)) = C := by
    ext x; simp
  rw [himg]
  exact ⟨hC, rfl⟩

/-- Master all-`N` theorem from base-2 block certificates (covers both `B_{2r}` and `B_{2r - 1}`!). -/
theorem allN_of_base2_blockCerts
    {r q_code c_num c_den rp rq sp sq n0 t0 K D eL0 eY0 : ℕ}
    (hr : 2 ≤ r) (hq : q_code = 2 * r ∨ q_code = 2 * r - 1)
    (hc_num : 0 < c_num) (hc_den : 0 < c_den) (hrq : 0 < rq) (hsq : 0 < sq) (hD : 0 < D)
    (hn0 : 0 < n0) (ht0 : t0 ≤ n0) (hK : n0 ≤ 2 ^ K)
    (ρ : AngleLaw)
    (hc1 : 0 ≤ cosMoment ρ 1) (hcz : ∀ k, 2 ≤ k → k ≤ r → cosMoment ρ k = 0)
    (hc_eq : (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r = (c_num : ℝ) / (c_den : ℝ))
    (hr_le : (rp : ℝ) / (rq : ℝ) ≤ ((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) ^ 2)
    (hs_ge : 4 * (cosMoment ρ 1) ^ 2 ≤ (sp : ℝ) / (sq : ℝ))
    (β C_const : ℝ) (hC_pos : 0 < C_const)
    (heL0 : (eL0 : ℝ) = (r : ℝ) * β * (n0 : ℝ))
    (heY0 : (eY0 : ℝ) = (q_code : ℝ) * β * (n0 : ℝ))
    (hbig : blockCertOk c_num c_den rp rq sp sq n0 t0 1 eL0 eY0 = true)
    (ts us ws : Fin K → ℕ) (hts : ∀ b : Fin K, ts b ≤ 2 ^ b.val)
    (hrem : ∀ b : Fin K, blockCertOk c_num c_den rp rq sp sq (2 ^ b.val) (ts b) D (us b) (ws b) = true)
    (hconst1 : ((2 * (r : ℝ) ^ 2) ^ r) *
      (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) ≤
      C_const ^ r)
    (hconst2 : (2 * (if q_code = 2 * r then (Nat.factorial r : ℝ) ^ 2
        else (Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ))) *
      (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) ≤
      C_const ^ q_code)
    (N : ℕ) (C : Finset (Word N)) (hC : IsBqCode q_code N C) :
    (C.card : ℝ) ≤ C_const * (2 : ℝ) ^ (β * (N : ℝ)) := by
  let blocks := fullBlockList n0 t0 K ts N
  have hsumN : blockLenSum blocks = N := (blockLenSum_eq blocks).trans (fullBlockList_sum hn0 hK ts N)
  have hvalid : ∀ b ∈ blocks, b.2 ≤ b.1 := fullBlockList_valid ht0 ts hts N
  obtain ⟨hC', hcard'⟩ := isBqCode_cast hsumN.symm hC
  let C' : Finset (Word (blockLenSum blocks)) :=
    C.image (fun (x : Word N) (j : Fin (blockLenSum blocks)) => x (j.cast hsumN))
  let L := blocksPhaseLawRaw ρ blocks hvalid
  have hK_nn : ∀ D_vec, (∀ j, |D_vec j| ≤ (r : ℤ)) → 0 ≤ phaseKernel L D_vec :=
    fun D_vec hDr => (blocksPhaseLawRaw_restricted ρ hc1 hcz blocks hvalid D_vec hDr).1
  have hEven : KernelEven (phaseKernel L) := blocksPhaseLawRaw_kernelEven ρ blocks hvalid
  set Supp := Fintype.piFinset (fun _ : Fin (blockLenSum blocks) => ({-1, 0, 1} : Finset ℤ))
  have hSupp_bd : ∀ D_vec ∈ Supp, ∀ j, |D_vec j| ≤ (r : ℤ) := by
    intro D_vec hD j
    have hj := Fintype.mem_piFinset.mp hD j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h <;> rw [h] <;> simp <;> omega
  have hSupp : ∀ p ∈ (Fintype.piFinset (fun _ : Fin r => C') ×ˢ Fintype.piFinset (fun _ : Fin r => C')),
      phaseKernel L (tupleDiff p.1 p.2) ≠ 0 → tupleDiff p.1 p.2 ∈ Supp := by
    intro p _ hne
    rw [Fintype.mem_piFinset]
    intro j
    have hbd := tupleDiff_abs_le p.1 p.2 j
    have hnot2 : ¬ 2 ≤ (tupleDiff p.1 p.2 j).natAbs := by
      intro h2
      exact hne ((blocksPhaseLawRaw_restricted ρ hc1 hcz blocks hvalid _ (tupleDiff_abs_le p.1 p.2)).2 ⟨j, h2⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  -- Compute exact `phaseLambda L r` and `∑_{D ∈ Supp} phaseKernel L D`, then bound via `blockCertOk`.
  have hL_eq : phaseLambda L r =
      (blocks.map (fun b => blockLambda r b.1 b.2 (((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) ^ 2))).prod :=
    blocksPhaseLawRaw_lambda ρ (by omega) hcz blocks hvalid
  have hY_eq : ∑ D_vec ∈ Supp, phaseKernel L D_vec =
      (blocks.map (fun b => blockY b.1 b.2 (4 * (cosMoment ρ 1) ^ 2))).prod :=
    blocksPhaseLawRaw_sum_pm1 ρ blocks hvalid
  have hL_ge : (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod ≤ phaseLambda L r := by
    rw [hL_eq]
    have hmono : ∀ l : List (ℕ × ℕ),
        (l.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod ≤
        (l.map (fun b => blockLambda r b.1 b.2 (((2 * (r : ℝ) / ((r : ℝ) + 1)) * cosMoment ρ 1) ^ 2))).prod := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_le_mul (blockLambda_mono (by positivity) hr_le) ih
            (List.prod_nonneg (fun x hx => by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
              exact (blockLambda_pos (by omega) (by positivity)).le))
            ((blockLambda_pos (by omega) (by positivity)).le)
    exact hmono blocks
  have hY_le : ∑ D_vec ∈ Supp, phaseKernel L D_vec ≤
      (blocks.map (fun b => blockY b.1 b.2 ((sp : ℝ) / (sq : ℝ)))).prod := by
    rw [hY_eq]
    have hmono : ∀ l : List (ℕ × ℕ),
        (l.map (fun b => blockY b.1 b.2 (4 * (cosMoment ρ 1) ^ 2))).prod ≤
        (l.map (fun b => blockY b.1 b.2 ((sp : ℝ) / (sq : ℝ)))).prod := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_le_mul (blockY_mono (by positivity) hs_ge) ih
            (List.prod_nonneg (fun x hx => by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
              exact (blockY_pos (by positivity)).le))
            ((blockY_pos (by positivity)).le)
    exact hmono blocks
  have hL_prod_pos : 0 < (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod :=
    List.prod_pos (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact blockLambda_pos (by omega) (by positivity))
  have hL_pos : 0 < phaseLambda L r := lt_of_lt_of_le hL_prod_pos hL_ge
  -- Bound `(1 / Λ) / 2^(r * β * N)` and `(Y / Λ) / 2^(q_code * β * N)` via `prod_base2RemBlocks_le`!
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hbig_b := blockCertOk_implies_bounds (r := r) (by omega) hc_num hc_den hrq hsq (by decide) hc_eq hbig
  simp only [Nat.cast_one, div_one, heL0, heY0] at hbig_b
  -- Normalized per-block ratios:
  let f1 : ℕ × ℕ → ℝ := fun b =>
    ((1 : ℝ) / blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ))) / (2 : ℝ) ^ ((r : ℝ) * β * (b.1 : ℝ))
  let f2 : ℕ × ℕ → ℝ := fun b =>
    (blockY b.1 b.2 ((sp : ℝ) / (sq : ℝ)) / blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ))) /
      (2 : ℝ) ^ ((q_code : ℝ) * β * (b.1 : ℝ))
  have hf1_nn : ∀ x, 0 ≤ f1 x := fun x =>
    div_nonneg (div_nonneg zero_le_one (blockLambda_pos (by omega) (by positivity)).le) (by positivity)
  have hf2_nn : ∀ x, 0 ≤ f2 x := fun x =>
    div_nonneg (div_nonneg (blockY_pos (by positivity)).le (blockLambda_pos (by omega) (by positivity)).le)
      (by positivity)
  have hf1_big : f1 (n0, t0) ≤ 1 := by
    dsimp [f1]; rw [div_le_one (by positivity)]; exact hbig_b.1
  have hf2_big : f2 (n0, t0) ≤ 1 := by
    dsimp [f2]; rw [div_le_one (by positivity)]; exact hbig_b.2
  have hf1_rem : ∀ b : Fin K,
      max 1 (f1 (2 ^ b.val, ts b)) ≤
        (2 : ℝ) ^ (max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) := by
    intro b
    have hrb := (blockCertOk_implies_bounds (r := r) (by omega) hc_num hc_den hrq hsq hD hc_eq (hrem b)).1
    apply max_le
    · calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)
    · dsimp [f1]
      have hcast : ((2 ^ b.val : ℕ) : ℝ) = (2 ^ b.val : ℝ) := by push_cast; rfl
      rw [hcast]
      calc ((1 : ℝ) / blockLambda r (2 ^ b.val) (ts b) ((rp : ℝ) / (rq : ℝ))) /
              (2 : ℝ) ^ ((r : ℝ) * β * (2 ^ b.val : ℝ))
          ≤ (2 : ℝ) ^ ((us b : ℝ) / (D : ℝ)) / (2 : ℝ) ^ ((r : ℝ) * β * (2 ^ b.val : ℝ)) := by
            exact div_le_div_of_nonneg_right hrb (by positivity)
        _ = (2 : ℝ) ^ ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ)) :=
            (Real.rpow_sub h2pos _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  have hf2_rem : ∀ b : Fin K,
      max 1 (f2 (2 ^ b.val, ts b)) ≤
        (2 : ℝ) ^ (max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) := by
    intro b
    have hrb := (blockCertOk_implies_bounds (r := r) (by omega) hc_num hc_den hrq hsq hD hc_eq (hrem b)).2
    apply max_le
    · calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)
    · dsimp [f2]
      have hcast : ((2 ^ b.val : ℕ) : ℝ) = (2 ^ b.val : ℝ) := by push_cast; rfl
      rw [hcast]
      calc (blockY (2 ^ b.val) (ts b) ((sp : ℝ) / (sq : ℝ)) /
              blockLambda r (2 ^ b.val) (ts b) ((rp : ℝ) / (rq : ℝ))) /
              (2 : ℝ) ^ ((q_code : ℝ) * β * (2 ^ b.val : ℝ))
          ≤ (2 : ℝ) ^ ((ws b : ℝ) / (D : ℝ)) / (2 : ℝ) ^ ((q_code : ℝ) * β * (2 ^ b.val : ℝ)) := by
            exact div_le_div_of_nonneg_right hrb (by positivity)
        _ = (2 : ℝ) ^ ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ)) :=
            (Real.rpow_sub h2pos _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  -- Relate `(blocks.map f1).prod` to `(1 / Λ_prod) / 2^(r * β * N)` and similarly for `f2`.
  have hprod_pow : ∀ (c : ℝ) (l : List (ℕ × ℕ)),
      (l.map (fun b => (2 : ℝ) ^ (c * (b.1 : ℝ)))).prod = (2 : ℝ) ^ (c * ((l.map Prod.fst).sum : ℝ)) := by
    intro c l; induction l with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add, mul_add]
        rw [ih, Real.rpow_add h2pos]
  have hprod_div : ∀ (g h : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)),
      (l.map (fun b => g b / h b)).prod = (l.map g).prod / (l.map h).prod := by
    intro g h l; induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.prod_cons, ih]; ring
  have hinv_L : 1 / phaseLambda L r ≤
      (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) *
        (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ)) := by
    have h1 : 1 / phaseLambda L r ≤
        1 / (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod :=
      one_div_le_one_div_of_le hL_prod_pos hL_ge
    have hprod_f1 : (blocks.map f1).prod =
        (1 / (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod) /
          (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ)) := by
      have h1_prod : (blocks.map (fun b => (1 : ℝ) / blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod =
          1 / (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod := by
        rw [hprod_div]; simp
      dsimp [f1]
      rw [hprod_div, h1_prod, hprod_pow ((r : ℝ) * β) blocks, ← blockLenSum_eq, hsumN]
    have hle_f1 : (blocks.map f1).prod ≤
        (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) := by
      dsimp [blocks, fullBlockList]
      rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      have hrep_le : f1 (n0, t0) ^ (N / n0) ≤ 1 := pow_le_one₀ (hf1_nn _) hf1_big
      have hrem_le : ((base2RemBlocks K ts (N % n0)).map f1).prod ≤
          ∏ b : Fin K, (2 : ℝ) ^ (max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) := by
        calc ((base2RemBlocks K ts (N % n0)).map f1).prod
            ≤ ∏ b : Fin K, max 1 (f1 (2 ^ b.val, ts b)) := prod_base2RemBlocks_le f1 hf1_nn K ts (N % n0)
          _ ≤ ∏ b : Fin K, (2 : ℝ) ^ (max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) := by
              gcongr with b _
              exact hf1_rem b
      rw [← Real.rpow_sum_of_pos h2pos] at hrem_le
      have hrem_nn : 0 ≤ ((base2RemBlocks K ts (N % n0)).map f1).prod :=
        List.prod_nonneg (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hf1_nn y)
      calc f1 (n0, t0) ^ (N / n0) * ((base2RemBlocks K ts (N % n0)).map f1).prod
          ≤ 1 * (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) :=
            mul_le_mul hrep_le hrem_le hrem_nn zero_le_one
        _ = _ := one_mul _
    rw [hprod_f1, div_le_iff₀ (by positivity)] at hle_f1
    exact h1.trans hle_f1
  have hY_over_L : (∑ D_vec ∈ Supp, phaseKernel L D_vec) / phaseLambda L r ≤
      (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) *
        (2 : ℝ) ^ ((q_code : ℝ) * β * (N : ℝ)) := by
    have h1 : (∑ D_vec ∈ Supp, phaseKernel L D_vec) / phaseLambda L r ≤
        (blocks.map (fun b => blockY b.1 b.2 ((sp : ℝ) / (sq : ℝ)))).prod /
          (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod := by
      have hY_nn : 0 ≤ ∑ D_vec ∈ Supp, phaseKernel L D_vec :=
        Finset.sum_nonneg (fun D_vec hD => hK_nn D_vec (hSupp_bd D_vec hD))
      calc (∑ D_vec ∈ Supp, phaseKernel L D_vec) / phaseLambda L r
          ≤ (blocks.map (fun b => blockY b.1 b.2 ((sp : ℝ) / (sq : ℝ)))).prod / phaseLambda L r :=
            div_le_div_of_nonneg_right hY_le hL_pos.le
        _ ≤ _ := div_le_div_of_nonneg_left
            (List.prod_nonneg (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact (blockY_pos (by positivity)).le))
            hL_prod_pos hL_ge
    have hprod_f2 : (blocks.map f2).prod =
        ((blocks.map (fun b => blockY b.1 b.2 ((sp : ℝ) / (sq : ℝ)))).prod /
          (blocks.map (fun b => blockLambda r b.1 b.2 ((rp : ℝ) / (rq : ℝ)))).prod) /
          (2 : ℝ) ^ ((q_code : ℝ) * β * (N : ℝ)) := by
      dsimp [f2]
      rw [hprod_div, hprod_div, hprod_pow ((q_code : ℝ) * β) blocks, ← blockLenSum_eq, hsumN]
    have hle_f2 : (blocks.map f2).prod ≤
        (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) := by
      dsimp [blocks, fullBlockList]
      rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      have hrep_le : f2 (n0, t0) ^ (N / n0) ≤ 1 := pow_le_one₀ (hf2_nn _) hf2_big
      have hrem_le : ((base2RemBlocks K ts (N % n0)).map f2).prod ≤
          ∏ b : Fin K, (2 : ℝ) ^ (max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) := by
        calc ((base2RemBlocks K ts (N % n0)).map f2).prod
            ≤ ∏ b : Fin K, max 1 (f2 (2 ^ b.val, ts b)) := prod_base2RemBlocks_le f2 hf2_nn K ts (N % n0)
          _ ≤ ∏ b : Fin K, (2 : ℝ) ^ (max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) := by
              gcongr with b _
              exact hf2_rem b
      rw [← Real.rpow_sum_of_pos h2pos] at hrem_le
      have hrem_nn : 0 ≤ ((base2RemBlocks K ts (N % n0)).map f2).prod :=
        List.prod_nonneg (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hf2_nn y)
      calc f2 (n0, t0) ^ (N / n0) * ((base2RemBlocks K ts (N % n0)).map f2).prod
          ≤ 1 * (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - (q_code : ℝ) * β * (2 ^ b.val : ℝ))) :=
            mul_le_mul hrep_le hrem_le hrem_nn zero_le_one
        _ = _ := one_mul _
    rw [hprod_f2, div_le_iff₀ (by positivity)] at hle_f2
    exact h1.trans hle_f2
  -- Finish via `bq_even_dichotomy` or `bq_odd_dichotomy` with `α = 1 / 2`!
  have hcard_eq : (C'.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard'
  have hfinish_pow : ∀ {k : ℕ}, 0 < k → (C.card : ℝ) ^ k ≤ (C_const * (2 : ℝ) ^ (β * (N : ℝ))) ^ k →
      (C.card : ℝ) ≤ C_const * (2 : ℝ) ^ (β * (N : ℝ)) := by
    intro k hk hpow
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) hk.ne'
    linarith
  rcases hq with rfl | rfl
  · have hdich := bq_even_dichotomy hr L hC' hK_nn hEven Supp hSupp_bd hSupp (α := 1 / 2)
      (by norm_num) (by norm_num)
    rw [hcard_eq] at hdich
    rcases hdich with hbr1 | hbr2
    · apply hfinish_pow (k := r) (by omega)
      have h1 : (C.card : ℝ) ^ r ≤ ((2 * (r : ℝ) ^ 2) ^ r) * (1 / phaseLambda L r) := by
        have hbase : (r : ℝ) ^ 2 / (1 / 2 : ℝ) = 2 * (r : ℝ) ^ 2 := by ring
        rw [hbase] at hbr1
        rw [mul_one_div, le_div_iff₀ hL_pos]; exact hbr1
      calc (C.card : ℝ) ^ r
          ≤ ((2 * (r : ℝ) ^ 2) ^ r) *
              ((2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) *
                (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left hinv_L (by positivity))
        _ = (((2 * (r : ℝ) ^ 2) ^ r) *
              (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ)))) *
              (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ)) := by ring
        _ ≤ C_const ^ r * (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst1 (by positivity)
        _ = (C_const * (2 : ℝ) ^ (β * (N : ℝ))) ^ r := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (β * (N : ℝ))), ← Real.rpow_mul h2pos.le]; congr 2; ring
    · apply hfinish_pow (k := 2 * r) (by omega)
      simp only [ite_true] at hconst2
      have h2 : (C.card : ℝ) ^ (2 * r) ≤
          (2 * (Nat.factorial r : ℝ) ^ 2) * ((∑ D_vec ∈ Supp, phaseKernel L D_vec) / phaseLambda L r) := by
        have hbase : (Nat.factorial r : ℝ) ^ 2 / (1 - 1 / 2 : ℝ) = 2 * (Nat.factorial r : ℝ) ^ 2 := by ring
        rw [hbase] at hbr2
        rw [mul_div_assoc', le_div_iff₀ hL_pos]; exact hbr2
      calc (C.card : ℝ) ^ (2 * r)
          ≤ (2 * (Nat.factorial r : ℝ) ^ 2) *
              ((2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - ((2 * r : ℕ) : ℝ) * β * (2 ^ b.val : ℝ))) *
                (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) * β * (N : ℝ))) :=
            h2.trans (mul_le_mul_of_nonneg_left hY_over_L (by positivity))
        _ = ((2 * (Nat.factorial r : ℝ) ^ 2) *
              (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - ((2 * r : ℕ) : ℝ) * β * (2 ^ b.val : ℝ)))) *
              (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) * β * (N : ℝ)) := by ring
        _ ≤ C_const ^ (2 * r) * (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) * β * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst2 (by positivity)
        _ = (C_const * (2 : ℝ) ^ (β * (N : ℝ))) ^ (2 * r) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (β * (N : ℝ))), ← Real.rpow_mul h2pos.le]; congr 2; ring
  · have hdich := bq_odd_dichotomy hr L hC' hK_nn hEven Supp hSupp_bd hSupp (α := 1 / 2)
      (by norm_num) (by norm_num)
    rw [hcard_eq] at hdich
    rcases hdich with hbr1 | hbr2
    · apply hfinish_pow (k := r) (by omega)
      have h1 : (C.card : ℝ) ^ r ≤ ((2 * (r : ℝ) ^ 2) ^ r) * (1 / phaseLambda L r) := by
        have hbase : (r : ℝ) ^ 2 / (1 / 2 : ℝ) = 2 * (r : ℝ) ^ 2 := by ring
        rw [hbase] at hbr1
        rw [mul_one_div, le_div_iff₀ hL_pos]; exact hbr1
      calc (C.card : ℝ) ^ r
          ≤ ((2 * (r : ℝ) ^ 2) ^ r) *
              ((2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ))) *
                (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left hinv_L (by positivity))
        _ = (((2 * (r : ℝ) ^ 2) ^ r) *
              (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((us b : ℝ) / (D : ℝ) - (r : ℝ) * β * (2 ^ b.val : ℝ)))) *
              (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ)) := by ring
        _ ≤ C_const ^ r * (2 : ℝ) ^ ((r : ℝ) * β * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst1 (by positivity)
        _ = (C_const * (2 : ℝ) ^ (β * (N : ℝ))) ^ r := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (β * (N : ℝ))), ← Real.rpow_mul h2pos.le]; congr 2; ring
    · apply hfinish_pow (k := 2 * r - 1) (by omega)
      have hne : 2 * r - 1 ≠ 2 * r := by omega
      simp only [hne, ite_false] at hconst2
      have h2 : (C.card : ℝ) ^ (2 * r - 1) ≤
          (2 * (Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ)) *
            ((∑ D_vec ∈ Supp, phaseKernel L D_vec) / phaseLambda L r) := by
        have hbase : (Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) / (1 - 1 / 2 : ℝ) =
            2 * (Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ) := by ring
        rw [hbase] at hbr2
        rw [mul_div_assoc', le_div_iff₀ hL_pos]; exact hbr2
      calc (C.card : ℝ) ^ (2 * r - 1)
          ≤ (2 * (Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ)) *
              ((2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - ((2 * r - 1 : ℕ) : ℝ) * β * (2 ^ b.val : ℝ))) *
                (2 : ℝ) ^ (((2 * r - 1 : ℕ) : ℝ) * β * (N : ℝ))) :=
            h2.trans (mul_le_mul_of_nonneg_left hY_over_L (by positivity))
        _ = ((2 * ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ))) *
              (2 : ℝ) ^ (∑ b : Fin K, max (0 : ℝ) ((ws b : ℝ) / (D : ℝ) - ((2 * r - 1 : ℕ) : ℝ) * β * (2 ^ b.val : ℝ)))) *
              (2 : ℝ) ^ (((2 * r - 1 : ℕ) : ℝ) * β * (N : ℝ)) := by ring
        _ ≤ C_const ^ (2 * r - 1) * (2 : ℝ) ^ (((2 * r - 1 : ℕ) : ℝ) * β * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst2 (by positivity)
        _ = (C_const * (2 : ℝ) ^ (β * (N : ℝ))) ^ (2 * r - 1) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (β * (N : ℝ))), ← Real.rpow_mul h2pos.le]; congr 2; ring

/-! ## Angle distributions -/
/-- `K_6` rational & `K_8` globally optimal angle law: `(2/3) δ_{π/6} + (1/3) δ_{π/2}`. -/
def k8OptAngleLaw : AngleLaw where
  ι := Fin 2
  w := ![2 / 3, 1 / 3]
  a := ![Real.pi / 6, Real.pi / 2]
  hw_nn := by intro i; fin_cases i <;> norm_num
  hw_sum := by rw [Fin.sum_univ_two]; norm_num

lemma k8OptAngleLaw_moments :
    cosMoment k8OptAngleLaw 1 = Real.sqrt 3 / 3 ∧
    cosMoment k8OptAngleLaw 2 = 0 ∧
    cosMoment k8OptAngleLaw 3 = 0 ∧
    cosMoment k8OptAngleLaw 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cosMoment k8OptAngleLaw; rw [Fin.sum_univ_two]; dsimp
    simp only [Nat.cast_one, one_mul, Real.cos_pi_div_six, Real.cos_pi_div_two]; ring
  · unfold cosMoment k8OptAngleLaw; rw [Fin.sum_univ_two]; dsimp
    rw [show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi_div_three, Real.cos_pi]; norm_num
  · unfold cosMoment k8OptAngleLaw; rw [Fin.sum_univ_two]; dsimp
    rw [show (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring,
      show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      Real.cos_pi_div_two, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
  · unfold cosMoment k8OptAngleLaw; rw [Fin.sum_univ_two]; dsimp
    rw [show (4 : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 3 by ring,
      show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_two_pi]; norm_num

/-- `K_6` Golden Pentagon angle law: `(1/√5) δ_0 + (1 - 1/√5) δ_{2π/5}`. -/
def k6GoldenPentagonLaw : AngleLaw where
  ι := Fin 2
  w := ![1 / Real.sqrt 5, 1 - 1 / Real.sqrt 5]
  a := ![0, 2 * Real.pi / 5]
  hw_nn := by
    intro i; fin_cases i
    · dsimp; positivity
    · have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2 : 1 / Real.sqrt 5 ≤ 1 := (div_le_one (by positivity)).mpr h1
      dsimp; linarith
  hw_sum := by rw [Fin.sum_univ_two]; dsimp; ring

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h5 : Real.cos (5 * (2 * Real.pi / 5)) = 1 := by
    rw [show 5 * (2 * Real.pi / 5) = 2 * Real.pi by ring, Real.cos_two_pi]
  set x := Real.cos (2 * Real.pi / 5)
  have hcheb : Real.cos (5 * (2 * Real.pi / 5)) = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
    have h2 : Real.cos (2 * (2 * Real.pi / 5)) = 2 * x ^ 2 - 1 := Real.cos_two_mul _
    have h3 : Real.cos (3 * (2 * Real.pi / 5)) = 4 * x ^ 3 - 3 * x := Real.cos_three_mul _
    have h4 : Real.cos (4 * (2 * Real.pi / 5)) = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
      rw [show 4 * (2 * Real.pi / 5) = 2 * (2 * (2 * Real.pi / 5)) by ring, Real.cos_two_mul, h2]; ring
    have ha := Real.cos_add (4 * (2 * Real.pi / 5)) (2 * Real.pi / 5)
    have hs := Real.cos_sub (4 * (2 * Real.pi / 5)) (2 * Real.pi / 5)
    rw [show 4 * (2 * Real.pi / 5) + 2 * Real.pi / 5 = 5 * (2 * Real.pi / 5) by ring] at ha
    rw [show 4 * (2 * Real.pi / 5) - 2 * Real.pi / 5 = 3 * (2 * Real.pi / 5) by ring] at hs
    have : Real.cos (5 * (2 * Real.pi / 5)) = 2 * Real.cos (4 * (2 * Real.pi / 5)) * x - Real.cos (3 * (2 * Real.pi / 5)) := by linarith
    rw [this, h4, h3]; ring
  have hpoly : (x - 1) * (4 * x ^ 2 + 2 * x - 1) ^ 2 = 0 := by linarith
  have hx_lt1 : x < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  have hx_pos : 0 < x := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  have hquad : 4 * x ^ 2 + 2 * x - 1 = 0 := by
    rcases mul_eq_zero.mp hpoly with h1 | h2
    · linarith
    · exact sq_eq_zero_iff.mp h2
  have hsq : (4 * x + 1) ^ 2 = 5 := by linarith
  have h4x1 : 4 * x + 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * x + 1), hsq]
  linarith

lemma k6GoldenPentagonLaw_moments :
    cosMoment k6GoldenPentagonLaw 1 = (Real.sqrt 5 - 1) / 2 ∧
    cosMoment k6GoldenPentagonLaw 2 = 0 ∧
    cosMoment k6GoldenPentagonLaw 3 = 0 := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc := cos_two_pi_div_five
  refine ⟨?_, ?_, ?_⟩
  · unfold cosMoment k6GoldenPentagonLaw; rw [Fin.sum_univ_two]; dsimp
    simp only [Nat.cast_one, one_mul, mul_zero, Real.cos_zero, hc]
    field_simp [hs5_pos.ne']; nlinarith [hs5_sq]
  · unfold cosMoment k6GoldenPentagonLaw; rw [Fin.sum_univ_two]; dsimp
    simp only [mul_zero, Real.cos_zero, Real.cos_two_mul, hc]
    field_simp [hs5_pos.ne']; nlinarith [hs5_sq]
  · unfold cosMoment k6GoldenPentagonLaw; rw [Fin.sum_univ_two]; dsimp
    simp only [mul_zero, Real.cos_zero, Real.cos_three_mul, hc]
    field_simp [hs5_pos.ne']; nlinarith [hs5_sq]

lemma sqrt5_bounds :
    (22360679 : ℝ) / 10000000 < Real.sqrt 5 ∧ Real.sqrt 5 < (22360680 : ℝ) / 10000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

-- Helper to lift `2^q_num ≤ (rhs / lhs)^q_den` from `decide`.
private lemma mul_rpow_le_of_nat_pow {lhs rhs : ℝ} {e d : ℕ}
    (_hlhs : 0 < lhs) (hrhs : 0 < rhs) (hd : 0 < d)
    (h : lhs ^ d * (2 : ℝ) ^ e ≤ rhs ^ d) :
    lhs * (2 : ℝ) ^ ((e : ℝ) / (d : ℝ)) ≤ rhs := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hlhs_pow : (lhs * (2 : ℝ) ^ ((e : ℝ) / (d : ℝ))) ^ d = lhs ^ d * (2 : ℝ) ^ e := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((e : ℝ) / (d : ℝ))), ← Real.rpow_mul h2pos.le]
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [div_mul_cancel₀ _ hdne, Real.rpow_natCast]
  rw [← hlhs_pow] at h
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt hrhs.le hd.ne'
  linarith

-- Helper to extract `blockCertOk` for element `b : Fin K` from `blockCertListOk ... rows = true`.
private lemma blockCertListOk_get {c_num c_den rp rq sp sq D : ℕ}
    {rows : List (ℕ × ℕ × ℕ × ℕ)} (h : blockCertListOk c_num c_den rp rq sp sq D rows = true)
    {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ rows) :
    blockCertOk c_num c_den rp rq sp sq x.1 x.2.1 D x.2.2.1 x.2.2.2 = true := by
  unfold blockCertListOk at h
  exact List.all_eq_true.mp h x hx

/-- Every binary `B_6` code satisfies `|C| ≤ 64 * 2^((153 / 500) * N)`. -/
theorem b6Code_card_le_k6_gp (N : ℕ) (C : Finset (Word N)) (hC : IsBqCode 6 N C) :
    (C.card : ℝ) ≤ 64 * (2 : ℝ) ^ ((153 / 500 : ℝ) * (N : ℝ)) := by
  let ts : Fin 12 → ℕ := ![0, 1, 1, 4, 6, 11, 19, 34, 65, 128, 253, 502]
  let us : Fin 12 → ℕ := ![2, 3, 5, 8, 15, 29, 58, 117, 235, 470, 939, 1879]
  let ws : Fin 12 → ℕ := ![2, 4, 8, 16, 31, 60, 119, 237, 471, 941, 1881, 3759]
  have hs5 := sqrt5_bounds
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply allN_of_base2_blockCerts (r := 3) (q_code := 6) (c_num := 5) (c_den := 16)
    (rp := 859423) (rq := 1000000) (sp := 1527865) (sq := 1000000) (n0 := 4000) (t0 := 976) (K := 12) (D := 1)
    (eL0 := 3672) (eY0 := 7344) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k6GoldenPentagonLaw (by rw [k6GoldenPentagonLaw_moments.1]; linarith [hs5.1])
    (fun k hk2 hkr => by
      interval_cases k
      · exact k6GoldenPentagonLaw_moments.2.1
      · exact k6GoldenPentagonLaw_moments.2.2)
    (by norm_num [Nat.choose])
    (by rw [k6GoldenPentagonLaw_moments.1]; nlinarith [hs5.2, hs5_sq])
    (by rw [k6GoldenPentagonLaw_moments.1]; nlinarith [hs5.1, hs5_sq])
    (153 / 500) 64 (by norm_num) (by norm_num) (by norm_num) k6_gp_b6_big ts us ws
    (by intro b; fin_cases b <;> decide)
    (by intro b; exact blockCertListOk_get (x := (2 ^ b.val, ts b, us b, ws b)) k6_gp_b6_rem (by fin_cases b <;> decide))
    ?_ ?_ N C hC
  · have hsum : ∑ b : Fin 12, max (0 : ℝ) ((us b : ℝ) / 1 - 3 * (153 / 500 : ℝ) * (2 ^ b.val : ℝ)) =
        (2271 : ℝ) / 500 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, us,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (5832 : ℕ) ^ 500 * 2 ^ 2271 ≤ (64 ^ 3) ^ 500 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 5832) (rhs := 262144) (e := 2271) (d := 500)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    simpa [show ((2 * (3 : ℝ) ^ 2) ^ 3) = 5832 by norm_num, show (64 : ℝ) ^ 3 = 262144 by norm_num] using h
  · have hsum : ∑ b : Fin 12, max (0 : ℝ) ((ws b : ℝ) / 1 - 6 * (153 / 500 : ℝ) * (2 ^ b.val : ℝ)) =
        (2927 : ℝ) / 250 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, ws,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (72 : ℕ) ^ 250 * 2 ^ 2927 ≤ (64 ^ 6) ^ 250 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 72) (rhs := 68719476736) (e := 2927) (d := 250)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    convert h using 1 <;> norm_num [Nat.factorial]

/-- Every binary `B_5` code satisfies `|C| ≤ 32 * 2^((359 / 1000) * N)`. -/
theorem b5Code_card_le_k6_gp (N : ℕ) (C : Finset (Word N)) (hC : IsBqCode 5 N C) :
    (C.card : ℝ) ≤ 32 * (2 : ℝ) ^ ((359 / 1000 : ℝ) * (N : ℝ)) := by
  let ts : Fin 12 → ℕ := ![0, 1, 1, 4, 4, 7, 12, 23, 43, 84, 165, 327]
  let us : Fin 12 → ℕ := ![2, 3, 5, 8, 17, 34, 68, 136, 275, 550, 1101, 2205]
  let ws : Fin 12 → ℕ := ![2, 4, 8, 16, 30, 59, 116, 231, 460, 919, 1836, 3669]
  have hs5 := sqrt5_bounds
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply allN_of_base2_blockCerts (r := 3) (q_code := 5) (c_num := 5) (c_den := 16)
    (rp := 859423) (rq := 1000000) (sp := 1527865) (sq := 1000000) (n0 := 4000) (t0 := 640) (K := 12) (D := 1)
    (eL0 := 4308) (eY0 := 7180) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k6GoldenPentagonLaw (by rw [k6GoldenPentagonLaw_moments.1]; linarith [hs5.1])
    (fun k hk2 hkr => by
      interval_cases k
      · exact k6GoldenPentagonLaw_moments.2.1
      · exact k6GoldenPentagonLaw_moments.2.2)
    (by norm_num [Nat.choose])
    (by rw [k6GoldenPentagonLaw_moments.1]; nlinarith [hs5.2, hs5_sq])
    (by rw [k6GoldenPentagonLaw_moments.1]; nlinarith [hs5.1, hs5_sq])
    (359 / 1000) 32 (by norm_num) (by norm_num) (by norm_num) k6_gp_b5_big ts us ws
    (by intro b; fin_cases b <;> decide)
    (by intro b; exact blockCertListOk_get (x := (2 ^ b.val, ts b, us b, ws b)) k6_gp_b5_rem (by fin_cases b <;> decide))
    ?_ ?_ N C hC
  · have hsum : ∑ b : Fin 12, max (0 : ℝ) ((us b : ℝ) / 1 - 3 * (359 / 1000 : ℝ) * (2 ^ b.val : ℝ)) =
        (2461 : ℝ) / 1000 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, us,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (5832 : ℕ) ^ 1000 * 2 ^ 2461 ≤ (32 ^ 3) ^ 1000 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 5832) (rhs := 32768) (e := 2461) (d := 1000)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    simpa [show ((2 * (3 : ℝ) ^ 2) ^ 3) = 5832 by norm_num, show (32 : ℝ) ^ 3 = 32768 by norm_num] using h
  · have hsum : ∑ b : Fin 12, max (0 : ℝ) ((ws b : ℝ) / 1 - 5 * (359 / 1000 : ℝ) * (2 ^ b.val : ℝ)) =
        (1751 : ℝ) / 200 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, ws,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [show (5 : ℕ) ≠ 2 * 3 by decide, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (24 : ℕ) ^ 200 * 2 ^ 1751 ≤ (32 ^ 5) ^ 200 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 24) (rhs := 33554432) (e := 1751) (d := 200)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    convert h using 1 <;> norm_num [Nat.factorial]

/-- Every binary `B_8` code satisfies `|C| ≤ 512 * 2^((63 / 250) * N)`. -/
theorem b8Code_card_le_k8_tight (N : ℕ) (C : Finset (Word N)) (hC : IsBqCode 8 N C) :
    (C.card : ℝ) ≤ 512 * (2 : ℝ) ^ ((63 / 250 : ℝ) * (N : ℝ)) := by
  let ts : Fin 13 → ℕ := ![0, 1, 1, 3, 6, 14, 27, 47, 89, 173, 341, 677, 1349]
  let us : Fin 13 → ℕ := ![2, 3, 6, 10, 18, 33, 64, 129, 258, 516, 1032, 2064, 4128]
  let ws : Fin 13 → ℕ := ![2, 5, 8, 17, 33, 66, 130, 259, 517, 1033, 2065, 4128, 8254]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply allN_of_base2_blockCerts (r := 4) (q_code := 8) (c_num := 35) (c_den := 128)
    (rp := 64) (rq := 75) (sp := 4) (sq := 3) (n0 := 8000) (t0 := 2628) (K := 13) (D := 1)
    (eL0 := 8064) (eY0 := 16128) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k8OptAngleLaw (by rw [k8OptAngleLaw_moments.1]; positivity)
    (fun k hk2 hkr => by
      interval_cases k
      · exact k8OptAngleLaw_moments.2.1
      · exact k8OptAngleLaw_moments.2.2.1
      · exact k8OptAngleLaw_moments.2.2.2)
    (by norm_num [Nat.choose])
    (by rw [k8OptAngleLaw_moments.1]; nlinarith [hs3])
    (by rw [k8OptAngleLaw_moments.1]; nlinarith [hs3])
    (63 / 250) 512 (by norm_num) (by norm_num) (by norm_num) k8_b8_63_big ts us ws
    (by intro b; fin_cases b <;> decide)
    (by intro b; exact blockCertListOk_get (x := (2 ^ b.val, ts b, us b, ws b)) k8_b8_63_rem (by fin_cases b <;> decide))
    ?_ ?_ N C hC
  · have hsum : ∑ b : Fin 13, max (0 : ℝ) ((us b : ℝ) / 1 - 4 * (63 / 250 : ℝ) * (2 ^ b.val : ℝ)) =
        (1062 : ℝ) / 125 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, us,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (32 ^ 4 : ℕ) ^ 125 * 2 ^ 1062 ≤ (512 ^ 4) ^ 125 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 32 ^ 4) (rhs := 512 ^ 4) (e := 1062) (d := 125)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    simpa [show ((2 * (4 : ℝ) ^ 2) ^ 4) = (32 : ℝ) ^ 4 by norm_num] using h
  · have hsum : ∑ b : Fin 13, max (0 : ℝ) ((ws b : ℝ) / 1 - 8 * (63 / 250 : ℝ) * (2 ^ b.val : ℝ)) =
        (1041 : ℝ) / 125 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, ws,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (1152 : ℕ) ^ 125 * 2 ^ 1041 ≤ (512 ^ 8) ^ 125 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 1152) (rhs := 512 ^ 8) (e := 1041) (d := 125)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    convert h using 1; norm_num [Nat.factorial]

/-- Every binary `B_7` code satisfies `|C| ≤ 64 * 2^((71 / 250) * N)`. -/
theorem b7Code_card_le_k8 (N : ℕ) (C : Finset (Word N)) (hC : IsBqCode 7 N C) :
    (C.card : ℝ) ≤ 64 * (2 : ℝ) ^ ((71 / 250 : ℝ) * (N : ℝ)) := by
  let ts : Fin 12 → ℕ := ![0, 1, 1, 3, 6, 10, 18, 32, 62, 120, 237, 471]
  let us : Fin 12 → ℕ := ![2, 3, 6, 10, 18, 36, 71, 145, 290, 581, 1163, 2326]
  let ws : Fin 12 → ℕ := ![2, 5, 8, 17, 33, 65, 129, 256, 510, 1018, 2035, 4068]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply allN_of_base2_blockCerts (r := 4) (q_code := 7) (c_num := 35) (c_den := 128)
    (rp := 64) (rq := 75) (sp := 4) (sq := 3) (n0 := 4000) (t0 := 916) (K := 12) (D := 1)
    (eL0 := 4544) (eY0 := 7952) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k8OptAngleLaw (by rw [k8OptAngleLaw_moments.1]; positivity)
    (fun k hk2 hkr => by
      interval_cases k
      · exact k8OptAngleLaw_moments.2.1
      · exact k8OptAngleLaw_moments.2.2.1
      · exact k8OptAngleLaw_moments.2.2.2)
    (by norm_num [Nat.choose])
    (by rw [k8OptAngleLaw_moments.1]; nlinarith [hs3])
    (by rw [k8OptAngleLaw_moments.1]; nlinarith [hs3])
    (71 / 250) 64 (by norm_num) (by norm_num) (by norm_num) k8_b7_71_big ts us ws
    (by intro b; fin_cases b <;> decide)
    (by intro b; exact blockCertListOk_get (x := (2 ^ b.val, ts b, us b, ws b)) k8_b7_71_rem (by fin_cases b <;> decide))
    ?_ ?_ N C hC
  · have hsum : ∑ b : Fin 12, max (0 : ℝ) ((us b : ℝ) / 1 - 4 * (71 / 250 : ℝ) * (2 ^ b.val : ℝ)) =
        (99 : ℝ) / 25 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, us,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (32 ^ 4 : ℕ) ^ 25 * 2 ^ 99 ≤ (64 ^ 4) ^ 25 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 32 ^ 4) (rhs := 64 ^ 4) (e := 99) (d := 25)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    simpa [show ((2 * (4 : ℝ) ^ 2) ^ 4) = (32 : ℝ) ^ 4 by norm_num] using h
  · have hsum : ∑ b : Fin 12, max (0 : ℝ) ((ws b : ℝ) / 1 - 7 * (71 / 250 : ℝ) * (2 ^ b.val : ℝ)) =
        (2319 : ℝ) / 250 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, ws,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    simp only [show (7 : ℕ) ≠ 2 * 4 by decide, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    rw [hsum]
    have hpow : (288 : ℕ) ^ 250 * 2 ^ 2319 ≤ (64 ^ 7) ^ 250 := by decide +kernel
    have h := mul_rpow_le_of_nat_pow (lhs := 288) (rhs := 64 ^ 7) (e := 2319) (d := 250)
      (by norm_num) (by norm_num) (by decide) (by exact_mod_cast hpow)
    convert h using 1; norm_num [Nat.factorial]

end BinarySums.Proof
end

namespace BinarySums

theorem bounds : Bounds :=
  ⟨Proof.b5Code_card_le_k6_gp, Proof.b6Code_card_le_k6_gp,
    Proof.b7Code_card_le_k8, Proof.b8Code_card_le_k8_tight⟩

#print axioms bounds

end BinarySums
