/-
Simultaneous real and p-adic approximation on self-similar sets

Let K be the attractor of finitely many maps x ↦ ax + b with a, b rational and 0 < |a| < 1. Suppose K contains at least two points.

Choose a finite set S of primes. Suppose some composition using every map at least once has slope of p-adic absolute value 1 for every p in S.

Then the fixed points of nonempty finite compositions are dense in K × ∏_{p∈S} ℚₚ under the diagonal embedding.

---

Given any point of K and any target in each chosen p-adic field, one
rational fixed point can approximate all these targets simultaneously
to arbitrary precision.

Here |a| is the ordinary absolute value. The attractor K is the nonempty
compact subset of ℝ equal to the union of its images under the maps.
The images may overlap. The slope condition holds automatically if no
prime in S divides a numerator or denominator of any slope in lowest terms.

A composition is written with the outermost map first. Its slope is the
product of its constituent slopes. For a nonzero rational slope, p-adic
absolute value 1 is equivalent to p-adic valuation zero.

Related work

L. Fishman and D. Simmons, Intrinsic approximation for fractals defined
by rational iterated function systems, §4, and J. Schleischitz, On
intrinsic and extrinsic rational approximation to Cantor sets, Theorem
4.3, discuss rational points and ultimately periodic addresses.
https://arxiv.org/abs/1208.2089
https://arxiv.org/abs/1812.10689

M. Javaheri, Dynamics of semigroup actions of linear fractional
transformations (revised), §7, studies fixed-point density for two
affine generators acting on the real line.
https://arxiv.org/abs/2612.11996

For the single-prime boundedness and density dichotomy see release 15.
https://github.com/John-Colvin/By-The-Numbers/blob/main/Results/15-PadicDichotomy.lean

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Separation.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace PeriodicAffine

open Set

variable {J : ℕ}

def f (r c : Fin J → ℚ) (j : Fin J) (x : ℝ) : ℝ := (r j : ℝ) * x + (c j : ℝ)

def slope (r : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 1
  | j :: w => r j * slope r w

def shift (r c : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 0
  | j :: w => r j * shift r c w + c j

def fixedPoint (r c : Fin J → ℚ) (v : List (Fin J)) : ℚ :=
  shift r c v / (1 - slope r v)

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]

def jointPeriodicPoints (K : Set ℝ) (r c : Fin J → ℚ) : Set (K × (∀ a, ℚ_[p a])) :=
  {z | ∃ w : List (Fin J), w ≠ [] ∧ (fixedPoint r c w : ℝ) = z.1.val ∧
    ∀ a, (fixedPoint r c w : ℚ_[p a]) = z.2 a}

def WeakApproximation : Prop :=
  ∀ (J : ℕ) (r c : Fin J → ℚ) (K : Set ℝ),
    (∀ j, r j ≠ 0) → (∀ j, |r j| < 1) →
    IsCompact K → K.Nonempty → ¬ K.Subsingleton →
    (∀ j, MapsTo (f r c j) K K) →
    (∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x) →
    ∀ (ι : Type*) [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime],
    Function.Injective p →
    (∃ u : List (Fin J), (∀ j, j ∈ u) ∧ ∀ a, padicValRat (p a) (slope r u) = 0) →
    Dense (jointPeriodicPoints p K r c)

end PeriodicAffine

/-! ## Proofs -/

namespace PeriodicAffine

variable {J : ℕ}

def eval (r c : Fin J → ℚ) : List (Fin J) → ℝ → ℝ
  | [], x => x
  | j :: w, x => f r c j (eval r c w x)

def evalQ (r c : Fin J → ℚ) : List (Fin J) → ℚ → ℚ
  | [], y => y
  | j :: w, y => r j * evalQ r c w y + c j

variable {r c : Fin J → ℚ}

theorem eval_cast (w : List (Fin J)) (y : ℚ) :
    eval r c w (y : ℝ) = (evalQ r c w y : ℝ) := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [eval, evalQ, f, ih]; push_cast; ring

theorem eval_eq (w : List (Fin J)) (x : ℝ) :
    eval r c w x = (slope r w : ℝ) * x + (shift r c w : ℝ) := by
  induction w with
  | nil => simp [eval, slope, shift]
  | cons j w ih => simp only [eval, slope, shift, f, ih]; push_cast; ring

theorem evalQ_eq (w : List (Fin J)) (y : ℚ) :
    evalQ r c w y = slope r w * y + shift r c w := by
  induction w with
  | nil => simp [evalQ, slope, shift]
  | cons j w ih => simp only [evalQ, slope, shift, ih]; ring

theorem eval_append (u v : List (Fin J)) (x : ℝ) :
    eval r c (u ++ v) x = eval r c u (eval r c v x) := by
  induction u with
  | nil => rfl
  | cons j u ih => simp only [List.cons_append, eval, ih]

theorem slope_append (u v : List (Fin J)) :
    slope r (u ++ v) = slope r u * slope r v := by
  induction u with
  | nil => simp [slope]
  | cons j u ih => simp only [List.cons_append, slope, ih]; ring

theorem eval_sub (w : List (Fin J)) (x x' : ℝ) :
    eval r c w x - eval r c w x' = (slope r w : ℝ) * (x - x') := by
  rw [eval_eq, eval_eq]; ring

theorem abs_slope_le_one (hr : ∀ j, |r j| < 1) (w : List (Fin J)) :
    |slope r w| ≤ 1 := by
  induction w with
  | nil => simp [slope]
  | cons j w ih =>
      rw [slope, abs_mul]
      calc |r j| * |slope r w| ≤ 1 * 1 :=
            mul_le_mul (hr j).le ih (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem abs_slope_lt_one (hr : ∀ j, |r j| < 1) {w : List (Fin J)} (hw : w ≠ []) :
    |slope r w| < 1 := by
  obtain ⟨j, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [slope, abs_mul]
  calc |r j| * |slope r w'| ≤ |r j| * 1 :=
        mul_le_mul_of_nonneg_left (abs_slope_le_one hr w') (abs_nonneg _)
    _ = |r j| := mul_one _
    _ < 1 := hr j

theorem slope_ne_zero (hr0 : ∀ j, r j ≠ 0) (w : List (Fin J)) : slope r w ≠ 0 := by
  induction w with
  | nil => simp [slope]
  | cons j w ih => rw [slope]; exact mul_ne_zero (hr0 j) ih

theorem evalQ_fixedPoint {v : List (Fin J)} (hv : slope r v ≠ 1) :
    evalQ r c v (fixedPoint r c v) = fixedPoint r c v := by
  have h : (1 : ℚ) - slope r v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  rw [evalQ_eq, fixedPoint]
  field_simp
  ring

def blockPow (v : List (Fin J)) : ℕ → List (Fin J)
  | 0 => []
  | k + 1 => blockPow v k ++ v

theorem slope_blockPow (v : List (Fin J)) (k : ℕ) :
    slope r (blockPow v k) = slope r v ^ k := by
  induction k with
  | zero => simp [blockPow, slope]
  | succ k ih => rw [blockPow, slope_append, ih, pow_succ]

theorem eval_blockPow_fixed {v : List (Fin J)} {y : ℝ} (hy : eval r c v y = y) (k : ℕ) :
    eval r c (blockPow v k) y = y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blockPow, eval_append, hy, ih]

def centre (r c : Fin J → ℚ) (j : Fin J) : ℚ := c j / (1 - r j)

theorem evalQ_common_centre {w : List (Fin J)} {z : ℚ}
    (hz : ∀ j ∈ w, r j * z + c j = z) : evalQ r c w z = z := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [evalQ, ih (fun k hk => hz k (by simp [hk]))]
    exact hz j (by simp)

theorem fixedPoint_eq_common_centre (hcontract : ∀ j, |r j| < 1)
    (hcentre : ∀ i j, centre r c i = centre r c j)
    (j : Fin J) {w : List (Fin J)} (hw : w ≠ []) :
    fixedPoint r c w = centre r c j := by
  have hr1 (i : Fin J) : r i ≠ 1 := by intro h; simpa [h] using hcontract i
  have hzfix : evalQ r c w (centre r c j) = centre r c j := by
    apply evalQ_common_centre
    intro i _
    rw [← hcentre i j]
    unfold centre
    field_simp [sub_ne_zero.mpr (Ne.symm (hr1 i))]
    ring
  have hs1 : slope r w ≠ 1 := by
    intro h
    have hlt := abs_slope_lt_one hcontract hw
    simp [h] at hlt
  have hf := evalQ_fixedPoint (c := c) hs1
  rw [evalQ_eq] at hzfix hf
  have he : (slope r w - 1) * (fixedPoint r c w - centre r c j) = 0 := by
    nlinarith [hzfix, hf]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hs1))

end PeriodicAffine

namespace PeriodicAffine

@[ext] structure UnitAffine (R : Type*) [CommRing R] where
  slope : Rˣ
  shift : R

namespace UnitAffine

variable {R : Type*} [CommRing R]

instance : One (UnitAffine R) := ⟨⟨1, 0⟩⟩
instance : Mul (UnitAffine R) := ⟨fun f g => ⟨f.slope * g.slope,
  (f.slope : R) * g.shift + f.shift⟩⟩
instance : Inv (UnitAffine R) := ⟨fun f => ⟨f.slope⁻¹, -(↑(f.slope⁻¹) : R) * f.shift⟩⟩

@[simp] theorem one_slope : (1 : UnitAffine R).slope = 1 := rfl
@[simp] theorem one_shift : (1 : UnitAffine R).shift = 0 := rfl
@[simp] theorem mul_slope (f g : UnitAffine R) : (f * g).slope = f.slope * g.slope := rfl
@[simp] theorem mul_shift (f g : UnitAffine R) :
    (f * g).shift = (f.slope : R) * g.shift + f.shift := rfl
@[simp] theorem inv_slope (f : UnitAffine R) : f⁻¹.slope = f.slope⁻¹ := rfl
@[simp] theorem inv_shift (f : UnitAffine R) : f⁻¹.shift = -(↑(f.slope⁻¹) : R) * f.shift := rfl

instance : Group (UnitAffine R) where
  mul_assoc f g h := by ext <;> simp [mul_assoc]; ring
  one_mul f := by ext <;> simp
  mul_one f := by ext <;> simp
  inv_mul_cancel f := by ext <;> simp

def coeffEquiv : UnitAffine R ≃ Rˣ × R where
  toFun f := (f.slope, f.shift)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [TopologicalSpace R] : TopologicalSpace (UnitAffine R) :=
  TopologicalSpace.induced coeffEquiv inferInstance

def coeffHomeomorph [TopologicalSpace R] : UnitAffine R ≃ₜ Rˣ × R :=
  coeffEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

theorem continuous_slope [TopologicalSpace R] :
    Continuous (fun f : UnitAffine R => f.slope) :=
  continuous_fst.comp coeffHomeomorph.continuous

theorem continuous_shift [TopologicalSpace R] :
    Continuous (fun f : UnitAffine R => f.shift) :=
  continuous_snd.comp coeffHomeomorph.continuous

theorem continuous_mk [TopologicalSpace R] :
    Continuous (fun x : Rˣ × R => (⟨x.1, x.2⟩ : UnitAffine R)) :=
  coeffHomeomorph.symm.continuous

instance [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalGroup (UnitAffine R) where
  continuous_mul := by
    change Continuous (fun x : UnitAffine R × UnitAffine R =>
      (⟨x.1.slope * x.2.slope,
        (x.1.slope : R) * x.2.shift + x.1.shift⟩ : UnitAffine R))
    exact continuous_mk.comp <|
      ((continuous_slope.comp continuous_fst).mul
        (continuous_slope.comp continuous_snd)).prodMk
      (((Units.continuous_val.comp (continuous_slope.comp continuous_fst)).mul
        (continuous_shift.comp continuous_snd)).add
        (continuous_shift.comp continuous_fst))
  continuous_inv := by
    change Continuous (fun f : UnitAffine R =>
      (⟨f.slope⁻¹, -(↑(f.slope⁻¹) : R) * f.shift⟩ : UnitAffine R))
    exact continuous_mk.comp <| continuous_slope.inv.prodMk
      ((Units.continuous_val.comp continuous_slope.inv).neg.mul continuous_shift)

instance [TopologicalSpace R] [T1Space R] [IsTopologicalRing R] [CompactSpace R] :
    CompactSpace (UnitAffine R) := coeffHomeomorph.symm.compactSpace

def translation (t : R) : UnitAffine R := ⟨1, t⟩

@[simp] theorem translation_slope (t : R) : (translation t).slope = 1 := rfl
@[simp] theorem translation_shift (t : R) : (translation t).shift = t := rfl

theorem commutator_eq_translation (f g : UnitAffine R) :
    f * g * f⁻¹ * g⁻¹ =
      translation ((1 - (g.slope : R)) * f.shift - (1 - (f.slope : R)) * g.shift) := by
  ext
  · simp [translation, mul_comm]
  · simp only [mul_shift, mul_slope, inv_slope, inv_shift, Units.val_mul,
      translation_shift]
    have hf : (f.slope : R) * (↑(f.slope⁻¹) : R) = 1 := f.slope.val_inv
    have hg : (g.slope : R) * (↑(g.slope⁻¹) : R) = 1 := g.slope.val_inv
    calc
      _ = (-(g.slope : R) * g.shift) *
          ((f.slope : R) * (↑(f.slope⁻¹) : R)) * (↑(g.slope⁻¹) : R) +
        (-(g.slope : R) * f.shift) * ((f.slope : R) * (↑(f.slope⁻¹) : R)) +
        (f.slope : R) * g.shift + f.shift := by ring
      _ = _ := by
        rw [hf]
        simp only [mul_one]
        calc
          _ = -g.shift * ((g.slope : R) * (↑(g.slope⁻¹) : R)) -
            (g.slope : R) * f.shift + (f.slope : R) * g.shift + f.shift := by ring
          _ = _ := by rw [hg]; ring

variable [TopologicalSpace R] [T1Space R] [IsTopologicalRing R] [CompactSpace R]

theorem positive_closure_eq_group_closure (s : Set (UnitAffine R)) :
    closure (Submonoid.closure s : Set (UnitAffine R)) =
      closure (Subgroup.closure s : Set (UnitAffine R)) :=
  closure_submonoidClosure_eq_closure_subgroupClosure s

theorem commutator_mem_positive_closure {s : Set (UnitAffine R)}
    {f g : UnitAffine R} (hf : f ∈ s) (hg : g ∈ s) :
    translation ((1 - (g.slope : R)) * f.shift - (1 - (f.slope : R)) * g.shift)
      ∈ closure (Submonoid.closure s : Set (UnitAffine R)) := by
  rw [positive_closure_eq_group_closure, ← commutator_eq_translation]
  apply subset_closure
  exact (Subgroup.closure s).mul_mem
    ((Subgroup.closure s).mul_mem
      ((Subgroup.closure s).mul_mem (Subgroup.subset_closure hf) (Subgroup.subset_closure hg))
      ((Subgroup.closure s).inv_mem (Subgroup.subset_closure hf)))
    ((Subgroup.closure s).inv_mem (Subgroup.subset_closure hg))

end UnitAffine
end PeriodicAffine

namespace PeriodicAffine.UnitAffine

open Set

variable {R : Type*} [CommRing R] {A : Type*}

def word (F : A → UnitAffine R) : List A → UnitAffine R
  | [] => 1
  | a :: w => F a * word F w

theorem word_append (F : A → UnitAffine R) (u v : List A) :
    word F (u ++ v) = word F u * word F v := by
  induction u with
  | nil => simp [word]
  | cons a u ih => simp [word, ih, mul_assoc]

theorem mem_positive_iff_word (F : A → UnitAffine R) (g : UnitAffine R) :
    g ∈ Submonoid.closure (range F) ↔ ∃ w : List A, word F w = g := by
  constructor
  · intro hg
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨a, rfl⟩ := hg
      exact ⟨[a], by simp [word]⟩
    | one => exact ⟨[], rfl⟩
    | mul f g _ _ hf hg =>
      obtain ⟨u, rfl⟩ := hf
      obtain ⟨v, rfl⟩ := hg
      exact ⟨u ++ v, word_append F u v⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact (Submonoid.closure (range F)).one_mem
    | cons a w ih =>
      exact (Submonoid.closure (range F)).mul_mem
        (Submonoid.subset_closure (mem_range_self a)) ih

variable [TopologicalSpace R] [T1Space R] [IsTopologicalRing R] [CompactSpace R]

theorem mem_prefixed_positive_closure {s : Set (UnitAffine R)}
    {h g : UnitAffine R} (hh : h ∈ Submonoid.closure s)
    (hg : g ∈ closure (Submonoid.closure s : Set (UnitAffine R))) :
    g ∈ closure ((fun k => h * k) '' (Submonoid.closure s : Set (UnitAffine R))) := by
  let H := (Subgroup.closure s).topologicalClosure
  have hhH : h ∈ H := by
    change _ ∈ closure (Subgroup.closure s : Set (UnitAffine R))
    rw [← positive_closure_eq_group_closure]
    exact subset_closure hh
  have hgH : g ∈ H := by
    change _ ∈ closure (Subgroup.closure s : Set (UnitAffine R))
    rw [← positive_closure_eq_group_closure]
    exact hg
  have hcoset : h⁻¹ * g ∈ closure (Submonoid.closure s : Set (UnitAffine R)) := by
    rw [positive_closure_eq_group_closure, ← Subgroup.topologicalClosure_coe]
    exact H.mul_mem (H.inv_mem hhH) hgH
  have hcont : Continuous (fun k : UnitAffine R => h * k) := continuous_const.mul continuous_id
  have he := mem_closure_image hcont.continuousAt hcoset
  simpa only [mul_inv_cancel_left] using he

theorem mem_prefixed_word_closure (F : A → UnitAffine R)
    (u : List A) {g : UnitAffine R}
    (hg : g ∈ closure (Submonoid.closure (range F) : Set (UnitAffine R))) :
    g ∈ closure (range (fun v : List A => word F (u ++ v))) := by
  have hh := (mem_positive_iff_word F (word F u)).mpr ⟨u, rfl⟩
  apply closure_mono ?_ (mem_prefixed_positive_closure hh hg)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨v, rfl⟩ := (mem_positive_iff_word F k).mp hk
  exact ⟨v, word_append F u v⟩

end PeriodicAffine.UnitAffine

namespace PeriodicAffine.UnitAffine

open Set

variable {R : Type*} [CommRing R] [TopologicalSpace R]
    {ι : Type*} {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalDivisionRing (K i)]

def fieldFixedPoint (φ : ∀ i, R →+* K i) (g : UnitAffine R) : ∀ i, K i :=
  fun i => φ i g.shift / (1 - φ i (g.slope : R))

theorem continuousAt_fieldFixedPoint (φ : ∀ i, R →+* K i)
    (hφ : ∀ i, Continuous (φ i)) {g : UnitAffine R}
    (hg : ∀ i, φ i (g.slope : R) ≠ 1) :
    ContinuousAt (fieldFixedPoint φ) g := by
  apply continuousAt_pi.mpr
  intro i
  exact ((hφ i).comp continuous_shift).continuousAt.div
    (continuous_const.sub ((hφ i).comp (Units.continuous_val.comp continuous_slope))).continuousAt
    (sub_ne_zero.mpr (Ne.symm (hg i)))

variable [T1Space R] [IsTopologicalRing R] [CompactSpace R]

theorem fieldFixedPoint_mem_prefixed_nonempty_closure {A : Type*}
    (F : A → UnitAffine R) (u : List A)
    (φ : ∀ i, R →+* K i) (hφ : ∀ i, Continuous (φ i))
    {g : UnitAffine R} (hg : g ∈ closure (Submonoid.closure (range F) : Set (UnitAffine R)))
    (hregular : ∀ i, φ i (g.slope : R) ≠ 1) (hne : g ≠ 1) :
    fieldFixedPoint φ g ∈ closure
      {z : (∀ i, K i) | ∃ v : List A, u ++ v ≠ [] ∧
        fieldFixedPoint φ (word F (u ++ v)) = z} := by
  have : T1Space Rᵐᵒᵖ := MulOpposite.opHomeomorph.t1Space
  have : T1Space Rˣ := Units.isClosedEmbedding_embedProduct.toIsEmbedding.t1Space
  have : T1Space (UnitAffine R) := coeffHomeomorph.symm.t1Space
  have hprefix := mem_prefixed_word_closure F u hg
  have hopen : IsOpen ({1}ᶜ : Set (UnitAffine R)) := isClosed_singleton.isOpen_compl
  have hrestricted : g ∈ closure
      (({1}ᶜ : Set (UnitAffine R)) ∩ range (fun v : List A => word F (u ++ v))) :=
    hopen.inter_closure ⟨by simpa using hne, hprefix⟩
  have hcontinuous := continuousAt_fieldFixedPoint φ hφ hregular
  apply closure_mono ?_ (mem_closure_image hcontinuous hrestricted)
  rintro z ⟨k, ⟨hk, v, rfl⟩, rfl⟩
  refine ⟨v, ?_, rfl⟩
  intro he
  apply hk
  simp only [he, word, mem_singleton_iff]

end PeriodicAffine.UnitAffine

namespace PeriodicAffine

open scoped BigOperators

variable {J : ℕ} {r c : Fin J → ℚ}

theorem exists_word_counts (n : Fin J → ℕ) :
    ∃ w : List (Fin J), ∀ j, w.count j = n j := by
  let m : Multiset (Fin J) := ∑ j, Multiset.replicate (n j) j
  refine ⟨m.toList, fun j => ?_⟩
  rw [← Multiset.coe_count, Multiset.coe_toList]
  simp [m, Multiset.count_sum', Multiset.count_replicate]

theorem slope_valuation_counts {p : ℕ} [Fact p.Prime]
    (hr0 : ∀ j, r j ≠ 0) (w : List (Fin J)) :
    padicValRat p (slope r w) = ∑ j, (w.count j : ℤ) * padicValRat p (r j) := by
  have hlist : padicValRat p (slope r w) = (w.map (padicValRat p ∘ r)).sum := by
    induction w with
    | nil => simp [slope]
    | cons j w ih =>
      simp only [slope, padicValRat.mul (hr0 j) (slope_ne_zero hr0 w),
        List.map_cons, List.sum_cons, Function.comp_apply, ih]
  rw [hlist, Finset.sum_list_map_count]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hc : w.count j = 0 := List.count_eq_zero.mpr (by simpa using hj)
  simp [hc]

theorem exists_neutral_completion {ι : Type*} (p : ι → ℕ)
    [∀ i, Fact (p i).Prime] (hr0 : ∀ j, r j ≠ 0)
    (n : Fin J → ℕ) (hn : ∀ j, 0 < n j)
    (hbalance : ∀ i, ∑ j, (n j : ℤ) * padicValRat (p i) (r j) = 0)
    (hJ : 0 < J) (u : List (Fin J)) :
    ∃ v : List (Fin J), u ++ v ≠ [] ∧
      ∀ i, padicValRat (p i) (slope r (u ++ v)) = 0 := by
  let k := u.length + 1
  have hcount (j : Fin J) : u.count j < k * n j := by
    have hc := List.count_le_length (a := j) (l := u)
    have hn' : 1 ≤ n j := hn j
    have hm : k ≤ k * n j := by simpa using Nat.mul_le_mul_left k hn'
    dsimp [k] at hm ⊢
    omega
  obtain ⟨v, hv⟩ := exists_word_counts (fun j => k * n j - u.count j)
  have hc (j : Fin J) : (u ++ v).count j = k * n j := by
    rw [List.count_append, hv]
    exact Nat.add_sub_of_le (hcount j).le
  refine ⟨v, ?_, fun i => ?_⟩
  · intro he
    have h := hc ⟨0, hJ⟩
    rw [he] at h
    simp only [List.count_nil] at h
    have : 0 < k * n ⟨0, hJ⟩ := Nat.mul_pos (by dsimp [k]; omega) (hn _)
    omega
  · rw [slope_valuation_counts hr0]
    simp only [hc, Nat.cast_mul, mul_assoc, ← Finset.mul_sum, hbalance i, mul_zero]

theorem swap_difference_ne_zero (hr1 : ∀ j, r j ≠ 1) {i j : Fin J}
    (hij : centre r c i ≠ centre r c j) :
    (1 - r j) * c i - (1 - r i) * c j ≠ 0 := by
  intro h
  apply hij
  unfold centre
  apply (div_eq_div_iff (sub_ne_zero.mpr (Ne.symm (hr1 i)))
    (sub_ne_zero.mpr (Ne.symm (hr1 j)))).mpr
  nlinarith [h]

theorem swap_shift_difference (i j : Fin J) (v : List (Fin J)) :
    shift r c (i :: j :: v) - shift r c (j :: i :: v) =
      (1 - r j) * c i - (1 - r i) * c j := by
  simp only [shift]
  ring

theorem exists_neutral_pair {ι : Type*} (p : ι → ℕ)
    [∀ a, Fact (p a).Prime] (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1)
    (n : Fin J → ℕ) (hn : ∀ j, 0 < n j)
    (hbalance : ∀ a, ∑ j, (n j : ℤ) * padicValRat (p a) (r j) = 0)
    {i j : Fin J} (hij : centre r c i ≠ centre r c j) :
    ∃ F G : List (Fin J), F ≠ [] ∧ G ≠ [] ∧
      (∀ a, padicValRat (p a) (slope r F) = 0 ∧
        padicValRat (p a) (slope r G) = 0) ∧
      slope r F = slope r G ∧ fixedPoint r c F ≠ fixedPoint r c G := by
  have hne : i ≠ j := by intro h; exact hij (by rw [h])
  obtain ⟨v, hv⟩ := exists_word_counts
    (fun a => n a - (if a = i then 1 else 0) - (if a = j then 1 else 0))
  have hc (a : Fin J) : v.count a + (if a = i then 1 else 0) +
      (if a = j then 1 else 0) = n a := by
    by_cases hai : a = i
    · subst a
      rw [hv]
      simp only [ite_true, hne, ite_false]
      have := hn i
      omega
    · by_cases haj : a = j
      · subst a
        rw [hv]
        simp only [ite_true, Ne.symm hne, ite_false]
        have := hn j
        omega
      · rw [hv]
        simp [hai, haj]
  have hcF (a : Fin J) : (i :: j :: v).count a = n a := by
    simp only [List.count_cons, beq_iff_eq]
    have hi : (if i = a then 1 else 0 : ℕ) = (if a = i then 1 else 0) := by simp only [eq_comm]
    have hj : (if j = a then 1 else 0 : ℕ) = (if a = j then 1 else 0) := by simp only [eq_comm]
    rw [hi, hj]
    have := hc a
    omega
  have hcG (a : Fin J) : (j :: i :: v).count a = n a := by
    simp only [List.count_cons, beq_iff_eq]
    have hi : (if i = a then 1 else 0 : ℕ) = (if a = i then 1 else 0) := by simp only [eq_comm]
    have hj : (if j = a then 1 else 0 : ℕ) = (if a = j then 1 else 0) := by simp only [eq_comm]
    rw [hi, hj]
    have := hc a
    omega
  have hs : slope r (i :: j :: v) = slope r (j :: i :: v) := by simp [slope]; ring
  refine ⟨i :: j :: v, j :: i :: v, by simp, by simp, ?_, hs, ?_⟩
  · intro a
    constructor <;> rw [slope_valuation_counts hr0] <;>
      simpa only [hcF, hcG] using hbalance a
  · have hr1 (a : Fin J) : r a ≠ 1 := by intro h; simpa [h] using hcontract a
    have hT := swap_difference_ne_zero hr1 hij
    have hs1 : slope r (i :: j :: v) ≠ 1 := by
      intro h
      have hlt := abs_slope_lt_one hcontract (by simp : i :: j :: v ≠ [])
      simp [h] at hlt
    intro hfix
    unfold fixedPoint at hfix
    rw [← hs] at hfix
    have hd := sub_ne_zero.mpr (Ne.symm hs1)
    have hshift := mul_right_cancel₀ hd ((div_eq_div_iff hd hd).mp hfix)
    apply hT
    rw [← swap_shift_difference i j v, hshift, sub_self]

end PeriodicAffine

namespace PeriodicAffine

variable {J : ℕ} {r c : Fin J → ℚ}

theorem exists_integral_scaled_shifts (c : Fin J → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ b : Fin J → ℤ, ∀ j, (D : ℚ) * c j = b j := by
  let D := ∏ j, (c j).den
  have hD : 0 < D := Finset.prod_pos (fun j _ => (c j).den_pos)
  have hd (j : Fin J) : (c j).den ∣ D :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose k hk using hd
  refine ⟨D, hD, fun j => (k j : ℤ) * (c j).num, fun j => ?_⟩
  rw [hk j, Nat.cast_mul]
  calc
    _ = ((c j).den : ℚ) * (k j : ℚ) * ((c j).num / (c j).den) :=
      congrArg (fun q : ℚ => ((c j).den : ℚ) * (k j : ℚ) * q) (Rat.num_div_den (c j)).symm
    _ = _ := by push_cast; field_simp

variable {p : ℕ} [Fact p.Prime]

noncomputable def rationalUnit (a : ℚ) (ha : a ≠ 0) (hv : padicValRat p a = 0) : ℤ_[p]ˣ where
  val := ⟨(a : ℚ_[p]), by rw [PadicInt.mem_subring_iff, Padic.eq_padicNorm]; simp [padicNorm, ha, hv]⟩
  inv := ⟨((a⁻¹ : ℚ) : ℚ_[p]), by
    rw [PadicInt.mem_subring_iff, Padic.eq_padicNorm]
    simp [padicNorm, inv_ne_zero ha, padicValRat.inv, hv]⟩
  val_inv := by
    apply PadicInt.ext
    change (a : ℚ_[p]) * ((a⁻¹ : ℚ) : ℚ_[p]) = 1
    rw [Rat.cast_inv, mul_inv_cancel₀ (Rat.cast_ne_zero.mpr ha)]
  inv_val := by
    apply PadicInt.ext
    change ((a⁻¹ : ℚ) : ℚ_[p]) * (a : ℚ_[p]) = 1
    rw [Rat.cast_inv, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr ha)]

@[simp] theorem rationalUnit_coe (a : ℚ) (ha : a ≠ 0) (hv : padicValRat p a = 0) :
    ((rationalUnit a ha hv : ℤ_[p]) : ℚ_[p]) = a := rfl

variable {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]

noncomputable def diagonalRationalUnit (a : ℚ) (ha : a ≠ 0)
    (hv : ∀ i, padicValRat (p i) a = 0) : (∀ i, ℤ_[p i])ˣ where
  val i := rationalUnit a ha (hv i)
  inv i := ↑((rationalUnit a ha (hv i))⁻¹)
  val_inv := by funext i; exact (rationalUnit a ha (hv i)).val_inv
  inv_val := by funext i; exact (rationalUnit a ha (hv i)).inv_val

noncomputable def integralAlphabet (r : Fin J → ℚ) (b : Fin J → ℤ)
    (hr0 : ∀ j, r j ≠ 0) (hu : ∀ i j, padicValRat (p i) (r j) = 0) :
    Fin J → UnitAffine (∀ i, ℤ_[p i]) := fun j =>
  ⟨diagonalRationalUnit p (r j) (hr0 j) (fun i => hu i j), fun _ => b j⟩

noncomputable def localCoefficient (i : ι) : (∀ i, ℤ_[p i]) →+* ℚ_[p i] :=
  (PadicInt.subring (p i)).subtype.comp (Pi.evalRingHom (fun i => ℤ_[p i]) i)

theorem continuous_localCoefficient (i : ι) : Continuous (localCoefficient p i) :=
  continuous_subtype_val.comp (continuous_apply i)

@[simp] theorem alphabet_slope_coe (r : Fin J → ℚ) (b : Fin J → ℤ)
    (hr0 : ∀ j, r j ≠ 0) (hu : ∀ i j, padicValRat (p i) (r j) = 0)
    (j : Fin J) (i : ι) :
    localCoefficient p i ((integralAlphabet p r b hr0 hu j).slope : ∀ i, ℤ_[p i]) = r j := by
  exact rationalUnit_coe (r j) (hr0 j) (hu i j)

theorem word_slope_coe (r : Fin J → ℚ) (b : Fin J → ℤ)
    (hr0 : ∀ j, r j ≠ 0) (hu : ∀ i j, padicValRat (p i) (r j) = 0)
    (w : List (Fin J)) (i : ι) :
    localCoefficient p i ((UnitAffine.word (integralAlphabet p r b hr0 hu) w).slope : ∀ i, ℤ_[p i]) =
      (slope r w : ℚ_[p i]) := by
  induction w with
  | nil => simp [UnitAffine.word, slope]
  | cons j w ih =>
    simp only [UnitAffine.word, UnitAffine.mul_slope, Units.val_mul, map_mul,
      alphabet_slope_coe, ih, slope, Rat.cast_mul]

theorem word_shift_coe (r c : Fin J → ℚ) (b : Fin J → ℤ) (D : ℕ)
    (hb : ∀ j, (D : ℚ) * c j = b j)
    (hr0 : ∀ j, r j ≠ 0) (hu : ∀ i j, padicValRat (p i) (r j) = 0)
    (w : List (Fin J)) (i : ι) :
    localCoefficient p i (UnitAffine.word (integralAlphabet p r b hr0 hu) w).shift =
      ((D : ℚ) * shift r c w : ℚ_[p i]) := by
  induction w with
  | nil => simp [UnitAffine.word, shift]
  | cons j w ih =>
    have hj : localCoefficient p i (integralAlphabet p r b hr0 hu j).shift =
        ((D : ℚ) * c j : ℚ_[p i]) := by
      change (b j : ℚ_[p i]) = _
      have h := congrArg (fun q : ℚ => (q : ℚ_[p i])) (hb j)
      simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using h.symm
    simp only [UnitAffine.word, UnitAffine.mul_shift, map_add, map_mul,
      alphabet_slope_coe, ih, hj, shift, Rat.cast_mul, Rat.cast_add]
    ring

end PeriodicAffine

namespace PeriodicAffine

open Set

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]

theorem exists_nat_simultaneous_padic_bound (hp : Function.Injective p)
    (x : ∀ i, ℤ_[p i]) (n : ι → ℕ) :
    ∃ a : ℕ, ∀ i, ‖x i - a‖ ≤ (p i : ℝ) ^ (-(n i : ℤ)) := by
  classical
  let a : ι → ℕ := fun i => (x i).appr (n i)
  let m : ι → ℕ := fun i => p i ^ n i
  have hm : ∀ i ∈ (Finset.univ : Finset ι), m i ≠ 0 := by
    intro i _
    exact pow_ne_zero _ (Fact.out : (p i).Prime).ne_zero
  have hcop : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι) (fun i j => Nat.Coprime (m i) (m j)) := by
    intro i _ j _ hij
    exact Nat.coprime_pow_primes _ _ Fact.out Fact.out (fun he => hij (hp he))
  obtain ⟨z, hzall⟩ := Nat.chineseRemainderOfFinset a m Finset.univ hm hcop
  refine ⟨z, fun i => ?_⟩
  have hz : z ≡ a i [MOD m i] := hzall i (Finset.mem_univ i)
  have hd : ((p i : ℤ) ^ n i) ∣ (a i : ℤ) - (z : ℤ) := by
    simpa only [m, Nat.cast_pow] using Nat.modEq_iff_dvd.mp hz
  have hnorm : ‖((((a i : ℤ) - (z : ℤ)) : ℤ) : ℤ_[p i])‖ ≤ (p i : ℝ) ^ (-(n i : ℤ)) :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := p i) (n := n i)
      (k := (a i : ℤ) - (z : ℤ))).mpr hd
  have happr : ‖x i - (a i : ℤ_[p i])‖ ≤ (p i : ℝ) ^ (-(n i : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow]
    exact PadicInt.appr_spec _ _
  calc
    ‖x i - (z : ℤ_[p i])‖ =
      ‖(x i - (a i : ℤ_[p i])) + ((a i : ℤ_[p i]) - (z : ℤ_[p i]))‖ := by
        congr 1
        ring
    _ ≤ max ‖x i - (a i : ℤ_[p i])‖ ‖(a i : ℤ_[p i]) - (z : ℤ_[p i])‖ :=
      PadicInt.nonarchimedean _ _
    _ ≤ _ := max_le happr (by simpa only [Int.cast_sub, Int.cast_natCast] using hnorm)

theorem denseRange_diagonal_nat (hp : Function.Injective p) :
    DenseRange (fun n : ℕ => (fun i => (n : ℤ_[p i]))) := by
  classical
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  have hprecision : ∀ i, ∃ n : ℕ, (p i : ℝ) ^ (-(n : ℤ)) < ε := by
    intro i
    exact PadicInt.exists_pow_neg_lt (p i) hε
  choose n hn using hprecision
  obtain ⟨a, ha⟩ := exists_nat_simultaneous_padic_bound p hp x n
  refine ⟨a, (dist_pi_lt_iff hε).mpr (fun i => ?_)⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (ha i) (hn i)

theorem denseRange_diagonal_int (hp : Function.Injective p) :
    DenseRange (fun n : ℤ => (fun i => (n : ℤ_[p i]))) := by
  intro x
  apply closure_mono (s := Set.range (fun n : ℕ => (fun i => (n : ℤ_[p i]))))
    (t := Set.range (fun n : ℤ => (fun i => (n : ℤ_[p i])))) ?_
    (denseRange_diagonal_nat p hp x)
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simp⟩

end PeriodicAffine

namespace PeriodicAffine.UnitAffine

open Set

variable {R : Type*} [CommRing R]

def translationHom : Multiplicative R →* UnitAffine R where
  toFun t := translation t.toAdd
  map_one' := rfl
  map_mul' t u := by ext <;> simp [translation, add_comm]

theorem translation_zpow (t : R) (n : ℤ) :
    translation t ^ n = translation ((n : R) * t) := by
  have h := (translationHom.map_zpow (Multiplicative.ofAdd t) n).symm
  change translation t ^ n = translation ((Multiplicative.ofAdd t ^ n).toAdd) at h
  rw [toAdd_zpow] at h
  change translation t ^ n = translation (n • t) at h
  simpa only [zsmul_eq_mul] using h

theorem continuous_translation [TopologicalSpace R] :
    Continuous (translation : R → UnitAffine R) :=
  continuous_mk.comp (continuous_const.prodMk continuous_id)

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]

theorem commutator_ideal_mem_positive_closure (hp : Function.Injective p)
    {s : Set (UnitAffine (∀ i, ℤ_[p i]))} {f g : UnitAffine (∀ i, ℤ_[p i])}
    (hf : f ∈ s) (hg : g ∈ s) (t : ∀ i, ℤ_[p i]) :
    translation
      (((1 - (g.slope : ∀ i, ℤ_[p i])) * f.shift -
        (1 - (f.slope : ∀ i, ℤ_[p i])) * g.shift) * t)
      ∈ closure (Submonoid.closure s : Set (UnitAffine (∀ i, ℤ_[p i]))) := by
  let T : ∀ i, ℤ_[p i] := (1 - (g.slope : ∀ i, ℤ_[p i])) * f.shift -
    (1 - (f.slope : ∀ i, ℤ_[p i])) * g.shift
  let H := (Subgroup.closure s).topologicalClosure
  have hT : translation T ∈ H := by
    change translation T ∈ closure (Subgroup.closure s : Set (UnitAffine (∀ i, ℤ_[p i])))
    rw [← positive_closure_eq_group_closure]
    exact commutator_mem_positive_closure hf hg
  have hcont : Continuous (fun u : (∀ i, ℤ_[p i]) => translation (T * u)) :=
    continuous_translation.comp (continuous_const.mul continuous_id)
  have hclosed : IsClosed {u : (∀ i, ℤ_[p i]) | translation (T * u) ∈ H} :=
    (Subgroup.isClosed_topologicalClosure (Subgroup.closure s)).preimage hcont
  have hall : ∀ u : (∀ i, ℤ_[p i]), translation (T * u) ∈ H := by
    intro u
    refine DenseRange.induction_on (denseRange_diagonal_int p hp) u hclosed ?_
    intro n
    have hpow := H.zpow_mem hT n
    rw [translation_zpow] at hpow
    change translation (T * (n : ∀ i, ℤ_[p i])) ∈ H
    simpa only [mul_comm] using hpow
  have h := hall t
  change translation (T * t) ∈ closure (Submonoid.closure s : Set (UnitAffine (∀ i, ℤ_[p i])))
  rw [positive_closure_eq_group_closure, ← Subgroup.topologicalClosure_coe]
  exact h

end PeriodicAffine.UnitAffine

namespace PeriodicAffine.UnitAffine

open Set Filter
open scoped Topology

variable {R L : Type*} [CommRing R] [Field L]

theorem shift_pow_of_fixed (φ : R →+* L) (f : UnitAffine R) (z : L)
    (hz : φ f.shift = (1 - φ (f.slope : R)) * z) (m : ℕ) :
    φ (f ^ m).shift = (1 - φ ((f ^ m).slope : R)) * z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    simp only [mul_shift, mul_slope, Units.val_mul, map_add, map_mul, hz, ih]
    ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime]

theorem exists_target_element (hp : Function.Injective p)
    {s : Set (UnitAffine (∀ i, ℤ_[p i]))} {f g : UnitAffine (∀ i, ℤ_[p i])}
    (hf : f ∈ s) (hg : g ∈ s)
    (hT : ∀ i, localCoefficient p i
      ((1 - (g.slope : ∀ i, ℤ_[p i])) * f.shift -
        (1 - (f.slope : ∀ i, ℤ_[p i])) * g.shift) ≠ 0)
    (z : ∀ i, ℚ_[p i])
    (hz : ∀ i, localCoefficient p i f.shift =
      (1 - localCoefficient p i (f.slope : ∀ i, ℤ_[p i])) * z i)
    (hpow : ∀ m : ℕ, 0 < m → ∀ i,
      localCoefficient p i ((f ^ m).slope : ∀ i, ℤ_[p i]) ≠ 1)
    (q : ∀ i, ℚ_[p i]) :
    ∃ η : UnitAffine (∀ i, ℤ_[p i]),
      η ∈ closure (Submonoid.closure s : Set (UnitAffine (∀ i, ℤ_[p i]))) ∧
      (∀ i, localCoefficient p i (η.slope : ∀ i, ℤ_[p i]) ≠ 1) ∧
      η ≠ 1 ∧ fieldFixedPoint (localCoefficient p) η = q := by
  let T : ∀ i, ℤ_[p i] := (1 - (g.slope : ∀ i, ℤ_[p i])) * f.shift -
    (1 - (f.slope : ∀ i, ℤ_[p i])) * g.shift
  let δ (a : UnitAffine (∀ i, ℤ_[p i])) (i : ι) : ℚ_[p i] :=
    (1 - localCoefficient p i (a.slope : ∀ i, ℤ_[p i])) *
      (q i - z i) / localCoefficient p i T
  have hδ (i : ι) : Continuous (fun a => δ a i) := by
    exact (continuous_const.sub ((continuous_localCoefficient p i).comp
      (Units.continuous_val.comp continuous_slope))).mul continuous_const |>.div_const _
  have hsmall : ∀ᶠ a : UnitAffine (∀ i, ℤ_[p i]) in 𝓝 1, ∀ i, ‖δ a i‖ < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hopen : IsOpen {a : UnitAffine (∀ i, ℤ_[p i]) | ‖δ a i‖ < 1} :=
      isOpen_lt (hδ i).norm continuous_const
    exact hopen.mem_nhds (by simp [δ])
  have hrec := mapClusterPt_one_atTop_pow f
  obtain ⟨m, hsmallm, hm⟩ :=
    ((hrec.frequently hsmall).and_eventually (eventually_gt_atTop (0 : ℕ))).exists
  let u : ∀ i, ℤ_[p i] := fun i => ⟨δ (f ^ m) i, (hsmallm i).le⟩
  let η := translation (T * u) * f ^ m
  have hη : η ∈ closure (Submonoid.closure s : Set (UnitAffine (∀ i, ℤ_[p i]))) := by
    let M := (Submonoid.closure s).topologicalClosure
    have ht : translation (T * u) ∈ M := commutator_ideal_mem_positive_closure p hp hf hg u
    have hfm : f ^ m ∈ M := subset_closure <|
      (Submonoid.closure s).pow_mem (Submonoid.subset_closure hf) m
    exact M.mul_mem ht hfm
  have hslope (i : ι) : localCoefficient p i (η.slope : ∀ i, ℤ_[p i]) =
      localCoefficient p i ((f ^ m).slope : ∀ i, ℤ_[p i]) := by
    simp [η, translation]
  have hregular (i : ι) : localCoefficient p i (η.slope : ∀ i, ℤ_[p i]) ≠ 1 := by
    rw [hslope]
    exact hpow m hm i
  refine ⟨η, hη, hregular, ?_, ?_⟩
  · intro he
    have hi := hregular (Classical.choice ‹Nonempty ι›)
    simp [he] at hi
  · funext i
    let a := localCoefficient p i ((f ^ m).slope : ∀ i, ℤ_[p i])
    have ha : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hpow m hm i))
    have hshift : localCoefficient p i (f ^ m).shift = (1 - a) * z i :=
      shift_pow_of_fixed (localCoefficient p i) f (z i) (hz i) m
    have htranslation : localCoefficient p i (T * u) = (1 - a) * (q i - z i) := by
      change localCoefficient p i T * δ (f ^ m) i = _
      have hT' : localCoefficient p i T ≠ 0 := hT i
      dsimp [δ, a]
      field_simp [hT']
    change localCoefficient p i η.shift / (1 - localCoefficient p i (η.slope : ∀ i, ℤ_[p i])) = q i
    rw [hslope]
    change localCoefficient p i η.shift / (1 - a) = q i
    apply (div_eq_iff ha).mpr
    simp only [η, mul_shift, translation_slope, Units.val_one, one_mul,
      translation_shift, map_add, hshift, htranslation]
    ring

end PeriodicAffine.UnitAffine

namespace PeriodicAffine

open Set UnitAffine

variable {J : ℕ} {r c : Fin J → ℚ}
    {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]

def periodicPointsWithPrefix (r c : Fin J → ℚ) (u : List (Fin J)) : Set (∀ a, ℚ_[p a]) :=
  {q | ∃ v : List (Fin J), u ++ v ≠ [] ∧ ∀ a, (fixedPoint r c (u ++ v) : ℚ_[p a]) = q a}

theorem unit_periodicPointsWithPrefix_dense (hp : Function.Injective p)
    (hr0 : ∀ j, r j ≠ 0) (hcontract : ∀ j, |r j| < 1)
    (hu : ∀ a j, padicValRat (p a) (r j) = 0)
    {i j : Fin J} (hij : centre r c i ≠ centre r c j)
    (u : List (Fin J)) : Dense (periodicPointsWithPrefix p r c u) := by
  classical
  by_cases hι : Nonempty ι
  · have := hι
    obtain ⟨D, hD, b, hb⟩ := exists_integral_scaled_shifts c
    let F := integralAlphabet p r b hr0 hu
    let φ := localCoefficient p
    have hbfield (k : Fin J) (a : ι) : φ a (F k).shift =
        (D : ℚ_[p a]) * (c k : ℚ_[p a]) := by
      simpa only [F, φ, word, mul_shift, one_shift, mul_zero, add_zero,
        PeriodicAffine.shift, mul_zero, zero_add, Rat.cast_mul, Rat.cast_natCast] using
        word_shift_coe p r c b D hb hr0 hu [k] a
    have hsfield (k : Fin J) (a : ι) : φ a ((F k).slope : ∀ a, ℤ_[p a]) = (r k : ℚ_[p a]) :=
      alphabet_slope_coe p r b hr0 hu k a
    have hr1 (k : Fin J) : r k ≠ 1 := by intro h; simpa [h] using hcontract k
    let t : ℚ := (1 - r j) * c i - (1 - r i) * c j
    have ht : t ≠ 0 := swap_difference_ne_zero hr1 hij
    have hT (a : ι) : φ a
        ((1 - ((F j).slope : ∀ a, ℤ_[p a])) * (F i).shift -
          (1 - ((F i).slope : ∀ a, ℤ_[p a])) * (F j).shift) ≠ 0 := by
      have he : φ a
          ((1 - ((F j).slope : ∀ a, ℤ_[p a])) * (F i).shift -
            (1 - ((F i).slope : ∀ a, ℤ_[p a])) * (F j).shift) =
          (D : ℚ_[p a]) * (t : ℚ_[p a]) := by
        simp only [map_sub, map_mul, map_one, hsfield, hbfield, t,
          Rat.cast_sub, Rat.cast_mul, Rat.cast_one]
        ring
      rw [he]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') (Rat.cast_ne_zero.mpr ht)
    have hcentre (a : ι) : φ a (F i).shift =
        (1 - φ a ((F i).slope : ∀ a, ℤ_[p a])) *
          ((D : ℚ_[p a]) * (centre r c i : ℚ_[p a])) := by
      rw [hbfield, hsfield]
      unfold centre
      push_cast
      have hd : (1 - (r i : ℚ_[p a])) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr (Ne.symm (hr1 i)) : (1 - r i : ℚ) ≠ 0)
      field_simp [hd]
    have hpowslope (m : ℕ) (a : ι) : φ a (((F i) ^ m).slope : ∀ a, ℤ_[p a]) =
        ((r i : ℚ_[p a]) ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => simp only [pow_succ, mul_slope, Units.val_mul, map_mul, hsfield, ih]
    have hpow (m : ℕ) (hm : 0 < m) (a : ι) :
        φ a (((F i) ^ m).slope : ∀ a, ℤ_[p a]) ≠ 1 := by
      rw [hpowslope, ← Rat.cast_pow]
      intro hcast
      have he : r i ^ m = 1 := by exact_mod_cast hcast
      have hl : |r i ^ m| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) (hcontract i) hm.ne'
      simp [he] at hl
    have hfp (w : List (Fin J)) : fieldFixedPoint φ (word F w) =
        (fun a => (D : ℚ_[p a]) * (fixedPoint r c w : ℚ_[p a])) := by
      funext a
      change φ a (word F w).shift / (1 - φ a ((word F w).slope : ∀ a, ℤ_[p a])) = _
      rw [word_shift_coe p r c b D hb hr0 hu, word_slope_coe p r b hr0 hu]
      simp only [fixedPoint, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_sub, Rat.cast_one, Rat.cast_inv, div_eq_mul_inv, mul_assoc]
    intro q
    obtain ⟨η, hη, hreg, hne, hfix⟩ := exists_target_element p hp
      (s := range F) (mem_range_self i) (mem_range_self j) hT
      (fun a => (D : ℚ_[p a]) * (centre r c i : ℚ_[p a])) hcentre hpow
      (fun a => (D : ℚ_[p a]) * q a)
    have hcl := fieldFixedPoint_mem_prefixed_nonempty_closure F u φ
      (continuous_localCoefficient p) hη hreg hne
    let unscale : (∀ a, ℚ_[p a]) → (∀ a, ℚ_[p a]) := fun z a => z a / D
    have hcont : Continuous unscale := continuous_pi (fun a => (continuous_apply a).div_const _)
    have himage := mem_closure_image hcont.continuousAt hcl
    have hq : unscale (fieldFixedPoint φ η) = q := by
      rw [hfix]
      funext a
      simpa only [unscale, mul_comm] using
        mul_div_cancel_right₀ (q a) (Nat.cast_ne_zero.mpr hD.ne')
    rw [hq] at himage
    apply closure_mono ?_ himage
    rintro _ ⟨z, ⟨v, hv, hval⟩, rfl⟩
    refine ⟨v, hv, fun a => ?_⟩
    rw [← hval, hfp]
    simpa only [unscale, mul_comm] using
      (mul_div_cancel_right₀ (fixedPoint r c (u ++ v) : ℚ_[p a])
        (Nat.cast_ne_zero.mpr hD.ne')).symm
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    intro q
    apply subset_closure
    refine ⟨[i], by simp, fun a => isEmptyElim a⟩

end PeriodicAffine

namespace PeriodicAffine

open Set
open scoped BigOperators

variable {J M : ℕ} {r c : Fin J → ℚ}

theorem shift_append (u v : List (Fin J)) :
    shift r c (u ++ v) = slope r u * shift r c v + shift r c u := by
  induction u with
  | nil => simp [shift, slope]
  | cons j u ih => simp only [List.cons_append, shift, slope, ih]; ring

theorem slope_flatMap (W : Fin M → List (Fin J)) (v : List (Fin M)) :
    slope r (v.flatMap W) = slope (fun j => slope r (W j)) v := by
  induction v with
  | nil => rfl
  | cons j v ih => rw [List.flatMap_cons, slope_append, ih]; rfl

theorem shift_flatMap (W : Fin M → List (Fin J)) (v : List (Fin M)) :
    shift r c (v.flatMap W) =
      shift (fun j => slope r (W j)) (fun j => shift r c (W j)) v := by
  induction v with
  | nil => rfl
  | cons j v ih => rw [List.flatMap_cons, shift_append, ih]; rfl

theorem fixedPoint_flatMap (W : Fin M → List (Fin J)) (v : List (Fin M)) :
    fixedPoint r c (v.flatMap W) =
      fixedPoint (fun j => slope r (W j)) (fun j => shift r c (W j)) v := by
  simp only [fixedPoint, slope_flatMap, shift_flatMap]

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]

theorem balanced_periodicPointsWithPrefix_dense (hp : Function.Injective p)
    (hr0 : ∀ j, r j ≠ 0) (hcontract : ∀ j, |r j| < 1)
    (n : Fin J → ℕ) (hn : ∀ j, 0 < n j)
    (hbalance : ∀ a, ∑ j, (n j : ℤ) * padicValRat (p a) (r j) = 0)
    {i j : Fin J} (hij : centre r c i ≠ centre r c j)
    (u : List (Fin J)) : Dense (periodicPointsWithPrefix p r c u) := by
  obtain ⟨F, G, hF, hG, hunits, _, hdistinct⟩ :=
    exists_neutral_pair p hr0 hcontract n hn hbalance hij
  obtain ⟨v, huv, hneutral⟩ :=
    exists_neutral_completion p hr0 n hn hbalance (Nat.zero_lt_of_lt i.isLt) u
  let W : Fin 3 → List (Fin J) := ![u ++ v, F, G]
  have hW (k : Fin 3) : W k ≠ [] := by
    fin_cases k
    · simpa [W] using huv
    · simpa [W] using hF
    · simpa [W] using hG
  have hrM (k : Fin 3) : slope r (W k) ≠ 0 := slope_ne_zero hr0 (W k)
  have hcontractM (k : Fin 3) : |slope r (W k)| < 1 := abs_slope_lt_one hcontract (hW k)
  have hunitM (a : ι) (k : Fin 3) : padicValRat (p a) (slope r (W k)) = 0 := by
    fin_cases k
    · simpa [W] using hneutral a
    · simpa [W] using (hunits a).1
    · simpa [W] using (hunits a).2
  have hcentresM : centre (fun k => slope r (W k)) (fun k => shift r c (W k)) 1 ≠
      centre (fun k => slope r (W k)) (fun k => shift r c (W k)) 2 := by
    simpa [W, centre, fixedPoint] using hdistinct
  have hmacro := unit_periodicPointsWithPrefix_dense p hp hrM hcontractM hunitM hcentresM [0]
  apply hmacro.mono
  rintro q ⟨s, _, hs⟩
  refine ⟨v ++ s.flatMap W, ?_, fun a => ?_⟩
  · intro he
    have he' : (u ++ v) ++ s.flatMap W = [] := by simpa only [List.append_assoc] using he
    exact huv (List.append_eq_nil_iff.mp he').1
  · have hf := fixedPoint_flatMap (r := r) (c := c) W (0 :: s)
    have hexpand : (0 :: s).flatMap W = u ++ (v ++ s.flatMap W) := by
      simp [W, List.append_assoc]
    rw [hexpand] at hf
    rw [hf]
    exact hs a

end PeriodicAffine

namespace PeriodicAffine

open Set Filter
open scoped Topology BigOperators

variable {J : ℕ} {r c : Fin J → ℚ} {K : Set ℝ}

theorem eval_mapsTo (hmaps : ∀ j, MapsTo (f r c j) K K) (w : List (Fin J)) :
    MapsTo (eval r c w) K K := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons j w ih => exact (hmaps j).comp ih

theorem fixedPoint_mem_compact (hK : IsCompact K) (hne : K.Nonempty)
    (hmaps : ∀ j, MapsTo (f r c j) K K) (hcontract : ∀ j, |r j| < 1)
    {w : List (Fin J)} (hw : w ≠ []) : (fixedPoint r c w : ℝ) ∈ K := by
  obtain ⟨x, hx⟩ := hne
  have hsQ := abs_slope_lt_one hcontract hw
  have hs1 : slope r w ≠ 1 := by intro he; simp [he] at hsQ
  let z : ℝ := fixedPoint r c w
  have hz : eval r c w z = z := by
    rw [eval_cast, evalQ_fixedPoint hs1]
  have hform (n : ℕ) : eval r c (blockPow w n) x =
      z + (slope r w : ℝ) ^ n * (x - z) := by
    have h := eval_sub (r := r) (c := c) (blockPow w n) x z
    rw [eval_blockPow_fixed hz, slope_blockPow, Rat.cast_pow] at h
    linarith
  have hsR : |(slope r w : ℝ)| < 1 := by exact_mod_cast hsQ
  have ht := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hsR).mul_const (x - z)).const_add z
  simp only [zero_mul, add_zero] at ht
  apply hK.isClosed.mem_of_tendsto (by simpa only [← hform] using ht)
  exact Filter.Eventually.of_forall (fun n => eval_mapsTo hmaps (blockPow w n) hx)

theorem fixedPoint_mem_cylinder (hK : IsCompact K) (hne : K.Nonempty)
    (hmaps : ∀ j, MapsTo (f r c j) K K) (hcontract : ∀ j, |r j| < 1)
    (u v : List (Fin J)) (huv : u ++ v ≠ []) :
    (fixedPoint r c (u ++ v) : ℝ) ∈ eval r c u '' K := by
  let z : ℚ := fixedPoint r c (u ++ v)
  have hzK := fixedPoint_mem_compact hK hne hmaps hcontract huv
  have hs1 : slope r (u ++ v) ≠ 1 := by
    intro h
    have hl := abs_slope_lt_one hcontract huv
    simp [h] at hl
  refine ⟨eval r c v z, eval_mapsTo hmaps v hzK, ?_⟩
  rw [← eval_append, eval_cast, evalQ_fixedPoint hs1]

theorem exists_prefix_depth
    (hcover : ∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x)
    {x : ℝ} (hx : x ∈ K) (n : ℕ) :
    ∃ u : List (Fin J), u.length = n ∧ ∃ y ∈ K, eval r c u y = x := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, x, hx, rfl⟩
  | succ n ih =>
    obtain ⟨j, y, hy, he⟩ := hcover x hx
    obtain ⟨u, hu, z, hz, hez⟩ := ih hy
    refine ⟨j :: u, by simp [hu], z, hz, ?_⟩
    simpa only [eval, hez] using he

theorem abs_real_slope_le_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ j, |(r j : ℝ)| ≤ ρ) (w : List (Fin J)) :
    |(slope r w : ℝ)| ≤ ρ ^ w.length := by
  induction w with
  | nil => simp [slope]
  | cons j w ih =>
    simp only [slope, Rat.cast_mul, abs_mul, List.length_cons, pow_succ]
    exact (mul_le_mul (hρ j) ih (abs_nonneg _) hρ0).trans_eq (mul_comm _ _)

theorem exists_small_cylinder (hK : IsCompact K)
    (hcontract : ∀ j, |r j| < 1)
    (hcover : ∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x)
    {x ε : ℝ} (hx : x ∈ K) (hε : 0 < ε) :
    ∃ u : List (Fin J), ∀ z ∈ eval r c u '' K, dist z x < ε := by
  classical
  obtain ⟨i, _, _, _⟩ := hcover x hx
  have hJ : (Finset.univ : Finset (Fin J)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let ρ : ℝ := Finset.univ.sup' hJ (fun j => |(r j : ℝ)|)
  have hρ (j : Fin J) : |(r j : ℝ)| ≤ ρ := by
    dsimp only [ρ]
    exact Finset.le_sup' (fun k => |(r k : ℝ)|) (Finset.mem_univ j)
  have hρ0 : 0 ≤ ρ := (abs_nonneg (r i : ℝ)).trans (hρ i)
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff hJ).mpr (fun j _ => by exact_mod_cast hcontract j)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (Metric.diam K)
  simp only [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨u, hu, y, hy, he⟩ := exists_prefix_depth hcover hx n
  refine ⟨u, ?_⟩
  rintro z ⟨t, htK, rfl⟩
  have hdist : |t - y| ≤ Metric.diam K := by
    simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem hK.isBounded htK hy
  rw [← he, Real.dist_eq, eval_sub, abs_mul]
  calc
    |(slope r u : ℝ)| * |t - y| ≤ ρ ^ u.length * Metric.diam K :=
      mul_le_mul (abs_real_slope_le_pow hρ0 hρ u) hdist (abs_nonneg _) (pow_nonneg hρ0 _)
    _ < ε := by simpa only [hu] using hn

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]

theorem balanced_joint_approximation (hp : Function.Injective p)
    (hr0 : ∀ j, r j ≠ 0) (hcontract : ∀ j, |r j| < 1)
    (n : Fin J → ℕ) (hn : ∀ j, 0 < n j)
    (hbalance : ∀ a, ∑ j, (n j : ℤ) * padicValRat (p a) (r j) = 0)
    {i j : Fin J} (hij : centre r c i ≠ centre r c j)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hmaps : ∀ j, MapsTo (f r c j) K K)
    (hcover : ∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x)
    {x ε : ℝ} (hx : x ∈ K) (hε : 0 < ε) (q : ∀ a, ℚ_[p a]) :
    ∃ w : List (Fin J), w ≠ [] ∧ (fixedPoint r c w : ℝ) ∈ K ∧
      dist (fixedPoint r c w : ℝ) x < ε ∧
      dist (fun a => (fixedPoint r c w : ℚ_[p a])) q < ε := by
  obtain ⟨u, hu⟩ := exists_small_cylinder hK hcontract hcover hx hε
  have hdense := balanced_periodicPointsWithPrefix_dense p hp hr0 hcontract n hn hbalance hij u
  obtain ⟨z, ⟨v, huv, hv⟩, hz⟩ := (Metric.mem_closure_iff.mp (hdense q)) ε hε
  have hzval : (fun a => (fixedPoint r c (u ++ v) : ℚ_[p a])) = z := funext hv
  refine ⟨u ++ v, huv, fixedPoint_mem_compact hK hne hmaps hcontract huv,
    hu _ (fixedPoint_mem_cylinder hK hne hmaps hcontract u v huv), ?_⟩
  simpa only [hzval, dist_comm] using hz

end PeriodicAffine

namespace PeriodicAffine

open Set
open scoped BigOperators

variable {J : ℕ} {r c : Fin J → ℚ} {K : Set ℝ}

theorem compact_subsingleton_iff_common_centre (hK : IsCompact K) (hne : K.Nonempty)
    (hmaps : ∀ j, MapsTo (f r c j) K K) (hcontract : ∀ j, |r j| < 1)
    (hcover : ∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x) :
    K.Subsingleton ↔ ∀ i j, centre r c i = centre r c j := by
  constructor
  · intro hsingle i j
    have hi : (centre r c i : ℝ) ∈ K := by
      simpa only [fixedPoint, shift, slope, mul_zero, zero_add, mul_one, centre] using
        fixedPoint_mem_compact hK hne hmaps hcontract (by simp : [i] ≠ [])
    have hj : (centre r c j : ℝ) ∈ K := by
      simpa only [fixedPoint, shift, slope, mul_zero, zero_add, mul_one, centre] using
        fixedPoint_mem_compact hK hne hmaps hcontract (by simp : [j] ≠ [])
    exact_mod_cast hsingle hi hj
  · intro hcentre
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨j, _, _, _⟩ := hcover x₀ hx₀
    have heq {x : ℝ} (hx : x ∈ K) : x = (centre r c j : ℝ) := by
      by_contra he
      have hd : 0 < dist (centre r c j : ℝ) x := dist_pos.mpr (Ne.symm he)
      obtain ⟨u, hu⟩ := exists_small_cylinder hK hcontract hcover hx hd
      have hmem := fixedPoint_mem_cylinder hK ⟨x₀, hx₀⟩ hmaps hcontract u [j]
        (by simp : u ++ [j] ≠ [])
      rw [fixedPoint_eq_common_centre hcontract hcentre j (by simp)] at hmem
      have hbad := hu _ hmem
      exact (lt_irrefl _ hbad)
    exact fun x hx y hy => (heq hx).trans (heq hy).symm

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]

theorem balanced_joint_density (hp : Function.Injective p)
    (hr0 : ∀ j, r j ≠ 0) (hcontract : ∀ j, |r j| < 1)
    (n : Fin J → ℕ) (hn : ∀ j, 0 < n j)
    (hbalance : ∀ a, ∑ j, (n j : ℤ) * padicValRat (p a) (r j) = 0)
    (hK : IsCompact K) (hne : K.Nonempty) (hnonsingle : ¬ K.Subsingleton)
    (hmaps : ∀ j, MapsTo (f r c j) K K)
    (hcover : ∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x) :
    Dense (jointPeriodicPoints p K r c) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, centre r c i ≠ centre r c j := by
    by_contra hno
    apply hnonsingle
    apply (compact_subsingleton_iff_common_centre hK hne hmaps hcontract hcover).mpr
    intro i j
    by_contra he
    exact hno ⟨i, j, he⟩
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hmem, hreal, hlocal⟩ := balanced_joint_approximation p hp hr0 hcontract
    n hn hbalance hij hK hne hmaps hcover z.1.property hε z.2
  refine ⟨(⟨(fixedPoint r c w : ℝ), hmem⟩, fun a => (fixedPoint r c w : ℚ_[p a])),
    ⟨w, hw, rfl, fun _ => rfl⟩, ?_⟩
  rw [Prod.dist_eq]
  apply max_lt
  · simpa only [Subtype.dist_eq, dist_comm] using hreal
  · simpa only [dist_comm] using hlocal

end PeriodicAffine

namespace PeriodicAffine

theorem weak_approximation : WeakApproximation := by
  intro J r c K hr0 hcontract hK hne hns hm hc ι hf p hp hinj hu
  obtain ⟨u, hall, hval⟩ := hu
  apply balanced_joint_density p hinj hr0 hcontract (fun j => u.count j)
    (fun j => List.count_pos_iff.mpr (hall j)) _ hK hne hns hm hc
  intro a
  rw [← slope_valuation_counts hr0 u]
  exact hval a

#print axioms weak_approximation

end PeriodicAffine
