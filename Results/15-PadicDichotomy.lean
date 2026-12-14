/-
A p-adic dichotomy for fixed points of affine compositions

Take finitely many maps x ↦ ax + b with a, b rational and 0 < |a| < 1.

For every prime p, the set of fixed points of all nonempty finite compositions is either bounded in ℚₚ or dense in all of ℚₚ.

---

Here |a| is the ordinary absolute value. Maps may repeat in a composition.

If some slopes have p-adic absolute value below 1 and others above 1,
boundedness holds exactly when all the maps share a fixed point.
Otherwise, boundedness holds exactly when the maps whose slopes have
p-adic absolute value 1 share a fixed point. This condition is automatic
for zero or one such map.

In the bounded case, the largest exponent of p in a reduced denominator
is already attained by a fixed point of one of the original maps,
provided the family is nonempty.

Related work

M. Javaheri, Dynamics of semigroup actions of linear fractional
transformations (revised), §7, studies density of fixed points
for two affine generators acting on the real line.
https://arxiv.org/abs/2612.11996

X. Lu, C. Jiao and J. Yang, Affine Semigroup Dynamical Systems on ℤₚ,
Acta Mathematica Scientia A 45 (2025), 305–320, §§4–6, study
minimality of affine actions on the p-adic integers.
http://actams.apm.ac.cn/sxwlxbA/article/2025/1003-3998/1003-3998-45-2-305.shtml

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Separation.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace PeriodicAffine

variable {J : ℕ}

/-- Words list maps from outermost to innermost. -/
def slope (r : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 1
  | j :: w => r j * slope r w

def shift (r c : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 0
  | j :: w => r j * shift r c w + c j

/-- A word acts by x ↦ slope * x + shift. For a nonempty word, the
real contraction hypothesis guarantees that the denominator is nonzero. -/
def fixedPoint (r c : Fin J → ℚ) (v : List (Fin J)) : ℚ :=
  shift r c v / (1 - slope r v)

def centre (r c : Fin J → ℚ) (j : Fin J) : ℚ := c j / (1 - r j)

def periodicLocalPoints (p : ℕ) [Fact p.Prime] (r c : Fin J → ℚ) : Set ℚ_[p] :=
  {q | ∃ w : List (Fin J), w ≠ [] ∧ (fixedPoint r c w : ℚ_[p]) = q}

def boundedRegime (p : ℕ) (r c : Fin J → ℚ) : Prop :=
  ((∀ j, 0 ≤ padicValRat p (r j)) ∧
    ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 → centre r c i = centre r c j) ∨
  ((∀ j, padicValRat p (r j) ≤ 0) ∧
    ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 → centre r c i = centre r c j) ∨
  (∀ i j, centre r c i = centre r c j)

noncomputable def pureCap (p : ℕ) (r c : Fin J → ℚ) : ℕ :=
  Finset.univ.sup (fun j => multiplicity p (centre r c j).den)

def Dichotomy : Prop :=
  ∀ (J p : ℕ) [Fact p.Prime] (r c : Fin J → ℚ),
    (∀ j, r j ≠ 0) → (∀ j, |r j| < 1) →
    let P := periodicLocalPoints p r c
    (Bornology.IsBounded P ∨ Dense P) ∧
    (Bornology.IsBounded P ↔ boundedRegime p r c) ∧
    (∀ B : ℕ, (∀ w : List (Fin J), w ≠ [] →
      multiplicity p (fixedPoint r c w).den ≤ B) ↔
      boundedRegime p r c ∧ pureCap p r c ≤ B)

end PeriodicAffine

/-! ## Proofs -/

namespace PeriodicAffine

variable {J : ℕ}

def evalQ (r c : Fin J → ℚ) : List (Fin J) → ℚ → ℚ
  | [], y => y
  | j :: w, y => r j * evalQ r c w y + c j

variable {r c : Fin J → ℚ}

theorem evalQ_eq (w : List (Fin J)) (y : ℚ) :
    evalQ r c w y = slope r w * y + shift r c w := by
  induction w with
  | nil => simp [evalQ, slope, shift]
  | cons j w ih => simp only [evalQ, slope, shift, ih]; ring

theorem slope_append (u v : List (Fin J)) :
    slope r (u ++ v) = slope r u * slope r v := by
  induction u with
  | nil => simp [slope]
  | cons j u ih => simp only [List.cons_append, slope, ih]; ring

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

theorem evalQ_append (u v : List (Fin J)) (x : ℚ) :
    evalQ r c (u ++ v) x = evalQ r c u (evalQ r c v x) := by
  induction u with
  | nil => rfl
  | cons j u ih => simp only [List.cons_append, evalQ, ih]

theorem evalQ_inverse (hr0 : ∀ j, r j ≠ 0) (w : List (Fin J)) (x : ℚ) :
    evalQ (fun j => (r j)⁻¹) (fun j => -c j / r j) w.reverse
      (evalQ r c w x) = x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.reverse_cons, evalQ_append]
    simp only [evalQ]
    have hcanc : (r j)⁻¹ * (r j * evalQ r c w x + c j) + -c j / r j
        = evalQ r c w x := by field_simp [hr0 j]; ring
    rw [hcanc, ih]

end PeriodicAffine

namespace PeriodicAffine

def ValBound (p : ℕ) (B : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ B ≤ padicValRat p x

variable {p : ℕ} [Fact p.Prime] {B : ℤ} {x y : ℚ}

omit [Fact p.Prime] in
theorem valBound_zero : ValBound p B 0 := Or.inl rfl

theorem valBound_add (hx : ValBound p B x) (hy : ValBound p B y) :
    ValBound p B (x + y) := by
  by_cases hz : x + y = 0
  · exact Or.inl hz
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hz))

omit [Fact p.Prime] in
theorem valBound_neg (hx : ValBound p B x) : ValBound p B (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa using hx)

theorem valBound_mul (hx : ValBound p 0 x) (hy : ValBound p B y) :
    ValBound p B (x * y) := by
  by_cases hx0 : x = 0
  · simp [hx0, ValBound]
  by_cases hy0 : y = 0
  · simp [hy0, ValBound]
  have hx' := hx.resolve_left hx0
  have hy' := hy.resolve_left hy0
  right
  rw [padicValRat.mul hx0 hy0]
  linarith

theorem valBound_one_sub {s : ℚ} (hs : s ≠ 0) (hvs : 0 < padicValRat p s) :
    padicValRat p (1 - s) = 0 := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hvs
  have h := padicValRat.add_eq_of_lt (q := 1) (r := -s)
    (by simpa only [sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm hs1))
    (by norm_num) (neg_ne_zero.mpr hs) (by simpa using hvs)
  simpa [sub_eq_add_neg] using h

theorem fixed_valBound {s t z : ℚ} (hs : s ≠ 0)
    (hvs : 0 < padicValRat p s) (ht : ValBound p B t)
    (hz : s * z + t = z) : ValBound p B z := by
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  have hs1 : s ≠ 1 := by intro h; simp [h] at hvs
  have hd : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have he : z = t / (1 - s) := by
    apply (eq_div_iff hd).mpr
    linarith
  have ht0 : t ≠ 0 := by intro h; rw [h, zero_div] at he; exact hz0 he
  right
  rw [he, padicValRat.div ht0 hd, valBound_one_sub hs hvs, sub_zero]
  exact ht.resolve_left ht0

variable {J : ℕ} {r c : Fin J → ℚ}

theorem evalQ_valBound (hr : ∀ j, ValBound p 0 (r j))
    (hc : ∀ j, ValBound p B (c j)) (w : List (Fin J))
    (hx : ValBound p B x) : ValBound p B (evalQ r c w x) := by
  induction w with
  | nil => exact hx
  | cons j w ih => exact valBound_add (valBound_mul (hr j) ih) (hc j)

theorem slope_val_nonneg (hr0 : ∀ j, r j ≠ 0)
    (hr : ∀ j, 0 ≤ padicValRat p (r j)) (w : List (Fin J)) :
    0 ≤ padicValRat p (slope r w) := by
  induction w with
  | nil => simp [slope]
  | cons j w ih =>
    rw [slope, padicValRat.mul (hr0 j) (slope_ne_zero hr0 w)]
    exact add_nonneg (hr j) ih

theorem slope_val_pos (hr0 : ∀ j, r j ≠ 0)
    (hr : ∀ j, 0 ≤ padicValRat p (r j)) {w : List (Fin J)}
    (hw : ∃ j ∈ w, 0 < padicValRat p (r j)) :
    0 < padicValRat p (slope r w) := by
  induction w with
  | nil => simp at hw
  | cons j w ih =>
    rw [slope, padicValRat.mul (hr0 j) (slope_ne_zero hr0 w)]
    obtain ⟨k, hk, hv⟩ := hw
    rcases List.mem_cons.mp hk with rfl | hk
    · exact add_pos_of_pos_of_nonneg hv (slope_val_nonneg hr0 hr w)
    · exact add_pos_of_nonneg_of_pos (hr j) (ih ⟨k, hk, hv⟩)

theorem periodic_block_valBound (hr0 : ∀ j, r j ≠ 0)
    (hr : ∀ j, 0 ≤ padicValRat p (r j)) (hc : ∀ j, ValBound p B (c j))
    {w : List (Fin J)} (hw : ∃ j ∈ w, 0 < padicValRat p (r j))
    {z : ℚ} (hz : evalQ r c w z = z) : ValBound p B z := by
  apply fixed_valBound (slope_ne_zero hr0 w) (slope_val_pos hr0 hr hw) ?_
    (by simpa [evalQ_eq] using hz)
  have h := evalQ_valBound (fun j => Or.inr (hr j)) hc w
    (valBound_zero (p := p) (B := B))
  simpa [evalQ_eq] using h

end PeriodicAffine

namespace PeriodicAffine

variable {J p : ℕ} [Fact p.Prime] {r c : Fin J → ℚ} {B : ℤ}

theorem translation_bound (hr : ∀ j, 0 ≤ padicValRat p (r j))
    (hc : ∀ j, r j ≠ 1) (hz : ∀ j, ValBound p B (centre r c j)) (j : Fin J) :
    ValBound p B (c j) := by
  have hd : ValBound p 0 (1 - r j) := by
    simpa only [sub_eq_add_neg] using
      (valBound_add (x := (1 : ℚ)) (y := -r j)
        (Or.inr (by simp)) (valBound_neg (Or.inr (hr j))))
  have he : (1 - r j) * centre r c j = c j := by
    unfold centre
    field_simp [sub_ne_zero.mpr (Ne.symm (hc j))]
  rw [← he]
  exact valBound_mul hd (hz j)

theorem evalQ_common_centre {w : List (Fin J)} {z : ℚ}
    (hz : ∀ j ∈ w, r j * z + c j = z) : evalQ r c w z = z := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [evalQ, ih (fun k hk => hz k (by simp [hk]))]
    exact hz j (by simp)

theorem periodic_block_bound (hr0 : ∀ j, r j ≠ 0)
    (hr : ∀ j, 0 ≤ padicValRat p (r j))
    (hcontract : ∀ j, |r j| < 1)
    (hz : ∀ j, ValBound p B (centre r c j))
    (hunit : ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
      centre r c i = centre r c j)
    {w : List (Fin J)} (hw : w ≠ []) {y : ℚ}
    (hy : evalQ r c w y = y) : ValBound p B y := by
  have hr1 : ∀ j, r j ≠ 1 := by
    intro j h
    simpa [h] using hcontract j
  by_cases hactive : ∃ j ∈ w, 0 < padicValRat p (r j)
  · exact periodic_block_valBound hr0 hr (translation_bound hr hr1 hz) hactive hy
  · obtain ⟨j, u, rfl⟩ := List.exists_cons_of_ne_nil hw
    have hv : ∀ k ∈ j :: u, padicValRat p (r k) = 0 := by
      intro k hk
      have hn : ¬ 0 < padicValRat p (r k) := fun h => hactive ⟨k, hk, h⟩
      exact le_antisymm (le_of_not_gt hn) (hr k)
    have hzfix : evalQ r c (j :: u) (centre r c j) = centre r c j := by
      apply evalQ_common_centre
      intro k hk
      rw [← hunit k j (hv k hk) (hv j (by simp))]
      unfold centre
      field_simp [sub_ne_zero.mpr (Ne.symm (hr1 k))]
      ring
    have hs1 : slope r (j :: u) ≠ 1 := by
      intro h
      have hs := abs_slope_lt_one hcontract (by simp : j :: u ≠ [])
      simp [h] at hs
    have he : y = centre r c j := by
      rw [evalQ_eq] at hy hzfix
      have heq : (slope r (j :: u) - 1) * (y - centre r c j) = 0 := by
        nlinarith [hy, hzfix]
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hs1))
    rw [he]
    exact hz j

theorem cap_iff_valBound {p B : ℕ} (hp : p.Prime) (x : ℚ) :
    multiplicity p x.den ≤ B ↔ ValBound p (-(B : ℤ)) x := by
  constructor
  · intro h
    right
    rw [padicValRat_def]
    omega
  · intro h
    rcases h with rfl | h
    · simp
    rcases Rat.num_or_den_zero_padicVal x hp with hn | hd
    · rw [padicValRat_def, hn] at h
      omega
    · rw [hd]
      exact Nat.zero_le _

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

variable {J p : ℕ} [Fact p.Prime] {r c : Fin J → ℚ} {B : ℤ}

theorem periodic_block_bound_of_nonresonance
    (hr0 : ∀ j, r j ≠ 0) (hr : ∀ j, 0 ≤ padicValRat p (r j))
    (hword : ∀ w : List (Fin J), w ≠ [] → slope r w ≠ 1)
    (hz : ∀ j, ValBound p B (centre r c j))
    (hunit : ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
      centre r c i = centre r c j)
    {w : List (Fin J)} (hw : w ≠ []) {y : ℚ}
    (hy : evalQ r c w y = y) : ValBound p B y := by
  have hr1 (j : Fin J) : r j ≠ 1 := by
    simpa [slope] using hword [j] (by simp)
  by_cases hactive : ∃ j ∈ w, 0 < padicValRat p (r j)
  · exact periodic_block_valBound hr0 hr (translation_bound hr hr1 hz) hactive hy
  · obtain ⟨j, u, rfl⟩ := List.exists_cons_of_ne_nil hw
    have hv : ∀ k ∈ j :: u, padicValRat p (r k) = 0 := by
      intro k hk
      exact le_antisymm (le_of_not_gt (fun h => hactive ⟨k, hk, h⟩)) (hr k)
    have hzfix : evalQ r c (j :: u) (centre r c j) = centre r c j := by
      apply evalQ_common_centre
      intro k hk
      rw [← hunit k j (hv k hk) (hv j (by simp))]
      unfold centre
      field_simp [sub_ne_zero.mpr (Ne.symm (hr1 k))]
      ring
    have hs1 := hword (j :: u) (by simp)
    have he : y = centre r c j := by
      rw [evalQ_eq] at hy hzfix
      have heq : (slope r (j :: u) - 1) * (y - centre r c j) = 0 := by
        nlinarith [hy, hzfix]
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hs1))
    rw [he]
    exact hz j

theorem inverse_centre (hr0 : ∀ j, r j ≠ 0) (hr1 : ∀ j, r j ≠ 1) (j : Fin J) :
    centre (fun j => (r j)⁻¹) (fun j => -c j / r j) j = centre r c j := by
  unfold centre
  have hm : -1 + r j ≠ 0 := by
    intro h
    apply hr1 j
    linarith
  field_simp [hr0 j, hm, sub_ne_zero.mpr (Ne.symm (hr1 j))]
  calc
    _ = c j * (-1 + r j) * (-1 + r j)⁻¹ := by ring
    _ = c j := by rw [mul_assoc, mul_inv_cancel₀ hm, mul_one]

theorem slope_reverse (w : List (Fin J)) : slope r w.reverse = slope r w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.reverse_cons, slope_append, ih]
    simp [slope, mul_comm]

theorem slope_inverse_reverse (w : List (Fin J)) :
    slope (fun j => (r j)⁻¹) w.reverse = (slope r w)⁻¹ := by
  rw [slope_reverse]
  induction w with
  | nil => simp [slope]
  | cons j w ih => simp [slope, ih, mul_comm]

theorem inverse_word_nonresonance (hcontract : ∀ j, |r j| < 1)
    (w : List (Fin J)) (hw : w ≠ []) :
    slope (fun j => (r j)⁻¹) w ≠ 1 := by
  have hs : slope r w.reverse ≠ 1 := by
    intro h
    have hlt := abs_slope_lt_one hcontract (List.reverse_ne_nil_iff.mpr hw)
    simp [h] at hlt
  rw [← List.reverse_reverse w, slope_inverse_reverse]
  intro h
  apply hs
  have hi := congrArg (fun x : ℚ => x⁻¹) h
  simpa using hi

theorem periodic_block_bound_nonpositive
    (hr0 : ∀ j, r j ≠ 0) (hr : ∀ j, padicValRat p (r j) ≤ 0)
    (hcontract : ∀ j, |r j| < 1)
    (hz : ∀ j, ValBound p B (centre r c j))
    (hunit : ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
      centre r c i = centre r c j)
    {w : List (Fin J)} (hw : w ≠ []) {y : ℚ}
    (hy : evalQ r c w y = y) : ValBound p B y := by
  have hr1 (j : Fin J) : r j ≠ 1 := by
    intro h
    simpa [h] using hcontract j
  have hfix : evalQ (fun j => (r j)⁻¹) (fun j => -c j / r j) w.reverse y = y := by
    simpa only [hy] using evalQ_inverse (c := c) hr0 w y
  apply periodic_block_bound_of_nonresonance
    (r := fun j => (r j)⁻¹) (c := fun j => -c j / r j)
    (fun j => inv_ne_zero (hr0 j))
    (fun j => by simpa only [padicValRat.inv] using neg_nonneg.mpr (hr j))
    (inverse_word_nonresonance hcontract)
    (fun j => by simpa only [inverse_centre hr0 hr1] using hz j)
    (fun i j hi hj => by
      rw [inverse_centre hr0 hr1, inverse_centre hr0 hr1]
      exact hunit i j
        (by simpa only [padicValRat.inv, neg_eq_zero] using hi)
        (by simpa only [padicValRat.inv, neg_eq_zero] using hj))
    (List.reverse_ne_nil_iff.mpr hw) hfix

end PeriodicAffine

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

variable (p : Fin 1 → ℕ) [∀ i, Fact (p i).Prime]

/-- Evaluate a one-coordinate family at 0 to use density of ℤ in ℤₚ. -/
theorem denseRange_singleton_int :
    DenseRange (fun n : ℤ => (fun i => (n : ℤ_[p i]))) := by
  intro x
  let f : ℤ_[p 0] → (∀ i, ℤ_[p i]) :=
    fun z i => Eq.rec (motive := fun j _ => ℤ_[p j]) z (Subsingleton.elim (0 : Fin 1) i)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    exact continuous_id
  have h := mem_closure_image hf.continuousAt (PadicInt.denseRange_intCast (x 0))
  have he : f (x 0) = x := by funext i; fin_cases i; rfl
  rw [he] at h
  apply closure_mono ?_ h
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, by funext i; fin_cases i; rfl⟩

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

variable (p : Fin 1 → ℕ) [∀ i, Fact (p i).Prime]

/-- The commutator gives a translation. Its integer multiples are dense
in the corresponding ideal of the p-adic integers. -/
theorem commutator_ideal_mem_positive_closure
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
    refine DenseRange.induction_on (denseRange_singleton_int p) u hclosed ?_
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

variable (p : Fin 1 → ℕ) [∀ i, Fact (p i).Prime]

theorem exists_target_element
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
  let δ (a : UnitAffine (∀ i, ℤ_[p i])) (i : Fin 1) : ℚ_[p i] :=
    (1 - localCoefficient p i (a.slope : ∀ i, ℤ_[p i])) *
      (q i - z i) / localCoefficient p i T
  have hδ (i : Fin 1) : Continuous (fun a => δ a i) := by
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
    have ht : translation (T * u) ∈ M := commutator_ideal_mem_positive_closure p hf hg u
    have hfm : f ^ m ∈ M := subset_closure <|
      (Submonoid.closure s).pow_mem (Submonoid.subset_closure hf) m
    exact M.mul_mem ht hfm
  have hslope (i : Fin 1) : localCoefficient p i (η.slope : ∀ i, ℤ_[p i]) =
      localCoefficient p i ((f ^ m).slope : ∀ i, ℤ_[p i]) := by
    simp [η, translation]
  have hregular (i : Fin 1) : localCoefficient p i (η.slope : ∀ i, ℤ_[p i]) ≠ 1 := by
    rw [hslope]
    exact hpow m hm i
  refine ⟨η, hη, hregular, ?_, ?_⟩
  · intro he
    have hi := hregular 0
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
    (p : Fin 1 → ℕ) [∀ a, Fact (p a).Prime]

def periodicPointsWithPrefix (r c : Fin J → ℚ) (u : List (Fin J)) : Set (∀ a, ℚ_[p a]) :=
  {q | ∃ v : List (Fin J), u ++ v ≠ [] ∧ ∀ a, (fixedPoint r c (u ++ v) : ℚ_[p a]) = q a}

theorem unit_periodicPointsWithPrefix_dense
    (hr0 : ∀ j, r j ≠ 0) (hcontract : ∀ j, |r j| < 1)
    (hu : ∀ a j, padicValRat (p a) (r j) = 0)
    {i j : Fin J} (hij : centre r c i ≠ centre r c j)
    (u : List (Fin J)) : Dense (periodicPointsWithPrefix p r c u) := by
  classical
  · obtain ⟨D, hD, b, hb⟩ := exists_integral_scaled_shifts c
    let F := integralAlphabet p r b hr0 hu
    let φ := localCoefficient p
    have hbfield (k : Fin J) (a : Fin 1) : φ a (F k).shift =
        (D : ℚ_[p a]) * (c k : ℚ_[p a]) := by
      simpa only [F, φ, word, mul_shift, one_shift, mul_zero, add_zero,
        PeriodicAffine.shift, mul_zero, zero_add, Rat.cast_mul, Rat.cast_natCast] using
        word_shift_coe p r c b D hb hr0 hu [k] a
    have hsfield (k : Fin J) (a : Fin 1) : φ a ((F k).slope : ∀ a, ℤ_[p a]) = (r k : ℚ_[p a]) :=
      alphabet_slope_coe p r b hr0 hu k a
    have hr1 (k : Fin J) : r k ≠ 1 := by intro h; simpa [h] using hcontract k
    let t : ℚ := (1 - r j) * c i - (1 - r i) * c j
    have ht : t ≠ 0 := swap_difference_ne_zero hr1 hij
    have hT (a : Fin 1) : φ a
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
    have hcentre (a : Fin 1) : φ a (F i).shift =
        (1 - φ a ((F i).slope : ∀ a, ℤ_[p a])) *
          ((D : ℚ_[p a]) * (centre r c i : ℚ_[p a])) := by
      rw [hbfield, hsfield]
      unfold centre
      push_cast
      have hd : (1 - (r i : ℚ_[p a])) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr (Ne.symm (hr1 i)) : (1 - r i : ℚ) ≠ 0)
      field_simp [hd]
    have hpowslope (m : ℕ) (a : Fin 1) : φ a (((F i) ^ m).slope : ∀ a, ℤ_[p a]) =
        ((r i : ℚ_[p a]) ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => simp only [pow_succ, mul_slope, Units.val_mul, map_mul, hsfield, ih]
    have hpow (m : ℕ) (hm : 0 < m) (a : Fin 1) :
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
    obtain ⟨η, hη, hreg, hne, hfix⟩ := exists_target_element p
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

variable (p : Fin 1 → ℕ) [∀ a, Fact (p a).Prime]

theorem balanced_periodicPointsWithPrefix_dense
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
  have hunitM (a : Fin 1) (k : Fin 3) : padicValRat (p a) (slope r (W k)) = 0 := by
    fin_cases k
    · simpa [W] using hneutral a
    · simpa [W] using (hunits a).1
    · simpa [W] using (hunits a).2
  have hcentresM : centre (fun k => slope r (W k)) (fun k => shift r c (W k)) 1 ≠
      centre (fun k => slope r (W k)) (fun k => shift r c (W k)) 2 := by
    simpa [W, centre, fixedPoint] using hdistinct
  have hmacro := unit_periodicPointsWithPrefix_dense p hrM hcontractM hunitM hcentresM [0]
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

open scoped BigOperators

variable {J : ℕ}

/-- When valuations have both signs, choose positive multiplicities
so that the product of slopes is a p-adic unit. -/
theorem exists_positive_balance_of_mixed (v : Fin J → ℤ)
    {i j : Fin J} (hi : 0 < v i) (hj : v j < 0) :
    ∃ n : Fin J → ℕ, (∀ k, 0 < n k) ∧ ∑ k, (n k : ℤ) * v k = 0 := by
  let A := v i
  let B := -v j
  let S := ∑ k, v k
  let m (k : Fin J) : ℤ := A * B +
    (if k = i then B * max (-S) 0 else 0) +
    (if k = j then A * max S 0 else 0)
  have hA : 0 < A := hi
  have hB : 0 < B := neg_pos.mpr hj
  have hm (k : Fin J) : 0 < m k := by
    have hbase := mul_pos hA hB
    have hx : 0 ≤ B * max (-S) 0 := mul_nonneg hB.le (le_max_right _ _)
    have hy : 0 ≤ A * max S 0 := mul_nonneg hA.le (le_max_right _ _)
    dsimp only [m]
    split_ifs <;> omega
  have hsum : ∑ k, m k * v k = A * B * S + B * max (-S) 0 * A + A * max S 0 * (-B) := by
    simp only [m, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum]
    dsimp only [A, B, S]
    ring
  refine ⟨fun k => (m k).toNat, fun k => ?_, ?_⟩
  · exact Int.pos_iff_toNat_pos.mp (hm k)
  · simp only [Int.toNat_of_nonneg (hm _).le]
    rw [hsum]
    by_cases hS : 0 ≤ S
    · rw [max_eq_right (neg_nonpos.mpr hS), max_eq_left hS]
      ring
    · have hS' : S ≤ 0 := le_of_not_ge hS
      rw [max_eq_left (neg_nonneg.mpr hS'), max_eq_right hS']
      ring

end PeriodicAffine

namespace PeriodicAffine

variable {J p : ℕ} [Fact p.Prime] {r c : Fin J → ℚ}

omit [Fact p.Prime] in
theorem pureCap_le_of_periodic_cap {B : ℕ}
    (hcap : ∀ w : List (Fin J), w ≠ [] →
      multiplicity p (fixedPoint r c w).den ≤ B) : pureCap p r c ≤ B := by
  apply Finset.sup_le
  intro j _
  simpa only [fixedPoint, shift, slope, mul_one, mul_zero, zero_add, centre] using
    hcap [j] (by simp)

theorem periodic_cap_iff_nonnegative
    (hr0 : ∀ j, r j ≠ 0) (hr : ∀ j, 0 ≤ padicValRat p (r j))
    (hcontract : ∀ j, |r j| < 1)
    (hunit : ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
      centre r c i = centre r c j) (B : ℕ) :
    (∀ w : List (Fin J), w ≠ [] → multiplicity p (fixedPoint r c w).den ≤ B) ↔
      pureCap p r c ≤ B := by
  constructor
  · exact pureCap_le_of_periodic_cap
  · intro hcap w hw
    have hcentre (j : Fin J) : ValBound p (-(B : ℤ)) (centre r c j) := by
      apply (cap_iff_valBound Fact.out _).mp
      exact (Finset.le_sup (Finset.mem_univ j)).trans hcap
    have hs1 : slope r w ≠ 1 := by
      intro he
      have hlt := abs_slope_lt_one hcontract hw
      simp [he] at hlt
    apply (cap_iff_valBound Fact.out _).mpr
    exact periodic_block_bound hr0 hr hcontract hcentre hunit hw (evalQ_fixedPoint hs1)

theorem periodic_cap_iff_nonpositive
    (hr0 : ∀ j, r j ≠ 0) (hr : ∀ j, padicValRat p (r j) ≤ 0)
    (hcontract : ∀ j, |r j| < 1)
    (hunit : ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
      centre r c i = centre r c j) (B : ℕ) :
    (∀ w : List (Fin J), w ≠ [] → multiplicity p (fixedPoint r c w).den ≤ B) ↔
      pureCap p r c ≤ B := by
  constructor
  · exact pureCap_le_of_periodic_cap
  · intro hcap w hw
    have hcentre (j : Fin J) : ValBound p (-(B : ℤ)) (centre r c j) := by
      apply (cap_iff_valBound Fact.out _).mp
      exact (Finset.le_sup (Finset.mem_univ j)).trans hcap
    have hs1 : slope r w ≠ 1 := by
      intro he
      have hlt := abs_slope_lt_one hcontract hw
      simp [he] at hlt
    apply (cap_iff_valBound Fact.out _).mpr
    exact periodic_block_bound_nonpositive hr0 hr hcontract hcentre hunit hw
      (evalQ_fixedPoint hs1)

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

omit [Fact p.Prime] in
theorem periodic_cap_iff_common_centre
    (hcontract : ∀ j, |r j| < 1)
    (hcentre : ∀ i j, centre r c i = centre r c j) (B : ℕ) :
    (∀ w : List (Fin J), w ≠ [] → multiplicity p (fixedPoint r c w).den ≤ B) ↔
      pureCap p r c ≤ B := by
  constructor
  · exact pureCap_le_of_periodic_cap
  · intro hcap w hw
    obtain ⟨j, u, rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [fixedPoint_eq_common_centre hcontract hcentre j (by simp)]
    exact (Finset.le_sup (Finset.mem_univ j)).trans hcap

end PeriodicAffine

namespace PeriodicAffine

open Set
open scoped BigOperators

variable {J p : ℕ} [Fact p.Prime] {r c : Fin J → ℚ}

theorem local_dense_of_positive_balance (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) (n : Fin J → ℕ) (hn : ∀ j, 0 < n j)
    (hbalance : ∑ j, (n j : ℤ) * padicValRat p (r j) = 0)
    {i j : Fin J} (hij : centre r c i ≠ centre r c j) :
    Dense (periodicLocalPoints p r c) := by
  let primes : Fin 1 → ℕ := fun _ => p
  have hdense := balanced_periodicPointsWithPrefix_dense primes
    hr0 hcontract n hn (fun _ => hbalance) hij []
  intro q
  have hcl := mem_closure_image (continuous_apply (0 : Fin 1)).continuousAt (hdense (fun _ => q))
  apply closure_mono ?_ hcl
  rintro _ ⟨z, ⟨v, hv, he⟩, rfl⟩
  exact ⟨v, by simpa using hv, by simpa using he 0⟩

/-- Two unit slopes with distinct fixed points suffice for density. -/
theorem local_dense_of_unit_pair (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) {i j : Fin J}
    (hi : padicValRat p (r i) = 0) (hj : padicValRat p (r j) = 0)
    (hij : centre r c i ≠ centre r c j) : Dense (periodicLocalPoints p r c) := by
  let W : Fin 2 → List (Fin J) := ![[i], [j]]
  have hW (k : Fin 2) : W k ≠ [] := by fin_cases k <;> simp [W]
  have hrM (k : Fin 2) : slope r (W k) ≠ 0 := slope_ne_zero hr0 _
  have hcontractM (k : Fin 2) : |slope r (W k)| < 1 := abs_slope_lt_one hcontract (hW k)
  have hunitM (a : Fin 1) (k : Fin 2) : padicValRat p (slope r (W k)) = 0 := by
    fin_cases k
    · simpa [W, slope] using hi
    · simpa [W, slope] using hj
  have hcentres : centre (fun k => slope r (W k)) (fun k => shift r c (W k)) 0 ≠
      centre (fun k => slope r (W k)) (fun k => shift r c (W k)) 1 := by
    simpa [W, centre, slope, shift] using hij
  have hdense := unit_periodicPointsWithPrefix_dense (fun _ : Fin 1 => p)
    hrM hcontractM hunitM hcentres []
  intro q
  have hcl := mem_closure_image (continuous_apply (0 : Fin 1)).continuousAt (hdense (fun _ => q))
  apply closure_mono ?_ hcl
  rintro _ ⟨z, ⟨v, hv, he⟩, rfl⟩
  refine ⟨v.flatMap W, ?_, ?_⟩
  · have hv' : v ≠ [] := by simpa using hv
    obtain ⟨k, v, rfl⟩ := List.exists_cons_of_ne_nil hv'
    simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun he => False.elim (hW k he)
  · rw [fixedPoint_flatMap W]
    simpa using he 0

theorem local_dense_of_mixed (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1)
    (hpos : ∃ i, 0 < padicValRat p (r i))
    (hneg : ∃ j, padicValRat p (r j) < 0)
    (hcentre : ¬ ∀ i j, centre r c i = centre r c j) :
    Dense (periodicLocalPoints p r c) := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  obtain ⟨n, hn, hbalance⟩ := exists_positive_balance_of_mixed (fun k => padicValRat p (r k)) hi hj
  push Not at hcentre
  obtain ⟨a, b, hab⟩ := hcentre
  exact local_dense_of_positive_balance hr0 hcontract n hn hbalance hab

theorem local_dense_of_not_boundedRegime (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) (hbad : ¬ boundedRegime p r c) :
    Dense (periodicLocalPoints p r c) := by
  classical
  by_cases hnonneg : ∀ j, 0 ≤ padicValRat p (r j)
  · have hunit : ¬ ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
        centre r c i = centre r c j := fun hc => hbad (Or.inl ⟨hnonneg, hc⟩)
    push Not at hunit
    obtain ⟨i, j, hi, hj, hij⟩ := hunit
    exact local_dense_of_unit_pair hr0 hcontract hi hj hij
  · by_cases hnonpos : ∀ j, padicValRat p (r j) ≤ 0
    · have hunit : ¬ ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 →
          centre r c i = centre r c j := fun hc => hbad (Or.inr (Or.inl ⟨hnonpos, hc⟩))
      push Not at hunit
      obtain ⟨i, j, hi, hj, hij⟩ := hunit
      exact local_dense_of_unit_pair hr0 hcontract hi hj hij
    · push Not at hnonneg hnonpos
      exact local_dense_of_mixed hr0 hcontract hnonpos hnonneg
        (fun hc => hbad (Or.inr (Or.inr hc)))

theorem periodic_cap_iff_of_boundedRegime (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) (hbounded : boundedRegime p r c) (B : ℕ) :
    (∀ w : List (Fin J), w ≠ [] → multiplicity p (fixedPoint r c w).den ≤ B) ↔ pureCap p r c ≤ B := by
  rcases hbounded with ⟨hr, hc⟩ | ⟨hr, hc⟩ | hc
  · exact periodic_cap_iff_nonnegative hr0 hr hcontract hc B
  · exact periodic_cap_iff_nonpositive hr0 hr hcontract hc B
  · exact periodic_cap_iff_common_centre hcontract hc B

end PeriodicAffine

namespace PeriodicAffine

open Set

variable {J p : ℕ} [Fact p.Prime] {r c : Fin J → ℚ}

theorem norm_le_pow_iff_den_cap (q : ℚ) (B : ℕ) :
    ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ B ↔ multiplicity p q.den ≤ B := by
  by_cases hq : q = 0
  · subst q
    simp only [Rat.cast_zero, norm_zero, Rat.den_zero, multiplicity_one_right, Nat.zero_le]
    exact iff_true_intro (by positivity)
  · rw [cap_iff_valBound (p := p) Fact.out q]
    simp only [ValBound, hq, false_or]
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hq]
    simp only [Rat.cast_zpow, Rat.cast_natCast]
    rw [← zpow_natCast]
    rw [zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)]
    omega

theorem isBounded_periodic_iff_exists_cap :
    Bornology.IsBounded (periodicLocalPoints p r c) ↔
      ∃ B : ℕ, ∀ w : List (Fin J), w ≠ [] → multiplicity p (fixedPoint r c w).den ≤ B := by
  constructor
  · intro hbound
    obtain ⟨C, hC⟩ := hbound.exists_norm_le
    obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt C
      (by exact_mod_cast (Fact.out : p.Prime).one_lt : 1 < (p : ℝ))
    refine ⟨B, fun w hw => ?_⟩
    apply (norm_le_pow_iff_den_cap (fixedPoint r c w) B).mp
    exact (hC _ ⟨w, hw, rfl⟩).trans hB.le
  · rintro ⟨B, hB⟩
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨(p : ℝ) ^ B, ?_⟩
    rintro q ⟨w, hw, rfl⟩
    exact (norm_le_pow_iff_den_cap (fixedPoint r c w) B).mpr (hB w hw)

theorem not_isBounded_of_dense {s : Set ℚ_[p]} (hs : Dense s) : ¬ Bornology.IsBounded s := by
  intro hbound
  obtain ⟨C, hC⟩ := hbound.exists_norm_le
  obtain ⟨q, hq⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have hclosed : IsClosed {x : ℚ_[p] | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
  have hsub : closure s ⊆ {x : ℚ_[p] | ‖x‖ ≤ C} := closure_minimal hC hclosed
  exact (not_lt_of_ge (hsub (hs q))) hq

theorem periodic_isBounded_iff_regime (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) :
    Bornology.IsBounded (periodicLocalPoints p r c) ↔ boundedRegime p r c := by
  constructor
  · intro hbound
    by_contra hbad
    exact not_isBounded_of_dense (local_dense_of_not_boundedRegime hr0 hcontract hbad) hbound
  · intro hregime
    apply isBounded_periodic_iff_exists_cap.mpr
    exact ⟨pureCap p r c, (periodic_cap_iff_of_boundedRegime hr0 hcontract hregime _).mpr le_rfl⟩

theorem periodic_cap_iff_regime_and_optimum (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) (B : ℕ) :
    (∀ w : List (Fin J), w ≠ [] → multiplicity p (fixedPoint r c w).den ≤ B) ↔
      boundedRegime p r c ∧ pureCap p r c ≤ B := by
  constructor
  · intro hcap
    have hbound := isBounded_periodic_iff_exists_cap.mpr ⟨B, hcap⟩
    exact ⟨(periodic_isBounded_iff_regime hr0 hcontract).mp hbound,
      pureCap_le_of_periodic_cap hcap⟩
  · rintro ⟨hregime, hB⟩
    exact (periodic_cap_iff_of_boundedRegime hr0 hcontract hregime B).mpr hB

theorem periodic_bounded_or_dense (hr0 : ∀ j, r j ≠ 0)
    (hcontract : ∀ j, |r j| < 1) :
    Bornology.IsBounded (periodicLocalPoints p r c) ∨ Dense (periodicLocalPoints p r c) := by
  by_cases hregime : boundedRegime p r c
  · exact Or.inl ((periodic_isBounded_iff_regime hr0 hcontract).mpr hregime)
  · exact Or.inr (local_dense_of_not_boundedRegime hr0 hcontract hregime)

theorem dichotomy : Dichotomy := by
  intro J p hp r c hr0 hcontract
  exact ⟨periodic_bounded_or_dense hr0 hcontract,
    periodic_isBounded_iff_regime hr0 hcontract,
    periodic_cap_iff_regime_and_optimum hr0 hcontract⟩

#print axioms dichotomy

end PeriodicAffine
