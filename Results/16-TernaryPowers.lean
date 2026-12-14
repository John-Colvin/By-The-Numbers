/-
A 3-adic Waring theorem with restricted digits

Choose ten base-3 strings of length n. Pick each digit independently and uniformly from {0, 1}.

For every integer d ≥ 2 not divisible by 3, the sum of their dth powers hits each residue modulo 3ⁿ with probability at least c(d)/3ⁿ, where c(d) > 0.

---

Leading zeros are allowed. The same constant works for every n ≥ 1
and every target residue.

More generally, for any integer d ≥ 2 let a be the exponent of 3 in d.
With 8 + s strings the lower bound holds whenever s ≥ 3^(a+1) − 1,
with a positive constant depending only on d and s.

There is also a limit theorem. Take u ≥ 8 strings whose last digit is
fixed at 1 and s further strings as above. All other digits are independent
and fair. Multiply the probability of hitting N modulo 3ⁿ by 3ⁿ.
These values converge uniformly in N to a function continuous in the
3-adic metric and bounded away from zero. The error is O((729/800)^n)
for fixed d, u and s.

For representations of sufficiently large integers by powers with restricted
digits see B. Green, Waring's problem with restricted digits, Theorem 1.1.
https://doi.org/10.1112/S0010437X24007723

For mean value estimates for systems with digital restrictions see
K. D. Biggs, Efficient congruencing in ellipsephic sets: the general case.
https://arxiv.org/abs/1912.04351

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

namespace TernaryPowers
open scoped BigOperators
set_option autoImplicit false

/-- The ordinary, finite ternary expansion omits 2. -/
def Restricted (x : ℕ) : Prop := 2 ∉ Nat.digits 3 x

instance (x : ℕ) : Decidable (Restricted x) := inferInstanceAs (Decidable (2 ∉ Nat.digits 3 x))

/-- `D k`: naturals below `3^k` whose ternary expansion omits the digit `2`. -/
def D (k : ℕ) : Finset ℕ := (Finset.range (3 ^ k)).filter Restricted

/-- Unit ternary Cantor words of length `K`: `D K` restricted to `v % 3 = 1`. -/
def UnitD (K : ℕ) : Finset ℕ := (D K).filter (fun v => v % 3 = 1)

/-- Normalized 3-adic local density for `u` unit ternary Cantor `d`-th powers modulo `3^t`. -/
noncomputable def localDensityUnitPow (d u K t N : ℕ) : ℝ :=
  (3 : ℝ) ^ t *
    (((Fintype.piFinset fun _ : Fin u => UnitD K).filter
      fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t = N % 3 ^ t).card : ℝ) /
    (((UnitD K).card : ℝ) ^ u)

/-- Normalized 3-adic local density for `u` unit and `sf` full ternary Cantor `d`-th powers. -/
noncomputable def localDensityMixedPow (d u sf K t N : ℕ) : ℝ :=
  (3 : ℝ) ^ t *
    ((((Fintype.piFinset fun _ : Fin u => UnitD K) ×ˢ
        (Fintype.piFinset fun _ : Fin sf => D K)).filter
      fun p => ((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin sf, (p.2 j) ^ d) % 3 ^ t =
        N % 3 ^ t).card : ℝ) /
    ((((UnitD K).card : ℝ) ^ u) * (((D K).card : ℝ) ^ sf))

/-- Continuous 3-adic limiting density for mixed ternary Cantor `d`-th powers. -/
noncomputable def limitingDensityMixedPow (d u sf N : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop fun t => localDensityMixedPow d u sf t t N

/-- All strings are sampled freely. Group the first eight together for counting. -/
noncomputable def hitProbability (d s n N : ℕ) : ℝ :=
  ((((Fintype.piFinset fun _ : Fin 8 => D n) ×ˢ
      (Fintype.piFinset fun _ : Fin s => D n)).filter
    fun p => ((∑ i : Fin 8, (p.1 i) ^ d) + ∑ j : Fin s, (p.2 j) ^ d) % 3 ^ n =
      N % 3 ^ n).card : ℝ) / (((D n).card : ℝ) ^ 8 * ((D n).card : ℝ) ^ s)

def UniformLowerBound (d s : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n N : ℕ, 1 ≤ n → c / 3 ^ n ≤ hitProbability d s n N

/-- The first u strings end in 1. The remaining s strings are unrestricted.
The density is 3^n times the probability of hitting the specified residue. -/
def MixedLimit (d u s : ℕ) : Prop :=
  ∃ A r c : ℝ, 0 ≤ A ∧ 0 < r ∧ r ≤ 729 / 800 ∧ 0 < c ∧
    (∀ n N : ℕ, 1 ≤ n → c ≤ localDensityMixedPow d u s n n N) ∧
    (∀ N : ℕ, c ≤ limitingDensityMixedPow d u s N) ∧
    (∀ n N : ℕ, 1 ≤ n →
      |localDensityMixedPow d u s n n N - limitingDensityMixedPow d u s N| ≤
        A * r ^ (n + 1) / (1 - r)) ∧
    (∀ n x y : ℕ, 1 ≤ n → x % 3 ^ n = y % 3 ^ n →
      |limitingDensityMixedPow d u s x - limitingDensityMixedPow d u s y| ≤
        2 * A * r ^ (n + 1) / (1 - r))

def Claim : Prop :=
  (∀ d : ℕ, 2 ≤ d → ¬ 3 ∣ d → UniformLowerBound d 2) ∧
  (∀ d s : ℕ, 2 ≤ d → 3 ^ (multiplicity (3 : ℕ) d + 1) - 1 ≤ s →
    UniformLowerBound d s ∧ ∀ u : ℕ, 8 ≤ u → MixedLimit d u s)

end TernaryPowers

/-! ## Proofs -/

namespace TernaryPowers
open scoped BigOperators
set_option autoImplicit false

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The standard additive character `e(x) = exp(2πi x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hsplit : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
    have h1 : e (x / 2) * e (x / 2) = e x := by rw [← e_add]; congr 1; ring
    have h2 : e (x / 2) * e (-(x / 2)) = 1 := by rw [← e_add]; simp [e_zero]
    linear_combination h1.symm + h2
  have hsin : e (x / 2) - e (-(x / 2)) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    unfold e
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : (2 : ℂ) * Real.pi * Complex.I * ((x / 2 : ℝ) : ℂ) =
        ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : (2 : ℂ) * Real.pi * Complex.I * ((-(x / 2) : ℝ) : ℂ) =
        -((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  rw [hsplit, norm_mul, norm_e, one_mul, hsin, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem restricted_iff (d : ℕ) : Restricted d ↔ d % 3 < 2 ∧ Restricted (d / 3) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Restricted]
  · unfold Restricted
    rw [Nat.digits_def' (by norm_num) hd]
    simp only [List.mem_cons, not_or]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem mem_D_zero (d : ℕ) : d ∈ D 0 ↔ d = 0 := by
  simp only [D, Finset.mem_filter, Finset.mem_range, pow_zero]
  constructor
  · rintro ⟨h, -⟩; omega
  · rintro rfl; exact ⟨by omega, by simp [Restricted]⟩

theorem mem_D_succ (k d : ℕ) : d ∈ D (k + 1) ↔ d % 3 < 2 ∧ d / 3 ∈ D k := by
  simp only [D, Finset.mem_filter, Finset.mem_range]
  rw [restricted_iff d, pow_succ]
  have : d / 3 < 3 ^ k ↔ d < 3 ^ k * 3 := Nat.div_lt_iff_lt_mul (by norm_num)
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, this.mpr h1, h3⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨this.mp h1, h2, h3⟩

theorem D_succ_eq (k : ℕ) :
    D (k + 1) = (D k).image (fun d => 3 * d) ∪ (D k).image (fun d => 3 * d + 1) := by
  ext d
  simp only [Finset.mem_union, Finset.mem_image, mem_D_succ]
  constructor
  · rintro ⟨h1, h2⟩
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1) with h | h
    · left; exact ⟨d / 3, h2, by omega⟩
    · right; exact ⟨d / 3, h2, by omega⟩
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · refine ⟨by omega, ?_⟩; rwa [show 3 * e / 3 = e by omega]
    · refine ⟨by omega, ?_⟩; rwa [show (3 * e + 1) / 3 = e by omega]

theorem sum_D_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ d ∈ D (k + 1), f d = ∑ d ∈ D k, (f (3 * d) + f (3 * d + 1)) := by
  rw [D_succ_eq, Finset.sum_union, Finset.sum_image, Finset.sum_image,
    Finset.sum_add_distrib]
  · intro x _ y _ h; simp only at h; omega
  · intro x _ y _ h; simp only at h; omega
  · rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨x, -, rfl⟩ := h1
    obtain ⟨y, -, hy⟩ := h2
    omega

theorem sum_D_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d ∈ D 0, f d = f 0 := by
  have : D 0 = {0} := by ext d; rw [mem_D_zero, Finset.mem_singleton]
  rw [this, Finset.sum_singleton]

theorem card_D (k : ℕ) : (D k).card = 2 ^ k := by
  induction k with
  | zero => rw [Finset.card_eq_sum_ones, sum_D_zero]; rfl
  | succ k ih =>
    rw [Finset.card_eq_sum_ones, sum_D_succ, Finset.sum_const, smul_eq_mul, ih, pow_succ]

theorem mem_D_add (k l d : ℕ) : d ∈ D (k + l) ↔ d % 3 ^ k ∈ D k ∧ d / 3 ^ k ∈ D l := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.zero_add, pow_zero, Nat.mod_one, Nat.div_one, mem_D_zero, true_and]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega, mem_D_succ, ih, mem_D_succ]
    have h1 : d % 3 ^ (k + 1) % 3 = d % 3 :=
      Nat.mod_mod_of_dvd d (dvd_pow_self 3 (by omega))
    have h2 : d % 3 ^ (k + 1) / 3 = d / 3 % 3 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : d / 3 / 3 ^ k = d / 3 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [h1, h2, h3]
    tauto

theorem sum_D_add {M : Type*} [AddCommMonoid M] (k l : ℕ) (f : ℕ → M) :
    ∑ v ∈ D (k + l), f v = ∑ u ∈ D k, ∑ w ∈ D l, f (u + 3 ^ k * w) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v _ => (v % 3 ^ k, v / 3 ^ k)) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_product]
    exact (mem_D_add k l v).mp hv
  · intro v₁ _ v₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← Nat.mod_add_div v₁ (3 ^ k), ← Nat.mod_add_div v₂ (3 ^ k), h.1, h.2]
  · intro p hp
    rw [Finset.mem_product] at hp
    have hu : p.1 < 3 ^ k := (Finset.mem_range.mp (Finset.mem_filter.mp hp.1).1)
    refine ⟨p.1 + 3 ^ k * p.2, ?_, ?_⟩
    · rw [mem_D_add]
      have hmod : (p.1 + 3 ^ k * p.2) % 3 ^ k = p.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      have hdiv : (p.1 + 3 ^ k * p.2) / 3 ^ k = p.2 := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]
      rw [hmod, hdiv]
      exact hp
    · ext
      · dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      · dsimp; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]
  · intro v _
    dsimp; rw [Nat.mod_add_div]

theorem sum_D_e (t : ℝ) (k : ℕ) :
    ∑ v ∈ D k, e (t * v / 3 ^ k) =
      (∏ i ∈ Finset.range k, (1 + e (t * 3 ^ i / 3 ^ k))) := by
  induction k generalizing t with
  | zero => simp [sum_D_zero, e_zero]
  | succ k ih =>
    rw [sum_D_succ]
    have hterm : ∀ d : ℕ, e (t * ((3 * d : ℕ) : ℝ) / 3 ^ (k + 1)) +
        e (t * ((3 * d + 1 : ℕ) : ℝ) / 3 ^ (k + 1)) =
        e (t * d / 3 ^ k) * (1 + e (t / 3 ^ (k + 1))) := by
      intro d
      have h3 : (3 : ℝ) ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
      have hA : t * ((3 * d : ℕ) : ℝ) / 3 ^ (k + 1) = t * d / 3 ^ k := by
        rw [h3]; push_cast; field_simp
      have hB : t * ((3 * d + 1 : ℕ) : ℝ) / 3 ^ (k + 1) =
          t * d / 3 ^ k + t / 3 ^ (k + 1) := by
        rw [h3]; push_cast; field_simp
      rw [hA, hB, e_add, mul_add, mul_one]
    simp_rw [hterm, ← Finset.sum_mul, ih t, Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range k, (1 + e (t * 3 ^ (i + 1) / 3 ^ (k + 1))) =
        ∏ i ∈ Finset.range k, (1 + e (t * 3 ^ i / 3 ^ k)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2; rw [pow_succ, pow_succ]; field_simp
    rw [hprod, pow_zero, mul_one]

/-- The normalized cosine weight `cf x = ‖1 + e x‖ / 2 = |cos(π x)|`. -/
noncomputable def cf (x : ℝ) : ℝ := ‖1 + e x‖ / 2

theorem cf_nonneg (x : ℝ) : 0 ≤ cf x := by unfold cf; positivity

theorem cf_le_one (x : ℝ) : cf x ≤ 1 := by
  unfold cf
  have h1 : ‖1 + e x‖ ≤ ‖(1 : ℂ)‖ + ‖e x‖ := norm_add_le _ _
  have h2 : ‖e x‖ = 1 := by
    unfold e
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_one, h2] at h1
  linarith

theorem prod_cf_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, cf (g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 : 0 ≤ cf (g a) := cf_nonneg _
    have h1 : cf (g a) ≤ 1 := cf_le_one _
    have h2 : 0 ≤ ∏ i ∈ s, cf (g i) := Finset.prod_nonneg fun i _ => cf_nonneg _
    nlinarith

theorem cf_add_int (x : ℝ) (n : ℤ) : cf (x + n) = cf x := by
  unfold cf; rw [e_add_int]

theorem e_half : e (1 / 2) = -1 := by
  unfold e
  have : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem cf_eq (x : ℝ) : cf x = |Real.cos (Real.pi * x)| := by
  unfold cf
  have h1 : 1 + e x = -(e (x + 1 / 2) - 1) := by rw [e_add, e_half]; ring
  rw [h1, norm_neg, norm_e_sub_one, mul_add, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]
  ring

theorem norm_sum_D_e (t : ℝ) (k : ℕ) :
    ‖∑ v ∈ D k, e (t * v / 3 ^ k)‖ =
      2 ^ k * ∏ j ∈ Finset.range k, cf (t / 3 ^ (j + 1)) := by
  rw [sum_D_e, norm_prod]
  have hprod : ∏ i ∈ Finset.range k, ‖1 + e (t * 3 ^ i / 3 ^ k)‖ =
      ∏ j ∈ Finset.range k, (2 * cf (t / 3 ^ (j + 1))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j < k := Finset.mem_range.mp hj
    unfold cf
    have hdiv : t * (3 : ℝ) ^ (k - 1 - j) / 3 ^ k = t / 3 ^ (j + 1) := by
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
        show k - 1 - j + (j + 1) = k by omega]
    rw [hdiv]; ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

def BellmanCond (φ h : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x < 1 →
    ∀ s₀ s₁ : ℕ, s₀ < 3 → s₁ < 3 → s₀ ≠ s₁ →
      φ ((x + s₀) / 3) * h ((x + s₀) / 3) + φ ((x + s₁) / 3) * h ((x + s₁) / 3) ≤
        2 * lam * h x

def Ctab : List ℕ := [1000000, 999248, 996993, 993239, 987990, 981256, 973045, 963371, 952248,
  939693, 925724, 910363, 893633, 875559, 856167, 835488, 813553, 790393, 766045, 740545,
  713930, 686242, 657522, 627813, 597160, 565608, 533206, 500002, 466046, 431389, 396084,
  360184, 323742, 286814, 249455, 211722, 173672, 135363, 96851, 58197, 19459]

def Cfull (k : ℕ) : ℕ := Ctab.getD (min k (81 - k)) 0

def hint (i : ℕ) : ℕ :=
  [8970, 9173, 9362, 9625, 9784, 9928, 10122, 10233, 10328, 10466, 10525, 10569, 10608, 10616,
    10608, 10569, 10525, 10466, 10328, 10233, 10122, 9928, 9784, 9625, 9362, 9173, 8970].getD i 0

def Cimg (i s : ℕ) : ℕ := max (Cfull (i + 27 * s)) (Cfull (i + 27 * s + 1))

theorem cert_table : ∀ i, i < 27 → ∀ s₀, s₀ < 3 → ∀ s₁, s₁ < 3 → s₀ ≠ s₁ →
    Cimg i s₀ * hint (i / 3 + 9 * s₀) + Cimg i s₁ * hint (i / 3 + 9 * s₁) ≤
      2 * 8071 * 100 * hint i := by
  decide

theorem hint_bounds : ∀ i, i < 27 → 8970 ≤ hint i ∧ hint i ≤ 10616 := by
  decide

def Pq (x : ℚ) : ℚ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 + 2 * x ^ 10 / 3628800

theorem table_rat :
    ∀ k : ℕ, k < 41 → Pq (3141592 * (k : ℚ) / 81000000) ≤ (Ctab.getD k 0 : ℚ) / 1000000 := by
  intro k hk
  interval_cases k <;> norm_num [Pq, Ctab]

theorem cos_taylor {x : ℝ} (hx : |x| ≤ 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 +
      2 * x ^ 10 / 3628800 := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 10) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num; linarith)
  have hre : (∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
    simp [Finset.sum_range_succ, Nat.factorial, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  have hcos : (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x :=
    Complex.exp_ofReal_mul_I_re x
  have h1 := Complex.re_le_norm (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))
  rw [Complex.sub_re, hcos, hre] at h1
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  have h10 : |x| ^ 10 = x ^ 10 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, pow_mul, sq_abs]
  rw [h10] at hb
  norm_num [Nat.factorial] at hb
  linarith

theorem cos_table {k : ℕ} (hk : k ≤ 40) :
    |Real.cos (Real.pi * ((k : ℝ) / 81))| ≤ (Ctab.getD k 0 : ℝ) / 1000000 := by
  have hpi := Real.pi_gt_d6
  have hk' : (k : ℝ) ≤ 40 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set q : ℝ := 3141592 * (k : ℝ) / 81000000 with hq
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ Real.pi * ((k : ℝ) / 81) := by rw [hq]; norm_num at hpi; nlinarith
  have hhalf : Real.pi * ((k : ℝ) / 81) ≤ Real.pi / 2 := by
    have : (k : ℝ) / 81 ≤ 1 / 2 := by linarith
    nlinarith [Real.pi_pos]
  have hnn : 0 ≤ Real.cos (Real.pi * ((k : ℝ) / 81)) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) hhalf
  have hmono : Real.cos (Real.pi * ((k : ℝ) / 81)) ≤ Real.cos q :=
    Real.cos_le_cos_of_nonneg_of_le_pi hq0 (by linarith [Real.pi_pos]) hqle
  have htay := cos_taylor (x := q) (by rw [abs_of_nonneg hq0, hq]; linarith)
  have hrat := table_rat k (by omega)
  have hR : ((Pq (3141592 * (k : ℚ) / 81000000) : ℚ) : ℝ) ≤
      (((Ctab.getD k 0 : ℚ) / 1000000 : ℚ) : ℝ) := by exact_mod_cast hrat
  unfold Pq at hR; push_cast at hR
  rw [abs_of_nonneg hnn]; rw [hq] at htay; linarith

theorem cos_full {k : ℕ} (hk : k ≤ 81) :
    |Real.cos (Real.pi * ((k : ℝ) / 81))| ≤ (Cfull k : ℝ) / 1000000 := by
  unfold Cfull
  by_cases h : k ≤ 40
  · rw [show min k (81 - k) = k by omega]; exact cos_table h
  · rw [show min k (81 - k) = 81 - k by omega]
    have := cos_table (k := 81 - k) (by omega)
    have hc : ((81 - k : ℕ) : ℝ) = 81 - k := by rw [Nat.cast_sub hk]; norm_num
    rw [hc, show Real.pi * ((81 - (k : ℝ)) / 81) = Real.pi - Real.pi * ((k : ℝ) / 81) by ring,
      Real.cos_pi_sub, abs_neg] at this
    exact this

theorem abs_cos_quasiconvex {a b y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hyb : y ≤ b) (hb : b ≤ 1) :
    |Real.cos (Real.pi * y)| ≤ max |Real.cos (Real.pi * a)| |Real.cos (Real.pi * b)| := by
  have hpi := Real.pi_pos
  rcases le_total y (1 / 2) with hy | hy
  · have h1 : 0 ≤ Real.cos (Real.pi * y) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have h2 : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi * a) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    rw [abs_of_nonneg h1]
    exact le_max_of_le_left (h2.trans (le_abs_self _))
  · have h1 : Real.cos (Real.pi * y) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have h2 : Real.cos (Real.pi * b) ≤ Real.cos (Real.pi * y) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
    rw [abs_of_nonpos h1]
    exact le_max_of_le_right ((neg_le_neg h2).trans (neg_le_abs _))

noncomputable def hstep (x : ℝ) : ℝ := (hint ⌊27 * x⌋₊ : ℝ)

theorem hstep_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 8970 ≤ hstep x ∧ hstep x ≤ 10616 := by
  have hi : ⌊27 * x⌋₊ < 27 := by
    rw [Nat.floor_lt (by positivity)]; push_cast; linarith
  obtain ⟨h1, h2⟩ := hint_bounds _ hi
  unfold hstep
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem child_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {s : ℕ} (hs : s < 3) :
    hstep ((x + s) / 3) = hint (⌊27 * x⌋₊ / 3 + 9 * s) ∧
      cf ((x + s) / 3) ≤ (Cimg ⌊27 * x⌋₊ s : ℝ) / 1000000 := by
  set i := ⌊27 * x⌋₊ with hi_def
  have hi : i < 27 := by rw [hi_def, Nat.floor_lt (by positivity)]; push_cast; linarith
  have hil : (i : ℝ) ≤ 27 * x := Nat.floor_le (by positivity)
  have hiu : 27 * x < i + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · unfold hstep; congr 2
    rw [Nat.floor_eq_iff (by positivity)]
    have n1 : 3 * (i / 3) ≤ i := Nat.mul_div_le i 3
    have n2 : i + 1 ≤ 3 * (i / 3) + 3 := by omega
    have r1 : (3 : ℝ) * ((i / 3 : ℕ) : ℝ) ≤ i := by exact_mod_cast n1
    have r2 : (i : ℝ) + 1 ≤ 3 * ((i / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast n2
    push_cast; constructor <;> linarith
  · rw [cf_eq]
    have hA : ((i + 27 * s : ℕ) : ℝ) / 81 ≤ (x + s) / 3 := by push_cast; linarith
    have hB' : (x + s) / 3 ≤ ((i + 27 * s + 1 : ℕ) : ℝ) / 81 := by push_cast; linarith
    have hn : i + 27 * s + 1 ≤ 81 := by omega
    have hq := abs_cos_quasiconvex (by positivity) hA hB'
      (by rw [div_le_one (by norm_num)]; exact_mod_cast hn)
    refine hq.trans (max_le ?_ ?_)
    · refine (cos_full (by omega)).trans ?_; gcongr; exact_mod_cast le_max_left _ _
    · refine (cos_full hn).trans ?_; gcongr; exact_mod_cast le_max_right _ _

theorem bellman_cert : BellmanCond cf hstep (8071 / 10000) := by
  intro x hx0 hx1 s₀ s₁ hs₀ hs₁ hne
  have hi : ⌊27 * x⌋₊ < 27 := by rw [Nat.floor_lt (by positivity)]; push_cast; linarith
  obtain ⟨e0, c0⟩ := child_bound hx0 hx1 hs₀
  obtain ⟨e1, c1⟩ := child_bound hx0 hx1 hs₁
  have hc := cert_table _ hi _ hs₀ _ hs₁ hne
  have hcR : (Cimg ⌊27 * x⌋₊ s₀ : ℝ) * hint (⌊27 * x⌋₊ / 3 + 9 * s₀) +
      (Cimg ⌊27 * x⌋₊ s₁ : ℝ) * hint (⌊27 * x⌋₊ / 3 + 9 * s₁) ≤
        2 * 8071 * 100 * hint ⌊27 * x⌋₊ := by exact_mod_cast hc
  rw [e0, e1]
  have h0 : (0 : ℝ) ≤ hint (⌊27 * x⌋₊ / 3 + 9 * s₀) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ hint (⌊27 * x⌋₊ / 3 + 9 * s₁) := Nat.cast_nonneg _
  unfold hstep
  calc cf ((x + s₀) / 3) * hint (⌊27 * x⌋₊ / 3 + 9 * s₀) +
        cf ((x + s₁) / 3) * hint (⌊27 * x⌋₊ / 3 + 9 * s₁)
      ≤ (Cimg ⌊27 * x⌋₊ s₀ : ℝ) / 1000000 * hint (⌊27 * x⌋₊ / 3 + 9 * s₀) +
        (Cimg ⌊27 * x⌋₊ s₁ : ℝ) / 1000000 * hint (⌊27 * x⌋₊ / 3 + 9 * s₁) := by gcongr
    _ ≤ 2 * (8071 / 10000) * hint ⌊27 * x⌋₊ := by linarith

/-- Canonical residue in `[0, 3^k)` of an integer `z`, divided by `3^k`. -/
noncomputable def Xint (z : ℤ) (k : ℕ) : ℝ :=
  ((z % (3 ^ k : ℤ) : ℤ) : ℝ) / (3 : ℝ) ^ k

theorem Xint_mem (z : ℤ) (k : ℕ) : 0 ≤ Xint z k ∧ Xint z k < 1 := by
  unfold Xint
  have hpos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  have h0 : (0 : ℤ) ≤ z % (3 ^ k : ℤ) := Int.emod_nonneg z hpos.ne'
  have h1 : z % (3 ^ k : ℤ) < (3 : ℤ) ^ k := Int.emod_lt_of_pos z hpos
  have hr0 : (0 : ℝ) ≤ (z % (3 ^ k : ℤ) : ℝ) := by exact_mod_cast h0
  have hr1 : (z % (3 ^ k : ℤ) : ℝ) < (3 : ℝ) ^ k := by exact_mod_cast h1
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hr1⟩

theorem cf_Xint (z : ℤ) (k : ℕ) : cf ((z : ℝ) / 3 ^ k) = cf (Xint z k) := by
  unfold Xint
  have hdiv : z = (3 : ℤ) ^ k * (z / (3 ^ k : ℤ)) + z % (3 ^ k : ℤ) :=
    (Int.mul_ediv_add_emod z (3 ^ k : ℤ)).symm
  have hR : (z : ℝ) / (3 : ℝ) ^ k =
      ((z % (3 ^ k : ℤ) : ℤ) : ℝ) / (3 : ℝ) ^ k + (z / (3 ^ k : ℤ) : ℤ) := by
    have h1 : (z : ℝ) = (3 : ℝ) ^ k * ((z / (3 ^ k : ℤ) : ℤ) : ℝ) +
        (z % (3 ^ k : ℤ) : ℝ) := by exact_mod_cast hdiv
    rw [h1]
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  rw [hR, cf_add_int]

theorem Xint_congr {z₁ z₂ : ℤ} {k : ℕ} (h : ((3 : ℤ) ^ k) ∣ z₁ - z₂) :
    Xint z₁ k = Xint z₂ k := by
  unfold Xint
  have hm : z₁ % (3 ^ k : ℤ) = z₂ % (3 ^ k : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  rw [hm]

theorem Xint_lift {z₀ z₁ : ℤ} {k : ℕ} (h : ((3 : ℤ) ^ k) ∣ z₁ - z₀) :
    ∃ s : ℕ, s < 3 ∧ Xint z₁ (k + 1) = (Xint z₀ k + s) / 3 ∧
      ((3 : ℤ) ^ (k + 1)) ∣ (z₁ - (z₀ % (3 ^ k : ℤ) + (3 : ℤ) ^ k * s)) := by
  have hpos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  have hmod : z₁ % (3 ^ k : ℤ) = z₀ % (3 ^ k : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  set r := z₁ % (3 ^ (k + 1) : ℤ) with hr_def
  have hr0 : 0 ≤ r := Int.emod_nonneg z₁ (by positivity)
  have hr1 : r < (3 : ℤ) ^ (k + 1) := Int.emod_lt_of_pos z₁ (by positivity)
  have hrmod : r % (3 ^ k : ℤ) = z₀ % (3 ^ k : ℤ) := by
    rw [← hmod, hr_def, Int.emod_emod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ k))]
  set q := r / (3 ^ k : ℤ) with hq_def
  have hq0 : 0 ≤ q := Int.ediv_nonneg hr0 hpos.le
  have hq3 : q < 3 := by
    rw [hq_def, Int.ediv_lt_iff_lt_mul hpos]
    simpa [pow_succ, mul_comm] using hr1
  have hr_eq : r = z₀ % (3 ^ k : ℤ) + (3 : ℤ) ^ k * q := by
    have := Int.mul_ediv_add_emod r (3 ^ k : ℤ)
    linarith
  refine ⟨q.toNat, by omega, ?_, ?_⟩
  · unfold Xint
    rw [← hr_def, hr_eq]
    have hqnat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    have hqR : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hqnat
    rw [hqR, pow_succ]
    push_cast
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  · have hqnat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    rw [hqnat, ← hr_eq, hr_def]
    exact ⟨z₁ / (3 ^ (k + 1) : ℤ), by linarith [Int.mul_ediv_add_emod z₁ (3 ^ (k + 1) : ℤ)]⟩

/-- Abstract 2-of-3 polynomial Bellman induction: for any function `f : ℕ → ℤ` whose
`i`-th trit perturbation shifts `f` by a multiple of `3^(J + i)` coprime to `3` modulo
`3^(J + i + 1)`, the `m`-step product summed over `D (m + n)` contracts by `2^n (2λ)^m`. -/
theorem bellman_tree_poly {h : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hB : BellmanCond cf h lam)
    (J : ℕ) (m n : ℕ) (f : ℕ → ℤ)
    (hstep_f : ∀ (i : ℕ) (u : ℕ), i < m →
      ((3 : ℤ) ^ (J + i)) ∣ f (u + 3 ^ i) - f u ∧
      ¬ ((3 : ℤ) ^ (J + i + 1)) ∣ f (u + 3 ^ i) - f u)
    (hcong_f : ∀ (i : ℕ) (u v : ℕ), i ≤ m →
      (3 ^ i) ∣ (u : ℤ) - v → ((3 : ℤ) ^ (J + i)) ∣ f u - f v) :
    ∑ v ∈ D (m + n), (∏ i ∈ Finset.range m, cf ((f v : ℝ) / 3 ^ (J + i + 1))) *
        h (Xint (f v) (J + m)) ≤
      2 ^ n * (2 * lam) ^ m * h (Xint (f 0) J) := by
  induction m generalizing J f with
  | zero =>
    simp only [zero_add, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero, mul_one,
      add_zero]
    have hconst : ∀ v ∈ D n, h (Xint (f v) J) = h (Xint (f 0) J) := by
      intro v _
      congr 1
      apply Xint_congr
      have := hcong_f 0 v 0 le_rfl (by simp)
      simpa using this
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_D, nsmul_eq_mul]
    push_cast; rfl
  | succ m ih =>
    rw [show m + 1 + n = 1 + (m + n) by omega, sum_D_add 1 (m + n)]
    have hD1 : D 1 = {0, 1} := by
      ext x; simp only [D, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, pow_one]
      constructor
      · rintro ⟨h1, h2⟩; rw [restricted_iff] at h2; omega
      · rintro (rfl | rfl)
        · exact ⟨by norm_num, by simp [Restricted]⟩
        · exact ⟨by norm_num, by rw [restricted_iff]; exact ⟨by norm_num, by simp [Restricted]⟩⟩
    rw [hD1, Finset.sum_pair (by norm_num), pow_one]
    have hbranch : ∀ ε ∈ ({0, 1} : Finset ℕ),
        ∑ w ∈ D (m + n),
          (∏ i ∈ Finset.range (m + 1), cf ((f (ε + 3 * w) : ℝ) / 3 ^ (J + i + 1))) *
            h (Xint (f (ε + 3 * w)) (J + (m + 1))) ≤
        cf (Xint (f ε) (J + 1)) * (2 ^ n * (2 * lam) ^ m * h (Xint (f ε) (J + 1))) := by
      intro ε _
      have hfactor : ∀ w ∈ D (m + n),
          (∏ i ∈ Finset.range (m + 1), cf ((f (ε + 3 * w) : ℝ) / 3 ^ (J + i + 1))) *
            h (Xint (f (ε + 3 * w)) (J + (m + 1))) =
          cf (Xint (f ε) (J + 1)) *
            ((∏ i ∈ Finset.range m, cf ((f (ε + 3 * w) : ℝ) / 3 ^ ((J + 1) + i + 1))) *
              h (Xint (f (ε + 3 * w)) ((J + 1) + m))) := by
        intro w _
        rw [Finset.prod_range_succ']
        have h0 : cf ((f (ε + 3 * w) : ℝ) / 3 ^ (J + 0 + 1)) = cf (Xint (f ε) (J + 1)) := by
          rw [cf_Xint]; congr 1
          apply Xint_congr
          have hc := hcong_f 1 (ε + 3 * w) ε (by omega) ⟨w, by push_cast; ring⟩
          simpa using hc
        rw [h0]
        have hidx : ∏ i ∈ Finset.range m, cf ((f (ε + 3 * w) : ℝ) / 3 ^ (J + (i + 1) + 1)) =
            ∏ i ∈ Finset.range m, cf ((f (ε + 3 * w) : ℝ) / 3 ^ ((J + 1) + i + 1)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [show J + (i + 1) + 1 = (J + 1) + i + 1 by omega]
        rw [hidx, show J + (m + 1) = (J + 1) + m by omega]
        ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (cf_nonneg _)
      have hsub := ih (J + 1) (fun w => f (ε + 3 * w))
        (fun i u hi => by
          have h1 := hstep_f (i + 1) (ε + 3 * u) (by omega)
          have heq : ε + 3 * (u + 3 ^ i) = ε + 3 * u + 3 ^ (i + 1) := by rw [pow_succ']; ring
          rw [heq, show J + 1 + i = J + (i + 1) by omega]
          exact h1)
        (fun i u v hi huv => by
          have h1 := hcong_f (i + 1) (ε + 3 * u) (ε + 3 * v) (by omega) (by
            obtain ⟨q, hq⟩ := huv
            exact ⟨q, by rw [pow_succ']; push_cast; linarith⟩)
          simpa [show J + 1 + i = J + (i + 1) by omega] using h1)
      simpa using hsub
    have hb0 := hbranch 0 (by simp)
    have hb1 := hbranch 1 (by simp)
    have hlift0 := Xint_lift (z₀ := f 0) (z₁ := f 0) (k := J) (by simp)
    have hlift1 := Xint_lift (z₀ := f 0) (z₁ := f 1) (k := J) (by
      have := (hstep_f 0 0 (by omega)).1; simpa using this)
    obtain ⟨s₀, hs₀, he0, hd0⟩ := hlift0
    obtain ⟨s₁, hs₁, he1, hd1⟩ := hlift1
    have hne : s₀ ≠ s₁ := by
      intro heq
      subst heq
      have hdiff : ((3 : ℤ) ^ (J + 1)) ∣ f 1 - f 0 := by
        have hsub : f 1 - f 0 =
            (f 1 - ((f 0) % (3 ^ J : ℤ) + (3 : ℤ) ^ J * s₀)) -
            (f 0 - ((f 0) % (3 ^ J : ℤ) + (3 : ℤ) ^ J * s₀)) := by ring
        rw [hsub]
        exact dvd_sub hd1 hd0
      have hnd := (hstep_f 0 0 (by omega)).2
      simp only [pow_zero, zero_add, add_zero] at hnd
      exact hnd hdiff
    obtain ⟨hx0, hx1⟩ := Xint_mem (f 0) J
    have hBell := hB (Xint (f 0) J) hx0 hx1 s₀ s₁ hs₀ hs₁ hne
    rw [← he0, ← he1] at hBell
    have hfac_nn : 0 ≤ (2 : ℝ) ^ n * (2 * lam) ^ m := by positivity
    calc ∑ w ∈ D (m + n),
            (∏ i ∈ Finset.range (m + 1), cf ((f (0 + 3 * w) : ℝ) / 3 ^ (J + i + 1))) *
              h (Xint (f (0 + 3 * w)) (J + (m + 1))) +
          ∑ w ∈ D (m + n),
            (∏ i ∈ Finset.range (m + 1), cf ((f (1 + 3 * w) : ℝ) / 3 ^ (J + i + 1))) *
              h (Xint (f (1 + 3 * w)) (J + (m + 1)))
        ≤ cf (Xint (f 0) (J + 1)) * (2 ^ n * (2 * lam) ^ m * h (Xint (f 0) (J + 1))) +
          cf (Xint (f 1) (J + 1)) * (2 ^ n * (2 * lam) ^ m * h (Xint (f 1) (J + 1))) :=
          add_le_add hb0 hb1
      _ = (2 ^ n * (2 * lam) ^ m) *
          (cf (Xint (f 0) (J + 1)) * h (Xint (f 0) (J + 1)) +
            cf (Xint (f 1) (J + 1)) * h (Xint (f 1) (J + 1))) := by ring
      _ ≤ (2 ^ n * (2 * lam) ^ m) * (2 * lam * h (Xint (f 0) J)) :=
          mul_le_mul_of_nonneg_left hBell hfac_nn
      _ = 2 ^ n * (2 * lam) ^ (m + 1) * h (Xint (f 0) J) := by rw [pow_succ]; ring

/-- Normalized 3-adic unit-word `d`-th power character at conductor `3^t`. -/
noncomputable def charUnitPow (d K t : ℕ) (a : ℤ) : ℂ :=
  (∑ v ∈ UnitD K, e (((a * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) / ((UnitD K).card : ℂ)

/-- Normalized 3-adic full-word `d`-th power character at conductor `3^t`. -/
noncomputable def charFullPow (d K t : ℕ) (a : ℤ) : ℂ :=
  (∑ v ∈ D K, e (((a * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) / ((D K).card : ℂ)

theorem mem_UnitD {K v : ℕ} : v ∈ UnitD K ↔ v ∈ D K ∧ v % 3 = 1 := by
  simp [UnitD]

theorem mem_UnitD_succ {k v : ℕ} : v ∈ UnitD (k + 1) ↔ v % 3 = 1 ∧ v / 3 ∈ D k := by
  rw [mem_UnitD, mem_D_succ]
  constructor
  · rintro ⟨⟨_, hdiv⟩, hmod⟩; exact ⟨hmod, hdiv⟩
  · rintro ⟨hmod, hdiv⟩; exact ⟨⟨by omega, hdiv⟩, hmod⟩

theorem UnitD_succ_eq (k : ℕ) :
    UnitD (k + 1) = (D k).image (fun w => 1 + 3 * w) := by
  ext v
  simp only [mem_UnitD_succ, Finset.mem_image]
  constructor
  · rintro ⟨hmod, hdiv⟩
    exact ⟨v / 3, hdiv, by omega⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by omega, by simpa [Nat.add_mul_div_left _ _ (by norm_num : 0 < 3)] using hw⟩

theorem card_UnitD_succ (k : ℕ) : (UnitD (k + 1)).card = 2 ^ k := by
  rw [UnitD_succ_eq, Finset.card_image_of_injective _ (fun a b h => by omega), card_D]

theorem card_UnitD {K : ℕ} (hK : 1 ≤ K) : (UnitD K).card = 2 ^ (K - 1) := by
  rcases K with _ | k
  · omega
  · simpa using card_UnitD_succ k

theorem one_mem_UnitD {K : ℕ} (hK : 1 ≤ K) : 1 ∈ UnitD K := by
  rcases K with _ | k
  · omega
  · rw [UnitD_succ_eq, Finset.mem_image]
    refine ⟨0, ?_, by norm_num⟩
    induction k with
    | zero => exact (mem_D_zero 0).mpr rfl
    | succ j ih => rw [mem_D_succ]; exact ⟨by norm_num, by simpa using ih⟩

theorem zero_mem_D (K : ℕ) : 0 ∈ D K := by
  induction K with
  | zero => exact (mem_D_zero 0).mpr rfl
  | succ j ih => rw [mem_D_succ]; exact ⟨by norm_num, by simpa using ih⟩

theorem one_mem_D {K : ℕ} (hK : 1 ≤ K) : 1 ∈ D K :=
  (mem_UnitD.mp (one_mem_UnitD hK)).1

theorem lt_of_mem_D {K v : ℕ} (h : v ∈ D K) : v < 3 ^ K :=
  Finset.mem_range.mp (Finset.mem_filter.mp h).1

theorem lt_of_mem_UnitD {K v : ℕ} (h : v ∈ UnitD K) : v < 3 ^ K :=
  lt_of_mem_D (mem_UnitD.mp h).1

theorem mem_UnitD_add {t l v : ℕ} (ht : 1 ≤ t) :
    v ∈ UnitD (t + l) ↔ v % 3 ^ t ∈ UnitD t ∧ v / 3 ^ t ∈ D l := by
  have h3dvd : 3 ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  rw [mem_UnitD, mem_D_add, mem_UnitD]
  have hmod : (v % 3 ^ t) % 3 = v % 3 := Nat.mod_mod_of_dvd v h3dvd
  rw [hmod]
  tauto

theorem sum_UnitD_add {M : Type*} [AddCommMonoid M] {t : ℕ} (ht : 1 ≤ t) (l : ℕ)
    (f : ℕ → M) :
    ∑ v ∈ UnitD (t + l), f v = ∑ u ∈ UnitD t, ∑ w ∈ D l, f (u + 3 ^ t * w) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.1 + 3 ^ t * p.2)
  · intro p hp
    simp only [Finset.mem_product] at hp
    rw [mem_UnitD_add ht]
    have hlt := lt_of_mem_UnitD hp.1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    exact hp
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product] at hp₁ hp₂
    have hlt1 := lt_of_mem_UnitD hp₁.1
    have hlt2 := lt_of_mem_UnitD hp₂.1
    have hm := congrArg (· % 3 ^ t) heq
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2] at hm
    have hd := congrArg (· / 3 ^ t) heq
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt1, zero_add,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt2, zero_add] at hd
    exact Prod.ext hm hd
  · intro v hv
    rw [mem_UnitD_add ht] at hv
    exact ⟨(v % 3 ^ t, v / 3 ^ t), Finset.mem_product.mpr hv, Nat.mod_add_div v (3 ^ t)⟩
  · intro _ _; rfl

private lemma e_pow_add_mul (d t : ℕ) (a : ℤ) (u w : ℕ) :
    e (((a * ((u + 3 ^ t * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
      e (((a * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by
  have hmod : (((u + 3 ^ t * w : ℕ) : ℤ) ^ d) ≡ (u : ℤ) ^ d [ZMOD (3 : ℤ) ^ t] := by
    apply Int.ModEq.pow
    rw [Int.modEq_iff_dvd]
    refine ⟨-(w : ℤ), ?_⟩
    push_cast; ring
  have hdvd : (3 : ℤ) ^ t ∣ (a * ((u + 3 ^ t * w : ℕ) : ℤ) ^ d - a * (u : ℤ) ^ d) := by
    have hsub : (3 : ℤ) ^ t ∣ ((u + 3 ^ t * w : ℕ) : ℤ) ^ d - (u : ℤ) ^ d :=
      Int.modEq_iff_dvd.mp hmod.symm
    rcases hsub with ⟨q, hq⟩
    exact ⟨a * q, by linear_combination a * hq⟩
  rcases hdvd with ⟨q, hq⟩
  have h3ne : (3 : ℝ) ^ t ≠ 0 := by positivity
  have harg : (((a * ((u + 3 ^ t * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
      (((a * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) + (q : ℝ) := by
    have hqR : ((a * ((u + 3 ^ t * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) -
        ((a * (u : ℤ) ^ d : ℤ) : ℝ) = (3 : ℝ) ^ t * (q : ℝ) := by exact_mod_cast hq
    field_simp [h3ne]; linarith
  rw [harg, e_add_int]

/-- Exact `K`-independence of `charUnitPow d K t a` for all `1 ≤ t ≤ K`. -/
theorem charUnitPow_eq_self {d K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (a : ℤ) :
    charUnitPow d K t a = charUnitPow d t t a := by
  have hKeq : K = t + (K - t) := by omega
  unfold charUnitPow
  rw [hKeq, sum_UnitD_add ht (K - t)]
  have hinner : ∀ u ∈ UnitD t,
      ∑ w ∈ D (K - t), e (((a * ((u + 3 ^ t * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
        (2 : ℂ) ^ (K - t) * e (((a * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by
    intro u _
    rw [Finset.sum_congr rfl fun w _ => e_pow_add_mul d t a u w,
      Finset.sum_const, card_D, nsmul_eq_mul]
    push_cast; rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    card_UnitD (by omega : 1 ≤ t + (K - t)), card_UnitD ht]
  have hpow : (2 : ℂ) ^ (t + (K - t) - 1) = (2 : ℂ) ^ (K - t) * (2 : ℂ) ^ (t - 1) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hpow]
  have hne : (2 : ℂ) ^ (K - t) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ hne]

/-- Exact `K`-independence of `charFullPow d K t a` for all `t ≤ K`. -/
theorem charFullPow_eq_self {d K t : ℕ} (htK : t ≤ K) (a : ℤ) :
    charFullPow d K t a = charFullPow d t t a := by
  have hKeq : K = t + (K - t) := by omega
  unfold charFullPow
  rw [hKeq, sum_D_add t (K - t)]
  have hinner : ∀ u ∈ D t,
      ∑ w ∈ D (K - t), e (((a * ((u + 3 ^ t * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
        (2 : ℂ) ^ (K - t) * e (((a * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by
    intro u _
    rw [Finset.sum_congr rfl fun w _ => e_pow_add_mul d t a u w,
      Finset.sum_const, card_D, nsmul_eq_mul]
    push_cast; rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, card_D, card_D]
  have hpow : (2 : ℂ) ^ (t + (K - t)) = (2 : ℂ) ^ (K - t) * (2 : ℂ) ^ t := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hpow]
  have hne : (2 : ℂ) ^ (K - t) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ hne]

theorem charUnitPow_norm_le_one (d K t : ℕ) (a : ℤ) : ‖charUnitPow d K t a‖ ≤ 1 := by
  unfold charUnitPow
  rw [norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  calc
    ‖∑ v ∈ UnitD K, e (((a * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)‖ ≤
        ∑ v ∈ UnitD K, ‖e (((a * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)‖ := norm_sum_le _ _
    _ = ((UnitD K).card : ℝ) := by simp [norm_e]

theorem charFullPow_norm_le_one (d K t : ℕ) (a : ℤ) : ‖charFullPow d K t a‖ ≤ 1 := by
  unfold charFullPow
  rw [norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  calc
    ‖∑ v ∈ D K, e (((a * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)‖ ≤
        ∑ v ∈ D K, ‖e (((a * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)‖ := norm_sum_le _ _
    _ = ((D K).card : ℝ) := by simp [norm_e]

private lemma int_modEq_sum {ι : Type*} {s : Finset ι} {m : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma sum_fin_eq_add_two {u q : ℕ} (hu : q + 2 = u) (f : Fin u → ℕ) :
    ∑ i : Fin u, f i =
      (∑ j : Fin q, f ⟨j.val, by omega⟩) + f ⟨q, by omega⟩ + f ⟨q + 1, by omega⟩ := by
  subst hu
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

private lemma three_dvd_cube_factor {x y : ℤ} (hxy : (3 : ℤ) ∣ x - y) (hx : ¬ (3 : ℤ) ∣ x) :
    (3 : ℤ) ∣ ((x - y) ^ 2 + 3 * x * y) ∧ ¬ (9 : ℤ) ∣ ((x - y) ^ 2 + 3 * x * y) := by
  rcases hxy with ⟨q, hq⟩
  have hy : ¬ (3 : ℤ) ∣ y := by
    intro ⟨r, hr⟩; apply hx; exact ⟨q + r, by linarith⟩
  have hxy3 : ¬ (3 : ℤ) ∣ x * y := fun h =>
    (Int.prime_three.dvd_or_dvd h).elim hx hy
  constructor
  · exact ⟨3 * q ^ 2 + x * y, by rw [hq]; ring⟩
  · intro ⟨r, hr⟩
    apply hxy3
    exact ⟨r - q ^ 2, by rw [hq] at hr; linarith⟩

private lemma not_three_dvd_geom_sum {n : ℕ} (hn3 : ¬ 3 ∣ n) {x y : ℤ}
    (hxy : (3 : ℤ) ∣ x - y) (hx : ¬ (3 : ℤ) ∣ x) :
    ¬ (3 : ℤ) ∣ ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) := by
  have hy : ¬ (3 : ℤ) ∣ y := by
    rcases hxy with ⟨q, hq⟩; intro ⟨r, hr⟩; apply hx; exact ⟨q + r, by linarith⟩
  have hcongr : ∀ j ∈ Finset.range n,
      (x ^ j * y ^ (n - 1 - j)) ≡ y ^ (n - 1) [ZMOD 3] := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    have hxy_m : x ≡ y [ZMOD 3] :=
      Int.modEq_iff_dvd.mpr (by rcases hxy with ⟨q, hq⟩; exact ⟨-q, by linarith⟩)
    calc
      x ^ j * y ^ (n - 1 - j) ≡ y ^ j * y ^ (n - 1 - j) [ZMOD 3] :=
        (hxy_m.pow j).mul_right _
      _ = y ^ (n - 1) := by rw [← pow_add, show j + (n - 1 - j) = n - 1 by omega]
  have hsum : (∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) ≡
      (n : ℤ) * y ^ (n - 1) [ZMOD 3] := by
    have h := int_modEq_sum hcongr
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  intro hdvd
  have hzero : ((n : ℤ) * y ^ (n - 1)) ≡ 0 [ZMOD 3] :=
    hsum.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd)
  have hdvd2 : (3 : ℤ) ∣ (n : ℤ) * y ^ (n - 1) := Int.modEq_zero_iff_dvd.mp hzero
  rcases Int.prime_three.dvd_or_dvd hdvd2 with h1 | h2
  · exact hn3 (by exact_mod_cast h1)
  · exact hy (Int.prime_three.dvd_of_dvd_pow h2)

/-- Exact 3-adic Lifting-the-Exponent theorem: for every `n ≥ 1`, `k ≥ 1`, and `x, y : ℤ`
with `3 ∣ (x - y)` and `¬ 3 ∣ x`, the exact 3-adic valuation of `x^n - y^n` increases by
`multiplicity (3 : ℕ) n`. -/
theorem lte_three_pow_sub : ∀ (n : ℕ), 1 ≤ n →
    ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : ℤ}, ¬ (3 : ℤ) ∣ x →
      ((3 : ℤ) ^ k ∣ x - y → (3 : ℤ) ^ (k + multiplicity (3 : ℕ) n) ∣ x ^ n - y ^ n) ∧
      ((3 : ℤ) ^ k ∣ x - y → ¬ (3 : ℤ) ^ (k + 1) ∣ x - y →
        ¬ (3 : ℤ) ^ (k + multiplicity (3 : ℕ) n + 1) ∣ x ^ n - y ^ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn k hk x y hx
    by_cases h3n : 3 ∣ n
    · rcases h3n with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hpad : multiplicity (3 : ℕ) (3 * m) = multiplicity (3 : ℕ) m + 1 := by
        rw [Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self (by norm_num)]
        omega
      have hx3 : ¬ (3 : ℤ) ∣ x ^ 3 := fun h => hx (Int.prime_three.dvd_of_dvd_pow h)
      have hsub := ih m (by omega) hm1 (k := k + 1) (by omega) (x := x ^ 3) (y := y ^ 3) hx3
      have hcube_id : x ^ 3 - y ^ 3 = (x - y) * ((x - y) ^ 2 + 3 * x * y) := by ring
      have hpow_eq : x ^ (3 * m) - y ^ (3 * m) = (x ^ 3) ^ m - (y ^ 3) ^ m := by
        rw [pow_mul, pow_mul]
      have step1 : (3 : ℤ) ^ k ∣ x - y → (3 : ℤ) ^ (k + 1) ∣ x ^ 3 - y ^ 3 := by
        intro hd
        have hxy : (3 : ℤ) ∣ x - y := by
          have h1 : (3 : ℤ) ^ 1 ∣ (3 : ℤ) ^ k := pow_dvd_pow 3 hk
          simpa using h1.trans hd
        have hfac := (three_dvd_cube_factor hxy hx).1
        rw [hcube_id, pow_succ]
        exact mul_dvd_mul hd hfac
      have step2 : (3 : ℤ) ^ k ∣ x - y → ¬ (3 : ℤ) ^ (k + 1) ∣ x - y →
          ¬ (3 : ℤ) ^ (k + 2) ∣ x ^ 3 - y ^ 3 := by
        intro hd hnd hbad
        have hxy : (3 : ℤ) ∣ x - y := by
          have h1 : (3 : ℤ) ^ 1 ∣ (3 : ℤ) ^ k := pow_dvd_pow 3 hk
          simpa using h1.trans hd
        obtain ⟨⟨q1, hq1⟩, hfac9⟩ := three_dvd_cube_factor hxy hx
        rcases hd with ⟨q0, hq0⟩
        have h3q0 : ¬ (3 : ℤ) ∣ q0 := by
          intro ⟨r, hr⟩; apply hnd; exact ⟨r, by rw [hq0, hr, pow_succ]; ring⟩
        have h3q1 : ¬ (3 : ℤ) ∣ q1 := by
          intro ⟨r, hr⟩; apply hfac9; exact ⟨r, by rw [hq1, hr]; ring⟩
        rw [hcube_id, hq1, hq0] at hbad
        rcases hbad with ⟨w, hw⟩
        have hmul : q0 * q1 = 3 * w := by
          have h3ne : (3 : ℤ) ^ (k + 1) ≠ 0 := by positivity
          have hfac_eq : (3 : ℤ) ^ (k + 1) * (q0 * q1) = (3 : ℤ) ^ (k + 1) * (3 * w) := by
            have h1 : (3 : ℤ) ^ (k + 2) = (3 : ℤ) ^ (k + 1) * 3 := by rw [pow_succ]
            have h2 : (3 : ℤ) ^ (k + 1) = (3 : ℤ) ^ k * 3 := by rw [pow_succ]
            linear_combination hw + q0 * q1 * h2 - w * h1
          exact mul_left_cancel₀ h3ne hfac_eq
        rcases Int.prime_three.dvd_or_dvd ⟨w, hmul⟩ with h | h
        · exact h3q0 h
        · exact h3q1 h
      rw [hpad, hpow_eq]
      constructor
      · intro hd
        have := hsub.1 (step1 hd)
        rwa [show k + 1 + multiplicity (3 : ℕ) m = k + (multiplicity (3 : ℕ) m + 1) by omega] at this
      · intro hd hnd
        have := hsub.2 (step1 hd) (step2 hd hnd)
        rwa [show k + 1 + multiplicity (3 : ℕ) m + 1 = k + (multiplicity (3 : ℕ) m + 1) + 1 by omega] at this
    · have hpad : multiplicity (3 : ℕ) n = 0 := multiplicity_eq_zero_of_not_dvd h3n
      rw [hpad, add_zero]
      have hgeom : x ^ n - y ^ n = (x - y) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) := by
        simpa [mul_comm] using (geom_sum₂_mul x y n).symm
      constructor
      · intro hd
        rw [hgeom]
        exact dvd_mul_of_dvd_left hd _
      · intro hd hnd hbad
        have hxy : (3 : ℤ) ∣ x - y := by
          have h1 : (3 : ℤ) ^ 1 ∣ (3 : ℤ) ^ k := pow_dvd_pow 3 hk
          simpa using h1.trans hd
        have hnsum := not_three_dvd_geom_sum h3n hxy hx
        rcases hd with ⟨q0, hq0⟩
        have h3q0 : ¬ (3 : ℤ) ∣ q0 := by
          intro ⟨r, hr⟩; apply hnd; exact ⟨r, by rw [hq0, hr, pow_succ]; ring⟩
        rw [hgeom, hq0] at hbad
        rcases hbad with ⟨w, hw⟩
        have hmul : q0 * (∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) = 3 * w := by
          have h3ne : (3 : ℤ) ^ k ≠ 0 := by positivity
          have heq : (3 : ℤ) ^ k * (q0 * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) =
              (3 : ℤ) ^ k * (3 * w) := by
            rw [pow_succ] at hw; linarith
          exact mul_left_cancel₀ h3ne heq
        rcases Int.prime_three.dvd_or_dvd ⟨w, hmul⟩ with h | h
        · exact h3q0 h
        · exact hnsum h

/-- Every unit word `u ≡ 1 (mod 3)` satisfies `u^d ≡ 1 (mod 3^(v_3(d) + 1))`. -/
theorem unit_pow_mod_three_pow {d : ℕ} (hd : 1 ≤ d) {u : ℕ} (hu : u % 3 = 1) :
    u ^ d % 3 ^ (multiplicity (3 : ℕ) d + 1) = 1 % 3 ^ (multiplicity (3 : ℕ) d + 1) := by
  have hxy : (3 : ℤ) ^ 1 ∣ (u : ℤ) - 1 := by
    rw [pow_one]; exact ⟨(u / 3 : ℕ), by omega⟩
  have hx : ¬ (3 : ℤ) ∣ (u : ℤ) := by intro ⟨q, hq⟩; omega
  have hlte := (lte_three_pow_sub d hd (k := 1) le_rfl hx).1 hxy
  rw [one_pow, add_comm] at hlte
  have hmodZ : ((u ^ d : ℕ) : ℤ) % ((3 : ℤ) ^ (multiplicity (3 : ℕ) d + 1)) =
      (1 : ℤ) % ((3 : ℤ) ^ (multiplicity (3 : ℕ) d + 1)) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_eq_zero_of_dvd (by exact_mod_cast hlte)
  exact_mod_cast hmodZ

private lemma pow_three_pow_lift : ∀ (a t : ℕ), a + 1 ≤ t → ∀ (u b : ℤ),
    (3 : ℤ) ^ (t + 1) ∣
      (u + (3 : ℤ) ^ (t - a) * b) ^ (3 ^ a) -
        (u ^ (3 ^ a) + u ^ (3 ^ a - 1) * b * (3 : ℤ) ^ t) := by
  intro a
  induction a with
  | zero =>
    intro t _ u b
    simp only [Nat.sub_zero, pow_zero, pow_one, Nat.sub_self, one_mul]
    have : u + (3 : ℤ) ^ t * b - (u + b * (3 : ℤ) ^ t) = 0 := by ring
    rw [this]; exact dvd_zero _
  | succ a ih =>
    intro t ht u b
    have ht1 : a + 1 ≤ t - 1 := by omega
    have hsub : t - 1 - a = t - (a + 1) := by omega
    have hprev := ih (t - 1) ht1 u b
    rw [hsub, show t - 1 + 1 = t by omega] at hprev
    rcases hprev with ⟨r, hr⟩
    set w := (u + (3 : ℤ) ^ (t - (a + 1)) * b) ^ (3 ^ a)
    set U := u ^ (3 ^ a)
    set V := u ^ (3 ^ a - 1) * b
    have hw : w = U + V * (3 : ℤ) ^ (t - 1) + (3 : ℤ) ^ t * r := by linarith
    have h3a_pos : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
    have hU3 : U ^ 3 = u ^ (3 ^ (a + 1)) := by
      dsimp [U]; rw [← pow_mul, pow_succ]
    have hU2V : U ^ 2 * V = u ^ (3 ^ (a + 1) - 1) * b := by
      dsimp [U, V]
      have hexp : 3 ^ a * 2 + (3 ^ a - 1) = 3 ^ (a + 1) - 1 := by
        rw [pow_succ]; omega
      calc
        (u ^ (3 ^ a)) ^ 2 * (u ^ (3 ^ a - 1) * b) =
            (u ^ (3 ^ a * 2) * u ^ (3 ^ a - 1)) * b := by rw [← pow_mul]; ring
        _ = u ^ (3 ^ a * 2 + (3 ^ a - 1)) * b := by rw [← pow_add]
        _ = u ^ (3 ^ (a + 1) - 1) * b := by rw [hexp]
    have hw3 : (u + (3 : ℤ) ^ (t - (a + 1)) * b) ^ (3 ^ (a + 1)) = w ^ 3 := by
      dsimp [w]; rw [← pow_mul, pow_succ]
    rw [hw3, hw, ← hU3, ← hU2V]
    set X := V + 3 * r
    have hX : V * (3 : ℤ) ^ (t - 1) + (3 : ℤ) ^ t * r = (3 : ℤ) ^ (t - 1) * X := by
      dsimp [X]
      have ht_eq : (3 : ℤ) ^ t = (3 : ℤ) ^ (t - 1) * 3 := by
        rw [← pow_succ, show t - 1 + 1 = t by omega]
      rw [ht_eq]; ring
    have ht_eq1 : 3 * (3 : ℤ) ^ (t - 1) = (3 : ℤ) ^ t := by
      rw [mul_comm, ← pow_succ, show t - 1 + 1 = t by omega]
    have ht2 : t + 1 ≤ 2 * (t - 1) + 1 := by omega
    have ht3 : t + 1 ≤ 3 * (t - 1) := by omega
    have hd2 : (3 : ℤ) ^ (t + 1) ∣ 3 * U * ((3 : ℤ) ^ (t - 1) * X) ^ 2 := by
      have hpow : 3 * ((3 : ℤ) ^ (t - 1)) ^ 2 = (3 : ℤ) ^ (2 * (t - 1) + 1) := by
        rw [← pow_mul, mul_comm (t - 1) 2, mul_comm 3, ← pow_succ]
      have hrew : 3 * U * ((3 : ℤ) ^ (t - 1) * X) ^ 2 =
          (3 : ℤ) ^ (2 * (t - 1) + 1) * (U * X ^ 2) := by
        calc
          3 * U * ((3 : ℤ) ^ (t - 1) * X) ^ 2 =
              (3 * ((3 : ℤ) ^ (t - 1)) ^ 2) * (U * X ^ 2) := by ring
          _ = (3 : ℤ) ^ (2 * (t - 1) + 1) * (U * X ^ 2) := by rw [hpow]
      rw [hrew]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 ht2) _
    have hd3 : (3 : ℤ) ^ (t + 1) ∣ ((3 : ℤ) ^ (t - 1) * X) ^ 3 := by
      have hrew : ((3 : ℤ) ^ (t - 1) * X) ^ 3 = (3 : ℤ) ^ (3 * (t - 1)) * X ^ 3 := by
        rw [mul_pow, ← pow_mul, mul_comm (t - 1) 3]
      rw [hrew]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 ht3) _
    have hdiff : (U + V * (3 : ℤ) ^ (t - 1) + (3 : ℤ) ^ t * r) ^ 3 -
        (U ^ 3 + U ^ 2 * V * (3 : ℤ) ^ t) =
        (3 : ℤ) ^ (t + 1) * (U ^ 2 * r) +
        3 * U * ((3 : ℤ) ^ (t - 1) * X) ^ 2 +
        ((3 : ℤ) ^ (t - 1) * X) ^ 3 := by
      have hsum : U + V * (3 : ℤ) ^ (t - 1) + (3 : ℤ) ^ t * r = U + (3 : ℤ) ^ (t - 1) * X := by
        linarith [hX]
      rw [hsum]
      have hlin : 3 * U ^ 2 * ((3 : ℤ) ^ (t - 1) * X) - U ^ 2 * V * (3 : ℤ) ^ t =
          (3 : ℤ) ^ (t + 1) * (U ^ 2 * r) := by
        dsimp [X]
        have h3t1 : (3 : ℤ) ^ (t + 1) = (3 : ℤ) ^ t * 3 := by rw [pow_succ]
        linear_combination U ^ 2 * (V + 3 * r) * ht_eq1 - U ^ 2 * r * h3t1
      linear_combination hlin
    rw [hdiff]
    exact dvd_add (dvd_add (dvd_mul_right _ _) hd2) hd3

private lemma pow_add_mul_mod {t : ℕ} (ht : 1 ≤ t) (X Y : ℤ) : ∀ m : ℕ, 1 ≤ m →
    (3 : ℤ) ^ (t + 1) ∣
      (X + Y * (3 : ℤ) ^ t) ^ m -
        (X ^ m + (m : ℤ) * X ^ (m - 1) * Y * (3 : ℤ) ^ t) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
    have : X + Y * (3 : ℤ) ^ t - (X + Y * (3 : ℤ) ^ t) = 0 := by ring
    rw [this]; exact dvd_zero _
  | succ m hm ih =>
    rcases ih with ⟨q, hq⟩
    have hpow : (X + Y * (3 : ℤ) ^ t) ^ m =
        X ^ m + (m : ℤ) * X ^ (m - 1) * Y * (3 : ℤ) ^ t + (3 : ℤ) ^ (t + 1) * q := by linarith
    have hXm : X ^ (m - 1) * X = X ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have h2t : (3 : ℤ) ^ (t + 1) ∣ (3 : ℤ) ^ t * (3 : ℤ) ^ t := by
      rw [← pow_add]; exact pow_dvd_pow 3 (by omega)
    have hdiff : (X + Y * (3 : ℤ) ^ t) ^ (m + 1) -
        (X ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * X ^ m * Y * (3 : ℤ) ^ t) =
        (3 : ℤ) ^ (t + 1) * (q * (X + Y * (3 : ℤ) ^ t)) +
        ((3 : ℤ) ^ t * (3 : ℤ) ^ t) * ((m : ℤ) * X ^ (m - 1) * Y ^ 2) := by
      rw [pow_succ, hpow]
      push_cast
      linear_combination (m : ℤ) * Y * (3 : ℤ) ^ t * hXm
    rw [show m + 1 - 1 = m by omega, hdiff]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h2t _)

theorem unit_pow_lift_congr {d : ℕ} (hd : 1 ≤ d) {t : ℕ}
    (ht : multiplicity (3 : ℕ) d + 1 ≤ t) (u b : ℤ) :
    (3 : ℤ) ^ (t + 1) ∣
      (u + (3 : ℤ) ^ (t - multiplicity (3 : ℕ) d) * b) ^ d -
        (u ^ d + ((d / 3 ^ multiplicity (3 : ℕ) d : ℕ) : ℤ) * u ^ (d - 1) * b * (3 : ℤ) ^ t) := by
  set a := multiplicity (3 : ℕ) d
  set m := d / 3 ^ a
  have h3a_dvd : 3 ^ a ∣ d := pow_multiplicity_dvd _ _
  have hdeq : d = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hdeq; omega
    · exact hpos
  have hstep1 := pow_three_pow_lift a t ht u b
  rcases hstep1 with ⟨r, hr⟩
  set W := (u + (3 : ℤ) ^ (t - a) * b) ^ (3 ^ a)
  set U := u ^ (3 ^ a)
  set V := u ^ (3 ^ a - 1) * b
  have hW : W = U + (V + 3 * r) * (3 : ℤ) ^ t := by
    have h3t1 : (3 : ℤ) ^ (t + 1) = (3 : ℤ) ^ t * 3 := by rw [pow_succ]
    linear_combination hr + r * h3t1
  have hstep2 := pow_add_mul_mod (t := t) (by omega) U (V + 3 * r) m hm1
  have hWm : (u + (3 : ℤ) ^ (t - a) * b) ^ d = W ^ m := by
    dsimp [W]; rw [← pow_mul, ← hdeq]
  have hUm : U ^ m = u ^ d := by
    dsimp [U]; rw [← pow_mul, ← hdeq]
  have hUm1V : U ^ (m - 1) * V = u ^ (d - 1) * b := by
    dsimp [U, V]
    have h3a1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
    have hexp : 3 ^ a * (m - 1) + (3 ^ a - 1) = d - 1 := by
      have : 3 ^ a * (m - 1) + 3 ^ a = 3 ^ a * m := by
        rw [← mul_add_one, Nat.sub_add_cancel hm1]
      omega
    calc
      (u ^ (3 ^ a)) ^ (m - 1) * (u ^ (3 ^ a - 1) * b) =
          (u ^ (3 ^ a * (m - 1)) * u ^ (3 ^ a - 1)) * b := by rw [← pow_mul]; ring
      _ = u ^ (3 ^ a * (m - 1) + (3 ^ a - 1)) * b := by rw [← pow_add]
      _ = u ^ (d - 1) * b := by rw [hexp]
  rw [hWm, hW]
  have hdiff : (U + (V + 3 * r) * (3 : ℤ) ^ t) ^ m -
      (u ^ d + (m : ℤ) * u ^ (d - 1) * b * (3 : ℤ) ^ t) =
      ((U + (V + 3 * r) * (3 : ℤ) ^ t) ^ m -
        (U ^ m + (m : ℤ) * U ^ (m - 1) * (V + 3 * r) * (3 : ℤ) ^ t)) +
      (3 : ℤ) ^ (t + 1) * ((m : ℤ) * U ^ (m - 1) * r) := by
    have h3t1 : (3 : ℤ) ^ (t + 1) = (3 : ℤ) ^ t * 3 := by rw [pow_succ]
    linear_combination hUm + (m : ℤ) * (3 : ℤ) ^ t * hUm1V - (m : ℤ) * U ^ (m - 1) * r * h3t1
  rw [hdiff]
  exact dvd_add hstep2 (dvd_mul_right _ _)

private lemma pow_sub_linear_mod {d s t : ℕ} (h2s : t ≤ 2 * s) (u w : ℤ) :
    (3 : ℤ) ^ t ∣
      (u + (3 : ℤ) ^ s * w) ^ d - (u ^ d + (d : ℤ) * u ^ (d - 1) * (3 : ℤ) ^ s * w) := by
  induction d with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, sub_self]
    exact dvd_zero _
  | succ d ih =>
    rcases d with _ | d'
    · have h0 : (u + (3 : ℤ) ^ s * w) ^ (0 + 1) -
          (u ^ (0 + 1) + ((0 + 1 : ℕ) : ℤ) * u ^ (0 + 1 - 1) * (3 : ℤ) ^ s * w) = 0 := by
        simp
      rw [h0]; exact dvd_zero _
    · rcases ih with ⟨q, hq⟩
      have hprev : (u + (3 : ℤ) ^ s * w) ^ (d' + 1) =
          u ^ (d' + 1) + ((d' + 1 : ℕ) : ℤ) * u ^ d' * (3 : ℤ) ^ s * w + (3 : ℤ) ^ t * q := by
        simp only [Nat.add_sub_cancel] at hq
        linarith
      have h32s : (3 : ℤ) ^ t ∣ (3 : ℤ) ^ s * (3 : ℤ) ^ s := by
        rw [← pow_add]; exact pow_dvd_pow 3 (by omega)
      have hdiff : (u + (3 : ℤ) ^ s * w) ^ (d' + 2) -
          (u ^ (d' + 2) + ((d' + 2 : ℕ) : ℤ) * u ^ (d' + 1) * (3 : ℤ) ^ s * w) =
          (3 : ℤ) ^ t * (q * (u + (3 : ℤ) ^ s * w)) +
          ((3 : ℤ) ^ s * (3 : ℤ) ^ s) * (((d' + 1 : ℕ) : ℤ) * u ^ d' * w ^ 2) := by
        rw [pow_succ, hprev]
        push_cast; ring
      simpa only [Nat.add_sub_cancel] using
        (by rw [hdiff]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h32s _))

private lemma unit_pow_split_norm_le {d t : ℕ} (ht : 2 ≤ t) (c : ℤ) :
    let q := t / 2
    let s := t - q
    ‖∑ v ∈ UnitD t, e (((c * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)‖ ≤
      2 ^ q * ∑ u ∈ UnitD s,
        ∏ j ∈ Finset.range q, cf (((c * (d : ℤ) * (u : ℤ) ^ (d - 1) : ℤ) : ℝ) / 3 ^ (j + 1)) := by
  intro q s
  have hs1 : 1 ≤ s := by omega
  have h2s : t ≤ 2 * s := by omega
  have htsq : t = s + q := by omega
  rw [htsq, sum_UnitD_add hs1 q]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hinner : ∀ w ∈ D q,
      e (((c * ((u + 3 ^ s * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ (s + q)) =
      e (((c * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ (s + q)) *
        e ((((c * (d : ℤ) * (u : ℤ) ^ (d - 1) : ℤ) : ℝ) * (w : ℝ)) / 3 ^ q) := by
    intro w _
    have hlin := pow_sub_linear_mod (d := d) (s := s) (t := s + q) (by omega) (u : ℤ) (w : ℤ)
    rcases hlin with ⟨r, hr⟩
    have h3ne1 : (3 : ℝ) ^ (s + q) ≠ 0 := by positivity
    have h3ne2 : (3 : ℝ) ^ q ≠ 0 := by positivity
    have hpow : (3 : ℝ) ^ (s + q) = (3 : ℝ) ^ s * (3 : ℝ) ^ q := pow_add 3 s q
    have harg : (((c * ((u + 3 ^ s * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ (s + q)) =
        (((c * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ (s + q) +
          (((c * (d : ℤ) * (u : ℤ) ^ (d - 1) : ℤ) : ℝ) * (w : ℝ)) / 3 ^ q) + ((c * r : ℤ) : ℝ) := by
      have hrR : (((u : ℝ) + (3 : ℝ) ^ s * (w : ℝ)) ^ d) -
          ((u : ℝ) ^ d + (d : ℝ) * (u : ℝ) ^ (d - 1) * (3 : ℝ) ^ s * (w : ℝ)) =
          (3 : ℝ) ^ (s + q) * (r : ℝ) := by exact_mod_cast hr
      push_cast
      rw [hpow] at hrR ⊢
      field_simp [h3ne2, (show (3 : ℝ) ^ s ≠ 0 by positivity)]
      linear_combination (c : ℝ) * hrR
    rw [harg, e_add_int, e_add]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, norm_mul, norm_e, one_mul]
  exact le_of_eq (norm_sum_D_e ((c * (d : ℤ) * (u : ℤ) ^ (d - 1) : ℤ) : ℝ) q)

/-- Exact 3-adic shift parameter for degree `d ≥ 2`: `J_d = v_3(d) + v_3(d - 1) + 1`. -/
noncomputable def unitWeylShift (d : ℕ) : ℕ := multiplicity (3 : ℕ) d + multiplicity (3 : ℕ) (d - 1) + 1

/-- Explicit degree-dependent prefactor `C_d` in `‖charUnitPow d K t c‖ ≤ C_d * (9/10)^t`. -/
noncomputable def unitWeylConst (d : ℕ) : ℝ :=
  (10616 / 8970 : ℝ) * (10 / 9 : ℝ) ^ (2 * (unitWeylShift d + 1))

theorem unitWeylConst_pos (d : ℕ) : 0 < unitWeylConst d := by
  unfold unitWeylConst; positivity

theorem charUnitPow_bound_uniform {d : ℕ} (hd : 2 ≤ d)
    {K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) :
    ‖charUnitPow d K t c‖ ≤ unitWeylConst d * (9 / 10 : ℝ) ^ t := by
  rw [charUnitPow_eq_self ht htK c]
  set J := unitWeylShift d
  set q := t / 2
  set s := t - q
  by_cases hsmall : q ≤ J
  · -- Small `t`: `t ≤ 2 J + 1 < 2 (J + 1)`, so trivial `‖char‖ ≤ 1` suffices!
    have h1 : ‖charUnitPow d t t c‖ ≤ 1 := charUnitPow_norm_le_one d t t c
    have htle : t ≤ 2 * (J + 1) := by omega
    have h910 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t := by
      have hpow : (9 / 10 : ℝ) ^ (2 * (J + 1)) ≤ (9 / 10 : ℝ) ^ t :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) htle
      have hprod : (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ (2 * (J + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (1 : ℝ) = (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ (2 * (J + 1)) := hprod.symm
        _ ≤ (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    unfold unitWeylConst
    have hkap : (1 : ℝ) ≤ 10616 / 8970 := by norm_num
    calc
      ‖charUnitPow d t t c‖ ≤ 1 := h1
      _ ≤ (10616 / 8970 : ℝ) * 1 := by linarith
      _ ≤ (10616 / 8970 : ℝ) * ((10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left h910 (by positivity)
      _ = (10616 / 8970 : ℝ) * (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t := by ring
  · -- Large `t`: `J < q`, apply `bellman_tree_poly` directly to `f(w) = c * d * (1 + 3 w)^(d - 1)`!
    have hJq : J < q := by omega
    have hJ1 : 1 ≤ J := by dsimp [J, unitWeylShift]; omega
    have ht2 : 2 ≤ t := by omega
    have hs2 : 2 ≤ s := by omega
    set m := q - J
    set n := (s - 1) - m
    have hmn : m + n = s - 1 := by omega
    let f : ℕ → ℤ := fun w => c * (d : ℤ) * (1 + 3 * (w : ℤ)) ^ (d - 1)
    set a := multiplicity (3 : ℕ) d
    set b := multiplicity (3 : ℕ) (d - 1)
    have h3a_dvd : (3 : ℤ) ^ a ∣ (d : ℤ) := by
      exact_mod_cast (pow_multiplicity_dvd (3 : ℕ) d)
    have h3a_ndvd : ¬ (3 : ℤ) ^ (a + 1) ∣ (d : ℤ) := by
      intro h
      have hN : 3 ^ (a + 1) ∣ d := by exact_mod_cast h
      have hle := multiplicity_dvd_iff_le (p := 3) (by omega : d ≠ 0) |>.mp hN
      omega
    have hstep_f : ∀ (i u : ℕ), i < m →
        ((3 : ℤ) ^ (J + i)) ∣ f (u + 3 ^ i) - f u ∧
        ¬ ((3 : ℤ) ^ (J + i + 1)) ∣ f (u + 3 ^ i) - f u := by
      intro i u _
      set x : ℤ := 1 + 3 * ((u + 3 ^ i : ℕ) : ℤ)
      set y : ℤ := 1 + 3 * (u : ℤ)
      have hxy : x - y = (3 : ℤ) ^ (i + 1) := by
        dsimp [x, y]; rw [pow_succ']; ring
      have hx : ¬ (3 : ℤ) ∣ x := by dsimp [x]; intro ⟨r, hr⟩; omega
      have hdx : (3 : ℤ) ^ (i + 1) ∣ x - y := by rw [hxy]
      have hndx : ¬ (3 : ℤ) ^ (i + 2) ∣ x - y := by
        rw [hxy]
        intro ⟨r, hr⟩
        have h3ne : (3 : ℤ) ^ (i + 1) ≠ 0 := by positivity
        have h1 : (3 : ℤ) ^ (i + 1) * 1 = (3 : ℤ) ^ (i + 1) * (3 * r) := by
          have hpow : (3 : ℤ) ^ (i + 2) = (3 : ℤ) ^ (i + 1) * 3 := by rw [pow_succ]
          linear_combination hr + r * hpow
        have := mul_left_cancel₀ h3ne h1
        omega
      have hlte := lte_three_pow_sub (d - 1) (by omega) (k := i + 1) (by omega) (y := y) hx
      have hd_pow : (3 : ℤ) ^ (i + 1 + b) ∣ x ^ (d - 1) - y ^ (d - 1) := hlte.1 hdx
      have hnd_pow : ¬ (3 : ℤ) ^ (i + 1 + b + 1) ∣ x ^ (d - 1) - y ^ (d - 1) := hlte.2 hdx hndx
      have hf_diff : f (u + 3 ^ i) - f u = c * (d : ℤ) * (x ^ (d - 1) - y ^ (d - 1)) := by
        dsimp [f, x, y]; ring
      rw [hf_diff]
      have hJeq : J + i = a + (i + 1 + b) := by dsimp [J, unitWeylShift, a, b]; omega
      constructor
      · rw [hJeq, pow_add]
        have hcd : (3 : ℤ) ^ a ∣ c * (d : ℤ) := dvd_mul_of_dvd_right h3a_dvd c
        exact mul_dvd_mul hcd hd_pow
      · intro hbad
        rcases h3a_dvd with ⟨d0, hd0⟩
        have h3d0 : ¬ (3 : ℤ) ∣ d0 := by
          intro ⟨r, hr⟩; apply h3a_ndvd; exact ⟨r, by rw [hd0, hr, pow_succ]; ring⟩
        rcases hd_pow with ⟨p0, hp0⟩
        have h3p0 : ¬ (3 : ℤ) ∣ p0 := by
          intro ⟨r, hr⟩; apply hnd_pow; exact ⟨r, by rw [hp0, hr, pow_succ]; ring⟩
        rw [hd0, hp0] at hbad
        rcases hbad with ⟨w, hw⟩
        have h3ne : (3 : ℤ) ^ (J + i) ≠ 0 := by positivity
        have hmul : c * d0 * p0 = 3 * w := by
          have heq : (3 : ℤ) ^ (J + i) * (c * d0 * p0) = (3 : ℤ) ^ (J + i) * (3 * w) := by
            have hpow : (3 : ℤ) ^ (J + i) = (3 : ℤ) ^ a * (3 : ℤ) ^ (i + 1 + b) := by
              rw [hJeq, pow_add]
            rw [pow_succ] at hw
            linear_combination hw + c * d0 * p0 * hpow
          exact mul_left_cancel₀ h3ne heq
        rcases Int.prime_three.dvd_or_dvd ⟨w, hmul⟩ with h1 | h2
        · rcases Int.prime_three.dvd_or_dvd h1 with hc' | hd0'
          · exact hc hc'
          · exact h3d0 hd0'
        · exact h3p0 h2
    have hcong_f : ∀ (i u v : ℕ), i ≤ m →
        ((3 : ℤ) ^ i) ∣ (u : ℤ) - v → ((3 : ℤ) ^ (J + i)) ∣ f u - f v := by
      intro i u v _ huv
      set x : ℤ := 1 + 3 * (u : ℤ)
      set y : ℤ := 1 + 3 * (v : ℤ)
      have hxy : (3 : ℤ) ^ (i + 1) ∣ x - y := by
        rcases huv with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        dsimp [x, y]; rw [pow_succ']; linear_combination 3 * hr
      have hx : ¬ (3 : ℤ) ∣ x := by dsimp [x]; intro ⟨r, hr⟩; omega
      have hd_pow := (lte_three_pow_sub (d - 1) (by omega) (k := i + 1) (by omega) hx).1 hxy
      have hf_diff : f u - f v = c * (d : ℤ) * (x ^ (d - 1) - y ^ (d - 1)) := by
        dsimp [f, x, y]; ring
      rw [hf_diff]
      have hJeq : J + i = a + (i + 1 + b) := by dsimp [J, unitWeylShift, a, b]; omega
      rw [hJeq, pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_right h3a_dvd c) hd_pow

    have hbell := bellman_tree_poly (by norm_num) bellman_cert J m n f hstep_f hcong_f
    rw [hmn] at hbell
    have hlo_all : ∀ w ∈ D (s - 1),
        (8970 : ℝ) * (∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1))) ≤
        (∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1))) *
          hstep (Xint (f w) (J + m)) := by
      intro w _
      have hb := hstep_bounds (Xint_mem (f w) (J + m)).1 (Xint_mem (f w) (J + m)).2
      have hnn : 0 ≤ ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) :=
        Finset.prod_nonneg fun _ _ => cf_nonneg _
      nlinarith
    have hhi0 : hstep (Xint (f 0) J) ≤ 10616 :=
      (hstep_bounds (Xint_mem (f 0) J).1 (Xint_mem (f 0) J).2).2
    have hsum_cf : ∑ w ∈ D (s - 1),
        ∏ j ∈ Finset.range q, cf ((f w : ℝ) / 3 ^ (j + 1)) ≤
        (10616 / 8970 : ℝ) * 2 ^ (s - 1) * (8071 / 10000 : ℝ) ^ m := by
      have hdrop : ∀ w ∈ D (s - 1),
          ∏ j ∈ Finset.range q, cf ((f w : ℝ) / 3 ^ (j + 1)) ≤
          ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) := by
        intro w _
        rw [show q = J + m by omega, Finset.prod_range_add]
        calc
          (∏ j ∈ Finset.range J, cf ((f w : ℝ) / 3 ^ (j + 1))) *
              (∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1))) ≤
              1 * (∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1))) :=
            mul_le_mul_of_nonneg_right (prod_cf_le_one _ _)
              (Finset.prod_nonneg fun _ _ => cf_nonneg _)
          _ = ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) := one_mul _
      have h8970 : (8970 : ℝ) * ∑ w ∈ D (s - 1),
            ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) ≤
          2 ^ n * (2 * (8071 / 10000 : ℝ)) ^ m * 10616 := by
        calc
          (8970 : ℝ) * ∑ w ∈ D (s - 1),
              ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) =
              ∑ w ∈ D (s - 1), (8970 : ℝ) *
                ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) := Finset.mul_sum ..
          _ ≤ ∑ w ∈ D (s - 1),
                (∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1))) *
                  hstep (Xint (f w) (J + m)) := Finset.sum_le_sum hlo_all
          _ ≤ 2 ^ n * (2 * (8071 / 10000 : ℝ)) ^ m * hstep (Xint (f 0) J) := hbell
          _ ≤ 2 ^ n * (2 * (8071 / 10000 : ℝ)) ^ m * 10616 :=
            mul_le_mul_of_nonneg_left hhi0 (by positivity)
      have hpow2 : (2 : ℝ) ^ n * (2 * (8071 / 10000 : ℝ)) ^ m =
          2 ^ (s - 1) * (8071 / 10000 : ℝ) ^ m := by
        rw [mul_pow, ← mul_assoc, ← pow_add, show n + m = s - 1 by omega]
      rw [hpow2] at h8970
      calc
        ∑ w ∈ D (s - 1), ∏ j ∈ Finset.range q, cf ((f w : ℝ) / 3 ^ (j + 1)) ≤
            ∑ w ∈ D (s - 1), ∏ i ∈ Finset.range m, cf ((f w : ℝ) / 3 ^ (J + i + 1)) :=
          Finset.sum_le_sum hdrop
        _ ≤ (10616 / 8970 : ℝ) * 2 ^ (s - 1) * (8071 / 10000 : ℝ) ^ m := by linarith

    have hsplit := unit_pow_split_norm_le (d := d) ht2 c
    dsimp only at hsplit
    have hUs_eq : ∑ u ∈ UnitD s,
        ∏ j ∈ Finset.range q, cf (((c * (d : ℤ) * (u : ℤ) ^ (d - 1) : ℤ) : ℝ) / 3 ^ (j + 1)) =
        ∑ w ∈ D (s - 1), ∏ j ∈ Finset.range q, cf ((f w : ℝ) / 3 ^ (j + 1)) := by
      have hs_eq : s = (s - 1) + 1 := by omega
      rw [hs_eq, UnitD_succ_eq (s - 1),
        Finset.sum_image (fun x _ y _ h => by omega)]
      refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun j _ => ?_
      congr 2
    have hnorm_raw : ‖charUnitPow d t t c‖ ≤ (10616 / 8970 : ℝ) * (8071 / 10000 : ℝ) ^ m := by
      unfold charUnitPow
      rw [norm_div, Complex.norm_natCast, card_UnitD ht, Nat.cast_pow, Nat.cast_ofNat]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
      rw [div_le_iff₀ hden_pos]
      have h2eq : (2 : ℝ) ^ q * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (t - 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        ‖∑ v ∈ UnitD t, e (((c * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)‖ ≤
            2 ^ q * ∑ w ∈ D (s - 1), ∏ j ∈ Finset.range q, cf ((f w : ℝ) / 3 ^ (j + 1)) := by
          rw [← hUs_eq]; exact hsplit
        _ ≤ 2 ^ q * ((10616 / 8970 : ℝ) * 2 ^ (s - 1) * (8071 / 10000 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hsum_cf (by positivity)
        _ = (10616 / 8970 : ℝ) * (8071 / 10000 : ℝ) ^ m * (2 ^ q * 2 ^ (s - 1)) := by ring
        _ = (10616 / 8970 : ℝ) * (8071 / 10000 : ℝ) ^ m * 2 ^ (t - 1) := by rw [h2eq]

    have hrate : (8071 / 10000 : ℝ) ^ m ≤
        (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t := by
      have h1 : (8071 / 10000 : ℝ) ^ m ≤ ((9 / 10 : ℝ) ^ 2) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m
      rw [← pow_mul] at h1
      have hmul_eq : (9 / 10 : ℝ) ^ (2 * m) * (9 / 10 : ℝ) ^ (2 * (J + 1)) =
          (9 / 10 : ℝ) ^ (2 * m + 2 * (J + 1)) := (pow_add _ _ _).symm
      have hexp : t ≤ 2 * m + 2 * (J + 1) := by omega
      have h2 : (9 / 10 : ℝ) ^ (2 * m + 2 * (J + 1)) ≤ (9 / 10 : ℝ) ^ t :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      have hinv : (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ (2 * (J + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (8071 / 10000 : ℝ) ^ m ≤ (9 / 10 : ℝ) ^ (2 * m) := h1
        _ = (10 / 9 : ℝ) ^ (2 * (J + 1)) * ((9 / 10 : ℝ) ^ (2 * m) *
              (9 / 10 : ℝ) ^ (2 * (J + 1))) := by linear_combination -(9 / 10 : ℝ) ^ (2 * m) * hinv
        _ = (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ (2 * m + 2 * (J + 1)) := by
          rw [hmul_eq]
        _ ≤ (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    unfold unitWeylConst
    calc
      ‖charUnitPow d t t c‖ ≤ (10616 / 8970 : ℝ) * (8071 / 10000 : ℝ) ^ m := hnorm_raw
      _ ≤ (10616 / 8970 : ℝ) * ((10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = (10616 / 8970 : ℝ) * (10 / 9 : ℝ) ^ (2 * (J + 1)) * (9 / 10 : ℝ) ^ t := by ring

private lemma e_eq_one_iff_int (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hne
      linear_combination hk
    exact_mod_cast hC
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

private lemma orthog_e_mod_three_pow (t : ℕ) (z : ℤ) :
    ∑ a ∈ Finset.range (3 ^ t), e (((a : ℤ) * z : ℤ) / (3 : ℝ) ^ t) =
      if (3 : ℤ) ^ t ∣ z then (3 : ℂ) ^ t else 0 := by
  set r : ℂ := e ((z : ℝ) / (3 : ℝ) ^ t)
  have hterm : ∀ a ∈ Finset.range (3 ^ t),
      e (((a : ℤ) * z : ℤ) / (3 : ℝ) ^ t) = r ^ a := by
    intro a _
    dsimp [r]; unfold e
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : (3 : ℤ) ^ t ∣ z
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨k, rfl⟩
    have hr1 : r = 1 := by
      dsimp [r]; rw [e_eq_one_iff_int]
      refine ⟨k, ?_⟩
      have h3ne : (3 : ℝ) ^ t ≠ 0 := by positivity
      push_cast; field_simp [h3ne]
    simp [hr1]
  · simp only [hd, ↓reduceIte]
    have hrne : r ≠ 1 := by
      intro h1; apply hd
      dsimp [r] at h1
      rcases (e_eq_one_iff_int _).mp h1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h3ne : (3 : ℝ) ^ t ≠ 0 := by positivity
      have hzR : (z : ℝ) = (3 : ℝ) ^ t * (k : ℝ) := by
        have := (div_eq_iff h3ne).mp hk; linarith
      exact_mod_cast hzR
    rw [geom_sum_eq hrne]
    have hrpow : r ^ (3 ^ t) = 1 := by
      dsimp [r]; unfold e
      rw [← Complex.exp_nat_mul]
      have harg :
          ((3 ^ t : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (((z : ℝ) / (3 : ℝ) ^ t : ℝ) : ℂ)) =
          (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        have h3ne : (3 : ℂ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
        push_cast; field_simp [h3ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I z
    rw [hrpow, sub_self, zero_div]

/-- Exact `{0, 1}^{2m}` balanced-difference residue count modulo `3`:
`#{(a, b) ∈ {0, 1}^m × {0, 1}^m : (∑ a_i - ∑ b_i) % 3 = r}` equals `(4^m + 2)/3` for `r = 0`
and `(4^m - 1)/3` for `r = 1, 2`. -/
private def diffModCount (m : ℕ) (r : ℤ) : ℕ :=
  (((Fintype.piFinset fun _ : Fin m => ({0, 1} : Finset ℕ)) ×ˢ
    (Fintype.piFinset fun _ : Fin m => ({0, 1} : Finset ℕ))).filter
    fun p => ((∑ i : Fin m, (p.1 i : ℤ)) - ∑ i : Fin m, (p.2 i : ℤ)) % 3 = r).card

private lemma diffModCount_exact (m : ℕ) :
    3 * diffModCount m 0 = 4 ^ m + 2 ∧
    3 * diffModCount m 1 = 4 ^ m - 1 ∧
    3 * diffModCount m 2 = 4 ^ m - 1 := by
  induction m with
  | zero =>
    unfold diffModCount
    decide
  | succ m ih =>

    let S (k : ℕ) := (Fintype.piFinset fun _ : Fin k => ({0, 1} : Finset ℕ)) ×ˢ
      (Fintype.piFinset fun _ : Fin k => ({0, 1} : Finset ℕ))
    have hstep : ∀ r : ℤ, r ∈ ({0, 1, 2} : Finset ℤ) →
        diffModCount (m + 1) r =
          2 * diffModCount m r + diffModCount m ((r + 2) % 3) + diffModCount m ((r + 1) % 3) := by
      intro r hr
      unfold diffModCount

      let F (a b : ℕ) := (S (m + 1)).filter fun p =>
        ((∑ i : Fin (m + 1), (p.1 i : ℤ)) - ∑ i : Fin (m + 1), (p.2 i : ℤ)) % 3 = r ∧
        p.1 0 = a ∧ p.2 0 = b
      have hcard_ab : ∀ a b : ℕ, a ∈ ({0, 1} : Finset ℕ) → b ∈ ({0, 1} : Finset ℕ) →
          (F a b).card =
            ((S m).filter fun q =>
              ((∑ i : Fin m, (q.1 i : ℤ)) - ∑ i : Fin m, (q.2 i : ℤ)) % 3 =
                (r - (a : ℤ) + (b : ℤ)) % 3).card := by
        intro a b ha hb
        apply Finset.card_bij (fun p _ => (fun i => p.1 i.succ, fun i => p.2 i.succ))
        · intro p hp
          simp only [F, S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
          refine ⟨⟨fun i => hp.1.1 i.succ, fun i => hp.1.2 i.succ⟩, ?_⟩
          have h1 := Fin.sum_univ_succ (fun i : Fin (m + 1) => (p.1 i : ℤ))
          have h2 := Fin.sum_univ_succ (fun i : Fin (m + 1) => (p.2 i : ℤ))
          rw [h1, h2, hp.2.2.1, hp.2.2.2] at hp
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [F, Finset.mem_filter] at hp₁ hp₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          apply Prod.ext <;> ext i
          · refine Fin.cases ?_ (fun j => congrFun h1 j) i
            rw [hp₁.2.2.1, hp₂.2.2.1]
          · refine Fin.cases ?_ (fun j => congrFun h2 j) i
            rw [hp₁.2.2.2, hp₂.2.2.2]
        · intro q hq
          simp only [S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hq
          refine ⟨(Fin.cons a q.1, Fin.cons b q.2), ?_, ?_⟩
          · simp only [F, S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
            refine ⟨⟨Fin.cases ha hq.1.1, Fin.cases hb hq.1.2⟩, ?_, rfl, rfl⟩
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> omega
          · ext i <;> simp
      have hunion : (S (m + 1)).filter (fun p =>
            ((∑ i : Fin (m + 1), (p.1 i : ℤ)) - ∑ i : Fin (m + 1), (p.2 i : ℤ)) % 3 = r) =
          F 0 0 ∪ F 1 1 ∪ F 1 0 ∪ F 0 1 := by
        ext p
        simp only [F, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨h1, h2⟩, hmod⟩
          have ha := h1 0; have hb := h2 0
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · left; left; left; exact ⟨⟨h1, h2⟩, hmod, ha, hb⟩
          · right; exact ⟨⟨h1, h2⟩, hmod, ha, hb⟩
          · left; right; exact ⟨⟨h1, h2⟩, hmod, ha, hb⟩
          · left; left; right; exact ⟨⟨h1, h2⟩, hmod, ha, hb⟩
        · rintro (((h | h) | h) | h) <;> exact ⟨h.1, h.2.1⟩
      have hd1 : Disjoint (F 0 0) (F 1 1) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [F, Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint (F 0 0 ∪ F 1 1) (F 1 0) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [F, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> omega
      have hd3 : Disjoint (F 0 0 ∪ F 1 1 ∪ F 1 0) (F 0 1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [F, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with (h1 | h1) | h1 <;> omega
      rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1,
        hcard_ab 0 0 (by simp) (by simp), hcard_ab 1 1 (by simp) (by simp),
        hcard_ab 1 0 (by simp) (by simp), hcard_ab 0 1 (by simp) (by simp)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num <;> ring
    have h0 := hstep 0 (by simp)
    have h1 := hstep 1 (by simp)
    have h2 := hstep 2 (by simp)
    norm_num at h0 h1 h2
    have h4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    rw [pow_succ]
    omega

private lemma diffModCount_le (m : ℕ) (r : ℤ) :
    3 * diffModCount m r ≤ 4 ^ m + 2 := by
  have h4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
  by_cases h0 : r = 0
  · subst h0; have := (diffModCount_exact m).1; omega
  by_cases h1 : r = 1
  · subst h1; have := (diffModCount_exact m).2.1; omega
  by_cases h2 : r = 2
  · subst h2; have := (diffModCount_exact m).2.2; omega
  have hempty : diffModCount m r = 0 := by
    unfold diffModCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hmod
    have hlt : ((∑ i : Fin m, (p.1 i : ℤ)) - ∑ i : Fin m, (p.2 i : ℤ)) % 3 < 3 :=
      Int.emod_lt_of_pos _ (by norm_num)
    have hge : 0 ≤ ((∑ i : Fin m, (p.1 i : ℤ)) - ∑ i : Fin m, (p.2 i : ℤ)) % 3 :=
      Int.emod_nonneg _ (by norm_num)
    omega
  rw [hempty]; omega

/-- The `2m`-th 3-adic modular energy set on `UnitD K` at modulus `3^t`. -/
private def EmSet (d m K t : ℕ) : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin m => UnitD K) ×ˢ
    (Fintype.piFinset fun _ : Fin m => UnitD K)).filter
    fun p => (∑ i : Fin m, (p.1 i) ^ d) % 3 ^ t = (∑ i : Fin m, (p.2 i) ^ d) % 3 ^ t

private lemma moment_eq_energy {d m K t : ℕ} (hK : 1 ≤ K) :
    ∑ f ∈ Finset.range (3 ^ t), ‖charUnitPow d K t f‖ ^ (2 * m) =
      (3 : ℝ) ^ t * ((EmSet d m K t).card : ℝ) / (((UnitD K).card : ℝ) ^ (2 * m)) := by
  set U := UnitD K
  set Um := Fintype.piFinset fun _ : Fin m => U
  have hcard_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [card_UnitD hK]; positivity
  have hsumC :
      ((∑ f ∈ Finset.range (3 ^ t), ‖charUnitPow d K t f‖ ^ (2 * m) : ℝ) : ℂ) =
      (((3 : ℝ) ^ t * ((EmSet d m K t).card : ℝ) / ((U.card : ℝ) ^ (2 * m)) : ℝ) : ℂ) := by
    have hterm : ∀ f : ℕ,
        ((‖charUnitPow d K t f‖ : ℝ) : ℂ) ^ (2 * m) =
        (∑ p ∈ Um ×ˢ Um,
          e ((((f : ℤ) * ((∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) -
            ∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) : ℤ) : ℝ) / 3 ^ t)) /
        ((U.card : ℂ) ^ (2 * m)) := by
      intro f
      have hnorm : ((‖charUnitPow d K t f‖ : ℝ) : ℂ) ^ (2 * m) =
          (charUnitPow d K t f) ^ m * (starRingEnd ℂ (charUnitPow d K t f)) ^ m := by
        rw [pow_mul, ← mul_pow]
        have hsq : ((‖charUnitPow d K t f‖ : ℝ) : ℂ) ^ 2 =
            charUnitPow d K t f * starRingEnd ℂ (charUnitPow d K t f) := by
          rw [mul_comm, Complex.conj_mul']
        rw [hsq]
      rw [hnorm]
      have hpow : (charUnitPow d K t f) ^ m =
          (∑ u ∈ Um, e ((((f : ℤ) * ∑ i : Fin m, ((u i : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) /
          ((U.card : ℂ) ^ m) := by
        unfold charUnitPow
        rw [div_pow]
        congr 1
        have h1 : (∑ v ∈ U, e ((((f : ℤ) * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) ^ m =
            ∏ _i : Fin m, ∑ v ∈ U, e ((((f : ℤ) * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by
          simp
        rw [h1, Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have he_prod : ∀ (T : Finset (Fin m)) (g : Fin m → ℝ),
            ∏ i ∈ T, e (g i) = e (∑ i ∈ T, g i) := by
          intro T g; classical
          induction T using Finset.induction_on with
          | empty => simp [e_zero]
          | insert j T hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← e_add]
        rw [he_prod]
        congr 1
        rw [← Finset.sum_div, Finset.mul_sum]; push_cast; rfl
      have hconj : starRingEnd ℂ (charUnitPow d K t f) ^ m =
          (∑ v ∈ Um, e (-((((f : ℤ) * ∑ i : Fin m, ((v i : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t))) /
          ((U.card : ℂ) ^ m) := by
        rw [← map_pow, hpow, map_div₀, map_pow, map_natCast, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold e
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
        ring
      rw [hpow, hconj, div_mul_div_comm, ← pow_add, show m + m = 2 * m by omega,
        Finset.sum_mul_sum, ← Finset.sum_product']
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← e_add]
      congr 1; push_cast; ring
    push_cast
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    have hinner : ∀ p ∈ Um ×ˢ Um,
        (∑ f ∈ Finset.range (3 ^ t),
          e ((((f : ℤ) * ((∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) -
            ∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) : ℤ) : ℝ) / 3 ^ t)) =
        if (∑ i : Fin m, (p.1 i) ^ d) % 3 ^ t = (∑ i : Fin m, (p.2 i) ^ d) % 3 ^ t then
          (3 : ℂ) ^ t
        else 0 := by
      intro p _
      rw [orthog_e_mod_three_pow]
      have hiff : (3 : ℤ) ^ t ∣ ((∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) -
            ∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) ↔
          (∑ i : Fin m, (p.1 i) ^ d) % 3 ^ t = (∑ i : Fin m, (p.2 i) ^ d) % 3 ^ t := by
        rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have h1 : (∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) =
            ((∑ i : Fin m, (p.1 i) ^ d : ℕ) : ℤ) := by push_cast; rfl
        have h2 : (∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) =
            ((∑ i : Fin m, (p.2 i) ^ d : ℕ) : ℤ) := by push_cast; rfl
        rw [h1, h2]
        constructor <;> intro h <;> exact_mod_cast h
      by_cases hd : (3 : ℤ) ^ t ∣ ((∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) -
          ∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d)
      · simp only [hd, hiff.mp hd, ↓reduceIte]
      · have hnd : ¬ ((∑ i : Fin m, (p.1 i) ^ d) % 3 ^ t =
            (∑ i : Fin m, (p.2 i) ^ d) % 3 ^ t) := fun h => hd (hiff.mpr h)
        simp only [hd, hnd, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
    rfl
  exact Complex.ofReal_injective hsumC

private lemma EmSet_step_le {d m t : ℕ} (hd : 1 ≤ d) (ht : multiplicity (3 : ℕ) d + 1 ≤ t) :
    3 * (EmSet d m (t + 1 - multiplicity (3 : ℕ) d) (t + 1)).card ≤
      (4 ^ m + 2) * (EmSet d m (t - multiplicity (3 : ℕ) d) t).card := by
  set a := multiplicity (3 : ℕ) d
  set s := t - a
  have hs1 : 1 ≤ s := by omega
  have hs_succ : t + 1 - a = s + 1 := by omega
  rw [hs_succ]

  let proj : ((Fin m → ℕ) × (Fin m → ℕ)) → ((Fin m → ℕ) × (Fin m → ℕ)) :=
    fun p => (fun i => p.1 i % 3 ^ s, fun i => p.2 i % 3 ^ s)
  have hmaps : ∀ p ∈ EmSet d m (s + 1) (t + 1), proj p ∈ EmSet d m s t := by
    intro p hp
    simp only [EmSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    refine ⟨⟨fun i => ((mem_UnitD_add hs1 (l := 1)).mp (hp.1.1 i)).1,
      fun i => ((mem_UnitD_add hs1 (l := 1)).mp (hp.1.2 i)).1⟩, ?_⟩

    have hpow_congr : ∀ v ∈ UnitD (s + 1),
        (v ^ d : ℤ) ≡ ((v % 3 ^ s : ℕ) : ℤ) ^ d [ZMOD (3 : ℤ) ^ t] := by
      intro v hv
      have hdecomp : (v : ℤ) = ((v % 3 ^ s : ℕ) : ℤ) + (3 : ℤ) ^ s * ((v / 3 ^ s : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mod_add_div v (3 ^ s)).symm
      have hlift := unit_pow_lift_congr hd ht ((v % 3 ^ s : ℕ) : ℤ) ((v / 3 ^ s : ℕ) : ℤ)
      rw [← hdecomp] at hlift
      have ht_dvd : (3 : ℤ) ^ t ∣ (v : ℤ) ^ d - ((v % 3 ^ s : ℕ) : ℤ) ^ d := by
        have h1 : (3 : ℤ) ^ t ∣ (3 : ℤ) ^ (t + 1) := pow_dvd_pow 3 (Nat.le_succ t)
        have h2 := h1.trans hlift
        have h3 : (3 : ℤ) ^ t ∣ ((d / 3 ^ a : ℕ) : ℤ) * ((v % 3 ^ s : ℕ) : ℤ) ^ (d - 1) *
            ((v / 3 ^ s : ℕ) : ℤ) * (3 : ℤ) ^ t := dvd_mul_left _ _
        have hsum := dvd_add h2 h3
        convert hsum using 1; ring
      exact Int.modEq_iff_dvd.mpr (by rcases ht_dvd with ⟨q, hq⟩; exact ⟨-q, by linarith⟩)
    have h1 : (∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) ≡
        (∑ i : Fin m, ((p.1 i % 3 ^ s : ℕ) : ℤ) ^ d) [ZMOD (3 : ℤ) ^ t] :=
      int_modEq_sum fun i _ => hpow_congr (p.1 i) (hp.1.1 i)
    have h2 : (∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) ≡
        (∑ i : Fin m, ((p.2 i % 3 ^ s : ℕ) : ℤ) ^ d) [ZMOD (3 : ℤ) ^ t] :=
      int_modEq_sum fun i _ => hpow_congr (p.2 i) (hp.1.2 i)
    have h12 : (∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) ≡
        (∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) [ZMOD (3 : ℤ) ^ t] := by
      have h3dvd : 3 ^ t ∣ 3 ^ (t + 1) := pow_dvd_pow 3 (Nat.le_succ t)
      have hmN : (∑ i : Fin m, (p.1 i) ^ d) % 3 ^ t = (∑ i : Fin m, (p.2 i) ^ d) % 3 ^ t := by
        rw [← Nat.mod_mod_of_dvd _ h3dvd, hp.2, Nat.mod_mod_of_dvd _ h3dvd]
      have : ((∑ i : Fin m, (p.1 i) ^ d : ℕ) : ℤ) ≡ ((∑ i : Fin m, (p.2 i) ^ d : ℕ) : ℤ)
          [ZMOD (3 : ℤ) ^ t] := by exact_mod_cast hmN
      simpa [Nat.cast_sum] using this
    have hfin := h1.symm.trans (h12.trans h2)
    have hfinZ : ((∑ i : Fin m, (p.1 i % 3 ^ s) ^ d : ℕ) : ℤ) ≡
        ((∑ i : Fin m, (p.2 i % 3 ^ s) ^ d : ℕ) : ℤ) [ZMOD (3 : ℤ) ^ t] := by
      simpa [Nat.cast_sum] using hfin
    exact_mod_cast hfinZ

  have hfiber : ∀ q ∈ EmSet d m s t,
      3 * ((EmSet d m (s + 1) (t + 1)).filter (fun p => proj p = q)).card ≤ 4 ^ m + 2 := by
    intro q hq
    simp only [EmSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hq

    have hdiv : (3 : ℤ) ^ t ∣ ((∑ i : Fin m, ((q.1 i : ℕ) : ℤ) ^ d) -
        ∑ i : Fin m, ((q.2 i : ℕ) : ℤ) ^ d) := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h1 : (∑ i : Fin m, ((q.1 i : ℕ) : ℤ) ^ d) =
          ((∑ i : Fin m, (q.1 i) ^ d : ℕ) : ℤ) := by push_cast; rfl
      have h2 : (∑ i : Fin m, ((q.2 i : ℕ) : ℤ) ^ d) =
          ((∑ i : Fin m, (q.2 i) ^ d : ℕ) : ℤ) := by push_cast; rfl
      rw [h1, h2]; exact_mod_cast hq.2
    rcases hdiv with ⟨R, hR⟩
    set d0 : ℤ := ((d / 3 ^ a : ℕ) : ℤ)
    have hd0_ndvd : ¬ (3 : ℤ) ∣ d0 := by
      intro ⟨k, hk⟩
      have h3a1 : 3 ^ (a + 1) ∣ d := by
        have h3a_dvd : 3 ^ a ∣ d := pow_multiplicity_dvd _ _
        have hd_eq : d = 3 ^ a * (d / 3 ^ a) := (Nat.mul_div_cancel' h3a_dvd).symm
        have hkN : 3 ∣ d / 3 ^ a := Int.ofNat_dvd.mp ⟨k, hk⟩
        rcases hkN with ⟨c, hc⟩
        exact ⟨c, by rw [hd_eq, hc, pow_succ]; ring⟩
      have hle := (multiplicity_dvd_iff_le (p := 3) (by omega : d ≠ 0)).mp h3a1
      omega

    set r0 : ℤ := (-(d0 * R)) % 3
    have hcard_le : ((EmSet d m (s + 1) (t + 1)).filter (fun p => proj p = q)).card ≤
        diffModCount m r0 := by
      unfold diffModCount
      refine Finset.card_le_card_of_injOn
        (fun p => (fun i => p.1 i / 3 ^ s, fun i => p.2 i / 3 ^ s)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter] at hp
        have hpE := hp.1
        have hproj := hp.2
        simp only [EmSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hpE
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
        have hbit : ∀ v ∈ UnitD (s + 1), v / 3 ^ s ∈ ({0, 1} : Finset ℕ) := by
          intro v hv
          have hd1 := ((mem_UnitD_add hs1 (l := 1)).mp hv).2
          have hlt := lt_of_mem_D hd1
          simp only [pow_one] at hlt
          have hmod := (mem_D_succ 0 _).mp hd1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          generalize v / 3 ^ s = qv at hlt hmod ⊢
          omega
        refine ⟨⟨fun i => hbit (p.1 i) (hpE.1.1 i), fun i => hbit (p.2 i) (hpE.1.2 i)⟩, ?_⟩

        have hp1_eq : ∀ i : Fin m, (p.1 i : ℤ) =
            (q.1 i : ℤ) + (3 : ℤ) ^ s * ((p.1 i / 3 ^ s : ℕ) : ℤ) := by
          intro i
          have hm : p.1 i % 3 ^ s = q.1 i := congrFun (congrArg Prod.fst hproj) i
          have := (Nat.mod_add_div (p.1 i) (3 ^ s)).symm
          rw [hm] at this; exact_mod_cast this
        have hp2_eq : ∀ i : Fin m, (p.2 i : ℤ) =
            (q.2 i : ℤ) + (3 : ℤ) ^ s * ((p.2 i / 3 ^ s : ℕ) : ℤ) := by
          intro i
          have hm : p.2 i % 3 ^ s = q.2 i := congrFun (congrArg Prod.snd hproj) i
          have := (Nat.mod_add_div (p.2 i) (3 ^ s)).symm
          rw [hm] at this; exact_mod_cast this
        have hlift1 : ∀ i : Fin m,
            (3 : ℤ) ^ (t + 1) ∣ ((p.1 i : ℕ) : ℤ) ^ d -
              (((q.1 i : ℕ) : ℤ) ^ d + d0 * ((q.1 i : ℕ) : ℤ) ^ (d - 1) *
                ((p.1 i / 3 ^ s : ℕ) : ℤ) * (3 : ℤ) ^ t) := by
          intro i; rw [hp1_eq i]; exact unit_pow_lift_congr hd ht _ _
        have hlift2 : ∀ i : Fin m,
            (3 : ℤ) ^ (t + 1) ∣ ((p.2 i : ℕ) : ℤ) ^ d -
              (((q.2 i : ℕ) : ℤ) ^ d + d0 * ((q.2 i : ℕ) : ℤ) ^ (d - 1) *
                ((p.2 i / 3 ^ s : ℕ) : ℤ) * (3 : ℤ) ^ t) := by
          intro i; rw [hp2_eq i]; exact unit_pow_lift_congr hd ht _ _
        have hq1_mod : ∀ i : Fin m, ((q.1 i : ℕ) : ℤ) ^ (d - 1) ≡ 1 [ZMOD 3] := by
          intro i
          have h1 : ((q.1 i : ℕ) : ℤ) ≡ 1 [ZMOD 3] := by
            have := (mem_UnitD.mp (hq.1.1 i)).2; exact_mod_cast this
          simpa using h1.pow (d - 1)
        have hq2_mod : ∀ i : Fin m, ((q.2 i : ℕ) : ℤ) ^ (d - 1) ≡ 1 [ZMOD 3] := by
          intro i
          have h1 : ((q.2 i : ℕ) : ℤ) ≡ 1 [ZMOD 3] := by
            have := (mem_UnitD.mp (hq.1.2 i)).2; exact_mod_cast this
          simpa using h1.pow (d - 1)
        have hsum1 : (3 : ℤ) ^ (t + 1) ∣
            (∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) -
            ((∑ i : Fin m, ((q.1 i : ℕ) : ℤ) ^ d) +
              d0 * (∑ i : Fin m, ((q.1 i : ℕ) : ℤ) ^ (d - 1) * ((p.1 i / 3 ^ s : ℕ) : ℤ)) *
                (3 : ℤ) ^ t) := by
          have h := Finset.dvd_sum (s := Finset.univ) fun i _ => hlift1 i
          convert h using 1
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        have hsum2 : (3 : ℤ) ^ (t + 1) ∣
            (∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) -
            ((∑ i : Fin m, ((q.2 i : ℕ) : ℤ) ^ d) +
              d0 * (∑ i : Fin m, ((q.2 i : ℕ) : ℤ) ^ (d - 1) * ((p.2 i / 3 ^ s : ℕ) : ℤ)) *
                (3 : ℤ) ^ t) := by
          have h := Finset.dvd_sum (s := Finset.univ) fun i _ => hlift2 i
          convert h using 1
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        have hp_dvd : (3 : ℤ) ^ (t + 1) ∣
            (∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) - (∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) := by
          rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have h1 : (∑ i : Fin m, ((p.1 i : ℕ) : ℤ) ^ d) =
              ((∑ i : Fin m, (p.1 i) ^ d : ℕ) : ℤ) := by push_cast; rfl
          have h2 : (∑ i : Fin m, ((p.2 i : ℕ) : ℤ) ^ d) =
              ((∑ i : Fin m, (p.2 i) ^ d : ℕ) : ℤ) := by push_cast; rfl
          rw [h1, h2]; exact_mod_cast hpE.2

        set S1 := ∑ i : Fin m, ((q.1 i : ℕ) : ℤ) ^ (d - 1) * ((p.1 i / 3 ^ s : ℕ) : ℤ)
        set S2 := ∑ i : Fin m, ((q.2 i : ℕ) : ℤ) ^ (d - 1) * ((p.2 i / 3 ^ s : ℕ) : ℤ)
        have hcomb : (3 : ℤ) ^ (t + 1) ∣ (3 : ℤ) ^ t * (R + d0 * (S1 - S2)) := by
          have hsub := dvd_sub hp_dvd (dvd_sub hsum1 hsum2)
          convert hsub using 1
          linear_combination -hR
        have h3_dvd : (3 : ℤ) ∣ R + d0 * (S1 - S2) := by
          rcases hcomb with ⟨w, hw⟩
          refine ⟨w, ?_⟩
          have h3ne : (3 : ℤ) ^ t ≠ 0 := by positivity
          apply mul_left_cancel₀ h3ne
          rw [pow_succ] at hw; linarith

        have hS1 : S1 ≡ ∑ i : Fin m, ((p.1 i / 3 ^ s : ℕ) : ℤ) [ZMOD 3] := by
          dsimp [S1]
          refine int_modEq_sum fun i _ => ?_
          simpa using (hq1_mod i).mul_right ((p.1 i / 3 ^ s : ℕ) : ℤ)
        have hS2 : S2 ≡ ∑ i : Fin m, ((p.2 i / 3 ^ s : ℕ) : ℤ) [ZMOD 3] := by
          dsimp [S2]
          refine int_modEq_sum fun i _ => ?_
          simpa using (hq2_mod i).mul_right ((p.2 i / 3 ^ s : ℕ) : ℤ)
        have hD := Int.ModEq.sub hS1 hS2
        set Δ : ℤ := (∑ i : Fin m, ((p.1 i / 3 ^ s : ℕ) : ℤ)) -
          ∑ i : Fin m, ((p.2 i / 3 ^ s : ℕ) : ℤ)
        have h3_dvd' : (3 : ℤ) ∣ R + d0 * Δ := by
          have h0 : R + d0 * (S1 - S2) ≡ R + d0 * Δ [ZMOD 3] :=
            (hD.mul_left d0).add_left R
          exact Int.modEq_zero_iff_dvd.mp (h0.symm.trans (Int.modEq_zero_iff_dvd.mpr h3_dvd))

        have hd0_sq : d0 * d0 ≡ 1 [ZMOD 3] := by
          have hlt := Int.emod_lt_of_pos d0 (by norm_num : (0 : ℤ) < 3)
          have hge := Int.emod_nonneg d0 (by norm_num : (3 : ℤ) ≠ 0)
          have hne0 : d0 % 3 ≠ 0 := fun h => hd0_ndvd (Int.dvd_of_emod_eq_zero h)
          have hcases : d0 % 3 = 1 ∨ d0 % 3 = 2 := by omega
          rcases hcases with h | h <;> rw [Int.ModEq, Int.mul_emod, h] <;> norm_num
        have hmul_zero : d0 * (R + d0 * Δ) ≡ 0 [ZMOD 3] :=
          Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h3_dvd' d0)
        have hmod_Δ : Δ ≡ -(d0 * R) [ZMOD 3] := by
          have h1 : d0 * R + (d0 * d0) * Δ ≡ 0 [ZMOD 3] := by
            convert hmul_zero using 1; ring
          have h2 : d0 * R + 1 * Δ ≡ 0 [ZMOD 3] :=
            ((hd0_sq.mul_right Δ).add_left (d0 * R)).symm.trans h1
          have h3 := h2.sub_right (d0 * R)
          convert h3 using 1 <;> ring
        exact hmod_Δ
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        have hd1 : (fun i => p₁.1 i / 3 ^ s) = (fun i => p₂.1 i / 3 ^ s) := congrArg Prod.fst heq
        have hd2 : (fun i => p₁.2 i / 3 ^ s) = (fun i => p₂.2 i / 3 ^ s) := congrArg Prod.snd heq
        have hm1 : (fun i => p₁.1 i % 3 ^ s) = (fun i => p₂.1 i % 3 ^ s) := by
          have h1 := congrArg Prod.fst hp₁.2
          have h2 := congrArg Prod.fst hp₂.2
          exact h1.trans h2.symm
        have hm2 : (fun i => p₁.2 i % 3 ^ s) = (fun i => p₂.2 i % 3 ^ s) := by
          have h1 := congrArg Prod.snd hp₁.2
          have h2 := congrArg Prod.snd hp₂.2
          exact h1.trans h2.symm
        apply Prod.ext <;> ext i
        · have hmod := congrFun hm1 i
          have hdiv := congrFun hd1 i
          rw [← Nat.mod_add_div (p₁.1 i) (3 ^ s), ← Nat.mod_add_div (p₂.1 i) (3 ^ s), hmod, hdiv]
        · have hmod := congrFun hm2 i
          have hdiv := congrFun hd2 i
          rw [← Nat.mod_add_div (p₁.2 i) (3 ^ s), ← Nat.mod_add_div (p₂.2 i) (3 ^ s), hmod, hdiv]
    exact (Nat.mul_le_mul_left 3 hcard_le).trans (diffModCount_le m r0)

  have hpart : (EmSet d m (s + 1) (t + 1)).card =
      ∑ q ∈ EmSet d m s t, ((EmSet d m (s + 1) (t + 1)).filter (fun p => proj p = q)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [hpart, Finset.mul_sum]
  calc
    ∑ q ∈ EmSet d m s t, 3 * ((EmSet d m (s + 1) (t + 1)).filter (fun p => proj p = q)).card ≤
        ∑ _q ∈ EmSet d m s t, (4 ^ m + 2) := Finset.sum_le_sum hfiber
    _ = (4 ^ m + 2) * (EmSet d m s t).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem cantor_unit_pow_moment_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {K t : ℕ} (ht : multiplicity (3 : ℕ) d + 1 ≤ t) (htK : t ≤ K) :
    ∑ f ∈ Finset.range (3 ^ t), ‖charUnitPow d K t f‖ ^ (2 * m) ≤
      (3 : ℝ) ^ (multiplicity (3 : ℕ) d + 1) * (1 + 2 / (4 : ℝ) ^ m) ^ (t - multiplicity (3 : ℕ) d - 1) := by
  set a := multiplicity (3 : ℕ) d
  have hK1 : 1 ≤ K := by omega
  have ht1 : 1 ≤ t := by omega

  have hE_all : ∀ s : ℕ, a + 1 ≤ s →
      ((EmSet d m (s - a) s).card : ℝ) ≤ (((4 : ℝ) ^ m + 2) / 3) ^ (s - a - 1) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      have hsub : a + 1 - a = 1 := by omega
      rw [hsub]
      simp only [Nat.sub_self, pow_zero]
      have hcard1 : (UnitD 1).card = 1 := by rw [card_UnitD (le_refl 1)]; norm_num
      have hle : (EmSet d m 1 (a + 1)).card ≤ 1 := by
        calc
          (EmSet d m 1 (a + 1)).card ≤
              ((Fintype.piFinset fun _ : Fin m => UnitD 1) ×ˢ
                (Fintype.piFinset fun _ : Fin m => UnitD 1)).card := Finset.card_filter_le _ _
          _ = 1 := by simp [Finset.card_product, Fintype.card_piFinset, hcard1]
      exact_mod_cast hle
    | succ s hs ih =>
      have hstep := EmSet_step_le (m := m) hd hs
      have hstepR : 3 * ((EmSet d m (s + 1 - a) (s + 1)).card : ℝ) ≤
          ((4 : ℝ) ^ m + 2) * ((EmSet d m (s - a) s).card : ℝ) := by exact_mod_cast hstep
      have hexp : s + 1 - a - 1 = (s - a - 1) + 1 := by omega
      rw [hexp, pow_succ]
      have hdiv : ((EmSet d m (s + 1 - a) (s + 1)).card : ℝ) ≤
          (((4 : ℝ) ^ m + 2) / 3) * ((EmSet d m (s - a) s).card : ℝ) := by linarith
      calc
        ((EmSet d m (s + 1 - a) (s + 1)).card : ℝ) ≤
            (((4 : ℝ) ^ m + 2) / 3) * ((EmSet d m (s - a) s).card : ℝ) := hdiv
        _ ≤ (((4 : ℝ) ^ m + 2) / 3) * (((4 : ℝ) ^ m + 2) / 3) ^ (s - a - 1) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (((4 : ℝ) ^ m + 2) / 3) ^ (s - a - 1) * (((4 : ℝ) ^ m + 2) / 3) := by ring

  have hchar_eq : ∀ f : ℕ, charUnitPow d K t f = charUnitPow d (t - a) t f := by
    intro f
    have hKeq : K = (t - a) + (K - (t - a)) := by omega
    unfold charUnitPow
    rw [hKeq, sum_UnitD_add (by omega : 1 ≤ t - a) (K - (t - a))]
    have hinner : ∀ u ∈ UnitD (t - a),
        ∑ w ∈ D (K - (t - a)),
          e ((((f : ℤ) * ((u + 3 ^ (t - a) * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
        (2 : ℂ) ^ (K - (t - a)) * e ((((f : ℤ) * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by
      intro u _
      have heq : ∀ w ∈ D (K - (t - a)),
          e ((((f : ℤ) * ((u + 3 ^ (t - a) * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
          e ((((f : ℤ) * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by
        intro w _
        have hlift := unit_pow_lift_congr hd ht (u : ℤ) (w : ℤ)
        have hdvd : (3 : ℤ) ^ t ∣ ((u + 3 ^ (t - a) * w : ℕ) : ℤ) ^ d - (u : ℤ) ^ d := by
          have h1 : (3 : ℤ) ^ t ∣ (3 : ℤ) ^ (t + 1) := pow_dvd_pow 3 (Nat.le_succ t)
          have h2 : (3 : ℤ) ^ t ∣
              ((u + 3 ^ (t - a) * w : ℕ) : ℤ) ^ d -
                ((u : ℤ) ^ d + ((d / 3 ^ a : ℕ) : ℤ) * (u : ℤ) ^ (d - 1) *
                  (w : ℤ) * (3 : ℤ) ^ t) := by
            have := h1.trans hlift; exact_mod_cast this
          have h3 : (3 : ℤ) ^ t ∣
              ((d / 3 ^ a : ℕ) : ℤ) * (u : ℤ) ^ (d - 1) * (w : ℤ) * (3 : ℤ) ^ t :=
            dvd_mul_left _ _
          convert dvd_add h2 h3 using 1; ring
        rcases hdvd with ⟨q, hq⟩
        have h3ne : (3 : ℝ) ^ t ≠ 0 := by positivity
        have harg : ((((f : ℤ) * ((u + 3 ^ (t - a) * w : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) =
            ((((f : ℤ) * (u : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) + (((f : ℤ) * q : ℤ) : ℝ) := by
          have hqR : (((u + 3 ^ (t - a) * w : ℕ) : ℤ) : ℝ) ^ d - ((u : ℤ) : ℝ) ^ d =
              (3 : ℝ) ^ t * (q : ℝ) := by exact_mod_cast hq
          push_cast at hqR ⊢
          field_simp [h3ne]
          linear_combination (f : ℝ) * hqR
        rw [harg, e_add_int]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, card_D, nsmul_eq_mul]
      push_cast; rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      card_UnitD (by omega : 1 ≤ t - a + (K - (t - a))), card_UnitD (by omega : 1 ≤ t - a)]
    have hpow : (2 : ℂ) ^ (t - a + (K - (t - a)) - 1) =
        (2 : ℂ) ^ (K - (t - a)) * (2 : ℂ) ^ (t - a - 1) := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  rw [Finset.sum_congr rfl fun f _ => by rw [hchar_eq f]]
  rw [moment_eq_energy (by omega : 1 ≤ t - a), card_UnitD (by omega : 1 ≤ t - a)]
  have hE := hE_all t ht
  set e := t - a - 1
  have hteq : t = (a + 1) + e := by omega
  have h3pow : (3 : ℝ) ^ t = (3 : ℝ) ^ (a + 1) * (3 : ℝ) ^ e := by rw [hteq, pow_add]
  have h2pow : (((2 : ℕ) ^ e : ℕ) : ℝ) ^ (2 * m) = ((4 : ℝ) ^ m) ^ e := by
    push_cast
    rw [← pow_mul, mul_comm e (2 * m), pow_mul, pow_mul]
    norm_num
  have hrat : (3 : ℝ) ^ e * (((4 : ℝ) ^ m + 2) / 3) ^ e / ((4 : ℝ) ^ m) ^ e =
      (1 + 2 / (4 : ℝ) ^ m) ^ e := by
    rw [← mul_pow, ← div_pow]
    congr 1
    have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h4ne]
  calc
    (3 : ℝ) ^ t * ((EmSet d m (t - a) t).card : ℝ) / (((2 ^ e : ℕ) : ℝ) ^ (2 * m)) ≤
        (3 : ℝ) ^ t * (((4 : ℝ) ^ m + 2) / 3) ^ e / (((2 ^ e : ℕ) : ℝ) ^ (2 * m)) := by gcongr
    _ = (3 : ℝ) ^ (a + 1) *
          ((3 : ℝ) ^ e * (((4 : ℝ) ^ m + 2) / 3) ^ e / ((4 : ℝ) ^ m) ^ e) := by
      rw [h3pow, h2pow]; ring
    _ = (3 : ℝ) ^ (a + 1) * (1 + 2 / (4 : ℝ) ^ m) ^ e := by rw [hrat]

theorem hensel_unit_pow_two_surj {d : ℕ} (hd : 1 ≤ d) :
    ∀ t : ℕ, 1 ≤ t → ∀ N : ℕ,
      N % 3 ^ (multiplicity (3 : ℕ) d + 1) = 2 % 3 ^ (multiplicity (3 : ℕ) d + 1) →
      ∃ u₁ ∈ UnitD t, ∃ u₂ ∈ UnitD t, (u₁ ^ d + u₂ ^ d) % 3 ^ t = N % 3 ^ t := by
  set a := multiplicity (3 : ℕ) d
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro N hN
    refine ⟨1, one_mem_UnitD le_rfl, 1, one_mem_UnitD le_rfl, ?_⟩
    have h3dvd : 3 ^ 1 ∣ 3 ^ (a + 1) := pow_dvd_pow 3 (by omega)
    rw [one_pow, ← Nat.mod_mod_of_dvd N h3dvd, hN, Nat.mod_mod_of_dvd _ h3dvd]
    norm_num
  | succ t ht ih =>
    intro N hN
    by_cases hle : t + 1 ≤ a + 1
    · refine ⟨1, one_mem_UnitD (by omega), 1, one_mem_UnitD (by omega), ?_⟩
      have hdvd : 3 ^ (t + 1) ∣ 3 ^ (a + 1) := pow_dvd_pow 3 hle
      rw [one_pow, ← Nat.mod_mod_of_dvd N hdvd, hN, Nat.mod_mod_of_dvd _ hdvd]
      norm_num
    · have hta : a + 1 ≤ t := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hprev⟩ := ih N hN
      set s := t - a
      have hs1 : 1 ≤ s := by omega

      have hproj_mem : ∀ u ∈ UnitD t, u % 3 ^ s ∈ UnitD s := fun u hu => by
        have hteq : t = s + a := by omega
        rw [hteq] at hu
        exact ((mem_UnitD_add hs1 (l := a)).mp hu).1
      set v₁ := u₁ % 3 ^ s
      set v₂ := u₂ % 3 ^ s
      have hv₁ : v₁ ∈ UnitD s := hproj_mem u₁ hu₁
      have hv₂ : v₂ ∈ UnitD s := hproj_mem u₂ hu₂
      have hv_pow : ∀ u ∈ UnitD t,
          (u ^ d : ℤ) ≡ ((u % 3 ^ s : ℕ) : ℤ) ^ d [ZMOD (3 : ℤ) ^ t] := by
        intro u hu
        have hdecomp : (u : ℤ) =
            ((u % 3 ^ s : ℕ) : ℤ) + (3 : ℤ) ^ s * ((u / 3 ^ s : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mod_add_div u (3 ^ s)).symm
        have hlift := unit_pow_lift_congr hd hta ((u % 3 ^ s : ℕ) : ℤ) ((u / 3 ^ s : ℕ) : ℤ)
        rw [← hdecomp] at hlift
        have ht_dvd : (3 : ℤ) ^ t ∣ (u : ℤ) ^ d - ((u % 3 ^ s : ℕ) : ℤ) ^ d := by
          have h1 := (pow_dvd_pow (3 : ℤ) (Nat.le_succ t)).trans hlift
          have h2 : (3 : ℤ) ^ t ∣ ((d / 3 ^ a : ℕ) : ℤ) * ((u % 3 ^ s : ℕ) : ℤ) ^ (d - 1) *
              ((u / 3 ^ s : ℕ) : ℤ) * (3 : ℤ) ^ t := dvd_mul_left _ _
          convert dvd_add h1 h2 using 1; ring
        exact Int.modEq_iff_dvd.mpr (by rcases ht_dvd with ⟨q, hq⟩; exact ⟨-q, by linarith⟩)
      have hmod_v : (3 : ℤ) ^ t ∣ (N : ℤ) - ((v₁ : ℤ) ^ d + (v₂ : ℤ) ^ d) := by
        have h1 := hv_pow u₁ hu₁
        have h2 := hv_pow u₂ hu₂
        have h12 : ((u₁ ^ d + u₂ ^ d : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (3 : ℤ) ^ t] := by
          exact_mod_cast hprev
        have hsum := (h1.add h2).symm.trans (by simpa using h12)
        exact Int.modEq_iff_dvd.mp hsum
      rcases hmod_v with ⟨R, hR⟩
      set d0 : ℤ := ((d / 3 ^ a : ℕ) : ℤ)
      have hd0_ndvd : ¬ (3 : ℤ) ∣ d0 := by
        intro ⟨k, hk⟩
        have h3a1 : 3 ^ (a + 1) ∣ d := by
          have h3a_dvd : 3 ^ a ∣ d := pow_multiplicity_dvd _ _
          have hd_eq : d = 3 ^ a * (d / 3 ^ a) := (Nat.mul_div_cancel' h3a_dvd).symm
          have hkN : 3 ∣ d / 3 ^ a := Int.ofNat_dvd.mp ⟨k, hk⟩
          rcases hkN with ⟨c, hc⟩
          exact ⟨c, by rw [hd_eq, hc, pow_succ]; ring⟩
        have hle := (multiplicity_dvd_iff_le (p := 3) (by omega : d ≠ 0)).mp h3a1
        omega
      have hd0_sq : d0 * d0 ≡ 1 [ZMOD 3] := by
        have hlt := Int.emod_lt_of_pos d0 (by norm_num : (0 : ℤ) < 3)
        have hge := Int.emod_nonneg d0 (by norm_num : (3 : ℤ) ≠ 0)
        have hne0 : d0 % 3 ≠ 0 := fun h => hd0_ndvd (Int.dvd_of_emod_eq_zero h)
        have hcases : d0 % 3 = 1 ∨ d0 % 3 = 2 := by omega
        rcases hcases with h | h <;> rw [Int.ModEq, Int.mul_emod, h] <;> norm_num

      set tgt : ℤ := (d0 * R) % 3
      have htgt_range : tgt = 0 ∨ tgt = 1 ∨ tgt = 2 := by
        have hlt := Int.emod_lt_of_pos (d0 * R) (by norm_num : (0 : ℤ) < 3)
        have hge := Int.emod_nonneg (d0 * R) (by norm_num : (3 : ℤ) ≠ 0)
        omega
      have hd0_cancel : ∀ b : ℤ, d0 * R ≡ b [ZMOD 3] → (3 : ℤ) ∣ R - d0 * b := by
        intro b hb
        have h1 : d0 * (d0 * R) ≡ d0 * b [ZMOD 3] := hb.mul_left d0
        have h2 : (d0 * d0) * R ≡ d0 * b [ZMOD 3] := by convert h1 using 1; ring
        have h3 : 1 * R ≡ d0 * b [ZMOD 3] := (hd0_sq.mul_right R).symm.trans h2
        rw [one_mul] at h3
        exact Int.modEq_iff_dvd.mp h3.symm
      obtain ⟨b₁, b₂, hb₁, hb₂, hbb⟩ :
          ∃ b₁ b₂ : ℕ, b₁ ≤ 1 ∧ b₂ ≤ 1 ∧ (3 : ℤ) ∣ R - d0 * ((b₁ : ℤ) + (b₂ : ℤ)) := by
        rcases htgt_range with h | h | h
        · refine ⟨0, 0, by norm_num, by norm_num, hd0_cancel 0 ?_⟩
          rw [Int.ModEq]; exact h
        · refine ⟨1, 0, by norm_num, by norm_num, hd0_cancel 1 ?_⟩
          rw [Int.ModEq]; exact h
        · refine ⟨1, 1, by norm_num, by norm_num, hd0_cancel 2 ?_⟩
          rw [Int.ModEq]; exact h

      set w₁ := v₁ + 3 ^ s * b₁
      set w₂ := v₂ + 3 ^ s * b₂
      have hmem_lift : ∀ v ∈ UnitD s, ∀ b : ℕ, b ≤ 1 → v + 3 ^ s * b ∈ UnitD (t + 1) := by
        intro v hv b hb
        have ht1_eq : t + 1 = s + (a + 1) := by omega
        rw [ht1_eq, mem_UnitD_add hs1]
        have hlt := lt_of_mem_UnitD hv
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        refine ⟨hv, ?_⟩
        interval_cases b
        · exact zero_mem_D (a + 1)
        · exact one_mem_D (by omega)
      refine ⟨w₁, hmem_lift v₁ hv₁ b₁ hb₁, w₂, hmem_lift v₂ hv₂ b₂ hb₂, ?_⟩
      have hl1 := unit_pow_lift_congr hd hta (v₁ : ℤ) (b₁ : ℤ)
      have hl2 := unit_pow_lift_congr hd hta (v₂ : ℤ) (b₂ : ℤ)
      have hv1_pow : (v₁ : ℤ) ^ (d - 1) ≡ 1 [ZMOD 3] := by
        have h1 : (v₁ : ℤ) ≡ 1 [ZMOD 3] := by
          have := (mem_UnitD.mp hv₁).2; exact_mod_cast this
        simpa using h1.pow (d - 1)
      have hv2_pow : (v₂ : ℤ) ^ (d - 1) ≡ 1 [ZMOD 3] := by
        have h1 : (v₂ : ℤ) ≡ 1 [ZMOD 3] := by
          have := (mem_UnitD.mp hv₂).2; exact_mod_cast this
        simpa using h1.pow (d - 1)
      have h3_extra : (3 : ℤ) ∣
          d0 * ((v₁ : ℤ) ^ (d - 1) * (b₁ : ℤ) + (v₂ : ℤ) ^ (d - 1) * (b₂ : ℤ)) -
          d0 * ((b₁ : ℤ) + (b₂ : ℤ)) := by
        have h1 : (v₁ : ℤ) ^ (d - 1) * (b₁ : ℤ) ≡ (b₁ : ℤ) [ZMOD 3] := by
          simpa using hv1_pow.mul_right (b₁ : ℤ)
        have h2 : (v₂ : ℤ) ^ (d - 1) * (b₂ : ℤ) ≡ (b₂ : ℤ) [ZMOD 3] := by
          simpa using hv2_pow.mul_right (b₂ : ℤ)
        have h12 := (h1.add h2).mul_left d0
        exact Int.modEq_iff_dvd.mp h12.symm
      have h3_tot : (3 : ℤ) ∣
          R - d0 * ((v₁ : ℤ) ^ (d - 1) * (b₁ : ℤ) + (v₂ : ℤ) ^ (d - 1) * (b₂ : ℤ)) := by
        have h := dvd_sub hbb h3_extra
        convert h using 1; ring
      have h3t_tot : (3 : ℤ) ^ (t + 1) ∣
          (3 : ℤ) ^ t * (R - d0 * ((v₁ : ℤ) ^ (d - 1) * (b₁ : ℤ) +
            (v₂ : ℤ) ^ (d - 1) * (b₂ : ℤ))) := by
        rw [pow_succ]; exact mul_dvd_mul_left _ h3_tot
      have hfinal : (3 : ℤ) ^ (t + 1) ∣ (N : ℤ) - ((w₁ : ℤ) ^ d + (w₂ : ℤ) ^ d) := by
        have hadd := dvd_sub h3t_tot (dvd_add hl1 hl2)
        have hw1Z : (w₁ : ℤ) = (v₁ : ℤ) + (3 : ℤ) ^ s * (b₁ : ℤ) := by simp [w₁]
        have hw2Z : (w₂ : ℤ) = (v₂ : ℤ) + (3 : ℤ) ^ s * (b₂ : ℤ) := by simp [w₂]
        rw [hw1Z, hw2Z]
        convert hadd using 1
        dsimp [s, d0]
        linear_combination hR
      have hmodZ : (((w₁ ^ d + w₂ ^ d : ℕ) : ℤ)) % ((3 : ℤ) ^ (t + 1)) =
          (N : ℤ) % ((3 : ℤ) ^ (t + 1)) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have hneg : (3 : ℤ) ^ (t + 1) ∣ ((w₁ ^ d + w₂ ^ d : ℕ) : ℤ) - (N : ℤ) := by
          rcases hfinal with ⟨q, hq⟩
          refine ⟨-q, ?_⟩; push_cast; linarith
        exact Int.emod_eq_zero_of_dvd hneg
      exact_mod_cast hmodZ

theorem full_slots_pow_lower_uniform {d u sf K t : ℕ} (hd : 1 ≤ d)
    (hsf : 3 ^ (multiplicity (3 : ℕ) d + 1) - 1 ≤ sf) (ht : 1 ≤ t) (htK : t ≤ K)
    {c : ℝ} (_hc : 0 ≤ c)
    (hunit : ∀ M : ℕ, M % 3 ^ (multiplicity (3 : ℕ) d + 1) = u % 3 ^ (multiplicity (3 : ℕ) d + 1) →
      c ≤ localDensityUnitPow d u K t M)
    (N : ℕ) :
    c / (2 : ℝ) ^ sf ≤ localDensityMixedPow d u sf K t N := by
  set a := multiplicity (3 : ℕ) d
  set Mmod := 3 ^ (a + 1)
  have hMpos : 0 < Mmod := by positivity
  set r : ℕ := (N + Mmod - u % Mmod) % Mmod
  have hr_lt : r < Mmod := Nat.mod_lt _ hMpos
  have hr_le : r ≤ sf := by omega
  -- Define the `sf`-tuple box where the first `r` full slots are in `UnitD K`
  -- (`w^d ≡ 1 mod Mmod`) and the remaining `sf - r` slots are in `ZeroD K` (`w^d ≡ 0 mod Mmod`).
  have h3a_le_d : a + 1 ≤ d ∨ a = 0 := by
    by_cases ha : a = 0
    · exact Or.inr ha
    · left
      have h3a_dvd : 3 ^ a ∣ d := pow_multiplicity_dvd _ _
      have h3a_le : 3 ^ a ≤ d := Nat.le_of_dvd (by omega) h3a_dvd
      have ha_pow : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 3 ^ n := by
        intro n hn; induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n _ ih => rw [pow_succ]; omega
      exact (ha_pow a (by omega)).trans h3a_le
  have hzero_pow : ∀ w : ℕ, w % 3 = 0 → w ^ d % Mmod = 0 := by
    intro w hw
    have h3w : 3 ∣ w := Nat.dvd_of_mod_eq_zero hw
    have hd_ge : a + 1 ≤ d := by
      rcases h3a_le_d with h | h
      · exact h
      · rw [h]; omega
    have hdvd : 3 ^ (a + 1) ∣ w ^ d :=
      (pow_dvd_pow 3 hd_ge).trans (pow_dvd_pow_of_dvd h3w d)
    exact Nat.mod_eq_zero_of_dvd hdvd
  let ZeroD (L : ℕ) : Finset ℕ := (D L).filter (fun w => w % 3 = 0)
  have hcard_ZeroD : (ZeroD K).card = 2 ^ (K - 1) := by
    have hK1 : 1 ≤ K := ht.trans htK
    rcases K with _ | k
    · omega
    · have heq : ZeroD (k + 1) = (D k).image (fun w => 3 * w) := by
        ext v
        simp only [ZeroD, Finset.mem_filter, mem_D_succ, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, hdiv⟩, hmod⟩; exact ⟨v / 3, hdiv, by omega⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨by omega, by simpa [Nat.mul_div_right _ (by norm_num : 0 < 3)] using hw⟩,
            by omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y h => by omega), card_D]
      simp
  let B : Fin sf → Finset ℕ := fun j => if j.val < r then UnitD K else ZeroD K
  have hB_sub : ∀ j, B j ⊆ D K := by
    intro j; dsimp [B]; split_ifs <;> exact Finset.filter_subset _ _
  have hB_card : (Fintype.piFinset B).card = (2 ^ (K - 1)) ^ sf := by
    rw [Fintype.card_piFinset]
    have hcB : ∀ j : Fin sf, (B j).card = 2 ^ (K - 1) := by
      intro j; dsimp [B]; split_ifs
      · exact card_UnitD (ht.trans htK)
      · exact hcard_ZeroD
    simp [hcB]

  have hw_mod : ∀ w ∈ Fintype.piFinset B, (∑ j : Fin sf, (w j) ^ d) % Mmod = r % Mmod := by
    intro w hw
    rw [Fintype.mem_piFinset] at hw
    have hterm : ∀ j : Fin sf, (w j) ^ d % Mmod = (if j.val < r then 1 else 0) % Mmod := by
      intro j
      have hj := hw j
      dsimp [B] at hj
      by_cases hlt : j.val < r
      · simp only [hlt, ↓reduceIte] at hj ⊢
        exact unit_pow_mod_three_pow hd (mem_UnitD.mp hj).2
      · simp only [hlt, ↓reduceIte] at hj ⊢
        rw [hzero_pow (w j) (Finset.mem_filter.mp hj).2, Nat.zero_mod]
    have hsum_mod : (∑ j : Fin sf, (w j) ^ d) ≡
        (∑ j : Fin sf, if j.val < r then 1 else 0) [MOD Mmod] := by
      have h1 : ((∑ j : Fin sf, (w j) ^ d : ℕ) : ℤ) ≡
          ((∑ j : Fin sf, (if j.val < r then 1 else 0) : ℕ) : ℤ) [ZMOD (Mmod : ℤ)] := by
        push_cast
        exact int_modEq_sum fun j _ => by exact_mod_cast hterm j
      exact_mod_cast h1
    have hsum_r : (∑ j : Fin sf, if j.val < r then 1 else 0) = r := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < r then 1 else 0) sf]
      have hsum : ∀ n m : ℕ, ∑ j ∈ Finset.range n, (if j < m then 1 else 0) = min n m := by
        intro n m; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega
      rw [hsum sf r]; omega
    rw [hsum_r] at hsum_mod
    exact hsum_mod

  set S_all := ((Fintype.piFinset fun _ : Fin u => UnitD K) ×ˢ
      (Fintype.piFinset fun _ : Fin sf => D K)).filter
    fun p => ((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin sf, (p.2 j) ^ d) % 3 ^ t = N % 3 ^ t
  have hcount_ge :
      ∑ w ∈ Fintype.piFinset B,
        ((Fintype.piFinset fun _ : Fin u => UnitD K).filter
          fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t =
            (N + Mmod * 3 ^ t * (∑ j : Fin sf, (w j) ^ d + 1) -
              ∑ j : Fin sf, (w j) ^ d) % 3 ^ t).card ≤
      S_all.card := by
    let emb (w : Fin sf → ℕ) : (Fin u → ℕ) ↪ (Fin u → ℕ) × (Fin sf → ℕ) :=
      ⟨fun v => (v, w), fun _ _ h => (Prod.mk.inj h).1⟩
    have hsub : (Fintype.piFinset B).biUnion (fun w =>
        ((Fintype.piFinset fun _ : Fin u => UnitD K).filter
          fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t =
            (N + Mmod * 3 ^ t * (∑ j : Fin sf, (w j) ^ d + 1) -
              ∑ j : Fin sf, (w j) ^ d) % 3 ^ t).map (emb w)) ⊆ S_all := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter] at hp
      rcases hp with ⟨w, hw, v, ⟨hv1, hv2⟩, rfl⟩
      change (v, w) ∈ S_all
      simp only [S_all, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hv1, Fintype.mem_piFinset.mpr fun j => hB_sub j (Fintype.mem_piFinset.mp hw j)⟩, ?_⟩
      set Sw := ∑ j : Fin sf, (w j) ^ d
      have hle : Sw ≤ N + Mmod * 3 ^ t * (Sw + 1) := by
        have h1 : 1 ≤ Mmod * 3 ^ t := Nat.mul_pos hMpos (by positivity)
        nlinarith
      have h1 : ((∑ i : Fin u, (v i) ^ d) + Sw) % 3 ^ t =
          ((N + Mmod * 3 ^ t * (Sw + 1) - Sw) + Sw) % 3 ^ t := by
        rw [Nat.add_mod, hv2, ← Nat.add_mod]
      rw [h1, Nat.sub_add_cancel hle, show N + Mmod * 3 ^ t * (Sw + 1) =
        N + (Mmod * (Sw + 1)) * 3 ^ t by ring, Nat.add_mul_mod_self_right]
    have hdisj : Set.PairwiseDisjoint (↑(Fintype.piFinset B) : Set (Fin sf → ℕ))
        (fun w => ((Fintype.piFinset fun _ : Fin u => UnitD K).filter
          fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t =
            (N + Mmod * 3 ^ t * (∑ j : Fin sf, (w j) ^ d + 1) -
              ∑ j : Fin sf, (w j) ^ d) % 3 ^ t).map (emb w)) := by
      intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨v₁, _, rfl⟩
      rcases hp2 with ⟨v₂, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
    calc
      ∑ w ∈ Fintype.piFinset B, _ =
          ((Fintype.piFinset B).biUnion _).card := by
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun w _ => (Finset.card_map _).symm
      _ ≤ S_all.card := Finset.card_le_card hsub

  have hterm_ge : ∀ w ∈ Fintype.piFinset B,
      c * (((UnitD K).card : ℝ) ^ u) / (3 : ℝ) ^ t ≤
      (((Fintype.piFinset fun _ : Fin u => UnitD K).filter
        fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t =
          (N + Mmod * 3 ^ t * (∑ j : Fin sf, (w j) ^ d + 1) -
            ∑ j : Fin sf, (w j) ^ d) % 3 ^ t).card : ℝ) := by
    intro w hw
    set Sw := ∑ j : Fin sf, (w j) ^ d
    set M := N + Mmod * 3 ^ t * (Sw + 1) - Sw
    have hle : Sw ≤ N + Mmod * 3 ^ t * (Sw + 1) := by
      have h1 : 1 ≤ Mmod * 3 ^ t := Nat.mul_pos hMpos (by positivity)
      nlinarith
    have hM_mod : M % Mmod = u % Mmod := by
      have hSw := hw_mod w hw
      have hMSw : M + Sw = N + Mmod * 3 ^ t * (Sw + 1) := Nat.sub_add_cancel hle
      have hsum : (M + Sw) % Mmod = N % Mmod := by
        rw [hMSw, show N + Mmod * 3 ^ t * (Sw + 1) = N + (3 ^ t * (Sw + 1)) * Mmod by ring,
          Nat.add_mul_mod_self_right]
      have hr_add : (r + u) % Mmod = N % Mmod := by
        have huM : u % Mmod ≤ N + Mmod := by have := Nat.mod_lt u hMpos; omega
        have h1 : (r + u % Mmod) % Mmod = N % Mmod := by
          dsimp [r]
          rw [Nat.mod_add_mod, Nat.sub_add_cancel huM, Nat.add_mod_right]
        calc (r + u) % Mmod = (r % Mmod + u % Mmod) % Mmod := Nat.add_mod r u Mmod
          _ = (r + u % Mmod) % Mmod := by rw [Nat.mod_eq_of_lt hr_lt]
          _ = N % Mmod := h1
      have hZ1 : ((M : ℤ) + (Sw : ℤ)) ≡ (N : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hsum
      have hZ2 : ((r : ℤ) + (u : ℤ)) ≡ (N : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hr_add
      have hZSw : (Sw : ℤ) ≡ (r : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hSw
      have hZ3 := ((hZ1.trans hZ2.symm).sub hZSw)
      have hZ4 : (M : ℤ) ≡ (u : ℤ) [ZMOD (Mmod : ℤ)] := by convert hZ3 using 1 <;> ring
      exact_mod_cast hZ4
    have hfl := hunit M hM_mod
    unfold localDensityUnitPow at hfl
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
    have hUpos : (0 : ℝ) < ((UnitD K).card : ℝ) ^ u := by
      rw [card_UnitD (ht.trans htK)]; positivity
    rw [div_le_iff₀ h3pos]
    have h1 := (le_div_iff₀ hUpos).mp hfl
    linarith
  have hsum_R : ((Fintype.piFinset B).card : ℝ) * (c * (((UnitD K).card : ℝ) ^ u) / (3 : ℝ) ^ t) ≤
      (S_all.card : ℝ) := by
    calc
      ((Fintype.piFinset B).card : ℝ) * (c * (((UnitD K).card : ℝ) ^ u) / (3 : ℝ) ^ t) =
          ∑ _w ∈ Fintype.piFinset B, (c * (((UnitD K).card : ℝ) ^ u) / (3 : ℝ) ^ t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Fintype.piFinset B, _ := Finset.sum_le_sum hterm_ge
      _ ≤ (S_all.card : ℝ) := by exact_mod_cast hcount_ge
  unfold localDensityMixedPow
  rw [hB_card] at hsum_R
  rw [card_D K]
  have hK1 : 1 ≤ K := ht.trans htK
  have hpow2 : (((2 ^ (K - 1)) ^ sf : ℕ) : ℝ) / (((2 ^ K : ℕ) : ℝ) ^ sf) = 1 / (2 : ℝ) ^ sf := by
    push_cast
    rw [← div_pow, one_div, ← inv_pow]
    congr 1
    have h2K : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hK1]
    rw [h2K]
    have hne : (2 : ℝ) ^ (K - 1) ≠ 0 := by positivity
    field_simp [hne]
  have hUpos : (0 : ℝ) < ((UnitD K).card : ℝ) ^ u := by rw [card_UnitD hK1]; positivity
  have hDpos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) ^ sf := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
  have h1 : c * (((2 ^ (K - 1)) ^ sf : ℕ) : ℝ) / (((2 ^ K : ℕ) : ℝ) ^ sf) ≤
      (3 : ℝ) ^ t * (S_all.card : ℝ) /
        ((((UnitD K).card : ℝ) ^ u) * (((2 ^ K : ℕ) : ℝ) ^ sf)) := by
    rw [div_le_div_iff₀ hDpos (mul_pos hUpos hDpos)]
    have hmul := mul_le_mul_of_nonneg_left hsum_R (mul_pos h3pos hDpos).le
    have hlhs : (3 : ℝ) ^ t * ((2 ^ K : ℕ) : ℝ) ^ sf *
        ((((2 ^ (K - 1)) ^ sf : ℕ) : ℝ) * (c * ((UnitD K).card : ℝ) ^ u / (3 : ℝ) ^ t)) =
        c * (((2 ^ (K - 1)) ^ sf : ℕ) : ℝ) *
          (((UnitD K).card : ℝ) ^ u * ((2 ^ K : ℕ) : ℝ) ^ sf) := by
      field_simp [h3pos.ne']
    linarith
  calc
    c / (2 : ℝ) ^ sf = c * (1 / (2 : ℝ) ^ sf) := by ring
    _ = c * ((((2 ^ (K - 1)) ^ sf : ℕ) : ℝ) / (((2 ^ K : ℕ) : ℝ) ^ sf)) := by rw [hpow2]
    _ = c * (((2 ^ (K - 1)) ^ sf : ℕ) : ℝ) / (((2 ^ K : ℕ) : ℝ) ^ sf) := by ring
    _ ≤ _ := h1

/-- Exact finite Fourier inversion for `localDensityMixedPow d u sf K t N` on `ℤ / 3^t ℤ`. -/
theorem localDensityMixedPow_eq_fourier (d u sf K t N : ℕ) (_hK : 1 ≤ K) :
    (localDensityMixedPow d u sf K t N : ℂ) =
      ∑ a ∈ Finset.range (3 ^ t),
        (charUnitPow d K t a) ^ u * (charFullPow d K t a) ^ sf *
          e (-(((a : ℤ) * (N : ℤ) : ℤ) : ℝ) / 3 ^ t) := by
  set U := UnitD K
  set F := D K
  set Pu := Fintype.piFinset fun _ : Fin u => U
  set Pf := Fintype.piFinset fun _ : Fin sf => F
  have hpow_gen : ∀ (S : Finset ℕ) (s : ℕ) (a : ℕ),
      ((∑ v ∈ S, e ((((a : ℤ) * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) / (S.card : ℂ)) ^ s =
      (∑ v ∈ Fintype.piFinset fun _ : Fin s => S,
        e ((((a : ℤ) * ∑ i : Fin s, ((v i : ℕ) : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) /
      ((S.card : ℂ) ^ s) := by
    intro S s a
    rw [div_pow]
    congr 1
    have hprod : (∑ v ∈ S, e ((((a : ℤ) * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t)) ^ s =
        ∏ _i : Fin s, ∑ v ∈ S, e ((((a : ℤ) * (v : ℤ) ^ d : ℤ) : ℝ) / 3 ^ t) := by simp
    rw [hprod, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have he_prod : ∀ (T : Finset (Fin s)) (g : Fin s → ℝ),
        ∏ i ∈ T, e (g i) = e (∑ i ∈ T, g i) := by
      intro T g; classical
      induction T using Finset.induction_on with
      | empty => simp [e_zero]
      | insert j T hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← e_add]
    rw [he_prod]
    congr 1
    rw [← Finset.sum_div, Finset.mul_sum]; push_cast; rfl
  have hterm : ∀ a ∈ Finset.range (3 ^ t),
      (charUnitPow d K t a) ^ u * (charFullPow d K t a) ^ sf *
        e (-(((a : ℤ) * (N : ℤ) : ℤ) : ℝ) / 3 ^ t) =
      (∑ p ∈ Pu ×ˢ Pf,
        e ((((a : ℤ) * (((∑ i : Fin u, ((p.1 i : ℕ) : ℤ) ^ d) +
          ∑ j : Fin sf, ((p.2 j : ℕ) : ℤ) ^ d) - (N : ℤ)) : ℤ) : ℝ) / 3 ^ t)) /
      ((U.card : ℂ) ^ u * (F.card : ℂ) ^ sf) := by
    intro a _
    unfold charUnitPow charFullPow
    rw [hpow_gen U u a, hpow_gen F sf a, div_mul_div_comm, div_mul_eq_mul_div,
      Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← e_add, ← e_add]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ p ∈ Pu ×ˢ Pf,
      (∑ a ∈ Finset.range (3 ^ t),
        e ((((a : ℤ) * (((∑ i : Fin u, ((p.1 i : ℕ) : ℤ) ^ d) +
          ∑ j : Fin sf, ((p.2 j : ℕ) : ℤ) ^ d) - (N : ℤ)) : ℤ) : ℝ) / 3 ^ t)) =
      if ((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin sf, (p.2 j) ^ d) % 3 ^ t = N % 3 ^ t then
        (3 : ℂ) ^ t
      else 0 := by
    intro p _
    rw [orthog_e_mod_three_pow]
    have hiff : (3 : ℤ) ^ t ∣ (((∑ i : Fin u, ((p.1 i : ℕ) : ℤ) ^ d) +
          ∑ j : Fin sf, ((p.2 j : ℕ) : ℤ) ^ d) - (N : ℤ)) ↔
        ((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin sf, (p.2 j) ^ d) % 3 ^ t = N % 3 ^ t := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have hS : (∑ i : Fin u, ((p.1 i : ℕ) : ℤ) ^ d) + ∑ j : Fin sf, ((p.2 j : ℕ) : ℤ) ^ d =
          (((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin sf, (p.2 j) ^ d : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hS]; constructor <;> intro h <;> exact_mod_cast h
    by_cases hd : (3 : ℤ) ^ t ∣ (((∑ i : Fin u, ((p.1 i : ℕ) : ℤ) ^ d) +
        ∑ j : Fin sf, ((p.2 j : ℕ) : ℤ) ^ d) - (N : ℤ))
    · simp only [hd, hiff.mp hd, ↓reduceIte]
    · have hnd : ¬ (((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin sf, (p.2 j) ^ d) % 3 ^ t =
          N % 3 ^ t) := fun h => hd (hiff.mpr h)
      simp only [hd, hnd, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold localDensityMixedPow
  push_cast; rfl

/-- Exact equality `localDensityUnitPow d u K t N = localDensityMixedPow d u 0 K t N`. -/
theorem localDensityUnitPow_eq_mixed_zero (d u K t N : ℕ) (_hK : 1 ≤ K) :
    localDensityUnitPow d u K t N = localDensityMixedPow d u 0 K t N := by
  have hC : (localDensityUnitPow d u K t N : ℂ) = (localDensityMixedPow d u 0 K t N : ℂ) := by
    unfold localDensityUnitPow localDensityMixedPow
    have hP0 : (Fintype.piFinset fun _ : Fin 0 => D K).card = 1 := by simp
    have hcard :
        (((Fintype.piFinset fun _ : Fin u => UnitD K) ×ˢ
          (Fintype.piFinset fun _ : Fin 0 => D K)).filter
          fun p => ((∑ i : Fin u, (p.1 i) ^ d) + ∑ j : Fin 0, (p.2 j) ^ d) % 3 ^ t =
            N % 3 ^ t).card =
        ((Fintype.piFinset fun _ : Fin u => UnitD K).filter
          fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t = N % 3 ^ t).card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero] at hp ⊢
        exact ⟨hp.1.1, hp.2⟩
      · intro p₁ _ p₂ _ h
        apply Prod.ext h
        ext i; exact Fin.elim0 i
      · intro v hv
        simp only [Finset.mem_filter] at hv
        refine ⟨(v, Fin.elim0), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        exact ⟨⟨Fintype.mem_piFinset.mp hv.1, fun i => Fin.elim0 i⟩, hv.2⟩
    rw [hcard, pow_zero, mul_one]
  exact Complex.ofReal_injective hC

/-- Exact `K`-independence of `localDensityMixedPow d u sf K t N` for all `1 ≤ t ≤ K`. -/
theorem localDensityMixedPow_eq_self {d u sf K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (N : ℕ) :
    localDensityMixedPow d u sf K t N = localDensityMixedPow d u sf t t N := by
  apply Complex.ofReal_injective
  rw [localDensityMixedPow_eq_fourier d u sf K t N (ht.trans htK),
    localDensityMixedPow_eq_fourier d u sf t t N ht]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [charUnitPow_eq_self ht htK, charFullPow_eq_self htK]

/-- Exact `K`-independence of `localDensityUnitPow d u K t N` for all `1 ≤ t ≤ K`. -/
theorem localDensityUnitPow_eq_self {d u K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (N : ℕ) :
    localDensityUnitPow d u K t N = localDensityUnitPow d u t t N := by
  rw [localDensityUnitPow_eq_mixed_zero d u K t N (ht.trans htK),
    localDensityUnitPow_eq_mixed_zero d u t t N ht]
  exact localDensityMixedPow_eq_self ht htK N

private lemma charUnitPow_scale (d K t m : ℕ) (b : ℤ) :
    charUnitPow d K (t + m) ((3 : ℤ) ^ m * b) = charUnitPow d K t b := by
  unfold charUnitPow
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_add]; push_cast; field_simp [h3m]

private lemma charFullPow_scale (d K t m : ℕ) (b : ℤ) :
    charFullPow d K (t + m) ((3 : ℤ) ^ m * b) = charFullPow d K t b := by
  unfold charFullPow
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_add]; push_cast; field_simp [h3m]

/-- Shell-by-shell primitive tail bound for `localDensityMixedPow` from any unit shell bound. -/
theorem mixed_pow_density_diff_le_tail {d u sf : ℕ} {A r : ℝ}
    (hshell : ∀ K s : ℕ, 1 ≤ s → s ≤ K →
      ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b),
        ‖charUnitPow d K s b‖ ^ u ≤ A * r ^ s)
    {K t₀ t : ℕ} (ht₀ : 1 ≤ t₀) (ht₀t : t₀ ≤ t) (htK : t ≤ K) (N : ℕ) :
    |localDensityMixedPow d u sf K t N - localDensityMixedPow d u sf K t₀ N| ≤
      ∑ s ∈ Finset.Ioc t₀ t, A * r ^ s := by
  have hK1 : 1 ≤ K := ht₀.trans (ht₀t.trans htK)
  set S_t := Finset.range (3 ^ t)
  set S_coarse := S_t.filter fun a => 3 ^ (t - t₀) ∣ a
  set S_fine := S_t.filter fun a => ¬ 3 ^ (t - t₀) ∣ a
  have hcoarse_eq :
      ∑ a ∈ S_coarse, (charUnitPow d K t a) ^ u * (charFullPow d K t a) ^ sf *
          e (-(((a : ℤ) * (N : ℤ) : ℤ) : ℝ) / 3 ^ t) =
        (localDensityMixedPow d u sf K t₀ N : ℂ) := by
    rw [localDensityMixedPow_eq_fourier d u sf K t₀ N hK1]
    symm
    apply Finset.sum_bij (fun b _ => 3 ^ (t - t₀) * b)
    · intro b hb
      simp only [S_coarse, S_t, Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨?_, dvd_mul_right _ _⟩
      have h3t : 3 ^ t = 3 ^ (t - t₀) * 3 ^ t₀ := by rw [← pow_add, Nat.sub_add_cancel ht₀t]
      rw [h3t]; exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
    · intro b₁ _ b₂ _ h
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (t - t₀)) h
    · intro a ha
      simp only [S_coarse, S_t, Finset.mem_filter, Finset.mem_range] at ha
      rcases ha.2 with ⟨b, rfl⟩
      refine ⟨b, Finset.mem_range.mpr ?_, rfl⟩
      have h3t : 3 ^ t = 3 ^ (t - t₀) * 3 ^ t₀ := by rw [← pow_add, Nat.sub_add_cancel ht₀t]
      rw [h3t] at ha; exact Nat.lt_of_mul_lt_mul_left ha.1
    · intro b _
      have hcast : ((3 ^ (t - t₀) * b : ℕ) : ℤ) = (3 : ℤ) ^ (t - t₀) * (b : ℤ) := by
        push_cast; rfl
      have h1 := charUnitPow_scale d K t₀ (t - t₀) b
      have h2 := charFullPow_scale d K t₀ (t - t₀) b
      rw [Nat.add_comm, Nat.sub_add_cancel ht₀t] at h1 h2
      rw [hcast, h1, h2]
      congr 2
      have h3 : (3 : ℝ) ^ t = (3 : ℝ) ^ (t - t₀) * (3 : ℝ) ^ t₀ := by
        rw [← pow_add, Nat.sub_add_cancel ht₀t]
      have hne : (3 : ℝ) ^ (t - t₀) ≠ 0 := by positivity
      push_cast; rw [h3]; field_simp [hne]
  have hdiff_C :
      ((localDensityMixedPow d u sf K t N - localDensityMixedPow d u sf K t₀ N : ℝ) : ℂ) =
      ∑ a ∈ S_fine, (charUnitPow d K t a) ^ u * (charFullPow d K t a) ^ sf *
        e (-(((a : ℤ) * (N : ℤ) : ℤ) : ℝ) / 3 ^ t) := by
    rw [Complex.ofReal_sub, localDensityMixedPow_eq_fourier d u sf K t N hK1, ← hcoarse_eq]
    have hpart := Finset.sum_filter_add_sum_filter_not S_t (fun a => 3 ^ (t - t₀) ∣ a)
      (fun a => (charUnitPow d K t a) ^ u * (charFullPow d K t a) ^ sf *
        e (-(((a : ℤ) * (N : ℤ) : ℤ) : ℝ) / 3 ^ t))
    exact (eq_sub_of_add_eq' hpart).symm
  have habs_le : |localDensityMixedPow d u sf K t N - localDensityMixedPow d u sf K t₀ N| ≤
      ∑ a ∈ S_fine, ‖charUnitPow d K t a‖ ^ u := by
    have hnorm := congrArg norm hdiff_C
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, norm_mul, norm_e, mul_one, norm_pow, norm_pow]
    have hf1 : ‖charFullPow d K t a‖ ^ sf ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (charFullPow_norm_le_one d K t a)
    calc
      ‖charUnitPow d K t a‖ ^ u * ‖charFullPow d K t a‖ ^ sf ≤ ‖charUnitPow d K t a‖ ^ u * 1 :=
        mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = ‖charUnitPow d K t a‖ ^ u := mul_one _

  have hfine_sum : ∑ a ∈ S_fine, ‖charUnitPow d K t a‖ ^ u =
      ∑ s ∈ Finset.Ioc t₀ t,
        ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b), ‖charUnitPow d K s b‖ ^ u := by
    let shell (s : ℕ) : Finset ℕ :=
      ((Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b)).image (fun b => 3 ^ (t - s) * b)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioc t₀ t) : Set ℕ) shell := by
      intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.mem_coe, Finset.mem_Ioc] at hs₁ hs₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [shell, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at ha1 ha2
      rcases ha1 with ⟨b₁, ⟨_, hb1⟩, rfl⟩
      rcases ha2 with ⟨b₂, ⟨_, hb2⟩, heq⟩
      have hval := congrArg (multiplicity (3 : ℕ)) heq
      have hb1_ne : b₁ ≠ 0 := fun h => hb1 (h ▸ dvd_zero 3)
      have hb2_ne : b₂ ≠ 0 := fun h => hb2 (h ▸ dvd_zero 3)
      have hv1 : multiplicity (3 : ℕ) (3 ^ (t - s₁) * b₁) = t - s₁ := by
        rw [Nat.multiplicity_mul (by positivity) hb1_ne, Nat.multiplicity_prime_pow,
          multiplicity_eq_zero_of_not_dvd hb1, add_zero]
      have hv2 : multiplicity (3 : ℕ) (3 ^ (t - s₂) * b₂) = t - s₂ := by
        rw [Nat.multiplicity_mul (by positivity) hb2_ne, Nat.multiplicity_prime_pow,
          multiplicity_eq_zero_of_not_dvd hb2, add_zero]
      rw [hv1, hv2] at hval; omega
    have hunion : S_fine = (Finset.Ioc t₀ t).biUnion shell := by
      ext a
      simp only [S_fine, S_t, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_Ioc, shell, Finset.mem_image]
      constructor
      · rintro ⟨ha_lt, ha_ndvd⟩
        have ha_ne : a ≠ 0 := fun h => ha_ndvd (h ▸ dvd_zero _)
        set m := multiplicity (3 : ℕ) a
        have hm_lt : m < t - t₀ := by
          by_contra hge
          apply ha_ndvd
          exact (pow_dvd_pow 3 (by omega : t - t₀ ≤ m)).trans (pow_multiplicity_dvd _ _)
        set s := t - m
        have hs_mem : t₀ < s ∧ s ≤ t := by omega
        obtain ⟨b, hb⟩ := (pow_multiplicity_dvd (3 : ℕ) a)
        have hb3 : ¬ 3 ∣ b := by
          intro ⟨k, hk⟩
          have hdvd : 3 ^ (m + 1) ∣ a := ⟨k, by rw [hb, hk, pow_succ]; ring⟩
          have := (multiplicity_dvd_iff_le (p := 3) ha_ne).mp hdvd
          omega
        refine ⟨s, hs_mem, b, ⟨?_, hb3⟩, ?_⟩
        · have h3t : 3 ^ t = 3 ^ m * 3 ^ s := by rw [← pow_add]; congr 1; omega
          rw [h3t, hb] at ha_lt
          exact Nat.lt_of_mul_lt_mul_left ha_lt
        · rw [show t - s = m by omega]; exact hb.symm
      · rintro ⟨s, ⟨hs1, hs2⟩, b, ⟨hb_lt, hb3⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have h3t : 3 ^ t = 3 ^ (t - s) * 3 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs2]
          rw [h3t]; exact Nat.mul_lt_mul_of_pos_left hb_lt (by positivity)
        · intro hdvd
          have hb_ne : b ≠ 0 := fun h => hb3 (h ▸ dvd_zero 3)
          have hval := (multiplicity_dvd_iff_le (p := 3)
            (by positivity : 3 ^ (t - s) * b ≠ 0)).mp hdvd
          rw [Nat.multiplicity_mul (by positivity) hb_ne, Nat.multiplicity_prime_pow,
            multiplicity_eq_zero_of_not_dvd hb3, add_zero] at hval
          omega
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs2 : s ≤ t := (Finset.mem_Ioc.mp hs).2
    dsimp [shell]
    rw [Finset.sum_image (fun b₁ _ b₂ _ h =>
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (t - s)) h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcast : ((3 ^ (t - s) * b : ℕ) : ℤ) = (3 : ℤ) ^ (t - s) * (b : ℤ) := by
      push_cast; rfl
    have hsc := charUnitPow_scale d K s (t - s) b
    rw [Nat.add_comm, Nat.sub_add_cancel hs2] at hsc
    rw [hcast, hsc]
  rw [hfine_sum] at habs_le
  refine habs_le.trans (Finset.sum_le_sum fun s hs => ?_)
  have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
  have hsK : s ≤ K := ((Finset.mem_Ioc.mp hs).2).trans htK
  exact hshell K s hs1 hsK

theorem cantor_unit_pow_shell_L4 {d q : ℕ} (hd : 2 ≤ d) (hq : 6 ≤ q) :
    let a := multiplicity (3 : ℕ) d
    let r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (q - 4)
    let A : ℝ := (3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (q - 4)
    r ≤ 729 / 800 ∧
      ∀ K s : ℕ, a + 1 ≤ s → s ≤ K →
        ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b),
          ‖charUnitPow d K s b‖ ^ q ≤ A * r ^ s := by
  dsimp only
  set a := multiplicity (3 : ℕ) d
  set r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (q - 4)
  set A : ℝ := (3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (q - 4)
  have hr_le : r ≤ 729 / 800 := by
    have hpow : (9 / 10 : ℝ) ^ (q - 4) ≤ (9 / 10 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      r = (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (q - 4) := rfl
      _ ≤ (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 729 / 800 := by norm_num
  refine ⟨hr_le, fun K s hs hsK => ?_⟩
  have hs1 : 1 ≤ s := by omega
  have hterm : ∀ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b),
      ‖charUnitPow d K s b‖ ^ q ≤
        (unitWeylConst d * (9 / 10 : ℝ) ^ s) ^ (q - 4) * ‖charUnitPow d K s b‖ ^ 4 := by
    intro b hb
    have hb3 : ¬ (3 : ℤ) ∣ (b : ℤ) := fun h =>
      (Finset.mem_filter.mp hb).2 (by exact_mod_cast h)
    have hch := charUnitPow_bound_uniform hd hs1 hsK hb3
    have hsplit : ‖charUnitPow d K s b‖ ^ q =
        ‖charUnitPow d K s b‖ ^ (q - 4) * ‖charUnitPow d K s b‖ ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hch (q - 4)) (by positivity)
  have hmom := cantor_unit_pow_moment_le (by omega : 1 ≤ d) 2 hs hsK
  have hmom' : ∑ b ∈ Finset.range (3 ^ s), ‖charUnitPow d K s b‖ ^ 4 ≤
      (3 : ℝ) ^ (a + 1) * (9 / 8 : ℝ) ^ s := by
    have h98 : (1 + 2 / (4 : ℝ) ^ 2 : ℝ) = 9 / 8 := by norm_num
    rw [show 2 * 2 = 4 by norm_num, h98] at hmom
    have hpow_le : (9 / 8 : ℝ) ^ (s - a - 1) ≤ (9 / 8 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hmom.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  calc
    ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b), ‖charUnitPow d K s b‖ ^ q ≤
        (unitWeylConst d * (9 / 10 : ℝ) ^ s) ^ (q - 4) *
          ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b), ‖charUnitPow d K s b‖ ^ 4 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (unitWeylConst d * (9 / 10 : ℝ) ^ s) ^ (q - 4) *
          ∑ b ∈ Finset.range (3 ^ s), ‖charUnitPow d K s b‖ ^ 4 := by
      have hCpos := unitWeylConst_pos d
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    _ ≤ (unitWeylConst d * (9 / 10 : ℝ) ^ s) ^ (q - 4) *
          ((3 : ℝ) ^ (a + 1) * (9 / 8 : ℝ) ^ s) := by
      have hCpos := unitWeylConst_pos d
      exact mul_le_mul_of_nonneg_left hmom' (by positivity)
    _ = A * r ^ s := by
      dsimp [A, r]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm s (q - 4), pow_mul]; ring

theorem cantor_unit_pow_shell_all {d q : ℕ} (hd : 2 ≤ d) (hq : 6 ≤ q) :
    let a := multiplicity (3 : ℕ) d
    let r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (q - 4)
    let A : ℝ := max ((3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (q - 4))
      ((3 : ℝ) ^ a / r ^ a)
    r ≤ 729 / 800 ∧ 0 < r ∧ 0 ≤ A ∧
      ∀ K s : ℕ, 1 ≤ s → s ≤ K →
        ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b),
          ‖charUnitPow d K s b‖ ^ q ≤ A * r ^ s := by
  dsimp only
  set a := multiplicity (3 : ℕ) d
  set r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (q - 4)
  set A0 : ℝ := (3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (q - 4)
  set A : ℝ := max A0 ((3 : ℝ) ^ a / r ^ a)
  obtain ⟨hr_le, hshell_hi⟩ := cantor_unit_pow_shell_L4 hd hq
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have hA0_nn : 0 ≤ A0 := by
    have := unitWeylConst_pos d; dsimp [A0]; positivity
  refine ⟨hr_le, hr_pos, le_trans hA0_nn (le_max_left _ _), fun K s hs1 hsK => ?_⟩
  by_cases hsa : a + 1 ≤ s
  · exact (hshell_hi K s hsa hsK).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- Small `s ≤ a`: trivial `≤ 3^s ≤ 3^a ≤ ((3^a / r^a) * r^s)` since `r^a ≤ r^s`!
    have htriv : ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b),
        ‖charUnitPow d K s b‖ ^ q ≤ (3 : ℝ) ^ s := by
      calc
        ∑ b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b), ‖charUnitPow d K s b‖ ^ q ≤
            ∑ _b ∈ (Finset.range (3 ^ s)).filter (fun b => ¬ 3 ∣ b), (1 : ℝ) :=
          Finset.sum_le_sum fun b _ =>
            pow_le_one₀ (norm_nonneg _) (charUnitPow_norm_le_one d K s b)
        _ ≤ ∑ _b ∈ Finset.range (3 ^ s), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by norm_num
        _ = (3 : ℝ) ^ s := by simp
    have h3s : (3 : ℝ) ^ s ≤ (3 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have hrs : r ^ a ≤ r ^ s := pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
    have h1 : (3 : ℝ) ^ a ≤ ((3 : ℝ) ^ a / r ^ a) * r ^ s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hrs (by positivity)
    exact (htriv.trans (h3s.trans h1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma geom_Ioc_sum_le {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t₀ t : ℕ) :
    ∑ s ∈ Finset.Ioc t₀ t, A * r ^ s ≤ A * r ^ (t₀ + 1) / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  by_cases hle : t₀ ≤ t
  · rw [← Finset.mul_sum]
    have hbij : ∑ s ∈ Finset.Ioc t₀ t, r ^ s =
        r ^ (t₀ + 1) * ∑ j ∈ Finset.range (t - t₀), r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun s _ => s - (t₀ + 1))
      · intro s hs; simp only [Finset.mem_Ioc, Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Ioc] at hs₁ hs₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨t₀ + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        simp only [Finset.mem_Ioc] at hs
        rw [← pow_add, show t₀ + 1 + (s - (t₀ + 1)) = s by omega]
    rw [hbij, geom_sum_eq (ne_of_lt hr1)]
    have hnum : 1 - r ^ (t - t₀) ≤ 1 := by linarith [pow_nonneg hr0 (t - t₀)]
    have heq : (r ^ (t - t₀) - 1) / (r - 1) = (1 - r ^ (t - t₀)) / (1 - r) := by
      field_simp [h1mr.ne', (ne_of_lt (sub_neg.mpr hr1))]; ring
    rw [heq]
    have hstep :
        r ^ (t₀ + 1) * ((1 - r ^ (t - t₀)) / (1 - r)) ≤ r ^ (t₀ + 1) / (1 - r) := by
      calc
        r ^ (t₀ + 1) * ((1 - r ^ (t - t₀)) / (1 - r)) ≤ r ^ (t₀ + 1) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum h1mr.le) (by positivity)
        _ = r ^ (t₀ + 1) / (1 - r) := by ring
    calc
      A * (r ^ (t₀ + 1) * ((1 - r ^ (t - t₀)) / (1 - r))) ≤ A * (r ^ (t₀ + 1) / (1 - r)) :=
        mul_le_mul_of_nonneg_left hstep hA
      _ = A * r ^ (t₀ + 1) / (1 - r) := by ring
  · have hempty : Finset.Ioc t₀ t = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]; positivity

theorem cantor_unit_pow_local_factor_uniform_8 {d u : ℕ} (hd : 2 ≤ d) (hu : 8 ≤ u) :
    (∃ c : ℝ, 0 < c ∧ ∀ K t : ℕ, 1 ≤ t → t ≤ K → ∀ N : ℕ,
      N % 3 ^ (multiplicity (3 : ℕ) d + 1) = u % 3 ^ (multiplicity (3 : ℕ) d + 1) →
      c ≤ localDensityUnitPow d u K t N) ∧
    (∀ sf : ℕ, 3 ^ (multiplicity (3 : ℕ) d + 1) - 1 ≤ sf →
      ∃ c : ℝ, 0 < c ∧ ∀ K t : ℕ, 1 ≤ t → t ≤ K → ∀ N : ℕ,
        c ≤ localDensityMixedPow d u sf K t N) := by
  set a := multiplicity (3 : ℕ) d
  set Mmod := 3 ^ (a + 1)
  have hMpos : 0 < Mmod := by positivity
  set q := u - 2
  have hq6 : 6 ≤ q := by omega
  have hu_eq : q + 2 = u := by omega
  obtain ⟨hr_le, hr_pos, hA_nn, hshell⟩ := cantor_unit_pow_shell_all hd hq6
  set r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (q - 4)
  set A : ℝ := max ((3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (q - 4)) ((3 : ℝ) ^ a / r ^ a)
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have h1mr : 0 < 1 - r := by linarith

  have htend0 : Filter.Tendsto (fun t : ℕ => A * r ^ (t + 1) / (1 - r)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa using (h1.const_mul A).div_const (1 - r)
  rw [Metric.tendsto_atTop] at htend0
  obtain ⟨T₀, hT₀⟩ := htend0 (1 / 2) (by norm_num)
  set t₀ := max (a + 1) T₀
  have ht₀_a : a + 1 ≤ t₀ := le_max_left _ _
  have ht₀_1 : 1 ≤ t₀ := by omega
  have htail_half : A * r ^ (t₀ + 1) / (1 - r) ≤ 1 / 2 := by
    have h := hT₀ t₀ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le

  have hsum_avg : ∑ M ∈ Finset.range (3 ^ t₀), localDensityUnitPow d q t₀ t₀ M = (3 : ℝ) ^ t₀ := by
    unfold localDensityUnitPow
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have hcard_sum :
        ∑ M ∈ Finset.range (3 ^ t₀),
          ((Fintype.piFinset fun _ : Fin q => UnitD t₀).filter
            fun v => (∑ i : Fin q, (v i) ^ d) % 3 ^ t₀ = M % 3 ^ t₀).card =
        (UnitD t₀).card ^ q := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun v : Fin q → ℕ => (∑ i : Fin q, (v i) ^ d) % 3 ^ t₀)
        (s := Fintype.piFinset fun _ : Fin q => UnitD t₀)
        (t := Finset.range (3 ^ t₀))
        (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
      rw [Fintype.card_piFinset] at hpart
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun M hM => ?_
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hM)]
    have hcast : (∑ M ∈ Finset.range (3 ^ t₀),
          (((Fintype.piFinset fun _ : Fin q => UnitD t₀).filter
            fun v => (∑ i : Fin q, (v i) ^ d) % 3 ^ t₀ = M % 3 ^ t₀).card : ℝ)) =
        (((UnitD t₀).card : ℝ) ^ q) := by exact_mod_cast hcard_sum
    rw [hcast]
    have hne : ((UnitD t₀).card : ℝ) ^ q ≠ 0 := by rw [card_UnitD ht₀_1]; positivity
    exact mul_div_cancel_right₀ _ hne
  obtain ⟨M₀, hM₀_mem, hM₀_ge1⟩ :
      ∃ M₀ ∈ Finset.range (3 ^ t₀), 1 ≤ localDensityUnitPow d q t₀ t₀ M₀ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ M ∈ Finset.range (3 ^ t₀), localDensityUnitPow d q t₀ t₀ M < (3 : ℝ) ^ t₀ := by
      calc
        ∑ M ∈ Finset.range (3 ^ t₀), localDensityUnitPow d q t₀ t₀ M <
            ∑ _M ∈ Finset.range (3 ^ t₀), (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by positivity)) hall
        _ = (3 : ℝ) ^ t₀ := by simp
    linarith

  have hM₀_mod : M₀ % Mmod = q % Mmod := by
    have hpos : 0 < localDensityUnitPow d q t₀ t₀ M₀ := by linarith
    unfold localDensityUnitPow at hpos
    have hcard_pos : 0 < ((Fintype.piFinset fun _ : Fin q => UnitD t₀).filter
        fun v => (∑ i : Fin q, (v i) ^ d) % 3 ^ t₀ = M₀ % 3 ^ t₀).card := by
      by_contra h0
      have hzero : ((Fintype.piFinset fun _ : Fin q => UnitD t₀).filter
          fun v => (∑ i : Fin q, (v i) ^ d) % 3 ^ t₀ = M₀ % 3 ^ t₀).card = 0 := by omega
      rw [hzero] at hpos; simp at hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hv
    have hdvd : Mmod ∣ 3 ^ t₀ := pow_dvd_pow 3 ht₀_a
    have h1 : (∑ i : Fin q, (v i) ^ d) % Mmod = M₀ % Mmod := by
      rw [← Nat.mod_mod_of_dvd _ hdvd, hv.2, Nat.mod_mod_of_dvd _ hdvd]
    have h2 : (∑ i : Fin q, (v i) ^ d) % Mmod = q % Mmod := by
      have hZ : ((∑ i : Fin q, (v i) ^ d : ℕ) : ℤ) ≡ (q : ℤ) [ZMOD (Mmod : ℤ)] := by
        have hsum := int_modEq_sum (s := Finset.univ)
          fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) =>
          (by exact_mod_cast unit_pow_mod_three_pow (by omega : 1 ≤ d) (mem_UnitD.mp (hv.1 i)).2 :
            ((v i ^ d : ℕ) : ℤ) ≡ 1 [ZMOD (Mmod : ℤ)])
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum
      exact_mod_cast hZ
    omega

  have hq_half : ∀ t M : ℕ, t₀ ≤ t → M % 3 ^ t₀ = M₀ % 3 ^ t₀ →
      (1 / 2 : ℝ) ≤ localDensityUnitPow d q t t M := by
    intro t M ht₀t hMM₀
    have htail := (mixed_pow_density_diff_le_tail (d := d) (u := q) (sf := 0) hshell
      ht₀_1 ht₀t le_rfl M).trans (geom_Ioc_sum_le hA_nn hr_pos.le hr_lt1 t₀ t)
    rw [← localDensityUnitPow_eq_mixed_zero d q t t M (by omega),
      ← localDensityUnitPow_eq_mixed_zero d q t t₀ M (by omega),
      localDensityUnitPow_eq_self ht₀_1 ht₀t M] at htail
    have hmod_eq : localDensityUnitPow d q t₀ t₀ M = localDensityUnitPow d q t₀ t₀ M₀ := by
      unfold localDensityUnitPow; simp only [hMM₀]
    rw [hmod_eq, abs_le] at htail
    linarith

  set c_hi : ℝ := (1 / 2 : ℝ) / ((2 ^ (t₀ - 1) : ℝ) ^ 2)
  set c_lo : ℝ := 3 / ((2 ^ (t₀ - 1) : ℝ) ^ u)
  set c_u : ℝ := min c_hi c_lo
  have hcu_pos : 0 < c_u := lt_min (by positivity) (by positivity)
  have hunit_all : ∀ K t : ℕ, 1 ≤ t → t ≤ K → ∀ N : ℕ, N % Mmod = u % Mmod →
      c_u ≤ localDensityUnitPow d u K t N := by
    intro K t ht hKt N hN
    rw [localDensityUnitPow_eq_self ht hKt N]
    by_cases ht_ge : t₀ ≤ t
    · -- High `t ≥ t₀`: fix `(v₁, v₂) ∈ (UnitD t₀)^2` solving `v₁^d + v₂^d ≡ N - M₀ (mod 3^t₀)`

      set R₀ : ℕ := N + Mmod * 3 ^ t₀ - M₀ % 3 ^ t₀
      have hR₀_le : M₀ % 3 ^ t₀ ≤ N + Mmod * 3 ^ t₀ := by
        have hlt := Nat.mod_lt M₀ (by positivity : 0 < 3 ^ t₀)
        have h1 : 3 ^ t₀ ≤ Mmod * 3 ^ t₀ := Nat.le_mul_of_pos_left _ hMpos
        omega
      have hR₀_mod : R₀ % Mmod = 2 % Mmod := by
        have hdvd : Mmod ∣ 3 ^ t₀ := pow_dvd_pow 3 ht₀_a
        have hM₀' : (M₀ % 3 ^ t₀) % Mmod = q % Mmod := by
          rw [Nat.mod_mod_of_dvd M₀ hdvd, hM₀_mod]
        have hRadd : (R₀ + M₀ % 3 ^ t₀) % Mmod = N % Mmod := by
          rw [Nat.sub_add_cancel hR₀_le, show N + Mmod * 3 ^ t₀ = N + 3 ^ t₀ * Mmod by ring,
            Nat.add_mul_mod_self_right]
        have hZ1 : ((R₀ : ℤ) + ((M₀ % 3 ^ t₀ : ℕ) : ℤ)) ≡ (N : ℤ) [ZMOD (Mmod : ℤ)] := by
          exact_mod_cast hRadd
        have hZ2 : (N : ℤ) ≡ (u : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hN
        have hZ3 : ((M₀ % 3 ^ t₀ : ℕ) : ℤ) ≡ (q : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hM₀'
        have hZ4 := (hZ1.trans hZ2).sub hZ3
        have hZ5 : (R₀ : ℤ) ≡ (2 : ℤ) [ZMOD (Mmod : ℤ)] := by
          have huZ : (u : ℤ) = (q : ℤ) + 2 := by exact_mod_cast hu_eq.symm
          convert hZ4 using 1 <;> linarith
        exact_mod_cast hZ5
      obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
        hensel_unit_pow_two_surj (by omega : 1 ≤ d) t₀ ht₀_1 R₀ hR₀_mod

      let Ext (v : ℕ) : Finset ℕ := (D (t - t₀)).image (fun z => v + 3 ^ t₀ * z)
      have hExt_sub : ∀ v ∈ UnitD t₀, Ext v ⊆ UnitD t := by
        intro v hv x hx
        simp only [Ext, Finset.mem_image] at hx
        rcases hx with ⟨z, hz, rfl⟩
        rw [show t = t₀ + (t - t₀) by omega, mem_UnitD_add ht₀_1]
        have hlt := lt_of_mem_UnitD hv
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        exact ⟨hv, hz⟩
      have hExt_card : ∀ v : ℕ, (Ext v).card = 2 ^ (t - t₀) := fun v => by
        dsimp [Ext]
        rw [Finset.card_image_of_injective _ (fun x y h => by
          have : 3 ^ t₀ * x = 3 ^ t₀ * y := by omega
          exact Nat.eq_of_mul_eq_mul_left (by positivity) this), card_D]

      set Uu := Fintype.piFinset fun _ : Fin u => UnitD t
      set Sol_u := Uu.filter fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t = N % 3 ^ t
      let combine : (Fin q → ℕ) × (ℕ × ℕ) → (Fin u → ℕ) := fun x i =>
        if hi : i.val < q then x.1 ⟨i.val, hi⟩
        else if i.val = q then x.2.1 else x.2.2
      have hcomb_inj : Function.Injective combine := by
        intro x₁ x₂ h
        apply Prod.ext
        · ext j
          have := congrFun h ⟨j.val, by omega⟩
          simpa [combine, j.isLt] using this
        · apply Prod.ext
          · have := congrFun h ⟨q, by omega⟩
            simpa [combine] using this
          · have := congrFun h ⟨q + 1, by omega⟩
            have hne1 : ¬ (q + 1 < q) := by omega
            have hne2 : q + 1 ≠ q := by omega
            simpa [combine, hne1, hne2] using this
      have hcomb_sum : ∀ (x : Fin q → ℕ) (w₁ w₂ : ℕ),
          ∑ i : Fin u, (combine (x, (w₁, w₂)) i) ^ d =
            (∑ j : Fin q, (x j) ^ d) + w₁ ^ d + w₂ ^ d := by
        intro x w₁ w₂
        rw [sum_fin_eq_add_two hu_eq]
        have h0 : ∑ j : Fin q, (combine (x, (w₁, w₂)) ⟨j.val, by omega⟩) ^ d =
            ∑ j : Fin q, (x j) ^ d := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [combine, j.isLt]
        have h1 : combine (x, (w₁, w₂)) ⟨q, by omega⟩ = w₁ := by simp [combine]
        have h2 : combine (x, (w₁, w₂)) ⟨q + 1, by omega⟩ = w₂ := by
          have hne1 : ¬ (q + 1 < q) := by omega
          simp [combine, hne1]
        rw [h0, h1, h2]
      have hcount_ge :
          ∑ p ∈ Ext v₁ ×ˢ Ext v₂,
            ((Fintype.piFinset fun _ : Fin q => UnitD t).filter
              fun x => (∑ j : Fin q, (x j) ^ d) % 3 ^ t =
                (N + 3 ^ t * (p.1 ^ d + p.2 ^ d + 1) - (p.1 ^ d + p.2 ^ d)) % 3 ^ t).card ≤
          Sol_u.card := by
        let combEmb (p : ℕ × ℕ) : (Fin q → ℕ) ↪ (Fin u → ℕ) :=
          ⟨fun x => combine (x, p), fun x₁ x₂ h => congrArg Prod.fst (hcomb_inj h)⟩
        let fiber (p : ℕ × ℕ) : Finset (Fin u → ℕ) :=
          ((Fintype.piFinset fun _ : Fin q => UnitD t).filter
            fun x => (∑ j : Fin q, (x j) ^ d) % 3 ^ t =
              (N + 3 ^ t * (p.1 ^ d + p.2 ^ d + 1) - (p.1 ^ d + p.2 ^ d)) % 3 ^ t).map
            (combEmb p)
        have hsub : (Ext v₁ ×ˢ Ext v₂).biUnion fiber ⊆ Sol_u := by
          intro v hv
          simp only [Finset.mem_biUnion, fiber, Finset.mem_map, Finset.mem_filter] at hv
          rcases hv with ⟨⟨w₁, w₂⟩, hw, x, ⟨hx1, hx2⟩, rfl⟩
          simp only [Finset.mem_product] at hw
          change combine (x, (w₁, w₂)) ∈ Sol_u
          simp only [Sol_u, Uu, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i => ?_, ?_⟩
          · dsimp [combine]; split_ifs with h1 h2
            · exact Fintype.mem_piFinset.mp hx1 ⟨i.val, h1⟩
            · exact hExt_sub v₁ hv₁ hw.1
            · exact hExt_sub v₂ hv₂ hw.2
          · rw [hcomb_sum]
            set S := w₁ ^ d + w₂ ^ d
            have hle : S ≤ N + 3 ^ t * (S + 1) := by
              have h3 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by norm_num)
              nlinarith
            have h1 : ((∑ j : Fin q, (x j) ^ d) + S) % 3 ^ t =
                ((N + 3 ^ t * (S + 1) - S) + S) % 3 ^ t := by
              rw [Nat.add_mod, hx2, ← Nat.add_mod]
            rw [add_assoc, h1, Nat.sub_add_cancel hle,
              show N + 3 ^ t * (S + 1) = N + (S + 1) * 3 ^ t by ring,
              Nat.add_mul_mod_self_right]
        have hdisj : Set.PairwiseDisjoint (↑(Ext v₁ ×ˢ Ext v₂) : Set (ℕ × ℕ)) fiber := by
          intro p₁ _ p₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [fiber, Finset.mem_map] at hv1 hv2
          rcases hv1 with ⟨x₁, _, rfl⟩
          rcases hv2 with ⟨x₂, _, heq⟩
          exact hne (congrArg Prod.snd (hcomb_inj heq)).symm
        calc
          ∑ p ∈ Ext v₁ ×ˢ Ext v₂, _ = ((Ext v₁ ×ˢ Ext v₂).biUnion fiber).card := by
            rw [Finset.card_biUnion hdisj]
            refine Finset.sum_congr rfl fun p _ => (Finset.card_map _).symm
          _ ≤ Sol_u.card := Finset.card_le_card hsub

      have hterm_ge : ∀ p ∈ Ext v₁ ×ˢ Ext v₂,
          (1 / 2 : ℝ) * (((UnitD t).card : ℝ) ^ q) / (3 : ℝ) ^ t ≤
          (((Fintype.piFinset fun _ : Fin q => UnitD t).filter
            fun x => (∑ j : Fin q, (x j) ^ d) % 3 ^ t =
              (N + 3 ^ t * (p.1 ^ d + p.2 ^ d + 1) - (p.1 ^ d + p.2 ^ d)) % 3 ^ t).card : ℝ) := by
        intro p hp
        simp only [Finset.mem_product, Ext, Finset.mem_image] at hp
        rcases hp.1 with ⟨z₁, _, hz1⟩
        rcases hp.2 with ⟨z₂, _, hz2⟩
        set S := p.1 ^ d + p.2 ^ d
        set M := N + 3 ^ t * (S + 1) - S
        have hle : S ≤ N + 3 ^ t * (S + 1) := by
          have h3 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by norm_num)
          nlinarith
        have hS_mod : S % 3 ^ t₀ = R₀ % 3 ^ t₀ := by
          have hp1 : p.1 % 3 ^ t₀ = v₁ := by
            rw [← hz1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_mem_UnitD hv₁)]
          have hp2 : p.2 % 3 ^ t₀ = v₂ := by
            rw [← hz2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_mem_UnitD hv₂)]
          have h1 : p.1 ^ d % 3 ^ t₀ = v₁ ^ d % 3 ^ t₀ := by
            rw [Nat.pow_mod p.1, hp1]
          have h2 : p.2 ^ d % 3 ^ t₀ = v₂ ^ d % 3 ^ t₀ := by
            rw [Nat.pow_mod p.2, hp2]
          dsimp [S]
          rw [Nat.add_mod, h1, h2, ← Nat.add_mod, hv12]
        have hMM₀ : M % 3 ^ t₀ = M₀ % 3 ^ t₀ := by
          have hdvd : 3 ^ t₀ ∣ 3 ^ t := pow_dvd_pow 3 ht_ge
          rcases hdvd with ⟨k, hk⟩
          have hMS : (M + S) % 3 ^ t₀ = N % 3 ^ t₀ := by
            rw [Nat.sub_add_cancel hle, hk,
              show N + 3 ^ t₀ * k * (S + 1) = N + (k * (S + 1)) * 3 ^ t₀ by ring,
              Nat.add_mul_mod_self_right]
          have hR₀S : (R₀ + M₀ % 3 ^ t₀) % 3 ^ t₀ = N % 3 ^ t₀ := by
            rw [Nat.sub_add_cancel hR₀_le, Nat.add_mul_mod_self_right]
          have hZ1 : ((M : ℤ) + (S : ℤ)) ≡ (N : ℤ) [ZMOD (3 : ℤ) ^ t₀] := by exact_mod_cast hMS
          have hZ2 : ((R₀ : ℤ) + ((M₀ % 3 ^ t₀ : ℕ) : ℤ)) ≡ (N : ℤ) [ZMOD (3 : ℤ) ^ t₀] := by
            exact_mod_cast hR₀S
          have hZ3 : (S : ℤ) ≡ (R₀ : ℤ) [ZMOD (3 : ℤ) ^ t₀] := by exact_mod_cast hS_mod
          have hZ4 := (hZ1.trans hZ2.symm).sub hZ3
          have hZ5 : (M : ℤ) ≡ ((M₀ % 3 ^ t₀ : ℕ) : ℤ) [ZMOD (3 : ℤ) ^ t₀] := by
            convert hZ4 using 1 <;> ring
          have hM5 : M % 3 ^ t₀ = (M₀ % 3 ^ t₀) % 3 ^ t₀ := by exact_mod_cast hZ5
          rwa [Nat.mod_mod] at hM5
        have hhalf := hq_half t M ht_ge hMM₀
        unfold localDensityUnitPow at hhalf
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
        have hUpos : (0 : ℝ) < ((UnitD t).card : ℝ) ^ q := by rw [card_UnitD ht]; positivity
        rw [div_le_iff₀ h3pos]
        have h1 := (le_div_iff₀ hUpos).mp hhalf
        linarith
      have hsum_R :
          (((Ext v₁ ×ˢ Ext v₂).card : ℝ) *
            ((1 / 2 : ℝ) * (((UnitD t).card : ℝ) ^ q) / (3 : ℝ) ^ t)) ≤
          (Sol_u.card : ℝ) := by
        calc
          _ = ∑ _p ∈ Ext v₁ ×ˢ Ext v₂,
                ((1 / 2 : ℝ) * (((UnitD t).card : ℝ) ^ q) / (3 : ℝ) ^ t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ Ext v₁ ×ˢ Ext v₂, _ := Finset.sum_le_sum hterm_ge
          _ ≤ (Sol_u.card : ℝ) := by exact_mod_cast hcount_ge
      have hprod_card : (Ext v₁ ×ˢ Ext v₂).card = (2 ^ (t - t₀)) ^ 2 := by
        rw [Finset.card_product, hExt_card, hExt_card, sq]
      rw [hprod_card] at hsum_R
      have hhi_le : c_hi ≤ localDensityUnitPow d u t t N := by
        unfold localDensityUnitPow
        have hU_eq : ((UnitD t).card : ℝ) ^ u =
            ((UnitD t).card : ℝ) ^ q * ((UnitD t).card : ℝ) ^ 2 := by
          rw [← pow_add, hu_eq]
        rw [hU_eq]
        have hcard_t : ((UnitD t).card : ℝ) = (2 : ℝ) ^ (t - 1) := by
          rw [card_UnitD ht]; push_cast; rfl
        have hratio : (((2 ^ (t - t₀)) ^ 2 : ℕ) : ℝ) / (((UnitD t).card : ℝ) ^ 2) =
            1 / ((2 ^ (t₀ - 1) : ℝ) ^ 2) := by
          rw [hcard_t]; push_cast
          rw [← div_pow, one_div, ← inv_pow]
          congr 1
          have hpow : (2 : ℝ) ^ (t - 1) = (2 : ℝ) ^ (t - t₀) * (2 : ℝ) ^ (t₀ - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hne : (2 : ℝ) ^ (t - t₀) ≠ 0 := by positivity
          field_simp [hne]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
        have hUq : (0 : ℝ) < ((UnitD t).card : ℝ) ^ q := by rw [hcard_t]; positivity
        have hU2 : (0 : ℝ) < ((UnitD t).card : ℝ) ^ 2 := by rw [hcard_t]; positivity
        have hstep : (1 / 2 : ℝ) * (((2 ^ (t - t₀)) ^ 2 : ℕ) : ℝ) / (((UnitD t).card : ℝ) ^ 2) ≤
            (3 : ℝ) ^ t * (Sol_u.card : ℝ) /
              (((UnitD t).card : ℝ) ^ q * ((UnitD t).card : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hU2 (mul_pos hUq hU2)]
          have hmul := mul_le_mul_of_nonneg_left hsum_R (mul_pos h3pos hU2).le
          have hlhs : (3 : ℝ) ^ t * ((UnitD t).card : ℝ) ^ 2 *
              ((((2 ^ (t - t₀)) ^ 2 : ℕ) : ℝ) *
                ((1 / 2 : ℝ) * ((UnitD t).card : ℝ) ^ q / (3 : ℝ) ^ t)) =
              (1 / 2 : ℝ) * (((2 ^ (t - t₀)) ^ 2 : ℕ) : ℝ) *
                (((UnitD t).card : ℝ) ^ q * ((UnitD t).card : ℝ) ^ 2) := by
            field_simp [h3pos.ne']
          linarith
        calc
          c_hi = (1 / 2 : ℝ) * (1 / ((2 ^ (t₀ - 1) : ℝ) ^ 2)) := by dsimp [c_hi]; ring
          _ = (1 / 2 : ℝ) * ((((2 ^ (t - t₀)) ^ 2 : ℕ) : ℝ) / (((UnitD t).card : ℝ) ^ 2)) := by
            rw [hratio]
          _ = (1 / 2 : ℝ) * (((2 ^ (t - t₀)) ^ 2 : ℕ) : ℝ) / (((UnitD t).card : ℝ) ^ 2) := by ring
          _ ≤ _ := hstep
      exact (min_le_left _ _).trans hhi_le
    · -- Low `1 ≤ t < t₀`: at least 1 solution via `q` ones + `hensel_unit_pow_two_surj`!
      have ht_lt : t < t₀ := by omega
      set R : ℕ := N + Mmod * 3 ^ t * (q + 1) - q
      have hq_le : q ≤ N + Mmod * 3 ^ t * (q + 1) := by
        have h1 : 1 ≤ Mmod * 3 ^ t := Nat.mul_pos hMpos (by positivity)
        nlinarith
      have hR_mod : R % Mmod = 2 % Mmod := by
        have hRq : (R + q) % Mmod = N % Mmod := by
          rw [Nat.sub_add_cancel hq_le,
            show N + Mmod * 3 ^ t * (q + 1) = N + (3 ^ t * (q + 1)) * Mmod by ring,
            Nat.add_mul_mod_self_right]
        have hZ1 : ((R : ℤ) + (q : ℤ)) ≡ (N : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hRq
        have hZ2 : (N : ℤ) ≡ (u : ℤ) [ZMOD (Mmod : ℤ)] := by exact_mod_cast hN
        have hZ3 := (hZ1.trans hZ2).sub_right (q : ℤ)
        have hZ4 : (R : ℤ) ≡ (2 : ℤ) [ZMOD (Mmod : ℤ)] := by
          have huZ : (u : ℤ) = (q : ℤ) + 2 := by exact_mod_cast hu_eq.symm
          convert hZ3 using 1 <;> linarith
        exact_mod_cast hZ4
      obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := hensel_unit_pow_two_surj (by omega : 1 ≤ d) t ht R hR_mod
      let sol : Fin u → ℕ := fun i =>
        if i.val < q then 1 else if i.val = q then v₁ else v₂
      have hsol_mem : sol ∈ (Fintype.piFinset fun _ : Fin u => UnitD t).filter
          fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t = N % 3 ^ t := by
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, ?_⟩
        · dsimp [sol]; split_ifs
          · exact one_mem_UnitD ht
          · exact hv₁
          · exact hv₂
        · have hsum : ∑ i : Fin u, (sol i) ^ d = q + v₁ ^ d + v₂ ^ d := by
            rw [sum_fin_eq_add_two hu_eq]
            have h0 : ∑ j : Fin q, (sol ⟨j.val, by omega⟩) ^ d = q := by
              have : ∀ j : Fin q, (sol ⟨j.val, by omega⟩) ^ d = 1 := fun j => by
                simp [sol, j.isLt]
              simp [this]
            have h1 : sol ⟨q, by omega⟩ = v₁ := by simp [sol]
            have h2 : sol ⟨q + 1, by omega⟩ = v₂ := by
              have hne1 : ¬ (q + 1 < q) := by omega
              simp [sol, hne1]
            rw [h0, h1, h2]
          rw [hsum, add_assoc]
          have h1 : (q + (v₁ ^ d + v₂ ^ d)) % 3 ^ t = (q + R) % 3 ^ t := by
            rw [Nat.add_mod, hv12, ← Nat.add_mod]
          rw [h1, show q + R = N + (Mmod * (q + 1)) * 3 ^ t by
            have := Nat.sub_add_cancel hq_le; linarith, Nat.add_mul_mod_self_right]
      have h1sol : (1 : ℝ) ≤
          (((Fintype.piFinset fun _ : Fin u => UnitD t).filter
            fun v => (∑ i : Fin u, (v i) ^ d) % 3 ^ t = N % 3 ^ t).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨sol, hsol_mem⟩
      have hcard_le : ((UnitD t).card : ℝ) ≤ (2 : ℝ) ^ (t₀ - 1) := by
        rw [card_UnitD ht]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ t := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
          _ ≤ (3 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
      have hlo_le : c_lo ≤ localDensityUnitPow d u t t N := by
        unfold localDensityUnitPow
        have hUpos : (0 : ℝ) < ((UnitD t).card : ℝ) := by rw [card_UnitD ht]; positivity
        calc
          c_lo = 3 / ((2 ^ (t₀ - 1) : ℝ) ^ u) := rfl
          _ ≤ (3 : ℝ) ^ t * 1 / (((UnitD t).card : ℝ) ^ u) := by
            rw [mul_one]
            exact div_le_div₀ (by positivity) h3ge (by positivity)
              (pow_le_pow_left₀ hUpos.le hcard_le u)
          _ ≤ _ := by gcongr
      exact (min_le_right _ _).trans hlo_le
  refine ⟨⟨c_u, hcu_pos, hunit_all⟩, fun sf hsf => ⟨c_u / (2 : ℝ) ^ sf, by positivity, ?_⟩⟩
  intro K t ht hKt N
  exact full_slots_pow_lower_uniform (by omega : 1 ≤ d) hsf ht hKt hcu_pos.le
    (hunit_all K t ht hKt) N
where
  hMpos_of {n : ℕ} (h : 0 < n) : 1 ≤ n := h

theorem limitingDensityMixedPow_uniform_8 {d u sf : ℕ} (hd : 2 ≤ d) (hu : 8 ≤ u)
    (hsf : 3 ^ (multiplicity (3 : ℕ) d + 1) - 1 ≤ sf) :
    let a := multiplicity (3 : ℕ) d
    let r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (u - 4)
    let A : ℝ := max ((3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (u - 4))
      ((3 : ℝ) ^ a / r ^ a)
    r ≤ 729 / 800 ∧
      (∀ N : ℕ, Filter.Tendsto (fun t => localDensityMixedPow d u sf t t N) Filter.atTop
        (nhds (limitingDensityMixedPow d u sf N))) ∧
      (∀ K t N : ℕ, 1 ≤ t → t ≤ K →
        |localDensityMixedPow d u sf K t N - limitingDensityMixedPow d u sf N| ≤
          A * r ^ (t + 1) / (1 - r)) ∧
      (∀ t N₁ N₂ : ℕ, 1 ≤ t → N₁ % 3 ^ t = N₂ % 3 ^ t →
        |limitingDensityMixedPow d u sf N₁ - limitingDensityMixedPow d u sf N₂| ≤
          2 * A * r ^ (t + 1) / (1 - r)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ limitingDensityMixedPow d u sf N) := by
  dsimp only
  set a := multiplicity (3 : ℕ) d
  set r : ℝ := (9 / 8 : ℝ) * (9 / 10 : ℝ) ^ (u - 4)
  set A : ℝ := max ((3 : ℝ) ^ (a + 1) * (unitWeylConst d) ^ (u - 4)) ((3 : ℝ) ^ a / r ^ a)
  obtain ⟨hr_le, hr_pos, hA_nn, hshell⟩ := cantor_unit_pow_shell_all hd (by omega : 6 ≤ u)
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have h1mr : 0 < 1 - r := by linarith

  have hcauchy : ∀ t₁ t₂ N : ℕ, 1 ≤ t₁ → t₁ ≤ t₂ →
      |localDensityMixedPow d u sf t₂ t₂ N - localDensityMixedPow d u sf t₁ t₁ N| ≤
        A * r ^ (t₁ + 1) / (1 - r) := by
    intro t₁ t₂ N ht₁ h12
    have htail := (mixed_pow_density_diff_le_tail (d := d) (u := u) (sf := sf) hshell
      ht₁ h12 le_rfl N).trans (geom_Ioc_sum_le hA_nn hr_pos.le hr_lt1 t₁ t₂)
    rwa [localDensityMixedPow_eq_self ht₁ h12 N] at htail

  have htend : ∀ N : ℕ, Filter.Tendsto (fun t => localDensityMixedPow d u sf t t N) Filter.atTop
      (nhds (limitingDensityMixedPow d u sf N)) := by
    intro N
    have hCS : CauchySeq (fun t => localDensityMixedPow d u sf t t N) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have h0 : Filter.Tendsto (fun t : ℕ => A * r ^ (t + 1) / (1 - r)) Filter.atTop (nhds 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).comp
          (Filter.tendsto_add_atTop_nat 1)
        simpa using (h1.const_mul A).div_const (1 - r)
      rw [Metric.tendsto_atTop] at h0
      obtain ⟨M, hM⟩ := h0 ε hε
      refine ⟨max 1 M, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [abs_sub_comm]
        have hbd := hcauchy m n N (by omega) hmn
        have hMm := hM m (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMm
        exact hbd.trans_lt hMm
      · have hbd := hcauchy n m N (by omega) hnm
        have hMn := hM n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMn
        exact hbd.trans_lt hMn
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCS
    have hlim_eq : limitingDensityMixedPow d u sf N = L := hL.limUnder_eq
    rwa [hlim_eq]

  have hphys : ∀ K t N : ℕ, 1 ≤ t → t ≤ K →
      |localDensityMixedPow d u sf K t N - limitingDensityMixedPow d u sf N| ≤
        A * r ^ (t + 1) / (1 - r) := by
    intro K t N ht htK
    rw [localDensityMixedPow_eq_self ht htK N]
    have hlim_abs : Filter.Tendsto
        (fun t₂ => |localDensityMixedPow d u sf t₂ t₂ N - localDensityMixedPow d u sf t t N|)
        Filter.atTop
        (nhds |limitingDensityMixedPow d u sf N - localDensityMixedPow d u sf t t N|) :=
      ((htend N).sub tendsto_const_nhds).abs
    have hev : ∀ᶠ t₂ in Filter.atTop,
        |localDensityMixedPow d u sf t₂ t₂ N - localDensityMixedPow d u sf t t N| ≤
          A * r ^ (t + 1) / (1 - r) := by
      filter_upwards [Filter.eventually_ge_atTop t] with t₂ ht₂
      exact hcauchy t t₂ N ht ht₂
    have hle := le_of_tendsto hlim_abs hev
    rwa [abs_sub_comm] at hle

  have hcont : ∀ t N₁ N₂ : ℕ, 1 ≤ t → N₁ % 3 ^ t = N₂ % 3 ^ t →
      |limitingDensityMixedPow d u sf N₁ - limitingDensityMixedPow d u sf N₂| ≤
        2 * A * r ^ (t + 1) / (1 - r) := by
    intro t N₁ N₂ ht hmod
    have h1 := hphys t t N₁ ht le_rfl
    have h2 := hphys t t N₂ ht le_rfl
    have heq : localDensityMixedPow d u sf t t N₁ = localDensityMixedPow d u sf t t N₂ := by
      unfold localDensityMixedPow; simp only [hmod]
    have h1' : |limitingDensityMixedPow d u sf N₁ - localDensityMixedPow d u sf t t N₁| ≤
        A * r ^ (t + 1) / (1 - r) := by rwa [abs_sub_comm]
    have h2' : |localDensityMixedPow d u sf t t N₁ - limitingDensityMixedPow d u sf N₂| ≤
        A * r ^ (t + 1) / (1 - r) := by rw [heq]; exact h2
    have htri := abs_sub_le (limitingDensityMixedPow d u sf N₁)
      (localDensityMixedPow d u sf t t N₁) (limitingDensityMixedPow d u sf N₂)
    calc
      |limitingDensityMixedPow d u sf N₁ - limitingDensityMixedPow d u sf N₂| ≤
          A * r ^ (t + 1) / (1 - r) + A * r ^ (t + 1) / (1 - r) := by linarith
      _ = 2 * A * r ^ (t + 1) / (1 - r) := by ring

  obtain ⟨c, hc, hfloor⟩ := (cantor_unit_pow_local_factor_uniform_8 hd hu).2 sf hsf
  have hpos : ∀ N : ℕ, c ≤ limitingDensityMixedPow d u sf N := by
    intro N
    have hev : ∀ᶠ t in Filter.atTop, c ≤ localDensityMixedPow d u sf t t N := by
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      exact hfloor t t ht le_rfl N
    exact ge_of_tendsto (htend N) hev
  exact ⟨hr_le, htend, hphys, hcont, c, hc, hpos⟩

theorem free_strings {d s : ℕ} (hd : 2 ≤ d)
    (hs : 3 ^ (multiplicity (3 : ℕ) d + 1) - 1 ≤ s) : UniformLowerBound d s := by
  obtain ⟨c, hc, hf⟩ := (cantor_unit_pow_local_factor_uniform_8 hd (u := 8) le_rfl).2 s hs
  refine ⟨c / 2 ^ 8, by positivity, ?_⟩
  intro n N hn
  let count (S : Finset ℕ) := (((Fintype.piFinset fun _ : Fin 8 => S) ×ˢ
      (Fintype.piFinset fun _ : Fin s => D n)).filter
    fun p => ((∑ i : Fin 8, (p.1 i) ^ d) + ∑ j : Fin s, (p.2 j) ^ d) % 3 ^ n =
      N % 3 ^ n).card
  have hsub : count (UnitD n) ≤ count (D n) := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    exact ⟨⟨fun i => (mem_UnitD.mp (hp.1.1 i)).1, hp.1.2⟩, hp.2⟩
  have he : ((D n).card : ℝ) = 2 * ((UnitD n).card : ℝ) := by
    rw [card_D, card_UnitD hn]
    push_cast
    rw [← pow_succ' (2 : ℝ) (n - 1), Nat.sub_add_cancel hn]
  have hu : 0 < ((UnitD n).card : ℝ) := by rw [card_UnitD hn]; positivity
  have hh := hf n n hn le_rfl N
  change c ≤ 3 ^ n * (count (UnitD n) : ℝ) /
    (((UnitD n).card : ℝ) ^ 8 * ((D n).card : ℝ) ^ s) at hh
  change _ ≤ (count (D n) : ℝ) / (((D n).card : ℝ) ^ 8 * ((D n).card : ℝ) ^ s)
  rw [he] at hh ⊢
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity))
  field_simp at hh ⊢
  linarith

theorem mixed_limit {d u s : ℕ} (hd : 2 ≤ d) (hu : 8 ≤ u)
    (hs : 3 ^ (multiplicity (3 : ℕ) d + 1) - 1 ≤ s) : MixedLimit d u s := by
  obtain ⟨c, hc, hf⟩ := (cantor_unit_pow_local_factor_uniform_8 hd hu).2 s hs
  obtain ⟨hr, _, herror, hcont, b, hb, hlim⟩ := limitingDensityMixedPow_uniform_8 hd hu hs
  have hpos := unitWeylConst_pos d
  refine ⟨_, _, min c b, ?_, by positivity, hr, lt_min hc hb,
    fun n N hn => (min_le_left _ _).trans (hf n n hn le_rfl N),
    fun N => (min_le_right _ _).trans (hlim N),
    fun n N hn => herror n n N hn le_rfl, hcont⟩
  positivity

theorem result : Claim := by
  constructor
  · intro d hd h
    apply free_strings hd
    rw [multiplicity_eq_zero_of_not_dvd h]
    decide
  · exact fun _ _ hd hs => ⟨free_strings hd hs, fun _ hu => mixed_limit hd hu hs⟩

#print axioms result

end TernaryPowers
