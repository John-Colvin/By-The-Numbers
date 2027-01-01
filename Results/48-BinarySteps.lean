/-
Day 8 of Mathsmass 🎄

Today, progress on Problem 17 from Ben Green’s 100 Open Problems.

Imagine a row of n dials, each marked 0, 1 and 2.

Start from any setting. Choose one or more dials and turn each of them one click forward (0 → 1 → 2 → 0). Now turn the same dials one more click.

For example, turning the first and last dials gives

012 → 110 → 211

What fraction of the 3ⁿ possible settings can you mark without marking all three settings in any such sequence?

Bhangale, Khot, Liu and Minzer proved that for sufficiently large n, this fraction is at most

C/(log log log n)ᵃ

for some positive constants C and a.

We prove that for every n ≥ 1, it is at most

1/nᶜ

where c = 2⁻²⁵ = 1/33,554,432.

The exponent is tiny, but the denominator has gone from a power of log log log n to a power of n itself.

Green suggests that the fraction might even be exponentially small in n. That remains open.

Problem 17
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11

Previous bound
https://arxiv.org/pdf/2411.15133#page=5

---

A setting is a vector in (ℤ/3ℤ)ⁿ. Each permissible step is a
nonzero vector d with entries in {0,1}. A set A avoids the required
triples if no x, x+d and x+2d all belong to A for such a d.

Ben Green, 100 Open Problems, Problem 17, first question (December
2025 version), credits Vsevolod Lev for bringing it to his attention.
For the iterated logarithm bound see A. Bhangale, S. Khot, Y. P. Liu
and D. Minzer, arXiv:2411.15133, Theorem 3 and §8.1.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

@[expose] public section

namespace BinarySteps

/-- No three settings in the set arise from two successive applications
of the same nonzero binary step. -/
def IsLevFree {n : ℕ} (A : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x d : Fin n → ZMod 3, (∀ i, d i = 0 ∨ d i = 1) → d ≠ 0 →
    x ∈ A → x + d ∈ A → x + 2 • d ∈ A → False

/-- An inverse polynomial bound for the density of sets avoiding
three-term progressions with a binary common difference. -/
def Claim : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Fin n → ZMod 3), IsLevFree A →
    (A.card : ℝ) / (3 : ℝ) ^ n ≤ (n : ℝ) ^ (-(1 : ℝ) / 33554432)

end BinarySteps

/-! ## Proofs -/

/-!
The proof has two main estimates.

* `Inverse.global_inverse` converts a correlation of size ε into an averaged
  squared conditional expectation of size at least ε^36864 after a product
  of one-coordinate phase changes. The loss is 16 in the two-copy bound,
  8 in the entropy argument, 96 in the spectral estimate and 3 in passing
  to phases. The exponents multiply.
* `Increment.density_of_inverse` uses this estimate to average on copies
  of smaller ternary cubes. The copies preserve the permitted steps.
  Maximizing density weighted by a power of the dimension gives the
  stated bound in every positive dimension.
-/

namespace BinarySteps

open Finset

set_option autoImplicit false

private lemma two_nsmul_eq_neg_zmod3 (x : ZMod 3) : 2 • x = -x := by
  fin_cases x <;> decide

private lemma add_two_nsmul_eq_sub_pi {n : ℕ} (x d : Fin n → ZMod 3) :
    x + 2 • d = x - d := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, two_nsmul_eq_neg_zmod3, sub_eq_add_neg]

/-- The six-atom Lev law `(x, d) ↦ (x, x + d, x - d)` for `x ∈ ZMod 3`, `d ∈ {0, 1}`. -/
def levAtom (p : Fin 3 × Fin 2) : ZMod 3 × ZMod 3 × ZMod 3 :=
  let x : ZMod 3 := (p.1 : ZMod 3)
  let d : ZMod 3 := (p.2 : ZMod 3)
  (x, x + d, x - d)

/-- Extract the `i`-th coordinate (`i : Fin 3`) of a triple in `(ZMod 3)^3`. -/
def tripleCoord (t : ZMod 3 × ZMod 3 × ZMod 3) (i : Fin 3) : ZMod 3 :=
  match i with
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

/-- Permute the three coordinates of a triple in `(ZMod 3)^3`. -/
def permTriple (π : Equiv.Perm (Fin 3)) (t : ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 :=
  (tripleCoord t (π 0), tripleCoord t (π 1), tripleCoord t (π 2))

/-- Cyclic permutation sending `(X, Y, Z) ↦ (Y, Z, X)`. -/
def cyc123 : Equiv.Perm (Fin 3) :=
  { toFun := fun i => i + 1
    invFun := fun i => i - 1
    left_inv := by decide
    right_inv := by decide }

/-- Coordinate-permuted six-atom Lev law. -/
def levAtomPerm (π : Equiv.Perm (Fin 3)) (p : Fin 3 × Fin 2) :
    ZMod 3 × ZMod 3 × ZMod 3 :=
  permTriple π (levAtom p)

/-- All six atoms of `levAtom` are distinct. -/
theorem levAtom_injective : Function.Injective levAtom := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp only [levAtom] at hpq <;>
    first | rfl | (exfalso; revert hpq; decide)

private lemma permTriple_injective (π : Equiv.Perm (Fin 3)) :
    Function.Injective (permTriple π) := by
  intro s t hst
  have h0 : tripleCoord s (π 0) = tripleCoord t (π 0) := congrArg Prod.fst hst
  have h1 : tripleCoord s (π 1) = tripleCoord t (π 1) := congrArg (fun u => u.2.1) hst
  have h2 : tripleCoord s (π 2) = tripleCoord t (π 2) := congrArg (fun u => u.2.2) hst
  have hcoord : ∀ i : Fin 3, tripleCoord s i = tripleCoord t i := by
    intro i
    have hi : π (π.symm i) = i := π.apply_symm_apply i
    have hj : tripleCoord s (π (π.symm i)) = tripleCoord t (π (π.symm i)) := by
      generalize π.symm i = k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    simpa [hi] using hj
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  rcases s with ⟨s0, s1, s2⟩
  rcases t with ⟨t0, t1, t2⟩
  simp only [tripleCoord] at h0 h1 h2
  simp [h0, h1, h2]

/-- All six atoms of every permuted Lev law are distinct. -/
theorem levAtomPerm_injective (π : Equiv.Perm (Fin 3)) :
    Function.Injective (levAtomPerm π) :=
  (permTriple_injective π).comp levAtom_injective

private lemma tripleCoord_permTriple (π : Equiv.Perm (Fin 3))
    (t : ZMod 3 × ZMod 3 × ZMod 3) (i : Fin 3) :
    tripleCoord (permTriple π t) i = tripleCoord t (π i) := by
  fin_cases i <;> rfl

/-- Every coordinate marginal of `levAtom` has exact fiber size `2` (uniform `1/3`). -/
theorem levAtom_marginal_card (i : Fin 3) (a : ZMod 3) :
    (Finset.univ.filter (fun p : Fin 3 × Fin 2 => tripleCoord (levAtom p) i = a)).card = 2 := by
  fin_cases i <;> fin_cases a <;> decide

/-- Every coordinate marginal of every permutation of `levAtom` has exact fiber size `2`. -/
theorem levAtomPerm_marginal_card (π : Equiv.Perm (Fin 3)) (i : Fin 3) (a : ZMod 3) :
    (Finset.univ.filter (fun p : Fin 3 × Fin 2 =>
      tripleCoord (levAtomPerm π p) i = a)).card = 2 := by
  simp_rw [levAtomPerm, tripleCoord_permTriple]
  exact levAtom_marginal_card (π i) a

/-- Complex indicator function of a finite set. -/
noncomputable def indC {α : Type*} [DecidableEq α] (A : Finset α) (x : α) : ℂ :=
  if x ∈ A then 1 else 0

/-- Three-row expectation under the product measure `(levAtomPerm π)^{⊗ n}`. -/
noncomputable def levExp {n : ℕ} (π : Equiv.Perm (Fin 3))
    (f g h : (Fin n → ZMod 3) → ℂ) : ℂ :=
  ((6 : ℝ) ^ (-(n : ℤ)) : ℝ) *
    ∑ ω : Fin n → Fin 3 × Fin 2,
      f (fun i => (levAtomPerm π (ω i)).1) *
      g (fun i => (levAtomPerm π (ω i)).2.1) *
      h (fun i => (levAtomPerm π (ω i)).2.2)

/-- Uniform expectation on `S → ZMod 3`. -/
noncomputable def unifExp {S : Type*} [Fintype S] [DecidableEq S] (f : (S → ZMod 3) → ℂ) : ℂ :=
  ((3 : ℝ) ^ (-(Fintype.card S : ℤ)) : ℝ) * ∑ u : S → ZMod 3, f u

private lemma card_lev_fiber {n : ℕ} (π : Equiv.Perm (Fin 3)) (k : Fin 3)
    (x : Fin n → ZMod 3) :
    (Finset.univ.filter (fun ω : Fin n → Fin 3 × Fin 2 =>
      (fun i => tripleCoord (levAtomPerm π (ω i)) k) = x)).card = 2 ^ n := by
  have heq :
      Finset.univ.filter (fun ω : Fin n → Fin 3 × Fin 2 =>
        (fun i => tripleCoord (levAtomPerm π (ω i)) k) = x) =
      Fintype.piFinset (fun i : Fin n =>
        Finset.univ.filter (fun p : Fin 3 × Fin 2 => tripleCoord (levAtomPerm π p) k = x i)) := by
    ext ω
    simp [Fintype.mem_piFinset, funext_iff]
  rw [heq, Fintype.card_piFinset]
  simp [levAtomPerm_marginal_card]

private lemma levExp_coord_marginal {n : ℕ} (π : Equiv.Perm (Fin 3)) (k : Fin 3)
    (f : (Fin n → ZMod 3) → ℂ) :
    ((6 : ℝ) ^ (-(n : ℤ)) : ℝ) *
      ∑ ω : Fin n → Fin 3 × Fin 2, f (fun i => tripleCoord (levAtomPerm π (ω i)) k) =
    unifExp f := by
  have hgroup :
      ∑ ω : Fin n → Fin 3 × Fin 2, f (fun i => tripleCoord (levAtomPerm π (ω i)) k) =
      ∑ x : Fin n → ZMod 3,
        ((Finset.univ.filter (fun ω : Fin n → Fin 3 × Fin 2 =>
          (fun i => tripleCoord (levAtomPerm π (ω i)) k) = x)).card : ℂ) * f x := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : Fin n → Fin 3 × Fin 2 => (fun i => tripleCoord (levAtomPerm π (ω i)) k))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcongr :
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Fin 3 × Fin 2 =>
          (fun i => tripleCoord (levAtomPerm π (ω i)) k) = x),
          f (fun i => tripleCoord (levAtomPerm π (ω i)) k) =
        ∑ _ω ∈ Finset.univ.filter (fun ω : Fin n → Fin 3 × Fin 2 =>
          (fun i => tripleCoord (levAtomPerm π (ω i)) k) = x), f x :=
      Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  simp_rw [card_lev_fiber, ← Finset.mul_sum, unifExp, Fintype.card_fin]
  have hcoeff : ((6 : ℝ) ^ (-(n : ℤ)) : ℝ) * (2 : ℝ) ^ n = (3 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have h6 : (6 : ℝ) ^ n = (2 : ℝ) ^ n * (3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [h6]
    field_simp
  have hcoeffC :
      (((6 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) * ((2 ^ n : ℕ) : ℂ) =
      (((3 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
    exact_mod_cast hcoeff
  rw [← mul_assoc, hcoeffC]

/-- First marginal of `levExp` is uniform on `(Fin n → ZMod 3)`. -/
theorem levExp_first {n : ℕ} (π : Equiv.Perm (Fin 3)) (f : (Fin n → ZMod 3) → ℂ) :
    levExp π f (fun _ => 1) (fun _ => 1) = unifExp f := by
  simpa [levExp, tripleCoord] using levExp_coord_marginal π 0 f

/-- Second marginal of `levExp` is uniform on `(Fin n → ZMod 3)`. -/
theorem levExp_second {n : ℕ} (π : Equiv.Perm (Fin 3)) (g : (Fin n → ZMod 3) → ℂ) :
    levExp π (fun _ => 1) g (fun _ => 1) = unifExp g := by
  simpa [levExp, tripleCoord] using levExp_coord_marginal π 1 g

/-- Third marginal of `levExp` is uniform on `(Fin n → ZMod 3)`. -/
theorem levExp_third {n : ℕ} (π : Equiv.Perm (Fin 3)) (h : (Fin n → ZMod 3) → ℂ) :
    levExp π (fun _ => 1) (fun _ => 1) h = unifExp h := by
  simpa [levExp, tripleCoord] using levExp_coord_marginal π 2 h

/-- Cyclic permutation identity: `levExp cyc123 g h f = levExp 1 f g h`. -/
theorem levExp_cyc123 {n : ℕ} (f g h : (Fin n → ZMod 3) → ℂ) :
    levExp cyc123 g h f = levExp 1 f g h := by
  unfold levExp
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  change g (fun i => (levAtom (ω i)).2.1) *
      h (fun i => (levAtom (ω i)).2.2) *
      f (fun i => (levAtom (ω i)).1) =
    f (fun i => (levAtom (ω i)).1) *
      g (fun i => (levAtom (ω i)).2.1) *
      h (fun i => (levAtom (ω i)).2.2)
  ring

/-- For a Lev-free set `A` of density `a = |A| / 3^n`, `E[f_A(X) f_A(Y) f_A(Z)] = a * 2^(-n)`. -/
theorem levExp_ind_eq {n : ℕ} (A : Finset (Fin n → ZMod 3)) (hA : IsLevFree A) :
    levExp 1 (indC A) (indC A) (indC A) =
      (((A.card : ℝ) / (3 : ℝ) ^ n : ℝ) : ℂ) * ((2 : ℝ) ^ (-(n : ℤ)) : ℝ) := by
  let S : Finset (Fin n → Fin 3 × Fin 2) :=
    Finset.univ.filter (fun ω =>
      (fun i => (levAtom (ω i)).1) ∈ A ∧
      (fun i => (levAtom (ω i)).2.1) ∈ A ∧
      (fun i => (levAtom (ω i)).2.2) ∈ A)
  have hsum :
      ∑ ω : Fin n → Fin 3 × Fin 2,
        indC A (fun i => (levAtomPerm 1 (ω i)).1) *
        indC A (fun i => (levAtomPerm 1 (ω i)).2.1) *
        indC A (fun i => (levAtomPerm 1 (ω i)).2.2) = (S.card : ℂ) := by
    have hterm : ∀ ω : Fin n → Fin 3 × Fin 2,
        indC A (fun i => (levAtomPerm 1 (ω i)).1) *
        indC A (fun i => (levAtomPerm 1 (ω i)).2.1) *
        indC A (fun i => (levAtomPerm 1 (ω i)).2.2) =
        if ω ∈ S then (1 : ℂ) else 0 := by
      intro ω
      have hp : ∀ i, levAtomPerm 1 (ω i) = levAtom (ω i) := fun i => by
        change permTriple 1 (levAtom (ω i)) = levAtom (ω i)
        rcases levAtom (ω i) with ⟨a, b, c⟩
        rfl
      simp only [S, hp, indC, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : (fun i => (levAtom (ω i)).1) ∈ A <;>
        by_cases h2 : (fun i => (levAtom (ω i)).2.1) ∈ A <;>
        by_cases h3 : (fun i => (levAtom (ω i)).2.2) ∈ A <;> simp [h1, h2, h3]
    simp_rw [hterm]
    simp
  have hScard : S.card = A.card := by
    let φ : (Fin n → ZMod 3) → (Fin n → Fin 3 × Fin 2) :=
      fun x i => (⟨(x i).val, (x i).val_lt⟩, 0)
    have hbij : S = A.image φ := by
      ext ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2, h3⟩
        let x : Fin n → ZMod 3 := fun i => ((ω i).1 : ZMod 3)
        let d : Fin n → ZMod 3 := fun i => ((ω i).2 : ZMod 3)
        have hdb : ∀ i, d i = 0 ∨ d i = 1 := fun i => by
          have hb : (ω i).2 = 0 ∨ (ω i).2 = 1 := by
            generalize (ω i).2 = b; fin_cases b <;> simp
          rcases hb with h0 | h1b
          · left; simp [d, h0]
          · right; simp [d, h1b]
        have hx_eq : (fun i => (levAtom (ω i)).1) = x := rfl
        have hxd_eq : (fun i => (levAtom (ω i)).2.1) = x + d := rfl
        have hx2d_eq : (fun i => (levAtom (ω i)).2.2) = x + 2 • d := by
          rw [add_two_nsmul_eq_sub_pi]; rfl
        have hxA : x ∈ A := hx_eq ▸ h1
        have hxdA : x + d ∈ A := hxd_eq ▸ h2
        have hx2dA : x + 2 • d ∈ A := hx2d_eq ▸ h3
        have hd0 : d = 0 := by
          by_contra hdne
          exact hA x d hdb hdne hxA hxdA hx2dA
        refine ⟨x, hxA, ?_⟩
        funext i
        apply Prod.ext
        · apply Fin.ext
          change (x i).val = (ω i).1.val
          dsimp only [x]
          generalize (ω i).1 = a; fin_cases a <;> decide
        · have hdi : ((ω i).2 : ZMod 3) = 0 := congr_fun hd0 i
          have h2eq : (ω i).2 = 0 := by
            generalize (ω i).2 = b at hdi
            fin_cases b
            · rfl
            · exact absurd hdi (by decide)
          simp [φ, h2eq]
      · rintro ⟨x, hx, rfl⟩
        have hcast : ∀ a : ZMod 3, ((⟨a.val, a.val_lt⟩ : Fin 3) : ZMod 3) = a := fun a => by
          fin_cases a <;> decide
        have h0 : (fun i => (levAtom (φ x i)).1) = x := by
          funext i; exact hcast (x i)
        have h1 : (fun i => (levAtom (φ x i)).2.1) = x := by
          funext i; change ((⟨(x i).val, (x i).val_lt⟩ : Fin 3) : ZMod 3) + 0 = x i
          rw [add_zero, hcast]
        have h2 : (fun i => (levAtom (φ x i)).2.2) = x := by
          funext i; change ((⟨(x i).val, (x i).val_lt⟩ : Fin 3) : ZMod 3) - 0 = x i
          rw [sub_zero, hcast]
        simp [h0, h1, h2, hx]
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      funext i
      have hi := congrArg Prod.fst (congr_fun hxy i)
      have hv : (x i).val = (y i).val := congrArg Fin.val hi
      exact ZMod.val_injective 3 hv
    rw [hbij, Finset.card_image_of_injective A hφ_inj]
  unfold levExp
  rw [hsum, hScard]
  have hcoeff :
      (6 : ℝ) ^ (-(n : ℤ)) * (A.card : ℝ) =
      (A.card : ℝ) / (3 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have h6 : (6 : ℝ) ^ n = (3 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [h6]
    field_simp
  exact_mod_cast hcoeff

end BinarySteps
namespace BinarySteps.Averaging

open Finset BinarySteps
open scoped BigOperators

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

/-! ## Averages on finite product spaces -/

/-- Independence: the average of a product of one-coordinate functions is the product of the
averages. -/
theorem expect_prod_pi {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Semifield R] [CharZero R] (g : ι → κ → R) :
    𝔼 x : ι → κ, ∏ i, g i (x i) = ∏ i, 𝔼 s, g i s := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Independence for a product over a subset of the coordinates. -/
theorem expect_prod_subset {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    [Semifield R] [CharZero R] (T : Finset ι) (g : ι → κ → R) :
    𝔼 x : ι → κ, ∏ i ∈ T, g i (x i) = ∏ i ∈ T, 𝔼 s, g i s := by
  have h1 : ∀ x : ι → κ, ∏ i ∈ T, g i (x i) =
      ∏ i, (fun i s => if i ∈ T then g i s else 1) i (x i) := fun x => by
    simp [Finset.prod_ite_mem]
  simp_rw [h1]
  rw [expect_prod_pi (fun i s => if i ∈ T then g i s else 1)]
  have h2 : ∀ i, (𝔼 s, if i ∈ T then g i s else 1) = if i ∈ T then 𝔼 s, g i s else 1 := by
    intro i
    split_ifs
    · rfl
    · exact Fintype.expect_const 1
  simp_rw [h2]
  simp [Finset.prod_ite_mem]

/-- Translation invariance of the uniform average. -/
theorem expect_add_right {V R : Type*} [Fintype V] [AddCommGroup V] [Semifield R] [CharZero R]
    (c : V) (f : V → R) : 𝔼 x, f (x + c) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight c) _ _ fun _ => rfl

/-- Cauchy–Schwarz in square-root form for uniform averages. -/
theorem expect_mul_le_sqrt {α : Type*} [Fintype α] (f g : α → ℝ) :
    𝔼 x, f x * g x ≤ Real.sqrt (𝔼 x, f x ^ 2) * Real.sqrt (𝔼 x, g x ^ 2) := by
  rw [← Real.sqrt_mul (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)

/-- The mean absolute value is at most the root mean square. -/
theorem expect_abs_le_sqrt {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    𝔼 x, |f x| ≤ Real.sqrt (𝔼 x, f x ^ 2) := by
  have h := expect_mul_le_sqrt (fun x => |f x|) (fun _ => (1 : ℝ))
  simpa using h

/-! ## The real Lev form and its dual test functions -/

/-- Binary vector with prescribed support, as a word. -/
def binWord {n : ℕ} (e : Fin n → Fin 2) : Fin n → ZMod 3 := fun i => ((e i : ℕ) : ZMod 3)

/-- Dual function `U_{g,h}(x) = 𝔼_D g(x + D) h(x - D)`, `D` uniform binary. -/
noncomputable def dualFn {n : ℕ} (g h : (Fin n → ZMod 3) → ℝ) (x : Fin n → ZMod 3) : ℝ :=
  𝔼 e : Fin n → Fin 2, g (x + binWord e) * h (x - binWord e)

/-- Real Lev form `Λ(f, g, h) = 𝔼 f(X) g(X + D) h(X - D)`. -/
noncomputable def levForm {n : ℕ} (f g h : (Fin n → ZMod 3) → ℝ) : ℝ :=
  𝔼 x, f x * dualFn g h x

/-- The real form agrees with the six-atom complex form `levExp 1`. -/
theorem levExp_ofReal {n : ℕ} (f g h : (Fin n → ZMod 3) → ℝ) :
    levExp 1 (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) (fun x => (h x : ℂ)) =
      (levForm f g h : ℂ) := by
  have hreal : levForm f g h = ((6 : ℝ) ^ (-(n : ℤ))) *
      ∑ ω : Fin n → Fin 3 × Fin 2,
        f (fun i => (levAtomPerm 1 (ω i)).1) * g (fun i => (levAtomPerm 1 (ω i)).2.1) *
          h (fun i => (levAtomPerm 1 (ω i)).2.2) := by
    unfold levForm dualFn
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3) (fun _ => Fin 2)).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
    have h6 : (6 : ℝ) ^ (-(n : ℤ)) = 1 / (2 ^ n * 3 ^ n) := by
      rw [zpow_neg, zpow_natCast, ← mul_pow, one_div]; norm_num
    rw [h6]
    push_cast
    rw [div_div, one_div, ← div_eq_inv_mul, ← mul_assoc]
    have hx : (fun i => (levAtomPerm 1 ((x i : Fin 3), e i)).1) = x := rfl
    have hy : (fun i => (levAtomPerm 1 ((x i : Fin 3), e i)).2.1) = x + binWord e := rfl
    have hz : (fun i => (levAtomPerm 1 ((x i : Fin 3), e i)).2.2) = x - binWord e := rfl
    change _ = f (fun i => (levAtomPerm 1 ((x i : Fin 3), e i)).1) *
      g (fun i => (levAtomPerm 1 ((x i : Fin 3), e i)).2.1) *
      h (fun i => (levAtomPerm 1 ((x i : Fin 3), e i)).2.2) / _
    rw [hx, hy, hz]
  rw [hreal]
  unfold levExp
  push_cast
  rfl

/-- Cyclic invariance: the second slot of the Lev form is dual to `U_{h,f}`. -/
theorem levForm_second {n : ℕ} (f g h : (Fin n → ZMod 3) → ℝ) :
    levForm f g h = 𝔼 x, g x * dualFn h f x := by
  unfold levForm dualFn
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Finset.expect_comm _ _ _)
  refine Finset.expect_congr rfl fun e _ => ?_
  rw [← expect_add_right (-binWord e)]
  refine Finset.expect_congr rfl fun x _ => ?_
  have h1 : x + -binWord e - binWord e = x + binWord e := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    generalize x i = a; generalize binWord e i = b
    revert a b; decide
  rw [h1, neg_add_cancel_right, ← sub_eq_add_neg]
  ring

/-- Cyclic invariance: the third slot of the Lev form is dual to `U_{f,g}`. -/
theorem levForm_third {n : ℕ} (f g h : (Fin n → ZMod 3) → ℝ) :
    levForm f g h = 𝔼 x, h x * dualFn f g x := by
  rw [levForm_second, ← levForm, levForm_second]

/-- `|U_{g,h}| ≤ 1` for one-bounded `g, h`. -/
theorem abs_dualFn_le {n : ℕ} {g h : (Fin n → ZMod 3) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hh : ∀ x, |h x| ≤ 1) (x : Fin n → ZMod 3) : |dualFn g h x| ≤ 1 := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun e _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul (hg _) (hh _) (abs_nonneg _) zero_le_one).trans (by norm_num)

/-! ## Simultaneous phase blocks over a finite abelian group -/

section Block

variable {G : Type*} [AddCommGroup G] [Fintype G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-coordinate energy `a_i(χ) = 𝔼_s ‖1 - χ(w(s))‖²` of a character. -/
noncomputable def siteEnergy (w : ZMod 3 → G) (χ : AddChar G ℂ) : ℝ :=
  𝔼 s, ‖1 - χ (w s)‖ ^ 2

/-- Total energy `A(χ) = ∑_{i active} a_i(χ)`. -/
noncomputable def activeEnergy (w : ι → ZMod 3 → G) (T : Finset ι) (χ : AddChar G ℂ) : ℝ :=
  ∑ i ∈ T, siteEnergy (w i) χ

private lemma siteEnergy_nonneg (w : ZMod 3 → G) (χ : AddChar G ℂ) : 0 ≤ siteEnergy w χ :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

private lemma activeEnergy_nonneg (w : ι → ZMod 3 → G) (T : Finset ι) (χ : AddChar G ℂ) :
    0 ≤ activeEnergy w T χ :=
  Finset.sum_nonneg fun _ _ => siteEnergy_nonneg _ _

private lemma sq_norm_one_sub {z : ℂ} (hz : ‖z‖ = 1) : ‖1 - z‖ ^ 2 = 2 - 2 * z.re := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linear_combination h1

private lemma unit_parallelogram {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖1 - u * v‖ ^ 2 + ‖1 - u * v⁻¹‖ ^ 2 ≤ 2 * ‖1 - u‖ ^ 2 + 2 * ‖1 - v‖ ^ 2 := by
  have hvi : v⁻¹ = (starRingEnd ℂ) v := Complex.inv_eq_conj hv
  rw [sq_norm_one_sub (by simp [hu, hv]), sq_norm_one_sub (by simp [hu, hv]),
    sq_norm_one_sub hu, sq_norm_one_sub hv, hvi]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have h1 : u.re ≤ 1 := (Complex.re_le_norm u).trans hu.le
  have h2 : v.re ≤ 1 := (Complex.re_le_norm v).trans hv.le
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private lemma unit_quasi_triangle {u v : ℂ} (hu : ‖u‖ = 1) :
    ‖1 - v‖ ^ 2 ≤ 2 * ‖1 - u‖ ^ 2 + 2 * ‖1 - u * v‖ ^ 2 := by
  have h1 : ‖1 - v‖ = ‖u - u * v‖ := by
    rw [show u - u * v = u * (1 - v) by ring, norm_mul, hu, one_mul]
  have h2 : ‖u - u * v‖ ≤ ‖1 - u‖ + ‖1 - u * v‖ := by
    calc ‖u - u * v‖ = ‖(1 - u * v) - (1 - u)‖ := by congr 1; ring
      _ ≤ ‖1 - u * v‖ + ‖1 - u‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  rw [h1]
  nlinarith [norm_nonneg (u - u * v), sq_nonneg (‖1 - u‖ - ‖1 - u * v‖)]

private lemma siteEnergy_parallelogram (w : ZMod 3 → G) (g h : AddChar G ℂ) :
    siteEnergy w (g + h) + siteEnergy w (g - h) ≤ 2 * siteEnergy w g + 2 * siteEnergy w h := by
  unfold siteEnergy
  rw [← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ => ?_
  have := unit_parallelogram (AddChar.norm_apply g (w s)) (AddChar.norm_apply h (w s))
  simpa [AddChar.add_apply, AddChar.sub_apply', AddChar.map_neg_eq_inv, div_eq_mul_inv] using this

private lemma siteEnergy_le_add (w : ZMod 3 → G) (g h : AddChar G ℂ) :
    siteEnergy w h ≤ 2 * siteEnergy w g + 2 * siteEnergy w (g + h) := by
  unfold siteEnergy
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ => ?_
  simpa [AddChar.add_apply] using
    unit_quasi_triangle (v := h (w s)) (AddChar.norm_apply g (w s))

private lemma siteEnergy_neg (w : ZMod 3 → G) (h : AddChar G ℂ) :
    siteEnergy w (-h) = siteEnergy w h := by
  unfold siteEnergy
  refine Finset.expect_congr rfl fun s _ => ?_
  have hn := AddChar.norm_apply h (w s)
  rw [show (-h) (w s) = (h (w s))⁻¹ by simp [AddChar.neg_apply, AddChar.map_neg_eq_inv],
    sq_norm_one_sub hn, sq_norm_one_sub (by simp [hn]), Complex.inv_eq_conj hn, Complex.conj_re]

/-- The partition function `Z_T = ∑_χ exp(-A_T(χ)/Y)`. -/
noncomputable def energyPartition (w : ι → ZMod 3 → G) (Y : ℝ) (T : Finset ι) : ℝ :=
  ∑ χ : AddChar G ℂ, Real.exp (-activeEnergy w T χ / Y)

private lemma energyPartition_le (w : ι → ZMod 3 → G) {Y : ℝ} (hY : 0 < Y) (T : Finset ι) :
    energyPartition w Y T ≤ Fintype.card G := by
  unfold energyPartition
  calc _ ≤ ∑ _χ : AddChar G ℂ, (1 : ℝ) := Finset.sum_le_sum fun χ _ => by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (activeEnergy_nonneg _ _ _)) hY.le
    _ = Fintype.card G := by simp [AddChar.card_eq]

private lemma one_le_energyPartition (w : ι → ZMod 3 → G) (Y : ℝ) (T : Finset ι) :
    1 ≤ energyPartition w Y T := by
  have h0 : Real.exp (-activeEnergy w T (0 : AddChar G ℂ) / Y) = 1 := by
    simp [activeEnergy, siteEnergy]
  rw [← h0]
  exact Finset.single_le_sum (f := fun χ : AddChar G ℂ => Real.exp (-activeEnergy w T χ / Y))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ 0)

/-- Weighted energy transfer: a frequency `h` of low total energy whose energy at `i` is large
forces the Gibbs average of the energy at `i` to be large. -/
private lemma energy_transfer (w : ι → ZMod 3 → G) {Y : ℝ} (hY : 0 < Y) (T : Finset ι) (i : ι)
    (h : AddChar G ℂ) (hh : activeEnergy w T h ≤ Y) :
    siteEnergy (w i) h * energyPartition w Y T ≤
      13 * ∑ g : AddChar G ℂ, siteEnergy (w i) g * Real.exp (-activeEnergy w T g / Y) := by
  set W : AddChar G ℂ → ℝ := fun g => Real.exp (-activeEnergy w T g / Y) with hW
  set a : AddChar G ℂ → ℝ := siteEnergy (w i) with ha
  have hWpos : ∀ g, 0 < W g := fun g => Real.exp_pos _
  have ha0 : ∀ g, 0 ≤ a g := fun g => siteEnergy_nonneg _ _
  have hprod : ∀ g, W g ^ 2 ≤ Real.exp 2 * (W (g + h) * W (g - h)) := fun g => by
    simp only [hW]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hpar : activeEnergy w T (g + h) + activeEnergy w T (g - h) ≤
        2 * activeEnergy w T g + 2 * activeEnergy w T h := by
      unfold activeEnergy
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => siteEnergy_parallelogram _ _ _
    have h2 : (activeEnergy w T (g + h) + activeEnergy w T (g - h)) / Y ≤
        2 * activeEnergy w T g / Y + 2 := by
      rw [div_le_iff₀ hY, add_mul, div_mul_cancel₀ _ hY.ne']
      linarith
    push_cast
    have e1 : (2 : ℝ) * (-activeEnergy w T g / Y) = -(2 * activeEnergy w T g / Y) := by ring
    have e2 : -activeEnergy w T (g + h) / Y + -activeEnergy w T (g - h) / Y =
      -((activeEnergy w T (g + h) + activeEnergy w T (g - h)) / Y) := by ring
    rw [e1, e2]
    linarith
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hone : ∀ g, W g ≤ Real.exp 1 * W (g + h) ∨ W g ≤ Real.exp 1 * W (g - h) := fun g => by
    by_contra hneg
    push Not at hneg
    have h1 := mul_lt_mul'' hneg.1 hneg.2 (by positivity [hWpos (g + h)])
      (by positivity [hWpos (g - h)])
    have h2 := hprod g
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add] at h2
    nlinarith
  have hmain : ∀ g, a h * W g ≤
      2 * (a g * W g) + 2 * Real.exp 1 * (a (g + h) * W (g + h) + a (g - h) * W (g - h)) := by
    intro g
    have hq1 : a h ≤ 2 * a g + 2 * a (g + h) := siteEnergy_le_add _ _ _
    have hq2 : a h ≤ 2 * a g + 2 * a (g - h) := by
      have := siteEnergy_le_add (w i) g (-h)
      rwa [siteEnergy_neg, ← sub_eq_add_neg] at this
    have hp1 : 0 ≤ a (g + h) * W (g + h) := mul_nonneg (ha0 _) (hWpos _).le
    have hp2 : 0 ≤ a (g - h) * W (g - h) := mul_nonneg (ha0 _) (hWpos _).le
    have hepos := Real.exp_pos 1
    rcases hone g with h1 | h1
    · calc a h * W g ≤ (2 * a g + 2 * a (g + h)) * W g :=
            mul_le_mul_of_nonneg_right hq1 (hWpos g).le
        _ = 2 * (a g * W g) + 2 * (a (g + h) * W g) := by ring
        _ ≤ 2 * (a g * W g) + 2 * (a (g + h) * (Real.exp 1 * W (g + h))) := by
            gcongr; exact ha0 _
        _ ≤ _ := by nlinarith [mul_nonneg hepos.le hp2]
    · calc a h * W g ≤ (2 * a g + 2 * a (g - h)) * W g :=
            mul_le_mul_of_nonneg_right hq2 (hWpos g).le
        _ = 2 * (a g * W g) + 2 * (a (g - h) * W g) := by ring
        _ ≤ 2 * (a g * W g) + 2 * (a (g - h) * (Real.exp 1 * W (g - h))) := by
            gcongr; exact ha0 _
        _ ≤ _ := by nlinarith [mul_nonneg hepos.le hp1]
  have hs1 : ∑ g, a (g + h) * W (g + h) = ∑ g, a g * W g :=
    Equiv.sum_comp (Equiv.addRight h) (fun g => a g * W g)
  have hs2 : ∑ g, a (g - h) * W (g - h) = ∑ g, a g * W g :=
    Equiv.sum_comp (Equiv.subRight h) (fun g => a g * W g)
  have hS0 : 0 ≤ ∑ g, a g * W g := Finset.sum_nonneg fun g _ => mul_nonneg (ha0 g) (hWpos g).le
  calc a h * energyPartition w Y T = ∑ g, a h * W g := by
        rw [energyPartition, Finset.mul_sum]
    _ ≤ ∑ g, (2 * (a g * W g) +
          2 * Real.exp 1 * (a (g + h) * W (g + h) + a (g - h) * W (g - h))) :=
        Finset.sum_le_sum fun g _ => hmain g
    _ = (2 + 4 * Real.exp 1) * ∑ g, a g * W g := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          hs1, hs2]
        ring
    _ ≤ 13 * ∑ g, a g * W g := by nlinarith

/-- Deleting an offending coordinate multiplies the partition function by a definite factor. -/
private lemma energyPartition_erase (w : ι → ZMod 3 → G) {Y η : ℝ} (hY : 0 < Y)
    (T : Finset ι) {i : ι} (hi : i ∈ T) (h : AddChar G ℂ) (hh : activeEnergy w T h ≤ Y)
    (hη : η ≤ siteEnergy (w i) h) :
    (1 + η / (13 * Y)) * energyPartition w Y T ≤ energyPartition w Y (T.erase i) := by
  have htr := energy_transfer w hY T i h hh
  have hZ := one_le_energyPartition w Y T
  have hsplit : ∀ g : AddChar G ℂ,
      Real.exp (-activeEnergy w T g / Y) +
        siteEnergy (w i) g * Real.exp (-activeEnergy w T g / Y) / Y ≤
      Real.exp (-activeEnergy w (T.erase i) g / Y) := fun g => by
    have he : activeEnergy w T g = siteEnergy (w i) g + activeEnergy w (T.erase i) g := by
      unfold activeEnergy
      exact (Finset.add_sum_erase T (fun j => siteEnergy (w j) g) hi).symm
    have h1 : Real.exp (-activeEnergy w (T.erase i) g / Y) =
        Real.exp (siteEnergy (w i) g / Y) * Real.exp (-activeEnergy w T g / Y) := by
      rw [← Real.exp_add, he]; congr 1; ring
    rw [h1]
    have h2 := Real.add_one_le_exp (siteEnergy (w i) g / Y)
    have h3 := Real.exp_pos (-activeEnergy w T g / Y)
    calc _ = (siteEnergy (w i) g / Y + 1) * Real.exp (-activeEnergy w T g / Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3.le
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset (AddChar G ℂ))) => hsplit g
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  refine le_trans ?_ hsum
  have h1 : η * energyPartition w Y T ≤
      13 * ∑ g : AddChar G ℂ, siteEnergy (w i) g * Real.exp (-activeEnergy w T g / Y) :=
    (mul_le_mul_of_nonneg_right hη (by linarith)).trans htr
  have h2 : η / (13 * Y) * energyPartition w Y T ≤
      (∑ g : AddChar G ℂ, siteEnergy (w i) g * Real.exp (-activeEnergy w T g / Y)) / Y := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hY]
    nlinarith
  rw [add_mul, one_mul]
  exact add_le_add le_rfl h2

/-- Pruning: after deleting fewer than `k` coordinates, every frequency of total energy at
most `Y` has energy less than `η` at each remaining coordinate. -/
theorem prune_coordinates (w : ι → ZMod 3 → G) {Y η : ℝ} (hY : 0 < Y) (hη : 0 < η) (k : ℕ)
    (hk : (Fintype.card G : ℝ) < (1 + η / (13 * Y)) ^ k) :
    ∃ T : Finset ι, Tᶜ.card < k ∧
      ∀ χ : AddChar G ℂ, activeEnergy w T χ ≤ Y → ∀ i ∈ T, siteEnergy (w i) χ < η := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ j ≤ k, ∃ T : Finset ι, Tᶜ.card = j ∧
      (1 + η / (13 * Y)) ^ j ≤ energyPartition w Y T := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨Finset.univ, by simp, by simpa using one_le_energyPartition w Y _⟩
    | succ j ih =>
      intro hj
      obtain ⟨T, hT, hZ⟩ := ih (by omega)
      obtain ⟨χ, hχ, i, hi, hbig⟩ := hnone T (by omega)
      refine ⟨T.erase i, ?_, ?_⟩
      · rw [Finset.compl_erase, Finset.card_insert_of_notMem (by simpa using hi), hT]
      · refine le_trans ?_ (energyPartition_erase w hY T hi χ hχ hbig)
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left hZ (by positivity)
  obtain ⟨T, _, hT⟩ := hstep k le_rfl
  exact absurd (hT.trans (energyPartition_le w hY T)) (not_le.mpr hk)

end Block

section SecondMoment

variable {G : Type*} [AddCommGroup G] [Fintype G] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma expect_zmod3 {R : Type*} [Semifield R] [CharZero R] (f : ZMod 3 → R) :
    𝔼 s, f s = (f 0 + f 1 + f 2) / 3 := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card,
    show (∑ s : ZMod 3, f s) = f 0 + f 1 + f 2 from Fin.sum_univ_three f]
  norm_num

/-- For three unit numbers of product one, the imaginary part of the sum is cubically small. -/
private lemma im_sum_of_prod_one {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxyz : x * y * z = 1) :
    |(x + y + z).im| = ‖1 - x‖ * ‖1 - y‖ * ‖1 - z‖ / 2 := by
  have hcx : (starRingEnd ℂ) x = y * z := by
    rw [← Complex.inv_eq_conj hx]
    exact inv_eq_of_mul_eq_one_right (by rw [← hxyz]; ring)
  have hcy : (starRingEnd ℂ) y = x * z := by
    rw [← Complex.inv_eq_conj hy]
    exact inv_eq_of_mul_eq_one_right (by rw [← hxyz]; ring)
  have hcz : (starRingEnd ℂ) z = x * y := by
    rw [← Complex.inv_eq_conj hz]
    exact inv_eq_of_mul_eq_one_right (by rw [← hxyz]; ring)
  have hid : (1 - x) * (1 - y) * (1 - z) = (starRingEnd ℂ) (x + y + z) - (x + y + z) := by
    rw [map_add, map_add, hcx, hcy, hcz]
    linear_combination -hxyz
  have him : (starRingEnd ℂ) (x + y + z) - (x + y + z) =
      ((-2 * (x + y + z).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [← norm_mul, ← norm_mul, hid, him, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  norm_num

/-- The weighted transform `F_χ(x) = ∏_{i active} (1 - p + p χ(w_i(x_i)))`. -/
noncomputable def maskTransform (w : ι → ZMod 3 → G) (T : Finset ι) (p : ℝ)
    (χ : AddChar G ℂ) (x : ι → ZMod 3) : ℂ :=
  ∏ i ∈ T, ((p : ℂ) * χ (w i (x i)) + ((1 - p : ℝ) : ℂ))

private lemma site_sq (p : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p : ℂ) * z + ((1 - p : ℝ) : ℂ)‖ ^ 2 = 1 - p * (1 - p) * ‖1 - z‖ ^ 2 := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [sq_norm_one_sub hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  linear_combination p ^ 2 * h1

/-- Exact second moment of the transform. -/
private lemma second_moment_eq (w : ι → ZMod 3 → G) (T : Finset ι) (p : ℝ) (χ : AddChar G ℂ) :
    𝔼 x, ‖maskTransform w T p χ x‖ ^ 2 = ∏ i ∈ T, (1 - p * (1 - p) * siteEnergy (w i) χ) := by
  have h1 : ∀ x, ‖maskTransform w T p χ x‖ ^ 2 =
      ∏ i ∈ T, (fun i s => 1 - p * (1 - p) * ‖1 - χ (w i s)‖ ^ 2) i (x i) := fun x => by
    unfold maskTransform
    rw [norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => site_sq p (AddChar.norm_apply χ _)
  simp_rw [h1]
  rw [expect_prod_subset T (fun i s => 1 - p * (1 - p) * ‖1 - χ (w i s)‖ ^ 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect]
  rfl

/-- The mean of the transform. -/
private lemma mean_eq (w : ι → ZMod 3 → G) (T : Finset ι) (p : ℝ) (χ : AddChar G ℂ) :
    𝔼 x, maskTransform w T p χ x =
      ∏ i ∈ T, ((p : ℂ) * (𝔼 s, χ (w i s)) + ((1 - p : ℝ) : ℂ)) := by
  unfold maskTransform
  rw [expect_prod_subset T (fun i s => (p : ℂ) * χ (w i s) + ((1 - p : ℝ) : ℂ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]

/-- High frequencies: `‖F_χ‖₂ ≤ exp(-p Y / 4)` when `A(χ) > Y`. -/
private lemma high_second_moment (w : ι → ZMod 3 → G) (T : Finset ι) {p Y : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (χ : AddChar G ℂ) (hA : Y ≤ activeEnergy w T χ) :
    𝔼 x, ‖maskTransform w T p χ x‖ ^ 2 ≤ Real.exp (-(p * Y / 4)) ^ 2 := by
  rw [second_moment_eq, ← Real.exp_nat_mul]
  have hterm : ∀ i ∈ T, 1 - p * (1 - p) * siteEnergy (w i) χ ≤
      Real.exp (-(p * (1 - p) * siteEnergy (w i) χ)) := fun i _ => by
    linarith [Real.add_one_le_exp (-(p * (1 - p) * siteEnergy (w i) χ))]
  have hnn : ∀ i ∈ T, 0 ≤ 1 - p * (1 - p) * siteEnergy (w i) χ := fun i _ => by
    have h4 : siteEnergy (w i) χ ≤ 4 := by
      refine Finset.expect_le Finset.univ_nonempty fun s _ => ?_
      have h := norm_sub_le (1 : ℂ) (χ (w i s))
      rw [AddChar.norm_apply, norm_one] at h
      nlinarith [norm_nonneg (1 - χ (w i s))]
    have h0 := siteEnergy_nonneg (w i) χ
    have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    nlinarith
  refine (Finset.prod_le_prod₀ hnn hterm).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hA0 := activeEnergy_nonneg w T χ
  change -(p * (1 - p) * activeEnergy w T χ) ≤ _
  push_cast
  have h1 : p * Y / 2 ≤ p * (1 - p) * activeEnergy w T χ := by
    have h2 : p * Y ≤ p * activeEnergy w T χ := mul_le_mul_of_nonneg_left hA hp0
    have h3 : 0 ≤ p * activeEnergy w T χ := mul_nonneg hp0 hA0
    nlinarith
  linarith

/-- Low frequencies: the mean has nonnegative real part and dominates the root mean
square up to a factor of two. -/
private lemma low_second_moment (w : ι → ZMod 3 → G) (hw : ∀ i, w i 0 + w i 1 + w i 2 = 0)
    (T : Finset ι) {p Y : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 64) (hpY : p ^ 2 * Y ≤ 1 / 64)
    (χ : AddChar G ℂ) (hA : activeEnergy w T χ ≤ Y)
    (hsite : ∀ i ∈ T, siteEnergy (w i) χ < p ^ 2 / 3) :
    0 ≤ (𝔼 x, maskTransform w T p χ x).re ∧
      𝔼 x, ‖maskTransform w T p χ x‖ ^ 2 ≤ (2 * (𝔼 x, maskTransform w T p χ x).re) ^ 2 := by
  set a : ι → ℝ := fun i => siteEnergy (w i) χ with ha
  set r : ι → ℝ := fun i => 1 - p * a i / 2 with hr
  set m : ι → ℂ := fun i => (p : ℂ) * (𝔼 s, χ (w i s)) + ((1 - p : ℝ) : ℂ) with hm
  set τ : ι → ℝ := fun i => (m i).im / r i with hτ
  have ha0 : ∀ i, 0 ≤ a i := fun i => siteEnergy_nonneg _ _
  have ha1 : ∀ i ∈ T, a i ≤ 1 := fun i hi => by
    have := hsite i hi
    simp only [ha]; nlinarith
  have hrhalf : ∀ i ∈ T, 1 / 2 ≤ r i := fun i hi => by
    have := ha1 i hi; simp only [hr]; nlinarith [ha0 i]
  have hre : ∀ i, (m i).re = r i := fun i => by
    have h2 : a i = 2 - 2 * (𝔼 s, χ (w i s)).re := by
      simp only [ha, siteEnergy]
      rw [expect_zmod3, expect_zmod3, sq_norm_one_sub (AddChar.norm_apply χ _),
        sq_norm_one_sub (AddChar.norm_apply χ _), sq_norm_one_sub (AddChar.norm_apply χ _)]
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp only [Complex.add_re]; ring
    simp only [hm, hr, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, h2]
    ring
  have him : ∀ i ∈ T, |(m i).im| ≤ p ^ 2 * a i / 4 := fun i hi => by
    have hunit : ∀ s, ‖χ (w i s)‖ = 1 := fun s => AddChar.norm_apply χ _
    have hprod : χ (w i 0) * χ (w i 1) * χ (w i 2) = 1 := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hw i, AddChar.map_zero_eq_one]
    have h1 := im_sum_of_prod_one (hunit 0) (hunit 1) (hunit 2) hprod
    have h2 : (m i).im = p * (χ (w i 0) + χ (w i 1) + χ (w i 2)).im / 3 := by
      simp only [hm, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [expect_zmod3, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp only [Complex.add_im]; ring
    have h3 : 3 * a i =
        ‖1 - χ (w i 0)‖ ^ 2 + ‖1 - χ (w i 1)‖ ^ 2 + ‖1 - χ (w i 2)‖ ^ 2 := by
      simp only [ha, siteEnergy]; rw [expect_zmod3]; ring
    have hai : a i < p ^ 2 / 3 := hsite i hi
    have h4 : ‖1 - χ (w i 2)‖ ≤ p := by
      apply abs_le_of_sq_le_sq' _ hp0.le |>.2
      nlinarith [sq_nonneg ‖1 - χ (w i 0)‖, sq_nonneg ‖1 - χ (w i 1)‖]
    rw [h2, abs_div, abs_mul, h1, abs_of_pos hp0, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    set A := ‖1 - χ (w i 0)‖
    set B := ‖1 - χ (w i 1)‖
    set C := ‖1 - χ (w i 2)‖
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    have hAB : A * B ≤ 3 * a i / 2 := by nlinarith [sq_nonneg (A - B), sq_nonneg C]
    have h5 : A * B * C ≤ 3 * a i / 2 * p :=
      mul_le_mul hAB h4 (norm_nonneg _) (by linarith [ha0 i])
    nlinarith
  have hτbd : ∀ i ∈ T, |τ i| ≤ p ^ 2 * a i / 2 := fun i hi => by
    have h1 := hrhalf i hi
    simp only [hτ]
    rw [abs_div, abs_of_pos (by linarith : 0 < r i), div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ p ^ 2 * a i := mul_nonneg (sq_nonneg _) (ha0 i)
    nlinarith [him i hi]
  have hsumτ : ∑ i ∈ T, ‖(τ i : ℂ) * Complex.I‖ ≤ 1 / 128 := by
    calc _ ≤ ∑ i ∈ T, p ^ 2 / 2 * a i := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          linarith [hτbd i hi]
      _ = p ^ 2 / 2 * activeEnergy w T χ := by rw [← Finset.mul_sum]; rfl
      _ ≤ p ^ 2 / 2 * Y := mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ _ := by linarith
  have hfac : ∀ i ∈ T, m i = (r i : ℂ) * (1 + (τ i : ℂ) * Complex.I) := fun i hi => by
    have h1 : r i ≠ 0 := by linarith [hrhalf i hi]
    apply Complex.ext
    · simp [hre i]
    · simp only [hτ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.one_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add]
      field_simp
  set P : ℝ := ∏ i ∈ T, r i with hP
  have hP0 : 0 < P := Finset.prod_pos fun i hi => by linarith [hrhalf i hi]
  have hmean : 𝔼 x, maskTransform w T p χ x =
      (P : ℂ) * ∏ i ∈ T, (1 + (τ i : ℂ) * Complex.I) := by
    rw [mean_eq, hP, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hfac
  have hprodre : 9 / 10 ≤ (∏ i ∈ T, (1 + (τ i : ℂ) * Complex.I)).re := by
    have h1 := Finset.norm_prod_one_add_sub_one_le T (fun i => (τ i : ℂ) * Complex.I)
    have h2 : Real.exp (∑ i ∈ T, ‖(τ i : ℂ) * Complex.I‖) ≤ 11 / 10 := by
      refine (Real.exp_le_exp.mpr hsumτ).trans ?_
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 128) (by norm_num) (by norm_num)
      refine this.trans (by norm_num)
    have h3 := Complex.abs_re_le_norm (∏ i ∈ T, (1 + (τ i : ℂ) * Complex.I) - 1)
    rw [Complex.sub_re, Complex.one_re] at h3
    have h4 := (abs_le.mp h3).1
    linarith
  have hreal : 9 / 10 * P ≤ (𝔼 x, maskTransform w T p χ x).re := by
    rw [hmean, Complex.re_ofReal_mul]; nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hsq : 𝔼 x, ‖maskTransform w T p χ x‖ ^ 2 ≤ P ^ 2 * Real.exp (4 * p ^ 2 * Y) := by
    rw [second_moment_eq]
    have hterm : ∀ i ∈ T, 1 - p * (1 - p) * siteEnergy (w i) χ ≤
        r i ^ 2 * Real.exp (4 * p ^ 2 * a i) := fun i hi => by
      have h1 := Real.add_one_le_exp (4 * p ^ 2 * a i)
      have h2 := ha0 i
      have h3 := ha1 i hi
      have hx0 : 0 ≤ p * a i := mul_nonneg hp0.le h2
      have hx1 : p * a i ≤ 1 / 64 := by nlinarith
      have h4 : 1 - p * (1 - p) * a i ≤ r i ^ 2 * (4 * p ^ 2 * a i + 1) := by
        have e : r i ^ 2 * (4 * p ^ 2 * a i + 1) - (1 - p * (1 - p) * a i) =
            (p * a i) ^ 2 / 4 + p * (p * a i) * (4 * r i ^ 2 - 1) := by simp only [hr]; ring
        have h5 := hrhalf i hi
        have h6 : 0 ≤ 4 * r i ^ 2 - 1 := by nlinarith
        have h7 : 0 ≤ p * (p * a i) * (4 * r i ^ 2 - 1) :=
          mul_nonneg (mul_nonneg hp0.le hx0) h6
        nlinarith [sq_nonneg (p * a i)]
      exact h4.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    have hnn : ∀ i ∈ T, 0 ≤ 1 - p * (1 - p) * siteEnergy (w i) χ := fun i hi => by
      have h2 := ha0 i
      have h3 := ha1 i hi
      have hq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
      change 0 ≤ 1 - p * (1 - p) * a i
      nlinarith
    refine (Finset.prod_le_prod₀ hnn hterm).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hexp : Real.exp (4 * p ^ 2 * Y) ≤ 11 / 10 := by
    have h1 : 4 * p ^ 2 * Y ≤ 1 / 16 := by linarith
    refine (Real.exp_le_exp.mpr h1).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have h1 : P ^ 2 * Real.exp (4 * p ^ 2 * Y) ≤ P ^ 2 * (11 / 10) :=
    mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  have h2 : (2 * (9 / 10 * P)) ^ 2 ≤ (2 * (𝔼 x, maskTransform w T p χ x).re) ^ 2 := by gcongr
  nlinarith [sq_nonneg P]

end SecondMoment

section Matching

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Binary step vector of a coordinate set. -/
def stepVec (t : Finset ι) : ι → ZMod 3 := fun i => if i ∈ t then 1 else 0

/-- Weighted degree `b₀(x)`: probability that a random mask `t ⊆ T` with bit rate `p` satisfies
`∑_{i ∈ t} w_i(x_i) = 0`. -/
noncomputable def zeroProb (w : ι → ZMod 3 → G) (T : Finset ι) (p : ℝ) (x : ι → ZMod 3) : ℝ :=
  ∑ t ∈ T.powerset, p ^ t.card * (1 - p) ^ (T \ t).card *
    (if ∑ i ∈ t, w i (x i) = 0 then 1 else 0)

private lemma addChar_sum (χ : AddChar G ℂ) (t : Finset ι) (u : ι → G) :
    χ (∑ i ∈ t, u i) = ∏ i ∈ t, χ (u i) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Fourier inversion: summing the transforms over all characters gives the weighted degree. -/
private lemma sum_maskTransform (w : ι → ZMod 3 → G) (T : Finset ι) (p : ℝ) (x : ι → ZMod 3) :
    ∑ χ : AddChar G ℂ, maskTransform w T p χ x =
      ((Fintype.card G * zeroProb w T p x : ℝ) : ℂ) := by
  unfold maskTransform zeroProb
  simp_rw [Finset.prod_add, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∀ χ : AddChar G ℂ, ∏ i ∈ t, χ (w i (x i)) = χ (∑ i ∈ t, w i (x i)) := fun χ =>
    (addChar_sum χ _ _).symm
  simp_rw [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  split_ifs <;> push_cast <;> ring

/-- Second-moment matching estimate: a set `V` meeting every retained line has
density at least `1/324`. -/
theorem hitting_set_density (w : ι → ZMod 3 → G) (hw : ∀ i, w i 0 + w i 1 + w i 2 = 0)
    (T : Finset ι) {p Y : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 64) (hpY : p ^ 2 * Y ≤ 1 / 64)
    (hsite : ∀ χ : AddChar G ℂ, activeEnergy w T χ ≤ Y →
      ∀ i ∈ T, siteEnergy (w i) χ < p ^ 2 / 3)
    (hθ : 6 * Fintype.card G * Real.exp (-(p * Y / 4)) ≤ 1)
    (hT : 4 * Fintype.card G * (1 - p) ^ T.card ≤ 1)
    (V : Finset (ι → ZMod 3))
    (hV : ∀ x, ∀ t ⊆ T, t.Nonempty → ∑ i ∈ t, w i (x i) = 0 →
      ∃ j : ZMod 3, x + j • stepVec t ∈ V) :
    1 / 324 ≤ (V.card : ℝ) / 3 ^ Fintype.card ι := by
  set θ : ℝ := Real.exp (-(p * Y / 4)) with hθdef
  set g : ℝ := (Fintype.card G : ℝ) with hg
  have hg0 : 0 < g := by simp only [hg]; exact_mod_cast Fintype.card_pos
  have hθ0 : 0 < θ := Real.exp_pos _
  set v : (ι → ZMod 3) → ℝ := fun x => if x ∈ V then 1 else 0 with hv
  have hdens : 𝔼 x, v x = (V.card : ℝ) / 3 ^ Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [hv, ZMod.card]
  have hv2 : 𝔼 x, v x ^ 2 = 𝔼 x, v x :=
    Finset.expect_congr rfl fun x _ => by simp only [hv]; split_ifs <;> norm_num
  have hv0 : 0 ≤ 𝔼 x, v x :=
    Finset.expect_nonneg fun x _ => by simp only [hv]; split_ifs <;> norm_num
  -- per-frequency estimates
  have hfreq : ∀ χ : AddChar G ℂ,
      Real.sqrt (𝔼 x, ‖maskTransform w T p χ x‖ ^ 2) ≤
        2 * (𝔼 x, maskTransform w T p χ x).re + 3 * θ ∧
      -θ ≤ (𝔼 x, maskTransform w T p χ x).re := by
    intro χ
    by_cases hA : activeEnergy w T χ ≤ Y
    · obtain ⟨h1, h2⟩ := low_second_moment w hw T hp0 hp1 hpY χ hA (hsite χ hA)
      refine ⟨?_, by linarith⟩
      have := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by linarith)] at this
      linarith
    · have h2 := high_second_moment w T hp0.le (by linarith) χ (not_le.mp hA).le
      have h3 : Real.sqrt (𝔼 x, ‖maskTransform w T p χ x‖ ^ 2) ≤ θ := by
        have := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq hθ0.le] at this
      have h4 : |(𝔼 x, maskTransform w T p χ x).re| ≤ θ := by
        refine (Complex.abs_re_le_norm _).trans (le_trans ?_ h3)
        have h5 : ‖𝔼 x, maskTransform w T p χ x‖ ≤ 𝔼 x, |‖maskTransform w T p χ x‖| := by
          simp only [Fintype.expect_eq_sum_div_card, abs_norm]
          rw [norm_div, Complex.norm_natCast]
          gcongr
          exact norm_sum_le _ _
        exact h5.trans (expect_abs_le_sqrt _)
      have h5 := abs_le.mp h4
      exact ⟨by linarith [h5.1], h5.1⟩
  -- the mean of the weighted degree
  set b : (ι → ZMod 3) → ℝ := zeroProb w T p with hb
  have hBsum : g * 𝔼 x, b x = ∑ χ : AddChar G ℂ, (𝔼 x, maskTransform w T p χ x).re := by
    have h1 : ((g * 𝔼 x, b x : ℝ) : ℂ) = ∑ χ : AddChar G ℂ, 𝔼 x, maskTransform w T p χ x := by
      rw [← Finset.expect_sum_comm]
      simp_rw [sum_maskTransform]
      rw [Finset.mul_expect]
      simp only [Fintype.expect_eq_sum_div_card]
      push_cast
      rfl
    have h2 := congrArg Complex.re h1
    rwa [Complex.ofReal_re, Complex.re_sum] at h2
  have hcardχ : ∑ _χ : AddChar G ℂ, θ = g * θ := by simp [AddChar.card_eq, hg]
  have hBlow : 1 / 2 ≤ g * 𝔼 x, b x := by
    have h0 : (𝔼 x, maskTransform w T p (0 : AddChar G ℂ) x).re = 1 := by
      have : ∀ x, maskTransform w T p (0 : AddChar G ℂ) x = 1 := fun x => by
        unfold maskTransform
        refine Finset.prod_eq_one fun i _ => ?_
        simp
      simp_rw [this]
      simp
    have h1 : 1 ≤ ∑ χ : AddChar G ℂ, ((𝔼 x, maskTransform w T p χ x).re + θ) := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun χ : AddChar G ℂ => (𝔼 x, maskTransform w T p χ x).re + θ)
        (fun χ _ => by linarith [(hfreq χ).2]) (Finset.mem_univ 0))
      rw [h0]; linarith
    rw [Finset.sum_add_distrib, ← hBsum, hcardχ] at h1
    nlinarith
  have hNsum : ∑ χ : AddChar G ℂ, Real.sqrt (𝔼 x, ‖maskTransform w T p χ x‖ ^ 2) ≤
      3 * (g * 𝔼 x, b x) := by
    calc _ ≤ ∑ χ : AddChar G ℂ, (2 * (𝔼 x, maskTransform w T p χ x).re + 3 * θ) :=
          Finset.sum_le_sum fun χ _ => (hfreq χ).1
      _ = 2 * (g * 𝔼 x, b x) + 3 * (g * θ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcardχ, hBsum]
      _ ≤ _ := by linarith
  -- the contribution of each role
  have hrole : ∀ j : ZMod 3, 𝔼 y, v y * b (fun i => y i - j) ≤
      Real.sqrt (𝔼 x, v x) * (3 * 𝔼 x, b x) := by
    intro j
    have h1 : ∀ y, g * (v y * b (fun i => y i - j)) =
        ∑ χ : AddChar G ℂ, (v y : ℂ).re * (maskTransform w T p χ (fun i => y i - j)).re := by
      intro y
      have h2 := congrArg Complex.re (sum_maskTransform w T p (fun i => y i - j))
      rw [Complex.ofReal_re, Complex.re_sum] at h2
      rw [← Finset.mul_sum, h2, Complex.ofReal_re]; ring
    have h3 : g * 𝔼 y, v y * b (fun i => y i - j) ≤
        ∑ χ : AddChar G ℂ, Real.sqrt (𝔼 x, v x) *
          Real.sqrt (𝔼 x, ‖maskTransform w T p χ x‖ ^ 2) := by
      rw [Finset.mul_expect]
      simp_rw [h1]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_le_sum fun χ _ => ?_
      calc 𝔼 y, (v y : ℂ).re * (maskTransform w T p χ (fun i => y i - j)).re
          ≤ 𝔼 y, v y * ‖maskTransform w T p χ (fun i => y i - j)‖ := by
            refine Finset.expect_le_expect fun y _ => ?_
            rw [Complex.ofReal_re]
            refine mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ?_
            simp only [hv]; split_ifs <;> norm_num
        _ ≤ Real.sqrt (𝔼 y, v y ^ 2) *
              Real.sqrt (𝔼 y : ι → ZMod 3, ‖maskTransform w T p χ (fun i => y i - j)‖ ^ 2) :=
            expect_mul_le_sqrt _ _
        _ = _ := by
            rw [hv2]
            congr 2
            exact Fintype.expect_equiv (Equiv.subRight (fun _ => j)) _ _ fun _ => rfl
    rw [← Finset.mul_sum] at h3
    have h4 : g * 𝔼 y, v y * b (fun i => y i - j) ≤
        g * (Real.sqrt (𝔼 x, v x) * (3 * 𝔼 x, b x)) := by
      refine h3.trans ?_
      calc _ ≤ Real.sqrt (𝔼 x, v x) * (3 * (g * 𝔼 x, b x)) :=
            mul_le_mul_of_nonneg_left hNsum (Real.sqrt_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hg0
  -- every retained nonzero mask is charged to one of the three roles
  set wt : Finset ι → ℝ := fun t => p ^ t.card * (1 - p) ^ (T \ t).card with hwt
  have hwt0 : ∀ t, 0 ≤ wt t := fun t =>
    mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
  have hcharge : 𝔼 x, b x - (1 - p) ^ T.card ≤ ∑ j : ZMod 3, 𝔼 y, v y * b (fun i => y i - j) := by
    have h1 : ∀ x, b x - (1 - p) ^ T.card ≤
        ∑ j : ZMod 3, ∑ t ∈ T.powerset, wt t * (v (x + j • stepVec t) *
          (if ∑ i ∈ t, w i (x i) = 0 then 1 else 0)) := by
      intro x
      rw [Finset.sum_comm]
      have hempty : b x - (1 - p) ^ T.card =
          ∑ t ∈ T.powerset.erase ∅, wt t * (if ∑ i ∈ t, w i (x i) = 0 then 1 else 0) := by
        simp only [hb, zeroProb, hwt]
        rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T)]
        simp
      rw [hempty]
      refine le_trans (Finset.sum_le_sum fun t ht => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ∅ T.powerset)
          fun t _ _ => Finset.sum_nonneg fun j _ => ?_)
      · rw [← Finset.mul_sum, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hwt0 t)
        split_ifs with hz
        · obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
          obtain ⟨j, hj⟩ := hV x t (Finset.mem_powerset.mp hsub)
            (Finset.nonempty_iff_ne_empty.mpr hne) hz
          rw [mul_one]
          refine le_trans ?_ (Finset.single_le_sum (f := fun j : ZMod 3 => v (x + j • stepVec t))
            (fun j _ => by simp only [hv]; split_ifs <;> norm_num) (Finset.mem_univ j))
          simp [hv, hj]
        · simp
      · refine mul_nonneg (hwt0 t) (mul_nonneg ?_ ?_)
        · simp only [hv]; split_ifs <;> norm_num
        · split_ifs <;> norm_num
    have h2 : 𝔼 x, b x - (1 - p) ^ T.card = 𝔼 x, (b x - (1 - p) ^ T.card) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    rw [h2]
    refine (Finset.expect_le_expect fun x _ => h1 x).trans (le_of_eq ?_)
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb, zeroProb, Finset.mul_sum]
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← expect_add_right (j • stepVec t) (fun x => v x * (p ^ t.card *
      (1 - p) ^ (T \ t).card * if ∑ i ∈ t, w i (x i - j) = 0 then 1 else 0))]
    refine Finset.expect_congr rfl fun x _ => ?_
    have h3 : ∑ i ∈ t, w i ((x + j • stepVec t) i - j) = ∑ i ∈ t, w i (x i) :=
      Finset.sum_congr rfl fun i hi => by simp [stepVec, hi]
    rw [h3]
    simp only [hwt]
    ring
  have hsum3 : ∑ j : ZMod 3, 𝔼 y, v y * b (fun i => y i - j) ≤
      9 * Real.sqrt (𝔼 x, v x) * 𝔼 x, b x := by
    calc _ ≤ ∑ _j : ZMod 3, Real.sqrt (𝔼 x, v x) * (3 * 𝔼 x, b x) :=
          Finset.sum_le_sum fun j _ => hrole j
      _ = _ := by simp [ZMod.card]; ring
  have hBpos : 0 < 𝔼 x, b x := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hw0 : (1 - p) ^ T.card ≤ (𝔼 x, b x) / 2 := by
    have : g * (1 - p) ^ T.card ≤ g * ((𝔼 x, b x) / 2) := by linarith
    exact le_of_mul_le_mul_left this hg0
  have hs : 1 / 18 ≤ Real.sqrt (𝔼 x, v x) := by
    have h1 : 1 / 2 * 𝔼 x, b x ≤ 9 * Real.sqrt (𝔼 x, v x) * 𝔼 x, b x := by linarith
    have := le_of_mul_le_mul_right h1 hBpos
    linarith
  rw [← hdens]
  have h5 := Real.sq_sqrt hv0
  nlinarith

end Matching

section BlockCover

private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := x / 2) (by linarith) (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The numerical side conditions of the block statement. -/
private lemma block_numerics (H k t : ℕ) {g : ℝ} (hH : 64 ≤ H)
    (hg : g ≤ Real.exp ((H : ℝ) / 16)) (hk : k = H ^ 10 / 2) (ht : H ^ 10 < t + k) :
    let p : ℝ := 1 / (H : ℝ) ^ 2
    let Y : ℝ := (H : ℝ) ^ 3
    p ≤ 1 / 64 ∧ p ^ 2 * Y ≤ 1 / 64 ∧ g < (1 + p ^ 2 / 3 / (13 * Y)) ^ k ∧
      6 * g * Real.exp (-(p * Y / 4)) ≤ 1 ∧ 4 * g * (1 - p) ^ t ≤ 1 := by
  intro p Y
  have hh : (64 : ℝ) ≤ H := by exact_mod_cast hH
  set h : ℝ := (H : ℝ) with hhdef
  have hpos : 0 < h := by linarith
  have hk1 : h ^ 10 ≤ 2 * k + 1 := by
    have : H ^ 10 ≤ 2 * k + 1 := by omega
    simp only [hhdef]; exact_mod_cast this
  have hk2 : 2 * (k : ℝ) ≤ h ^ 10 := by
    have : 2 * k ≤ H ^ 10 := by omega
    simp only [hhdef]; exact_mod_cast this
  have ht' : h ^ 10 < t + k := by simp only [hhdef]; exact_mod_cast ht
  have hh2 : 4096 ≤ h ^ 2 := by nlinarith
  have hpdef : p = 1 / h ^ 2 := rfl
  have hYdef : Y = h ^ 3 := rfl
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 64 := by
    rw [hpdef]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpY : p * Y = h := by rw [hpdef, hYdef]; field_simp
  have hp2Y : p ^ 2 * Y = 1 / h := by rw [hpdef, hYdef]; field_simp
  refine ⟨hp1, ?_, ?_, ?_, ?_⟩
  · rw [hp2Y]; exact one_div_le_one_div_of_le (by norm_num) hh
  · set x : ℝ := p ^ 2 / 3 / (13 * Y) with hx
    have hxe : x = 1 / (39 * h ^ 7) := by rw [hx, hpdef, hYdef]; field_simp; ring
    have hx0 : 0 ≤ x := by rw [hxe]; positivity
    have h7 : 1 ≤ h ^ 7 := one_le_pow₀ (by linarith)
    have hx1 : x ≤ 1 := by
      rw [hxe, div_le_one (by positivity)]; linarith
    have h1 : Real.exp (x / 2 * k) ≤ (1 + x) ^ k := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le_one_add hx0 hx1) k
    refine lt_of_le_of_lt hg (lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) h1)
    have h10 : 4 ≤ h ^ 10 := by
      calc (4 : ℝ) ≤ h ^ 1 := by linarith
        _ ≤ h ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hk4 : h ^ 10 / 4 ≤ k := by linarith
    have h2 : h ^ 3 / 312 ≤ x / 2 * k := by
      calc h ^ 3 / 312 = x / 2 * (h ^ 10 / 4) := by rw [hxe]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk4 (by linarith)
    nlinarith
  · rw [hpY]
    have h1 : g * Real.exp (-(h / 4)) ≤ Real.exp (-12) := by
      calc _ ≤ Real.exp (h / 16) * Real.exp (-(h / 4)) :=
            mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
        _ = Real.exp (h / 16 + -(h / 4)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-12) ≤ 1 / 13 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (12 : ℝ)])
    linarith
  · have h1 : (1 - p) ^ t ≤ Real.exp (-h) := by
      calc (1 - p) ^ t ≤ Real.exp (-p) ^ t :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) t
        _ = Real.exp (t * -p) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-h) := by
            apply Real.exp_le_exp.mpr
            have h3 : h ^ 10 / 2 ≤ t := by linarith
            have h4 : h ^ 8 / 2 ≤ t * p := by
              calc h ^ 8 / 2 = h ^ 10 / 2 * p := by rw [hpdef]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_right h3 hp0.le
            have h5 : h ^ 2 ≤ h ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
            nlinarith
    have h2 : g * (1 - p) ^ t ≤ Real.exp (-60) := by
      calc _ ≤ Real.exp (h / 16) * Real.exp (-h) :=
            mul_le_mul hg h1 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
        _ = Real.exp (h / 16 + -h) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-60) ≤ 1 / 61 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (60 : ℝ)])
    linarith

variable {G₀ : Type*} [AddCommGroup G₀] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A field of pairwise disjoint Lev lines on `ι → ZMod 3`: `e x` is the binary step of the line
through `x` (zero when `x` is uncovered), and the additive phase `∑ᵢ φᵢ(xᵢ)` is constant on
every line. -/
structure IsLineField (φ : ι → ZMod 3 → G₀) (e : (ι → ZMod 3) → ι → ZMod 3) : Prop where
  binary : ∀ x i, e x i = 0 ∨ e x i = 1
  invariant : ∀ x (j : ZMod 3), e (x + j • e x) = e x
  phase : ∀ x (j : ZMod 3), ∑ i, φ i ((x + j • e x) i) = ∑ i, φ i (x i)

private lemma phase_const_of_zero (φ : ι → ZMod 3 → G₀) (x : ι → ZMod 3) (t : Finset ι)
    (h1 : ∑ i ∈ t, (φ i (x i + 1) - φ i (x i)) = 0)
    (h2 : ∑ i ∈ t, (φ i (x i + 2) - φ i (x i)) = 0) (j : ZMod 3) :
    ∑ i, φ i ((x + j • stepVec t) i) = ∑ i, φ i (x i) := by
  have hj : ∑ i ∈ t, (φ i (x i + j) - φ i (x i)) = 0 := by
    fin_cases j
    · refine Finset.sum_eq_zero fun i _ => ?_
      change φ i (x i + 0) - φ i (x i) = 0
      rw [add_zero, sub_self]
    · exact h1
    · exact h2
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hj]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ t) (fun i hi => ?_) fun i hi => ?_
  · simp [stepVec, (Finset.mem_sdiff.mp hi).2]
  · simp [stepVec, hi]

/-- Adjoining to a line field one further line disjoint from its support. -/
private lemma extend_lineField (φ : ι → ZMod 3 → G₀) (e : (ι → ZMod 3) → ι → ZMod 3)
    (he : IsLineField φ e) (x : ι → ZMod 3) (t : Finset ι) (ht : t.Nonempty)
    (hphase : ∀ j : ZMod 3, ∑ i, φ i ((x + j • stepVec t) i) = ∑ i, φ i (x i))
    (hfree : ∀ j : ZMod 3, e (x + j • stepVec t) = 0) :
    ∃ e' : (ι → ZMod 3) → ι → ZMod 3, IsLineField φ e' ∧
      (Finset.univ.filter fun y => e y ≠ 0).card < (Finset.univ.filter fun y => e' y ≠ 0).card := by
  classical
  set s : ι → ZMod 3 := stepVec t with hs
  have hs0 : s ≠ 0 := by
    obtain ⟨i, hi⟩ := ht
    intro h
    have := congrFun h i
    simp [hs, stepVec, hi] at this
  set e' : (ι → ZMod 3) → ι → ZMod 3 := fun y => if ∃ j : ZMod 3, y = x + j • s then s else e y
    with he'
  have hon : ∀ j : ZMod 3, e' (x + j • s) = s := fun j => by
    simp only [he']; exact ite_eq_left ⟨j, rfl⟩
  have hoff : ∀ y, (¬ ∃ j : ZMod 3, y = x + j • s) → e' y = e y := fun y hy => by
    simp only [he']; exact ite_eq_right hy
  refine ⟨e', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y i
    by_cases hy : ∃ j : ZMod 3, y = x + j • s
    · obtain ⟨j, rfl⟩ := hy
      rw [hon j]
      by_cases hi : i ∈ t
      · right; simp [hs, stepVec, hi]
      · left; simp [hs, stepVec, hi]
    · rw [hoff y hy]; exact he.binary y i
  · intro y j
    by_cases hy : ∃ j : ZMod 3, y = x + j • s
    · obtain ⟨j', rfl⟩ := hy
      rw [hon j', add_assoc, ← add_smul, hon]
    · rw [hoff y hy]
      have hy' : ¬ ∃ j' : ZMod 3, y + j • e y = x + j' • s := by
        rintro ⟨j', hj'⟩
        have h1 := he.invariant y j
        rw [hj', hfree j'] at h1
        rw [← h1, smul_zero, add_zero] at hj'
        exact hy ⟨j', hj'⟩
      rw [hoff _ hy', he.invariant]
  · intro y j
    by_cases hy : ∃ j : ZMod 3, y = x + j • s
    · obtain ⟨j', rfl⟩ := hy
      rw [hon j', add_assoc, ← add_smul, hphase, hphase]
    · rw [hoff y hy]; exact he.phase y j
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · have := hon 0
        rw [zero_smul, add_zero] at this
        simp [this, hs0]
      · have := hfree 0
        rw [zero_smul, add_zero] at this
        simp [this]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_cases hyl : ∃ j : ZMod 3, y = x + j • s
      · obtain ⟨j, rfl⟩ := hyl
        rw [hon j]; exact hs0
      · rwa [hoff y hyl]

/-- Uniform block statement: for an arbitrary additive phase with values in a finite
abelian group of order at most `exp(H/32)`, a block of `H^10` ternary coordinates carries a family
of vertex-disjoint Lev lines on which the phase is constant and which covers at least `1/324` of
all words. -/
theorem block_lev_lines_cover [Fintype G₀] (H : ℕ) (hH : 64 ≤ H)
    (hG : Real.log (Fintype.card G₀) ≤ (H : ℝ) / 32) (hM : Fintype.card ι = H ^ 10)
    (φ : ι → ZMod 3 → G₀) :
    ∃ e : (ι → ZMod 3) → ι → ZMod 3, IsLineField φ e ∧
      1 / 324 ≤ ((Finset.univ.filter fun x => e x ≠ 0).card : ℝ) / 3 ^ Fintype.card ι := by
  classical
  set w : ι → ZMod 3 → G₀ × G₀ := fun i s => (φ i (s + 1) - φ i s, φ i (s + 2) - φ i s) with hw
  have hwsum : ∀ i, w i 0 + w i 1 + w i 2 = 0 := fun i => by
    have e1 : (0 : ZMod 3) + 1 = 1 := rfl
    have e2 : (0 : ZMod 3) + 2 = 2 := rfl
    have e3 : (1 : ZMod 3) + 1 = 2 := rfl
    have e4 : (1 : ZMod 3) + 2 = 0 := rfl
    have e5 : (2 : ZMod 3) + 1 = 0 := rfl
    have e6 : (2 : ZMod 3) + 2 = 1 := rfl
    simp only [hw, e1, e2, e3, e4, e5, e6, Prod.mk_add_mk, Prod.mk_eq_zero]
    exact ⟨by abel, by abel⟩
  have hgcard : (Fintype.card (G₀ × G₀) : ℝ) ≤ Real.exp ((H : ℝ) / 16) := by
    have h0 : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
    have h1 := (Real.log_le_iff_le_exp h0).mp hG
    rw [Fintype.card_prod, Nat.cast_mul]
    calc _ ≤ Real.exp ((H : ℝ) / 32) * Real.exp ((H : ℝ) / 32) :=
          mul_le_mul h1 h1 h0.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  set k : ℕ := H ^ 10 / 2 with hk
  set p : ℝ := 1 / (H : ℝ) ^ 2 with hp
  set Y : ℝ := (H : ℝ) ^ 3 with hY
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hp0 : 0 < p := by positivity
  have hY0 : 0 < Y := by positivity
  have hnum0 := block_numerics H k (H ^ 10 + 1) hH hgcard hk (by omega)
  obtain ⟨T, hTc, hTs⟩ := prune_coordinates w hY0 (η := p ^ 2 / 3) (by positivity) k hnum0.2.2.1
  have hTcard : H ^ 10 < T.card + k := by
    have := Finset.card_add_card_compl T
    omega
  obtain ⟨hp1, hpY, -, hθ, hT⟩ :=
    block_numerics H k T.card hH hgcard hk hTcard
  have hne : (Finset.univ.filter fun e : (ι → ZMod 3) → ι → ZMod 3 => IsLineField φ e).Nonempty :=
    ⟨fun _ => 0, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ _ => Or.inl rfl, fun _ _ => rfl, fun _ _ => by simp⟩⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _
    (fun e : (ι → ZMod 3) → ι → ZMod 3 => (Finset.univ.filter fun x => e x ≠ 0).card) hne
  have he' : IsLineField φ e := (Finset.mem_filter.mp he).2
  refine ⟨e, he', hitting_set_density w hwsum T hp0 hp1 hpY hTs hθ hT _ ?_⟩
  intro x t _ htne hzero
  by_contra hnone
  push Not at hnone
  have hfree : ∀ j : ZMod 3, e (x + j • stepVec t) = 0 := fun j => by
    have := hnone j
    simpa using this
  have hz1 : ∑ i ∈ t, (φ i (x i + 1) - φ i (x i)) = 0 := by
    have := congrArg Prod.fst hzero
    simpa [hw, Prod.fst_sum] using this
  have hz2 : ∑ i ∈ t, (φ i (x i + 2) - φ i (x i)) = 0 := by
    have := congrArg Prod.snd hzero
    simpa [hw, Prod.snd_sum] using this
  obtain ⟨e', hgood, hlt⟩ := extend_lineField φ e he' x t htne
    (phase_const_of_zero φ x t hz1 hz2) hfree
  exact absurd (hmax e' (by simpa using hgood)) (not_le.mpr hlt)

end BlockCover

end BinarySteps.Averaging
namespace BinarySteps.Walk

open Finset
open BinarySteps

set_option autoImplicit false

/-! ## Local-symmetrization operator `swapProj`, `swapP`, and rank-one Cauchy–Schwarz -/

private lemma zpow_neg_nat (x : ℝ) (k : ℕ) : x ^ (-(k : ℤ)) = (x ^ k)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma card_fun_zmod3 {α : Type*} [Fintype α] [DecidableEq α] :
    (Fintype.card (α → ZMod 3) : ℝ) = (3 : ℝ) ^ Fintype.card α := by
  simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

private lemma avg_const_zmod3 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (3 : ℝ) ^ (-(Fintype.card α : ℤ)) * ∑ _x : α → ZMod 3, c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_zmod3, ← mul_assoc,
    zpow_neg_nat, inv_mul_cancel₀ (by positivity), one_mul]

/-- Normalized `L²` squared norm on `Fin n → ZMod 3`. -/
noncomputable def l2NormSq {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) : ℝ :=
  (3 : ℝ) ^ (-(n : ℤ)) * ∑ x : Fin n → ZMod 3, ‖f x‖ ^ 2

/-- The 8-point complex distribution (`0` with mass `4/8`, fourth roots of unity with mass `1/8`
each) whose tensor-fourth moment yields `(I + S) / 2` after scaling by `2^(1/4)`. -/
def rk8 : Fin 8 → ℂ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => Complex.I
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => -Complex.I

/-! ## Three-edge walk reduction for the six-atom Lev law -/

/-- Exact cyclic invariance of `levExp`: `levExp cyc123 f g h = levExp 1 f g h`. -/
theorem levExp_cyc123_eq {n : ℕ} (f g h : (Fin n → ZMod 3) → ℂ) :
    levExp cyc123 f g h = levExp 1 f g h := by
  let φ : Fin 3 × Fin 2 ≃ Fin 3 × Fin 2 :=
    { toFun := fun ⟨x, d⟩ => (⟨(x.val + d.val) % 3, Nat.mod_lt _ (by norm_num)⟩, d)
      invFun := fun ⟨x, d⟩ => (⟨(x.val + 3 - d.val) % 3, Nat.mod_lt _ (by norm_num)⟩, d)
      left_inv := by decide
      right_inv := by decide }
  have hatom : ∀ p : Fin 3 × Fin 2, levAtomPerm cyc123 p = levAtomPerm 1 (φ p) := by decide
  have hatom' : ∀ p : Fin 3 × Fin 2, levAtomPerm cyc123 (φ.symm p) = levAtomPerm 1 p :=
    fun p => by rw [hatom (φ.symm p), φ.apply_symm_apply]
  unfold levExp
  congr 1
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) φ.symm)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : (fun i => (levAtomPerm cyc123 (Equiv.arrowCongr (Equiv.refl (Fin n)) φ.symm ω i)).1) =
      (fun i => (levAtomPerm 1 (ω i)).1) := funext fun i => congrArg Prod.fst (hatom' (ω i))
  have h2 :
      (fun i => (levAtomPerm cyc123 (Equiv.arrowCongr (Equiv.refl (Fin n)) φ.symm ω i)).2.1) =
      (fun i => (levAtomPerm 1 (ω i)).2.1) :=
    funext fun i => congrArg (fun t => t.2.1) (hatom' (ω i))
  have h3 :
      (fun i => (levAtomPerm cyc123 (Equiv.arrowCongr (Equiv.refl (Fin n)) φ.symm ω i)).2.2) =
      (fun i => (levAtomPerm 1 (ω i)).2.2) :=
    funext fun i => congrArg (fun t => t.2.2) (hatom' (ω i))
  rw [h1, h2, h3]

/-- Binary step embedding `Bool → ZMod 3` (`false ↦ 0`, `true ↦ 1`). -/
def bit3 (b : Bool) : ZMod 3 := if b then 1 else 0

/-- Forward bipartite walk operator `(T_f b)(y) = E_d[f(y - d) b(y + d)]`. -/
noncomputable def walkOp {n : ℕ} (f b : (Fin n → ZMod 3) → ℂ)
    (y : Fin n → ZMod 3) : ℂ :=
  ((2 : ℝ) ^ (-(n : ℤ)) : ℝ) *
    ∑ d : Fin n → Bool,
      f (fun i => y i - bit3 (d i)) * b (fun i => y i + bit3 (d i))

/-- Adjoint walk operator `(T_f* u)(v) = E_d[conj(f(v + d)) u(v - d)]`. -/
noncomputable def walkOpAdj {n : ℕ} (f u : (Fin n → ZMod 3) → ℂ)
    (v : Fin n → ZMod 3) : ℂ :=
  ((2 : ℝ) ^ (-(n : ℤ)) : ℝ) *
    ∑ d : Fin n → Bool,
      starRingEnd ℂ (f (fun i => v i + bit3 (d i))) * u (fun i => v i - bit3 (d i))

/-- Pointwise bound `‖walkOp f b y‖ ≤ 1` for 1-bounded inputs. -/
theorem walkOp_bound {n : ℕ} {f b : (Fin n → ZMod 3) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) (y : Fin n → ZMod 3) :
    ‖walkOp f b y‖ ≤ 1 := by
  unfold walkOp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (-(n : ℤ)) *
        ‖∑ d : Fin n → Bool, f (fun i => y i - bit3 (d i)) * b (fun i => y i + bit3 (d i))‖
      ≤ (2 : ℝ) ^ (-(n : ℤ)) *
        ∑ d : Fin n → Bool, ‖f (fun i => y i - bit3 (d i)) * b (fun i => y i + bit3 (d i))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ _d : Fin n → Bool, (1 : ℝ) := by
        gcongr with d
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hb _)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        rw [zpow_neg_nat, inv_mul_cancel₀ (by positivity)]

private lemma levExp_eq_walkOp {n : ℕ} (f g h : (Fin n → ZMod 3) → ℂ) :
    levExp 1 f g h =
      ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ y : Fin n → ZMod 3, g y * walkOp f h y := by
  let ψ : ZMod 3 × Bool ≃ Fin 3 × Fin 2 :=
    { toFun := fun ⟨y, b⟩ =>
        let r : ZMod 3 := y - bit3 b
        (⟨r.val, r.val_lt⟩, if b then 1 else 0)
      invFun := fun ⟨x, d⟩ =>
        let x3 : ZMod 3 := (x : ZMod 3)
        let d3 : ZMod 3 := (d : ZMod 3)
        (x3 + d3, decide (d = 1))
      left_inv := by intro ⟨y, b⟩; fin_cases y <;> cases b <;> decide
      right_inv := by intro ⟨x, d⟩; fin_cases x <;> fin_cases d <;> decide }
  have hatom : ∀ (y : ZMod 3) (b : Bool),
      levAtomPerm 1 (ψ (y, b)) = (y - bit3 b, y, y + bit3 b) := by
    intro y b; fin_cases y <;> cases b <;> decide
  let e : (Fin n → ZMod 3) × (Fin n → Bool) ≃ (Fin n → Fin 3 × Fin 2) :=
    { toFun := fun ⟨y, d⟩ i => ψ (y i, d i)
      invFun := fun ω => (fun i => (ψ.symm (ω i)).1, fun i => (ψ.symm (ω i)).2)
      left_inv := fun ⟨y, d⟩ => by
        apply Prod.ext <;> funext i <;> simp [ψ.symm_apply_apply]
      right_inv := fun ω => funext fun i => ψ.apply_symm_apply (ω i) }
  unfold levExp walkOp
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ (y : Fin n → ZMod 3) (d : Fin n → Bool),
      f (fun i => (levAtomPerm 1 (e (y, d) i)).1) *
      g (fun i => (levAtomPerm 1 (e (y, d) i)).2.1) *
      h (fun i => (levAtomPerm 1 (e (y, d) i)).2.2) =
      g y * (f (fun i => y i - bit3 (d i)) * h (fun i => y i + bit3 (d i))) := by
    intro y d
    have h1 : ∀ i, levAtomPerm 1 (e (y, d) i) = (y i - bit3 (d i), y i, y i + bit3 (d i)) :=
      fun i => hatom (y i) (d i)
    simp_rw [h1]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hcoeff : ((6 : ℝ) ^ (-(n : ℤ)) : ℝ) =
      (3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg_nat, zpow_neg_nat, zpow_neg_nat, ← mul_inv, ← mul_pow]; norm_num
  have hcoeffC : (((6 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) =
      (((3 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
    exact_mod_cast hcoeff
  rw [hcoeffC, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Lower bound on `‖walkOp f h‖₂`: if `l2NormSq g ≤ A` (`0 < A`) and `ε ≤ ‖levExp 1 f g h‖`,
then `ε ^ 2 / A ≤ l2NormSq (walkOp f h)`. -/
theorem walkOp_l2_ge {n : ℕ} {f g h : (Fin n → ZMod 3) → ℂ} {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 < A) (hg : l2NormSq g ≤ A) (hcor : ε ≤ ‖levExp 1 f g h‖) :
    ε ^ 2 / A ≤ l2NormSq (walkOp f h) := by
  rw [levExp_eq_walkOp] at hcor
  have hnorm : ε ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ y : Fin n → ZMod 3, ‖g y‖ * ‖walkOp f h y‖ := by
    calc ε ≤ ‖(((3 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) * ∑ y, g y * walkOp f h y‖ := hcor
      _ = (3 : ℝ) ^ (-(n : ℤ)) * ‖∑ y, g y * walkOp f h y‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ y, ‖g y * walkOp f h y‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (3 : ℝ) ^ (-(n : ℤ)) * ∑ y, ‖g y‖ * ‖walkOp f h y‖ := by
          congr 1; exact Finset.sum_congr rfl fun y _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y : Fin n → ZMod 3 => ‖g y‖) (fun y : Fin n → ZMod 3 => ‖walkOp f h y‖)
  have hsq : ε ^ 2 ≤ l2NormSq g * l2NormSq (walkOp f h) := by
    have h1 := pow_le_pow_left₀ hε hnorm 2
    rw [mul_pow] at h1
    refine h1.trans ?_
    calc ((3 : ℝ) ^ (-(n : ℤ))) ^ 2 * (∑ y, ‖g y‖ * ‖walkOp f h y‖) ^ 2
        ≤ ((3 : ℝ) ^ (-(n : ℤ))) ^ 2 *
          ((∑ y, ‖g y‖ ^ 2) * (∑ y, ‖walkOp f h y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = l2NormSq g * l2NormSq (walkOp f h) := by unfold l2NormSq; ring
  have hmul : ε ^ 2 ≤ A * l2NormSq (walkOp f h) := by
    have hnn : 0 ≤ l2NormSq (walkOp f h) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact hsq.trans (mul_le_mul_of_nonneg_right hg hnn)
  exact (div_le_iff₀ hA).mpr (by linarith)

private lemma walkOp_adjoint {n : ℕ} (f u b : (Fin n → ZMod 3) → ℂ) :
    ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ y : Fin n → ZMod 3, starRingEnd ℂ (u y) * walkOp f b y =
    ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ v : Fin n → ZMod 3, starRingEnd ℂ (walkOpAdj f u v) * b v := by
  unfold walkOp walkOpAdj
  congr 1
  simp only [Finset.mul_sum, map_mul, Complex.conj_ofReal, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ d : Fin n → Bool, ∑ y : Fin n → ZMod 3,
        starRingEnd ℂ (u y) *
          ((((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) *
            (f (fun i => y i - bit3 (d i)) * b (fun i => y i + bit3 (d i))))
      = ∑ d : Fin n → Bool, ∑ v : Fin n → ZMod 3,
          (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) *
          (starRingEnd ℂ (starRingEnd ℂ (f (fun i => v i + bit3 (d i)))) *
            starRingEnd ℂ (u (fun i => v i - bit3 (d i)))) * b v := by
        refine Finset.sum_congr rfl fun d _ => ?_
        let sh : (Fin n → ZMod 3) ≃ (Fin n → ZMod 3) :=
          { toFun := fun v => fun i => v i - bit3 (d i)
            invFun := fun y => fun i => y i + bit3 (d i)
            left_inv := fun v => funext fun i => sub_add_cancel _ _
            right_inv := fun y => funext fun i => add_sub_cancel_right _ _ }
        rw [← Equiv.sum_comp sh]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsub : ∀ i : Fin n, v i - bit3 (d i) - bit3 (d i) = v i + bit3 (d i) := fun i => by
          have : ∀ (x : ZMod 3) (bb : Bool), x - bit3 bb - bit3 bb = x + bit3 bb := by decide
          exact this (v i) (d i)
        have hadd : ∀ i : Fin n, v i - bit3 (d i) + bit3 (d i) = v i :=
          fun i => sub_add_cancel _ _
        change starRingEnd ℂ (u (fun i => v i - bit3 (d i))) *
            ((((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) *
              (f (fun i => v i - bit3 (d i) - bit3 (d i)) *
               b (fun i => v i - bit3 (d i) + bit3 (d i)))) = _
        simp_rw [hsub, hadd, starRingEnd_self_apply]
        ring
    _ = ∑ v : Fin n → ZMod 3, ∑ d : Fin n → Bool,
          (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) *
          (starRingEnd ℂ (starRingEnd ℂ (f (fun i => v i + bit3 (d i)))) *
            starRingEnd ℂ (u (fun i => v i - bit3 (d i)))) * b v := Finset.sum_comm

/-- Three-edge walk lower bound: with `u = walkOp f h`, `l2NormSq g, l2NormSq h ≤ A` (`0 < A`),
and `ε ≤ ‖levExp 1 f g h‖`, `ε ^ 4 / A ^ 3 ≤ Re ⟨u, T T* T h⟩`. -/
theorem walkOp_three_ge {n : ℕ} {f g h : (Fin n → ZMod 3) → ℂ} {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 < A) (hg : l2NormSq g ≤ A) (hh : l2NormSq h ≤ A)
    (hcor : ε ≤ ‖levExp 1 f g h‖) :
    let u := walkOp f h
    ε ^ 4 / A ^ 3 ≤
      (((3 : ℝ) ^ (-(n : ℤ)) : ℝ) *
        ∑ y : Fin n → ZMod 3, starRingEnd ℂ (u y) * walkOp f (walkOpAdj f u) y).re := by
  intro u
  have hnorm_u : ε ^ 2 / A ≤ l2NormSq u := walkOp_l2_ge hε hA hg hcor
  have heq_adj :
      ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) *
        ∑ y : Fin n → ZMod 3, starRingEnd ℂ (u y) * walkOp f (walkOpAdj f u) y =
      ((l2NormSq (walkOpAdj f u) : ℝ) : ℂ) := by
    rw [walkOp_adjoint f u (walkOpAdj f u)]
    unfold l2NormSq
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [heq_adj, Complex.ofReal_re]
  have hu_eq : ((l2NormSq u : ℝ) : ℂ) =
      ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ v, starRingEnd ℂ (walkOpAdj f u v) * h v := by
    rw [← walkOp_adjoint f u h]
    unfold l2NormSq
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hu_le : l2NormSq u ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ v, ‖walkOpAdj f u v‖ * ‖h v‖ := by
    have hn : ‖((l2NormSq u : ℝ) : ℂ)‖ = l2NormSq u := by
      have hnn : 0 ≤ l2NormSq u :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    calc l2NormSq u = ‖((3 : ℝ) ^ (-(n : ℤ)) : ℝ) *
            ∑ v, starRingEnd ℂ (walkOpAdj f u v) * h v‖ := by rw [← hu_eq, hn]
      _ = (3 : ℝ) ^ (-(n : ℤ)) * ‖∑ v, starRingEnd ℂ (walkOpAdj f u v) * h v‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ v, ‖starRingEnd ℂ (walkOpAdj f u v) * h v‖ := by
          gcongr; exact norm_sum_le _ _
      _ = (3 : ℝ) ^ (-(n : ℤ)) * ∑ v, ‖walkOpAdj f u v‖ * ‖h v‖ := by
          congr 1; exact Finset.sum_congr rfl fun v _ => by rw [norm_mul, Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : Fin n → ZMod 3 => ‖walkOpAdj f u v‖) (fun v : Fin n → ZMod 3 => ‖h v‖)
  have hu_nn : 0 ≤ l2NormSq u :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hu_sq : (l2NormSq u) ^ 2 ≤ l2NormSq (walkOpAdj f u) * A := by
    have h1 := pow_le_pow_left₀ hu_nn hu_le 2
    rw [mul_pow] at h1
    refine h1.trans ?_
    calc ((3 : ℝ) ^ (-(n : ℤ))) ^ 2 * (∑ v, ‖walkOpAdj f u v‖ * ‖h v‖) ^ 2
        ≤ ((3 : ℝ) ^ (-(n : ℤ))) ^ 2 *
          ((∑ v, ‖walkOpAdj f u v‖ ^ 2) * (∑ v, ‖h v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = l2NormSq (walkOpAdj f u) * l2NormSq h := by unfold l2NormSq; ring
      _ ≤ l2NormSq (walkOpAdj f u) * A :=
          mul_le_mul_of_nonneg_left hh
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h4 : (ε ^ 2 / A) ^ 2 ≤ (l2NormSq u) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_u 2
  have hfin : (ε ^ 2 / A) ^ 2 ≤ l2NormSq (walkOpAdj f u) * A := h4.trans hu_sq
  rw [div_pow, show (ε ^ 2) ^ 2 = ε ^ 4 by ring] at hfin
  have hdiv : ε ^ 4 / A ^ 2 / A ≤ l2NormSq (walkOpAdj f u) := (div_le_iff₀ hA).mpr hfin
  rwa [div_div, show A ^ 2 * A = A ^ 3 by ring] at hdiv

/-- One-coordinate 3-edge walk step type `(y, d₁, d₂, d₃)` (cardinality `24`). -/
abbrev WalkStep := ZMod 3 × (Bool × Bool × Bool)

/-- Extract `(y, v, w, z, a, c, b)` from a 3-edge walk step `(y, d₁, d₂, d₃)`. -/
def walkTuple (p : WalkStep) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  let y := p.1
  let d₁ := bit3 p.2.1
  let d₂ := bit3 p.2.2.1
  let d₃ := bit3 p.2.2.2
  let a := y - d₁
  let v := y + d₁
  let c := v + d₂
  let w := v - d₂
  let b := w - d₃
  let z := w + d₃
  (y, v, w, z, a, c, b)

/-- First edge label `a` of a 3-edge walk step. -/
def walkA (p : WalkStep) : ZMod 3 := p.1 - bit3 p.2.1
/-- Middle edge label `c` of a 3-edge walk step. -/
def walkC (p : WalkStep) : ZMod 3 := p.1 + bit3 p.2.1 + bit3 p.2.2.1
/-- Third edge label `b` of a 3-edge walk step. -/
def walkB (p : WalkStep) : ZMod 3 := p.1 + bit3 p.2.1 - bit3 p.2.2.1 - bit3 p.2.2.2
/-- Right endpoint `z` of a 3-edge walk step. -/
def walkZ (p : WalkStep) : ZMod 3 := p.1 + bit3 p.2.1 - bit3 p.2.2.1 + bit3 p.2.2.2
/-- Left endpoint `y` of a 3-edge walk step. -/
def walkY (p : WalkStep) : ZMod 3 := p.1

/-- The 3 designated step triples `(false,false,false)`, `(true,false,true)`, `(false,true,false)`
giving 9 designated walks out of 24 (keep rate `3/8`). -/
def isDesigDir (d : Bool × Bool × Bool) : Bool :=
  match d with
  | (false, false, false) => true
  | (true, false, true) => true
  | (false, true, false) => true
  | _ => false

/-- Swap `a ↔ b` on designated walks while leaving `(y, c, z)` fixed; identity otherwise. -/
def walkSwap (p : WalkStep) : WalkStep :=
  match p.2 with
  | (true, false, true) => (p.1, (false, true, false))
  | (false, true, false) => (p.1, (true, false, true))
  | _ => p

/-- There are exactly 24 one-coordinate 3-edge walks. -/
theorem card_walkStep : Fintype.card WalkStep = 24 := by decide

/-- All 24 walk tuples `(y, v, w, z, a, c, b)` are distinct. -/
theorem walkTuple_injective : Function.Injective walkTuple := by
  have h : ∀ p q : WalkStep, (decide (walkTuple p = walkTuple q) = true) → p = q := by
    intro p q; fin_cases p <;> fin_cases q <;> decide
  exact fun p q hpq => h p q (decide_eq_true hpq)

/-- Exactly 3 of the 8 direction triples are designated (keep rate `3/8`). -/
theorem card_desigDir :
    (Finset.univ.filter (fun d : Bool × Bool × Bool => isDesigDir d = true)).card = 3 := by
  decide

/-- Exactly 9 of the 24 walks are designated. -/
theorem card_desigWalk :
    (Finset.univ.filter (fun p : WalkStep => isDesigDir p.2 = true)).card = 9 := by
  decide

/-- `walkTuple` satisfies the original Lev atom law on edges 1, 2 (reversed), and 3. -/
theorem walkTuple_edges_valid (p : WalkStep) :
    let t := walkTuple p
    (∃ q : Fin 3 × Fin 2, levAtom q = (t.2.2.2.2.1, t.1, t.2.1)) ∧
    (∃ q : Fin 3 × Fin 2, levAtom q = (t.2.2.2.2.2.1, t.2.2.1, t.2.1)) ∧
    (∃ q : Fin 3 × Fin 2, levAtom q = (t.2.2.2.2.2.2, t.2.2.1, t.2.2.2.1)) := by
  revert p; decide

/-- The 9 designated walks biject onto `(a, b) ∈ ZMod 3 × ZMod 3`. -/
theorem desigWalk_ab_bijective :
    ∀ a b : ZMod 3,
      (Finset.univ.filter (fun p : WalkStep =>
        isDesigDir p.2 = true ∧ walkA p = a ∧ walkB p = b)).card = 1 := by
  decide

/-- `walkSwap` is an involution preserving `isDesigDir`, `walkY`, `walkC`, `walkZ` and
exchanging `walkA ↔ walkB` on designated walks. -/
theorem walkSwap_props (p : WalkStep) :
    walkSwap (walkSwap p) = p ∧
    isDesigDir (walkSwap p).2 = isDesigDir p.2 ∧
    walkY (walkSwap p) = walkY p ∧
    walkC (walkSwap p) = walkC p ∧
    walkZ (walkSwap p) = walkZ p ∧
    (isDesigDir p.2 = true → walkA (walkSwap p) = walkB p ∧ walkB (walkSwap p) = walkA p) := by
  revert p; decide

/-- Non-designated walks (15 total) have exact marginal count `5` for each value of `a` and `b`. -/
theorem nondesig_marginal_card (r : ZMod 3) :
    (Finset.univ.filter (fun p : WalkStep => isDesigDir p.2 = false ∧ walkA p = r)).card = 5 ∧
    (Finset.univ.filter (fun p : WalkStep => isDesigDir p.2 = false ∧ walkB p = r)).card = 5 := by
  revert r; decide

/-- Exact marginal count `8` for `walkZ` across all 24 walks (uniform on `ZMod 3`). -/
theorem walkZ_marginal_card (r : ZMod 3) :
    (Finset.univ.filter (fun p : WalkStep => walkZ p = r)).card = 8 := by
  revert r; decide

/-- Expansion of `⟨u, T T* T h⟩` as a uniform expectation over `24^n` three-edge walks. -/
theorem walkOp_three_eq_walkExp {n : ℕ} (f u h : (Fin n → ZMod 3) → ℂ) :
    ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) *
      ∑ y : Fin n → ZMod 3, starRingEnd ℂ (u y) * walkOp f (walkOpAdj f (walkOp f h)) y =
    ((24 : ℝ) ^ (-(n : ℤ)) : ℝ) *
      ∑ ω : Fin n → WalkStep,
        starRingEnd ℂ (u (fun i => walkY (ω i))) *
        f (fun i => walkA (ω i)) *
        starRingEnd ℂ (f (fun i => walkC (ω i))) *
        f (fun i => walkB (ω i)) *
        h (fun i => walkZ (ω i)) := by
  let e : (Fin n → ZMod 3) × ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool))) ≃
      (Fin n → WalkStep) :=
    { toFun := fun ⟨y, d₁, d₂, d₃⟩ i => (y i, (d₁ i, d₂ i, d₃ i))
      invFun := fun ω => (fun i => (ω i).1, fun i => (ω i).2.1,
        fun i => (ω i).2.2.1, fun i => (ω i).2.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hsum_e :
      ∑ ω : Fin n → WalkStep,
        starRingEnd ℂ (u (fun i => walkY (ω i))) *
        f (fun i => walkA (ω i)) *
        starRingEnd ℂ (f (fun i => walkC (ω i))) *
        f (fun i => walkB (ω i)) *
        h (fun i => walkZ (ω i)) =
      ∑ p : (Fin n → ZMod 3) × ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool))),
        starRingEnd ℂ (u (fun i => walkY (e p i))) *
        f (fun i => walkA (e p i)) *
        starRingEnd ℂ (f (fun i => walkC (e p i))) *
        f (fun i => walkB (e p i)) *
        h (fun i => walkZ (e p i)) := (Equiv.sum_comp e _).symm
  rw [hsum_e, Fintype.sum_prod_type]
  have h24 : ((24 : ℝ) ^ (-(n : ℤ)) : ℝ) =
      (3 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) *
        (2 : ℝ) ^ (-(n : ℤ)))) := by
    rw [zpow_neg_nat, zpow_neg_nat, zpow_neg_nat,
      ← mul_inv, ← mul_inv, ← mul_inv, ← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  have h24C : (((24 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) =
      (((3 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) * ((((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ))) := by
    exact_mod_cast h24
  rw [h24C, mul_assoc]
  congr 1
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold walkOp walkOpAdj
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  refine Finset.sum_congr rfl fun d₃ _ => ?_
  dsimp only [e, Equiv.coe_fn_mk, walkY, walkA, walkC, walkB, walkZ]
  ring

end BinarySteps.Walk

namespace BinarySteps.Entropy

open Finset Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Tensor products of one-site matrices and their quadratic forms -/

section Tens

variable {ι α β γ : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor product of one-site matrices, acting on functions of words. -/
def tens (A : ι → Matrix α β ℂ) : Matrix (ι → α) (ι → β) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tens_mul [Fintype β] (A : ι → Matrix α β ℂ) (B : ι → Matrix β γ ℂ) :
    tens A * tens B = tens (fun i => A i * B i) := by
  ext x y
  simp only [tens, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib.symm

theorem tens_conjTranspose (A : ι → Matrix α β ℂ) :
    (tens A)ᴴ = tens (fun i => (A i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]

theorem tens_smul (c : ι → ℂ) (A : ι → Matrix α β ℂ) :
    tens (fun i => c i • A i) = (∏ i, c i) • tens A := by
  ext x y
  simp [tens, Finset.prod_mul_distrib]

variable [Fintype α] [DecidableEq α]

theorem exists_factor {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    ∃ C : Matrix α α ℂ, A = Cᴴ * C := by
  open scoped MatrixOrder in
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨C, hC⟩

theorem tens_posSemidef {A : ι → Matrix α α ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (tens A).PosSemidef := by
  choose C hC using fun i => exists_factor (hA i)
  have : tens A = (tens C)ᴴ * tens C := by
    rw [tens_conjTranspose, tens_mul]
    congr 1
    funext i
    exact hC i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem tens_update_sub (A : ι → Matrix α β ℂ) (i : ι) (B : Matrix α β ℂ) :
    tens (Function.update A i B) - tens A = tens (Function.update A i (B - A i)) := by
  ext x y
  have key : ∀ D : Matrix α β ℂ, tens (Function.update A i D) x y =
      D (x i) (y i) * ∏ j ∈ univ.erase i, A j (x j) (y j) := by
    intro D
    unfold tens
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 := key (A i)
  rw [Function.update_eq_self] at h2
  rw [Matrix.sub_apply, key, key, h2, Matrix.sub_apply]
  ring

theorem tens_mono {A B : ι → Matrix α α ℂ} (hA : ∀ i, (A i).PosSemidef)
    (hAB : ∀ i, (B i - A i).PosSemidef) : (tens B - tens A).PosSemidef := by
  have hB : ∀ i, (B i).PosSemidef := fun i => by simpa using (hAB i).add (hA i)
  have key : ∀ s : Finset ι, (tens (fun i => if i ∈ s then B i else A i) - tens A).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (PosSemidef.zero : (0 : Matrix (ι → α) (ι → α) ℂ).PosSemidef)
    | insert i s hi ih =>
      set D : ι → Matrix α α ℂ := fun j => if j ∈ s then B j else A j with hD
      have hDi : D i = A i := by simp [hD, hi]
      have h1 : (fun j => if j ∈ insert i s then B j else A j) = Function.update D i (B i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hD, hj]
      rw [h1]
      have h2 : (tens (Function.update D i (B i)) - tens D).PosSemidef := by
        rw [tens_update_sub, hDi]
        refine tens_posSemidef fun j => ?_
        by_cases hj : j = i
        · subst hj; simpa using hAB j
        · rw [Function.update_of_ne hj]
          simp only [hD]
          split_ifs
          · exact hB j
          · exact hA j
      simpa using h2.add ih
  simpa using key univ

/-- The quadratic form of a matrix. -/
def qf (A : Matrix α α ℂ) (f : α → ℂ) : ℂ := star f ⬝ᵥ (A *ᵥ f)

theorem qf_eq_sum (A : Matrix α α ℂ) (f : α → ℂ) :
    qf A f = ∑ x, ∑ y, star (f x) * A x y * f y := by
  simp only [qf, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

theorem qf_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) (f : α → ℂ) : 0 ≤ qf A f :=
  hA.dotProduct_mulVec_nonneg f

theorem qf_re_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) (f : α → ℂ) : 0 ≤ (qf A f).re :=
  (Complex.nonneg_iff.mp (qf_nonneg hA f)).1

theorem qf_ofReal_re {A : Matrix α α ℂ} (hA : A.PosSemidef) (f : α → ℂ) :
    (((qf A f).re : ℝ) : ℂ) = qf A f :=
  Complex.ext rfl (Complex.nonneg_iff.mp (qf_nonneg hA f)).2

theorem qf_sub (A B : Matrix α α ℂ) (f : α → ℂ) : qf (A - B) f = qf A f - qf B f := by
  simp [qf, Matrix.sub_mulVec, dotProduct_sub]

theorem qf_add (A B : Matrix α α ℂ) (f : α → ℂ) : qf (A + B) f = qf A f + qf B f := by
  simp [qf, Matrix.add_mulVec, dotProduct_add]

theorem qf_smul (c : ℂ) (A : Matrix α α ℂ) (f : α → ℂ) : qf (c • A) f = c * qf A f := by
  simp [qf, Matrix.smul_mulVec, dotProduct_smul]

theorem qf_mono {A B : Matrix α α ℂ} (h : (B - A).PosSemidef) (f : α → ℂ) :
    (qf A f).re ≤ (qf B f).re := by
  have := qf_re_nonneg h f
  rw [qf_sub, Complex.sub_re] at this
  linarith

theorem qf_tens_mono {A B : ι → Matrix α α ℂ} (hA : ∀ i, (A i).PosSemidef)
    (hAB : ∀ i, (B i - A i).PosSemidef) (f : (ι → α) → ℂ) :
    (qf (tens A) f).re ≤ (qf (tens B) f).re := qf_mono (tens_mono hA hAB) f

theorem qf_conjTranspose_mul [Fintype β] (V : Matrix β α ℂ) (f : α → ℂ) :
    qf (Vᴴ * V) f = ((∑ x, ‖(V *ᵥ f) x‖ ^ 2 : ℝ) : ℂ) := by
  unfold qf
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- For a function bounded by one, the form is at most the product of the entry sums. -/
theorem norm_qf_tens_le (A : ι → Matrix α α ℂ) {f : (ι → α) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖qf (tens A) f‖ ≤ ∏ i, ∑ a, ∑ b, ‖A i a b‖ := by
  have h1 : ∏ i, ∑ a, ∑ b, ‖A i a b‖ =
      ∑ x : ι → α, ∑ y : ι → α, ∏ i, ‖A i (x i) (y i)‖ := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun x _ => Fintype.prod_sum _
  rw [h1, qf_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, norm_mul, norm_star, tens, norm_prod]
  have h0 : 0 ≤ ∏ i, ‖A i (x i) (y i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖f x‖ * (∏ i, ‖A i (x i) (y i)‖) * ‖f y‖
      ≤ 1 * (∏ i, ‖A i (x i) (y i)‖) * 1 := by
        gcongr
        · exact hf x
        · exact hf y
    _ = _ := by ring

/-- Two copies of a function on words over the doubled alphabet. -/
def dbl (f : (ι → α) → ℂ) (p : ι → α × α) : ℂ :=
  f (fun i => (p i).1) * f (fun i => (p i).2)

/-- Expansion of a two-copy form whose site matrices are sums of products. -/
theorem qf_tens_dbl {S : Type*} [Fintype S] (O : Matrix (α × α) (α × α) ℂ)
    (c : S → ℂ) (K L : S → Matrix α α ℂ)
    (hO : ∀ p q, O p q = ∑ s, c s * (K s p.1 q.1 * L s p.2 q.2)) (f : (ι → α) → ℂ) :
    qf (tens (fun _ : ι => O)) (dbl f) =
      ∑ σ : ι → S, (∏ i, c (σ i)) *
        (qf (tens (fun i => K (σ i))) f * qf (tens (fun i => L (σ i))) f) := by
  have hp : ∀ p q : ι → α × α, tens (fun _ : ι => O) p q =
      ∑ σ : ι → S, (∏ i, c (σ i)) *
        (tens (fun i => K (σ i)) (fun i => (p i).1) (fun i => (q i).1) *
         tens (fun i => L (σ i)) (fun i => (p i).2) (fun i => (q i).2)) := by
    intro p q
    simp only [tens, hO]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [qf_eq_sum]
  simp_rw [hp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp_rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm.sum_comp
    (fun q => star (dbl f _) * _ * dbl f q), Fintype.sum_prod_type]
  rw [qf_eq_sum, qf_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [dbl, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, star_mul']
  ring

end Tens

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## A two-function inequality for the off-diagonal weighted pair law on three letters -/

theorem sum_zmod3 {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ x, g x = g 0 + g 1 + g 2 := Fin.sum_univ_three g

/-- Pair weights of the nondesignated walks: one on the diagonal and two off it. -/
def pairWt (x y : ZMod 3) : ℝ := if x = y then 1 else 2

theorem pairWt_pos (x y : ZMod 3) : 0 < pairWt x y := by
  unfold pairWt; split_ifs <;> norm_num

theorem quartic_bound (u v w : ℝ) :
    (u + 4 / 3 * (u + v + w)) ^ 4 + (v + 4 / 3 * (u + v + w)) ^ 4 +
      (w + 4 / 3 * (u + v + w)) ^ 4 ≤
    25 / 3 * (u ^ 2 + v ^ 2 + w ^ 2 + 4 / 3 * (u + v + w) ^ 2) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (u + v + w) / 3 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = u - m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v - m := ⟨_, rfl⟩
  have hu : u = m + a := by linarith
  have hv : v = m + b := by linarith
  have hw : w = m - a - b := by linarith
  subst hu hv
  rw [hw]
  set H : ℝ := 2 * (a ^ 2 + a * b + b ^ 2) with hH
  set T : ℝ := -(3 * a * b * (a + b)) with hT
  have hTH : T ^ 2 ≤ 47 / 6 * H ^ 3 := by
    have h1 : 6 * T ^ 2 ≤ H ^ 3 := by
      have : H ^ 3 - 6 * T ^ 2 =
          2 * ((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by
        rw [hH, hT]; ring
      nlinarith [sq_nonneg ((a - b) * (2 * a + b) * (a + 2 * b))]
    nlinarith [sq_nonneg T]
  have hH0 : 0 ≤ H := by rw [hH]; nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have key : 0 ≤ 100 * m ^ 2 * H - 20 * m * T + 47 / 6 * H ^ 2 := by
    rcases hH0.eq_or_lt with h0 | hpos
    · have hT0 : T = 0 := by
        rw [← h0] at hTH
        have : T ^ 2 ≤ 0 := by simpa using hTH
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg T))
      rw [← h0, hT0]; simp
    · have : 0 ≤ H * (100 * m ^ 2 * H - 20 * m * T + 47 / 6 * H ^ 2) := by
        have e : H * (100 * m ^ 2 * H - 20 * m * T + 47 / 6 * H ^ 2) =
          (10 * m * H - T) ^ 2 + (47 / 6 * H ^ 3 - T ^ 2) := by ring
        rw [e]
        exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hTH)
      exact nonneg_of_mul_nonneg_right this hpos
  have e : 25 / 3 * ((m + a) ^ 2 + (m + b) ^ 2 + (m - a - b) ^ 2 +
        4 / 3 * (m + a + (m + b) + (m - a - b)) ^ 2) ^ 2 -
      ((m + a + 4 / 3 * (m + a + (m + b) + (m - a - b))) ^ 4 +
        (m + b + 4 / 3 * (m + a + (m + b) + (m - a - b))) ^ 4 +
        (m - a - b + 4 / 3 * (m + a + (m + b) + (m - a - b))) ^ 4) =
      100 * m ^ 2 * H - 20 * m * T + 47 / 6 * H ^ 2 := by
    rw [hH, hT]; ring
  linarith

theorem holder_cube (α y : ZMod 3 → ℝ) :
    (∑ x, α x ^ 3 * y x) ^ 4 ≤ (∑ x, α x ^ 4) ^ 3 * ∑ x, y x ^ 4 := by
  have h1 : (∑ x, α x ^ 3 * y x) ^ 2 ≤ (∑ x, α x ^ 4) * ∑ x, α x ^ 2 * y x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun x _ => le_of_eq (by ring))
  have h2 : (∑ x, α x ^ 2 * y x ^ 2) ^ 2 ≤ (∑ x, α x ^ 4) * ∑ x, y x ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun x _ => le_of_eq (by ring))
  have hs : 0 ≤ ∑ x, α x ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ x, α x ^ 3 * y x) ^ 4 = ((∑ x, α x ^ 3 * y x) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ x, α x ^ 4) * ∑ x, α x ^ 2 * y x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ x, α x ^ 4) ^ 2 * (∑ x, α x ^ 2 * y x ^ 2) ^ 2 := by ring
    _ ≤ (∑ x, α x ^ 4) ^ 2 * ((∑ x, α x ^ 4) * ∑ x, y x ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- The energy `∑ u² + (4/3)(∑ u)²` of a cube is controlled by the fourth-power mean. -/
theorem cube_energy_le (α : ZMod 3 → ℝ) {P : ℝ}
    (h : ∑ x, α x ^ 4 = 3 * P ^ 4) :
    ∑ x, (α x ^ 3) ^ 2 + 4 / 3 * (∑ x, α x ^ 3) ^ 2 ≤ 15 * P ^ 6 := by
  set Φ := ∑ x, (α x ^ 3) ^ 2 + 4 / 3 * (∑ x, α x ^ 3) ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  have h1 := holder_cube α (fun x => α x ^ 3 + 4 / 3 * ∑ z, α z ^ 3)
  have h2 : ∑ x, α x ^ 3 * (α x ^ 3 + 4 / 3 * ∑ z, α z ^ 3) = Φ := by
    rw [hΦ]; simp only [sum_zmod3]; ring
  have h3 : ∑ x, (α x ^ 3 + 4 / 3 * ∑ z, α z ^ 3) ^ 4 ≤ 25 / 3 * Φ ^ 2 := by
    have := quartic_bound (α 0 ^ 3) (α 1 ^ 3) (α 2 ^ 3)
    rw [hΦ]; simp only [sum_zmod3]; exact this
  rw [h2, h] at h1
  have h4 : Φ ^ 4 ≤ (15 * P ^ 6) ^ 2 * Φ ^ 2 := by
    calc Φ ^ 4 ≤ (3 * P ^ 4) ^ 3 * _ := h1
      _ ≤ (3 * P ^ 4) ^ 3 * (25 / 3 * Φ ^ 2) := by gcongr
      _ = _ := by ring
  rcases hΦ0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have h5 : Φ ^ 2 ≤ (15 * P ^ 6) ^ 2 := by
      have : Φ ^ 2 * Φ ^ 2 ≤ (15 * P ^ 6) ^ 2 * Φ ^ 2 := by
        calc _ = Φ ^ 4 := by ring
          _ ≤ _ := h4
      exact le_of_mul_le_mul_right this (by positivity)
    exact (pow_le_pow_iff_left₀ hΦ0 (by positivity) two_ne_zero).mp h5

theorem hyper_site (α β : ZMod 3 → ℝ) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hα : ∑ x, α x ^ 4 = 3 * P ^ 4) (hβ : ∑ x, β x ^ 4 = 3 * Q ^ 4) :
    ∑ x, ∑ y, pairWt x y * (α x ^ 3 * β y ^ 3) ≤ 15 * (P ^ 3 * Q ^ 3) := by
  have zero_of : ∀ (γ : ZMod 3 → ℝ), ∑ x, γ x ^ 4 = 3 * (0 : ℝ) ^ 4 → ∀ x, γ x = 0 := by
    intro γ h x
    have h' : ∑ x, γ x ^ 4 = 0 := by simpa using h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h' x (mem_univ x)
    simpa using this
  rcases hP.eq_or_lt with h0 | hP'
  · subst h0
    simp [zero_of α hα]
  rcases hQ.eq_or_lt with h0 | hQ'
  · subst h0
    simp [zero_of β hβ]
  have h1 := cube_energy_le α hα
  have h2 := cube_energy_le β hβ
  have hprod : 0 < P ^ 3 * Q ^ 3 := by positivity
  set U : ZMod 3 → ℝ := fun x => Q ^ 3 * α x ^ 3 with hU
  set V : ZMod 3 → ℝ := fun x => P ^ 3 * β x ^ 3 with hV
  have h3 : 2 * ∑ x, ∑ y, pairWt x y * (U x * V y) ≤
      (∑ x, U x ^ 2 + 4 / 3 * (∑ x, U x) ^ 2) + (∑ x, V x ^ 2 + 4 / 3 * (∑ x, V x) ^ 2) := by
    have hw : ∀ x y : ZMod 3, pairWt x y = 2 - if x = y then 1 else 0 := by
      intro x y; unfold pairWt; split_ifs <;> norm_num
    have e : ∑ x, ∑ y, pairWt x y * (U x * V y) =
        2 * (∑ x, U x) * (∑ x, V x) - ∑ x, U x * V x := by
      simp_rw [hw, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      · simp
    rw [e]
    simp only [sum_zmod3]
    nlinarith [sq_nonneg (U 0 + V 0), sq_nonneg (U 1 + V 1), sq_nonneg (U 2 + V 2),
      sq_nonneg (U 0 + U 1 + U 2 - (V 0 + V 1 + V 2)),
      sq_nonneg (U 0 + V 0 - U 1 - V 1), sq_nonneg (U 0 + V 0 - U 2 - V 2),
      sq_nonneg (U 1 + V 1 - U 2 - V 2)]
  have e1 : ∑ x, U x ^ 2 + 4 / 3 * (∑ x, U x) ^ 2 =
      Q ^ 6 * (∑ x, (α x ^ 3) ^ 2 + 4 / 3 * (∑ x, α x ^ 3) ^ 2) := by
    simp only [hU, sum_zmod3]; ring
  have e2 : ∑ x, V x ^ 2 + 4 / 3 * (∑ x, V x) ^ 2 =
      P ^ 6 * (∑ x, (β x ^ 3) ^ 2 + 4 / 3 * (∑ x, β x ^ 3) ^ 2) := by
    simp only [hV, sum_zmod3]; ring
  have e3 : ∑ x, ∑ y, pairWt x y * (U x * V y) =
      (P ^ 3 * Q ^ 3) * ∑ x, ∑ y, pairWt x y * (α x ^ 3 * β y ^ 3) := by
    simp only [hU, hV, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1, e2, e3] at h3
  have h4 : Q ^ 6 * (∑ x, (α x ^ 3) ^ 2 + 4 / 3 * (∑ x, α x ^ 3) ^ 2) ≤ Q ^ 6 * (15 * P ^ 6) := by
    gcongr
  have h5 : P ^ 6 * (∑ x, (β x ^ 3) ^ 2 + 4 / 3 * (∑ x, β x ^ 3) ^ 2) ≤ P ^ 6 * (15 * Q ^ 6) := by
    gcongr
  have h6 : (P ^ 3 * Q ^ 3) * ∑ x, ∑ y, pairWt x y * (α x ^ 3 * β y ^ 3) ≤
      (P ^ 3 * Q ^ 3) * (15 * (P ^ 3 * Q ^ 3)) := by nlinarith
  exact le_of_mul_le_mul_left h6 hprod

theorem hyper_pow : ∀ (n : ℕ) (α β : (Fin n → ZMod 3) → ℝ) {P Q : ℝ}, 0 ≤ P → 0 ≤ Q →
    ∑ x, α x ^ 4 = 3 ^ n * P ^ 4 → ∑ x, β x ^ 4 = 3 ^ n * Q ^ 4 →
    ∑ x, ∑ y, (∏ i, pairWt (x i) (y i)) * (α x ^ 3 * β y ^ 3) ≤ 15 ^ n * (P ^ 3 * Q ^ 3) := by
  intro n
  induction n with
  | zero =>
    intro α β P Q hP hQ hα hβ
    simp only [Fintype.sum_unique, pow_zero, one_mul, univ_eq_empty, prod_empty] at hα hβ ⊢
    have key : ∀ (c R : ℝ), 0 ≤ R → c ^ 4 = R ^ 4 → |c| = R := by
      intro c R hR h
      refine (pow_left_inj₀ (abs_nonneg c) hR (n := 4) (by norm_num)).mp ?_
      rw [← h]
      exact Even.pow_abs (⟨2, rfl⟩ : Even 4) c
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, abs_pow, abs_pow, key _ _ hP hα, key _ _ hQ hβ]
  | succ n ih =>
    intro α β P Q hP hQ hα hβ
    have split : ∀ g : (Fin (n + 1) → ZMod 3) → ℝ,
        ∑ x, g x = ∑ a : ZMod 3, ∑ x : Fin n → ZMod 3, g (Fin.cons a x) := by
      intro g
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
      rfl
    have root : ∀ γ : (Fin (n + 1) → ZMod 3) → ℝ, ∃ p : ZMod 3 → ℝ, (∀ a, 0 ≤ p a) ∧
        ∀ a, ∑ x : Fin n → ZMod 3, γ (Fin.cons a x) ^ 4 = 3 ^ n * p a ^ 4 := by
      intro γ
      refine ⟨fun a => √(√((∑ x : Fin n → ZMod 3, γ (Fin.cons a x) ^ 4) / 3 ^ n)),
        fun a => Real.sqrt_nonneg _, fun a => ?_⟩
      have h0 : 0 ≤ (∑ x : Fin n → ZMod 3, γ (Fin.cons a x) ^ 4) / 3 ^ n :=
        div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have : √(√((∑ x : Fin n → ZMod 3, γ (Fin.cons a x) ^ 4) / 3 ^ n)) ^ 4 =
          (∑ x : Fin n → ZMod 3, γ (Fin.cons a x) ^ 4) / 3 ^ n := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
      rw [this]
      field_simp
    obtain ⟨p, hp0, hp⟩ := root α
    obtain ⟨q, hq0, hq⟩ := root β
    have hpP : ∑ a, p a ^ 4 = 3 * P ^ 4 := by
      rw [split] at hα
      simp_rw [hp, ← Finset.mul_sum] at hα
      have h3 : (0 : ℝ) < 3 ^ n := by positivity
      apply mul_left_cancel₀ h3.ne'
      rw [hα]; ring
    have hqQ : ∑ a, q a ^ 4 = 3 * Q ^ 4 := by
      rw [split] at hβ
      simp_rw [hq, ← Finset.mul_sum] at hβ
      have h3 : (0 : ℝ) < 3 ^ n := by positivity
      apply mul_left_cancel₀ h3.ne'
      rw [hβ]; ring
    rw [split]
    simp_rw [split]
    calc ∑ a : ZMod 3, ∑ x : Fin n → ZMod 3, ∑ b : ZMod 3, ∑ y : Fin n → ZMod 3,
          (∏ i, pairWt ((Fin.cons a x : Fin (n + 1) → ZMod 3) i)
            ((Fin.cons b y : Fin (n + 1) → ZMod 3) i)) *
            (α (Fin.cons a x) ^ 3 * β (Fin.cons b y) ^ 3)
        = ∑ a : ZMod 3, ∑ b : ZMod 3, pairWt a b * ∑ x : Fin n → ZMod 3, ∑ y : Fin n → ZMod 3,
            (∏ i, pairWt (x i) (y i)) * (α (Fin.cons a x) ^ 3 * β (Fin.cons b y) ^ 3) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.mul_sum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
      _ ≤ ∑ a : ZMod 3, ∑ b : ZMod 3, pairWt a b * (15 ^ n * (p a ^ 3 * q b ^ 3)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_left
            (ih (fun x => α (Fin.cons a x)) (fun y => β (Fin.cons b y)) (hp0 a) (hq0 b)
              (hp a) (hq b)) (pairWt_pos a b).le
      _ = 15 ^ n * ∑ a : ZMod 3, ∑ b : ZMod 3, pairWt a b * (p a ^ 3 * q b ^ 3) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ ≤ 15 ^ n * (15 * (P ^ 3 * Q ^ 3)) := by
          have := hyper_site p q hP hQ hpP hqQ
          gcongr
      _ = _ := by ring

/-- For nonnegative `a`, the correlated second moment is at most the first moment times the
square root of the uniform second moment, stated without roots. -/
theorem hyper_sq {n : ℕ} (a : (Fin n → ZMod 3) → ℝ) (ha : ∀ x, 0 ≤ a x) :
    (∑ x, ∑ y, (∏ i, pairWt (x i) (y i)) * (a x * a y)) ^ 2 ≤
      225 ^ n * (((∑ x, a x) / 3 ^ n) ^ 2 * ((∑ x, a x ^ 2) / 3 ^ n)) := by
  set α : (Fin n → ZMod 3) → ℝ := fun x => a x ^ ((1 : ℝ) / 3) with hα
  have hα0 : ∀ x, 0 ≤ α x := fun x => Real.rpow_nonneg (ha x) _
  have hα3 : ∀ x, α x ^ 3 = a x := fun x => by
    rw [hα]; simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha x)]
    norm_num
  set S4 := ∑ x, α x ^ 4 with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun x _ => pow_nonneg (hα0 x) _
  set P := √(√(S4 / 3 ^ n)) with hP
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP4 : P ^ 4 = S4 / 3 ^ n := by
    rw [hP, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hS : S4 = 3 ^ n * P ^ 4 := by rw [hP4]; field_simp
  have h1 := hyper_pow n α α hP0 hP0 hS hS
  simp_rw [hα3] at h1
  have hnn : 0 ≤ ∑ x, ∑ y, (∏ i, pairWt (x i) (y i)) * (a x * a y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => (pairWt_pos _ _).le) (mul_nonneg (ha x) (ha y))
  have h2 := pow_le_pow_left₀ hnn h1 2
  refine h2.trans ?_
  have e : (15 ^ n * (P ^ 3 * P ^ 3)) ^ 2 = 225 ^ n * (P ^ 4) ^ 3 := by
    have : (225 : ℝ) ^ n = (15 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [this]; ring
  rw [e, hP4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hS3 : ∑ x, a x = ∑ x, α x ^ 3 := Finset.sum_congr rfl fun x _ => (hα3 x).symm
  have hS6 : ∑ x, a x ^ 2 = ∑ x, α x ^ 6 :=
    Finset.sum_congr rfl fun x _ => by rw [← hα3 x]; ring
  rw [hS3, hS6]
  set S3 := ∑ x, α x ^ 3
  set S5 := ∑ x, α x ^ 5 with hS5
  set S6 := ∑ x, α x ^ 6
  have c1 : S4 ^ 2 ≤ S3 * S5 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => pow_nonneg (hα0 x) _)
      (fun x _ => pow_nonneg (hα0 x) _) (fun x _ => le_of_eq (by ring))
  have c2 : S5 ^ 2 ≤ S4 * S6 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => pow_nonneg (hα0 x) _)
      (fun x _ => pow_nonneg (hα0 x) _) (fun x _ => le_of_eq (by ring))
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun x _ => pow_nonneg (hα0 x) _
  have hS60 : 0 ≤ S6 := Finset.sum_nonneg fun x _ => pow_nonneg (hα0 x) _
  have c3 : S4 ^ 3 ≤ S3 ^ 2 * S6 := by
    rcases hS40.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow three_ne_zero]; exact mul_nonneg (sq_nonneg _) hS60
    · have : S4 * S4 ^ 3 ≤ S4 * (S3 ^ 2 * S6) := by
        calc S4 * S4 ^ 3 = (S4 ^ 2) ^ 2 := by ring
          _ ≤ (S3 * S5) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
          _ = S3 ^ 2 * S5 ^ 2 := by ring
          _ ≤ S3 ^ 2 * (S4 * S6) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hpos
  have h3 : (0 : ℝ) < (3 ^ n) ^ 3 := by positivity
  calc (S4 / 3 ^ n) ^ 3 = S4 ^ 3 / (3 ^ n) ^ 3 := by rw [div_pow]
    _ ≤ S3 ^ 2 * S6 / (3 ^ n) ^ 3 := by gcongr
    _ = _ := by field_simp

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix
open BinarySteps BinarySteps.Walk
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

theorem mul_unit_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- The one-site two-copy matrix of the walk. -/
noncomputable def walkSite : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ := fun p q =>
  (if p = q then (pairWt p.1 p.2 : ℂ) else 0) +
    ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) / 2

/-- The one-site partial swap `(13 I + 3 S) / 16`, that is `(5/8) I + (3/8) (I + S) / 2`. -/
noncomputable def swapMix : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ := fun p q =>
  (13 / 16) * (if p = q then 1 else 0) + (3 / 16) * (if p = q.swap then 1 else 0)

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix
open BinarySteps BinarySteps.Walk
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## The three-edge walk as a two-copy quadratic form -/

/-- Outer labels of a walk step. -/
def walkAB (w : WalkStep) : ZMod 3 × ZMod 3 := (walkA w, walkB w)

/-- Averaging over the exchange of outer labels on designated steps. -/
noncomputable def swStep (w w' : WalkStep) : ℂ :=
  ((if w = w' then 1 else 0) + (if walkSwap w = w' then 1 else 0)) / 2

/-- The averaged label matrix. -/
noncomputable def symV : Matrix WalkStep (ZMod 3 × ZMod 3) ℂ := fun w p =>
  ((if walkAB w = p then 1 else 0) + (if walkAB (walkSwap w) = p then 1 else 0)) / 2

/-- The matrix reading the outer labels of a walk step. -/
def labP : Matrix WalkStep (ZMod 3 × ZMod 3) ℂ := fun w p => if walkAB w = p then 1 else 0

theorem symV_gram : symVᴴ * symV = walkSite := by
  have h : ∀ p q : ZMod 3 × ZMod 3, (∑ w : WalkStep,
      ((if walkAB w = p then 1 else 0) + (if walkAB (walkSwap w) = p then 1 else 0)) *
      ((if walkAB w = q then 1 else 0) + (if walkAB (walkSwap w) = q then 1 else 0)) : ℤ) =
      (if p = q then (if p.1 = p.2 then 4 else 8) else 0) +
        2 * ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) := by
    decide +kernel
  ext p q
  have h' := congrArg (Int.cast : ℤ → ℂ) (h p q)
  push_cast at h'
  rw [Matrix.mul_apply]
  have e : ∀ w : WalkStep, symVᴴ p w * symV w q =
      (((if walkAB w = p then 1 else 0) + (if walkAB (walkSwap w) = p then 1 else 0)) *
      ((if walkAB w = q then 1 else 0) + (if walkAB (walkSwap w) = q then 1 else 0))) / 4 := by
    intro w
    have : star (symV w p) = symV w p := by
      unfold symV; split_ifs <;> simp
    rw [Matrix.conjTranspose_apply, this]
    unfold symV; ring
  rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, h']
  unfold walkSite pairWt
  split_ifs <;> push_cast <;> ring

theorem symV_factor :
    symV = (Matrix.of swStep : Matrix WalkStep WalkStep ℂ) * labP := by
  ext w p
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, labP, swStep, add_div, add_mul, Finset.sum_add_distrib, ite_div,
    ite_mul,
    zero_div, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold symV
  split_ifs <;> ring

theorem swStep_col (w' : WalkStep) : ∑ w, swStep w w' = 1 := by
  have h2 : ∀ w, (walkSwap w = w') ↔ (w = walkSwap w') := by
    intro w
    constructor
    · intro h; rw [← h, (walkSwap_props w).1]
    · intro h; rw [h, (walkSwap_props w').1]
  simp only [swStep, h2, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  norm_num

theorem swStep_support {w w' : WalkStep} (h : swStep w w' ≠ 0) :
    walkY w = walkY w' ∧ walkC w = walkC w' ∧ walkZ w = walkZ w' := by
  by_cases h1 : w = w'
  · subst h1; exact ⟨rfl, rfl, rfl⟩
  · by_cases h2 : walkSwap w = w'
    · subst h2
      have := walkSwap_props w
      exact ⟨this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.1.symm⟩
    · exact absurd (by simp [swStep, h1, h2]) h

theorem tens_walkAB_mulVec {n : ℕ} (F : (Fin n → ZMod 3 × ZMod 3) → ℂ) (ω : Fin n → WalkStep) :
    (tens (fun _ : Fin n => labP) *ᵥ F) ω = F (fun i => walkAB (ω i)) := by
  simp only [mulVec, dotProduct, tens, labP]
  rw [Finset.sum_eq_single (fun i => walkAB (ω i))]
  · simp
  · intro p _ hp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    rw [Finset.prod_eq_zero (mem_univ i) (ite_eq_right fun h => hi h.symm), zero_mul]
  · intro h; exact absurd (mem_univ _) h

theorem walk_sum_sym {n : ℕ} (F : (Fin n → ZMod 3 × ZMod 3) → ℂ) (H : (Fin n → WalkStep) → ℂ)
    (hH : ∀ ω ω', (∀ i, walkY (ω i) = walkY (ω' i) ∧ walkC (ω i) = walkC (ω' i) ∧
      walkZ (ω i) = walkZ (ω' i)) → H ω = H ω') :
    ∑ ω, H ω * F (fun i => walkAB (ω i)) =
      ∑ ω, H ω * (tens (fun _ : Fin n => symV) *ᵥ F) ω := by
  have h1 : tens (fun _ : Fin n => symV) =
      tens (fun _ : Fin n => (Matrix.of swStep : Matrix WalkStep WalkStep ℂ)) *
      tens (fun _ : Fin n => labP) := by
    rw [tens_mul, ← symV_factor]
  rw [h1, ← mulVec_mulVec]
  have h2 : ∀ ω, (tens (fun _ : Fin n => (Matrix.of swStep : Matrix WalkStep WalkStep ℂ)) *ᵥ
      (tens (fun _ : Fin n => labP) *ᵥ F)) ω =
      ∑ ω' : Fin n → WalkStep, (∏ i, swStep (ω i) (ω' i)) * F (fun i => walkAB (ω' i)) := by
    intro ω
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    congr 1
    exact tens_walkAB_mulVec F ω'
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have h3 : ∀ ω, H ω * ((∏ i, swStep (ω i) (ω' i)) * F (fun i => walkAB (ω' i))) =
      (H ω' * F (fun i => walkAB (ω' i))) * ∏ i, swStep (ω i) (ω' i) := by
    intro ω
    by_cases h0 : ∏ i, swStep (ω i) (ω' i) = 0
    · rw [h0]; ring
    · rw [hH ω ω' fun i => swStep_support (Finset.prod_ne_zero_iff.mp h0 i (mem_univ i))]
      ring
  simp_rw [h3, ← Finset.mul_sum]
  have h4 : ∑ ω : Fin n → WalkStep, ∏ i, swStep (ω i) (ω' i) = 1 := by
    rw [← Fintype.prod_sum (fun i w => swStep w (ω' i))]
    simp [swStep_col]
  rw [h4, mul_one]

/-- Cauchy–Schwarz over the 24-point walk, retaining both outer words. -/
theorem walk_form_ge {n : ℕ} (f u h : (Fin n → ZMod 3) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ‖∑ ω : Fin n → WalkStep,
        starRingEnd ℂ (u (fun i => walkY (ω i))) *
        f (fun i => walkA (ω i)) *
        starRingEnd ℂ (f (fun i => walkC (ω i))) *
        f (fun i => walkB (ω i)) *
        h (fun i => walkZ (ω i))‖ ^ 2 ≤
      24 ^ n * (qf (tens (fun _ : Fin n => walkSite)) (dbl f)).re := by
  set H : (Fin n → WalkStep) → ℂ := fun ω => starRingEnd ℂ (u (fun i => walkY (ω i))) *
    starRingEnd ℂ (f (fun i => walkC (ω i))) * h (fun i => walkZ (ω i)) with hH
  have hHb : ∀ ω, ‖H ω‖ ≤ 1 := by
    intro ω
    simp only [hH, norm_mul, Complex.norm_conj]
    exact mul_unit_le (mul_unit_le (hu _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hh _)
  have e1 : ∑ ω : Fin n → WalkStep,
        starRingEnd ℂ (u (fun i => walkY (ω i))) *
        f (fun i => walkA (ω i)) *
        starRingEnd ℂ (f (fun i => walkC (ω i))) *
        f (fun i => walkB (ω i)) *
        h (fun i => walkZ (ω i)) =
      ∑ ω, H ω * (tens (fun _ : Fin n => symV) *ᵥ dbl f) ω := by
    rw [← walk_sum_sym]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [hH, dbl, walkAB]; ring
    · intro ω ω' hk
      simp only [hH]
      rw [funext fun i => (hk i).1, funext fun i => (hk i).2.1, funext fun i => (hk i).2.2]
  rw [e1]
  set G := tens (fun _ : Fin n => symV) *ᵥ dbl f with hG
  have e2 : (qf (tens (fun _ : Fin n => walkSite)) (dbl f)).re = ∑ ω, ‖G ω‖ ^ 2 := by
    rw [← symV_gram, ← tens_mul, ← tens_conjTranspose, qf_conjTranspose_mul, Complex.ofReal_re]
  rw [e2]
  have h1 : ‖∑ ω, H ω * G ω‖ ≤ ∑ ω, ‖G ω‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hHb ω)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n → WalkStep)))
    (f := fun ω => ‖G ω‖)
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [Finset.card_univ, Fintype.card_fun, card_walkStep, Fintype.card_fin]
  push_cast; rfl

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix
open BinarySteps BinarySteps.Walk
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Rank-one decomposition of the walk form -/

/-- Outcomes of the one-site measurement: a letter is revealed, or a vector of
eighth-weighted fourth roots is applied. -/
abbrev Outc := Option (ZMod 3 → Fin 8)

/-- Weights of the outcomes. -/
noncomputable def outWt : Outc → ℝ
  | none => 1
  | some _ => 1 / 3840

theorem outWt_nonneg (s : Outc) : 0 ≤ outWt s := by
  cases s <;> norm_num [outWt]

/-- The rank-one effects of the outcomes. -/
noncomputable def outK : Outc → ZMod 3 → Matrix (ZMod 3) (ZMod 3) ℂ
  | none, A => vecMulVec (Pi.single A 1) (star (Pi.single A 1))
  | some w, _ => vecMulVec (fun a => rk8 (w a)) (star fun a => rk8 (w a))

theorem outK_posSemidef (s : Outc) (A : ZMod 3) : (outK s A).PosSemidef := by
  cases s <;> exact posSemidef_vecMulVec_self_star _

theorem outK_none (A a b : ZMod 3) :
    outK none A a b = if a = A ∧ b = A then 1 else 0 := by
  simp only [outK, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-! ### Moments of the two-copy form -/

private lemma rk8_sum_one : ∑ k : Fin 8, rk8 k = 0 := by
  rw [Fin.sum_univ_eight]; simp [rk8]

private lemma rk8_sum_conj : ∑ k : Fin 8, starRingEnd ℂ (rk8 k) = 0 := by
  rw [Fin.sum_univ_eight]; simp [rk8]

private lemma rk8_sum_sq : ∑ k : Fin 8, rk8 k * rk8 k = 0 := by
  rw [Fin.sum_univ_eight]; simp [rk8]

private lemma rk8_sum_conj_sq :
    ∑ k : Fin 8, starRingEnd ℂ (rk8 k) * starRingEnd ℂ (rk8 k) = 0 := by
  rw [Fin.sum_univ_eight]; simp [rk8]

private lemma rk8_sum_mul_conj : ∑ k : Fin 8, rk8 k * starRingEnd ℂ (rk8 k) = 4 := by
  rw [Fin.sum_univ_eight]; simp [rk8]; norm_num

private lemma rk8_sum_fourth :
    ∑ k : Fin 8, rk8 k * rk8 k * starRingEnd ℂ (rk8 k) * starRingEnd ℂ (rk8 k) = 4 := by
  rw [Fin.sum_univ_eight]; simp [rk8]; norm_num

private lemma sum_rk8_single (a b c d : ZMod 3) :
    ∑ v : ZMod 3 → Fin 8,
      rk8 (v a) * rk8 (v b) * starRingEnd ℂ (rk8 (v c)) * starRingEnd ℂ (rk8 (v d)) =
    ((128 : ℝ) : ℂ) *
      ((if a = c ∧ b = d then (1 : ℂ) else 0) +
       (if a = d ∧ b = c then (1 : ℂ) else 0)) := by
  have hprod : ∀ x y z w : ZMod 3,
      ∑ v : ZMod 3 → Fin 8,
        rk8 (v x) * rk8 (v y) * starRingEnd ℂ (rk8 (v z)) * starRingEnd ℂ (rk8 (v w)) =
      ∏ r : ZMod 3, ∑ k : Fin 8,
        (if x = r then rk8 k else 1) *
        (if y = r then rk8 k else 1) *
        (if z = r then starRingEnd ℂ (rk8 k) else 1) *
        (if w = r then starRingEnd ℂ (rk8 k) else 1) := by
    intro x y z w
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hprod]
  have h8 : ∑ _k : Fin 8, (1 : ℂ) = 8 := by simp
  let wt (bx by_ bz bw : Bool) : ℕ :=
    match bx, by_, bz, bw with
    | false, false, false, false => 8
    | true,  false, true,  false => 4
    | true,  false, false, true  => 4
    | false, true,  true,  false => 4
    | false, true,  false, true  => 4
    | true,  true,  true,  true  => 4
    | _, _, _, _ => 0
  have heval : ∀ (bx by_ bz bw : Bool),
      ∑ k : Fin 8,
        (if bx then rk8 k else 1) * (if by_ then rk8 k else 1) *
        (if bz then starRingEnd ℂ (rk8 k) else 1) *
        (if bw then starRingEnd ℂ (rk8 k) else 1) = (wt bx by_ bz bw : ℂ) := by
    intro bx by_ bz bw
    cases bx <;> cases by_ <;> cases bz <;> cases bw
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, wt, Nat.cast_ofNat,
      Nat.cast_zero]
    · exact h8
    · exact rk8_sum_conj
    · exact rk8_sum_conj
    · exact rk8_sum_conj_sq
    · exact rk8_sum_one
    · exact rk8_sum_mul_conj
    · exact rk8_sum_mul_conj
    · rw [Fin.sum_univ_eight]; simp [rk8]
    · exact rk8_sum_one
    · exact rk8_sum_mul_conj
    · exact rk8_sum_mul_conj
    · rw [Fin.sum_univ_eight]; simp [rk8]
    · exact rk8_sum_sq
    · rw [Fin.sum_univ_eight]; simp [rk8]
    · rw [Fin.sum_univ_eight]; simp [rk8]
    · exact rk8_sum_fourth
  have hcongr :
      ∏ r : ZMod 3, ∑ k : Fin 8,
        (if a = r then rk8 k else 1) * (if b = r then rk8 k else 1) *
        (if c = r then starRingEnd ℂ (rk8 k) else 1) *
        (if d = r then starRingEnd ℂ (rk8 k) else 1) =
      (((∏ r : ZMod 3, wt (decide (a = r)) (decide (b = r))
        (decide (c = r)) (decide (d = r)) : ℕ) : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun r _ => by
      simpa only [decide_eq_true_eq] using heval (decide (a = r)) (decide (b = r))
        (decide (c = r)) (decide (d = r))
  rw [hcongr]
  have hnat : ∀ p q r s : ZMod 3,
      ∏ t : ZMod 3, wt (decide (p = t)) (decide (q = t)) (decide (r = t)) (decide (s = t)) =
      128 * ((if p = r ∧ q = s then 1 else 0) + (if p = s ∧ q = r then 1 else 0)) := by
    decide
  rw [hnat a b c d]
  push_cast
  congr 1; congr 1 <;> split_ifs <;> rfl

theorem outK_some_sum (p q : ZMod 3 × ZMod 3) (A B : ZMod 3) :
    ∑ w : ZMod 3 → Fin 8, outK (some w) A p.1 q.1 * outK (some w) B p.2 q.2 =
      128 * ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) := by
  have h := sum_rk8_single p.1 p.2 q.1 q.2
  have e : ∀ w : ZMod 3 → Fin 8, outK (some w) A p.1 q.1 * outK (some w) B p.2 q.2 =
      rk8 (w p.1) * rk8 (w p.2) * starRingEnd ℂ (rk8 (w q.1)) * starRingEnd ℂ (rk8 (w q.2)) := by
    intro w
    simp only [outK, vecMulVec_apply, Pi.star_apply, Complex.star_def]
    ring
  rw [Finset.sum_congr rfl fun w _ => e w, h]
  have e1 : (p.1 = q.1 ∧ p.2 = q.2) ↔ p = q := Prod.ext_iff.symm
  have e2 : (p.1 = q.2 ∧ p.2 = q.1) ↔ p = q.swap := by
    rw [Prod.ext_iff]; rfl
  simp only [e1, e2]
  push_cast; rfl

theorem sum_pairWt : ∑ x : ZMod 3, ∑ y : ZMod 3, pairWt x y = 15 := by
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  simp only [sum_zmod3, pairWt, ite_eq_right h01, ite_eq_right h02, ite_eq_right h12,
    ite_eq_right h01.symm,
    ite_eq_right h02.symm, ite_eq_right h12.symm, ite_true]
  norm_num

/-- Expansion of `walkSite` in correlated pairs of effects. -/
theorem walkSite_expand (p q : ZMod 3 × ZMod 3) :
    walkSite p q = ∑ s : Outc × ZMod 3 × ZMod 3,
      ((outWt s.1 * pairWt s.2.1 s.2.2 : ℝ) : ℂ) *
        (outK s.1 s.2.1 p.1 q.1 * outK s.1 s.2.2 p.2 q.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have h1 : ∑ y : ZMod 3 × ZMod 3, ((outWt none * pairWt y.1 y.2 : ℝ) : ℂ) *
      (outK none y.1 p.1 q.1 * outK none y.2 p.2 q.2) =
      if p = q then (pairWt p.1 p.2 : ℂ) else 0 := by
    rw [Finset.sum_eq_single p]
    · simp only [outK_none, outWt, one_mul, true_and]
      by_cases h : p = q
      · subst h; simp
      · rw [ite_eq_right h]
        have : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
        by_cases h1 : q.1 = p.1
        · have h2 : q.2 ≠ p.2 := fun h2 => this ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    · intro y _ hy
      simp only [outK_none]
      have : ¬ (p.1 = y.1 ∧ p.2 = y.2) := fun h' => hy (Prod.ext h'.1.symm h'.2.symm)
      by_cases h1 : p.1 = y.1
      · have h2 : p.2 ≠ y.2 := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ w : ZMod 3 → Fin 8, ∑ y : ZMod 3 × ZMod 3,
      ((outWt (some w) * pairWt y.1 y.2 : ℝ) : ℂ) *
      (outK (some w) y.1 p.1 q.1 * outK (some w) y.2 p.2 q.2) =
      ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) / 2 := by
    rw [Finset.sum_comm]
    simp only [outWt]
    simp_rw [← Finset.mul_sum, outK_some_sum, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    have : ∑ x : ZMod 3, ∑ y : ZMod 3, ((1 / 3840 * pairWt x y : ℝ) : ℂ) = 1 / 256 := by
      simp_rw [← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [sum_pairWt]; push_cast; norm_num
    rw [this]; ring
  rw [h1, h2]
  rfl

/-- Independent resampling replaces the pair weights by the uniform ones. -/
theorem swapMix_expand (p q : ZMod 3 × ZMod 3) :
    (8 / 45 : ℂ) * swapMix p q = ∑ s : Outc × ZMod 3 × ZMod 3,
      ((outWt s.1 / 9 : ℝ) : ℂ) *
        (outK s.1 s.2.1 p.1 q.1 * outK s.1 s.2.2 p.2 q.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have h1 : ∑ y : ZMod 3 × ZMod 3, ((outWt none / 9 : ℝ) : ℂ) *
      (outK none y.1 p.1 q.1 * outK none y.2 p.2 q.2) =
      if p = q then 1 / 9 else 0 := by
    rw [Finset.sum_eq_single p]
    · simp only [outK_none, outWt, true_and]
      by_cases h : p = q
      · subst h; simp
      · rw [ite_eq_right h]
        have : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
        by_cases h1 : q.1 = p.1
        · have h2 : q.2 ≠ p.2 := fun h2 => this ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    · intro y _ hy
      simp only [outK_none]
      have : ¬ (p.1 = y.1 ∧ p.2 = y.2) := fun h' => hy (Prod.ext h'.1.symm h'.2.symm)
      by_cases h1 : p.1 = y.1
      · have h2 : p.2 ≠ y.2 := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ w : ZMod 3 → Fin 8, ∑ y : ZMod 3 × ZMod 3,
      ((outWt (some w) / 9 : ℝ) : ℂ) *
      (outK (some w) y.1 p.1 q.1 * outK (some w) y.2 p.2 q.2) =
      ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) / 30 := by
    rw [Finset.sum_comm]
    simp only [outWt]
    simp_rw [← Finset.mul_sum, outK_some_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  rw [h1, h2]
  unfold swapMix
  split_ifs <;> norm_num

/-- The diagonal second moment form. -/
noncomputable def diagSite : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ := fun p q =>
  (if p = q ∧ p.1 = p.2 then 1 / 3 else 0) +
    ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) / 30

theorem diagSite_expand (p q : ZMod 3 × ZMod 3) :
    diagSite p q = ∑ s : Outc × ZMod 3,
      ((outWt s.1 / 3 : ℝ) : ℂ) *
        (outK s.1 s.2 p.1 q.1 * outK s.1 s.2 p.2 q.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have h1 : ∑ y : ZMod 3, ((outWt none / 3 : ℝ) : ℂ) *
      (outK none y p.1 q.1 * outK none y p.2 q.2) =
      if p = q ∧ p.1 = p.2 then 1 / 3 else 0 := by
    rw [Finset.sum_eq_single p.1]
    · simp only [outK_none, outWt, true_and]
      by_cases h : p = q ∧ p.1 = p.2
      · rw [ite_eq_left h, ite_eq_left (by rw [h.1]),
          ite_eq_left ⟨h.2.symm, by rw [← h.1]; exact h.2.symm⟩]
        push_cast; ring
      · rw [ite_eq_right h]
        by_cases h1 : q.1 = p.1
        · have h2 : ¬ (p.2 = p.1 ∧ q.2 = p.1) := fun h2 =>
            h ⟨Prod.ext h1.symm (h2.1.trans h2.2.symm), h2.1.symm⟩
          rw [ite_eq_right h2]; ring
        · rw [ite_eq_right h1]; ring
    · intro y _ hy
      simp only [outK_none]
      rw [ite_eq_right fun h => hy h.1.symm]; ring
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ w : ZMod 3 → Fin 8, ∑ y : ZMod 3,
      ((outWt (some w) / 3 : ℝ) : ℂ) *
      (outK (some w) y p.1 q.1 * outK (some w) y p.2 q.2) =
      ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) / 30 := by
    rw [Finset.sum_comm]
    simp only [outWt]
    simp_rw [← Finset.mul_sum, outK_some_sum]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  rw [h1, h2]
  rfl

theorem diagSite_mass : ∑ p, ∑ q, ‖diagSite p q‖ = 8 / 5 := by
  have hn : ∀ p q, ‖diagSite p q‖ =
      (((if p = q ∧ p.1 = p.2 then 10 else 0) +
        ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) : ℕ) : ℝ) / 30 := by
    intro p q
    have : diagSite p q = (((((if p = q ∧ p.1 = p.2 then 10 else 0) +
        ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) : ℕ) : ℝ) / 30 : ℝ) : ℂ) := by
      unfold diagSite
      split_ifs <;> push_cast <;> norm_num
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : (∑ p : ZMod 3 × ZMod 3, ∑ q : ZMod 3 × ZMod 3,
      ((if p = q ∧ p.1 = p.2 then 10 else 0) +
        ((if p = q then 1 else 0) + (if p = q.swap then 1 else 0)) : ℕ)) = 48 := by
    decide +kernel
  simp_rw [hn, ← Finset.sum_div, ← Nat.cast_sum, hc]
  norm_num

/-- The value of the form for a word of effects. -/
noncomputable def outForm {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) (σ : Fin n → Outc)
    (A : Fin n → ZMod 3) : ℝ := (qf (tens (fun i => outK (σ i) (A i))) f).re

theorem outForm_nonneg {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) (σ : Fin n → Outc)
    (A : Fin n → ZMod 3) : 0 ≤ outForm f σ A :=
  qf_re_nonneg (tens_posSemidef fun _ => outK_posSemidef _ _) f

theorem outForm_cast {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) (σ : Fin n → Outc)
    (A : Fin n → ZMod 3) : qf (tens (fun i => outK (σ i) (A i))) f = (outForm f σ A : ℂ) :=
  (qf_ofReal_re (tens_posSemidef fun _ => outK_posSemidef _ _) f).symm

theorem sum_word_triple {n : ℕ} {S : Type*} [Fintype S] (g : (Fin n → S × ZMod 3 × ZMod 3) → ℝ) :
    ∑ τ, g τ = ∑ σ : Fin n → S, ∑ A : Fin n → ZMod 3, ∑ B : Fin n → ZMod 3,
      g (fun i => (σ i, A i, B i)) := by
  let e : (Fin n → S) × (Fin n → ZMod 3) × (Fin n → ZMod 3) ≃ (Fin n → S × ZMod 3 × ZMod 3) :=
    { toFun := fun t i => (t.1 i, t.2.1 i, t.2.2 i)
      invFun := fun τ => (fun i => (τ i).1, fun i => (τ i).2.1, fun i => (τ i).2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_word_pair {n : ℕ} {S : Type*} [Fintype S] (g : (Fin n → S × ZMod 3) → ℝ) :
    ∑ τ, g τ = ∑ σ : Fin n → S, ∑ A : Fin n → ZMod 3, g (fun i => (σ i, A i)) := by
  let e : (Fin n → S) × (Fin n → ZMod 3) ≃ (Fin n → S × ZMod 3) :=
    { toFun := fun t i => (t.1 i, t.2 i)
      invFun := fun τ => (fun i => (τ i).1, fun i => (τ i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

theorem walk_expand {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) :
    (qf (tens (fun _ : Fin n => walkSite)) (dbl f)).re =
      ∑ σ : Fin n → Outc, (∏ i, outWt (σ i)) * ∑ A : Fin n → ZMod 3, ∑ B : Fin n → ZMod 3,
        (∏ i, pairWt (A i) (B i)) * (outForm f σ A * outForm f σ B) := by
  rw [qf_tens_dbl walkSite _ _ _ walkSite_expand]
  simp_rw [outForm_cast, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [Complex.ofReal_re, sum_word_triple]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem mix_expand {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) :
    (8 / 45 : ℝ) ^ n * (qf (tens (fun _ : Fin n => swapMix)) (dbl f)).re =
      ∑ σ : Fin n → Outc, (∏ i, outWt (σ i)) * ((∑ A, outForm f σ A) / 3 ^ n) ^ 2 := by
  have h1 : tens (fun _ : Fin n => (8 / 45 : ℂ) • swapMix) =
      ((((8 / 45 : ℝ) ^ n : ℝ)) : ℂ) • tens (fun _ : Fin n => swapMix) := by
    rw [tens_smul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have h2 : (8 / 45 : ℝ) ^ n * (qf (tens (fun _ : Fin n => swapMix)) (dbl f)).re =
      (qf (tens (fun _ : Fin n => (8 / 45 : ℂ) • swapMix)) (dbl f)).re := by
    rw [h1, qf_smul, Complex.re_ofReal_mul]
  rw [h2, qf_tens_dbl _ _ _ _ (fun p q => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact swapMix_expand p q)]
  simp_rw [outForm_cast, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [Complex.ofReal_re, sum_word_triple]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h9 : (9 : ℝ) ^ n = 3 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [h9]; field_simp

theorem diag_expand {n : ℕ} (f : (Fin n → ZMod 3) → ℂ) :
    (qf (tens (fun _ : Fin n => diagSite)) (dbl f)).re =
      ∑ σ : Fin n → Outc, (∏ i, outWt (σ i)) * ((∑ A, outForm f σ A ^ 2) / 3 ^ n) := by
  rw [qf_tens_dbl diagSite _ _ _ diagSite_expand]
  simp_rw [outForm_cast, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [Complex.ofReal_re, sum_word_pair]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [← Finset.mul_sum, ← sq]
  ring

/-- Comparison of the walk form with the independent partial swap. -/
theorem walk_form_sq_le {n : ℕ} {f : (Fin n → ZMod 3) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (qf (tens (fun _ : Fin n => walkSite)) (dbl f)).re ^ 2 ≤
      64 ^ n * (qf (tens (fun _ : Fin n => swapMix)) (dbl f)).re := by
  have hγ : ∀ σ : Fin n → Outc, 0 ≤ ∏ i, outWt (σ i) :=
    fun σ => Finset.prod_nonneg fun i _ => outWt_nonneg _
  have h1 : (qf (tens (fun _ : Fin n => walkSite)) (dbl f)).re ^ 2 ≤
      (∑ σ : Fin n → Outc,
        225 ^ n * ((∏ i, outWt (σ i)) * ((∑ A, outForm f σ A) / 3 ^ n) ^ 2)) *
      ∑ σ : Fin n → Outc, (∏ i, outWt (σ i)) * ((∑ A, outForm f σ A ^ 2) / 3 ^ n) := by
    rw [walk_expand]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun σ _ => mul_nonneg (by positivity) (mul_nonneg (hγ σ) (sq_nonneg _)))
      (fun σ _ => mul_nonneg (hγ σ) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity))) fun σ _ => ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (hyper_sq (outForm f σ) (outForm_nonneg f σ))
      (sq_nonneg _)).trans (le_of_eq (by ring))
  rw [← Finset.mul_sum, ← mix_expand, ← diag_expand] at h1
  have h2 : (qf (tens (fun _ : Fin n => diagSite)) (dbl f)).re ≤ (8 / 5) ^ n := by
    refine (Complex.re_le_norm _).trans ((norm_qf_tens_le _ fun p => ?_).trans (le_of_eq ?_))
    · rw [dbl, norm_mul]; exact mul_unit_le (hf _) (norm_nonneg _) (hf _)
    · simp only [diagSite_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : 0 ≤ 225 ^ n * ((8 / 45 : ℝ) ^ n *
      (qf (tens (fun _ : Fin n => swapMix)) (dbl f)).re) := by
    rw [mix_expand]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (hγ σ) (sq_nonneg _))
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq ?_))
  have : (64 : ℝ) ^ n = 225 ^ n * (8 / 45) ^ n * (8 / 5) ^ n := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [this]; ring

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix
open BinarySteps BinarySteps.Walk
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

theorem levExp_cyc123_inv_eq {n : ℕ} (f g h : (Fin n → ZMod 3) → ℂ) :
    levExp cyc123⁻¹ f g h = levExp 1 f g h := by
  let φ : Fin 3 × Fin 2 ≃ Fin 3 × Fin 2 :=
    { toFun := fun ⟨x, d⟩ => (⟨(x.val + 3 - d.val) % 3, Nat.mod_lt _ (by norm_num)⟩, d)
      invFun := fun ⟨x, d⟩ => (⟨(x.val + d.val) % 3, Nat.mod_lt _ (by norm_num)⟩, d)
      left_inv := by decide
      right_inv := by decide }
  have hatom : ∀ p : Fin 3 × Fin 2, levAtomPerm cyc123⁻¹ p = levAtomPerm 1 (φ p) := by decide
  unfold levExp
  congr 1
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) φ)
    (fun ω : Fin n → Fin 3 × Fin 2 => f (fun i => (levAtomPerm 1 (ω i)).1) *
      g (fun i => (levAtomPerm 1 (ω i)).2.1) * h (fun i => (levAtomPerm 1 (ω i)).2.2))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [hatom]
  rfl

/-- A correlation `ε` for the Lev law gives the partial swap at rate `3/8` mass `ε ^ 16`. -/
theorem swapMix_ge {n : ℕ} {π : Equiv.Perm (Fin 3)}
    (hπ : π = 1 ∨ π = cyc123 ∨ π = cyc123⁻¹) {ε : ℝ} (hε : 0 ≤ ε)
    {f g h : (Fin n → ZMod 3) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hh : ∀ x, ‖h x‖ ≤ 1) (hcor : ε ≤ ‖levExp π f g h‖) :
    ε ^ 16 * 9 ^ n ≤ (qf (tens (fun _ : Fin n => swapMix)) (dbl f)).re := by
  have hcor1 : ε ≤ ‖levExp 1 f g h‖ := by
    rcases hπ with rfl | rfl | rfl
    · exact hcor
    · rwa [levExp_cyc123_eq] at hcor
    · rwa [levExp_cyc123_inv_eq] at hcor
  have l2 : ∀ k : (Fin n → ZMod 3) → ℂ, (∀ x, ‖k x‖ ≤ 1) → l2NormSq k ≤ 1 := by
    intro k hk
    unfold l2NormSq
    calc (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, ‖k x‖ ^ 2
        ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ _x : Fin n → ZMod 3, (1 : ℝ) := by
          gcongr with x _
          exact pow_le_one₀ (norm_nonneg _) (hk x)
      _ = 1 := by simp [ZMod.card]
  have h3 := walkOp_three_ge hε one_pos (l2 g hg) (l2 h hh) hcor1
  simp only [one_pow, div_one] at h3
  rw [walkOp_three_eq_walkExp f (walkOp f h) h] at h3
  set Wω := ∑ ω : Fin n → WalkStep,
        starRingEnd ℂ (walkOp f h (fun i => walkY (ω i))) *
        f (fun i => walkA (ω i)) *
        starRingEnd ℂ (f (fun i => walkC (ω i))) *
        f (fun i => walkB (ω i)) *
        h (fun i => walkZ (ω i)) with hW
  have h4 := walk_form_ge f (walkOp f h) h hf (walkOp_bound hf hh) hh
  rw [← hW] at h4
  have h5 : ε ^ 4 * 24 ^ n ≤ ‖Wω‖ := by
    rw [Complex.re_ofReal_mul, _root_.zpow_neg, zpow_natCast] at h3
    have h24 : (0 : ℝ) < 24 ^ n := by positivity
    calc ε ^ 4 * 24 ^ n ≤ ((24 ^ n)⁻¹ * Wω.re) * 24 ^ n := by gcongr
      _ = Wω.re := by field_simp
      _ ≤ _ := Complex.re_le_norm _
  set Q := (qf (tens (fun _ : Fin n => walkSite)) (dbl f)).re with hQ
  have h6 : ε ^ 8 * 24 ^ n ≤ Q := by
    have h7 : (ε ^ 4 * 24 ^ n) ^ 2 ≤ 24 ^ n * Q :=
      (pow_le_pow_left₀ (by positivity) h5 2).trans h4
    have h24 : (0 : ℝ) < 24 ^ n := by positivity
    refine le_of_mul_le_mul_left ?_ h24
    calc 24 ^ n * (ε ^ 8 * 24 ^ n) = (ε ^ 4 * 24 ^ n) ^ 2 := by ring
      _ ≤ _ := h7
  have h8 : (ε ^ 8 * 24 ^ n) ^ 2 ≤
      64 ^ n * (qf (tens (fun _ : Fin n => swapMix)) (dbl f)).re :=
    (pow_le_pow_left₀ (by positivity) h6 2).trans (walk_form_sq_le hf)
  have h64 : (0 : ℝ) < 64 ^ n := by positivity
  refine le_of_mul_le_mul_left ?_ h64
  refine le_trans (le_of_eq ?_) h8
  have : (24 : ℝ) ^ n * 24 ^ n = 64 ^ n * 9 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  calc 64 ^ n * (ε ^ 16 * 9 ^ n) = ε ^ 16 * (64 ^ n * 9 ^ n) := by ring
    _ = ε ^ 16 * (24 ^ n * 24 ^ n) := by rw [this]
    _ = _ := by ring

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## A balanced bipartition for a monotone submodular set function -/

section Partition

variable {n : ℕ} {g : Finset (Fin n) → ℝ}

theorem sum_marginals_le (h0 : g ∅ = 0)
    (hsub : ∀ {J K : Finset (Fin n)}, J ⊆ K → ∀ {i}, i ∉ K →
      g (insert i K) - g K ≤ g (insert i J) - g J) (K : Finset (Fin n)) :
    ∑ i ∈ K, (g K - g (K.erase i)) ≤ g K := by
  induction K using Finset.induction_on with
  | empty => simp [h0]
  | insert j K hj ih =>
    rw [Finset.sum_insert hj, Finset.erase_insert hj]
    have h : ∑ i ∈ K, (g (insert j K) - g ((insert j K).erase i)) ≤
        ∑ i ∈ K, (g K - g (K.erase i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have h1 : (insert j K).erase i = insert j (K.erase i) :=
        Finset.erase_insert_of_ne hij.symm
      have h2 := hsub (Finset.erase_subset i K) hj
      rw [h1]
      linarith
    linarith

/-- The set of coordinates conditioned on at `i`: the side of the bipartition not containing it. -/
def side (A : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := if i ∈ A then Aᶜ else A

theorem not_mem_side (A : Finset (Fin n)) (i : Fin n) : i ∉ side A i := by
  unfold side; split_ifs with h <;> simp [h]

theorem side_compl (A : Finset (Fin n)) (i : Fin n) : side Aᶜ i = side A i := by
  unfold side
  by_cases h : i ∈ A <;> simp [h]

theorem exists_partition (h0 : g ∅ = 0) (hmono : ∀ K, g K ≤ g univ)
    (hsub : ∀ {J K : Finset (Fin n)}, J ⊆ K → ∀ {i}, i ∉ K →
      g (insert i K) - g K ≤ g (insert i J) - g J) :
    ∃ A : Finset (Fin n), ∑ i, (g (insert i (side A i)) - g (side A i)) ≤ 2 * g univ := by
  by_contra hcon
  push Not at hcon
  -- sum over all bipartitions, site by site
  have key : ∀ i : Fin n, ∑ A : Finset (Fin n), (g (insert i (side A i)) - g (side A i)) =
      2 * ∑ K : Finset (Fin n), (if i ∈ K then g K - g (K.erase i) else 0) := by
    intro i
    set φ : Finset (Fin n) → ℝ := fun B => g (insert i B) - g B with hφ
    have e1 : ∑ A : Finset (Fin n), φ (side A i) =
        ∑ A : Finset (Fin n), (if i ∈ A then φ Aᶜ else 0) +
        ∑ A : Finset (Fin n), (if i ∈ A then 0 else φ A) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      unfold side; split_ifs <;> simp
    have e2 : ∑ A : Finset (Fin n), (if i ∈ A then φ Aᶜ else 0) =
        ∑ A : Finset (Fin n), (if i ∈ A then 0 else φ A) := by
      rw [← Equiv.sum_comp
        (Function.Involutive.toPerm compl (compl_involutive (α := Finset (Fin n))))]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases h : i ∈ A <;> simp [h]
    have e3 : ∑ A : Finset (Fin n), (if i ∈ A then 0 else φ A) =
        ∑ K : Finset (Fin n), (if i ∈ K then g K - g (K.erase i) else 0) := by
      have l : ∑ A : Finset (Fin n), (if i ∈ A then 0 else φ A) =
          ∑ A ∈ univ.filter (fun A : Finset (Fin n) => i ∉ A), φ A := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp_all
      have r : ∑ K : Finset (Fin n), (if i ∈ K then g K - g (K.erase i) else 0) =
          ∑ K ∈ univ.filter (fun K : Finset (Fin n) => i ∈ K), (g K - g (K.erase i)) := by
        rw [Finset.sum_filter]
      rw [l, r]
      refine Finset.sum_bij' (fun A _ => insert i A) (fun K _ => K.erase i) ?_ ?_ ?_ ?_ ?_
      · intro A _; simp
      · intro K _; simp
      · intro A hA; exact Finset.erase_insert (Finset.mem_filter.mp hA).2
      · intro K hK; exact Finset.insert_erase (Finset.mem_filter.mp hK).2
      · intro A hA
        simp only [hφ]
        rw [Finset.erase_insert (Finset.mem_filter.mp hA).2]
    change ∑ A : Finset (Fin n), φ (side A i) = _
    rw [e1, e2, e3]; ring
  have h1 : ∑ A : Finset (Fin n), ∑ i, (g (insert i (side A i)) - g (side A i)) =
      2 * ∑ K : Finset (Fin n), ∑ i ∈ K, (g K - g (K.erase i)) := by
    rw [Finset.sum_comm]
    simp_rw [key]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    simp
  have h2 : ∑ A : Finset (Fin n), ∑ i, (g (insert i (side A i)) - g (side A i)) ≤
      ∑ _A : Finset (Fin n), 2 * g univ := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    have := sum_marginals_le h0 hsub K
    have := hmono K
    linarith
  exact absurd h2 (not_le.mpr (Finset.sum_lt_sum_of_nonempty univ_nonempty fun A _ => hcon A))

end Partition

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Haar probability on the unitary group of three letters -/

/-- The unitary group acting on functions of one trit. -/
abbrev U3 := ↥(Matrix.unitaryGroup (ZMod 3) ℂ)

instance : CompactSpace U3 := by
  change CompactSpace ((Matrix.unitaryGroup (ZMod 3) ℂ : Set (Matrix (ZMod 3) (ZMod 3) ℂ)))
  rw [← isCompact_iff_compactSpace]
  have hsub : ((Matrix.unitaryGroup (ZMod 3) ℂ : Set (Matrix (ZMod 3) (ZMod 3) ℂ))) ⊆
      Set.univ.pi (fun _ : ZMod 3 => Set.univ.pi (fun _ : ZMod 3 =>
        Metric.closedBall (0 : ℂ) 1)) := by
    intro U hU i _ j _
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary hU i j
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _) ?_ hsub
  have : ((Matrix.unitaryGroup (ZMod 3) ℂ : Set (Matrix (ZMod 3) (ZMod 3) ℂ))) =
      {U | U * star U = 1} := by
    ext U; exact Matrix.mem_unitaryGroup_iff
  rw [this]
  exact isClosed_eq (by fun_prop) continuous_const

instance : SecondCountableTopology U3 :=
  haveI : SecondCountableTopology (Matrix (ZMod 3) (ZMod 3) ℂ) :=
    inferInstanceAs (SecondCountableTopology (ZMod 3 → ZMod 3 → ℂ))
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

noncomputable instance : MeasurableSpace U3 := borel U3
instance : BorelSpace U3 := ⟨rfl⟩

/-- Haar probability. -/
noncomputable def haarU : Measure U3 := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure haarU := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts U3))
  simpa [haarU] using this⟩

instance : haarU.IsMulLeftInvariant := by unfold haarU; infer_instance

theorem cont_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The first column of a unitary matrix. -/
def col0 (g : U3) (a : ZMod 3) : ℂ := (g : Matrix (ZMod 3) (ZMod 3) ℂ) a 0

@[fun_prop]
theorem continuous_col0 (a : ZMod 3) : Continuous fun g : U3 => col0 g a :=
  (continuous_subtype_val.matrix_elem a 0)

theorem col0_mul (V g : U3) (a : ZMod 3) :
    col0 (V * g) a = ∑ b, (V : Matrix (ZMod 3) (ZMod 3) ℂ) a b * col0 g b := by
  simp [col0, Matrix.mul_apply]

theorem col0_norm (g : U3) : ∑ a, ‖col0 g a‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self g) 0) 0
  rw [Matrix.mul_apply] at h
  have h2 : ((∑ a, ‖col0 g a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Matrix.one_apply_eq] at h
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  exact_mod_cast h2

theorem integral_mul_left_U3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : U3 → E) (V : U3) : ∫ g, F (V * g) ∂haarU = ∫ g, F g ∂haarU :=
  integral_mul_left_eq_self F V

/-- Every unit vector is the first row of a unitary matrix. -/
theorem exists_row (v : ZMod 3 → ℂ) (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    ∃ V : U3, ∀ b, (V : Matrix (ZMod 3) (ZMod 3) ℂ) 0 b = v b := by
  let w : ZMod 3 → EuclideanSpace ℂ (ZMod 3) := fun _ => WithLp.toLp 2 v
  have hw : ‖WithLp.toLp 2 v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [hv]
  have horth : Orthonormal ℂ (({0} : Set (ZMod 3)).domRestrict w) := by
    constructor
    · intro i; exact hw
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [ZMod.card])
  have hU := (EuclideanSpace.basisFun (ZMod 3) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨⟨_, Matrix.transpose_mem_unitaryGroup_iff.mpr hU⟩, fun a => ?_⟩
  have h0 := hb 0 rfl
  simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  simp [h0, w]

/-- The squared modulus of a unit functional of the first column has a fixed law. -/
theorem pure_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℂ → E)
    (v : ZMod 3 → ℂ) (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    ∫ g, φ (∑ b, v b * col0 g b) ∂haarU = ∫ g, φ (col0 g 0) ∂haarU := by
  obtain ⟨V, hV⟩ := exists_row v hv
  rw [← integral_mul_left_U3 (fun g => φ (col0 g 0)) V]
  simp_rw [col0_mul, hV]

/-! ### Fourth moments -/

/-- The fourth moment tensor of the first column. -/
noncomputable def mom4 (a b c d : ZMod 3) : ℂ :=
  ∫ g, col0 g a * star (col0 g b) * (col0 g c * star (col0 g d)) ∂haarU

/-- A diagonal unitary matrix. -/
noncomputable def phaseU (r : ZMod 3) : U3 :=
  ⟨Matrix.diagonal (fun x => if x = r then Complex.I else 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    by_cases h : x = r <;> simp [h]⟩

theorem col0_phaseU (r : ZMod 3) (g : U3) (a : ZMod 3) :
    col0 (phaseU r * g) a = (if a = r then Complex.I else 1) * col0 g a := by
  rw [col0_mul]
  simp [phaseU, Matrix.diagonal_apply]

theorem mom4_phase (r a b c d : ZMod 3) :
    mom4 a b c d = ((if a = r then Complex.I else 1) * star (if b = r then Complex.I else 1) *
      ((if c = r then Complex.I else 1) * star (if d = r then Complex.I else 1))) *
        mom4 a b c d := by
  conv_lhs => unfold mom4
  rw [← integral_mul_left_U3 _ (phaseU r)]
  unfold mom4
  rw [← integral_const_mul]
  congr 1
  funext g
  simp only [col0_phaseU, star_mul']
  ring

theorem mom4_eq_zero {a b c d : ZMod 3} (h : ¬ ((a = b ∧ c = d) ∨ (a = d ∧ c = b))) :
    mom4 a b c d = 0 := by
  have hr : ∃ r : ZMod 3, ((if a = r then 1 else 0) + (if c = r then 1 else 0) : ℕ) ≠
      (if b = r then 1 else 0) + (if d = r then 1 else 0) := by
    revert h; revert a b c d; decide
  obtain ⟨r, hr⟩ := hr
  have h1 := mom4_phase r a b c d
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  by_contra hne
  have h2 : ((if a = r then Complex.I else 1) * star (if b = r then Complex.I else 1) *
      ((if c = r then Complex.I else 1) * star (if d = r then Complex.I else 1))) = 1 :=
    mul_right_cancel₀ hne (by rw [← h1, one_mul])
  revert h2 hr
  have k1 : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  have k2 : -Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  have k3 : (-1 : ℂ) ≠ 1 := by norm_num
  split_ifs <;> simp [k1, k2, k3]

/-- A permutation unitary. -/
noncomputable def permU (σ : Equiv.Perm (ZMod 3)) : U3 :=
  ⟨Matrix.of fun a b => if b = σ a then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.star_apply, Matrix.one_apply]
    simp [eq_comm]⟩

theorem col0_permU (σ : Equiv.Perm (ZMod 3)) (g : U3) (a : ZMod 3) :
    col0 (permU σ * g) a = col0 g (σ a) := by
  rw [col0_mul]; simp [permU]

theorem mom4_perm (σ : Equiv.Perm (ZMod 3)) (a b c d : ZMod 3) :
    mom4 (σ a) (σ b) (σ c) (σ d) = mom4 a b c d := by
  unfold mom4
  rw [← integral_mul_left_U3
    (fun g => col0 g a * star (col0 g b) * (col0 g c * star (col0 g d))) (permU σ)]
  simp_rw [col0_permU]

theorem mom4_sum : ∑ a, ∑ c, mom4 a a c c = 1 := by
  have e1 : ∀ a, ∑ c, mom4 a a c c =
      ∫ g, ∑ c, col0 g a * star (col0 g a) * (col0 g c * star (col0 g c)) ∂haarU := by
    intro a
    exact (integral_finsetSum _ fun c _ => cont_integrable (by fun_prop)).symm
  simp_rw [e1]
  rw [← integral_finsetSum _ fun a _ => cont_integrable (by fun_prop)]
  have : ∀ g : U3, ∑ a, ∑ c, col0 g a * star (col0 g a) * (col0 g c * star (col0 g c)) = 1 := by
    intro g
    rw [← Finset.sum_mul_sum]
    have h : ∑ a, col0 g a * star (col0 g a) = 1 := by
      have := col0_norm g
      have h2 : ((∑ a, ‖col0 g a‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [this]; simp
      rw [← h2]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [h, one_mul]
  simp_rw [this]
  simp

theorem mom4_diag (a : ZMod 3) : mom4 a a a a = mom4 0 0 0 0 := by
  have := mom4_perm (Equiv.swap 0 a) 0 0 0 0
  simpa using this

theorem mom4_offdiag {a c : ZMod 3} (h : a ≠ c) : mom4 a a c c = mom4 0 0 1 1 := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (ZMod 3), σ 0 = a ∧ σ 1 = c := by
    revert a c; decide
  have := mom4_perm σ 0 0 1 1
  rwa [h0, h1] at this

theorem mom4_comm (a c : ZMod 3) : mom4 a c c a = mom4 a a c c := by
  unfold mom4; congr 1; funext g; ring

theorem mom4_rot : mom4 0 0 0 0 = 2 * mom4 0 0 1 1 := by
  have hs : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul]
    have : (1 / √2) * (1 / √2) = (1 / 2 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this]; push_cast; norm_num
  set s : ℂ := ((1 / √2 : ℝ) : ℂ) with hsdef
  have hstar : star s = s := by rw [hsdef]; exact Complex.conj_ofReal _
  have h02 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (2 : ZMod 3) ≠ 1 := by decide
  have h01 : (1 : ZMod 3) ≠ 0 := by decide
  let v : ZMod 3 → ℂ := fun a => if a = 2 then 0 else s
  have hv : ∑ a, ‖v a‖ ^ 2 = 1 := by
    have hn : ‖s‖ ^ 2 = 1 / 2 := by
      have := congrArg (fun z : ℂ => ‖z‖) hs
      simp only [norm_mul] at this
      rw [sq, this]; norm_num
    simp only [sum_zmod3, v, ite_true]
    rw [ite_eq_right h02.symm, ite_eq_right h12.symm, hn]
    norm_num
  have h := pure_law (fun z : ℂ => z * star z * (z * star z)) v hv
  have e0 : ∫ g, col0 g 0 * star (col0 g 0) * (col0 g 0 * star (col0 g 0)) ∂haarU =
    mom4 0 0 0 0 := rfl
  rw [e0] at h
  have e1 : ∀ g : U3, ∑ b, v b * col0 g b = s * (col0 g 0 + col0 g 1) := by
    intro g
    simp only [sum_zmod3, v, ite_true]
    rw [ite_eq_right h02.symm, ite_eq_right h12.symm]; ring
  simp_rw [e1] at h
  have e2 : ∀ g : U3, s * (col0 g 0 + col0 g 1) * star (s * (col0 g 0 + col0 g 1)) *
      (s * (col0 g 0 + col0 g 1) * star (s * (col0 g 0 + col0 g 1))) =
      (1 / 4 : ℂ) * ∑ t : Bool × Bool × Bool × Bool,
        col0 g (if t.1 then 1 else 0) * star (col0 g (if t.2.1 then 1 else 0)) *
        (col0 g (if t.2.2.1 then 1 else 0) * star (col0 g (if t.2.2.2 then 1 else 0))) := by
    intro g
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, star_mul', star_add, hstar, ite_true,
      Bool.false_eq_true, ite_false]
    linear_combination (s * s + 1 / 2) * (col0 g 0 + col0 g 1) ^ 2 *
      (star (col0 g 0) + star (col0 g 1)) ^ 2 * hs
  simp_rw [e2] at h
  rw [integral_const_mul, integral_finsetSum _ fun t _ => cont_integrable (by fun_prop)] at h
  have e3 : ∀ t : Bool × Bool × Bool × Bool,
      ∫ g, col0 g (if t.1 then 1 else 0) * star (col0 g (if t.2.1 then 1 else 0)) *
        (col0 g (if t.2.2.1 then 1 else 0) * star (col0 g (if t.2.2.2 then 1 else 0))) ∂haarU =
      mom4 (if t.1 then 1 else 0) (if t.2.1 then 1 else 0) (if t.2.2.1 then 1 else 0)
        (if t.2.2.2 then 1 else 0) := fun _ => rfl
  simp_rw [e3] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false] at h
  have z : ∀ a b c d : ZMod 3, ¬ ((a = b ∧ c = d) ∨ (a = d ∧ c = b)) → mom4 a b c d = 0 :=
    fun a b c d h => mom4_eq_zero h
  rw [z 1 1 1 0 (by decide), z 1 1 0 1 (by decide), z 1 0 1 1 (by decide), z 1 0 1 0 (by decide),
    z 1 0 0 0 (by decide), z 0 1 1 1 (by decide), z 0 1 0 1 (by decide), z 0 1 0 0 (by decide),
    z 0 0 1 0 (by decide), z 0 0 0 1 (by decide), mom4_diag 1, mom4_comm 1 0, mom4_comm 0 1,
    mom4_offdiag h01] at h
  linear_combination -2 * h

theorem mom4_eq (a b c d : ZMod 3) : mom4 a b c d =
    1 / 12 * ((if a = b ∧ c = d then 1 else 0) + (if a = d ∧ c = b then 1 else 0)) := by
  have hB : mom4 0 0 1 1 = 1 / 12 := by
    have h := mom4_sum
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    simp only [sum_zmod3] at h
    rw [mom4_offdiag h02, mom4_offdiag h12, mom4_offdiag h01.symm,
      mom4_offdiag h02.symm, mom4_offdiag h12.symm, mom4_diag 1, mom4_diag 2, mom4_rot] at h
    linear_combination (1 / 12 : ℂ) * h
  by_cases h1 : a = b ∧ c = d
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : a = c
    · subst h2
      rw [mom4_diag, mom4_rot, hB]; simp; norm_num
    · rw [mom4_offdiag h2, hB]; simp [h2]
  · by_cases h2 : a = d ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h2
      have h3 : a ≠ c := fun h => h1 ⟨h, h.symm⟩
      rw [mom4_comm, mom4_offdiag h3, hB]; simp [h3]
    · rw [mom4_eq_zero (by tauto)]; simp [h1, h2]

/-- Second moments, from the fourth moments and normalization. -/
theorem mom2_eq (a b : ZMod 3) : ∫ g, col0 g a * star (col0 g b) ∂haarU =
    if a = b then 1 / 3 else 0 := by
  have h1 : ∀ g : U3, col0 g a * star (col0 g b) =
      ∑ c, col0 g a * star (col0 g b) * (col0 g c * star (col0 g c)) := by
    intro g
    rw [← Finset.mul_sum]
    have h : ∑ a, col0 g a * star (col0 g a) = 1 := by
      have h2 : ((∑ a, ‖col0 g a‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [col0_norm g]; simp
      rw [← h2]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [h, mul_one]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    integral_finsetSum _ fun c _ => cont_integrable (by fun_prop)]
  have h2 : ∀ c, ∫ g, col0 g a * star (col0 g b) * (col0 g c * star (col0 g c)) ∂haarU =
      1 / 12 * ((if a = b then 1 else 0) + (if a = b then (if c = a then 1 else 0) else 0)) := by
    intro c
    have := mom4_eq a b c c
    unfold mom4 at this
    rw [this]
    congr 1
    by_cases hab : a = b
    · subst hab
      by_cases hc : c = a
      · simp [hc]
      · simp [hc, Ne.symm hc]
    · have : ¬ (a = c ∧ c = b) := fun h => hab (h.1.trans h.2)
      simp [hab, this]
  simp_rw [h2]
  by_cases hab : a = b
  · simp only [hab, ite_true, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, Finset.sum_ite_eq', Finset.mem_univ]
    norm_num
  · simp [hab]

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Averaging over coordinates of words of unitary matrices -/

/-- Words of unitary matrices. -/
abbrev Wd (n : ℕ) := Fin n → U3

/-- Product Haar probability. -/
noncomputable def muN (n : ℕ) : Measure (Wd n) := Measure.pi fun _ => haarU

instance (n : ℕ) : IsProbabilityMeasure (muN n) := by unfold muN; infer_instance

section Avg

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem continuous_pw' {Y : Type*} [TopologicalSpace Y] (J : Finset (Fin n)) {u v : Y → Wd n}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun y => J.piecewise (u y) (v y) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ J
  · simp only [h, Finset.piecewise_eq_of_mem]
    exact (continuous_apply i).comp hu
  · simp only [h, not_false_eq_true, Finset.piecewise_eq_of_notMem]
    exact (continuous_apply i).comp hv

theorem continuous_param {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : Y → X → E} (hF : Continuous F.uncurry) :
    Continuous fun y => ∫ x, F y x ∂μ := by
  have := continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ
  simpa only [Measure.restrict_univ] using this

theorem slice_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {H : X → Y → Z} (hH : Continuous fun p : X × Y => H p.1 p.2) (x : X) :
    Continuous fun y => H x y :=
  Continuous.comp (g := fun p : X × Y => H p.1 p.2) (f := fun y => (x, y)) hH (by fun_prop)

theorem slice_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {H : X → Y → Z} (hH : Continuous fun p : X × Y => H p.1 p.2) (y : Y) :
    Continuous fun x => H x y :=
  Continuous.comp (g := fun p : X × Y => H p.1 p.2) (f := fun x => (x, y)) hH (by fun_prop)

/-- Exchanging the coordinates outside `J` between two independent words preserves the law. -/
theorem mp_exch (J : Finset (Fin n)) :
    MeasurePreserving (fun p : Wd n × Wd n => (J.piecewise p.1 p.2, J.piecewise p.2 p.1))
      ((muN n).prod (muN n)) ((muN n).prod (muN n)) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow U3 U3 (Fin n)
    (fun _ => haarU) (fun _ => haarU)
  have h2 : MeasurePreserving (fun (a : Fin n → U3 × U3) i =>
      (if i ∈ J then id else Prod.swap) (a i))
      (Measure.pi fun _ : Fin n => haarU.prod haarU) (Measure.pi fun _ => haarU.prod haarU) := by
    refine measurePreserving_pi _ _ (f := fun i => if i ∈ J then id else Prod.swap) fun i => ?_
    by_cases h : i ∈ J
    · simpa [h] using MeasurePreserving.id _
    · simpa [h] using Measure.measurePreserving_swap
  have h3 := (h1.comp h2).comp (h1.symm _)
  change MeasurePreserving _ ((Measure.pi fun _ => haarU).prod (Measure.pi fun _ => haarU))
    ((Measure.pi fun _ => haarU).prod (Measure.pi fun _ => haarU))
  convert h3 using 1
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases h : i ∈ J <;>
      simp [h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  · by_cases h : i ∈ J <;>
      simp [h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem integral_exch (J : Finset (Fin n)) {F : Wd n → Wd n → E}
    (hF : Continuous F.uncurry) :
    ∫ z, ∫ w, F (J.piecewise z w) (J.piecewise w z) ∂muN n ∂muN n =
      ∫ z, ∫ w, F z w ∂muN n ∂muN n := by
  have h1 : ∫ p, F.uncurry p ∂((muN n).prod (muN n)) = ∫ z, ∫ w, F z w ∂muN n ∂muN n :=
    integral_prod _ (cont_integrable hF)
  have hc : Continuous fun p : Wd n × Wd n =>
      F.uncurry (J.piecewise p.1 p.2, J.piecewise p.2 p.1) :=
    hF.comp ((continuous_pw' J continuous_fst continuous_snd).prodMk
      (continuous_pw' J continuous_snd continuous_fst))
  have h2 : ∫ p, F.uncurry (J.piecewise p.1 p.2, J.piecewise p.2 p.1) ∂((muN n).prod (muN n)) =
      ∫ z, ∫ w, F (J.piecewise z w) (J.piecewise w z) ∂muN n ∂muN n :=
    integral_prod _ (cont_integrable hc)
  rw [← h1, ← h2]
  have h3 := integral_map (μ := (muN n).prod (muN n)) (mp_exch J).measurable.aemeasurable
    (f := F.uncurry) hF.aestronglyMeasurable
  rw [(mp_exch J).map_eq] at h3
  exact h3.symm

/-- Average over all coordinates outside `J`. -/
noncomputable def avg (J : Finset (Fin n)) (F : Wd n → E) (z : Wd n) : E :=
  ∫ w, F (J.piecewise z w) ∂muN n

theorem continuous_avg (J : Finset (Fin n)) {F : Wd n → E} (hF : Continuous F) :
    Continuous (avg J F) :=
  continuous_param (hF.comp (continuous_pw' J continuous_fst continuous_snd))

theorem integral_avg (J : Finset (Fin n)) {F : Wd n → E} (hF : Continuous F) :
    ∫ z, avg J F z ∂muN n = ∫ z, F z ∂muN n := by
  have h := integral_exch J (F := fun z _ => F z) (hF.comp continuous_fst)
  unfold avg
  rw [h]
  congr 1; funext z
  rw [integral_const, probReal_univ, one_smul]

theorem avg_avg (J K : Finset (Fin n)) {F : Wd n → E} (hF : Continuous F) (z : Wd n) :
    avg J (avg K F) z = avg (J ∩ K) F z := by
  have h : ∀ w v : Wd n, K.piecewise (J.piecewise z w) v =
      (J ∩ K).piecewise z (K.piecewise w v) := by
    intro w v; funext i
    by_cases h1 : i ∈ K <;> by_cases h2 : i ∈ J <;> simp [h1, h2]
  have hG : Continuous fun u : Wd n => F ((J ∩ K).piecewise z u) :=
    hF.comp (continuous_pw' _ continuous_const continuous_id)
  have h2 := integral_avg K hG
  unfold avg at h2 ⊢
  simp_rw [h]
  exact h2

/-- A function of the coordinates in `J`. -/
def DepOn (J : Finset (Fin n)) {β : Type*} (u : Wd n → β) : Prop :=
  ∀ z z' : Wd n, (∀ i ∈ J, z i = z' i) → u z = u z'

theorem DepOn.mono {J K : Finset (Fin n)} {β : Type*} {u : Wd n → β} (h : DepOn J u)
    (hJK : J ⊆ K) : DepOn K u := fun z z' hz => h z z' fun i hi => hz i (hJK hi)

theorem DepOn.comp {J : Finset (Fin n)} {β γ : Type*} {u : Wd n → β} (h : DepOn J u)
    (φ : β → γ) : DepOn J fun z => φ (u z) := fun z z' hz => congrArg φ (h z z' hz)

theorem DepOn.comp₂ {J : Finset (Fin n)} {β γ δ : Type*} {u : Wd n → β} {v : Wd n → γ}
    (h : DepOn J u) (h' : DepOn J v) (φ : β → γ → δ) : DepOn J fun z => φ (u z) (v z) :=
  fun z z' hz => by simp only [h z z' hz, h' z z' hz]

theorem depOn_avg (J : Finset (Fin n)) (F : Wd n → E) : DepOn J (avg J F) := by
  intro z z' hz
  unfold avg
  congr 1
  funext w
  congr 1
  funext i
  by_cases h : i ∈ J
  · simp [h, hz i h]
  · simp [h]

theorem DepOn.pw {J : Finset (Fin n)} {β : Type*} {u : Wd n → β} (h : DepOn J u)
    (z w : Wd n) : u (J.piecewise z w) = u z :=
  h _ _ fun i hi => by simp [hi]

theorem avg_mul {J : Finset (Fin n)} {u : Wd n → ℝ} (hu : DepOn J u) (F : Wd n → ℝ)
    (z : Wd n) : avg J (fun x => u x * F x) z = u z * avg J F z := by
  unfold avg
  simp_rw [hu.pw]
  exact integral_const_mul _ _

theorem avg_of_depOn {J : Finset (Fin n)} {u : Wd n → E} (hu : DepOn J u)
    (z : Wd n) : avg J u z = u z := by
  unfold avg
  simp_rw [hu.pw]
  simp

theorem avg_empty (F : Wd n → E) (z : Wd n) : avg ∅ F z = ∫ w, F w ∂muN n := by
  simp [avg]

theorem integral_mul_avg {J : Finset (Fin n)} {u F : Wd n → ℝ} (hu : DepOn J u)
    (hcu : Continuous u) (hcF : Continuous F) :
    ∫ z, u z * avg J F z ∂muN n = ∫ z, u z * F z ∂muN n := by
  rw [← integral_avg J (hcu.fun_mul hcF)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (avg_mul hu F z).symm)

/-- Averaging over a single coordinate. -/
theorem avg_erase (i : Fin n) {F : Wd n → E} (hF : Continuous F) (z : Wd n) :
    avg (univ.erase i) F z = ∫ g, F (Function.update z i g) ∂haarU := by
  unfold avg
  have h : ∀ w : Wd n, (univ.erase i).piecewise z w = Function.update z i (w i) := by
    intro w; funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp_rw [h]
  have hc : Continuous fun g : U3 => F (Function.update z i g) :=
    hF.comp (continuous_const.update i continuous_id)
  have hm := measurePreserving_eval (fun _ : Fin n => haarU) i
  have h3 := integral_map (μ := muN n) hm.measurable.aemeasurable
    (f := fun g : U3 => F (Function.update z i g)) hc.aestronglyMeasurable
  change ∫ w, F (Function.update z i (Function.eval i w)) ∂muN n = _
  rw [← h3]
  unfold muN
  rw [hm.map_eq]

/-- Resampling one coordinate. -/
theorem integral_resample (i : Fin n) {F : Wd n → E} (hF : Continuous F) :
    ∫ z, F z ∂muN n = ∫ z, ∫ g, F (Function.update z i g) ∂haarU ∂muN n := by
  rw [← integral_avg (univ.erase i) hF]
  congr 1
  funext z
  exact avg_erase i hF z

theorem avg_pos (J : Finset (Fin n)) {F : Wd n → ℝ} (hF : Continuous F) (h0 : ∀ z, 0 < F z)
    (z : Wd n) : 0 < avg J F z := by
  have hc : Continuous fun w => F (J.piecewise z w) :=
    hF.comp (continuous_pw' _ continuous_const continuous_id)
  obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Wd n))
    hc.continuousOn
  have := integral_mono_of_nonneg (μ := muN n) (f := fun _ => F (J.piecewise z w₀))
    (g := fun w => F (J.piecewise z w))
    (Filter.Eventually.of_forall fun _ => (h0 _).le) (cont_integrable hc)
    (Filter.Eventually.of_forall fun w => hw₀ (Set.mem_univ w))
  unfold avg
  refine lt_of_lt_of_le (h0 (J.piecewise z w₀)) ?_
  simpa using this

end Avg

/-! ## Entropies of marginals -/

/-- A continuous positive probability density on words. -/
structure IsPD {n : ℕ} (q : Wd n → ℝ) : Prop where
  cont : Continuous q
  pos : ∀ z, 0 < q z
  int : ∫ z, q z ∂muN n = 1

/-- Entropy of the marginal on `J`, relative to Haar probability. -/
noncomputable def ent {n : ℕ} (q : Wd n → ℝ) (J : Finset (Fin n)) : ℝ :=
  -∫ z, avg J q z * Real.log (avg J q z) ∂muN n

section Ent

variable {n : ℕ} {q : Wd n → ℝ}

theorem IsPD.avg_pos (hq : IsPD q) (J : Finset (Fin n)) (z : Wd n) : 0 < avg J q z :=
  Entropy.avg_pos J hq.cont hq.pos z

theorem IsPD.cont_log (hq : IsPD q) (J : Finset (Fin n)) :
    Continuous fun z => Real.log (avg J q z) :=
  (continuous_avg J hq.cont).log fun z => (hq.avg_pos J z).ne'

theorem IsPD.ent_eq (hq : IsPD q) (J : Finset (Fin n)) :
    ent q J = -∫ z, q z * Real.log (avg J q z) ∂muN n := by
  unfold ent
  have h := integral_mul_avg (J := J) (u := fun z => Real.log (avg J q z)) (F := q)
    ((depOn_avg J q).comp Real.log) (hq.cont_log J) hq.cont
  simp_rw [mul_comm (q _), ← h, mul_comm (avg J q _)]

theorem IsPD.ent_empty (hq : IsPD q) : ent q ∅ = 0 := by
  simp [ent, avg_empty, hq.int]

theorem avg_univ (z : Wd n) : avg univ q z = q z := by simp [avg]

theorem IsPD.ent_univ (_ : IsPD q) : ent q univ = -∫ z, q z * Real.log (q z) ∂muN n := by
  simp [ent, avg_univ]

/-- Conditioning on more coordinates decreases entropy. -/
theorem IsPD.ent_submod (hq : IsPD q) {J K : Finset (Fin n)} (hJK : J ⊆ K) {i : Fin n}
    (hi : i ∉ K) :
    ent q (insert i K) - ent q K ≤ ent q (insert i J) - ent q J := by
  set a := avg (insert i K) q with ha
  set b := avg K q with hb
  set c := avg (insert i J) q with hc
  set d := avg J q with hd
  have pa := hq.avg_pos (insert i K)
  have pb := hq.avg_pos K
  have pc := hq.avg_pos (insert i J)
  have pd := hq.avg_pos J
  have ca := continuous_avg (insert i K) hq.cont
  have cb := continuous_avg K hq.cont
  have cc' := continuous_avg (insert i J) hq.cont
  have cd := continuous_avg J hq.cont
  have la := hq.cont_log (insert i K)
  have lb := hq.cont_log K
  have lc := hq.cont_log (insert i J)
  have ld := hq.cont_log J
  have hsub : insert i J ⊆ insert i K := Finset.insert_subset_insert i hJK
  have hinter : insert i J ∩ K = J := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h, h2⟩
      · exact absurd h2 hi
      · exact h
    · intro h; exact ⟨Or.inr h, hJK h⟩
  -- the integral of the reversed ratio is one
  have hratio : ∫ z, q z * (b z * c z / (a z * d z)) ∂muN n = 1 := by
    have cu : Continuous fun z => b z * c z / (a z * d z) :=
      (cb.fun_mul cc').div₀ (ca.fun_mul cd) fun z => (mul_pos (pa z) (pd z)).ne'
    have dep : DepOn (insert i K) fun z => b z * c z / (a z * d z) :=
      (((depOn_avg K q).mono (Finset.subset_insert i K)).comp₂
        ((depOn_avg (insert i J) q).mono hsub) (· * ·)).comp₂
      ((depOn_avg (insert i K) q).comp₂ ((depOn_avg J q).mono
        (hJK.trans (Finset.subset_insert i K))) (· * ·)) (· / ·)
    have e1 : ∫ z, q z * (b z * c z / (a z * d z)) ∂muN n =
        ∫ z, (c z / d z) * b z ∂muN n := by
      have h := integral_mul_avg (J := insert i K) dep cu hq.cont
      simp_rw [mul_comm (q _), ← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have : a z ≠ 0 := (pa z).ne'; have : d z ≠ 0 := (pd z).ne'
      simp only
      change b z * c z / (a z * d z) * a z = c z / d z * b z
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero ‹a z ≠ 0› ‹d z ≠ 0›) ‹d z ≠ 0›]
      ring
    have dep2 : DepOn (insert i J) fun z => c z / d z :=
      (depOn_avg (insert i J) q).comp₂ ((depOn_avg J q).mono (Finset.subset_insert i J)) (· / ·)
    have cu2 : Continuous fun z => c z / d z := cc'.div₀ cd fun z => (pd z).ne'
    rw [e1, ← integral_mul_avg dep2 cu2 cb]
    have e2 : ∀ z, c z / d z * avg (insert i J) b z = c z := by
      intro z
      rw [hb, avg_avg _ _ hq.cont, hinter]
      exact div_mul_cancel₀ _ (pd z).ne'
    rw [integral_congr_ae (Filter.Eventually.of_forall e2), hc, integral_avg _ hq.cont, hq.int]
  have key : 0 ≤ ∫ z, q z * (Real.log (a z) + Real.log (d z) - Real.log (b z) -
      Real.log (c z)) ∂muN n := by
    have h1 : ∫ z, (q z - q z * (b z * c z / (a z * d z))) ∂muN n = 0 := by
      rw [integral_sub (cont_integrable hq.cont) (cont_integrable
        (hq.cont.fun_mul ((cb.fun_mul cc').div₀ (ca.fun_mul cd)
          fun z => (mul_pos (pa z) (pd z)).ne'))),
        hratio, hq.int, sub_self]
    rw [← h1]
    refine integral_mono (cont_integrable (hq.cont.sub
      (hq.cont.fun_mul ((cb.fun_mul cc').div₀ (ca.fun_mul cd)
        fun z => (mul_pos (pa z) (pd z)).ne'))))
      (cont_integrable (hq.cont.fun_mul (((la.fun_add ld).fun_sub lb).fun_sub lc))) fun z => ?_
    have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos (pb z) (pc z)) (mul_pos (pa z) (pd z)))
    rw [Real.log_div (mul_pos (pb z) (pc z)).ne' (mul_pos (pa z) (pd z)).ne',
      Real.log_mul (pb z).ne' (pc z).ne', Real.log_mul (pa z).ne' (pd z).ne'] at hz
    have := mul_le_mul_of_nonneg_left hz (hq.pos z).le
    simp only
    linarith
  have split : ∫ z, q z * (Real.log (a z) + Real.log (d z) - Real.log (b z) -
      Real.log (c z)) ∂muN n = -ent q (insert i K) - ent q J + ent q K + ent q (insert i J) := by
    rw [hq.ent_eq, hq.ent_eq, hq.ent_eq, hq.ent_eq]
    have i1 : Continuous fun z => q z * Real.log (a z) := hq.cont.fun_mul la
    have i2 : Continuous fun z => q z * Real.log (b z) := hq.cont.fun_mul lb
    have i3 : Continuous fun z => q z * Real.log (c z) := hq.cont.fun_mul lc
    have i4 : Continuous fun z => q z * Real.log (d z) := hq.cont.fun_mul ld
    have e : ∀ z, q z * (Real.log (a z) + Real.log (d z) - Real.log (b z) - Real.log (c z)) =
        q z * Real.log (a z) + q z * Real.log (d z) - q z * Real.log (b z) -
          q z * Real.log (c z) := fun z => by ring
    simp_rw [e]
    rw [integral_sub (cont_integrable ((i1.fun_add i4).fun_sub i2)) (cont_integrable i3),
      integral_sub (cont_integrable (i1.fun_add i4)) (cont_integrable i2),
      integral_add (cont_integrable i1) (cont_integrable i4)]
    ring
  rw [split] at key
  linarith

end Ent

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## One-site densities -/

/-- A density matrix on one trit. -/
def IsDens (R : Matrix (ZMod 3) (ZMod 3) ℂ) : Prop := R.PosSemidef ∧ R.trace = 1

/-- The value of a one-site matrix on the first column. -/
noncomputable def wq (R : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) : ℝ :=
  (∑ a, ∑ b, col0 g a * star (col0 g b) * R a b).re

@[fun_prop]
theorem continuous_wq (R : Matrix (ZMod 3) (ZMod 3) ℂ) : Continuous (wq R) := by
  unfold wq
  exact Complex.continuous_re.comp (by fun_prop)

/-- Squared modulus of the pairing of a vector with the first column. -/
noncomputable def pw (v : ZMod 3 → ℂ) (g : U3) : ℝ := ‖∑ a, v a * col0 g a‖ ^ 2

@[fun_prop]
theorem continuous_pw (v : ZMod 3 → ℂ) : Continuous (pw v) := by
  unfold pw; fun_prop

theorem pw_nonneg (v : ZMod 3 → ℂ) (g : U3) : 0 ≤ pw v g := sq_nonneg _

theorem pw_le_one {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) (g : U3) : pw v g ≤ 1 := by
  unfold pw
  have h1 : ‖∑ a, v a * col0 g a‖ ≤ ∑ a, ‖v a‖ * ‖col0 g a‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _))
  calc ‖∑ a, v a * col0 g a‖ ^ 2 ≤ (∑ a, ‖v a‖ * ‖col0 g a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a, ‖v a‖ ^ 2) * ∑ a, ‖col0 g a‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = 1 := by rw [hv, col0_norm, one_mul]

/-- The rank-one matrix of a vector. -/
def pureM (v : ZMod 3 → ℂ) : Matrix (ZMod 3) (ZMod 3) ℂ := vecMulVec v (star v)

theorem pureM_apply (v : ZMod 3 → ℂ) (a b : ZMod 3) : pureM v a b = v a * star (v b) := rfl

theorem wq_pureM (v : ZMod 3 → ℂ) (g : U3) : wq (pureM v) g = pw v g := by
  have h : ∑ a, ∑ b, col0 g a * star (col0 g b) * pureM v a b =
      (∑ a, v a * col0 g a) * star (∑ a, v a * col0 g a) := by
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pureM_apply, star_mul']; ring
  unfold wq pw
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem isDens_pureM {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) : IsDens (pureM v) := by
  refine ⟨posSemidef_vecMulVec_self_star v, ?_⟩
  have h2 : ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hv]; simp
  rw [← h2, Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, pureM_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- Spectral decomposition into pure densities. -/
theorem IsDens.decomp {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) :
    ∃ (s : ZMod 3 → ℝ) (v : ZMod 3 → ZMod 3 → ℂ), (∀ j, 0 ≤ s j) ∧ ∑ j, s j = 1 ∧
      (∀ j, ∑ a, ‖v j a‖ ^ 2 = 1) ∧ ∀ a b, R a b = ∑ j, (s j : ℂ) * pureM (v j) a b := by
  have hH := hR.1.1
  refine ⟨hH.eigenvalues, fun j a => hH.eigenvectorBasis j a, hR.1.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · have h := hH.trace_eq_sum_eigenvalues
    rw [hR.2] at h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    simpa using h2.symm
  · intro j
    have h := hH.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    exact h
  · intro a b
    have h := hH.spectral_theorem
    have h2 := congrFun (congrFun h a) b
    rw [h2, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply, pureM_apply]
    simp; ring

theorem wq_decomp {R : Matrix (ZMod 3) (ZMod 3) ℂ} {s : ZMod 3 → ℝ} {v : ZMod 3 → ZMod 3 → ℂ}
    (h : ∀ a b, R a b = ∑ j, (s j : ℂ) * pureM (v j) a b) (g : U3) :
    wq R g = ∑ j, s j * pw (v j) g := by
  have e : ∑ a, ∑ b, col0 g a * star (col0 g b) * R a b =
      ∑ j, (s j : ℂ) * ∑ a, ∑ b, col0 g a * star (col0 g b) * pureM (v j) a b := by
    simp_rw [h, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  unfold wq
  rw [e, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, ← wq_pureM]; rfl

theorem IsDens.wq_mem {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (g : U3) :
    0 ≤ wq R g ∧ wq R g ≤ 1 := by
  obtain ⟨s, v, hs, h1, hv, h⟩ := hR.decomp
  rw [wq_decomp h]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hs j) (pw_nonneg _ _), ?_⟩
  calc ∑ j, s j * pw (v j) g ≤ ∑ j, s j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pw_le_one (hv j) g) (hs j)
    _ = 1 := by simp [h1]

/-- Continuity of positive real powers in the base. -/
theorem cont_rpow {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 < f x) (t : ℝ) : Continuous fun x => f x ^ t :=
  hf.rpow_const fun x => Or.inl (h0 x).ne'

/-- A fixed pure density. -/
noncomputable def e0 : Matrix (ZMod 3) (ZMod 3) ℂ := pureM (Pi.single 0 1)

theorem unit_single : ∑ a, ‖(Pi.single 0 1 : ZMod 3 → ℂ) a‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single 0] <;> simp +contextual

theorem isDens_e0 : IsDens e0 := isDens_pureM unit_single

theorem integral_mono_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hle : ∀ x, f x ≤ h x) :
    ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ :=
  integral_mono (cont_integrable hf) (cont_integrable hh) hle

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Mixtures of tilted one-site densities -/

/-- Squared Hilbert–Schmidt norm. -/
noncomputable def hs2 (Y : Matrix (ZMod 3) (ZMod 3) ℂ) : ℝ := ∑ a, ∑ b, ‖Y a b‖ ^ 2

theorem hs2_nonneg (Y : Matrix (ZMod 3) (ZMod 3) ℂ) : 0 ≤ hs2 Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem wq_sub (R T : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) :
    wq (R - T) g = wq R g - wq T g := by
  unfold wq
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.sub_apply]; ring

theorem wq_sq_le (Y : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) : wq Y g ^ 2 ≤ hs2 Y := by
  have h1 : |wq Y g| ≤ ∑ p : ZMod 3 × ZMod 3, (‖col0 g p.1‖ * ‖col0 g p.2‖) * ‖Y p.1 p.2‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
  have h2 : ∑ p : ZMod 3 × ZMod 3, (‖col0 g p.1‖ * ‖col0 g p.2‖) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← Finset.mul_sum, col0_norm, mul_one, col0_norm]
  have h3 : ∑ p : ZMod 3 × ZMod 3, ‖Y p.1 p.2‖ ^ 2 = hs2 Y := by
    rw [Fintype.sum_prod_type]; rfl
  calc wq Y g ^ 2 = |wq Y g| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = hs2 Y := by rw [h2, h3, one_mul]

theorem abs_wq_le (Y : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) : |wq Y g| ≤ √(hs2 Y) :=
  Real.abs_le_sqrt (wq_sq_le Y g)

/-- The complex sum defining `wq`. -/
noncomputable def wqC (Y : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) : ℂ :=
  ∑ a, ∑ b, col0 g a * star (col0 g b) * Y a b

@[fun_prop]
theorem continuous_wqC (Y : Matrix (ZMod 3) (ZMod 3) ℂ) : Continuous (wqC Y) := by
  unfold wqC; fun_prop

theorem integral_wqC (Y : Matrix (ZMod 3) (ZMod 3) ℂ) :
    ∫ g, wqC Y g ∂haarU = 1 / 3 * Y.trace := by
  unfold wqC
  rw [integral_finsetSum _ fun a _ => cont_integrable (by fun_prop)]
  have h : ∀ a, ∫ g, ∑ b, col0 g a * star (col0 g b) * Y a b ∂haarU = 1 / 3 * Y a a := by
    intro a
    rw [integral_finsetSum _ fun b _ => cont_integrable (by fun_prop)]
    simp_rw [integral_mul_const, mom2_eq]
    simp
  simp_rw [h, ← Finset.mul_sum]
  rfl

theorem integral_re' {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ}
    (hf : Continuous f) : ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re :=
  integral_re (𝕜 := ℂ) (cont_integrable hf)

theorem integral_wq (Y : Matrix (ZMod 3) (ZMod 3) ℂ) :
    ∫ g, wq Y g ∂haarU = (1 / 3 * Y.trace).re := by
  rw [← integral_wqC]
  exact integral_re (cont_integrable (continuous_wqC Y))

theorem wqC_real {Y : Matrix (ZMod 3) (ZMod 3) ℂ} (hY : Y.IsHermitian) (g : U3) :
    wqC Y g = (wq Y g : ℂ) := by
  have h : star (wqC Y g) = wqC Y g := by
    unfold wqC
    rw [star_sum, Finset.sum_congr rfl fun a _ => star_sum _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', star_mul', star_star, hY.apply a b]; ring
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem integral_wq_sq {Y : Matrix (ZMod 3) (ZMod 3) ℂ} (hY : Y.IsHermitian)
    (htr : Y.trace = 0) : ∫ g, wq Y g ^ 2 ∂haarU = hs2 Y / 12 := by
  have h1 : ((∫ g, wq Y g ^ 2 ∂haarU : ℝ) : ℂ) = ∫ g, wqC Y g * wqC Y g ∂haarU := by
    rw [← integral_complex_ofReal]
    congr 1; funext g
    rw [wqC_real hY]; push_cast; ring
  have h2 : ∀ g, wqC Y g * wqC Y g = ∑ a, ∑ b, ∑ c, ∑ d, Y a b * Y c d *
      (col0 g a * star (col0 g b) * (col0 g c * star (col0 g d))) := by
    intro g
    unfold wqC
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have h3 : ∫ g, wqC Y g * wqC Y g ∂haarU =
      ∑ a, ∑ b, ∑ c, ∑ d, Y a b * Y c d * mom4 a b c d := by
    simp_rw [h2]
    rw [integral_finsetSum _ fun a _ => cont_integrable (by fun_prop)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => cont_integrable (by fun_prop)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => cont_integrable (by fun_prop)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ => cont_integrable (by fun_prop)]
    exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _
  have h4 : ∑ a, ∑ b, ∑ c, ∑ d, Y a b * Y c d * mom4 a b c d =
      1 / 12 * (Y.trace * Y.trace + ∑ a, ∑ b, Y a b * Y b a) := by
    have e1 : ∀ a b c d : ZMod 3, (if a = b ∧ c = d then (1 : ℂ) else 0) =
        if d = c then (if b = a then 1 else 0) else 0 := by
      intro a b c d
      rw [← ite_and]
      exact ite_congr (propext ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩)
        (fun _ => rfl) fun _ => rfl
    have e2 : ∀ a b c d : ZMod 3, (if a = d ∧ c = b then (1 : ℂ) else 0) =
        if d = a then (if c = b then 1 else 0) else 0 := by
      intro a b c d
      rw [← ite_and]
      exact ite_congr (propext ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩)
        (fun _ => rfl) fun _ => rfl
    have e : ∀ a b c d : ZMod 3, Y a b * Y c d * mom4 a b c d =
        1 / 12 * (if d = c then (if b = a then Y a b * Y c d else 0) else 0) +
        1 / 12 * (if d = a then (if c = b then Y a b * Y c d else 0) else 0) := by
      intro a b c d
      rw [mom4_eq, e1, e2]
      split_ifs <;> ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← mul_add]
    congr 1; congr 1
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    · simp
  have h5 : ∑ a, ∑ b, Y a b * Y b a = ((hs2 Y : ℝ) : ℂ) := by
    unfold hs2; push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hY.apply b a, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h6 : ((∫ g, wq Y g ^ 2 ∂haarU : ℝ) : ℂ) = ((hs2 Y / 12 : ℝ) : ℂ) := by
    rw [h1, h3, h4, h5, htr]; push_cast; ring
  exact_mod_cast h6

theorem IsDens.sub_trace {R T : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (hT : IsDens T) :
    (R - T).trace = 0 := by rw [Matrix.trace_sub, hR.2, hT.2, sub_self]

theorem IsDens.integral_wq_sub {R T : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R)
    (hT : IsDens T) : ∫ g, wq (R - T) g ∂haarU = 0 := by
  rw [integral_wq, hR.sub_trace hT]; simp

section Mixture

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [SecondCountableTopology S]
  [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] {P : Measure S}
  [IsProbabilityMeasure P] {ω : S → ℝ} {R : S → Matrix (ZMod 3) (ZMod 3) ℂ}

/-- Data of a continuous mixture. -/
structure IsMix (P : Measure S) (ω : S → ℝ) (R : S → Matrix (ZMod 3) (ZMod 3) ℂ) : Prop where
  cω : Continuous ω
  ω0 : ∀ s, 0 ≤ ω s
  ω1 : ∫ s, ω s ∂P = 1
  cR : ∀ a b, Continuous fun s => R s a b
  dens : ∀ s, IsDens (R s)

theorem IsMix.continuous_wq₂ (h : IsMix P ω R) : Continuous fun p : S × U3 => wq (R p.1) p.2 := by
  have cR := h.cR
  unfold wq
  exact Complex.continuous_re.comp (by fun_prop)

/-- Fibre integrals of continuous kernels are continuous. -/
theorem cont_fibre {F : S → U3 → ℝ} (hF : Continuous fun p : S × U3 => F p.1 p.2) :
    Continuous fun g => ∫ s, F s g ∂P :=
  continuous_param (F := fun g s => F s g) (hF.comp continuous_swap)

theorem IsMix.integral_const (h : IsMix P ω R) (c : ℝ) : ∫ s, ω s * c ∂P = c := by
  rw [integral_mul_const, h.ω1, one_mul]

end Mixture

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Decoupling by two auxiliary words -/

/-- Monotonicity for continuous integrands on words. -/
theorem integral_mono_cont' {n : ℕ} {f h : Wd n → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hle : ∀ x, f x ≤ h x) :
    ∫ x, f x ∂muN n ≤ ∫ x, h x ∂muN n :=
  integral_mono (cont_integrable hf) (cont_integrable hh) hle

section Decouple

variable {n : ℕ} {q : Wd n → ℝ}

theorem compl_pw (A : Finset (Fin n)) (z w : Wd n) :
    Aᶜ.piecewise z w = A.piecewise w z := by
  funext i
  by_cases h : i ∈ A <;> simp [h]

theorem pw_pw (A : Finset (Fin n)) (z w : Wd n) :
    A.piecewise (A.piecewise z w) (A.piecewise w z) = z := by
  funext i
  by_cases h : i ∈ A <;> simp [h]

/-- Functions of complementary coordinates are independent. -/
theorem integral_indep (A : Finset (Fin n)) {u v : Wd n → ℝ} (hu : DepOn A u) (hv : DepOn Aᶜ v)
    (cu : Continuous u) (cv : Continuous v) :
    ∫ w, u w * v w ∂muN n = (∫ w, u w ∂muN n) * ∫ w, v w ∂muN n := by
  rw [← integral_mul_avg hu cu cv]
  have h : ∀ z, avg A v z = ∫ w, v w ∂muN n := by
    intro z
    unfold avg
    congr 1; funext w
    exact hv _ _ fun i hi => by simp [Finset.mem_compl.mp hi]
  simp_rw [h]
  exact integral_mul_const _ _

/-- The coupled law of a word and two auxiliary half words. -/
noncomputable def coup (q : Wd n → ℝ) (A : Finset (Fin n)) (z w : Wd n) : ℝ :=
  q z * q (A.piecewise z w) * q (A.piecewise w z) / (avg A q z * avg Aᶜ q z)

theorem coup_compl (q : Wd n → ℝ) (A : Finset (Fin n)) (z w : Wd n) :
    coup q Aᶜ z w = coup q A z w := by
  unfold coup
  rw [compl_pw, compl_pw, compl_compl]; ring

theorem IsPD.coup_pos (hq : IsPD q) (A : Finset (Fin n)) (z w : Wd n) : 0 < coup q A z w :=
  div_pos (mul_pos (mul_pos (hq.pos _) (hq.pos _)) (hq.pos _))
    (mul_pos (hq.avg_pos _ _) (hq.avg_pos _ _))

theorem cont_pwL (A : Finset (Fin n)) :
    Continuous fun p : Wd n × Wd n => A.piecewise p.1 p.2 :=
  continuous_pw' A continuous_fst continuous_snd

theorem cont_pwR (A : Finset (Fin n)) :
    Continuous fun p : Wd n × Wd n => A.piecewise p.2 p.1 :=
  continuous_pw' A continuous_snd continuous_fst

theorem IsPD.cont_coup (hq : IsPD q) (A : Finset (Fin n)) :
    Continuous fun p : Wd n × Wd n => coup q A p.1 p.2 := by
  unfold coup
  exact (((hq.cont.comp continuous_fst).fun_mul (hq.cont.comp (cont_pwL A))).mul
    (hq.cont.comp (cont_pwR A))).div₀
    (((continuous_avg A hq.cont).comp continuous_fst).mul
      ((continuous_avg Aᶜ hq.cont).comp continuous_fst))
    fun p => (mul_pos (hq.avg_pos A p.1) (hq.avg_pos Aᶜ p.1)).ne'

theorem IsPD.coup_marg₀ (hq : IsPD q) (A : Finset (Fin n)) (z : Wd n) :
    ∫ w, coup q A z w ∂muN n = q z := by
  have h1 : ∫ w, q (A.piecewise w z) * q (A.piecewise z w) ∂muN n = avg Aᶜ q z * avg A q z := by
    rw [integral_indep A (u := fun w => q (A.piecewise w z)) (v := fun w => q (A.piecewise z w))]
    · unfold avg
      simp_rw [compl_pw]
    · intro w w' hw
      simp only
      congr 1; funext i
      by_cases h : i ∈ A
      · simp [h, hw i h]
      · simp [h]
    · intro w w' hw
      simp only
      congr 1; funext i
      by_cases h : i ∈ A
      · simp [h]
      · simp [h, hw i (Finset.mem_compl.mpr h)]
    · exact hq.cont.comp (continuous_pw' A continuous_id continuous_const)
    · exact hq.cont.comp (continuous_pw' A continuous_const continuous_id)
  have h2 : ∀ w, coup q A z w = q z / (avg A q z * avg Aᶜ q z) *
      (q (A.piecewise w z) * q (A.piecewise z w)) := fun w => by unfold coup; ring
  simp_rw [h2]
  rw [integral_const_mul, h1]
  have := (hq.avg_pos A z).ne'
  have := (hq.avg_pos Aᶜ z).ne'
  field_simp

theorem IsPD.coup_marg₁ (hq : IsPD q) (A : Finset (Fin n)) {φ : Wd n → ℝ} (hφ : Continuous φ) :
    ∫ z, ∫ w, coup q A z w * φ (A.piecewise z w) ∂muN n ∂muN n = ∫ z, q z * φ z ∂muN n := by
  set F : Wd n → Wd n → ℝ := fun y y' =>
    q (A.piecewise y y') * q y * q y' / (avg A q y * avg Aᶜ q y') * φ y with hF
  have cF : Continuous F.uncurry := by
    refine Continuous.fun_mul (Continuous.div₀ ?_ ?_ ?_) (hφ.comp continuous_fst)
    · exact ((hq.cont.comp (cont_pwL A)).fun_mul (hq.cont.comp continuous_fst)).mul
        (hq.cont.comp continuous_snd)
    · exact ((continuous_avg A hq.cont).comp continuous_fst).mul
        ((continuous_avg Aᶜ hq.cont).comp continuous_snd)
    · exact fun p => (mul_pos (hq.avg_pos A p.1) (hq.avg_pos Aᶜ p.2)).ne'
  have h1 : ∀ z w, coup q A z w * φ (A.piecewise z w) =
      F (A.piecewise z w) (A.piecewise w z) := by
    intro z w
    have e1 : avg A q (A.piecewise z w) = avg A q z := (depOn_avg A q).pw z w
    have e2 : avg Aᶜ q (A.piecewise w z) = avg Aᶜ q z := by
      rw [← compl_pw]; exact (depOn_avg Aᶜ q).pw z w
    simp only [hF, pw_pw, e1, e2]
    unfold coup; ring
  simp_rw [h1]
  rw [integral_exch A cF]
  congr 1; funext y
  have h2 : ∀ y', F y y' = q y * φ y / avg A q y *
      (q (A.piecewise y y') / avg Aᶜ q y' * q y') := by
    intro y'
    have := (hq.avg_pos A y).ne'
    have := (hq.avg_pos Aᶜ y').ne'
    simp only [hF]; field_simp
  simp_rw [h2]
  have dep : DepOn Aᶜ fun y' => q (A.piecewise y y') / avg Aᶜ q y' := by
    refine DepOn.comp₂ (u := fun y' => q (A.piecewise y y')) ?_ (depOn_avg Aᶜ q) (· / ·)
    intro w w' hw
    simp only
    congr 1; funext i
    by_cases h : i ∈ A
    · simp [h]
    · simp [h, hw i (Finset.mem_compl.mpr h)]
  rw [integral_const_mul, ← integral_mul_avg dep
    ((hq.cont.comp (continuous_pw' A continuous_const continuous_id)).div₀
      (continuous_avg Aᶜ hq.cont) fun z => (hq.avg_pos _ z).ne') hq.cont]
  have h3 : ∀ y', q (A.piecewise y y') / avg Aᶜ q y' * avg Aᶜ q y' = q (A.piecewise y y') :=
    fun y' => div_mul_cancel₀ _ (hq.avg_pos _ _).ne'
  simp_rw [h3]
  change q y * φ y / avg A q y * avg A q y = _
  exact div_mul_cancel₀ _ (hq.avg_pos _ _).ne'

theorem IsPD.coup_marg₂ (hq : IsPD q) (A : Finset (Fin n)) {φ : Wd n → ℝ} (hφ : Continuous φ) :
    ∫ z, ∫ w, coup q A z w * φ (A.piecewise w z) ∂muN n ∂muN n = ∫ z, q z * φ z ∂muN n := by
  rw [← hq.coup_marg₁ Aᶜ hφ]
  simp_rw [coup_compl, compl_pw]

/-- Two auxiliary half words decouple directions from the word they test. The cost is the
relative entropy of the word plus twice the mutual information of the two halves. -/
theorem IsPD.decouple (hq : IsPD q) (A : Finset (Fin n)) {F a b : Wd n → ℝ}
    (cF : Continuous F) (ca : Continuous a) (cb : Continuous b) :
    ∃ w : Wd n, Real.exp (∫ z, q z * F z ∂muN n + ∫ z, q z * a z ∂muN n +
        ∫ z, q z * b z ∂muN n + ent q univ - 2 * (ent q A + ent q Aᶜ - ent q univ)) ≤
      ∫ z, Real.exp (F z + a (A.piecewise z w) + b (A.piecewise w z)) ∂muN n := by
  set qA := avg A q with hqA
  set qB := avg Aᶜ q with hqB
  have pA : ∀ z, 0 < qA z := hq.avg_pos A
  have pB : ∀ z, 0 < qB z := hq.avg_pos Aᶜ
  have cA := continuous_avg A hq.cont
  have cB := continuous_avg Aᶜ hq.cont
  have lA := hq.cont_log A
  have lB := hq.cont_log Aᶜ
  have lq : Continuous fun z => Real.log (q z) := hq.cont.log fun z => (hq.pos z).ne'
  set ρ : Wd n → ℝ := fun y => Real.log (q y) - Real.log (qA y) - Real.log (qB y) with hρ
  have cρ : Continuous ρ := (lq.fun_sub lA).fun_sub lB
  set G0 : Wd n → ℝ := fun z => F z - Real.log (q z) with hG0
  set G1 : Wd n → ℝ := fun y => a y - ρ y with hG1
  set G2 : Wd n → ℝ := fun y => b y - ρ y with hG2
  have c0 : Continuous G0 := cF.fun_sub lq
  have c1 : Continuous G1 := ca.fun_sub cρ
  have c2 : Continuous G2 := cb.fun_sub cρ
  set G : Wd n → Wd n → ℝ := fun z w =>
    G0 z + G1 (A.piecewise z w) + G2 (A.piecewise w z) with hG
  have cG : Continuous fun p : Wd n × Wd n => G p.1 p.2 :=
    ((c0.comp continuous_fst).fun_add (c1.comp (cont_pwL A))).fun_add (c2.comp (cont_pwR A))
  have cC := hq.cont_coup A
  set X := ∫ z, q z * F z ∂muN n + ∫ z, q z * a z ∂muN n +
        ∫ z, q z * b z ∂muN n + ent q univ - 2 * (ent q A + ent q Aᶜ - ent q univ) with hX
  set I : Wd n → ℝ := fun w =>
    ∫ z, Real.exp (F z + a (A.piecewise z w) + b (A.piecewise w z)) ∂muN n with hI
  -- pointwise factorization
  have fac : ∀ z w, coup q A z w * Real.exp (G z w) = (qA w * qB w) *
      Real.exp (F z + a (A.piecewise z w) + b (A.piecewise w z)) := by
    intro z w
    have e1 : qA (A.piecewise z w) = qA z := (depOn_avg A q).pw z w
    have e2 : qB (A.piecewise w z) = qB z := by
      rw [← compl_pw]; exact (depOn_avg Aᶜ q).pw z w
    have e3 : qA (A.piecewise w z) = qA w := (depOn_avg A q).pw w z
    have e4 : qB (A.piecewise z w) = qB w := by
      rw [← compl_pw]; exact (depOn_avg Aᶜ q).pw w z
    have e : G z w = (F z + a (A.piecewise z w) + b (A.piecewise w z)) +
        (Real.log (qA z) + Real.log (qB w) + Real.log (qA w) + Real.log (qB z) -
          Real.log (q z) - Real.log (q (A.piecewise z w)) - Real.log (q (A.piecewise w z))) := by
      simp only [hG, hG0, hG1, hG2, hρ, e1, e2, e3, e4]; ring
    rw [e, Real.exp_add]
    simp only [Real.exp_sub, Real.exp_add, Real.exp_log (pA _), Real.exp_log (pB _),
      Real.exp_log (hq.pos _)]
    have := (pA z).ne'; have := (pB z).ne'
    have := (hq.pos z).ne'; have := (hq.pos (A.piecewise z w)).ne'
    have := (hq.pos (A.piecewise w z)).ne'
    unfold coup
    change q z * q (A.piecewise z w) * q (A.piecewise w z) / (qA z * qB z) * _ = _
    field_simp
  -- mean of the exponent
  have k0 : Continuous fun p : Wd n × Wd n => coup q A p.1 p.2 * G0 p.1 :=
    cC.fun_mul (c0.comp continuous_fst)
  have k1 : Continuous fun p : Wd n × Wd n => coup q A p.1 p.2 * G1 (A.piecewise p.1 p.2) :=
    cC.fun_mul (c1.comp (cont_pwL A))
  have k2 : Continuous fun p : Wd n × Wd n => coup q A p.1 p.2 * G2 (A.piecewise p.2 p.1) :=
    cC.fun_mul (c2.comp (cont_pwR A))
  have s0 : ∀ z, Continuous fun w => coup q A z w * G0 z :=
    slice_right (H := fun z w => coup q A z w * G0 z) k0
  have s1 : ∀ z, Continuous fun w => coup q A z w * G1 (A.piecewise z w) :=
    slice_right (H := fun z w => coup q A z w * G1 (A.piecewise z w)) k1
  have s2 : ∀ z, Continuous fun w => coup q A z w * G2 (A.piecewise w z) :=
    slice_right (H := fun z w => coup q A z w * G2 (A.piecewise w z)) k2
  have i0 : Continuous fun z => ∫ w, coup q A z w * G0 z ∂muN n :=
    continuous_param (F := fun z w => coup q A z w * G0 z) k0
  have i1 : Continuous fun z => ∫ w, coup q A z w * G1 (A.piecewise z w) ∂muN n :=
    continuous_param (F := fun z w => coup q A z w * G1 (A.piecewise z w)) k1
  have i2 : Continuous fun z => ∫ w, coup q A z w * G2 (A.piecewise w z) ∂muN n :=
    continuous_param (F := fun z w => coup q A z w * G2 (A.piecewise w z)) k2
  have m0 : ∫ z, ∫ w, coup q A z w * G0 z ∂muN n ∂muN n = ∫ z, q z * G0 z ∂muN n := by
    simp_rw [integral_mul_const, hq.coup_marg₀]
  have mean : ∫ z, ∫ w, coup q A z w * G z w ∂muN n ∂muN n = X := by
    have e : ∀ z, ∫ w, coup q A z w * G z w ∂muN n = ∫ w, coup q A z w * G0 z ∂muN n +
        ∫ w, coup q A z w * G1 (A.piecewise z w) ∂muN n +
        ∫ w, coup q A z w * G2 (A.piecewise w z) ∂muN n := by
      intro z
      rw [← integral_add (cont_integrable (s0 z)) (cont_integrable (s1 z)),
        ← integral_add (cont_integrable ((s0 z).fun_add (s1 z)))
          (cont_integrable (s2 z))]
      congr 1; funext w
      simp only [hG]; ring
    simp_rw [e]
    rw [integral_add (cont_integrable (i0.fun_add i1))
      (cont_integrable i2), integral_add (cont_integrable i0)
      (cont_integrable i1), m0, hq.coup_marg₁ A c1, hq.coup_marg₂ A c2]
    have r0 : ∫ z, q z * G0 z ∂muN n = ∫ z, q z * F z ∂muN n + ent q univ := by
      rw [hq.ent_univ, ← sub_eq_add_neg, ← integral_sub (cont_integrable (hq.cont.fun_mul cF))
        (cont_integrable (hq.cont.fun_mul lq))]
      congr 1; funext z; simp only [hG0]; ring
    have rρ : ∫ z, q z * ρ z ∂muN n = ent q A + ent q Aᶜ - ent q univ := by
      rw [hq.ent_univ, hq.ent_eq, hq.ent_eq]
      have e : ∀ z, q z * ρ z = q z * Real.log (q z) - q z * Real.log (qA z) -
          q z * Real.log (qB z) := fun z => by simp only [hρ]; ring
      simp_rw [e]
      rw [integral_sub (cont_integrable ((hq.cont.fun_mul lq).fun_sub (hq.cont.fun_mul lA)))
        (cont_integrable (hq.cont.fun_mul lB)), integral_sub (cont_integrable (hq.cont.fun_mul lq))
        (cont_integrable (hq.cont.fun_mul lA))]
      ring
    have r1 : ∀ {f : Wd n → ℝ}, Continuous f → ∫ z, q z * (f z - ρ z) ∂muN n =
        ∫ z, q z * f z ∂muN n - (ent q A + ent q Aᶜ - ent q univ) := by
      intro f hf
      rw [← rρ, ← integral_sub (cont_integrable (hq.cont.fun_mul hf))
        (cont_integrable (hq.cont.fun_mul cρ))]
      congr 1; funext z; ring
    rw [r0]
    simp only [hG1, hG2]
    rw [r1 ca, r1 cb, hX]; ring
  -- Jensen for the exponential
  have mass : ∫ z, ∫ w, coup q A z w ∂muN n ∂muN n = 1 := by
    simp_rw [hq.coup_marg₀]; exact hq.int
  have cE : Continuous fun p : Wd n × Wd n => coup q A p.1 p.2 * Real.exp (G p.1 p.2) :=
    cC.fun_mul (Real.continuous_exp.comp cG)
  have jens : Real.exp X ≤ ∫ z, ∫ w, coup q A z w * Real.exp (G z w) ∂muN n ∂muN n := by
    have kG : Continuous fun p : Wd n × Wd n => coup q A p.1 p.2 * G p.1 p.2 := cC.fun_mul cG
    have kL : Continuous fun p : Wd n × Wd n =>
        Real.exp X * ((1 - X) * coup q A p.1 p.2 + coup q A p.1 p.2 * G p.1 p.2) :=
      ((cC.const_mul _).fun_add kG).const_mul _
    have sC : ∀ z, Continuous fun w => coup q A z w := slice_right cC
    have sG : ∀ z, Continuous fun w => coup q A z w * G z w :=
      slice_right (H := fun z w => coup q A z w * G z w) kG
    have iC : Continuous fun z => ∫ w, coup q A z w ∂muN n :=
      continuous_param (F := fun z w => coup q A z w) cC
    have iG : Continuous fun z => ∫ w, coup q A z w * G z w ∂muN n :=
      continuous_param (F := fun z w => coup q A z w * G z w) kG
    have h1 : ∫ z, ∫ w, Real.exp X * ((1 - X) * coup q A z w + coup q A z w * G z w)
        ∂muN n ∂muN n ≤ ∫ z, ∫ w, coup q A z w * Real.exp (G z w) ∂muN n ∂muN n := by
      refine integral_mono_cont'
        (continuous_param (F := fun z w => Real.exp X * ((1 - X) * coup q A z w +
          coup q A z w * G z w)) kL)
        (continuous_param (F := fun z w => coup q A z w * Real.exp (G z w)) cE) fun z =>
        integral_mono_cont' (slice_right (H := fun z w => Real.exp X * ((1 - X) * coup q A z w +
          coup q A z w * G z w)) kL z)
          (slice_right (H := fun z w => coup q A z w * Real.exp (G z w)) cE z) fun w => ?_
      have h2 := Real.add_one_le_exp (G z w - X)
      have h3 : Real.exp (G z w) = Real.exp X * Real.exp (G z w - X) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h3]
      have h4 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (hq.coup_pos A z w).le (Real.exp_pos X).le)
      nlinarith
    refine le_trans (le_of_eq ?_) h1
    have e : ∀ z, ∫ w, Real.exp X * ((1 - X) * coup q A z w + coup q A z w * G z w) ∂muN n =
        Real.exp X * ((1 - X) * ∫ w, coup q A z w ∂muN n +
          ∫ w, coup q A z w * G z w ∂muN n) := by
      intro z
      rw [integral_const_mul, integral_add (cont_integrable ((sC z).const_mul _))
        (cont_integrable (sG z)), integral_const_mul]
    simp_rw [e]
    rw [integral_const_mul, integral_add (cont_integrable (iC.const_mul _))
      (cont_integrable iG), integral_const_mul, mass, mean]
    ring
  -- choose the auxiliary word
  have cH : Continuous fun p : Wd n × Wd n =>
      Real.exp (F p.1 + a (A.piecewise p.1 p.2) + b (A.piecewise p.2 p.1)) :=
    Real.continuous_exp.comp (((cF.comp continuous_fst).fun_add (ca.comp (cont_pwL A))).add
      (cb.comp (cont_pwR A)))
  have cI : Continuous I :=
    continuous_param (F := fun w z => Real.exp (F z + a (A.piecewise z w) + b (A.piecewise w z)))
      (cH.comp continuous_swap)
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Wd n))
    cI.continuousOn
  refine ⟨w, ?_⟩
  have h1 : ∫ z, ∫ w, coup q A z w * Real.exp (G z w) ∂muN n ∂muN n =
      ∫ w, qA w * qB w * I w ∂muN n := by
    simp_rw [fac]
    have cS : Continuous (Function.uncurry fun (z w : Wd n) => (qA w * qB w) *
        Real.exp (F z + a (A.piecewise z w) + b (A.piecewise w z))) :=
      ((cA.comp continuous_snd).fun_mul (cB.comp continuous_snd)).fun_mul cH
    rw [integral_integral_swap (cont_integrable cS)]
    simp_rw [integral_const_mul]
    rfl
  have h2 : ∫ w, qA w * qB w ∂muN n = 1 := by
    rw [integral_indep A (depOn_avg A q) (depOn_avg Aᶜ q) cA cB,
      integral_avg _ hq.cont, integral_avg _ hq.cont, hq.int, one_mul]
  have h3 : ∫ w', qA w' * qB w' * I w' ∂muN n ≤ ∫ w', qA w' * qB w' * I w ∂muN n :=
    integral_mono_cont' ((cA.fun_mul cB).fun_mul cI)
      ((cA.fun_mul cB).fun_mul continuous_const) fun w' =>
      mul_le_mul_of_nonneg_left (hw (Set.mem_univ w')) (mul_pos (pA w') (pB w')).le
  rw [integral_mul_const, h2, one_mul, ← h1] at h3
  exact jens.trans h3

theorem continuous_upd (i : Fin n) :
    Continuous fun p : Wd n × U3 => Function.update p.1 i p.2 :=
  continuous_fst.update i continuous_snd

end Decouple

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## The averaged measurement in the direction of a density -/

theorem qf_star {α : Type*} [Fintype α] {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : α → ℂ) :
    star (qf A f) = qf A f := by
  classical
  rw [qf_eq_sum, star_sum, Finset.sum_congr rfl fun a _ => star_sum _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_mul', star_star, hA.apply a b]; ring

theorem psd_of_re {α : Type*} [Fintype α] {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (h : ∀ f, 0 ≤ (qf A f).re) : A.PosSemidef := by
  classical
  refine .of_dotProduct_mulVec_nonneg hA fun f => ?_
  exact Complex.nonneg_iff.mpr ⟨h f, (Complex.conj_eq_iff_im.mp (qf_star hA f)).symm⟩

theorem pure_dist {x v : ZMod 3 → ℂ} (hx : ∑ a, ‖x a‖ ^ 2 = 1) (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    hs2 (pureM x - pureM v) = 2 - 2 * ‖∑ a, star (v a) * x a‖ ^ 2 := by
  have cast : ∀ {w : ZMod 3 → ℂ}, ∑ a, ‖w a‖ ^ 2 = 1 →
      w 0 * star (w 0) + w 1 * star (w 1) + w 2 * star (w 2) = 1 := by
    intro w hw
    have h2 : ((∑ a, ‖w a‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hw]; simp
    rw [← h2, sum_zmod3]
    push_cast
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have cx := cast hx
  have cv := cast hv
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h : ((hs2 (pureM x - pureM v) : ℝ) : ℂ) =
      ((2 - 2 * ‖∑ a, star (v a) * x a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, nsq]
    unfold hs2
    simp only [sum_zmod3, Complex.ofReal_add, nsq, Matrix.sub_apply, pureM_apply, star_sub,
      star_mul', star_add, star_star]
    push_cast
    linear_combination (x 0 * star (x 0) + x 1 * star (x 1) + x 2 * star (x 2) + 1) * cx +
      (v 0 * star (v 0) + v 1 * star (v 1) + v 2 * star (v 2) + 1) * cv
  exact_mod_cast h

/-- The one-site damping operator in direction `conj v`. -/
noncomputable def Vm (ρ : ℝ) (v : ZMod 3 → ℂ) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  (ρ : ℂ) • 1 + ((1 - ρ : ℝ) : ℂ) • pureM (star v)

theorem Vm_herm (ρ : ℝ) (v : ZMod 3 → ℂ) : (Vm ρ v).IsHermitian := by
  unfold Vm
  ext a b
  have h : star (pureM (star v) b a) = pureM (star v) a b := by
    simp only [pureM_apply, star_mul', star_star, Pi.star_apply]; ring
  have h1 : star ((1 : Matrix (ZMod 3) (ZMod 3) ℂ) b a) = (1 : Matrix (ZMod 3) (ZMod 3) ℂ) a b := by
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    star_add, star_mul', h, h1, Complex.star_def, Complex.conj_ofReal]

theorem qf_pureM (x y : ZMod 3 → ℂ) :
    qf (pureM x) y = ((‖∑ a, star (x a) * y a‖ ^ 2 : ℝ) : ℂ) := by
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [qf_eq_sum, nsq, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pureM_apply, star_mul', star_star]; ring

theorem qf_one' (y : ZMod 3 → ℂ) : qf 1 y = ((∑ a, ‖y a‖ ^ 2 : ℝ) : ℂ) := by
  unfold qf
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

theorem qf_Vm (ρ : ℝ) (v y : ZMod 3 → ℂ) : qf (Vm ρ v) y =
    ((ρ * ∑ a, ‖y a‖ ^ 2 + (1 - ρ) * ‖∑ a, v a * y a‖ ^ 2 : ℝ) : ℂ) := by
  unfold Vm
  rw [qf_add, qf_smul, qf_smul, qf_one', qf_pureM]
  simp only [Pi.star_apply, star_star]
  push_cast; ring

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## The density of a word measurement and its moments -/

section Forms

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem star_qf (A : Matrix α α ℂ) (f : α → ℂ) : star (qf A f) = qf Aᴴ f := by
  rw [qf_eq_sum, qf_eq_sum, star_sum, Finset.sum_congr rfl fun a _ => star_sum _ _,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_mul', star_star, Matrix.conjTranspose_apply]; ring

theorem qf_sum {S : Type*} (s : Finset S) (M : S → Matrix α α ℂ) (f : α → ℂ) :
    qf (∑ j ∈ s, M j) f = ∑ j ∈ s, qf (M j) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add, ih]

theorem qf_one (f : α → ℂ) : qf 1 f = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold qf
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tens_one : tens (fun _ : ι => (1 : Matrix α α ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tens_update_apply (A : ι → Matrix α α ℂ) (i : ι) (B : Matrix α α ℂ) (x y : ι → α) :
    tens (Function.update A i B) x y =
      B (x i) (y i) * ∏ j ∈ univ.erase i, A j (x j) (y j) := by
  unfold tens
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Linearity of the tensor form in one site. -/
theorem qf_update (A : ι → Matrix α α ℂ) (i : ι) (B : Matrix α α ℂ) (f : (ι → α) → ℂ) :
    qf (tens (Function.update A i B)) f =
      ∑ a, ∑ b, B a b * qf (tens (Function.update A i (Matrix.single a b 1))) f := by
  have h : tens (Function.update A i B) =
      ∑ a, ∑ b, B a b • tens (Function.update A i (Matrix.single a b 1)) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, tens_update_apply, smul_eq_mul,
      Matrix.single_apply]
    simp [ite_and]
  rw [h, qf_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [qf_sum]
  exact Finset.sum_congr rfl fun b _ => qf_smul _ _ _

/-- Two-copy forms with product sites. -/
theorem qf_dbl_prod (K L : ι → Matrix α α ℂ) (f : (ι → α) → ℂ) :
    qf (tens (fun i => (fun p q => K i p.1 q.1 * L i p.2 q.2 : Matrix (α × α) (α × α) ℂ)))
      (dbl f) = qf (tens K) f * qf (tens L) f := by
  rw [qf_eq_sum]
  rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp_rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm.sum_comp
    (fun q => star (dbl f _) * _ * dbl f q), Fintype.sum_prod_type]
  rw [qf_eq_sum, qf_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [tens, Finset.prod_mul_distrib, dbl, Equiv.arrowProdEquivProdArrow,
    Equiv.coe_fn_symm_mk, star_mul']
  ring

end Forms

section Word

variable {n : ℕ}

theorem continuous_tens {Y α : Type*} [TopologicalSpace Y] {K : Fin n → Y → Matrix α α ℂ}
    (hK : ∀ i a b, Continuous fun y => K i y a b) (x x' : Fin n → α) :
    Continuous fun y => tens (fun i => K i y) x x' := by
  unfold tens
  exact continuous_finsetProd _ fun i _ => hK i _ _

theorem continuous_qf {Y α : Type*} [TopologicalSpace Y] [Fintype α] [DecidableEq α]
    {M : Y → Matrix α α ℂ} (hM : ∀ a b, Continuous fun y => M y a b) (f : α → ℂ) :
    Continuous fun y => qf (M y) f := by
  simp_rw [qf_eq_sum]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_const.fun_mul (hM x y)).fun_mul continuous_const

/-- Independence of the sites of a random tensor. -/
theorem integral_qf_tens {α : Type*} [Fintype α] [DecidableEq α]
    {K : Fin n → U3 → Matrix α α ℂ} (hK : ∀ i a b, Continuous fun g => K i g a b)
    (f : (Fin n → α) → ℂ) :
    ∫ z : Wd n, qf (tens fun i => K i (z i)) f ∂muN n =
      qf (tens fun i => (fun a b => ∫ g, K i g a b ∂haarU : Matrix α α ℂ)) f := by
  have c : ∀ x y, Continuous fun z : Wd n => tens (fun i => K i (z i)) x y :=
    continuous_tens (K := fun i (z : Wd n) => K i (z i))
      fun i a b => (hK i a b).comp (continuous_apply i)
  simp_rw [qf_eq_sum]
  rw [integral_finsetSum _ fun x _ => cont_integrable (continuous_finsetSum _ fun y _ =>
    (continuous_const.fun_mul (c x y)).fun_mul continuous_const)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => cont_integrable
    ((continuous_const.fun_mul (c x y)).fun_mul continuous_const)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, integral_const_mul]
  congr 2
  exact integral_fintype_prod_eq_prod (fun i g => K i g (x i) (y i))

theorem one_psd : (1 : Matrix (ZMod 3) (ZMod 3) ℂ).PosSemidef := Matrix.PosSemidef.one

theorem smul_psd {α : Type*} [Fintype α] {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := hA.smul (Complex.zero_le_real.mpr hc)

/-- Identity plus or minus the swap. -/
def swD (σ : ℝ) : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ := fun p q =>
  (if p = q then 1 else 0) + (σ : ℂ) * (if p = q.swap then 1 else 0)

theorem swD_psd {σ : ℝ} (hσ : σ * σ = 1) : (swD σ).PosSemidef := by
  have hs : (σ : ℂ) * σ = 1 := by rw [← Complex.ofReal_mul, hσ]; simp
  have h : swD σ = (((1 / 2 : ℝ)) : ℂ) • ((swD σ)ᴴ * swD σ) := by
    ext p q
    rw [Matrix.smul_apply, Matrix.mul_apply]
    have e : ∀ r, (swD σ)ᴴ p r * swD σ r q =
        ((if r = p then 1 else 0) + (σ : ℂ) * (if r = p.swap then 1 else 0)) * swD σ r q := by
      intro r
      rw [Matrix.conjTranspose_apply]
      congr 1
      unfold swD
      rw [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      split_ifs <;> simp
    simp_rw [e, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold swD
    have c1 : (p.swap = q) = (p = q.swap) := by
      rw [eq_iff_iff]
      exact ⟨fun h => by rw [← h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    have c2 : (p.swap = q.swap) = (p = q) := by
      rw [eq_iff_iff]; exact Prod.swap_injective.eq_iff
    rw [smul_eq_mul]
    simp only [c1, c2]
    push_cast
    linear_combination (-(1 / 2 : ℂ)) * (if p = q then 1 else 0) * hs
  rw [h]
  exact smul_psd (Matrix.posSemidef_conjTranspose_mul_self _) (by norm_num)

theorem swapMix_psd : swapMix.PosSemidef := by
  have h : swapMix = ((10 / 16 : ℝ) : ℂ) • 1 + ((3 / 16 : ℝ) : ℂ) • swD 1 := by
    ext p q
    simp only [swapMix, swD, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  rw [h]
  exact (smul_psd Matrix.PosSemidef.one (by norm_num)).add
    (smul_psd (swD_psd (by norm_num)) (by norm_num))

end Word

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## The normalized free energy -/

section Free

/-- Differentiation of a power integral in the exponent. -/
theorem hasDerivAt_integral_rpow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 < f x) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, f x ^ s ∂μ) (∫ x, f x ^ t * Real.log (f x) ∂μ) t := by
  have cl : Continuous fun x => Real.log (f x) := hf.log fun x => (h0 x).ne'
  have cj : Continuous fun p : ℝ × X => f p.2 ^ p.1 * Real.log (f p.2) := by
    refine Continuous.fun_mul ?_ (cl.comp continuous_snd)
    exact (hf.comp continuous_snd).rpow continuous_fst fun p => Or.inl (h0 p.2).ne'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn cj.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => f x ^ s) (F' := fun s x => f x ^ s * Real.log (f x)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t one_pos) ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · exact Filter.Eventually.of_forall fun s => (cont_rpow hf h0 s).aestronglyMeasurable
  · exact cont_integrable (cont_rpow hf h0 t)
  · exact ((cont_rpow hf h0 t).fun_mul cl).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x s hs => hC (s, x) ⟨hs, Set.mem_univ x⟩
  · exact Filter.Eventually.of_forall fun x s _ =>
      (Real.hasStrictDerivAt_const_rpow (h0 x) s).hasDerivAt

end Free

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## From damping operators to a product of phases -/

section Interface

variable {n : ℕ}

/-- Product of one-site phases. -/
def phaseProd (u : Fin n → ZMod 3 → ℂ) (x : Fin n → ZMod 3) : ℂ := ∏ i : Fin n, u i (x i)

/-- Conditional expectation given the coordinates in `I`, under uniform trits. -/
noncomputable def condExp (I : Finset (Fin n)) (h : (Fin n → ZMod 3) → ℂ)
    (x : Fin n → ZMod 3) : ℂ :=
  ((3 : ℝ) ^ (-((Finset.univ \ I).card : ℤ)) : ℝ) *
    ∑ y : Fin n → ZMod 3 with (∀ i ∈ I, y i = x i), h y

/-- Mean energy of the conditional expectations of `f` against a product of phases, given a
uniformly random set of coordinates. -/
noncomputable def decayEnergy (f : (Fin n → ZMod 3) → ℂ) (u : Fin n → ZMod 3 → ℂ) : ℝ :=
  ((2 : ℝ) ^ (-(n : ℤ)) : ℝ) *
    ∑ I : Finset (Fin n), ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) *
      ∑ x : Fin n → ZMod 3, ‖condExp I (fun y => f y * star (phaseProd u y)) x‖ ^ 2

end Interface

section Power

variable {n : ℕ}

theorem pureM_star_mul_self {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    pureM (star v) * pureM (star v) = pureM (star v) := by
  have h : ∑ a, v a * star (v a) = 1 := by
    have h2 : ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hv]; simp
    rw [← h2]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  ext a b
  rw [Matrix.mul_apply]
  simp only [pureM_apply, Pi.star_apply, star_star]
  calc ∑ c, star (v a) * v c * (star (v c) * v b)
      = star (v a) * (∑ c, v c * star (v c)) * v b := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [h, mul_one]

theorem Vm_mul {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) (ρ σ : ℝ) :
    Vm ρ v * Vm σ v = Vm (ρ * σ) v := by
  unfold Vm
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, pureM_star_mul_self hv, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, add_assoc, ← add_smul, ← add_smul]
  congr 1
  · push_cast; ring_nf
  · push_cast; ring_nf

/-- Cauchy–Schwarz for a Hermitian form at a unit vector. -/
theorem qf_sq_le {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ} (hA : A.IsHermitian)
    {ψ : α → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : (qf A ψ).re ^ 2 ≤ (qf (A * A) ψ).re := by
  have h1 : qf (A * A) ψ = ((∑ x, ‖(A *ᵥ ψ) x‖ ^ 2 : ℝ) : ℂ) := by
    have := qf_conjTranspose_mul A ψ
    rwa [hA.eq] at this
  rw [h1, Complex.ofReal_re]
  have h2 : ‖qf A ψ‖ ≤ ∑ x, ‖ψ x‖ * ‖(A *ᵥ ψ) x‖ := by
    unfold qf dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
  calc (qf A ψ).re ^ 2 ≤ ‖qf A ψ‖ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _
    _ ≤ (∑ x, ‖ψ x‖ * ‖(A *ᵥ ψ) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (∑ x, ‖ψ x‖ ^ 2) * ∑ x, ‖(A *ᵥ ψ) x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hψ, one_mul]

theorem tens_herm {A : Fin n → Matrix (ZMod 3) (ZMod 3) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (tens A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [tens_conjTranspose]
  congr 1; funext i; exact (hA i).eq

theorem damping_pow {ψ : (Fin n → ZMod 3) → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {v : Fin n → ZMod 3 → ℂ} (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1) {ρ β : ℝ} (hβ : 0 ≤ β)
    (h : β ≤ (qf (tens fun i => Vm ρ (v i)) ψ).re) (k : ℕ) :
    β ^ (2 ^ k) ≤ (qf (tens fun i => Vm (ρ ^ (2 ^ k)) (v i)) ψ).re := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := qf_sq_le (tens_herm fun i => Vm_herm (ρ ^ (2 ^ k)) (v i)) hψ
    rw [tens_mul] at h1
    simp_rw [Vm_mul (hv _), ← sq, ← pow_mul, ← pow_succ] at h1
    refine le_trans ?_ h1
    rw [pow_succ, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hβ _) ih 2

theorem Vm_psd {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (v : ZMod 3 → ℂ) : (Vm ρ v).PosSemidef :=
  (smul_psd one_psd h0).add (smul_psd (posSemidef_vecMulVec_self_star (star v)) (by linarith))

theorem one_sub_pure_psd {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    (1 - pureM (star v)).PosSemidef := by
  refine psd_of_re (one_psd.1.sub (posSemidef_vecMulVec_self_star (star v)).1) fun y => ?_
  rw [qf_sub, qf_one', qf_pureM, ← Complex.ofReal_sub, Complex.ofReal_re, sub_nonneg]
  have h1 : ‖∑ a, star ((star v) a) * y a‖ ≤ ∑ a, ‖v a‖ * ‖y a‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => by
      rw [norm_mul, norm_star, Pi.star_apply, norm_star]))
  calc _ ≤ (∑ a, ‖v a‖ * ‖y a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a, ‖v a‖ ^ 2) * ∑ a, ‖y a‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hv, one_mul]

theorem Vm_mono {ρ σ : ℝ} (h : ρ ≤ σ) {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    (Vm σ v - Vm ρ v).PosSemidef := by
  have e : Vm σ v - Vm ρ v = ((σ - ρ : ℝ) : ℂ) • (1 - pureM (star v)) := by
    ext a b
    simp only [Vm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [e]
  exact smul_psd (one_sub_pure_psd hv) (by linarith)

end Power

/-! ### The local comparison -/

section Local

/-- Replacing a direction by a nearby one costs a factor linear in the squared distance. -/
theorem direction_change {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e w : E}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (y : E) :
    1 / 4 * ‖y‖ ^ 2 + 3 / 4 * ‖inner ℂ w y‖ ^ 2 ≤
      (1 / 2 + 3 / 4 * (1 - ‖inner ℂ e w‖ ^ 2)) * (‖y‖ ^ 2 + ‖inner ℂ e y‖ ^ 2) := by
  have hee : inner ℂ e e = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have orth : ∀ z : E, inner ℂ e (z - (inner ℂ e z : ℂ) • e) = 0 := fun z => by
    rw [inner_sub_right, inner_smul_right, hee, mul_one, sub_self]
  have pyth : ∀ z : E, ‖z - (inner ℂ e z : ℂ) • e‖ ^ 2 = ‖z‖ ^ 2 - ‖inner ℂ e z‖ ^ 2 := by
    intro z
    have h0 : inner ℂ (z - (inner ℂ e z : ℂ) • e) e = 0 := by
      rw [← inner_conj_symm, orth z, map_zero]
    have h := @norm_add_sq ℂ E _ _ _ (z - (inner ℂ e z : ℂ) • e) ((inner ℂ e z : ℂ) • e)
    rw [sub_add_cancel, inner_smul_right, h0, norm_smul, he] at h
    simp at h
    linarith
  set y0 := y - (inner ℂ e y : ℂ) • e with hy0
  set w0 := w - (inner ℂ e w : ℂ) • e with hw0
  have e1 : inner ℂ w y = inner ℂ w0 y0 + (inner ℂ e y : ℂ) * inner ℂ w e := by
    have h1 : inner ℂ w y = inner ℂ w y0 + (inner ℂ e y : ℂ) * inner ℂ w e := by
      rw [hy0, inner_sub_right, inner_smul_right]; ring
    have h2 : inner ℂ w0 y0 = inner ℂ w y0 := by
      rw [hw0, inner_sub_left, inner_smul_left, orth y, mul_zero, sub_zero]
    rw [h1, h2]
  set d := 1 - ‖inner ℂ e w‖ ^ 2 with hd
  have hw0n : ‖w0‖ ^ 2 = d := by rw [pyth w, hw, one_pow]
  have hy0n : ‖y0‖ ^ 2 = ‖y‖ ^ 2 - ‖inner ℂ e y‖ ^ 2 := pyth y
  have hd0 : 0 ≤ d := by rw [← hw0n]; exact sq_nonneg _
  set χ := ‖inner ℂ e y‖
  set ζ := ‖y0‖
  set c := ‖w0‖
  set m := ‖inner ℂ e w‖
  have hm : ‖inner ℂ w e‖ = m := norm_inner_symm _ _
  have hA : ‖inner ℂ w y‖ ≤ c * ζ + χ * m := by
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
    rw [norm_mul, hm]
  have hc0 : 0 ≤ c := norm_nonneg _
  have hζ0 : 0 ≤ ζ := norm_nonneg _
  have hχ0 : 0 ≤ χ := norm_nonneg _
  have hm0 : 0 ≤ m := norm_nonneg _
  have hm1 : m ≤ 1 := by nlinarith
  have hm2 : m ^ 2 = 1 - d := by rw [hd]; ring
  have hN : ‖y‖ ^ 2 = χ ^ 2 + ζ ^ 2 := by linarith
  have hsq : ‖inner ℂ w y‖ ^ 2 ≤ (c * ζ + χ * m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hcross : 2 * (c * ζ) * (χ * m) ≤ 3 * d * χ ^ 2 + ζ ^ 2 / 3 := by
    have h1 : 2 * (c * ζ) * (χ * m) ≤ 2 * (c * ζ) * χ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hχ0 hm1) (by positivity)
    have h2 := sq_nonneg (3 * (c * χ) - ζ)
    have h3 : (c * χ) ^ 2 = d * χ ^ 2 := by rw [mul_pow, hw0n]
    nlinarith
  have hexp : (c * ζ + χ * m) ^ 2 = d * ζ ^ 2 + 2 * (c * ζ) * (χ * m) + (1 - d) * χ ^ 2 := by
    rw [← hw0n, show 1 - ‖w0‖ ^ 2 = m ^ 2 by rw [hm2, hw0n]]; ring
  rw [hN]
  rw [hexp] at hsq
  nlinarith

/-- The one-site matrix of the averaged energy. -/
noncomputable def avgSite (u : ZMod 3 → ℂ) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((1 / 3 : ℝ) : ℂ) • pureM u)

theorem avgSite_psd (u : ZMod 3 → ℂ) : (avgSite u).PosSemidef :=
  smul_psd (one_psd.add (smul_psd (posSemidef_vecMulVec_self_star u) (by norm_num)))
    (by norm_num)

/-- A unit phase with a prescribed direction. -/
noncomputable def unitPh (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem norm_unitPh (z : ℂ) : ‖unitPh z‖ = 1 := by
  unfold unitPh
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem star_unitPh_mul (z : ℂ) : star (unitPh z) * z = (‖z‖ : ℂ) := by
  unfold unitPh
  split_ifs with h
  · simp [h]
  · have hz : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hz]
    push_cast; ring

/-- Squared distance of a unit vector from its phases. -/
noncomputable def phDist (v : ZMod 3 → ℂ) : ℝ := 1 - 1 / 3 * (∑ a, ‖v a‖) ^ 2

theorem phDist_mem {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    0 ≤ phDist v ∧ phDist v ≤ 1 := by
  unfold phDist
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod 3))) (f := fun a => ‖v a‖)
  rw [hv, Finset.card_univ, ZMod.card] at h
  norm_num at h
  exact ⟨by linarith, by nlinarith [sq_nonneg (∑ a, ‖v a‖)]⟩

/-- Quarter damping in a direction is dominated by the averaged site of its phases. -/
theorem Vm_le_avgSite {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    (((1 + 3 / 2 * phDist v : ℝ) : ℂ) • avgSite (fun a => unitPh (star (v a))) -
      Vm (1 / 4) v).PosSemidef := by
  set u : ZMod 3 → ℂ := fun a => unitPh (star (v a)) with hu
  have hd := phDist_mem hv
  refine psd_of_re ((smul_psd (avgSite_psd u) (by linarith)).1.sub (Vm_herm _ _)) fun y => ?_
  set e : EuclideanSpace ℂ (ZMod 3) := WithLp.toLp 2 fun a => ((Real.sqrt 3)⁻¹ : ℂ) * u a with he
  set w : EuclideanSpace ℂ (ZMod 3) := WithLp.toLp 2 (star v) with hw
  set y' : EuclideanSpace ℂ (ZMod 3) := WithLp.toLp 2 y with hy
  have s3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have n3 : ‖((Real.sqrt 3 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 3 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0, inv_pow, s3]; norm_num
  have ip : ∀ p q : ZMod 3 → ℂ, inner ℂ (WithLp.toLp 2 p : EuclideanSpace ℂ (ZMod 3))
      (WithLp.toLp 2 q) = ∑ a, star (p a) * q a := by
    intro p q
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  have hen : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [he, norm_mul, n3, hu, norm_unitPh, mul_one]
    simp [ZMod.card]
  have hwn : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [hw] using hv
  have hyn : ‖y'‖ ^ 2 = ∑ a, ‖y a‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hey : ‖inner ℂ e y'‖ ^ 2 = 1 / 3 * ‖∑ a, star (u a) * y a‖ ^ 2 := by
    rw [he, hy, ip, ← n3, ← mul_pow, ← norm_mul, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul', ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]; ring
  have hew : ‖inner ℂ e w‖ ^ 2 = 1 / 3 * (∑ a, ‖v a‖) ^ 2 := by
    have h1 : ∑ a, star (u a) * star (v a) = ((∑ a, ‖v a‖ : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hu]; simp only
      rw [star_unitPh_mul, norm_star]
    have h2 : inner ℂ e w = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((∑ a, ‖v a‖ : ℝ) : ℂ) := by
      rw [he, hw, ip, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul', ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal,
        Pi.star_apply]
      simp only [Complex.star_def]; ring
    rw [h2, norm_mul, mul_pow, n3, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hwy : ‖inner ℂ w y'‖ ^ 2 = ‖∑ a, star ((star v) a) * y a‖ ^ 2 := by rw [hw, hy, ip]
  have key := direction_change hen hwn y'
  rw [hyn, hey, hew, hwy] at key
  have q1 : (qf (((1 + 3 / 2 * phDist v : ℝ) : ℂ) • avgSite u) y).re =
      (1 + 3 / 2 * phDist v) * (1 / 2 * (∑ a, ‖y a‖ ^ 2 +
        1 / 3 * ‖∑ a, star (u a) * y a‖ ^ 2)) := by
    unfold avgSite
    rw [qf_smul, qf_smul, qf_add, qf_smul, qf_one', qf_pureM, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have q2 : (qf (Vm (1 / 4) v) y).re =
      1 / 4 * ∑ a, ‖y a‖ ^ 2 + 3 / 4 * ‖∑ a, star ((star v) a) * y a‖ ^ 2 := by
    unfold Vm
    rw [qf_add, qf_smul, qf_smul, qf_one', qf_pureM, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    norm_num
  rw [qf_sub, Complex.sub_re, q1, q2, sub_nonneg]
  refine key.trans (le_of_eq ?_)
  unfold phDist; ring

/-- Entry sum of a quarter damping operator. -/
theorem Vm_entry_sum (v : ZMod 3 → ℂ) :
    ∑ a, ∑ b, ‖Vm (1 / 4) v a b‖ ≤ 3 * (1 - 3 / 4 * phDist v) := by
  have h : ∀ a b, ‖Vm (1 / 4) v a b‖ ≤ 1 / 4 * (if a = b then 1 else 0) +
      3 / 4 * (‖v a‖ * ‖v b‖) := by
    intro a b
    unfold Vm
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Matrix.one_apply]
      split_ifs <;> norm_num
    · rw [norm_mul, Complex.norm_real, pureM_apply, norm_mul, norm_star, Pi.star_apply,
        Pi.star_apply, norm_star, norm_star]
      norm_num
  calc ∑ a, ∑ b, ‖Vm (1 / 4) v a b‖
      ≤ ∑ a : ZMod 3, ∑ b : ZMod 3, (1 / 4 * (if a = b then 1 else 0) +
          3 / 4 * (‖v a‖ * ‖v b‖)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = 3 / 4 + 3 / 4 * (∑ a, ‖v a‖) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        simp [ZMod.card]; ring
    _ = _ := by unfold phDist; ring

end Local

end BinarySteps.Entropy

namespace BinarySteps.Entropy

open Finset Matrix MeasureTheory BinarySteps
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## The averaged energy as a tensor form -/

section Energy

variable {n : ℕ}

theorem tens_add {α : Type*} [Fintype α] [DecidableEq α] (A B : Fin n → Matrix α α ℂ) :
    tens (fun i => A i + B i) =
      ∑ I : Finset (Fin n), tens (fun i => if i ∈ I then A i else B i) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [tens, Matrix.add_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.prod_mul_prod_compl I, ← Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]

/-- One site of the conditional expectation against a phase. -/
noncomputable def condSite (I : Finset (Fin n)) (u : Fin n → ZMod 3 → ℂ) (i : Fin n) :
    Matrix (ZMod 3) (ZMod 3) ℂ := fun a b =>
  (if i ∈ I then (if b = a then 1 else 0) else 1 / 3) * star (u i b)

theorem condExp_eq (I : Finset (Fin n)) (f : (Fin n → ZMod 3) → ℂ) (u : Fin n → ZMod 3 → ℂ)
    (x : Fin n → ZMod 3) : condExp I (fun y => f y * star (phaseProd u y)) x =
      (tens (condSite I u) *ᵥ f) x := by
  have hp : ∀ y : Fin n → ZMod 3, tens (condSite I u) x y =
      if (∀ i ∈ I, y i = x i) then
        (((3 : ℝ) ^ (-((Finset.univ \ I).card : ℤ)) : ℝ) : ℂ) * star (phaseProd u y) else 0 := by
    intro y
    unfold tens condSite phaseProd
    rw [Finset.prod_mul_distrib, star_prod]
    split_ifs with h
    · congr 1
      rw [← Finset.prod_mul_prod_compl I, Finset.prod_congr rfl fun i hi => by
          rw [ite_eq_left hi, ite_eq_left (h i hi)], Finset.prod_const_one, one_mul,
        Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_compl.mp hi)],
        Finset.prod_const, Finset.compl_eq_univ_sdiff, _root_.zpow_neg, zpow_natCast]
      push_cast
      rw [one_div, inv_pow]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_left hi, ite_eq_right hne]),
        zero_mul]
  unfold condExp Matrix.mulVec dotProduct
  simp_rw [hp, ite_mul, zero_mul]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · ring
  · simp

/-- The same conditional expectation with an indicator and a complement. -/
theorem condExp_eq_ite (I : Finset (Fin n)) (h : (Fin n → ZMod 3) → ℂ) (x : Fin n → ZMod 3) :
    condExp I h x = ((3 : ℝ) ^ (-(Iᶜ.card : ℤ)) : ℝ) *
      ∑ y : Fin n → ZMod 3, if (∀ i ∈ I, y i = x i) then h y else 0 := by
  unfold condExp
  rw [Finset.sum_filter, Finset.compl_eq_univ_sdiff]

theorem condSite_gram (I : Finset (Fin n)) {u : Fin n → ZMod 3 → ℂ} (hu : ∀ i s, ‖u i s‖ = 1)
    (i : Fin n) : (condSite I u i)ᴴ * condSite I u i =
      if i ∈ I then 1 else ((1 / 3 : ℝ) : ℂ) • pureM (u i) := by
  have h1 : ∀ s, u i s * star (u i s) = 1 := fun s => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, condSite]
  by_cases h : i ∈ I
  · simp only [h, ite_true, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (by simp)]
      simp only [ite_true, one_mul, star_star]
      exact h1 a
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : a = c
      · subst hc; simp [Ne.symm hab]
      · simp [hc]
  · simp only [h, ite_false, Matrix.smul_apply, pureM_apply, smul_eq_mul, star_mul', star_star,
      Finset.sum_const, Finset.card_univ, ZMod.card]
    have h3 : star (1 / 3 : ℂ) = 1 / 3 := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.star_def,
        Complex.conj_ofReal]
    rw [h3, nsmul_eq_mul]
    push_cast; ring

theorem decayEnergy_eq (f : (Fin n → ZMod 3) → ℂ) {u : Fin n → ZMod 3 → ℂ}
    (hu : ∀ i s, ‖u i s‖ = 1) :
    decayEnergy f u =
      (3 : ℝ) ^ (-(n : ℤ)) * (qf (tens fun i => avgSite (u i)) f).re := by
  have e1 : tens (fun i => avgSite (u i)) = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) •
      ∑ I : Finset (Fin n), (tens (condSite I u))ᴴ * tens (condSite I u) := by
    unfold avgSite
    rw [tens_smul (fun _ => ((1 / 2 : ℝ) : ℂ)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_pow, tens_add]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [tens_conjTranspose, tens_mul]
    congr 1; funext i
    exact (condSite_gram I hu i).symm
  rw [e1, qf_smul, Complex.re_ofReal_mul, qf_sum, Complex.re_sum]
  unfold decayEnergy
  simp_rw [condExp_eq, ← Finset.mul_sum]
  have e2 : ∀ I : Finset (Fin n), (qf ((tens (condSite I u))ᴴ * tens (condSite I u)) f).re =
      ∑ x, ‖(tens (condSite I u) *ᵥ f) x‖ ^ 2 := fun I => by
    rw [qf_conjTranspose_mul, Complex.ofReal_re]
  simp_rw [e2]
  rw [_root_.zpow_neg, zpow_natCast, one_div, inv_pow]
  ring

theorem decayEnergy_nonneg (f : (Fin n → ZMod 3) → ℂ) (u : Fin n → ZMod 3 → ℂ) :
    0 ≤ decayEnergy f u := by
  unfold decayEnergy
  positivity

end Energy
end BinarySteps.Entropy

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-! ## Entropy and the spectral estimate for one coordinate -/

/-- The one-site density `k_R = Tr (R M)` for `M = (I + 3 [u]) / 2`. -/
noncomputable def kR (R : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) : ℝ := 1 / 2 + 3 / 2 * wq R g

@[fun_prop]
theorem continuous_kR (R : Matrix (ZMod 3) (ZMod 3) ℂ) : Continuous (kR R) := by
  unfold kR; fun_prop

theorem kR_mem {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (g : U3) :
    kR R g ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have := hR.wq_mem g
  unfold kR
  constructor <;> linarith

theorem kR_pos {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (g : U3) : 0 < kR R g :=
  lt_of_lt_of_le (by norm_num) (kR_mem hR g).1

theorem cont_kR_rpow {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (t : ℝ) :
    Continuous fun g => kR R g ^ t := cont_rpow (continuous_kR R) (kR_pos hR) t

theorem cont_log_kR {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) :
    Continuous fun g => Real.log (kR R g) :=
  (continuous_kR R).log fun g => (kR_pos hR g).ne'

/-- A continuous positive function has positive Haar integral. -/
theorem integral_pos_cont {f : U3 → ℝ} (hf : Continuous f) (h0 : ∀ g, 0 < f g) :
    0 < ∫ g, f g ∂haarU := by
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := U3)) hf.continuousOn
  have h := integral_mono_cont (μ := haarU) (f := fun _ => f w) continuous_const hf
    fun g => hw (Set.mem_univ g)
  rw [integral_const, probReal_univ, one_smul] at h
  exact lt_of_lt_of_le (h0 w) h

/-- The normalizer `E k_R ^ t`. -/
noncomputable def cR (t : ℝ) (R : Matrix (ZMod 3) (ZMod 3) ℂ) : ℝ := ∫ g, kR R g ^ t ∂haarU

theorem cR_pos {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (t : ℝ) : 0 < cR t R :=
  integral_pos_cont (cont_kR_rpow hR t) fun g => Real.rpow_pos_of_pos (kR_pos hR g) t

/-- The tilted one-site density `k_R ^ t / E k_R ^ t`. -/
noncomputable def rR (t : ℝ) (R : Matrix (ZMod 3) (ZMod 3) ℂ) (g : U3) : ℝ := kR R g ^ t / cR t R

theorem rR_pos {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (t : ℝ) (g : U3) : 0 < rR t R g :=
  div_pos (Real.rpow_pos_of_pos (kR_pos hR g) t) (cR_pos hR t)

theorem continuous_rR {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (t : ℝ) :
    Continuous (rR t R) := (cont_kR_rpow hR t).div_const _

theorem integral_rR {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (t : ℝ) :
    ∫ g, rR t R g ∂haarU = 1 := by
  unfold rR
  rw [integral_div]
  exact div_self (cR_pos hR t).ne'

/-- Entropy of a one-site density relative to Haar probability. -/
noncomputable def dEnt (r : U3 → ℝ) : ℝ := -∫ g, r g * Real.log (r g) ∂haarU

/-- The entropy `h_t` of a pure tilted density. -/
noncomputable def hPure (t : ℝ) : ℝ := dEnt (rR t e0)

/-- A continuous positive one-site probability density. -/
structure IsD1 (r : U3 → ℝ) : Prop where
  cont : Continuous r
  pos : ∀ g, 0 < r g
  int : ∫ g, r g ∂haarU = 1

/-- Every pure density has the law of the fixed one. -/
theorem integral_pure_kR (φ : ℝ → ℝ) {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    ∫ g, φ (kR (pureM v) g) ∂haarU = ∫ g, φ (kR e0 g) ∂haarU := by
  have h : ∀ {w : ZMod 3 → ℂ}, ∑ a, ‖w a‖ ^ 2 = 1 →
      ∫ g, φ (kR (pureM w) g) ∂haarU =
        ∫ g, φ (1 / 2 + 3 / 2 * ‖col0 g 0‖ ^ 2) ∂haarU := by
    intro w hw
    have := pure_law (fun z : ℂ => φ (1 / 2 + 3 / 2 * ‖z‖ ^ 2)) w hw
    simpa only [kR, wq_pureM, pw] using this
  rw [h hv, e0, h unit_single]

/-- The pure normalizer and the pure entropy do not depend on the direction. -/
theorem cR_pure (t : ℝ) {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    cR t (pureM v) = cR t e0 := integral_pure_kR (fun k => k ^ t) hv

theorem dEnt_pure (t : ℝ) {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    dEnt (rR t (pureM v)) = hPure t := by
  unfold hPure dEnt rR
  rw [cR_pure t hv, integral_pure_kR (fun k => k ^ t / cR t e0 * Real.log (k ^ t / cR t e0)) hv]

/-! ### Moments -/

theorem integral_kR {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) :
    ∫ g, kR R g ∂haarU = 1 := by
  unfold kR
  rw [integral_add (cont_integrable continuous_const) (cont_integrable (by fun_prop)),
    integral_const_mul, integral_wq, hR.2, integral_const, probReal_univ, one_smul]
  norm_num

theorem cR_one {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) : cR 1 R = 1 := by
  unfold cR
  simp_rw [Real.rpow_one]
  exact integral_kR hR

/-- The squared modulus of a unit functional has second moment `1 / 6`. -/
theorem integral_pw_sq {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    ∫ g, pw v g ^ 2 ∂haarU = 1 / 6 := by
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have m4 : ∫ g, ‖col0 g 0‖ ^ 2 * ‖col0 g 0‖ ^ 2 ∂haarU = 1 / 6 := by
    have h := mom4_eq 0 0 0 0
    unfold mom4 at h
    simp_rw [← nsq, ← Complex.ofReal_mul] at h
    rw [integral_complex_ofReal] at h
    have h2 := congrArg Complex.re h
    norm_num at h2
    simpa using h2
  have h1 := pure_law (fun z : ℂ => ‖z‖ ^ 2 * ‖z‖ ^ 2) v hv
  rw [m4] at h1
  rw [← h1]
  congr 1; funext g
  unfold pw; ring

theorem integral_pw {v : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    ∫ g, pw v g ∂haarU = 1 / 3 := by
  simp_rw [← wq_pureM]
  rw [integral_wq, (isDens_pureM hv).2]; norm_num

/-- The second moment `c₂ = 9 / 8` of a pure density. -/
theorem integral_kR_sq : ∫ g, kR e0 g ^ 2 ∂haarU = 9 / 8 := by
  have e : ∀ g, kR e0 g ^ 2 = 1 / 4 + 3 / 2 * pw (Pi.single 0 1) g +
      9 / 4 * pw (Pi.single 0 1) g ^ 2 := by
    intro g; rw [kR, e0, wq_pureM]; ring
  simp_rw [e]
  rw [integral_add (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_add (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_pw unit_single, integral_pw_sq unit_single,
    integral_const, probReal_univ, one_smul]
  norm_num

theorem cR_two : cR 2 e0 = 9 / 8 := by
  unfold cR
  simp_rw [Real.rpow_two]
  exact integral_kR_sq

/-- The third moment of a pure density is at most `3 / 2`. -/
theorem integral_kR_cube : ∫ g, kR e0 g ^ 3 ∂haarU ≤ 3 / 2 := by
  have h := integral_mono_cont (μ := haarU) (f := fun g => kR e0 g ^ 3)
    (h := fun g => 4 * kR e0 g ^ 2 - 5 * kR e0 g + 2) (by fun_prop) (by fun_prop) fun g => by
      have h1 := (kR_mem isDens_e0 g).2
      nlinarith [mul_nonneg (sq_nonneg (kR e0 g - 1)) (sub_nonneg.mpr h1)]
  refine h.trans (le_of_eq ?_)
  rw [integral_add (cont_integrable (by fun_prop)) (cont_integrable continuous_const),
    integral_sub (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_kR_sq, integral_kR isDens_e0,
    integral_const, probReal_univ, one_smul]
  norm_num

/-- The pure normalizers are at most `9 / 8` up to the second power. -/
theorem cR_le {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) : cR t e0 ≤ 9 / 8 := by
  have h := integral_mono_cont (μ := haarU) (f := fun g => kR e0 g ^ t)
    (h := fun g => (2 - t) * kR e0 g + (t - 1) * kR e0 g ^ 2) (cont_kR_rpow isDens_e0 t)
    (by fun_prop) fun g => by
      have h0 := kR_pos isDens_e0 g
      have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - t) (w₂ := t - 1)
        (by linarith [ht.2]) (by linarith [ht.1]) h0.le (sq_nonneg (kR e0 g)) (by ring)
      refine le_trans (le_of_eq ?_) h1
      rw [← Real.rpow_two, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
      congr 1; ring
  refine h.trans ?_
  rw [integral_add (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_kR_sq, integral_kR isDens_e0]
  linarith [ht.2]

/-! ### The tilted mean of the logarithm -/

/-- The tilted integral `E k_R ^ t log k_R`. -/
noncomputable def mR (t : ℝ) (R : Matrix (ZMod 3) (ZMod 3) ℂ) : ℝ :=
  ∫ g, kR R g ^ t * Real.log (kR R g) ∂haarU

/-- The tilted mean `a` of the logarithm of a pure density is at most `log (4 / 3)`. -/
theorem mR_le {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    mR t e0 ≤ Real.log (4 / 3) * cR t e0 := by
  have hc := cont_kR_rpow isDens_e0 t
  -- a tangent line for the logarithm and a comparison of powers
  have pt : ∀ g, kR e0 g ^ t * Real.log (kR e0 g) ≤ Real.log (4 / 3) * kR e0 g ^ t +
      (4 / 3) ^ (t - 2) * (3 / 4 * kR e0 g ^ 3 - kR e0 g ^ 2) := by
    intro g
    have h0 := kR_pos isDens_e0 g
    set k := kR e0 g
    have hl : Real.log k ≤ Real.log (4 / 3) + (3 / 4 * k - 1) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < k / (4 / 3) by positivity)
      rw [Real.log_div h0.ne' (by norm_num)] at h
      linarith
    have h1 := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg h0.le t)
    have e : k ^ t = k ^ (t - 2) * k ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add h0]; congr 1; ring
    have h2 : k ^ (t - 2) * (3 / 4 * k - 1) ≤ (4 / 3) ^ (t - 2) * (3 / 4 * k - 1) := by
      rcases le_total k (4 / 3) with hk | hk
      · exact mul_le_mul_of_nonpos_right
          (Real.rpow_le_rpow_of_nonpos h0 hk (by linarith [ht.2])) (by linarith)
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hk (by linarith [ht.2])) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg k)
    have h4 : k ^ t * (3 / 4 * k - 1) = k ^ (t - 2) * (3 / 4 * k - 1) * k ^ 2 := by rw [e]; ring
    linear_combination h1 + h3 + h4
  have h := integral_mono_cont (μ := haarU) (hc.fun_mul (cont_log_kR isDens_e0))
    ((hc.const_mul _).fun_add (by fun_prop)) pt
  refine h.trans ?_
  rw [integral_add (cont_integrable (hc.const_mul _)) (cont_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_sub (cont_integrable (by fun_prop))
    (cont_integrable (by fun_prop)), integral_const_mul, integral_kR_sq]
  have h5 : (0 : ℝ) ≤ (4 / 3) ^ (t - 2) := by positivity
  have h6 := mul_le_mul_of_nonneg_left
    (show 3 / 4 * ∫ g, kR e0 g ^ 3 ∂haarU - 9 / 8 ≤ 0 by linarith [integral_kR_cube]) h5
  rw [mul_zero] at h6
  change Real.log (4 / 3) * cR t e0 + _ ≤ _
  linarith

/-! ### Convexity -/

theorem log_eight_thirds : Real.log 2 + Real.log (4 / 3) < 1 := by
  rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  norm_num at this ⊢
  linarith

/-- The sign factor of the second derivative is positive. -/
theorem tilt_factor_pos {t a x : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) (ha : a ≤ Real.log (4 / 3))
    (hx : 1 / 2 ≤ x) : 0 < 1 + (t - 1) * (Real.log x - a) := by
  have h1 : -Real.log 2 ≤ Real.log x := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by linarith)
  have h2 : 0 < 1 + (Real.log x - a) := by linarith [log_eight_thirds]
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos (sub_pos.mpr h) h2
    linarith [ht.2]

/-- Strict convexity of `x ^ t (t log x - 1 - t a)` on `[1 / 2, 2]`. -/
theorem convex_tilt {t a : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) (ha : a ≤ Real.log (4 / 3)) :
    StrictConvexOn ℝ (Set.Icc (1 / 2 : ℝ) 2) fun k => k ^ t * (t * Real.log k - 1 - t * a) := by
  have hpos : ∀ k ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < k := fun k hk =>
    lt_of_lt_of_le (by norm_num) hk.1
  have t0 : 0 < t := by linarith [ht.1]
  have D1 : ∀ k, 0 < k → HasDerivAt (fun k => k ^ t * (t * Real.log k - 1 - t * a))
      (t ^ 2 * (k ^ (t - 1) * (Real.log k - a))) k := by
    intro k h0
    have d1 := Real.hasDerivAt_rpow_const (x := k) (p := t) (Or.inl h0.ne')
    have d2 := (((Real.hasDerivAt_log h0.ne').const_mul t).sub_const 1).sub_const (t * a)
    refine (d1.fun_mul d2).congr_deriv ?_
    have e : k ^ t = k ^ (t - 1) * k := by
      rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    rw [e]; field_simp; ring
  have D2 : ∀ k, 0 < k → HasDerivAt (fun k => t ^ 2 * (k ^ (t - 1) * (Real.log k - a)))
      (t ^ 2 * (k ^ (t - 2) * (1 + (t - 1) * (Real.log k - a)))) k := by
    intro k h0
    have d1 := Real.hasDerivAt_rpow_const (x := k) (p := t - 1) (Or.inl h0.ne')
    have d2 := (Real.hasDerivAt_log h0.ne').sub_const a
    refine ((d1.fun_mul d2).const_mul (t ^ 2)).congr_deriv ?_
    have e : k ^ (t - 1) = k ^ (t - 2) * k := by
      rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    have e2 : t - 1 - 1 = t - 2 := by ring
    rw [e2, e]; field_simp; ring
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (fun k hk => (D1 k (hpos k hk)).continuousAt.continuousWithinAt) fun k hk => ?_
  have hk' := interior_subset hk
  have h0 := hpos k hk'
  have e1 : deriv (fun k => k ^ t * (t * Real.log k - 1 - t * a)) =ᶠ[nhds k]
      fun k => t ^ 2 * (k ^ (t - 1) * (Real.log k - a)) :=
    (eventually_gt_nhds h0).mono fun x hx => (D1 x hx).deriv
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, e1.deriv_eq,
    (D2 k h0).deriv]
  exact mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos h0 _) (tilt_factor_pos ht ha hk'.1))

/-! ### Pure densities minimize the entropy -/

theorem entropy_eq {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) (t : ℝ) :
    dEnt (rR t R) = Real.log (cR t R) - t * mR t R / cR t R := by
  have hc := cR_pos hR t
  have e : ∀ g, rR t R g * Real.log (rR t R g) =
      (t / cR t R) * (kR R g ^ t * Real.log (kR R g)) - Real.log (cR t R) * rR t R g := by
    intro g
    have hk := kR_pos hR g
    have : Real.log (rR t R g) = t * Real.log (kR R g) - Real.log (cR t R) := by
      rw [rR, Real.log_div (Real.rpow_pos_of_pos hk t).ne' hc.ne', Real.log_rpow hk]
    rw [this, rR]; field_simp
  unfold dEnt mR
  simp_rw [e]
  rw [integral_sub (cont_integrable (((cont_kR_rpow hR t).fun_mul (cont_log_kR hR)).const_mul _))
    (cont_integrable ((continuous_rR hR t).const_mul _)), integral_const_mul, integral_const_mul,
    integral_rR hR]
  ring

/-- Every tilted one-site density has entropy at least that of a pure one. -/
theorem entropy_ge {R : Matrix (ZMod 3) (ZMod 3) ℂ} (hR : IsDens R) {t : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) 2) : hPure t ≤ dEnt (rR t R) := by
  have hc1 := cR_pos isDens_e0 t
  have hc := cR_pos hR t
  rw [hPure, entropy_eq isDens_e0, entropy_eq hR]
  set a := mR t e0 / cR t e0 with hadef
  have ha : a ≤ Real.log (4 / 3) := by
    rw [hadef, div_le_iff₀ hc1]; exact mR_le ht
  have hconv := (convex_tilt ht ha).convexOn
  obtain ⟨s, v, hs, hs1, hv, hdec⟩ := hR.decomp
  have hkf : ∀ g, kR R g = ∑ j, s j * kR (pureM (v j)) g := by
    intro g
    simp only [kR, wq_pureM, wq_decomp hdec, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hs1]
    rw [Finset.mul_sum, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  set φ : ℝ → ℝ := fun k => k ^ t * (t * Real.log k - 1 - t * a) with hφ
  have cφ : ∀ {Q : Matrix (ZMod 3) (ZMod 3) ℂ}, IsDens Q → Continuous fun g => φ (kR Q g) :=
    fun {Q} hQ => (cont_kR_rpow hQ t).fun_mul
      ((((cont_log_kR hQ).const_mul t).fun_sub continuous_const).fun_sub continuous_const)
  have hpt : ∀ g, φ (kR R g) ≤ ∑ j, s j * φ (kR (pureM (v j)) g) := by
    intro g
    rw [hkf g]
    exact hconv.map_sum_le (fun j _ => hs j) hs1 (fun j _ => kR_mem (isDens_pureM (hv j)) g)
  have hint : ∀ {Q : Matrix (ZMod 3) (ZMod 3) ℂ}, IsDens Q →
      ∫ g, φ (kR Q g) ∂haarU = t * mR t Q - (1 + t * a) * cR t Q := by
    intro Q hQ
    have e : ∀ g, φ (kR Q g) = t * (kR Q g ^ t * Real.log (kR Q g)) -
        (1 + t * a) * kR Q g ^ t := fun g => by simp only [hφ]; ring
    simp_rw [e]
    rw [integral_sub (cont_integrable (((cont_kR_rpow hQ t).fun_mul (cont_log_kR hQ)).const_mul _))
      (cont_integrable ((cont_kR_rpow hQ t).const_mul _)), integral_const_mul, integral_const_mul]
    rfl
  have hle : t * mR t R - (1 + t * a) * cR t R ≤ t * mR t e0 - (1 + t * a) * cR t e0 := by
    rw [← hint hR, ← hint isDens_e0]
    calc ∫ g, φ (kR R g) ∂haarU ≤ ∫ g, ∑ j, s j * φ (kR (pureM (v j)) g) ∂haarU :=
          integral_mono_cont (cφ hR) (continuous_finsetSum _ fun j _ =>
            (cφ (isDens_pureM (hv j))).const_mul _) hpt
      _ = ∑ j, s j * ∫ g, φ (kR e0 g) ∂haarU := by
          rw [integral_finsetSum _ fun j _ => cont_integrable
            ((cφ (isDens_pureM (hv j))).const_mul _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul, integral_pure_kR φ (hv j)]
      _ = ∫ g, φ (kR e0 g) ∂haarU := by rw [← Finset.sum_mul, hs1, one_mul]
  have h3 : t * mR t e0 - (1 + t * a) * cR t e0 = -cR t e0 := by
    rw [hadef]; field_simp; ring
  rw [h3] at hle
  have h4 : t * mR t R / cR t R ≤ (1 + t * a) - cR t e0 / cR t R := by
    rw [div_le_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne']; linarith
  have h5 := Real.log_le_sub_one_of_pos (div_pos hc1 hc)
  rw [Real.log_div hc1.ne' hc.ne'] at h5
  have h6 : t * mR t e0 / cR t e0 = t * a := by rw [hadef]; ring
  rw [h6]; linarith

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-- The measurement `M = (I + 3 [u]) / 2` at the first column `u` of a unitary matrix. -/
noncomputable def MU (g : U3) : Matrix (ZMod 3) (ZMod 3) ℂ := fun a b =>
  1 / 2 * (if a = b then 1 else 0) + 3 / 2 * (col0 g a * star (col0 g b))

@[fun_prop]
theorem continuous_MU (a b : ZMod 3) : Continuous fun g => MU g a b := by
  unfold MU; fun_prop

theorem MU_herm (g : U3) : (MU g).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold MU
  have : (if b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, eq_comm]
  rw [star_add, star_mul', star_mul', star_mul', star_star, this]
  have h1 : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : star (3 / 2 : ℂ) = 3 / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.star_def,
      Complex.conj_ofReal]
  rw [h1, h2]
  split_ifs <;> simp <;> ring

theorem qf_MU (g : U3) (y : ZMod 3 → ℂ) :
    qf (MU g) y = ((1 / 2 * ∑ a, ‖y a‖ ^ 2 + 3 / 2 * pw (star y) g : ℝ) : ℂ) := by
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [qf_eq_sum, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, pw, nsq,
    Complex.ofReal_sum, star_sum, Finset.sum_mul_sum]
  have e : ∀ a b, star (y a) * MU g a b * y b =
      1 / 2 * (if a = b then y b * star (y a) else 0) +
      3 / 2 * (star y a * col0 g a * star (star y b * col0 g b)) := by
    intro a b
    unfold MU
    rw [star_mul', Pi.star_apply, Pi.star_apply, star_star]
    split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, nsq]
  simp

theorem MU_psd (g : U3) : (MU g).PosSemidef := by
  refine psd_of_re (MU_herm g) fun y => ?_
  rw [qf_MU, Complex.ofReal_re]
  have := pw_nonneg (star y) g
  have : 0 ≤ ∑ a, ‖y a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The mean of the measurement is the identity. -/
theorem integral_MU (a b : ZMod 3) : ∫ g, MU g a b ∂haarU =
    (1 : Matrix (ZMod 3) (ZMod 3) ℂ) a b := by
  unfold MU
  rw [integral_add (cont_integrable continuous_const) (cont_integrable (by fun_prop)),
    integral_const, probReal_univ, one_smul, integral_const_mul, mom2_eq, Matrix.one_apply]
  split_ifs <;> norm_num

/-- The mean of two copies of the measurement. -/
noncomputable def MU2 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ := fun p q =>
  ∫ g, MU g p.1 q.1 * MU g p.2 q.2 ∂haarU

/-- The two-copy mean is `(15 I + 3 S) / 16`. -/
theorem MU2_eq (p q : ZMod 3 × ZMod 3) : MU2 p q =
    15 / 16 * (if p = q then 1 else 0) + 3 / 16 * (if p = q.swap then 1 else 0) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  have e : ∀ g, MU g a b * MU g c d =
      (1 / 2 * (if a = b then 1 else 0)) * (1 / 2 * (if c = d then 1 else 0)) +
      (1 / 2 * (if a = b then 1 else 0)) * (3 / 2) * (col0 g c * star (col0 g d)) +
      (1 / 2 * (if c = d then 1 else 0)) * (3 / 2) * (col0 g a * star (col0 g b)) +
      (9 / 4) * (col0 g a * star (col0 g b) * (col0 g c * star (col0 g d))) := by
    intro g; unfold MU; ring
  have m4 := mom4_eq a b c d
  unfold mom4 at m4
  unfold MU2
  simp only
  simp_rw [e]
  rw [integral_add (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_add (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_add (cont_integrable (by fun_prop)) (cont_integrable (by fun_prop)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, mom2_eq, mom2_eq, m4]
  simp only [Prod.mk.injEq, Prod.swap_prod_mk]
  generalize (if a = d ∧ c = b then (1 : ℂ) else 0) = s
  by_cases h1 : a = b <;> by_cases h2 : c = d <;>
    simp only [h1, h2, and_true, and_false, ite_true, ite_false] <;> ring

theorem MU2_sub_swapMix : MU2 - ((9 / 8 : ℝ) : ℂ) • swapMix = ((3 / 128 : ℝ) : ℂ) • swD (-1) := by
  ext p q
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, MU2_eq]
  unfold swapMix swD
  simp only [smul_eq_mul]
  push_cast; ring

/-- The two-copy mean divided by `c₂` dominates `(13 I + 3 S) / 16`. -/
theorem MU2_ge_swapMix : (MU2 - ((cR 2 e0 : ℝ) : ℂ) • swapMix).PosSemidef := by
  rw [cR_two, MU2_sub_swapMix]
  exact smul_psd (swD_psd (by norm_num)) (by norm_num)

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-! ### Powers of a Hermitian matrix -/

section Spectral

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The form of a power in an eigenbasis. -/
theorem spectral_pow {A : Matrix α α ℂ} (hA : A.IsHermitian) (k : ℕ) (f : α → ℂ) :
    (qf (A ^ k) f).re = ∑ j, ‖∑ a, star (hA.eigenvectorBasis j a) * f a‖ ^ 2 *
      hA.eigenvalues j ^ k := by
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hp : ∀ a b, (A ^ k) a b = ∑ j, (hA.eigenvalues j : ℂ) ^ k *
      (hA.eigenvectorBasis j a * star (hA.eigenvectorBasis j b)) := by
    intro a b
    have h : A ^ k = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ k) := by
      rw [map_pow, ← hA.spectral_theorem]
    rw [h, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply, Pi.pow_apply]
    simp; ring
  have h : qf (A ^ k) f = ((∑ j, ‖∑ a, star (hA.eigenvectorBasis j a) * f a‖ ^ 2 *
      hA.eigenvalues j ^ k : ℝ) : ℂ) := by
    rw [qf_eq_sum, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, nsq, hp, star_sum, Finset.sum_mul_sum, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', star_star]; push_cast; ring
  rw [h, Complex.ofReal_re]

/-- Parseval in an eigenbasis. -/
theorem spectral_parseval {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : α → ℂ) :
    ∑ j, ‖∑ a, star (hA.eigenvectorBasis j a) * f a‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  have h := spectral_pow hA 0 f
  simp only [pow_zero, mul_one] at h
  rw [← h, qf_one, Complex.ofReal_re]

theorem eigenvector_orth {A : Matrix α α ℂ} (hA : A.IsHermitian) (i j : α) :
    ∑ a, star (hA.eigenvectorBasis i a) * hA.eigenvectorBasis j a = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- The form at an eigenvector is the eigenvalue. -/
theorem qf_eigenvector {A : Matrix α α ℂ} (hA : A.IsHermitian) (j : α) :
    (qf A (fun a => hA.eigenvectorBasis j a)).re = hA.eigenvalues j := by
  have h := spectral_pow hA 1 (fun a => hA.eigenvectorBasis j a)
  simp only [pow_one, eigenvector_orth] at h
  rw [h, Finset.sum_eq_single j] <;> simp +contextual

/-- Spectral Jensen for powers of a positive form at a unit vector. -/
theorem spectral_jensen {A : Matrix α α ℂ} (hA : A.PosSemidef) {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (k : ℕ) : (qf A ψ).re ^ k ≤ (qf (A ^ k) ψ).re := by
  have h1 := spectral_pow hA.1 1 ψ
  simp only [pow_one] at h1
  rw [h1, spectral_pow hA.1 k ψ]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun _ _ => sq_nonneg _)
    (by rw [spectral_parseval, hψ]) (fun j _ => hA.eigenvalues_nonneg j) k

theorem tens_pow {n : ℕ} (A : Fin n → Matrix α α ℂ) (k : ℕ) :
    tens A ^ k = tens fun i => A i ^ k := by
  induction k with
  | zero => simp only [pow_zero, tens_one]
  | succ k ih => simp only [pow_succ, ih, tens_mul]

end Spectral

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-! ### The averaged measurement -/

/-- The averaged measurement `W(r) = c_t ^ (-1/t) E M r ^ (1 - 1/t)`. -/
noncomputable def Wr (t : ℝ) (r : U3 → ℝ) : Matrix (ZMod 3) (ZMod 3) ℂ := fun a b =>
  ((cR t e0 ^ (-(1 / t)) : ℝ) : ℂ) * ∫ g, ((r g ^ (1 - 1 / t) : ℝ) : ℂ) * MU g a b ∂haarU

theorem qf_Wr {r : U3 → ℝ} (hr : IsD1 r) (t : ℝ) (y : ZMod 3 → ℂ) :
    qf (Wr t r) y = ((cR t e0 ^ (-(1 / t)) * ∫ g, r g ^ (1 - 1 / t) *
      (1 / 2 * ∑ a, ‖y a‖ ^ 2 + 3 / 2 * pw (star y) g) ∂haarU : ℝ) : ℂ) := by
  have cw : Continuous fun g => ((r g ^ (1 - 1 / t) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cont_rpow hr.cont hr.pos _)
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  have e : ∀ g, ((r g ^ (1 - 1 / t) *
      (1 / 2 * ∑ a, ‖y a‖ ^ 2 + 3 / 2 * pw (star y) g) : ℝ) : ℂ) =
      ∑ a, ∑ b, star (y a) * (((r g ^ (1 - 1 / t) : ℝ) : ℂ) * MU g a b) * y b := by
    intro g
    rw [Complex.ofReal_mul, ← qf_MU, qf_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [qf_eq_sum, integral_finsetSum _ fun a _ => cont_integrable (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => cont_integrable (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_const_mul]
  unfold Wr; ring

/-- At a unit vector the form is the pairing with a pure density. -/
theorem qf_Wr_unit {r : U3 → ℝ} (hr : IsD1 r) (t : ℝ) {y : ZMod 3 → ℂ}
    (hy : ∑ a, ‖y a‖ ^ 2 = 1) : (qf (Wr t r) y).re =
      cR t e0 ^ (-(1 / t)) * ∫ g, r g ^ (1 - 1 / t) * kR (pureM (star y)) g ∂haarU := by
  rw [qf_Wr hr, Complex.ofReal_re, hy]
  congr 2; funext g
  rw [kR, wq_pureM, mul_one]

theorem Wr_herm (t : ℝ) (r : U3 → ℝ) : (Wr t r).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold Wr
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← integral_conj]
  congr 2; funext g
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, (MU_herm g).apply a b]

theorem Wr_psd {r : U3 → ℝ} (hr : IsD1 r) (t : ℝ) : (Wr t r).PosSemidef := by
  refine psd_of_re (Wr_herm t r) fun y => ?_
  rw [qf_Wr hr, Complex.ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (cR_pos isDens_e0 t).le _) (integral_nonneg fun g => ?_)
  have := pw_nonneg (star y) g
  have : 0 ≤ ∑ a, ‖y a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_nonneg (Real.rpow_nonneg (hr.pos g).le _) (by linarith)

/-! ### Hölder -/

/-- Hölder's inequality against a power of a density. -/
theorem density_hoelder {r u : U3 → ℝ} (hr : IsD1 r) (cu : Continuous u) (hu : ∀ g, 0 < u g)
    {t : ℝ} (ht : 1 ≤ t) :
    ∫ g, r g ^ (1 - 1 / t) * u g ∂haarU ≤ (∫ g, u g ^ t ∂haarU) ^ (1 / t) := by
  have t0 : 0 < t := by linarith
  have cut := cont_rpow cu hu t
  have hI := integral_pos_cont cut fun g => Real.rpow_pos_of_pos (hu g) t
  set I := ∫ g, u g ^ t ∂haarU with hIdef
  have hU : 0 < I ^ (1 / t) := Real.rpow_pos_of_pos hI _
  have h1t : 1 / t ≤ 1 := by rw [div_le_one t0]; exact ht
  have pt : ∀ g, r g ^ (1 - 1 / t) * u g ≤
      I ^ (1 / t) * ((1 - 1 / t) * r g + 1 / t * (u g ^ t / I)) := by
    intro g
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - 1 / t) (w₂ := 1 / t)
      (by linarith) (by positivity) (hr.pos g).le
      (div_pos (Real.rpow_pos_of_pos (hu g) t) hI).le (by ring)
    have e : I ^ (1 / t) * (u g ^ t / I) ^ (1 / t) = u g := by
      rw [← Real.mul_rpow hI.le (div_pos (Real.rpow_pos_of_pos (hu g) t) hI).le,
        mul_div_cancel₀ _ hI.ne', ← Real.rpow_mul (hu g).le, mul_one_div_cancel t0.ne',
        Real.rpow_one]
    have h2 := mul_le_mul_of_nonneg_left h hU.le
    refine le_trans (le_of_eq ?_) h2
    rw [mul_left_comm, e]
  have h := integral_mono_cont (μ := haarU) ((cont_rpow hr.cont hr.pos _).fun_mul cu)
    (((hr.cont.const_mul _).fun_add ((cut.div_const I).const_mul _)).const_mul _) pt
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (cont_integrable (hr.cont.const_mul _))
    (cont_integrable ((cut.div_const I).const_mul _)), integral_const_mul, integral_const_mul,
    integral_div, hr.int, ← hIdef, div_self hI.ne']
  ring

theorem unit_star {y : ZMod 3 → ℂ} (hy : ∑ a, ‖y a‖ ^ 2 = 1) : ∑ a, ‖star y a‖ ^ 2 = 1 := by
  simpa using hy

theorem cR_rpow_cancel (t : ℝ) : cR t e0 ^ (-(1 / t)) * cR t e0 ^ (1 / t) = 1 := by
  rw [← Real.rpow_add (cR_pos isDens_e0 t)]; simp

/-- The averaged measurement is at most the identity. -/
theorem qf_Wr_le_one {r : U3 → ℝ} (hr : IsD1 r) {t : ℝ} (ht : 1 ≤ t) {y : ZMod 3 → ℂ}
    (hy : ∑ a, ‖y a‖ ^ 2 = 1) : (qf (Wr t r) y).re ≤ 1 := by
  have hv := unit_star hy
  have hR := isDens_pureM hv
  have h := density_hoelder hr (continuous_kR _) (kR_pos hR) ht
  have e : ∫ g, kR (pureM (star y)) g ^ t ∂haarU = cR t e0 := cR_pure t hv
  rw [e] at h
  rw [qf_Wr_unit hr t hy]
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (cR_pos isDens_e0 t).le _)).trans
    (cR_rpow_cancel t).le

/-- `W(r) ≤ I` in operator order. -/
theorem Wr_le_one {r : U3 → ℝ} (hr : IsD1 r) {t : ℝ} (ht : 1 ≤ t) :
    (1 - Wr t r).PosSemidef := by
  have hA := Wr_herm t r
  refine psd_of_re (one_psd.1.sub hA) fun y => ?_
  have h1 : ∀ j, hA.eigenvalues j ≤ 1 := by
    intro j
    have hu := hA.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hu
    have h := qf_Wr_le_one hr ht hu
    rwa [qf_eigenvector hA] at h
  have h2 := spectral_pow hA 1 y
  rw [pow_one] at h2
  rw [qf_sub, qf_one', Complex.sub_re, Complex.ofReal_re, h2, ← spectral_parseval hA y, sub_nonneg]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pow_one]
  exact mul_le_of_le_one_right (sq_nonneg _) (h1 j)

/-! ### Uniform convexity -/

/-- Pairs of orthonormal directions have independent enough densities. -/
theorem integral_kR_sub_sq {v w : ZMod 3 → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1)
    (hw : ∑ a, ‖w a‖ ^ 2 = 1) (h : ∑ a, star (w a) * v a = 0) :
    ∫ g, (kR (pureM v) g - kR (pureM w) g) ^ 2 ∂haarU = 3 / 8 := by
  have hH : (pureM v - pureM w).IsHermitian := (isDens_pureM hv).1.1.sub (isDens_pureM hw).1.1
  have h1 := integral_wq_sq hH ((isDens_pureM hv).sub_trace (isDens_pureM hw))
  rw [pure_dist hv hw, h] at h1
  have e : ∀ g, (kR (pureM v) g - kR (pureM w) g) ^ 2 =
      9 / 4 * wq (pureM v - pureM w) g ^ 2 := by
    intro g; rw [wq_sub]; unfold kR; ring
  simp_rw [e]
  rw [integral_const_mul, h1]
  norm_num

/-- The quadratic gap in midpoint convexity of a power on `[1 / 2, 2]`. -/
theorem midpoint_gap {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 2) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ((x + y) / 2) ^ t ≤ (x ^ t + y ^ t) / 2 - t * (t - 1) * 2 ^ (t - 2) / 8 * (x - y) ^ 2 := by
  set m := t * (t - 1) * (2 : ℝ) ^ (t - 2) with hm
  have t0 : 0 < t := by linarith [ht.1]
  have hpos : ∀ k ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < k := fun k hk =>
    lt_of_lt_of_le (by norm_num) hk.1
  have hint : interior (Set.Icc (1 / 2 : ℝ) 2) ⊆ Set.Icc (1 / 2 : ℝ) 2 := interior_subset
  have hc : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) 2) fun k => k ^ t - m / 2 * k ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f' := fun k => t * k ^ (t - 1) - m * k)
      (f'' := fun k => t * ((t - 1) * k ^ (t - 2)) - m) ?_ ?_ ?_ ?_
    · intro k hk
      exact ((Real.continuousAt_rpow_const k t (Or.inl (hpos k hk).ne')).sub
        (by fun_prop)).continuousWithinAt
    · intro k hk
      have h0 := hpos k (hint hk)
      have d1 := Real.hasDerivAt_rpow_const (x := k) (p := t) (Or.inl h0.ne')
      have d2 := (hasDerivAt_pow 2 k).const_mul (m / 2)
      refine ((d1.fun_sub d2).congr_deriv ?_).hasDerivWithinAt
      norm_num; ring
    · intro k hk
      have h0 := hpos k (hint hk)
      have d1 := (Real.hasDerivAt_rpow_const (x := k) (p := t - 1) (Or.inl h0.ne')).const_mul t
      have d2 := (hasDerivAt_id' k).const_mul m
      refine ((d1.fun_sub d2).congr_deriv ?_).hasDerivWithinAt
      rw [show t - 1 - 1 = t - 2 by ring]; ring
    · intro k hk
      have hk' := hint hk
      have h1 : (2 : ℝ) ^ (t - 2) ≤ k ^ (t - 2) :=
        Real.rpow_le_rpow_of_nonpos (hpos k hk') hk'.2 (by linarith [ht.2])
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg t0.le (by linarith [ht.1] : (0 : ℝ) ≤ t - 1))
      simp only [hm]; linarith
  have h := hc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at h
  linear_combination h

/-- The numerical margin behind `1 / 68`. -/
theorem gap_margin {t : ℝ} (ht : t ∈ Set.Icc (3 / 2 : ℝ) 2) :
    24 / 68 ≤ (t - 1) * (2 : ℝ) ^ (t - 2) := by
  have h1 : (12 / 17 : ℝ) ≤ 2 ^ (t - 2) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith [ht.1] : (-(1 / 2) : ℝ) ≤ t - 2))
    have h0 : (0 : ℝ) < 2 ^ (-(1 / 2) : ℝ) := by positivity
    have h2 : ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    nlinarith
  nlinarith [ht.1]

/-- On an orthonormal pair the averaged measurement has mean at most `1 - 1 / 68`. -/
theorem Wr_pair_le {r : U3 → ℝ} (hr : IsD1 r) {t : ℝ} (ht : t ∈ Set.Icc (3 / 2 : ℝ) 2)
    {x y : ZMod 3 → ℂ} (hx : ∑ a, ‖x a‖ ^ 2 = 1) (hy : ∑ a, ‖y a‖ ^ 2 = 1)
    (hxy : ∑ a, star (x a) * y a = 0) :
    ((qf (Wr t r) x).re + (qf (Wr t r) y).re) / 2 ≤ 1 - 1 / 68 := by
  have ht' : t ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [ht.1], ht.2⟩
  have t0 : 0 < t := by linarith [ht.1]
  have hx' := unit_star hx
  have hy' := unit_star hy
  have Rx := isDens_pureM hx'
  have Ry := isDens_pureM hy'
  set kx := kR (pureM (star x)) with hkx
  set ky := kR (pureM (star y)) with hky
  have cx : Continuous kx := continuous_kR _
  have cy : Continuous ky := continuous_kR _
  have cm : Continuous fun g => (kx g + ky g) / 2 := by fun_prop
  have pm : ∀ g, 0 < (kx g + ky g) / 2 := fun g => by
    have := kR_pos Rx g; have := kR_pos Ry g; positivity
  have cw := cont_rpow hr.cont hr.pos (1 - 1 / t)
  have hc := cR_pos isDens_e0 t
  set c := cR t e0 with hcdef
  set m := t * (t - 1) * (2 : ℝ) ^ (t - 2) with hm
  -- the integrated convexity gap
  have hsq : ∫ g, (kx g - ky g) ^ 2 ∂haarU = 3 / 8 := by
    refine integral_kR_sub_sq hx' hy' ?_
    rw [← hxy]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.star_apply, star_star]; ring
  have cxt := cont_kR_rpow Rx t
  have cyt := cont_kR_rpow Ry t
  have hgap : ∫ g, ((kx g + ky g) / 2) ^ t ∂haarU ≤ c - m / 8 * (3 / 8) := by
    have h := integral_mono_cont (μ := haarU) (cont_rpow cm pm t)
      (((cxt.fun_add cyt).div_const 2).fun_sub
        (((cx.fun_sub cy).fun_pow 2).const_mul (m / 8))) fun g =>
      midpoint_gap ht' (kR_mem Rx g) (kR_mem Ry g)
    refine h.trans (le_of_eq ?_)
    rw [integral_sub (cont_integrable ((cxt.fun_add cyt).div_const 2))
      (cont_integrable (((cx.fun_sub cy).fun_pow 2).const_mul _)), integral_div,
      integral_add (cont_integrable cxt) (cont_integrable cyt), integral_const_mul, hsq]
    have e1 : ∫ g, kR (pureM (star x)) g ^ t ∂haarU = c := cR_pure t hx'
    have e2 : ∫ g, kR (pureM (star y)) g ^ t ∂haarU = c := cR_pure t hy'
    rw [e1, e2]; ring
  -- the relative gap
  have hrel : ∫ g, ((kx g + ky g) / 2) ^ t ∂haarU ≤ c * (1 + -(t / 68)) := by
    refine hgap.trans ?_
    have h1 : t * (24 / 68) ≤ m := by
      have := mul_le_mul_of_nonneg_left (gap_margin ht) t0.le
      rw [hm]; linarith
    have h2 : c * t ≤ 9 / 8 * t := mul_le_mul_of_nonneg_right (cR_le ht') t0.le
    nlinarith
  have hmean : ((qf (Wr t r) x).re + (qf (Wr t r) y).re) / 2 =
      c ^ (-(1 / t)) * ∫ g, r g ^ (1 - 1 / t) * ((kx g + ky g) / 2) ∂haarU := by
    have e : ∀ g, r g ^ (1 - 1 / t) * ((kx g + ky g) / 2) =
        1 / 2 * (r g ^ (1 - 1 / t) * kx g + r g ^ (1 - 1 / t) * ky g) := fun g => by ring
    simp_rw [e]
    rw [qf_Wr_unit hr t hx, qf_Wr_unit hr t hy, integral_const_mul,
      integral_add (cont_integrable (cw.fun_mul cx)) (cont_integrable (cw.fun_mul cy))]
    ring
  have hI0 : 0 ≤ ∫ g, ((kx g + ky g) / 2) ^ t ∂haarU :=
    integral_nonneg fun g => Real.rpow_nonneg (pm g).le _
  have hs : 0 ≤ 1 + -(t / 68) := by linarith [ht.2]
  have h1t : 1 / t ≤ 1 := by rw [div_le_one t0]; exact ht'.1
  rw [hmean]
  calc c ^ (-(1 / t)) * ∫ g, r g ^ (1 - 1 / t) * ((kx g + ky g) / 2) ∂haarU
      ≤ c ^ (-(1 / t)) * (c * (1 + -(t / 68))) ^ (1 / t) :=
        mul_le_mul_of_nonneg_left ((density_hoelder hr cm pm ht'.1).trans
          (Real.rpow_le_rpow hI0 hrel (by positivity))) (Real.rpow_nonneg hc.le _)
    _ = (1 + -(t / 68)) ^ (1 / t) := by
        rw [Real.mul_rpow hc.le hs, ← mul_assoc, cR_rpow_cancel, one_mul]
    _ ≤ 1 + 1 / t * -(t / 68) :=
        rpow_one_add_le_one_add_mul_self (by linarith [ht.2]) (by positivity) h1t
    _ = 1 - 1 / 68 := by field_simp; ring

/-! ### Quarter damping -/

theorem damping_pow_quarter : (67 / 68 : ℝ) ^ 96 ≤ 1 / 4 := by norm_num

/-- The power `96` of an averaged measurement is dominated by quarter damping in one unit
direction. -/
theorem Wr_pow_le {r : U3 → ℝ} (hr : IsD1 r) {t : ℝ} (ht : t ∈ Set.Icc (3 / 2 : ℝ) 2) :
    ∃ v : ZMod 3 → ℂ, ∑ a, ‖v a‖ ^ 2 = 1 ∧ (Vm (1 / 4) v - Wr t r ^ 96).PosSemidef := by
  have hP := Wr_psd hr t
  have hA := hP.1
  set l := hA.eigenvalues with hl
  set e : ZMod 3 → ZMod 3 → ℂ := fun j a => hA.eigenvectorBasis j a with he
  have hunit : ∀ j, ∑ a, ‖e j a‖ ^ 2 = 1 := by
    intro j
    have h := hA.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    exact h
  have horth : ∀ i j, ∑ a, star (e i a) * e j a = if i = j then 1 else 0 :=
    eigenvector_orth hA
  have hval : ∀ j, (qf (Wr t r) (e j)).re = l j := qf_eigenvector hA
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image univ l Finset.univ_nonempty
  have hle1 : l j0 ≤ 1 := by
    rw [← hval]; exact qf_Wr_le_one hr (by linarith [ht.1]) (hunit j0)
  have hle2 : ∀ j, j ≠ j0 → l j ≤ 67 / 68 := by
    intro j hj
    have h := Wr_pair_le hr ht (hunit j) (hunit j0) (by rw [horth, ite_eq_right hj])
    rw [hval, hval] at h
    linarith [hj0 j (Finset.mem_univ j)]
  refine ⟨star (e j0), unit_star (hunit j0), ?_⟩
  refine psd_of_re ((Vm_herm _ _).sub (hA.pow 96)) fun y => ?_
  have hV : (qf (Vm (1 / 4) (star (e j0))) y).re =
      1 / 4 * ∑ j, ‖∑ a, star (e j a) * y a‖ ^ 2 +
        3 / 4 * ‖∑ a, star (e j0 a) * y a‖ ^ 2 := by
    rw [qf_Vm, Complex.ofReal_re, spectral_parseval hA y]
    norm_num
  rw [qf_sub, Complex.sub_re, spectral_pow hA, hV, sub_nonneg, Finset.mul_sum]
  change ∑ j, ‖∑ a, star (e j a) * y a‖ ^ 2 * l j ^ 96 ≤ _
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j0),
    ← Finset.add_sum_erase univ (fun j => 1 / 4 * ‖∑ a, star (e j a) * y a‖ ^ 2)
      (Finset.mem_univ j0)]
  have h1 : l j0 ^ 96 ≤ 1 := pow_le_one₀ (hP.eigenvalues_nonneg j0) hle1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖∑ a, star (e j0 a) * y a‖)
  have h3 : ∑ j ∈ univ.erase j0, ‖∑ a, star (e j a) * y a‖ ^ 2 * l j ^ 96 ≤
      ∑ j ∈ univ.erase j0, 1 / 4 * ‖∑ a, star (e j a) * y a‖ ^ 2 := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h4 := (pow_le_pow_left₀ (hP.eigenvalues_nonneg j)
      (hle2 j (Finset.ne_of_mem_erase hj)) 96).trans damping_pow_quarter
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖∑ a, star (e j a) * y a‖)
    linarith
  linarith

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

section Word

variable {n : ℕ}

/-- The outcome density of the word measurement on a vector. -/
noncomputable def pU (ψ : (Fin n → ZMod 3) → ℂ) (z : Wd n) : ℝ :=
  (qf (tens fun i => MU (z i)) ψ).re

theorem continuous_qf_MU (ψ : (Fin n → ZMod 3) → ℂ) :
    Continuous fun z : Wd n => qf (tens fun i => MU (z i)) ψ :=
  continuous_qf (continuous_tens (K := fun i (z : Wd n) => MU (z i))
    fun i a b => (continuous_MU a b).comp (continuous_apply i)) ψ

theorem continuous_pU (ψ : (Fin n → ZMod 3) → ℂ) : Continuous (pU ψ) :=
  Complex.continuous_re.comp (continuous_qf_MU ψ)

/-- Sites dominating a multiple of the identity give a form bounded below. -/
theorem qf_tens_half {A : Fin n → Matrix (ZMod 3) (ZMod 3) ℂ}
    (hA : ∀ i, (A i - ((1 / 2 : ℝ) : ℂ) • 1).PosSemidef) {ψ : (Fin n → ZMod 3) → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : (1 / 2 : ℝ) ^ n ≤ (qf (tens A) ψ).re := by
  have h := qf_tens_mono (fun _ => smul_psd one_psd (by norm_num)) hA ψ
  refine le_trans (le_of_eq ?_) h
  rw [tens_smul (fun _ => ((1 / 2 : ℝ) : ℂ)) fun _ => 1, tens_one, qf_smul, qf_one, hψ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_one, mul_one,
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem MU_lower (g : U3) : (MU g - ((1 / 2 : ℝ) : ℂ) • 1).PosSemidef := by
  refine psd_of_re ((MU_herm g).sub (smul_psd one_psd (by norm_num)).1) fun y => ?_
  rw [qf_sub, qf_MU, qf_smul, qf_one', Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have := pw_nonneg (star y) g
  linarith

theorem one_half_lower : ((1 : Matrix (ZMod 3) (ZMod 3) ℂ) - ((1 / 2 : ℝ) : ℂ) • 1).PosSemidef := by
  have h : (1 : Matrix (ZMod 3) (ZMod 3) ℂ) - ((1 / 2 : ℝ) : ℂ) • 1 =
      ((1 / 2 : ℝ) : ℂ) • 1 := by
    rw [sub_eq_iff_eq_add, ← add_smul, ← Complex.ofReal_add]; norm_num
  rw [h]
  exact smul_psd one_psd (by norm_num)

theorem pU_lower {ψ : (Fin n → ZMod 3) → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (z : Wd n) :
    (1 / 2 : ℝ) ^ n ≤ pU ψ z := qf_tens_half (fun i => MU_lower (z i)) hψ

theorem pU_pos {ψ : (Fin n → ZMod 3) → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (z : Wd n) : 0 < pU ψ z :=
  lt_of_lt_of_le (by positivity) (pU_lower hψ z)

/-- Mean of the density against a product weight. -/
theorem integral_pU_weight (ψ : (Fin n → ZMod 3) → ℂ) {ω : Fin n → U3 → ℝ}
    (hω : ∀ i, Continuous (ω i)) :
    ∫ z, pU ψ z * ∏ i, ω i (z i) ∂muN n =
      (qf (tens fun i => (fun a b => ∫ g, ((ω i g : ℝ) : ℂ) * MU g a b ∂haarU :
        Matrix (ZMod 3) (ZMod 3) ℂ)) ψ).re := by
  have hK : ∀ i a b, Continuous fun g => (((ω i g : ℝ) : ℂ) • MU g) a b := fun i a b =>
    (Complex.continuous_ofReal.comp (hω i)).fun_mul (continuous_MU a b)
  have h := integral_qf_tens (K := fun i g => ((ω i g : ℝ) : ℂ) • MU g) hK ψ
  have e : ∀ z : Wd n, pU ψ z * ∏ i, ω i (z i) =
      (qf (tens fun i => ((ω i (z i) : ℝ) : ℂ) • MU (z i)) ψ).re := by
    intro z
    rw [tens_smul, qf_smul, ← Complex.ofReal_prod, Complex.re_ofReal_mul, mul_comm]; rfl
  simp_rw [e]
  rw [integral_re' (continuous_qf (continuous_tens
    (K := fun i (z : Wd n) => ((ω i (z i) : ℝ) : ℂ) • MU (z i))
    fun i a b => (hK i a b).comp (continuous_apply i)) ψ), h]
  rfl

theorem integral_pU {ψ : (Fin n → ZMod 3) → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∫ z, pU ψ z ∂muN n = 1 := by
  have h := integral_pU_weight ψ (ω := fun _ _ => 1) fun _ => continuous_const
  simp only [Finset.prod_const_one, mul_one, Complex.ofReal_one, one_mul, integral_MU] at h
  rw [h]
  change (qf (tens fun _ => 1) ψ).re = 1
  rw [tens_one, qf_one, hψ]; simp

/-! ## Conditional densities and the inverse estimate -/

theorem integral_pU_sq (ψ : (Fin n → ZMod 3) → ℂ) :
    ∫ z, pU ψ z ^ 2 ∂muN n = (qf (tens fun _ : Fin n => MU2) (dbl ψ)).re := by
  have hK : ∀ (_ : Fin n) (p q : ZMod 3 × ZMod 3),
      Continuous fun g => MU g p.1 q.1 * MU g p.2 q.2 := fun _ p q => by fun_prop
  have h := integral_qf_tens (K := fun (_ : Fin n) g =>
    (fun p q => MU g p.1 q.1 * MU g p.2 q.2 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ))
    hK (dbl ψ)
  have e : ∀ z : Wd n, pU ψ z ^ 2 = (qf (tens fun i =>
      (fun p q => MU (z i) p.1 q.1 * MU (z i) p.2 q.2 :
        Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ)) (dbl ψ)).re := by
    intro z
    rw [qf_dbl_prod (fun i => MU (z i)) (fun i => MU (z i)),
      ← qf_ofReal_re (tens_posSemidef fun i => MU_psd (z i)), ← Complex.ofReal_mul,
      Complex.ofReal_re, ← sq]
    rfl
  simp_rw [e]
  rw [integral_re' (continuous_qf (continuous_tens (K := fun (i : Fin n) (z : Wd n) =>
    (fun p q => MU (z i) p.1 q.1 * MU (z i) p.2 q.2 :
      Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ))
    fun i p q => (hK i p q).comp (continuous_apply i)) _), h]
  rfl

/-- The second moment dominates the partial swap form. -/
theorem second_moment_ge (ψ : (Fin n → ZMod 3) → ℂ) :
    cR 2 e0 ^ n * (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re ≤
      ∫ z, pU ψ z ^ 2 ∂muN n := by
  rw [integral_pU_sq]
  have h := qf_tens_mono (A := fun _ : Fin n => ((cR 2 e0 : ℝ) : ℂ) • swapMix)
    (B := fun _ => MU2) (fun _ => smul_psd swapMix_psd (cR_pos isDens_e0 2).le)
    (fun _ => MU2_ge_swapMix) (dbl ψ)
  refine le_trans (le_of_eq ?_) h
  rw [tens_smul (fun _ => ((cR 2 e0 : ℝ) : ℂ)), qf_smul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end Word

section Free

variable {n : ℕ} {ψ : (Fin n → ZMod 3) → ℂ}

/-- The partition function of the tilted word law. -/
noncomputable def zU (ψ : (Fin n → ZMod 3) → ℂ) (t : ℝ) : ℝ := ∫ z, pU ψ z ^ t ∂muN n

theorem cont_pU_rpow (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℝ) : Continuous fun z => pU ψ z ^ t :=
  cont_rpow (continuous_pU ψ) (pU_pos hψ) t

theorem zU_pos (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℝ) : 0 < zU ψ t := by
  have h := avg_pos ∅ (cont_pU_rpow hψ t) (fun z => Real.rpow_pos_of_pos (pU_pos hψ z) t) 1
  rwa [avg_empty] at h

/-- The tilted word density. -/
noncomputable def qU (ψ : (Fin n → ZMod 3) → ℂ) (t : ℝ) (z : Wd n) : ℝ := pU ψ z ^ t / zU ψ t

theorem isPD_qU (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℝ) : IsPD (qU ψ t) where
  cont := (cont_pU_rpow hψ t).div_const _
  pos := fun z => div_pos (Real.rpow_pos_of_pos (pU_pos hψ z) t) (zU_pos hψ t)
  int := by
    unfold qU
    rw [integral_div]
    exact div_self (zU_pos hψ t).ne'

theorem cont_log_pU (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : Continuous fun z => Real.log (pU ψ z) :=
  (continuous_pU ψ).log fun z => (pU_pos hψ z).ne'

theorem ent_qU (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℝ) : ent (qU ψ t) univ =
    Real.log (zU ψ t) - t * ∫ z, qU ψ t z * Real.log (pU ψ z) ∂muN n := by
  have hq := isPD_qU hψ t
  rw [hq.ent_univ]
  have e : ∀ z, qU ψ t z * Real.log (qU ψ t z) =
      t * (qU ψ t z * Real.log (pU ψ z)) - Real.log (zU ψ t) * qU ψ t z := by
    intro z
    have : Real.log (qU ψ t z) = t * Real.log (pU ψ z) - Real.log (zU ψ t) := by
      rw [qU, Real.log_div (Real.rpow_pos_of_pos (pU_pos hψ z) t).ne' (zU_pos hψ t).ne',
        Real.log_rpow (pU_pos hψ z)]
    rw [this]; ring
  simp_rw [e]
  rw [integral_sub (cont_integrable ((hq.cont.fun_mul (cont_log_pU hψ)).const_mul _))
    (cont_integrable (hq.cont.const_mul _)), integral_const_mul, integral_const_mul, hq.int]
  ring

/-- Entropy excess of the tilted law over product pure sites. -/
noncomputable def dU (ψ : (Fin n → ZMod 3) → ℂ) (t : ℝ) : ℝ := ent (qU ψ t) univ - n * hPure t

/-- Free energy normalized by pure sites. -/
noncomputable def fU (ψ : (Fin n → ZMod 3) → ℂ) (t : ℝ) : ℝ :=
  Real.log (zU ψ t) - n * Real.log (cR t e0)

theorem hasDerivAt_fU (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    HasDerivAt (fun s => fU ψ s / s) (-dU ψ t / t ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith [ht.1] |> ne_of_gt
  have hz := (zU_pos hψ t).ne'
  have hc := (cR_pos isDens_e0 t).ne'
  have d1 : HasDerivAt (zU ψ) (∫ z, pU ψ z ^ t * Real.log (pU ψ z) ∂muN n) t :=
    hasDerivAt_integral_rpow (continuous_pU ψ) (pU_pos hψ) t
  have d2 : HasDerivAt (fun s => cR s e0) (mR t e0) t :=
    hasDerivAt_integral_rpow (continuous_kR e0) (kR_pos isDens_e0) t
  have d3 := ((d1.log hz).fun_sub ((d2.log hc).const_mul (n : ℝ))).fun_div (hasDerivAt_id' t) ht0
  refine d3.congr_deriv ?_
  have hE : hPure t = _ := entropy_eq isDens_e0 t
  have e : ∫ z, qU ψ t z * Real.log (pU ψ z) ∂muN n =
      (∫ z, pU ψ z ^ t * Real.log (pU ψ z) ∂muN n) / zU ψ t := by
    rw [← integral_div]
    congr 1; funext z; unfold qU; ring
  unfold dU
  rw [ent_qU hψ, hE, e]
  congr 1
  ring

theorem fU_one (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : fU ψ 1 = 0 := by
  unfold fU zU
  simp_rw [Real.rpow_one]
  rw [integral_pU hψ, cR_one isDens_e0]; simp

/-- Lower bound for the free energy at the second moment. -/
theorem fU_two (hB : 0 < (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re) :
    Real.log (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re ≤ fU ψ 2 := by
  have h := second_moment_ge ψ
  have hc : 0 < cR 2 e0 := cR_pos isDens_e0 2
  have h2 := Real.log_le_log (mul_pos (pow_pos hc n) hB) h
  rw [Real.log_mul (pow_pos hc n).ne' hB.ne', Real.log_pow] at h2
  unfold fU zU
  simp_rw [Real.rpow_two]
  linarith

/-- A temperature at which the free energy is large and the entropy excess is at most `3 L`. The
mean value theorem is applied in the variable `1 / t`. -/
theorem exists_temperature (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (h0 : ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 ≤ dU ψ t)
    {L : ℝ} (hL : -L ≤ fU ψ 2) :
    0 ≤ L ∧ ∃ t ∈ Set.Icc (3 / 2 : ℝ) 2, dU ψ t ≤ 3 * L ∧ -L / 2 ≤ fU ψ t / t := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) 2, HasDerivAt (fun s => fU ψ s / s) (-dU ψ t / t ^ 2) t :=
    fun t ht => hasDerivAt_fU hψ ht
  have anti : AntitoneOn (fun s => fU ψ s / s) (Set.Icc 1 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h0 t ht')) (sq_nonneg t)
  have m1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have m2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have m3 : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have v1 : fU ψ 1 / 1 = 0 := by rw [fU_one hψ, zero_div]
  have a3 : fU ψ (3 / 2) / (3 / 2) ≤ fU ψ 1 / 1 := anti m1 m3 (by norm_num)
  have a2 : fU ψ 2 / 2 ≤ fU ψ 1 / 1 := anti m1 m2 (by norm_num)
  rw [v1] at a3 a2
  refine ⟨by linarith, ?_⟩
  have hg : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => -s⁻¹) (1 / s ^ 2) s := fun s hs =>
    ((hasDerivAt_inv hs.ne').fun_neg).congr_deriv (by rw [neg_neg, one_div])
  obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun s => fU ψ s / s)
    (fun t => -dU ψ t / t ^ 2) (show (3 / 2 : ℝ) < 2 by norm_num)
    (fun t ht => (hd t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨by linarith [ht.1], ht.2.le⟩) (fun s : ℝ => -s⁻¹) (fun s => 1 / s ^ 2)
    (fun t ht => (hg t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hg t (by linarith [ht.1]))
  have ht1 : t ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [ht.1], ht.2.le⟩
  have ht0 : 0 < t := by linarith [ht.1]
  refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
  · have h1 : dU ψ t = 6 * (fU ψ (3 / 2) / (3 / 2) - fU ψ 2 / 2) := by
      field_simp at he
      norm_num at he
      linarith
    rw [h1]; linarith
  · have := anti ht1 m2 ht.2.le
    simp only at this
    linarith

end Free

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-! ### Entropy increments -/

section Site

variable {n : ℕ} {q : Wd n → ℝ} {t : ℝ} {i : Fin n} {R : Wd n → Matrix (ZMod 3) (ZMod 3) ℂ}

/-- The conditional law of the `i`-th coordinate given all others is a tilted one-site density. -/
structure IsSiteU (q : Wd n → ℝ) (t : ℝ) (i : Fin n) (R : Wd n → Matrix (ZMod 3) (ZMod 3) ℂ) :
    Prop where
  dens : ∀ z, IsDens (R z)
  dep : DepOn (univ.erase i) R
  site : ∀ z, q z = avg (univ.erase i) q z * rR t (R z) (z i)

/-- The conditional entropy of one coordinate given all others is at least `h_t`. -/
theorem IsSiteU.full (h : IsSiteU q t i R) (hq : IsPD q) (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    hPure t ≤ ent q univ - ent q (univ.erase i) := by
  set d := avg (univ.erase i) q with hd
  have cd : Continuous d := continuous_avg _ hq.cont
  have pd : ∀ z, 0 < d z := hq.avg_pos _
  have cF : Continuous fun z => q z * Real.log (q z) :=
    hq.cont.fun_mul (hq.cont.log fun z => (hq.pos z).ne')
  have cF' : Continuous fun z => ∫ g, q (Function.update z i g) *
      Real.log (q (Function.update z i g)) ∂haarU :=
    continuous_param (F := fun z g => q (Function.update z i g) *
      Real.log (q (Function.update z i g))) (cF.comp (continuous_upd i))
  have cdd : Continuous fun z => d z * Real.log (d z) := cd.fun_mul (hq.cont_log _)
  have pt : ∀ z, ∫ g, q (Function.update z i g) * Real.log (q (Function.update z i g)) ∂haarU ≤
      d z * Real.log (d z) - d z * hPure t := by
    intro z
    have hR := h.dens z
    have val : ∀ g, q (Function.update z i g) = d z * rR t (R z) g := by
      intro g
      have hu : ∀ j ∈ univ.erase i, Function.update z i g j = z j := fun j hj =>
        Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [h.site, depOn_avg _ q _ z hu, h.dep _ z hu, Function.update_self]
    have cr := continuous_rR hR t
    have clr : Continuous fun g => Real.log (rR t (R z) g) :=
      cr.log fun g => (rR_pos hR t g).ne'
    have e : ∀ g, q (Function.update z i g) * Real.log (q (Function.update z i g)) =
        d z * Real.log (d z) * rR t (R z) g + d z * (rR t (R z) g * Real.log (rR t (R z) g)) := by
      intro g
      rw [val, Real.log_mul (pd z).ne' (rR_pos hR t g).ne']; ring
    simp_rw [e]
    rw [integral_add (cont_integrable (cr.const_mul _))
      (cont_integrable ((cr.fun_mul clr).const_mul _)), integral_const_mul, integral_const_mul,
      integral_rR hR, mul_one]
    have h1 := mul_le_mul_of_nonneg_left (entropy_ge hR ht) (pd z).le
    unfold dEnt at h1
    linarith
  have h1 := integral_mono_cont' cF' (cdd.fun_sub (cd.mul_const (hPure t))) pt
  rw [← integral_resample i cF, integral_sub (cont_integrable cdd)
    (cont_integrable (cd.mul_const _)), integral_mul_const, hd, integral_avg _ hq.cont, hq.int,
    one_mul] at h1
  have h2 := hq.ent_univ
  have h3 : ent q (univ.erase i) = -∫ z, d z * Real.log (d z) ∂muN n := rfl
  rw [h2, h3]
  linarith

/-- Each conditional entropy is at least `h_t`, whichever coordinates are conditioned on. -/
theorem IsSiteU.increment (h : IsSiteU q t i R) (hq : IsPD q) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    {J : Finset (Fin n)} (hi : i ∉ J) : hPure t ≤ ent q (insert i J) - ent q J := by
  have h1 := hq.ent_submod (J := J) (K := univ.erase i)
    (fun j hj => Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hj), Finset.mem_univ j⟩)
    (Finset.notMem_erase i univ)
  rw [Finset.insert_erase (Finset.mem_univ i)] at h1
  exact (h.full hq ht).trans h1

/-- The entropy excess is nonnegative, and some bipartition has mutual information at most the
excess and total conditional entropy excess at most twice the excess. -/
theorem exists_split (hq : IsPD q) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    {R : Fin n → Wd n → Matrix (ZMod 3) (ZMod 3) ℂ} (h : ∀ i, IsSiteU q t i (R i)) :
    0 ≤ ent q univ - n * hPure t ∧
    ∃ A : Finset (Fin n),
      ent q A + ent q Aᶜ - ent q univ ≤ ent q univ - n * hPure t ∧
      ∑ i, (ent q (insert i (side A i)) - ent q (side A i)) - n * hPure t ≤
        2 * (ent q univ - n * hPure t) := by
  set g : Finset (Fin n) → ℝ := fun J => ent q J - J.card * hPure t with hg
  have g0 : g ∅ = 0 := by simp [hg, hq.ent_empty]
  have ginc : ∀ {J : Finset (Fin n)} {i : Fin n}, i ∉ J →
      g (insert i J) - g J = ent q (insert i J) - ent q J - hPure t := by
    intro J i hi
    simp only [hg, Finset.card_insert_of_notMem hi]
    push_cast; ring
  have gstep : ∀ {J : Finset (Fin n)} {i : Fin n}, i ∉ J → g J ≤ g (insert i J) := by
    intro J i hi
    have := ginc hi
    have := (h i).increment hq ht hi
    linarith
  have gunion : ∀ J S : Finset (Fin n), g J ≤ g (J ∪ S) := by
    intro J S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.union_insert]
      by_cases haJ : a ∈ J ∪ S
      · rwa [Finset.insert_eq_of_mem haJ]
      · exact ih.trans (gstep haJ)
  have gmono : ∀ K, g K ≤ g univ := fun K => by
    have := gunion K univ
    rwa [Finset.union_eq_right.mpr (Finset.subset_univ K)] at this
  have gu : g univ = ent q univ - n * hPure t := by
    simp only [hg, Finset.card_univ, Fintype.card_fin]
  have gsub : ∀ {J K : Finset (Fin n)}, J ⊆ K → ∀ {i}, i ∉ K →
      g (insert i K) - g K ≤ g (insert i J) - g J := by
    intro J K hJK i hi
    rw [ginc hi, ginc fun h' => hi (hJK h')]
    have := hq.ent_submod hJK hi
    linarith
  refine ⟨?_, ?_⟩
  · rw [← gu, ← g0]; exact gmono _
  obtain ⟨A, hA⟩ := exists_partition g0 gmono gsub
  refine ⟨A, ?_, ?_⟩
  · have e : ((A.card : ℝ) + (Aᶜ.card : ℝ)) = n := by
      have := Finset.card_add_card_compl A
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have m1 := gmono A
    have m2 := gmono Aᶜ
    have e1 : g A + g Aᶜ = ent q A + ent q Aᶜ - n * hPure t := by
      simp only [hg]; rw [← e]; ring
    linarith
  · rw [← gu]
    refine le_trans (le_of_eq ?_) hA
    rw [Finset.sum_congr rfl fun i _ => ginc (not_mem_side A i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

end Site

/-! ### The conditional density -/

section Cond

variable {n : ℕ} {q : Wd n → ℝ}

/-- The conditional density of the `i`-th coordinate given the coordinates in `J`, as a function
on words. -/
noncomputable def condD (q : Wd n → ℝ) (i : Fin n) (J : Finset (Fin n)) (z : Wd n) : ℝ :=
  avg (insert i J) q z / avg J q z

theorem condD_pos (hq : IsPD q) (i : Fin n) (J : Finset (Fin n)) (z : Wd n) :
    0 < condD q i J z := div_pos (hq.avg_pos _ z) (hq.avg_pos _ z)

theorem continuous_condD (hq : IsPD q) (i : Fin n) (J : Finset (Fin n)) :
    Continuous (condD q i J) :=
  (continuous_avg _ hq.cont).div₀ (continuous_avg _ hq.cont) fun z => (hq.avg_pos _ z).ne'

theorem dep_condD (q : Wd n → ℝ) (i : Fin n) (J : Finset (Fin n)) :
    DepOn (insert i J) (condD q i J) :=
  (depOn_avg (insert i J) q).comp₂ ((depOn_avg J q).mono (Finset.subset_insert i J)) (· / ·)

/-- With the visible word fixed, the conditional density is a one-site probability density. -/
theorem isD1_condD (hq : IsPD q) {i : Fin n} {J : Finset (Fin n)} (hi : i ∉ J) (w : Wd n) :
    IsD1 fun g => condD q i J (Function.update w i g) where
  cont := (continuous_condD hq i J).comp (continuous_const.update i continuous_id)
  pos := fun _ => condD_pos hq i J _
  int := by
    have e : ∀ g, avg J q (Function.update w i g) = avg J q w := fun g =>
      depOn_avg J q _ _ fun j hj =>
        Function.update_of_ne (fun h : j = i => hi (by rw [← h]; exact hj)) _ _
    have hJ : univ.erase i ∩ insert i J = J := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert]
      exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨fun h' => hi (h' ▸ h), Or.inr h⟩⟩
    unfold condD
    simp_rw [e]
    rw [integral_div, ← avg_erase i (continuous_avg _ hq.cont), avg_avg _ _ hq.cont, hJ]
    exact div_self (hq.avg_pos _ _).ne'

/-- The mean log conditional density is minus the conditional entropy. -/
theorem integral_log_condD (hq : IsPD q) (i : Fin n) (J : Finset (Fin n)) :
    ∫ z, q z * Real.log (condD q i J z) ∂muN n = -(ent q (insert i J) - ent q J) := by
  have e : ∀ z, q z * Real.log (condD q i J z) =
      q z * Real.log (avg (insert i J) q z) - q z * Real.log (avg J q z) := by
    intro z
    rw [condD, Real.log_div (hq.avg_pos _ z).ne' (hq.avg_pos _ z).ne', mul_sub]
  simp_rw [e]
  rw [integral_sub (cont_integrable (hq.cont.fun_mul (hq.cont_log _)))
    (cont_integrable (hq.cont.fun_mul (hq.cont_log _))), hq.ent_eq, hq.ent_eq]
  ring

end Cond

/-! ### The word law -/

section Env

variable {n : ℕ} {ψ : (Fin n → ZMod 3) → ℂ}

/-- The matrix seen by one site when the others are measured. -/
noncomputable def eU (ψ : (Fin n → ZMod 3) → ℂ) (i : Fin n) (z : Wd n) :
    Matrix (ZMod 3) (ZMod 3) ℂ := fun a b =>
  qf (tens (Function.update (fun j => MU (z j)) i (Matrix.single a b 1))) ψ

/-- The mass seen by one site. -/
noncomputable def tU (ψ : (Fin n → ZMod 3) → ℂ) (i : Fin n) (z : Wd n) : ℝ :=
  (qf (tens (Function.update (fun j => MU (z j)) i 1)) ψ).re

/-- The normalized matrix seen by one site. -/
noncomputable def RU (ψ : (Fin n → ZMod 3) → ℂ) (i : Fin n) (z : Wd n) :
    Matrix (ZMod 3) (ZMod 3) ℂ := (((tU ψ i z)⁻¹ : ℝ) : ℂ) • eU ψ i z

theorem update_psd (i : Fin n) (z : Wd n) {B : Matrix (ZMod 3) (ZMod 3) ℂ} (hB : B.PosSemidef)
    (j : Fin n) : (Function.update (fun j => MU (z j)) i B j).PosSemidef := by
  by_cases h : j = i
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact MU_psd _

theorem tU_pos (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin n) (z : Wd n) : 0 < tU ψ i z := by
  refine lt_of_lt_of_le (show (0 : ℝ) < (1 / 2) ^ n by positivity) (qf_tens_half ?_ hψ)
  intro j
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact one_half_lower
  · rw [Function.update_of_ne h]; exact MU_lower _

theorem env_congr (i : Fin n) (B : Matrix (ZMod 3) (ZMod 3) ℂ) {z z' : Wd n}
    (h : ∀ j ∈ univ.erase i, z j = z' j) :
    Function.update (fun j => MU (z j)) i B = Function.update (fun j => MU (z' j)) i B := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj,
      h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]

theorem eU_herm (i : Fin n) (z : Wd n) : (eU ψ i z).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold eU
  rw [star_qf, tens_conjTranspose]
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self, Matrix.conjTranspose_single, star_one]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact MU_herm _

theorem eU_psd (i : Fin n) (z : Wd n) : (eU ψ i z).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (eU_herm i z) fun x => ?_
  have hx : (pureM (star x)).PosSemidef := posSemidef_vecMulVec_self_star (star x)
  have h := qf_nonneg (tens_posSemidef (update_psd i z hx)) ψ
  rw [qf_update] at h
  change 0 ≤ qf (eU ψ i z) x
  rw [qf_eq_sum]
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  rw [pureM_apply, Pi.star_apply, Pi.star_apply, star_star]
  unfold eU; ring

theorem eU_trace (i : Fin n) (z : Wd n) : (eU ψ i z).trace = ((tU ψ i z : ℝ) : ℂ) := by
  unfold tU
  rw [qf_ofReal_re (tens_posSemidef (update_psd i z one_psd)), qf_update, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.diag_apply]
  rfl

theorem isDens_RU (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin n) (z : Wd n) : IsDens (RU ψ i z) := by
  have h := tU_pos hψ i z
  refine ⟨smul_psd (eU_psd i z) (inv_nonneg.mpr h.le), ?_⟩
  unfold RU
  rw [Matrix.trace_smul, eU_trace, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h.ne']
  simp

theorem pU_eq_site (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin n) (z : Wd n) :
    pU ψ z = tU ψ i z * kR (RU ψ i z) (z i) := by
  have h := tU_pos hψ i z
  have hc : ((tU ψ i z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hP : ∀ a b, eU ψ i z a b = ((tU ψ i z : ℝ) : ℂ) * RU ψ i z a b := by
    intro a b
    unfold RU
    rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, mul_inv_cancel_left₀ hc]
  have htr : ∑ a, RU ψ i z a a = 1 := (isDens_RU hψ i z).2
  have e : qf (tens fun j => MU (z j)) ψ = ((tU ψ i z : ℝ) : ℂ) *
      (((1 / 2 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) *
        ∑ a, ∑ b, col0 (z i) a * star (col0 (z i) b) * RU ψ i z a b) := by
    have h1 := qf_update (fun j => MU (z j)) i (MU (z i)) ψ
    rw [Function.update_eq_self i (fun j => MU (z j))] at h1
    rw [h1]
    change ∑ a, ∑ b, MU (z i) a b * eU ψ i z a b = _
    have h2 : ∀ a b, MU (z i) a b * eU ψ i z a b = ((tU ψ i z : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * (if a = b then RU ψ i z a b else 0) +
          (3 / 2 : ℂ) * (col0 (z i) a * star (col0 (z i) b) * RU ψ i z a b)) := by
      intro a b
      rw [hP]; unfold MU
      split_ifs <;> ring
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, htr]
    push_cast; ring
  unfold pU
  rw [e, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  rfl
/-- The tilted word law has tilted one-site conditionals. -/
theorem isSiteU_qU (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℝ) (i : Fin n) :
    IsSiteU (qU ψ t) t i (RU ψ i) := by
  have hT := isDens_RU hψ i
  have hdep : ∀ {z z' : Wd n}, (∀ j ∈ univ.erase i, z j = z' j) →
      tU ψ i z = tU ψ i z' ∧ RU ψ i z = RU ψ i z' := by
    intro z z' h
    have h1 : tU ψ i z = tU ψ i z' := by unfold tU; rw [env_congr i 1 h]
    refine ⟨h1, ?_⟩
    unfold RU
    rw [h1]
    congr 1
    ext a b
    unfold eU
    rw [env_congr i _ h]
  refine ⟨hT, fun z z' h => (hdep h).2, fun z => ?_⟩
  have hc := cR_pos (hT z) t
  have hZ := zU_pos hψ t
  have hE := tU_pos hψ i z
  have val : ∀ g, qU ψ t (Function.update z i g) =
      tU ψ i z ^ t / zU ψ t * kR (RU ψ i z) g ^ t := by
    intro g
    have hu := hdep (z := Function.update z i g) (z' := z) fun j hj =>
      Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    unfold qU
    rw [pU_eq_site hψ i, hu.1, hu.2, Function.update_self,
      Real.mul_rpow hE.le (kR_pos (hT z) g).le]
    ring
  have hav : avg (univ.erase i) (qU ψ t) z = tU ψ i z ^ t / zU ψ t * cR t (RU ψ i z) := by
    rw [avg_erase i (isPD_qU hψ t).cont]
    simp_rw [val]
    rw [integral_const_mul]; rfl
  have h1 := val (z i)
  rw [Function.update_eq_self] at h1
  rw [h1, hav]
  unfold rR
  field_simp

end Env

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-- Fixed conditioning words with averaged measurements of energy `B ^ 8`. -/
theorem exists_cond_damping {n : ℕ} {ψ : (Fin n → ZMod 3) → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hB : 0 < (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re) :
    ∃ t ∈ Set.Icc (3 / 2 : ℝ) 2, ∃ r : Fin n → U3 → ℝ, (∀ i, IsD1 (r i)) ∧
      (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re ^ 8 ≤
        (qf (tens fun i => Wr t (r i)) ψ).re := by
  set B := (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re with hBdef
  have hq := isPD_qU hψ
  have h0 : ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 ≤ dU ψ t := fun t ht =>
    (exists_split (hq t) ht (isSiteU_qU hψ t)).1
  obtain ⟨-, t, ht, hΔ, hfe⟩ := exists_temperature hψ h0 (L := -Real.log B)
    (by rw [neg_neg]; exact fU_two hB)
  have ht1 : t ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [ht.1], ht.2⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have hΔ0 := h0 t ht1
  obtain ⟨-, A, hI, hG⟩ := exists_split (hq t) ht1 (isSiteU_qU hψ t)
  set q := qU ψ t with hqdef
  set θ := 1 - 1 / t with hθ
  set D : Fin n → Wd n → ℝ := fun i => condD q i (side A i) with hD
  have pD : ∀ i z, 0 < D i z := fun i => condD_pos (hq t) i (side A i)
  set l : Fin n → Wd n → ℝ := fun i z => Real.log (D i z) with hl
  have cl : ∀ i, Continuous (l i) := fun i =>
    (continuous_condD (hq t) i (side A i)).log fun z => (pD i z).ne'
  have cS : ∀ S : Finset (Fin n), Continuous fun z => ∑ i ∈ S, θ * l i z := fun S =>
    continuous_finsetSum _ fun i _ => (cl i).const_mul θ
  obtain ⟨w, hw⟩ := (hq t).decouple A (cont_log_pU hψ) (cS A) (cS Aᶜ)
  set r : Fin n → U3 → ℝ := fun i g => D i (Function.update w i g) with hr
  have dr : ∀ i, IsD1 (r i) := fun i => isD1_condD (hq t) (not_mem_side A i) w
  refine ⟨t, ht, r, dr, ?_⟩
  -- the integrand is the density times a product of weights
  have fac : ∀ z, Real.exp (Real.log (pU ψ z) + ∑ i ∈ A, θ * l i (A.piecewise z w) +
      ∑ i ∈ Aᶜ, θ * l i (A.piecewise w z)) = pU ψ z * ∏ i, r i (z i) ^ θ := by
    intro z
    have e1 : ∑ i ∈ A, θ * l i (A.piecewise z w) = ∑ i ∈ A, θ * Real.log (r i (z i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : D i (A.piecewise z w) = r i (z i) := dep_condD q i (side A i) _ _ fun j hj => by
        by_cases hji : j = i
        · subst hji; simp [hi]
        · have hj' : j ∉ A := by simpa [side, hi, hji] using hj
          simp [hj', hji]
      simp only [hl, this]
    have e2 : ∑ i ∈ Aᶜ, θ * l i (A.piecewise w z) = ∑ i ∈ Aᶜ, θ * Real.log (r i (z i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ∉ A := Finset.mem_compl.mp hi
      have : D i (A.piecewise w z) = r i (z i) := dep_condD q i (side A i) _ _ fun j hj => by
        by_cases hji : j = i
        · subst hji; simp [hi']
        · have hj' : j ∈ A := by simpa [side, hi', hji] using hj
          simp [hj', hji]
      simp only [hl, this]
    rw [e1, e2, add_assoc, Finset.sum_add_sum_compl, Real.exp_add, Real.exp_log (pU_pos hψ z),
      Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos ((dr i).pos _), mul_comm]
  simp_rw [fac] at hw
  rw [integral_pU_weight ψ fun i => cont_rpow (dr i).cont (dr i).pos θ] at hw
  -- pass to the normalized operators
  have hcc := cR_pos isDens_e0 t
  have eW : (qf (tens fun i => Wr t (r i)) ψ).re =
      (cR t e0 ^ (-(1 / t))) ^ n * (qf (tens fun i => (fun a b =>
        ∫ g, ((r i g ^ θ : ℝ) : ℂ) * MU g a b ∂haarU : Matrix (ZMod 3) (ZMod 3) ℂ)) ψ).re := by
    have := tens_smul (fun _ : Fin n => ((cR t e0 ^ (-(1 / t)) : ℝ) : ℂ))
      (fun i => (fun a b => ∫ g, ((r i g ^ θ : ℝ) : ℂ) * MU g a b ∂haarU :
          Matrix (ZMod 3) (ZMod 3) ℂ))
    rw [← Complex.re_ofReal_mul, ← qf_smul, Complex.ofReal_pow]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    rfl
  -- the exponent
  have hsum : ∫ z, q z * ∑ i ∈ A, θ * l i z ∂muN n + ∫ z, q z * ∑ i ∈ Aᶜ, θ * l i z ∂muN n =
      θ * ∑ i, ∫ z, q z * l i z ∂muN n := by
    have h1 : ∀ S : Finset (Fin n), ∫ z, q z * ∑ i ∈ S, θ * l i z ∂muN n =
        ∑ i ∈ S, θ * ∫ z, q z * l i z ∂muN n := by
      intro S
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => cont_integrable
        ((hq t).cont.fun_mul ((cl i).const_mul θ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; funext z; ring
    rw [h1, h1, Finset.sum_add_sum_compl, Finset.mul_sum]
  have hent := ent_qU hψ t
  rw [← hqdef] at hent
  set S := ent q univ with hS
  set K := ∫ z, q z * Real.log (pU ψ z) ∂muN n with hK
  set Y := ∑ i, ∫ z, q z * l i z ∂muN n with hY
  have hY' : -Y ≤ n * hPure t + 2 * dU ψ t := by
    have e : -Y = ∑ i, (ent q (insert i (side A i)) - ent q (side A i)) := by
      rw [hY, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← neg_neg (ent q (insert i (side A i)) - ent q (side A i)),
        ← integral_log_condD (hq t) i (side A i)]
    have hG' : _ ≤ 2 * dU ψ t := hG
    rw [e]; linarith
  have hΔS : dU ψ t = S - n * hPure t := rfl
  have hI' : ent q A + ent q Aᶜ - S ≤ dU ψ t := hI
  have hs1 : 1 / 2 ≤ 1 / t := one_div_le_one_div_of_le ht0 ht.2
  have hs2 : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1.1
  have hKe : K = 1 / t * (Real.log (zU ψ t) - S) := by
    rw [hent]; field_simp; ring
  have hfe' : -(-Real.log B) / 2 ≤ 1 / t * (Real.log (zU ψ t) - n * Real.log (cR t e0)) := by
    rw [one_div_mul_eq_div]; exact hfe
  have hexp : 8 * Real.log B ≤ -(1 / t) * Real.log (cR t e0) * n +
      (K + ∫ z, q z * ∑ i ∈ A, θ * l i z ∂muN n + ∫ z, q z * ∑ i ∈ Aᶜ, θ * l i z ∂muN n + S -
        2 * (ent q A + ent q Aᶜ - S)) := by
    rw [add_assoc K, hsum, hKe]
    have a1 : (1 - 1 / t) * -Y ≤ (1 - 1 / t) * (n * hPure t + 2 * dU ψ t) :=
      mul_le_mul_of_nonneg_left hY' (by linarith)
    have a2 : (1 - 1 / t) * dU ψ t ≤ 1 / 2 * dU ψ t :=
      mul_le_mul_of_nonneg_right (by linarith) hΔ0
    rw [hθ]
    have a3 : S = dU ψ t + n * hPure t := by rw [hΔS]; ring
    rw [a3] at hI' ⊢
    linear_combination hfe' + a1 + a2 + 2 * hI' + (5 / 2) * hΔ
  rw [eW]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (pow_nonneg (Real.rpow_nonneg hcc.le _) n))
  have e1 : B ^ 8 = Real.exp (8 * Real.log B) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hB]
  have e2 : (cR t e0 ^ (-(1 / t))) ^ n = Real.exp (-(1 / t) * Real.log (cR t e0) * n) := by
    rw [Real.rpow_def_of_pos hcc, ← Real.exp_nat_mul]
    congr 1; ring
  rw [e1, e2, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp

/-- Quarter damping of a unit tensor has energy at least `B ^ 768` in some directions. -/
theorem exists_unit_quarter_damping {n : ℕ} {ψ : (Fin n → ZMod 3) → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (hB : 0 < (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re) :
    ∃ v : Fin n → ZMod 3 → ℂ, (∀ i, ∑ a, ‖v i a‖ ^ 2 = 1) ∧
      (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re ^ 768 ≤
        (qf (tens fun i => Vm (1 / 4) (v i)) ψ).re := by
  obtain ⟨t, ht, r, hr, h⟩ := exists_cond_damping hψ hB
  have hW : ∀ i, (Wr t (r i)).PosSemidef := fun i => Wr_psd (hr i) t
  choose v hv1 hv2 using fun i => Wr_pow_le (hr i) ht
  refine ⟨v, hv1, ?_⟩
  have h1 := spectral_jensen (tens_posSemidef hW) hψ 96
  rw [tens_pow] at h1
  have h2 := (pow_le_pow_left₀ (pow_nonneg hB.le 8) h 96).trans
    (h1.trans (qf_tens_mono (fun i => (hW i).pow 96) hv2 ψ))
  rwa [← pow_mul] at h2

end BinarySteps.Inverse

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-- For a function bounded by one, energy `β` at damping `1 / 4` in some unit directions gives
decay energy at least `β ^ 3` for the phases of these directions. -/
theorem phase_conversion {n : ℕ} {f : (Fin n → ZMod 3) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {v : Fin n → ZMod 3 → ℂ} (hv : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hV : β * 3 ^ n ≤ (qf (tens fun i => Vm (1 / 4) (v i)) f).re) :
    ∃ u : Fin n → ZMod 3 → ℂ, (∀ i s, ‖u i s‖ = 1) ∧ β ^ 3 ≤ decayEnergy f u := by
  refine ⟨fun i a => unitPh (star (v i a)), fun i a => norm_unitPh _, ?_⟩
  set u : Fin n → ZMod 3 → ℂ := fun i a => unitPh (star (v i a)) with hu
  rw [decayEnergy_eq f fun i a => norm_unitPh _]
  set W := (qf (tens fun i => Vm (1 / 4) (v i)) f).re with hW
  set D := (qf (tens fun i => avgSite (u i)) f).re with hD
  have hD0 : 0 ≤ D := qf_re_nonneg (tens_posSemidef fun i => avgSite_psd _) f
  have hd := fun i => phDist_mem (hv i)
  set P := ∏ i, (1 + 3 / 2 * phDist (v i)) with hP
  set M := ∏ i, (1 - 3 / 4 * phDist (v i)) with hM
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [(hd i).1]
  have hW1 : W ≤ 3 ^ n * M := by
    have h1 : W ≤ ‖qf (tens fun i => Vm (1 / 4) (v i)) f‖ := Complex.re_le_norm _
    refine h1.trans ((norm_qf_tens_le _ hf).trans ?_)
    calc ∏ i, ∑ a, ∑ b, ‖Vm (1 / 4) (v i) a b‖
        ≤ ∏ i, (3 * (1 - 3 / 4 * phDist (v i))) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i _ => Vm_entry_sum (v i)
      _ = 3 ^ n * M := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hW2 : W ≤ P * D := by
    have h1 := qf_tens_mono (fun i => Vm_psd (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (v i))
      (fun i => Vm_le_avgSite (hv i)) f
    refine h1.trans (le_of_eq ?_)
    rw [tens_smul (fun i => ((1 + 3 / 2 * phDist (v i) : ℝ) : ℂ)), qf_smul,
      ← Complex.ofReal_prod, Complex.re_ofReal_mul]
  have hPM : P * M ^ 2 ≤ 1 := by
    rw [hP, hM, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => ?_
    · exact mul_nonneg (by linarith [(hd i).1]) (sq_nonneg _)
    · obtain ⟨h0, h1⟩ := hd i
      nlinarith [mul_nonneg (sq_nonneg (phDist (v i))) (by linarith : 0 ≤ 1 - phDist (v i)),
        sq_nonneg (phDist (v i))]
  set E := (3 ^ n)⁻¹ * W with hE
  have hE0 : β ≤ E := by
    rw [hE, inv_mul_eq_div, le_div_iff₀ h3]; exact hV
  have hEpos : 0 ≤ E := hβ.trans hE0
  have hEM : E ≤ M := by rw [hE, inv_mul_eq_div, div_le_iff₀ h3, mul_comm]; exact hW1
  have hEP : E ≤ P * ((3 ^ n)⁻¹ * D) := by
    rw [hE]
    calc (3 ^ n)⁻¹ * W ≤ (3 ^ n)⁻¹ * (P * D) :=
          mul_le_mul_of_nonneg_left hW2 (inv_nonneg.mpr h3.le)
      _ = _ := by ring
  have hD3 : 0 ≤ (3 ^ n)⁻¹ * D := mul_nonneg (inv_nonneg.mpr h3.le) hD0
  have hcube : E ^ 3 ≤ (3 ^ n)⁻¹ * D := by
    calc E ^ 3 = E * E ^ 2 := by ring
      _ ≤ (P * ((3 ^ n)⁻¹ * D)) * M ^ 2 :=
          mul_le_mul hEP (pow_le_pow_left₀ hEpos hEM 2) (sq_nonneg _) (mul_nonneg hP0 hD3)
      _ = (P * M ^ 2) * ((3 ^ n)⁻¹ * D) := by ring
      _ ≤ 1 * ((3 ^ n)⁻¹ * D) := mul_le_mul_of_nonneg_right hPM hD3
      _ = _ := one_mul _
  rw [_root_.zpow_neg, zpow_natCast]
  exact (pow_le_pow_left₀ hβ hE0 3).trans hcube

end BinarySteps.Inverse

namespace BinarySteps.Multiscale

open Finset BinarySteps BinarySteps.Averaging
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

/-! ## Decay energy and degree projections on finite products -/

section SignEntropyContract

/-- Product of one-site complex phases `∏ i, u i (x i)`. -/
def phaseProd {n : ℕ} (u : Fin n → ZMod 3 → ℂ) (x : Fin n → ZMod 3) : ℂ :=
  ∏ i : Fin n, u i (x i)

/-- Conditional expectation of `f` onto coordinates in `I`. -/
noncomputable def condExp {n : ℕ} (I : Finset (Fin n)) (f : (Fin n → ZMod 3) → ℂ)
    (x : Fin n → ZMod 3) : ℂ :=
  ((3 : ℝ) ^ (-(Iᶜ.card : ℤ)) : ℝ) *
    ∑ y : Fin n → ZMod 3, if (∀ i ∈ I, y i = x i) then f y else 0

/-- Sign-entropy decay energy `D_f(u) = 2^(-n) ∑_I E_x ‖E[f u* | I](x)‖²`. -/
noncomputable def decayEnergy {n : ℕ} (f : (Fin n → ZMod 3) → ℂ)
    (u : Fin n → ZMod 3 → ℂ) : ℝ :=
  ((2 : ℝ) ^ (-(n : ℤ)) : ℝ) *
    ∑ I : Finset (Fin n),
      ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) *
        ∑ x : Fin n → ZMod 3, ‖condExp I (fun y => f y * star (phaseProd u y)) x‖ ^ 2

end SignEntropyContract

/-! ### Uniform probability `L²` space on finite product spaces -/

section ProductL2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]

/-- Uniform probability weight `1 / |∏ i, α i|`. -/
noncomputable def prodCard (α : ι → Type*) [∀ i, Fintype (α i)] : ℝ :=
  ∏ i : ι, (Fintype.card (α i) : ℝ)

lemma prodCard_pos : 0 < prodCard α :=
  Finset.prod_pos fun i _ => by exact_mod_cast Fintype.card_pos (α := α i)

lemma prodCard_eq_card_pi : prodCard α = (Fintype.card (∀ i, α i) : ℝ) := by
  unfold prodCard
  rw [Fintype.card_pi, Nat.cast_prod]

/-- Uniform probability inner product `⟨f, g⟩ = E_x star(f x) * g x`. -/
noncomputable def pInner (f g : (∀ i, α i) → ℂ) : ℂ :=
  ((prodCard α)⁻¹ : ℝ) * ∑ x : ∀ i, α i, star (f x) * g x

/-- Uniform probability squared `L²` norm `‖f‖₂² = E_x ‖f x‖²`. -/
noncomputable def pNormSq (f : (∀ i, α i) → ℂ) : ℝ :=
  (prodCard α)⁻¹ * ∑ x : ∀ i, α i, ‖f x‖ ^ 2

/-- Uniform probability `L²` norm `‖f‖₂ = √(E_x ‖f x‖²)`. -/
noncomputable def pNorm (f : (∀ i, α i) → ℂ) : ℝ :=
  Real.sqrt (pNormSq f)

lemma pNormSq_nonneg (f : (∀ i, α i) → ℂ) : 0 ≤ pNormSq f :=
  mul_nonneg (inv_nonneg.mpr prodCard_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma pNorm_nonneg (f : (∀ i, α i) → ℂ) : 0 ≤ pNorm f :=
  Real.sqrt_nonneg _

lemma pNorm_sq (f : (∀ i, α i) → ℂ) : pNorm f ^ 2 = pNormSq f :=
  Real.sq_sqrt (pNormSq_nonneg f)

lemma pInner_self (f : (∀ i, α i) → ℂ) : pInner f f = (pNormSq f : ℂ) := by
  unfold pInner pNormSq
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma pInner_conj_symm (f g : (∀ i, α i) → ℂ) : star (pInner f g) = pInner g f := by
  unfold pInner
  simp only [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

lemma pInner_add_left (f₁ f₂ g : (∀ i, α i) → ℂ) :
    pInner (f₁ + f₂) g = pInner f₁ g + pInner f₂ g := by
  unfold pInner
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => by simp [add_mul]

lemma pInner_add_right (f g₁ g₂ : (∀ i, α i) → ℂ) :
    pInner f (g₁ + g₂) = pInner f g₁ + pInner f g₂ := by
  unfold pInner
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => by simp [mul_add]

lemma pInner_sub_right (f g₁ g₂ : (∀ i, α i) → ℂ) :
    pInner f (g₁ - g₂) = pInner f g₁ - pInner f g₂ := by
  unfold pInner
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => by simp [mul_sub]

lemma pInner_smul_left (c : ℂ) (f g : (∀ i, α i) → ℂ) :
    pInner (c • f) g = star c * pInner f g := by
  unfold pInner
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  rw [mul_left_comm (star c), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma pInner_smul_right (c : ℂ) (f g : (∀ i, α i) → ℂ) :
    pInner f (c • g) = c * pInner f g := by
  unfold pInner
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma pInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → (∀ i, α i) → ℂ)
    (g : (∀ i, α i) → ℂ) :
    pInner (∑ k ∈ s, f k) g = ∑ k ∈ s, pInner (f k) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [pInner]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, pInner_add_left, ih, Finset.sum_insert ha]

lemma pInner_sum_right {κ : Type*} (s : Finset κ) (f : (∀ i, α i) → ℂ)
    (g : κ → (∀ i, α i) → ℂ) :
    pInner f (∑ k ∈ s, g k) = ∑ k ∈ s, pInner f (g k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pInner]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, pInner_add_right, ih, Finset.sum_insert ha]

lemma pNormSq_add (f g : (∀ i, α i) → ℂ) :
    pNormSq (f + g) = pNormSq f + pNormSq g + 2 * (pInner f g).re := by
  have h : ((pNormSq (f + g) : ℝ) : ℂ) = pInner (f + g) (f + g) := (pInner_self _).symm
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  rw [hre, pInner_add_left, pInner_add_right, pInner_add_right, pInner_self, pInner_self]
  have hsym : (pInner g f).re = (pInner f g).re := by
    rw [← pInner_conj_symm f g, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, Complex.ofReal_re, hsym]
  ring

lemma pNormSq_sub (f g : (∀ i, α i) → ℂ) :
    pNormSq (f - g) = pNormSq f + pNormSq g - 2 * (pInner f g).re := by
  have : f - g = f + (-1 : ℂ) • g := by ext x; simp [sub_eq_add_neg]
  rw [this, pNormSq_add, pInner_smul_right]
  have hneg : pNormSq ((-1 : ℂ) • g) = pNormSq g := by
    unfold pNormSq; congr 1; refine Finset.sum_congr rfl fun x _ => by simp
  rw [hneg]
  simp; ring

lemma pNormSq_smul (c : ℂ) (f : (∀ i, α i) → ℂ) :
    pNormSq (c • f) = ‖c‖ ^ 2 * pNormSq f := by
  unfold pNormSq
  rw [mul_left_comm (‖c‖ ^ 2), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma pNorm_smul (c : ℂ) (f : (∀ i, α i) → ℂ) :
    pNorm (c • f) = ‖c‖ * pNorm f := by
  unfold pNorm
  rw [pNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma pNormSq_add_le_two (f g : (∀ i, α i) → ℂ) :
    pNormSq (f + g) ≤ 2 * pNormSq f + 2 * pNormSq g := by
  have h := pNormSq_nonneg (f - g)
  rw [pNormSq_add]
  rw [pNormSq_sub] at h
  linarith

lemma pNormSq_sub_le_two (f g : (∀ i, α i) → ℂ) :
    pNormSq (f - g) ≤ 2 * pNormSq f + 2 * pNormSq g := by
  have h := pNormSq_nonneg (f + g)
  rw [pNormSq_sub]
  rw [pNormSq_add] at h
  linarith

lemma pInner_norm_sq_le (f g : (∀ i, α i) → ℂ) :
    ‖pInner f g‖ ^ 2 ≤ pNormSq f * pNormSq g := by
  by_cases hg : pNormSq g = 0
  · have hz : ∀ x, g x = 0 := fun x => by
      have hsum : ∑ y : ∀ i, α i, ‖g y‖ ^ 2 = 0 := by
        have := congrArg (fun t => prodCard α * t) hg
        simp only [pNormSq, mul_zero] at this
        rwa [← mul_assoc, mul_inv_cancel₀ prodCard_pos.ne', one_mul] at this
      have hx := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum x
        (Finset.mem_univ x)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g x)])
    simp [pInner, hz, hg]
  · have hgpos : 0 < pNormSq g := lt_of_le_of_ne (pNormSq_nonneg g) (Ne.symm hg)
    set c : ℂ := pInner g f / (pNormSq g : ℂ) with hc
    have hnn := pNormSq_nonneg (f - c • g)
    rw [pNormSq_sub, pNormSq_smul, pInner_smul_right] at hnn
    have hc_re : (c * pInner f g).re = ‖pInner f g‖ ^ 2 / pNormSq g := by
      have hgf : pInner g f = star (pInner f g) := (pInner_conj_symm f g).symm
      rw [hc, hgf, div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      norm_cast
    have hc_norm : ‖c‖ ^ 2 * pNormSq g = ‖pInner f g‖ ^ 2 / pNormSq g := by
      rw [hc, norm_div, ← pInner_conj_symm f g, Complex.star_def, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hgpos.le, div_pow]
      field_simp
    rw [hc_re, hc_norm] at hnn
    have h1 : ‖pInner f g‖ ^ 2 / pNormSq g ≤ pNormSq f := by linarith
    rwa [div_le_iff₀ hgpos] at h1

lemma pInner_norm_le (f g : (∀ i, α i) → ℂ) :
    ‖pInner f g‖ ≤ pNorm f * pNorm g := by
  have h := pInner_norm_sq_le f g
  rw [← pNorm_sq f, ← pNorm_sq g, ← mul_pow] at h
  nlinarith [norm_nonneg (pInner f g), mul_nonneg (pNorm_nonneg f) (pNorm_nonneg g)]

lemma pNorm_add_le (f g : (∀ i, α i) → ℂ) : pNorm (f + g) ≤ pNorm f + pNorm g := by
  have hre : (pInner f g).re ≤ pNorm f * pNorm g :=
    (Complex.re_le_norm _).trans (pInner_norm_le f g)
  have hsq : pNorm (f + g) ^ 2 ≤ (pNorm f + pNorm g) ^ 2 := by
    rw [pNorm_sq, pNormSq_add, add_sq, pNorm_sq, pNorm_sq]; linarith
  nlinarith [pNorm_nonneg (f + g), add_nonneg (pNorm_nonneg f) (pNorm_nonneg g)]

lemma pNorm_sub_le (f g : (∀ i, α i) → ℂ) : pNorm (f - g) ≤ pNorm f + pNorm g := by
  have : f - g = f + (-1 : ℂ) • g := by ext x; simp [sub_eq_add_neg]
  rw [this]
  calc pNorm (f + (-1 : ℂ) • g)
      ≤ pNorm f + pNorm ((-1 : ℂ) • g) := pNorm_add_le _ _
    _ = pNorm f + pNorm g := by rw [pNorm_smul]; simp

lemma pNormSq_sum_orth {κ : Type*} (s : Finset κ) (f : κ → (∀ i, α i) → ℂ)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → pInner (f a) (f b) = 0) :
    pNormSq (∑ k ∈ s, f k) = ∑ k ∈ s, pNormSq (f k) := by
  have h : ((pNormSq (∑ k ∈ s, f k) : ℝ) : ℂ) =
      ∑ k ∈ s, ((pNormSq (f k) : ℝ) : ℂ) := by
    rw [← pInner_self, pInner_sum_left]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [pInner_sum_right, Finset.sum_eq_single a]
    · exact pInner_self (f a)
    · intro b hb hba; exact horth a ha b hb hba.symm
    · intro ha'; exact absurd ha ha'
  exact_mod_cast h

lemma pNormSq_le_one_of_norm_le_one {f : (∀ i, α i) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    pNormSq f ≤ 1 := by
  unfold pNormSq
  calc (prodCard α)⁻¹ * ∑ x : ∀ i, α i, ‖f x‖ ^ 2
      ≤ (prodCard α)⁻¹ * ∑ _x : ∀ i, α i, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => by nlinarith [hf x, norm_nonneg (f x)])
          (inv_nonneg.mpr prodCard_pos.le)
    _ = (prodCard α)⁻¹ * prodCard α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, prodCard_eq_card_pi]
    _ = 1 := inv_mul_cancel₀ prodCard_pos.ne'

lemma pNorm_le_one_of_norm_le_one {f : (∀ i, α i) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    pNorm f ≤ 1 := by
  rw [pNorm, Real.sqrt_le_one]
  exact pNormSq_le_one_of_norm_le_one hf

/-! ### Single-site operators and tensorization -/

/-- Lift a single-site linear operator `T` acting on factor `i` to the product space. -/
def liftSite (i : ι) (T : (α i → ℂ) → (α i → ℂ))
    (f : (∀ j, α j) → ℂ) (x : ∀ j, α j) : ℂ :=
  T (fun s => f (Function.update x i s)) (x i)

/-- Single-site uniform probability inner product. -/
noncomputable def sInner (i : ι) (u v : α i → ℂ) : ℂ :=
  ((Fintype.card (α i) : ℝ)⁻¹ : ℝ) * ∑ s : α i, star (u s) * v s

/-- Single-site uniform probability squared `L²` norm. -/
noncomputable def sNormSq (i : ι) (u : α i → ℂ) : ℝ :=
  (Fintype.card (α i) : ℝ)⁻¹ * ∑ s : α i, ‖u s‖ ^ 2

/-- Single-site unit vector predicate. -/
def IsUnitSite (i : ι) (u : α i → ℂ) : Prop := sNormSq i u = 1

/-- Single-site rank-one projection `[u] v = ⟨u, v⟩ u`. -/
noncomputable def sRankOne (i : ι) (u v : α i → ℂ) : α i → ℂ :=
  sInner i u v • u

/-- Single-site complementary projection `P_u v = v - [u] v`. -/
noncomputable def sComplProj (i : ι) (u v : α i → ℂ) : α i → ℂ :=
  v - sRankOne i u v

/-- Single-site exponential contraction `B_u(t) = [u] + e^t P_u`. -/
noncomputable def sExpProj (i : ι) (t : ℝ) (u v : α i → ℂ) : α i → ℂ :=
  sRankOne i u v + (Real.exp t : ℂ) • sComplProj i u v

lemma sInner_self (i : ι) (u : α i → ℂ) : sInner i u u = (sNormSq i u : ℂ) := by
  unfold sInner sNormSq; push_cast; congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma sInner_conj_symm (i : ι) (u v : α i → ℂ) : star (sInner i u v) = sInner i v u := by
  unfold sInner
  simp only [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ => by ring

lemma sInner_add_right (i : ι) (u v w : α i → ℂ) :
    sInner i u (v + w) = sInner i u v + sInner i u w := by
  unfold sInner; rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun s _ => by simp [mul_add]

lemma sInner_sub_right (i : ι) (u v w : α i → ℂ) :
    sInner i u (v - w) = sInner i u v - sInner i u w := by
  unfold sInner; rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun s _ => by simp [mul_sub]

lemma sInner_smul_right (i : ι) (c : ℂ) (u v : α i → ℂ) :
    sInner i u (c • v) = c * sInner i u v := by
  unfold sInner; simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma sInner_smul_left (i : ι) (c : ℂ) (u v : α i → ℂ) :
    sInner i (c • u) v = star c * sInner i u v := by
  unfold sInner; simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  rw [mul_left_comm (star c), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma sNormSq_nonneg (i : ι) (u : α i → ℂ) : 0 ≤ sNormSq i u :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma sNormSq_add (i : ι) (u v : α i → ℂ) :
    sNormSq i (u + v) = sNormSq i u + sNormSq i v + 2 * (sInner i u v).re := by
  have h := congrArg Complex.re (sInner_self i (u + v)).symm
  simp only [Complex.ofReal_re] at h
  have hadd : sInner i (u + v) (u + v) =
    sInner i u u + sInner i v v + sInner i u v + sInner i v u := by
    unfold sInner
    have : ∀ s, star (u s + v s) * (u s + v s) =
        star (u s) * u s + star (v s) * v s + star (u s) * v s + star (v s) * u s := fun s => by
      simp [star_add]; ring
    simp only [Pi.add_apply, this, Finset.sum_add_distrib, mul_add]
  rw [h, hadd, sInner_self, sInner_self]
  have hsym : (sInner i v u).re = (sInner i u v).re := by
    rw [← sInner_conj_symm i u v, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, Complex.ofReal_re, hsym]; ring

lemma sNormSq_smul (i : ι) (c : ℂ) (u : α i → ℂ) :
    sNormSq i (c • u) = ‖c‖ ^ 2 * sNormSq i u := by
  unfold sNormSq
  rw [mul_left_comm (‖c‖ ^ 2), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma sInner_norm_sq_le (i : ι) (u v : α i → ℂ) :
    ‖sInner i u v‖ ^ 2 ≤ sNormSq i u * sNormSq i v := by
  by_cases hv : sNormSq i v = 0
  · have hz : ∀ s, v s = 0 := fun s => by
      have hc : (0 : ℝ) < Fintype.card (α i) := by exact_mod_cast Fintype.card_pos (α := α i)
      have hsum : ∑ t : α i, ‖v t‖ ^ 2 = 0 := by
        have := congrArg (fun r => (Fintype.card (α i) : ℝ) * r) hv
        simp only [sNormSq, mul_zero] at this
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum s
        (Finset.mem_univ s)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v s)])
    simp [sInner, hz, hv]
  · have hvp : 0 < sNormSq i v := lt_of_le_of_ne (sNormSq_nonneg i v) (Ne.symm hv)
    set c : ℂ := sInner i v u / (sNormSq i v : ℂ) with hc
    have hnn := sNormSq_nonneg i (u + (-c) • v)
    rw [sNormSq_add, sNormSq_smul, norm_neg, sInner_smul_right] at hnn
    have hcre : ((-c) * sInner i u v).re = -(‖sInner i u v‖ ^ 2 / sNormSq i v) := by
      rw [hc, neg_mul, Complex.neg_re, ← sInner_conj_symm i u v, div_mul_eq_mul_div,
        Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [show (((‖sInner i u v‖ ^ 2 : ℝ) : ℂ) / (sNormSq i v : ℂ)) =
        ((‖sInner i u v‖ ^ 2 / sNormSq i v : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hcn : ‖c‖ ^ 2 * sNormSq i v = ‖sInner i u v‖ ^ 2 / sNormSq i v := by
      rw [hc, norm_div, ← sInner_conj_symm i u v, Complex.star_def, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hvp.le, div_pow]
      field_simp
    rw [hcre, hcn] at hnn
    have : ‖sInner i u v‖ ^ 2 / sNormSq i v ≤ sNormSq i u := by linarith
    rwa [div_le_iff₀ hvp] at this

lemma sNormSq_decomp (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (x : α i → ℂ) :
    sNormSq i x = sNormSq i (sRankOne i u x) + sNormSq i (sComplProj i u x) := by
  have horth : sInner i (sRankOne i u x) (sComplProj i u x) = 0 := by
    have h0 : sInner i u (sComplProj i u x) = 0 := by
      unfold sComplProj sRankOne
      rw [sInner_sub_right, sInner_smul_right, sInner_self, hu]; simp
    unfold sRankOne; rw [sInner_smul_left, h0, mul_zero]
  have hx : x = sRankOne i u x + sComplProj i u x := by unfold sComplProj; abel
  conv_lhs => rw [hx]
  rw [sNormSq_add, horth]
  simp

lemma sRankOne_normSq (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (x : α i → ℂ) :
    sNormSq i (sRankOne i u x) = ‖sInner i u x‖ ^ 2 := by
  unfold sRankOne
  rw [sNormSq_smul, hu, mul_one]

lemma sComplProj_idem (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (x : α i → ℂ) :
    sComplProj i u (sComplProj i u x) = sComplProj i u x := by
  have h0 : sInner i u (sComplProj i u x) = 0 := by
    unfold sComplProj sRankOne
    rw [sInner_sub_right, sInner_smul_right, sInner_self, hu]
    simp
  change sComplProj i u x - sInner i u (sComplProj i u x) • u = sComplProj i u x
  rw [h0, zero_smul, sub_zero]

lemma sComplProj_normSq_le (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (x : α i → ℂ) :
    sNormSq i (sComplProj i u x) ≤ sNormSq i x := by
  linarith [sNormSq_decomp i hu x, sNormSq_nonneg i (sRankOne i u x)]

lemma sExpProj_normSq (i : ι) (t : ℝ) {u : α i → ℂ} (hu : IsUnitSite i u) (x : α i → ℂ) :
    sNormSq i (sExpProj i t u x) =
      sNormSq i (sRankOne i u x) + Real.exp (2 * t) * sNormSq i (sComplProj i u x) := by
  have horth : sInner i (sRankOne i u x) ((Real.exp t : ℂ) • sComplProj i u x) = 0 := by
    have h0 : sInner i u (sComplProj i u x) = 0 := by
      unfold sComplProj sRankOne
      rw [sInner_sub_right, sInner_smul_right, sInner_self, hu]; simp
    rw [sInner_smul_right]; unfold sRankOne; rw [sInner_smul_left, h0]; simp
  unfold sExpProj
  rw [sNormSq_add, horth, sNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    ← Real.exp_nat_mul]
  simp [mul_comm]

/-- One-site contraction for two projections.
For unit `u, v` and any vector `x`,
`‖B_u B_v x‖₂² ≤ exp(-(1 - e^(-2))/6 * (1 - |⟨u, v⟩|²)) * ‖x‖₂²`. -/
lemma single_site_two_proj_contract (i : ι) {u v : α i → ℂ}
    (hu : IsUnitSite i u) (hv : IsUnitSite i v) (x : α i → ℂ) :
    sNormSq i (sExpProj i (-1) u (sExpProj i (-1) v x)) ≤
      Real.exp (-(1 - Real.exp (-2)) / 6 * (1 - ‖sInner i u v‖ ^ 2)) * sNormSq i x := by
  set α_e : ℝ := 1 - Real.exp (-2) with hαe
  have hαe_pos : 0 < α_e := by
    have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hstep1 : sNormSq i (sExpProj i (-1) v x) =
      sNormSq i x - α_e * sNormSq i (sComplProj i v x) := by
    have h1 := sExpProj_normSq i (-1) hv x
    have h2 := sNormSq_decomp i hv x
    rw [show 2 * (-1 : ℝ) = -2 by norm_num] at h1
    linarith
  have hstep2 : sNormSq i (sExpProj i (-1) u (sExpProj i (-1) v x)) =
      sNormSq i x - α_e * (sNormSq i (sComplProj i v x) +
        sNormSq i (sComplProj i u (sExpProj i (-1) v x))) := by
    have h1 := sExpProj_normSq i (-1) hu (sExpProj i (-1) v x)
    have h2 := sNormSq_decomp i hu (sExpProj i (-1) v x)
    rw [show 2 * (-1 : ℝ) = -2 by norm_num] at h1
    linarith
  -- Triangle inequality: ‖P_u x‖² ≤ 2 ‖P_u B_v x‖² + 2 ‖P_v x‖²
  have htri : sNormSq i (sComplProj i u x) ≤
      2 * sNormSq i (sComplProj i u (sExpProj i (-1) v x)) +
      2 * sNormSq i (sComplProj i v x) := by
    set c : ℝ := 1 - Real.exp (-1) with hc
    have hc0 : 0 ≤ c := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hc1 : c ≤ 1 := by linarith [Real.exp_pos (-1)]
    have hdiff : x = sExpProj i (-1) v x + (c : ℂ) • sComplProj i v x := by
      unfold sExpProj sComplProj
      ext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hc]
      push_cast; ring
    have hlin : sComplProj i u x =
        sComplProj i u (sExpProj i (-1) v x) + (c : ℂ) • sComplProj i u (sComplProj i v x) := by
      have hPadd : ∀ y z : α i → ℂ, sComplProj i u (y + z) = sComplProj i u y + sComplProj i u z :=
        by
        intro y z; unfold sComplProj sRankOne
        rw [sInner_add_right, add_smul]; abel
      have hPsmul : ∀ (r : ℂ) (y : α i → ℂ), sComplProj i u (r • y) = r • sComplProj i u y := by
        intro r y; unfold sComplProj sRankOne
        rw [sInner_smul_right, mul_smul, smul_sub]
      conv_lhs => rw [hdiff]
      rw [hPadd, hPsmul]
    have hadd2 : ∀ y z : α i → ℂ, sNormSq i (y + z) ≤ 2 * sNormSq i y + 2 * sNormSq i z := by
      intro y z
      have h := sNormSq_nonneg i (y + (-1 : ℂ) • z)
      rw [sNormSq_add, sNormSq_smul, sInner_smul_right] at h
      rw [sNormSq_add]
      simp at h; linarith
    rw [hlin]
    refine (hadd2 _ _).trans ?_
    rw [sNormSq_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    have hcp : c ^ 2 ≤ 1 := by nlinarith
    have hple : sNormSq i (sComplProj i u (sComplProj i v x)) ≤ sNormSq i (sComplProj i v x) :=
      sComplProj_normSq_le i hu _
    nlinarith [sNormSq_nonneg i (sComplProj i u (sComplProj i v x)),
      sNormSq_nonneg i (sComplProj i v x)]
  -- Two-projection bound: ‖P_u x‖² + ‖P_v x‖² ≥ (1 - |⟨u, v⟩|) ‖x‖²
  have htwoproj : (1 - ‖sInner i u v‖) * sNormSq i x ≤
      sNormSq i (sComplProj i u x) + sNormSq i (sComplProj i v x) := by
    have hdu := sNormSq_decomp i hu x
    have hdv := sNormSq_decomp i hv x
    rw [sRankOne_normSq i hu] at hdu
    rw [sRankOne_normSq i hv] at hdv
    set a : ℂ := sInner i u x
    set b : ℂ := sInner i v x
    set w : α i → ℂ := a • u + b • v
    have hin : sInner i x w = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
      change sInner i x (a • u + b • v) = _
      rw [sInner_add_right, sInner_smul_right, sInner_smul_right,
        ← sInner_conj_symm i u x, ← sInner_conj_symm i v x]
      have ha' : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hb' : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change a * star a + b * star b = _
      rw [ha', hb']; push_cast; rfl
    have hwnorm : sNormSq i w ≤ (1 + ‖sInner i u v‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      change sNormSq i (a • u + b • v) ≤ _
      rw [sNormSq_add, sNormSq_smul, sNormSq_smul, hu, hv, mul_one, mul_one,
        sInner_smul_left, sInner_smul_right]
      have hre : (star a * (b * sInner i u v)).re ≤ ‖a‖ * ‖b‖ * ‖sInner i u v‖ := by
        calc (star a * (b * sInner i u v)).re
            ≤ ‖star a * (b * sInner i u v)‖ := Complex.re_le_norm _
          _ = ‖a‖ * ‖b‖ * ‖sInner i u v‖ := by simp only [norm_mul, norm_star]; ring
      have hamgm : 2 * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      nlinarith [norm_nonneg (sInner i u v)]
    have hcs := sInner_norm_sq_le i x w
    rw [hin, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hcs
    have hsum_le : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (1 + ‖sInner i u v‖) * sNormSq i x := by
      by_cases h0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0
      · rw [h0]; exact mul_nonneg (by linarith [norm_nonneg (sInner i u v)]) (sNormSq_nonneg i x)
      · have hpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        have h1 : (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 ≤
            sNormSq i x * ((1 + ‖sInner i u v‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hwnorm (sNormSq_nonneg i x))
        nlinarith
    linarith
  have hoverlap : (1 - ‖sInner i u v‖ ^ 2) / 2 ≤ 1 - ‖sInner i u v‖ := by
    have h1 : ‖sInner i u v‖ ≤ 1 := by
      have := sInner_norm_sq_le i u v
      rw [hu, hv, mul_one] at this
      nlinarith [norm_nonneg (sInner i u v)]
    nlinarith [norm_nonneg (sInner i u v)]
  have hcomb : (1 - ‖sInner i u v‖ ^ 2) / 6 * sNormSq i x ≤
      sNormSq i (sComplProj i v x) + sNormSq i (sComplProj i u (sExpProj i (-1) v x)) := by
    have h1 : sNormSq i (sComplProj i u x) + sNormSq i (sComplProj i v x) ≤
        3 * (sNormSq i (sComplProj i v x) +
          sNormSq i (sComplProj i u (sExpProj i (-1) v x))) := by
      linarith [sNormSq_nonneg i (sComplProj i u (sExpProj i (-1) v x))]
    have h2 : (1 - ‖sInner i u v‖ ^ 2) / 2 * sNormSq i x ≤
        (1 - ‖sInner i u v‖) * sNormSq i x :=
      mul_le_mul_of_nonneg_right hoverlap (sNormSq_nonneg i x)
    linarith
  have hfinal : sNormSq i (sExpProj i (-1) u (sExpProj i (-1) v x)) ≤
      (1 - α_e / 6 * (1 - ‖sInner i u v‖ ^ 2)) * sNormSq i x := by
    nlinarith [hstep2, hcomb, hαe_pos]
  refine hfinal.trans (mul_le_mul_of_nonneg_right ?_ (sNormSq_nonneg i x))
  have := Real.add_one_le_exp (-(α_e / 6 * (1 - ‖sInner i u v‖ ^ 2)))
  simpa [neg_div] using by linarith

/-- Fold a family of single-site operators over a subset `S : Finset ι`. -/
noncomputable def tensorOp (S : Finset ι) (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (f : (∀ j, α j) → ℂ) : (∀ j, α j) → ℂ :=
  S.toList.foldr (fun i g => liftSite i (T i) g) f

lemma foldr_liftSite_contract (L : List ι) (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hT : ∀ i (u : α i → ℂ), sNormSq i (T i u) ≤ c i * sNormSq i u)
    (f : (∀ j, α j) → ℂ) :
    pNormSq (L.foldr (fun i g => liftSite i (T i) g) f) ≤ (L.map c).prod * pNormSq f := by
  induction L with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    set g := rest.foldr (fun i g => liftSite i (T i) g) f
    have hstep : pNormSq (liftSite i (T i) g) ≤ c i * pNormSq g := by
      -- Fiber over coordinates other than `i`
      let e : α i × (∀ j : {j : ι // j ≠ i}, α j.1) ≃ (∀ j, α j) :=
        { toFun := fun ⟨s, y⟩ j => if h : j = i then h ▸ s else y ⟨j, h⟩
          invFun := fun x => (x i, fun j => x j.1)
          left_inv := fun ⟨s, y⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨j, hj⟩; simp [hj]
          right_inv := fun x => by
            funext j; by_cases h : j = i
            · subst h; simp
            · simp [h] }
      have hupd : ∀ (s : α i) (y : ∀ j : {j : ι // j ≠ i}, α j.1) (t : α i),
          Function.update (e (s, y)) i t = e (t, y) := by
        intro s y t; funext j; by_cases h : j = i
        · subst h; simp [e]
        · simp [e, h]
      have hcard : prodCard α =
          (Fintype.card (α i) : ℝ) * ∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ) := by
        unfold prodCard
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (Fintype.card (α j) : ℝ))
          (Finset.mem_univ i)]
        congr 1
        refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
          (fun _ _ => rfl)
      have hsum_eq : ∀ h : (∀ j, α j) → ℂ,
          pNormSq h = (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
            ∑ y : ∀ j : {j : ι // j ≠ i}, α j.1, sNormSq i (fun s => h (e (s, y))) := by
        intro h
        unfold pNormSq sNormSq
        rw [← e.sum_comp, Fintype.sum_prod_type_right, hcard, mul_inv,
          mul_comm ((Fintype.card (α i) : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
      rw [hsum_eq (liftSite i (T i) g), hsum_eq g, mul_left_comm (c i), Finset.mul_sum (a := c i)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
        (inv_nonneg.mpr (Finset.prod_nonneg (s := (Finset.univ : Finset {j : ι // j ≠ i}))
          fun j _ => Nat.cast_nonneg (α := ℝ) (Fintype.card (α j.1))))
      have hslice : (fun s => liftSite i (T i) g (e (s, y))) = T i (fun t => g (e (t, y))) := by
        funext s; unfold liftSite
        have heq : (fun t => g (Function.update (e (s, y)) i t)) = fun t => g (e (t, y)) :=
          funext fun t => by rw [hupd]
        rw [heq]; simp [e]
      rw [hslice]; exact hT i _
    calc pNormSq (liftSite i (T i) g)
        ≤ c i * pNormSq g := hstep
      _ ≤ c i * ((rest.map c).prod * pNormSq f) := mul_le_mul_of_nonneg_left ih (hc0 i)
      _ = c i * (rest.map c).prod * pNormSq f := by ring

/-- Lifting operators on distinct sites commutes. -/
lemma liftSite_comm {i j : ι} (hij : i ≠ j)
    (T : (α i → ℂ) → (α i → ℂ)) (S : (α j → ℂ) → (α j → ℂ))
    (hT : ∀ (c : ℂ) u, T (c • u) = c • T u)
    (hTadd : ∀ u v, T (u + v) = T u + T v)
    (hS : ∀ (c : ℂ) u, S (c • u) = c • S u)
    (hSadd : ∀ u v, S (u + v) = S u + S v)
    (f : (∀ k, α k) → ℂ) :
    liftSite i T (liftSite j S f) = liftSite j S (liftSite i T f) := by
  -- Express any linear operator on `α i → ℂ` via the standard basis `Pi.single`
  have hlin : ∀ {k : ι} (R : (α k → ℂ) → (α k → ℂ)),
      (∀ (c : ℂ) u, R (c • u) = c • R u) → (∀ u v, R (u + v) = R u + R v) →
      ∀ (u : α k → ℂ) (a : α k), R u a = ∑ b : α k, u b * R (Pi.single b 1) a := by
    intro k R hRs hRa u a
    have hsum : ∀ (s : Finset (α k)) (g : α k → α k → ℂ),
        R (∑ b ∈ s, g b) = ∑ b ∈ s, R (g b) := by
      intro s g; induction s using Finset.induction with
      | empty =>
        have h0 : R 0 = 0 := by simpa using hRs 0 0
        simpa using h0
      | @insert x s hx ih => rw [Finset.sum_insert hx, hRa, ih, Finset.sum_insert hx]
    have hu : u = ∑ b : α k, u b • Pi.single b (1 : ℂ) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [hsum]
    simp only [Finset.sum_apply, hRs, Pi.smul_apply, smul_eq_mul]
  funext x
  unfold liftSite
  rw [hlin T hT hTadd, hlin S hS hSadd]
  have h1 : ∀ a : α i,
      S (fun t => f (Function.update (Function.update x i a) j t)) (x j) =
      ∑ b : α j, f (Function.update (Function.update x i a) j b) * S (Pi.single b 1) (x j) :=
    fun a => hlin S hS hSadd _ _
  have h2 : ∀ b : α j,
      T (fun a => f (Function.update (Function.update x j b) i a)) (x i) =
      ∑ a : α i, f (Function.update (Function.update x j b) i a) * T (Pi.single a 1) (x i) :=
    fun b => hlin T hT hTadd _ _
  simp only [Function.update_of_ne hij.symm, Function.update_of_ne hij, h1, h2,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Function.update_comm hij]
  ring

/-! ### Exact orthogonal decomposition `projAt` and degree projection `degProj` -/

/-- A product of single-site unit vectors. -/
def IsUnitProd (U : ∀ i, α i → ℂ) : Prop := ∀ i, IsUnitSite i (U i)

/-- Coordinate-`i` rank-one projection `[U_i]` acting on the product space. -/
noncomputable def siteProj (U : ∀ i, α i → ℂ) (i : ι) :
    ((∀ j, α j) → ℂ) → ((∀ j, α j) → ℂ) :=
  liftSite i (sRankOne i (U i))

/-- Coordinate-`i` complementary projection `P_{U_i} = Id - [U_i]`. -/
noncomputable def siteCompl (U : ∀ i, α i → ℂ) (i : ι) :
    ((∀ j, α j) → ℂ) → ((∀ j, α j) → ℂ) :=
  liftSite i (sComplProj i (U i))

/-- Exact `S`-degree component projection `projAt U S = (∏_{i ∈ S} P_{U_i}) (∏_{i ∉ S} [U_i])`. -/
noncomputable def projAt (U : ∀ i, α i → ℂ) (S : Finset ι)
    (f : (∀ j, α j) → ℂ) : (∀ j, α j) → ℂ :=
  Finset.univ.toList.foldr (fun i g =>
    liftSite i (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) g) f

/-- Spectral projection `P(U, d) = ∑_{|S| ≤ d} projAt U S` onto block/site degree `≤ d`. -/
noncomputable def degProj (U : ∀ i, α i → ℂ) (d : ℕ)
    (f : (∀ j, α j) → ℂ) : (∀ j, α j) → ℂ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d), projAt U S f

/-- Exponential degree operator `exp(t N(U)) = ⊗_i exp(t P_{U_i})`. -/
noncomputable def expDegOp (U : ∀ i, α i → ℂ) (t : ℝ)
    (f : (∀ j, α j) → ℂ) : (∀ j, α j) → ℂ :=
  Finset.univ.toList.foldr (fun i g => liftSite i (sExpProj i t (U i)) g) f

/-- Weighted pairwise distance `D(U, V) = ∑_i (1 - |⟨U_i, V_i⟩|²)`. -/
noncomputable def prodDist (U V : ∀ i, α i → ℂ) : ℝ :=
  ∑ i : ι, (1 - ‖sInner i (U i) (V i)‖ ^ 2)

lemma sRankOne_smul (i : ι) (u : α i → ℂ) (c : ℂ) (v : α i → ℂ) :
    sRankOne i u (c • v) = c • sRankOne i u v := by
  unfold sRankOne; rw [sInner_smul_right, mul_smul]

lemma sRankOne_add (i : ι) (u : α i → ℂ) (v w : α i → ℂ) :
    sRankOne i u (v + w) = sRankOne i u v + sRankOne i u w := by
  unfold sRankOne; rw [sInner_add_right, add_smul]

lemma sComplProj_smul (i : ι) (u : α i → ℂ) (c : ℂ) (v : α i → ℂ) :
    sComplProj i u (c • v) = c • sComplProj i u v := by
  unfold sComplProj; rw [sRankOne_smul, smul_sub]

lemma sComplProj_add (i : ι) (u : α i → ℂ) (v w : α i → ℂ) :
    sComplProj i u (v + w) = sComplProj i u v + sComplProj i u w := by
  unfold sComplProj; rw [sRankOne_add]; abel

lemma sExpProj_smul (i : ι) (t : ℝ) (u : α i → ℂ) (c : ℂ) (v : α i → ℂ) :
    sExpProj i t u (c • v) = c • sExpProj i t u v := by
  unfold sExpProj; rw [sRankOne_smul, sComplProj_smul, smul_add, smul_comm c]

lemma sExpProj_add (i : ι) (t : ℝ) (u : α i → ℂ) (v w : α i → ℂ) :
    sExpProj i t u (v + w) = sExpProj i t u v + sExpProj i t u w := by
  unfold sExpProj; rw [sRankOne_add, sComplProj_add, smul_add]; abel

lemma foldr_liftSite_congr (L : List ι)
    (T₁ T₂ : ι → ((∀ j, α j) → ℂ) → ((∀ j, α j) → ℂ))
    (h : ∀ i ∈ L, T₁ i = T₂ i) (f : (∀ j, α j) → ℂ) :
    L.foldr (fun i g => T₁ i g) f = L.foldr (fun i g => T₂ i g) f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons, h i (List.mem_cons_self),
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

lemma sRankOne_self_adj (i : ι) (u v w : α i → ℂ) :
    sInner i (sRankOne i u v) w = sInner i v (sRankOne i u w) := by
  unfold sRankOne
  rw [sInner_smul_left, sInner_smul_right, ← sInner_conj_symm i u v]
  have hst : star (star (sInner i v u)) = sInner i v u := star_star _
  rw [show star (sInner i u v) = sInner i v u from sInner_conj_symm i u v]
  ring

lemma sComplProj_self_adj (i : ι) (u v w : α i → ℂ) :
    sInner i (sComplProj i u v) w = sInner i v (sComplProj i u w) := by
  unfold sComplProj
  have hsub : sInner i (v - sRankOne i u v) w = sInner i v w - sInner i (sRankOne i u v) w := by
    unfold sInner; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ => by simp [star_sub, sub_mul]
  rw [hsub, sInner_sub_right, sRankOne_self_adj]

lemma sExpProj_self_adj (i : ι) (t : ℝ) (u v w : α i → ℂ) :
    sInner i (sExpProj i t u v) w = sInner i v (sExpProj i t u w) := by
  unfold sExpProj
  have hadd : ∀ a b, sInner i (a + b) w = sInner i a w + sInner i b w := by
    intro a b; unfold sInner; rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ => by simp [star_add, add_mul]
  rw [hadd, sInner_add_right, sRankOne_self_adj, sInner_smul_left, sInner_smul_right,
    sComplProj_self_adj]
  simp only [Complex.star_def, Complex.conj_ofReal]

lemma sRankOne_idem (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (v : α i → ℂ) :
    sRankOne i u (sRankOne i u v) = sRankOne i u v := by
  unfold sRankOne; rw [sInner_smul_right, sInner_self, hu]; simp

lemma sRankOne_compl (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (v : α i → ℂ) :
    sRankOne i u (sComplProj i u v) = 0 := by
  have h0 : sInner i u (sComplProj i u v) = 0 := by
    unfold sComplProj sRankOne
    rw [sInner_sub_right, sInner_smul_right, sInner_self, hu]; simp
  unfold sRankOne; rw [h0, zero_smul]

lemma sComplProj_rankOne (i : ι) {u : α i → ℂ} (hu : IsUnitSite i u) (v : α i → ℂ) :
    sComplProj i u (sRankOne i u v) = 0 := by
  unfold sComplProj; rw [sRankOne_idem i hu, sub_self]

/-- Helper: lift a self-adjoint single-site operator to a self-adjoint operator on the product. -/
lemma liftSite_self_adj (i : ι) (T : (α i → ℂ) → (α i → ℂ))
    (hT : ∀ u v, sInner i (T u) v = sInner i u (T v))
    (f g : (∀ j, α j) → ℂ) :
    pInner (liftSite i T f) g = pInner f (liftSite i T g) := by
  let e : α i × (∀ j : {j : ι // j ≠ i}, α j.1) ≃ (∀ j, α j) :=
    { toFun := fun ⟨s, y⟩ j => if h : j = i then h ▸ s else y ⟨j, h⟩
      invFun := fun x => (x i, fun j => x j.1)
      left_inv := fun ⟨s, y⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj]
      right_inv := fun x => by
        funext j; by_cases h : j = i
        · subst h; simp
        · simp [h] }
  have hupd : ∀ (s : α i) (y : ∀ j : {j : ι // j ≠ i}, α j.1) (t : α i),
      Function.update (e (s, y)) i t = e (t, y) := by
    intro s y t; funext j; by_cases h : j = i
    · subst h; simp [e]
    · simp [e, h]
  have hcard : prodCard α =
      (Fintype.card (α i) : ℝ) * ∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ) := by
    unfold prodCard
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (Fintype.card (α j) : ℝ))
      (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
      (fun _ _ => rfl)
  have hfib : ∀ h₁ h₂ : (∀ j, α j) → ℂ,
      pInner h₁ h₂ = ((∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ : ℝ) *
        ∑ y : ∀ j : {j : ι // j ≠ i}, α j.1,
          sInner i (fun s => h₁ (e (s, y))) (fun s => h₂ (e (s, y))) := by
    intro h₁ h₂
    unfold pInner sInner
    rw [← e.sum_comp, Fintype.sum_prod_type_right, hcard, mul_inv,
      mul_comm ((Fintype.card (α i) : ℝ)⁻¹)]
    push_cast
    rw [mul_assoc, Finset.mul_sum]
  rw [hfib, hfib]
  congr 1; refine Finset.sum_congr rfl fun y _ => ?_
  have hl : (fun s => liftSite i T f (e (s, y))) = T (fun t => f (e (t, y))) := by
    funext s; unfold liftSite
    have heq : (fun t => f (Function.update (e (s, y)) i t)) = fun t => f (e (t, y)) :=
      funext fun t => by rw [hupd]
    rw [heq]; simp [e]
  have hr : (fun s => liftSite i T g (e (s, y))) = T (fun t => g (e (t, y))) := by
    funext s; unfold liftSite
    have heq : (fun t => g (Function.update (e (s, y)) i t)) = fun t => g (e (t, y)) :=
      funext fun t => by rw [hupd]
    rw [heq]; simp [e]
  rw [hl, hr, hT]

lemma liftSite_comp (i : ι) (T₁ T₂ : (α i → ℂ) → (α i → ℂ)) (f : (∀ j, α j) → ℂ) :
    liftSite i T₁ (liftSite i T₂ f) = liftSite i (fun u => T₁ (T₂ u)) f := by
  funext x
  unfold liftSite
  have heq : (fun s => T₂ (fun t => f (Function.update (Function.update x i s) i t))
      (Function.update x i s i)) = T₂ (fun t => f (Function.update x i t)) := by
    funext s; simp [Function.update_idem]
  rw [heq]

lemma foldr_liftSite_compose (L : List ι) (hnd : L.Nodup)
    (T₁ T₂ : ∀ i, (α i → ℂ) → (α i → ℂ))
    (h1s : ∀ i (c : ℂ) u, T₁ i (c • u) = c • T₁ i u) (h1a : ∀ i u v, T₁ i (u + v) = T₁ i u + T₁ i v)
    (h2s : ∀ i (c : ℂ) u, T₂ i (c • u) = c • T₂ i u) (h2a : ∀ i u v, T₂ i (u + v) = T₂ i u + T₂ i v)
    (f : (∀ j, α j) → ℂ) :
    L.foldr (fun i g => liftSite i (T₁ i) g) (L.foldr (fun i g => liftSite i (T₂ i) g) f) =
    L.foldr (fun i g => liftSite i (fun u => T₁ i (T₂ i u)) g) f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    have hpull : ∀ (M : List ι) (hi : i ∉ M) (g : (∀ j, α j) → ℂ),
        M.foldr (fun j h => liftSite j (T₁ j) h) (liftSite i (T₂ i) g) =
        liftSite i (T₂ i) (M.foldr (fun j h => liftSite j (T₁ j) h) g) := by
      intro M hi g; induction M with
      | nil => rfl
      | cons j M ih' =>
        simp only [List.mem_cons, not_or] at hi
        simp only [List.foldr_cons]
        rw [ih' hi.2, liftSite_comm (Ne.symm hi.1) (T₁ j) (T₂ i) (h1s j) (h1a j) (h2s i) (h2a i)]
    rw [hpull L hnd.1, liftSite_comp, ih hnd.2]

lemma foldr_liftSite_sum (L : List ι) (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (hTs : ∀ i (c : ℂ) u, T i (c • u) = c • T i u) (hTa : ∀ i u v, T i (u + v) = T i u + T i v)
    {κ : Type*} (s : Finset κ) (g : κ → (∀ j, α j) → ℂ) :
    L.foldr (fun i h => liftSite i (T i) h) (∑ k ∈ s, g k) =
    ∑ k ∈ s, L.foldr (fun i h => liftSite i (T i) h) (g k) := by
  classical
  have hzero : ∀ i, T i 0 = 0 := fun i => by simpa using hTs i 0 0
  have hls : ∀ i (u v : (∀ j, α j) → ℂ),
      liftSite i (T i) (u + v) = liftSite i (T i) u + liftSite i (T i) v := by
    intro i u v; funext x; unfold liftSite
    exact congrFun (hTa i (fun s => u (Function.update x i s))
      (fun s => v (Function.update x i s))) (x i)
  have hlz : ∀ i, liftSite i (T i) 0 = 0 := by
    intro i; funext x; unfold liftSite; exact congrFun (hzero i) (x i)
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction L with
    | nil => rfl
    | cons i L ih => simp only [List.foldr_cons, ih, hlz]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hadd_fold : ∀ (M : List ι) (u v : (∀ j, α j) → ℂ),
        M.foldr (fun i h => liftSite i (T i) h) (u + v) =
        M.foldr (fun i h => liftSite i (T i) h) u + M.foldr (fun i h => liftSite i (T i) h) v := by
      intro M u v; induction M with
      | nil => rfl
      | cons i M ihM => simp only [List.foldr_cons, ihM, hls]
    exact hadd_fold L (g a) (∑ x ∈ s, g x)

lemma foldr_liftSite_smul (L : List ι) (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (hTs : ∀ i (c : ℂ) u, T i (c • u) = c • T i u) (c : ℂ) (f : (∀ j, α j) → ℂ) :
    L.foldr (fun i h => liftSite i (T i) h) (c • f) =
    c • L.foldr (fun i h => liftSite i (T i) h) f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons, ih]
    funext x; unfold liftSite
    exact congrFun (hTs i c _) (x i)

lemma foldr_liftSite_self_adj (L : List ι) (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (hT : ∀ i u v, sInner i (T i u) v = sInner i u (T i v))
    (f g : (∀ j, α j) → ℂ) :
    pInner (L.foldr (fun i h => liftSite i (T i) h) f) g =
    pInner f (L.reverse.foldr (fun i h => liftSite i (T i) h) g) := by
  induction L generalizing g with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.foldr_append, List.foldr_nil]
    rw [liftSite_self_adj i (T i) (hT i), ih]

lemma foldr_liftSite_self_adj_nodup (L : List ι) (hnd : L.Nodup)
    (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (hTs : ∀ i (c : ℂ) u, T i (c • u) = c • T i u) (hTa : ∀ i u v, T i (u + v) = T i u + T i v)
    (hT : ∀ i u v, sInner i (T i u) v = sInner i u (T i v))
    (f g : (∀ j, α j) → ℂ) :
    pInner (L.foldr (fun i h => liftSite i (T i) h) f) g =
    pInner f (L.foldr (fun i h => liftSite i (T i) h) g) := by
  have hrev : ∀ (M : List ι), M.Nodup → ∀ h : (∀ j, α j) → ℂ,
      M.reverse.foldr (fun i k => liftSite i (T i) k) h =
      M.foldr (fun i k => liftSite i (T i) k) h := by
    intro M hndM h; induction M generalizing h with
    | nil => rfl
    | cons i M ih =>
      simp only [List.nodup_cons] at hndM
      simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
      rw [ih hndM.2]
      have hpush : ∀ (N : List ι), i ∉ N → ∀ k,
          N.foldr (fun j r => liftSite j (T j) r) (liftSite i (T i) k) =
          liftSite i (T i) (N.foldr (fun j r => liftSite j (T j) r) k) := by
        intro N hiN k; induction N with
        | nil => rfl
        | cons j N ihN =>
          simp only [List.mem_cons, not_or] at hiN
          simp only [List.foldr_cons]
          rw [ihN hiN.2, liftSite_comm (Ne.symm hiN.1) (T j) (T i) (hTs j) (hTa j) (hTs i) (hTa i)]
      exact hpush M hndM.1 h
  rw [foldr_liftSite_self_adj L T hT, hrev L hnd]

lemma foldr_liftSite_zero (L : List ι) (T : ∀ i, (α i → ℂ) → (α i → ℂ))
    (i₀ : ι) (hi₀ : i₀ ∈ L) (h0 : ∀ u, T i₀ u = 0) (f : (∀ j, α j) → ℂ)
    (hTz : ∀ i, T i 0 = 0) :
    L.foldr (fun i h => liftSite i (T i) h) f = 0 := by
  induction L with
  | nil => cases hi₀
  | cons i L ih =>
    simp only [List.mem_cons] at hi₀
    simp only [List.foldr_cons]
    rcases hi₀ with rfl | hmem
    · funext x; unfold liftSite; exact congrFun (h0 _) (x i₀)
    · rw [ih hmem]; funext x; unfold liftSite; exact congrFun (hTz i) (x i)

lemma foldr_liftSite_split_add_nodup (L : List ι) (hnd : L.Nodup)
    (A B : ∀ i, (α i → ℂ) → (α i → ℂ))
    (hAs : ∀ i (c : ℂ) u, A i (c • u) = c • A i u) (hAa : ∀ i u v, A i (u + v) = A i u + A i v)
    (hBs : ∀ i (c : ℂ) u, B i (c • u) = c • B i u) (hBa : ∀ i u v, B i (u + v) = B i u + B i v)
    (f : (∀ j, α j) → ℂ) :
    L.foldr (fun i h => liftSite i (fun u => A i u + B i u) h) f =
    ∑ S ∈ L.toFinset.powerset,
      L.foldr (fun i h => liftSite i (if i ∈ S then A i else B i) h) f := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.foldr_cons, List.toFinset_cons]
    have hnot : i ∉ L.toFinset := by simpa using hnd.1
    rw [ih hnd.2, Finset.powerset_insert L.toFinset i, Finset.sum_union]
    · have hadd : ∀ g : (∀ j, α j) → ℂ,
          liftSite i (fun u => A i u + B i u) g = liftSite i (A i) g + liftSite i (B i) g :=
        fun g => rfl
      rw [hadd]
      have hlin : ∀ (R : (α i → ℂ) → (α i → ℂ)),
          (∀ (c : ℂ) u, R (c • u) = c • R u) → (∀ u v, R (u + v) = R u + R v) →
          ∀ (s : Finset (Finset ι)) (g : Finset ι → (∀ j, α j) → ℂ),
            liftSite i R (∑ S ∈ s, g S) = ∑ S ∈ s, liftSite i R (g S) := by
        intro R hRs hRa s g
        have := foldr_liftSite_sum [i]
          (fun j => if h : j = i then fun u => by
            have heq : α j = α i := congrArg α h
            exact cast (congrArg (fun T =>
              T → ℂ) heq.symm) (R (cast (congrArg (fun T => T → ℂ) heq) u))
          else id)
          (fun j c u => by dsimp only; split_ifs with h <;> [subst h; rfl]; exact hRs c u)
          (fun j u v => by dsimp only; split_ifs with h <;> [subst h; rfl]; exact hRa u v)
          s g
        simpa using this
      rw [hlin (A i) (hAs i) (hAa i), hlin (B i) (hBs i) (hBa i), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hiS : i ∉ S := fun h => hnot (Finset.mem_powerset.mp hS h)
        simp only [hiS, ↓reduceIte]
      · rw [Finset.sum_image (by
          intro S₁ hS₁ S₂ hS₂ heq
          have h1 : i ∉ S₁ := fun h => hnot (Finset.mem_powerset.mp hS₁ h)
          have h2 : i ∉ S₂ := fun h => hnot (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T => T.erase i) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
        refine Finset.sum_congr rfl fun S hS => ?_
        simp only [Finset.mem_insert_self, ↓reduceIte]
        congr 1
        refine foldr_liftSite_congr L _ _ (fun j hj => ?_) f
        have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
        simp [hji]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS2
      exact hnot (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self i T))

/-- Completeness: `∑_S projAt U S f = f`. -/
lemma sum_projAt_eq (U : ∀ i, α i → ℂ) (f : (∀ j, α j) → ℂ) :
    ∑ S : Finset ι, projAt U S f = f := by
  have h := foldr_liftSite_split_add_nodup Finset.univ.toList (Finset.nodup_toList _)
    (fun i => sComplProj i (U i)) (fun i => sRankOne i (U i))
    (fun i => sComplProj_smul i (U i)) (fun i => sComplProj_add i (U i))
    (fun i => sRankOne_smul i (U i)) (fun i => sRankOne_add i (U i)) f
  have hpow : Finset.univ.toList.toFinset.powerset = (Finset.univ : Finset (Finset ι)) := by
    ext S; simp
  rw [hpow] at h
  unfold projAt
  rw [← h]
  have hid : ∀ i (u : α i → ℂ), sComplProj i (U i) u + sRankOne i (U i) u = u := fun i u => by
    unfold sComplProj; abel
  simp_rw [hid]
  induction (Finset.univ.toList : List ι) with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons, ih]
    funext x; simp [liftSite]

/-- Self-adjointness of `projAt U S`. -/
lemma projAt_self_adj (U : ∀ i, α i → ℂ) (S : Finset ι) (f g : (∀ j, α j) → ℂ) :
    pInner (projAt U S f) g = pInner f (projAt U S g) := by
  unfold projAt
  refine foldr_liftSite_self_adj_nodup Finset.univ.toList (Finset.nodup_toList _) _
    (fun i c u => by split_ifs <;> [exact sComplProj_smul i _ c u; exact sRankOne_smul i _ c u])
    (fun i u v => by split_ifs <;> [exact sComplProj_add i _ u v; exact sRankOne_add i _ u v])
    (fun i u v => by
      split_ifs <;> [exact sComplProj_self_adj i _ u v; exact sRankOne_self_adj i _ u v])
    f g

/-- Orthogonality and idempotence of `projAt U S`. -/
lemma projAt_comp {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (S T : Finset ι)
    (f : (∀ j, α j) → ℂ) :
    projAt U S (projAt U T f) = if S = T then projAt U S f else 0 := by
  unfold projAt
  rw [foldr_liftSite_compose Finset.univ.toList (Finset.nodup_toList _) _ _
    (fun i c u => by split_ifs <;> [exact sComplProj_smul i _ c u; exact sRankOne_smul i _ c u])
    (fun i u v => by split_ifs <;> [exact sComplProj_add i _ u v; exact sRankOne_add i _ u v])
    (fun i c u => by split_ifs <;> [exact sComplProj_smul i _ c u; exact sRankOne_smul i _ c u])
    (fun i u v => by split_ifs <;> [exact sComplProj_add i _ u v; exact sRankOne_add i _ u v])]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine foldr_liftSite_congr Finset.univ.toList _ _ (fun i _ => ?_) f
    funext g x; unfold liftSite
    dsimp only
    split_ifs
    · rw [sComplProj_idem i (hU i)]
    · rw [sRankOne_idem i (hU i)]
  · simp only [hST, ↓reduceIte]
    have hdiff : ∃ i : ι, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h; push Not at h
      exact hST (Finset.ext fun i => ⟨(h i).1, fun hi => by_contra fun hn => (h i).2 hn hi⟩)
    obtain ⟨i₀, hi₀⟩ := hdiff
    refine foldr_liftSite_zero Finset.univ.toList _ i₀ (Finset.mem_toList.mpr (Finset.mem_univ i₀))
      (fun u => ?_) f (fun i => by
        split_ifs <;> simp [sComplProj, sRankOne, sInner])
    rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceIte]; exact sComplProj_rankOne i₀ (hU i₀) u
    · simp only [h1, h2, ↓reduceIte]; exact sRankOne_compl i₀ (hU i₀) u

/-- Pairwise orthogonality of distinct `projAt` components. -/
lemma projAt_orth {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) {S T : Finset ι} (hST : S ≠ T)
    (f g : (∀ j, α j) → ℂ) :
    pInner (projAt U S f) (projAt U T g) = 0 := by
  rw [projAt_self_adj, projAt_comp hU, ite_eq_right hST]
  simp [pInner]

/-- Parseval identity for `projAt`: `‖f‖₂² = ∑_S ‖projAt U S f‖₂²`. -/
lemma pNormSq_eq_sum_projAt {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (f : (∀ j, α j) → ℂ) :
    pNormSq f = ∑ S : Finset ι, pNormSq (projAt U S f) := by
  conv_lhs => rw [← sum_projAt_eq U f]
  exact pNormSq_sum_orth Finset.univ (fun S => projAt U S f) fun S _ T _ hST =>
    projAt_orth hU hST f f

/-- Squared `L²` norm of `degProj U d f`. -/
lemma pNormSq_degProj {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (d : ℕ) (f : (∀ j, α j) → ℂ) :
    pNormSq (degProj U d f) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d), pNormSq (projAt U S f) :=
  pNormSq_sum_orth _ (fun S => projAt U S f) fun _S _ _T _ hST => projAt_orth hU hST f f

/-- `degProj U d` is self-adjoint. -/
lemma degProj_self_adj (U : ∀ i, α i → ℂ) (d : ℕ) (f g : (∀ j, α j) → ℂ) :
    pInner (degProj U d f) g = pInner f (degProj U d g) := by
  unfold degProj
  rw [pInner_sum_left, pInner_sum_right]
  exact Finset.sum_congr rfl fun S _ => projAt_self_adj U S f g

/-- `degProj U d` is a contraction. -/
lemma pNormSq_degProj_le {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (d : ℕ) (f : (∀ j, α j) → ℂ) :
    pNormSq (degProj U d f) ≤ pNormSq f := by
  rw [pNormSq_degProj hU, pNormSq_eq_sum_projAt hU f]
  exact Finset.sum_le_univ_sum_of_nonneg fun S => pNormSq_nonneg _

lemma pNorm_degProj_le {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (d : ℕ) (f : (∀ j, α j) → ℂ) :
    pNorm (degProj U d f) ≤ pNorm f :=
  Real.sqrt_le_sqrt (pNormSq_degProj_le hU d f)

/-- `degProj U d` is idempotent. -/
lemma degProj_idem {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (d : ℕ) (f : (∀ j, α j) → ℂ) :
    degProj U d (degProj U d f) = degProj U d f := by
  unfold degProj
  refine Finset.sum_congr rfl fun S hS => ?_
  have hsum : projAt U S (∑ T ∈ Finset.univ.filter (fun T : Finset ι => T.card ≤ d),
      projAt U T f) =
    ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T.card ≤ d),
      projAt U S (projAt U T f) :=
    foldr_liftSite_sum Finset.univ.toList _
      (fun i c u => by split_ifs <;> [exact sComplProj_smul i _ c u; exact sRankOne_smul i _ c u])
      (fun i u v => by split_ifs <;> [exact sComplProj_add i _ u v; exact sRankOne_add i _ u v])
      _ _
  rw [hsum]
  rw [Finset.sum_eq_single S]
  · rw [projAt_comp hU, ite_eq_left rfl]
  · intro T _ hTS; rw [projAt_comp hU, ite_eq_right hTS.symm]
  · intro h; exact absurd hS h

/-- `degProj U d (f) = f - ∑_{|S| > d} projAt U S f`. -/
lemma sub_degProj_eq (U : ∀ i, α i → ℂ) (d : ℕ) (f : (∀ j, α j) → ℂ) :
    f - degProj U d f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => d < S.card), projAt U S f := by
  have h1 : f = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d), projAt U S f +
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => d < S.card), projAt U S f := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset ι => S.card ≤ d) (fun S => projAt U S f)).symm
    rw [sum_projAt_eq U f] at hsplit
    have hgt : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ d), projAt U S f =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι => d < S.card), projAt U S f := by
      congr 1; ext S; simp [not_le]
    rw [hgt] at hsplit; exact hsplit
  rw [show degProj U d f = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d),
    projAt U S f from rfl, sub_eq_iff_eq_add, add_comm]
  exact h1

lemma pNormSq_sub_degProj {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (d : ℕ) (f : (∀ j, α j) → ℂ) :
    pNormSq (f - degProj U d f) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => d < S.card), pNormSq (projAt U S f) := by
  rw [sub_degProj_eq]
  exact pNormSq_sum_orth _ (fun S => projAt U S f) fun S _ T _ hST => projAt_orth hU hST f f

/-- Action of `expDegOp U t` on each `projAt U S` component: multiplies by `exp(t * |S|)`. -/
lemma expDegOp_projAt {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (t : ℝ) (S : Finset ι)
    (f : (∀ j, α j) → ℂ) :
    expDegOp U t (projAt U S f) = (Real.exp (t * (S.card : ℝ)) : ℂ) • projAt U S f := by
  unfold expDegOp projAt
  rw [foldr_liftSite_compose Finset.univ.toList (Finset.nodup_toList _) _ _
    (fun i => sExpProj_smul i t (U i)) (fun i => sExpProj_add i t (U i))
    (fun i c u => by split_ifs <;> [exact sComplProj_smul i _ c u; exact sRankOne_smul i _ c u])
    (fun i u v => by split_ifs <;> [exact sComplProj_add i _ u v; exact sRankOne_add i _ u v])]
  have heq : ∀ i u, sExpProj i t (U i)
      (if i ∈ S then sComplProj i (U i) u else sRankOne i (U i) u) =
      (if i ∈ S then (Real.exp t : ℂ) else 1) •
        (if i ∈ S then sComplProj i (U i) u else sRankOne i (U i) u) := by
    intro i u; split_ifs
    · unfold sExpProj
      rw [sRankOne_compl i (hU i), sComplProj_idem i (hU i), zero_add]
    · unfold sExpProj
      rw [sRankOne_idem i (hU i), sComplProj_rankOne i (hU i), smul_zero, add_zero, one_smul]
  have hpull : ∀ (L : List ι) (g : (∀ j, α j) → ℂ),
      L.foldr (fun i h => liftSite i (fun u =>
        sExpProj i t (U i) ((if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) u)) h) g =
      (L.map fun i => if i ∈ S then (Real.exp t : ℂ) else 1).prod •
        L.foldr (fun i h =>
          liftSite i (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) h) g := by
    intro L g; induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih]
      funext x; unfold liftSite
      set v :=
        L.foldr (fun i h => liftSite i (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) h) g
      set α_p : ℂ := (L.map fun i => if i ∈ S then (Real.exp t : ℂ) else 1).prod
      have heq' := heq i (fun s => (α_p • v) (Function.update x i s))
      have hite : ∀ w : α i → ℂ,
          (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) w =
          if i ∈ S then sComplProj i (U i) w else sRankOne i (U i) w := fun w => by
            split_ifs <;> rfl
      change sExpProj i t (U i)
        ((if i ∈ S then sComplProj i (U i) else sRankOne i (U i))
          (fun s => (α_p • v) (Function.update x i s))) (x i) = _
      rw [hite, heq', Pi.smul_apply, smul_eq_mul]
      have hsm' : ∀ (c : ℂ) (w : α i → ℂ),
          (if i ∈ S then sComplProj i (U i) (c • w) else sRankOne i (U i) (c • w)) =
          c • (if i ∈ S then sComplProj i (U i) w else sRankOne i (U i) w) := by
        intro c w; split_ifs <;> [exact sComplProj_smul i _ c w; exact sRankOne_smul i _ c w]
      have hfn : (fun s => (α_p • v) (Function.update x i s)) =
          α_p • (fun s => v (Function.update x i s)) := rfl
      rw [hfn, hsm', Pi.smul_apply, smul_eq_mul]
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; change _ = _; rw [mul_assoc]; rfl
      · simp only [hiS, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; change _ = _; rw [mul_assoc]; rfl
  rw [hpull]
  congr 1
  have hprod_eq : (Finset.univ.toList.map fun i => if i ∈ S then (Real.exp t : ℂ) else 1).prod =
      ∏ i : ι, if i ∈ S then (Real.exp t : ℂ) else 1 := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList]; rfl
  rw [hprod_eq]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
    show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp, Finset.prod_const]
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm]

/-- `expDegOp U (-t)` inverts `expDegOp U t`. -/
lemma expDegOp_neg_comp {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) (t : ℝ) (f : (∀ j, α j) → ℂ) :
    expDegOp U t (expDegOp U (-t) f) = f := by
  unfold expDegOp
  rw [foldr_liftSite_compose Finset.univ.toList (Finset.nodup_toList _) _ _
    (fun i => sExpProj_smul i t (U i)) (fun i => sExpProj_add i t (U i))
    (fun i => sExpProj_smul i (-t) (U i)) (fun i => sExpProj_add i (-t) (U i))]
  have hid : ∀ i u, sExpProj i t (U i) (sExpProj i (-t) (U i) u) = u := by
    intro i u; unfold sExpProj
    rw [sRankOne_add, sRankOne_smul, sRankOne_idem i (hU i), sRankOne_compl i (hU i),
      smul_zero, add_zero, sComplProj_add, sComplProj_smul, sComplProj_rankOne i (hU i),
      sComplProj_idem i (hU i), zero_add, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
    unfold sComplProj; abel
  simp_rw [hid]
  induction (Finset.univ.toList : List ι) with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, ih]; funext x; simp [liftSite]

/-- `pNormSq (expDegOp U t (degProj U d f)) ≤ exp(2 t d) * pNormSq f` for `t ≥ 0`. -/
lemma pNormSq_expDegOp_degProj {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) {t : ℝ} (ht : 0 ≤ t)
    (d : ℕ) (f : (∀ j, α j) → ℂ) :
    pNormSq (expDegOp U t (degProj U d f)) ≤ Real.exp (2 * t * (d : ℝ)) * pNormSq f := by
  unfold degProj expDegOp
  rw [foldr_liftSite_sum Finset.univ.toList _ (fun i => sExpProj_smul i t (U i))
    (fun i => sExpProj_add i t (U i))]
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d),
      Finset.univ.toList.foldr (fun i g => liftSite i (sExpProj i t (U i)) g) (projAt U S f) =
      (Real.exp (t * (S.card : ℝ)) : ℂ) • projAt U S f := fun S _ => expDegOp_projAt hU t S f
  rw [Finset.sum_congr rfl hterm]
  rw [pNormSq_sum_orth _ _ fun S _ T _ hST => by
    rw [pInner_smul_left, pInner_smul_right, projAt_orth hU hST]; simp]
  rw [pNormSq_eq_sum_projAt hU f]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d),
        pNormSq ((Real.exp (t * (S.card : ℝ)) : ℂ) • projAt U S f)
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d),
          Real.exp (2 * t * (d : ℝ)) * pNormSq (projAt U S f) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [pNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pNormSq_nonneg _)
        have hc : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
        push_cast; nlinarith
    _ ≤ Real.exp (2 * t * (d : ℝ)) * ∑ S : Finset ι, pNormSq (projAt U S f) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ => pNormSq_nonneg _) (Real.exp_pos _).le

/-- `degProj U d (expDegOp U t f)` also satisfies the `exp(2 t d)` bound for `t ≥ 0`. -/
lemma pNormSq_degProj_expDegOp {U : ∀ i, α i → ℂ} (hU : IsUnitProd U) {t : ℝ} (ht : 0 ≤ t)
    (d : ℕ) (f : (∀ j, α j) → ℂ) :
    pNormSq (degProj U d (expDegOp U t f)) ≤ Real.exp (2 * t * (d : ℝ)) * pNormSq f := by
  have heq : degProj U d (expDegOp U t f) = expDegOp U t (degProj U d f) := by
    have hsum := foldr_liftSite_sum Finset.univ.toList (fun i => sExpProj i t (U i))
      (fun i => sExpProj_smul i t (U i)) (fun i => sExpProj_add i t (U i))
      Finset.univ (fun S => projAt U S f)
    have hL : degProj U d (expDegOp U t f) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d),
          (Real.exp (t * (S.card : ℝ)) : ℂ) • projAt U S f := by
      unfold degProj
      refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
      have hfl : ∀ i (u v : α i → ℂ),
          (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) (u + v) =
          (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) u +
          (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) v := by
        intro i u v; split_ifs <;> [exact sComplProj_add i _ u v; exact sRankOne_add i _ u v]
      have hfs : ∀ i (c : ℂ) (u : α i → ℂ),
          (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) (c • u) =
          c • (if i ∈ S then sComplProj i (U i) else sRankOne i (U i)) u := by
        intro i c u; split_ifs <;> [exact sComplProj_smul i _ c u; exact sRankOne_smul i _ c u]
      have h1 : expDegOp U t f =
        ∑ T : Finset ι, (Real.exp (t * (T.card : ℝ)) : ℂ) • projAt U T f := by
        conv_lhs => rw [← sum_projAt_eq U f]
        unfold expDegOp
        rw [hsum]
        exact Finset.sum_congr rfl fun T _ => expDegOp_projAt hU t T f
      rw [h1]
      unfold projAt
      rw [foldr_liftSite_sum Finset.univ.toList _ hfs hfl]
      rw [Finset.sum_eq_single S]
      · rw [foldr_liftSite_smul Finset.univ.toList _ hfs]
        congr 1; exact (projAt_comp hU S S f).trans (ite_eq_left rfl)
      · intro T _ hTS
        rw [foldr_liftSite_smul Finset.univ.toList _ hfs]
        change _ • projAt U S (projAt U T f) = 0
        rw [projAt_comp hU, ite_eq_right hTS.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ S) h
    have hR : expDegOp U t (degProj U d f) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ d),
          (Real.exp (t * (S.card : ℝ)) : ℂ) • projAt U S f := by
      unfold degProj expDegOp
      rw [foldr_liftSite_sum Finset.univ.toList _ (fun i => sExpProj_smul i t (U i))
        (fun i => sExpProj_add i t (U i))]
      exact Finset.sum_congr rfl fun S _ => expDegOp_projAt hU t S f
    rw [hL, hR]
  rw [heq]
  exact pNormSq_expDegOp_degProj hU ht d f

/-- **Block two-projection bound**:
For any two products of unit vectors `U, V` on arbitrary finite product spaces and any
degree cutoffs `d₁, d₂ : ℕ`,
`‖P(U, d₁) P(V, d₂) f‖₂ ≤ exp(d₁ + d₂ - D(U, V) / 16) * ‖f‖₂`. -/
theorem lev_swap_refinement_bound {U V : ∀ i, α i → ℂ} (hU : IsUnitProd U) (hV : IsUnitProd V)
    (d₁ d₂ : ℕ) (f : (∀ j, α j) → ℂ) :
    pNorm (degProj U d₁ (degProj V d₂ f)) ≤
      Real.exp ((d₁ : ℝ) + (d₂ : ℝ) - prodDist U V / 16) * pNorm f := by
  have hmid : ∀ g : (∀ j, α j) → ℂ,
      pNormSq (expDegOp U (-1) (expDegOp V (-1) g)) ≤
        Real.exp (-(1 - Real.exp (-2)) / 6 * prodDist U V) * pNormSq g := by
    intro g
    unfold expDegOp
    rw [foldr_liftSite_compose Finset.univ.toList (Finset.nodup_toList _) _ _
      (fun i => sExpProj_smul i (-1) (U i)) (fun i => sExpProj_add i (-1) (U i))
      (fun i => sExpProj_smul i (-1) (V i)) (fun i => sExpProj_add i (-1) (V i))]
    refine (foldr_liftSite_contract Finset.univ.toList _
      (fun i => Real.exp (-(1 - Real.exp (-2)) / 6 * (1 - ‖sInner i (U i) (V i)‖ ^ 2)))
      (fun _ => (Real.exp_pos _).le)
      (fun i u => single_site_two_proj_contract i (hU i) (hV i) u) g).trans (le_of_eq ?_)
    congr 1
    rw [show (Finset.univ.toList.map fun i =>
        Real.exp (-(1 - Real.exp (-2)) / 6 * (1 - ‖sInner i (U i) (V i)‖ ^ 2))).prod =
        ∏ i : ι, Real.exp (-(1 - Real.exp (-2)) / 6 * (1 - ‖sInner i (U i) (V i)‖ ^ 2)) by
          rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList]; rfl,
      ← Real.exp_sum, ← Finset.mul_sum]
    rfl
  have hfact : degProj U d₁ (degProj V d₂ f) =
      degProj U d₁
        (expDegOp U 1 (expDegOp U (-1) (expDegOp V (-1) (expDegOp V 1 (degProj V d₂ f))))) := by
    have h1 := expDegOp_neg_comp hV (-1) (degProj V d₂ f)
    have h2 := expDegOp_neg_comp hU 1 (expDegOp V (-1) (expDegOp V 1 (degProj V d₂ f)))
    simp only [neg_neg] at h1
    rw [h2, h1]
  have hsq : pNormSq (degProj U d₁ (degProj V d₂ f)) ≤
      Real.exp (2 * ((d₁ : ℝ) + (d₂ : ℝ) - prodDist U V / 16)) * pNormSq f := by
    rw [hfact]
    have h1 := pNormSq_degProj_expDegOp hU zero_le_one d₁
      (expDegOp U (-1) (expDegOp V (-1) (expDegOp V 1 (degProj V d₂ f))))
    have h2 := hmid (expDegOp V 1 (degProj V d₂ f))
    have h3 := pNormSq_expDegOp_degProj hV zero_le_one d₂ f
    have hchain : pNormSq (degProj U d₁ (expDegOp U 1 (expDegOp U (-1)
        (expDegOp V (-1) (expDegOp V 1 (degProj V d₂ f)))))) ≤
        Real.exp (2 * 1 * (d₁ : ℝ)) *
          (Real.exp (-(1 - Real.exp (-2)) / 6 * prodDist U V) *
            (Real.exp (2 * 1 * (d₂ : ℝ)) * pNormSq f)) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
        (Real.exp_pos _).le)
    refine hchain.trans ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pNormSq_nonneg f)
    -- Use (1 - exp(-2)) / 6 > 1/8 since exp(2) > 4
    have hexp2 : 4 < Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hneg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    have hcoeff : 1 / 8 ≤ (1 - Real.exp (-2)) / 6 := by linarith
    have hdist0 : 0 ≤ prodDist U V := Finset.sum_nonneg fun i _ => by
      have := sInner_norm_sq_le i (U i) (V i)
      rw [hU i, hV i, mul_one] at this; linarith
    nlinarith
  have hsq' : pNorm (degProj U d₁ (degProj V d₂ f)) ^ 2 ≤
      (Real.exp ((d₁ : ℝ) + (d₂ : ℝ) - prodDist U V / 16) * pNorm f) ^ 2 := by
    rw [pNorm_sq, mul_pow, pNorm_sq, ← Real.exp_nat_mul]
    push_cast; exact hsq
  nlinarith [pNorm_nonneg (degProj U d₁ (degProj V d₂ f)),
    mul_nonneg (Real.exp_pos ((d₁ : ℝ) + (d₂ : ℝ) - prodDist U V / 16)).le (pNorm_nonneg f)]

/-- Elementary 5-line Gram bound for nearly orthogonal projections:
if `Q_k` are self-adjoint idempotent projections with `‖Q_j Q_k‖_op ≤ η` for `j ≠ k`,
then `∑_{k ∈ s} ‖Q_k g‖₂² ≤ (1 + (|s| - 1) η) ‖g‖₂²`. -/
lemma gram_sum_projections_le {κ : Type*} [DecidableEq κ] (s : Finset κ)
    (Q : κ → ((∀ j, α j) → ℂ) → ((∀ j, α j) → ℂ))
    (hsa : ∀ k ∈ s, ∀ f g, pInner (Q k f) g = pInner f (Q k g))
    (hidem : ∀ k ∈ s, ∀ f, Q k (Q k f) = Q k f)
    {η : ℝ} (hη : 0 ≤ η) (hsne : s.Nonempty)
    (hover : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ f, pNorm (Q j (Q k f)) ≤ η * pNorm f)
    (g : (∀ j, α j) → ℂ) :
    ∑ k ∈ s, pNormSq (Q k g) ≤ (1 + ((s.card : ℝ) - 1) * η) * pNormSq g := by
  set y : κ → (∀ j, α j) → ℂ := fun k => Q k g
  set S : ℝ := ∑ k ∈ s, pNormSq (y k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => pNormSq_nonneg _
  by_cases hSz : S = 0
  · rw [hSz]
    have hcoeff : 0 ≤ 1 + ((s.card : ℝ) - 1) * η := by
      have h1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hsne
      nlinarith
    exact mul_nonneg hcoeff (pNormSq_nonneg g)
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
    have hinner_eq : pInner g (∑ k ∈ s, y k) = (S : ℂ) := by
      rw [pInner_sum_right]
      change ∑ k ∈ s, pInner g (Q k g) = ↑(∑ k ∈ s, pNormSq (Q k g))
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← pInner_self (Q k g), hsa k hk, hidem k hk]
    have hcs : S ^ 2 ≤ pNormSq g * pNormSq (∑ k ∈ s, y k) := by
      have h := pInner_norm_sq_le g (∑ k ∈ s, y k)
      rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg hS0] at h
      exact h
    have hexpand : pNormSq (∑ k ∈ s, y k) =
        ∑ j ∈ s, ∑ k ∈ s, (pInner (y j) (y k)).re := by
      have h := congrArg Complex.re (pInner_self (∑ k ∈ s, y k)).symm
      simp only [Complex.ofReal_re] at h
      rw [h, pInner_sum_left]
      simp_rw [pInner_sum_right, Complex.re_sum]
    have hoff : ∀ j ∈ s, ∀ k ∈ s, j ≠ k →
        (pInner (y j) (y k)).re ≤ (η / 2) * (pNormSq (y j) + pNormSq (y k)) := by
      intro j hj k hk hjk
      have h1 : pInner (y j) (y k) = pInner (y j) (Q j (Q k (y k))) := by
        rw [← hsa j hj, hidem j hj, hidem k hk]
      calc (pInner (y j) (y k)).re
          ≤ ‖pInner (y j) (Q j (Q k (y k)))‖ := by rw [← h1]; exact Complex.re_le_norm _
        _ ≤ pNorm (y j) * pNorm (Q j (Q k (y k))) := pInner_norm_le _ _
        _ ≤ pNorm (y j) * (η * pNorm (y k)) :=
            mul_le_mul_of_nonneg_left (hover j hj k hk hjk _) (pNorm_nonneg _)
        _ = η * (pNorm (y j) * pNorm (y k)) := by ring
        _ ≤ η * ((pNormSq (y j) + pNormSq (y k)) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hη
            rw [← pNorm_sq (y j), ← pNorm_sq (y k)]
            nlinarith [sq_nonneg (pNorm (y j) - pNorm (y k))]
        _ = (η / 2) * (pNormSq (y j) + pNormSq (y k)) := by ring
    have hnorm_sum : pNormSq (∑ k ∈ s, y k) ≤ (1 + ((s.card : ℝ) - 1) * η) * S := by
      rw [hexpand]
      calc ∑ j ∈ s, ∑ k ∈ s, (pInner (y j) (y k)).re
          = ∑ j ∈ s, (pNormSq (y j) + ∑ k ∈ s.erase j, (pInner (y j) (y k)).re) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← Finset.add_sum_erase s _ hj, pInner_self, Complex.ofReal_re]
        _ ≤ ∑ j ∈ s, (pNormSq (y j) +
              ∑ k ∈ s.erase j, (η / 2) * (pNormSq (y j) + pNormSq (y k))) :=
            Finset.sum_le_sum fun j hj => add_le_add_right
              (Finset.sum_le_sum fun k hk =>
                hoff j hj k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1.symm) _
        _ = (1 + ((s.card : ℝ) - 1) * η) * S := by
            have hsym : ∑ j ∈ s, ∑ k ∈ s.erase j, pNormSq (y k) =
                ((s.card : ℝ) - 1) * S := by
              have h1 : ∀ j ∈ s, ∑ k ∈ s.erase j, pNormSq (y k) = S - pNormSq (y j) := by
                intro j hj; have := Finset.add_sum_erase s (fun k => pNormSq (y k)) hj; linarith
              rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              ring
            have hconst : ∑ j ∈ s, ∑ k ∈ s.erase j, pNormSq (y j) =
                ((s.card : ℝ) - 1) * S := by
              have h1 : ∀ j ∈ s, ∑ k ∈ s.erase j, pNormSq (y j) =
                ((s.card : ℝ) - 1) * pNormSq (y j) := by
                intro j hj
                rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul]
                have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨j, hj⟩
                rw [Nat.cast_sub hpos]; simp
              rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
            have hsum_pair : ∑ j ∈ s, ∑ k ∈ s.erase j, (pNormSq (y j) + pNormSq (y k)) =
                2 * ((s.card : ℝ) - 1) * S := by
              simp_rw [Finset.sum_add_distrib]
              rw [hconst, hsym]; ring
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsum_pair]; ring
    have hmul : S ^ 2 ≤ ((1 + ((s.card : ℝ) - 1) * η) * pNormSq g) * S := by
      calc S ^ 2 ≤ pNormSq g * pNormSq (∑ k ∈ s, y k) := hcs
        _ ≤ pNormSq g * ((1 + ((s.card : ℝ) - 1) * η) * S) :=
            mul_le_mul_of_nonneg_left hnorm_sum (pNormSq_nonneg g)
        _ = ((1 + ((s.card : ℝ) - 1) * η) * pNormSq g) * S := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hmul) hSpos

/-! ### Degree transfer from single coordinates to blocks -/

/-- Multiplying by `star (phaseProd u)` shifts `projAt u S` to `projAt 1 S`. -/
lemma projAt_phase_mul {n : ℕ} {u : Fin n → ZMod 3 → ℂ} (hu : ∀ i s, ‖u i s‖ = 1)
    (S : Finset (Fin n)) (f : (Fin n → ZMod 3) → ℂ) :
    (fun x => projAt u S f x * star (phaseProd u x)) =
      projAt (fun _ _ => (1 : ℂ)) S (fun x => f x * star (phaseProd u x)) := by
  have hunit_mul : ∀ i (s : ZMod 3), u i s * star (u i s) = 1 := fun i s => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i s]; simp
  have hstep : ∀ i (b : Bool) (g : (Fin n → ZMod 3) → ℂ),
      (fun x => liftSite i (if b then sComplProj i (u i) else sRankOne i (u i)) g x *
        star (phaseProd u x)) =
      liftSite i (if b then sComplProj i (fun _ => (1 : ℂ)) else sRankOne i (fun _ => (1 : ℂ)))
        (fun x => g x * star (phaseProd u x)) := by
    intro i b g; funext x
    have hph : ∀ s : ZMod 3, star (phaseProd u (Function.update x i s)) =
        star (u i s) * ∏ j ∈ Finset.univ.erase i, star (u j (x j)) := by
      intro s; unfold phaseProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), star_mul', star_prod]
      simp only [Function.update_self]
      congr 1; refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hphx : star (phaseProd u x) =
      star (u i (x i)) * ∏ j ∈ Finset.univ.erase i, star (u j (x j)) := by
      simpa [Function.update_eq_self] using hph (x i)
    have hro : sRankOne (α := fun _ : Fin n => ZMod 3) i (u i) (fun s =>
      g (Function.update x i s)) (x i) * star (phaseProd u x) =
        sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ)) (fun s =>
          g (Function.update x i s) *
          star (phaseProd u (Function.update x i s))) (x i) := by
      unfold sRankOne sInner
      simp only [Pi.smul_apply, smul_eq_mul, star_one, one_mul, mul_one]
      rw [hphx]
      simp_rw [hph]
      have hcomm : ∑ s : ZMod 3, g (Function.update x i s) *
          (star (u i s) * ∏ j ∈ Finset.univ.erase i, star (u j (x j))) =
        (∑ s : ZMod 3, star (u i s) * g (Function.update x i s)) *
          ∏ j ∈ Finset.univ.erase i, star (u j (x j)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [hcomm]
      have h1 : u i (x i) * star (u i (x i)) = 1 := hunit_mul i (x i)
      have hc : (Fintype.card (ZMod 3) : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by simp
      simp only [hc]
      set S_sum := ∑ s : ZMod 3, star (u i s) * g (Function.update x i s)
      set P_rest := ∏ j ∈ Finset.univ.erase i, star (u j (x j))
      rw [show ((3⁻¹ : ℝ) : ℂ) * S_sum * u i (x i) * (star (u i (x i)) * P_rest) =
        ((3⁻¹ : ℝ) : ℂ) * (S_sum * P_rest) * (u i (x i) * star (u i (x i))) by ring, h1, mul_one]
    cases b
    · simpa [liftSite] using hro
    · simp only [liftSite, sComplProj, ↓reduceIte, Pi.sub_apply, sub_mul, Function.update_eq_self]
      rw [hro]
  unfold projAt
  suffices h : ∀ (L : List (Fin n)),
      (fun x : Fin n → ZMod 3 => L.foldr (fun i g => liftSite (α := fun _ : Fin n => ZMod 3) i
        (if i ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) i (u i)
         else sRankOne (α := fun _ : Fin n => ZMod 3) i (u i)) g) f x * star (phaseProd u x)) =
      L.foldr (fun i g => liftSite (α := fun _ : Fin n => ZMod 3) i
        (if i ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))
         else sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g)
        (fun x => f x * star (phaseProd u x)) from h (Finset.univ : Finset (Fin n)).toList
  intro L; induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    have := hstep i (decide (i ∈ S)) (L.foldr (fun i g => liftSite (α := fun _ : Fin n => ZMod 3) i
      (if i ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) i (u i)
       else sRankOne (α := fun _ : Fin n => ZMod 3) i (u i)) g) f)
    have hL : (fun x => (L.foldr (fun j g => liftSite (α := fun _ : Fin n => ZMod 3) j
        (if j ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) j (u j)
         else sRankOne (α := fun _ : Fin n => ZMod 3) j (u j)) g) f) x * star (phaseProd u x)) =
      L.foldr (fun j g => liftSite (α := fun _ : Fin n => ZMod 3) j
        (if j ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ))
         else sRankOne (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ))) g)
        (fun x => f x * star (phaseProd u x)) := ih
    rw [hL] at this
    by_cases hi : i ∈ S <;> simpa [hi] using this

/-- `IsUnitProd` for any one-site unit-phase vector on `Fin n → ZMod 3`. -/
lemma isUnitProd_of_phase {n : ℕ} {u : Fin n → ZMod 3 → ℂ} (hu : ∀ i s, ‖u i s‖ = 1) :
    IsUnitProd (α := fun _ : Fin n => ZMod 3) u := by
  intro i; unfold IsUnitSite sNormSq
  simp [hu]

/-- `condExp I w = ∑_{S ⊆ I} projAt 1 S w`. -/
lemma condExp_eq_sum_projAt {n : ℕ} (I : Finset (Fin n)) (w : (Fin n → ZMod 3) → ℂ) :
    condExp I w = ∑ S ∈ I.powerset, projAt (fun _ _ => (1 : ℂ)) S w := by
  have hce : condExp I w =
      Iᶜ.toList.foldr (fun i g =>
        liftSite (α := fun _ : Fin n =>
          ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g) w := by
    have hstep : ∀ (J : Finset (Fin n)),
        J.toList.foldr (fun i g =>
          liftSite (α := fun _ : Fin n =>
            ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g) w =
        fun x => ((3 : ℝ) ^ (-(J.card : ℤ)) : ℝ) *
          ∑ y : Fin n → ZMod 3, if (∀ i ∉ J, y i = x i) then w y else 0 := by
      intro J
      suffices h : ∀ (L : List (Fin n)), L.Nodup →
          L.foldr (fun i g =>
            liftSite (α := fun _ : Fin n =>
              ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g) w =
          fun x => ((3 : ℝ) ^ (-(L.length : ℤ)) : ℝ) *
            ∑ y : Fin n → ZMod 3, if (∀ i ∉ L, y i = x i) then w y else 0 by
        simpa [Finset.length_toList] using h J.toList (Finset.nodup_toList J)
      intro L hnd; induction L with
      | nil =>
        funext x; simp only [List.foldr_nil, List.length_nil, CharP.cast_eq_zero, neg_zero,
          zpow_zero, Complex.ofReal_one, one_mul, List.not_mem_nil]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          exact ite_eq_right (fun h => hy (funext fun i => h i (by simp)))
        · intro h; exact absurd (Finset.mem_univ x) h
      | cons i L ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.foldr_cons, ih hnd.2, List.length_cons]
        funext x
        unfold liftSite sRankOne sInner
        simp only [Pi.smul_apply, smul_eq_mul, star_one, one_mul, mul_one, ZMod.card,
          Nat.cast_ofNat]
        have hpow : ((3 : ℝ)⁻¹ : ℂ) * ((3 : ℝ) ^ (-(L.length : ℤ)) : ℝ) =
            ((3 : ℝ) ^ (-((L.length + 1 : ℕ) : ℤ)) : ℝ) := by
          have : (3 : ℝ)⁻¹ * (3 : ℝ) ^ (-(L.length : ℤ)) = (3 : ℝ) ^ (-((L.length + 1 : ℕ) : ℤ)) :=
            by
            rw [← zpow_neg_one (3 : ℝ), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
            congr 1; omega
          exact_mod_cast this
        rw [← Finset.mul_sum, ← mul_assoc]
        have hpow' : ((3 : ℂ)⁻¹) * (((3 : ℝ) ^ (-(L.length : ℤ)) : ℝ) : ℂ) =
            (((3 : ℝ) ^ (-((L.length + 1 : ℕ) : ℤ)) : ℝ) : ℂ) := by
          simpa using hpow
        have h3 : ((3 : ℝ)⁻¹ : ℂ) = (3 : ℂ)⁻¹ := by push_cast; rfl
        rw [show (((3 : ℝ)⁻¹ : ℝ) : ℂ) = (3 : ℂ)⁻¹ by push_cast; rfl, hpow']
        congr 1
        let F_y : (Fin n → ZMod 3) → ℂ := fun y => if ∀ j ∉ i :: L, y j = x j then w y else (0 : ℂ)
        change ∑ s : ZMod 3, _ = ∑ y : Fin n → ZMod 3, F_y y
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun y : Fin n → ZMod 3 => y i) (fun _ _ => Finset.mem_univ _) (f := F_y)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hL : ∑ y : Fin n →
          ZMod 3, (if ∀ j ∉ L, y j = Function.update x i s j then w y else (0 : ℂ)) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 3 => y i = s), F_y y := by
          rw [← Finset.sum_filter]
          dsimp only [F_y]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
          constructor
          · intro hy
            have hyi : y i = s := by simpa [Function.update_self] using hy i hnd.1
            refine ⟨hyi, fun j hj => ?_⟩
            simpa [Function.update_of_ne hj.1] using hy j hj.2
          · rintro ⟨hyi, hy⟩ j hj
            by_cases hji : j = i
            · subst hji; simpa [Function.update_self] using hyi
            · simpa [Function.update_of_ne hji] using hy j ⟨hji, hj⟩
        rw [hL, Finset.sum_filter]
    rw [hstep Iᶜ]
    unfold condExp; funext x; congr 1; refine Finset.sum_congr rfl fun y _ => ?_
    have : (∀ i ∈ I, y i = x i) ↔ (∀ i ∉ Iᶜ.toList, y i = x i) := by
      simp [Finset.mem_toList]
    simp [this]
  rw [hce]
  have hunit : IsUnitProd (α := fun _ : Fin n => ZMod 3) (fun _ _ => (1 : ℂ)) :=
    isUnitProd_of_phase (fun _ _ => by simp)
  -- Express `condExp I` using `projAt` on `Iᶜ`
  have h1 : Iᶜ.toList.foldr (fun i g =>
    liftSite (α := fun _ : Fin n =>
      ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g) w =
      ∑ S : Finset (Fin n),
        Iᶜ.toList.foldr (fun i g =>
          liftSite (α := fun _ : Fin n =>
            ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g)
          (projAt (fun _ _ => (1 : ℂ)) S w) := by
    conv_lhs => rw [← sum_projAt_eq (fun _ _ => (1 : ℂ)) w]
    exact foldr_liftSite_sum Iᶜ.toList _
      (fun i => sRankOne_smul (α := fun _ : Fin n => ZMod 3) i _)
      (fun i => sRankOne_add (α := fun _ : Fin n => ZMod 3) i _) _ _
  rw [h1]
  have hterm : ∀ S : Finset (Fin n),
      Iᶜ.toList.foldr (fun i g => liftSite i (sRankOne i (fun _ => (1 : ℂ))) g)
        (projAt (fun _ _ => (1 : ℂ)) S w) =
      if S ⊆ I then projAt (fun _ _ => (1 : ℂ)) S w else 0 := by
    intro S
    have hact : ∀ i ∈ Iᶜ.toList,
        liftSite i (sRankOne i (fun _ => (1 : ℂ))) (projAt (fun _ _ => (1 : ℂ)) S w) =
        if i ∈ S then 0 else projAt (fun _ _ => (1 : ℂ)) S w := by
      intro i _
      unfold projAt
      have hpush : ∀ (L : List (Fin n)) (hi : i ∈ L) (hnd : L.Nodup) (g : (Fin n → ZMod 3) → ℂ),
          liftSite (α := fun _ : Fin n =>
            ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ)))
            (L.foldr (fun j h => liftSite (α := fun _ : Fin n => ZMod 3) j
              (if j ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ))
               else sRankOne (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ))) h) g) =
          if i ∈ S then 0 else
            L.foldr (fun j h => liftSite (α := fun _ : Fin n => ZMod 3) j
              (if j ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ))
               else sRankOne (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ))) h) g := by
        intro L hi hnd g; induction L with
        | nil => cases hi
        | cons j L ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.mem_cons] at hi
          simp only [List.foldr_cons]
          rcases hi with rfl | hmem
          · rw [liftSite_comp]
            by_cases hiS : i ∈ S
            · simp only [hiS, ↓reduceIte]
              funext x; unfold liftSite
              exact congrFun (sRankOne_compl i (hunit i) _) (x i)
            · simp only [hiS, ↓reduceIte]
              congr 1; funext u; exact sRankOne_idem i (hunit i) u
          · have hji : i ≠ j := fun h => hnd.1 (h ▸ hmem)
            rw [liftSite_comm hji _ _ (sRankOne_smul i _) (sRankOne_add i _)
              (by
                split_ifs <;> [exact sComplProj_smul (α := fun _ : Fin n =>
                  ZMod 3) j _; exact sRankOne_smul (α := fun _ : Fin n => ZMod 3) j _])
              (by
                split_ifs <;> [exact sComplProj_add (α := fun _ : Fin n =>
                  ZMod 3) j _; exact sRankOne_add (α := fun _ : Fin n => ZMod 3) j _]),
              ih hmem hnd.2]
            by_cases hiS : i ∈ S
            · simp only [hiS, ↓reduceIte]
              funext x; unfold liftSite
              by_cases hjS : j ∈ S <;> simp [hjS, sComplProj, sRankOne, sInner]
            · simp only [hiS, ↓reduceIte]
      exact hpush Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i))
        (Finset.nodup_toList _) w
    by_cases hSI : S ⊆ I
    · simp only [hSI, ↓reduceIte]
      have hall : ∀ i ∈ Iᶜ.toList, i ∉ S := fun i hi hS =>
        (Finset.mem_compl.mp (Finset.mem_toList.mp hi)) (hSI hS)
      suffices hfold : ∀ (L : List (Fin n)), (∀ j ∈ L, j ∉ S) →
          (∀ j ∈ L, liftSite (α := fun _ : Fin n => ZMod 3) j
              (sRankOne (α := fun _ : Fin n => ZMod 3) j (fun _ => (1 : ℂ)))
              (projAt (fun _ _ => (1 : ℂ)) S w) =
            if j ∈ S then 0 else projAt (fun _ _ => (1 : ℂ)) S w) →
          L.foldr (fun i g => liftSite (α := fun _ : Fin n => ZMod 3) i
            (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g)
            (projAt (fun _ _ => (1 : ℂ)) S w) =
          projAt (fun _ _ => (1 : ℂ)) S w from hfold Iᶜ.toList hall hact
      intro L hL hLa; induction L with
      | nil => rfl
      | cons i L ih =>
        simp only [List.foldr_cons]
        rw [ih (fun j hj => hL j (List.mem_cons_of_mem i hj))
          (fun j hj => hLa j (List.mem_cons_of_mem i hj)),
          hLa i (List.mem_cons_self), ite_eq_right (hL i (List.mem_cons_self))]
    · simp only [hSI, ↓reduceIte]
      obtain ⟨i₀, hi₀S, hi₀I⟩ := Finset.not_subset.mp hSI
      have hi₀c : i₀ ∈ Iᶜ.toList := Finset.mem_toList.mpr (Finset.mem_compl.mpr hi₀I)
      have hzero_rest : ∀ (L : List (Fin n)),
          L.foldr (fun i g =>
            liftSite (α := fun _ : Fin n =>
              ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (fun _ => (1 : ℂ))) g) 0 = 0 :=
                by
        intro L; induction L with
        | nil => rfl
        | cons i L ih =>
          simp only [List.foldr_cons, ih]; funext x; unfold liftSite; simp [sRankOne, sInner]
      suffices h : ∀ (L : List (Fin n)),
          (∀ j ∈ L, liftSite j (sRankOne j (fun _ => (1 : ℂ)))
            (projAt (fun _ _ => (1 : ℂ)) S w) =
            if j ∈ S then 0 else projAt (fun _ _ => (1 : ℂ)) S w) →
          L.foldr (fun i g => liftSite i (sRankOne i (fun _ => (1 : ℂ))) g)
            (projAt (fun _ _ => (1 : ℂ)) S w) =
          if ∃ j ∈ L, j ∈ S then 0 else projAt (fun _ _ => (1 : ℂ)) S w by
        have := h Iᶜ.toList hact
        rw [ite_eq_left ⟨i₀, hi₀c, hi₀S⟩] at this
        exact this
      intro L hL; induction L with
      | nil => simp
      | cons j L ih =>
        simp only [List.foldr_cons]
        rw [ih (fun k hk => hL k (List.mem_cons_of_mem j hk))]
        by_cases hmem : ∃ k ∈ L, k ∈ S
        · rw [ite_eq_left hmem, ite_eq_left (by
            obtain ⟨k, hk, hS⟩ := hmem; exact ⟨k, List.mem_cons_of_mem j hk, hS⟩)]
          funext x; unfold liftSite; simp [sRankOne, sInner]
        · rw [ite_eq_right hmem, hL j (List.mem_cons_self)]
          by_cases hjS : j ∈ S
          · rw [ite_eq_left hjS, ite_eq_left ⟨j, List.mem_cons_self, hjS⟩]
          · rw [ite_eq_right hjS, ite_eq_right (by
              rintro ⟨k, hk, hkS⟩
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact hjS hkS
              · exact hmem ⟨k, hk', hkS⟩)]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1; ext S; simp

/-- **Exact orthogonality formula for `decayEnergy`**:
`decayEnergy f u = ∑_S 2^(-|S|) * ‖projAt u S f‖₂²`. -/
theorem decayEnergy_eq_sum_projAt {n : ℕ} (f : (Fin n → ZMod 3) → ℂ)
    {u : Fin n → ZMod 3 → ℂ} (hu : ∀ i s, ‖u i s‖ = 1) :
    decayEnergy f u =
      ∑ S : Finset (Fin n), (2 : ℝ) ^ (-(S.card : ℤ)) * pNormSq (projAt u S f) := by
  set w : (Fin n → ZMod 3) → ℂ := fun x => f x * star (phaseProd u x)
  have hunit1 : IsUnitProd (α := fun _ : Fin n => ZMod 3) (fun _ _ => (1 : ℂ)) :=
    isUnitProd_of_phase (fun _ _ => by simp)
  have hnorm_eq : ∀ S : Finset (Fin n),
      pNormSq (projAt (fun _ _ => (1 : ℂ)) S w) = pNormSq (projAt u S f) := by
    intro S; rw [← projAt_phase_mul hu S f]
    unfold pNormSq; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_star]
    have hph : ‖phaseProd u x‖ = 1 := by
      unfold phaseProd; rw [norm_prod]; exact Finset.prod_eq_one fun i _ => hu i _
    rw [hph, mul_one]
  have hterm : ∀ I : Finset (Fin n),
      ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ x : Fin n → ZMod 3, ‖condExp I w x‖ ^ 2 =
      ∑ S ∈ I.powerset, pNormSq (projAt u S f) := by
    intro I
    have hpc : (prodCard (fun _ : Fin n => ZMod 3))⁻¹ = (3 : ℝ) ^ (-(n : ℤ)) := by
      unfold prodCard; simp [zpow_neg, zpow_natCast]
    have hlhs : ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ x : Fin n → ZMod 3, ‖condExp I w x‖ ^ 2 =
        pNormSq (α := fun _ : Fin n => ZMod 3) (condExp I w) := by
      unfold pNormSq; rw [hpc]
    rw [hlhs, condExp_eq_sum_projAt,
      pNormSq_sum_orth _ _ fun S _ T _ hST => projAt_orth hunit1 hST w w]
    exact Finset.sum_congr rfl fun S _ => hnorm_eq S
  unfold decayEnergy
  change ((2 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ I : Finset (Fin n),
      ((3 : ℝ) ^ (-(n : ℤ)) : ℝ) * ∑ x : Fin n → ZMod 3, ‖condExp I w x‖ ^ 2 = _
  simp_rw [hterm]
  have hswap : ∑ I : Finset (Fin n), ∑ S ∈ I.powerset, pNormSq (projAt u S f) =
      ∑ S : Finset (Fin n),
        ((Finset.univ.filter (fun I : Finset (Fin n) => S ⊆ I)).card : ℝ) *
          pNormSq (projAt u S f) := by
    calc ∑ I : Finset (Fin n), ∑ S ∈ I.powerset, pNormSq (projAt u S f)
        = ∑ I : Finset (Fin n), ∑ S : Finset (Fin n),
            if S ⊆ I then pNormSq (projAt u S f) else 0 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_filter]; congr 1; ext S; simp
      _ = ∑ S : Finset (Fin n), ∑ I : Finset (Fin n),
            if S ⊆ I then pNormSq (projAt u S f) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_assoc]
  congr 1
  have hcard : (Finset.univ.filter (fun I : Finset (Fin n) => S ⊆ I)).card = 2 ^ (n - S.card) := by
    have hbij : (Finset.univ.filter (fun I : Finset (Fin n) => S ⊆ I)).card = (Sᶜ).powerset.card :=
      by
      refine Finset.card_bij (fun I _ => I \ S)
        (fun I hI => Finset.mem_powerset.mpr fun i hi =>
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
        (fun I₁ hI₁ I₂ hI₂ heq => by
          have h1 := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hI₁).2
          have h2 := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hI₂).2
          rw [← h1, ← h2, heq])
        (fun T hT => ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
          by ext i; constructor
             · intro hi
               have := Finset.mem_sdiff.mp hi
               exact (Finset.mem_union.mp this.1).resolve_right this.2
             · intro hi
               exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hi,
                 Finset.mem_compl.mp (Finset.mem_powerset.mp hT hi)⟩⟩)
    rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
  congr 1
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  omega

/-! ### Positive contraction inequalities and tensorized `(I - T)² ≤ I - T ≤ λ ∑ A_j` -/

/-- Matrix-vector action of a real symmetric kernel `A : α i → α i → ℝ` on `α i → ℂ`. -/
def matOp (i : ι) (A : α i → α i → ℝ) (u : α i → ℂ) (s : α i) : ℂ :=
  ∑ t : α i, (A s t : ℂ) * u t

lemma matOp_smul (i : ι) (A : α i → α i → ℝ) (c : ℂ) (u : α i → ℂ) :
    matOp i A (c • u) = c • matOp i A u := by
  funext s; unfold matOp; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma matOp_add (i : ι) (A : α i → α i → ℝ) (u v : α i → ℂ) :
    matOp i A (u + v) = matOp i A u + matOp i A v := by
  funext s; unfold matOp; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma matOp_self_adj (i : ι) {A : α i → α i → ℝ} (hsym : ∀ s t, A s t = A t s)
    (u v : α i → ℂ) :
    sInner i (matOp i A u) v = sInner i u (matOp i A v) := by
  unfold sInner matOp; congr 1
  simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hsym s t]; ring

/-- Predicate that a real symmetric kernel `A` on `α i` is a positive contraction (`0 ≤ A ≤ I`). -/
structure IsPosContr (i : ι) (A : α i → α i → ℝ) : Prop where
  symm : ∀ s t, A s t = A t s
  quad_nonneg : ∀ u : α i → ℂ, 0 ≤ (sInner i u (matOp i A u)).re
  quad_le : ∀ u : α i → ℂ, (sInner i u (matOp i A u)).re ≤ sNormSq i u

/-- Build `IsPosContr` for `A = I - K` from a real symmetric PSD kernel `K` with `K ≥ 0`, `K 1 ≤
  1`. -/
lemma isPosContr_sub_of_stoch {i : ι} {K : α i → α i → ℝ}
    (hnn : ∀ s t, 0 ≤ K s t) (hsym : ∀ s t, K s t = K t s)
    (hrow : ∀ s, ∑ t, K s t ≤ 1)
    (hpsd : ∀ f : α i → ℝ, 0 ≤ ∑ s, ∑ t, f s * K s t * f t) :
    IsPosContr i (fun s t => (if s = t then 1 else 0) - K s t) := by
  have hmat_id : ∀ u : α i → ℂ,
      matOp i (fun s t => (if s = t then 1 else 0) - K s t) u = u - matOp i K u := by
    intro u; funext s; unfold matOp
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht; simp [ht.symm]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hK_quad_nn : ∀ u : α i → ℂ, 0 ≤ (sInner i u (matOp i K u)).re := by
    intro u
    have heq : (sInner i u (matOp i K u)).re =
        (Fintype.card (α i) : ℝ)⁻¹ *
          ((∑ s, ∑ t, (u s).re * K s t * (u t).re) +
           (∑ s, ∑ t, (u s).im * K s t * (u t).im)) := by
      unfold sInner matOp
      have hre : (∑ s : α i, star (u s) * ∑ t : α i, (K s t : ℂ) * u t).re =
          ∑ s : α i, ∑ t : α i, ((u s).re * K s t * (u t).re + (u s).im * K s t * (u t).im) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun t _ => by simp [Complex.mul_re]; ring
      rw [Complex.re_ofReal_mul, hre]
      congr 1; simp_rw [Finset.sum_add_distrib]
    rw [heq]
    exact mul_nonneg (by positivity) (add_nonneg (hpsd _) (hpsd _))
  have hK_quad_le : ∀ u : α i → ℂ, (sInner i u (matOp i K u)).re ≤ sNormSq i u := by
    intro u
    unfold sInner matOp sNormSq
    rw [Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Complex.re_sum]
    calc ∑ s : α i, (star (u s) * ∑ t : α i, (K s t : ℂ) * u t).re
        ≤ ∑ s, ∑ t, K s t * ((‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun s _ => by
            rw [Finset.mul_sum, Complex.re_sum]
            exact Finset.sum_le_sum fun t _ =>
              (Complex.re_le_norm _).trans (by
                rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hnn s t)]
                nlinarith [hnn s t, sq_nonneg (‖u s‖ - ‖u t‖)])
      _ = ∑ s, (∑ t, K s t) * ‖u s‖ ^ 2 := by
          simp_rw [add_div, mul_add, Finset.sum_add_distrib]
          have hsym_s : ∑ s, ∑ t, K s t * (‖u t‖ ^ 2 / 2) = ∑ s, ∑ t, K s t * (‖u s‖ ^ 2 / 2) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hsym t s]
          rw [hsym_s, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ s, ‖u s‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => by nlinarith [hrow s, sq_nonneg ‖u s‖]
  refine ⟨fun s t => by simp [eq_comm, hsym s t], fun u => ?_, fun u => ?_⟩
  · rw [hmat_id, sInner_sub_right, sInner_self, Complex.sub_re, Complex.ofReal_re]
    linarith [hK_quad_le u]
  · rw [hmat_id, sInner_sub_right, sInner_self, Complex.sub_re, Complex.ofReal_re]
    linarith [hK_quad_nn u]

/-- Matrix representation of a real symmetric `A` as a Hermitian complex matrix. -/
def toHermMat (i : ι) (A : α i → α i → ℝ) : Matrix (α i) (α i) ℂ :=
  fun s t => (A s t : ℂ)

lemma toHermMat_isHermitian (i : ι) {A : α i → α i → ℝ} (hsym : ∀ s t, A s t = A t s) :
    (toHermMat i A).IsHermitian := by
  ext s t
  simp [Matrix.conjTranspose_apply, toHermMat, hsym t s]

lemma toHermMat_eigenvalues_bounds (i : ι) {A : α i → α i → ℝ} (hA : IsPosContr i A)
    (k : α i) :
    0 ≤ (toHermMat_isHermitian i hA.symm).eigenvalues k ∧
      (toHermMat_isHermitian i hA.symm).eigenvalues k ≤ 1 := by
  set hH := toHermMat_isHermitian i hA.symm
  set U : Matrix (α i) (α i) ℂ := (hH.eigenvectorUnitary : Matrix (α i) (α i) ℂ)
  set d := hH.eigenvalues
  have hdiag : Uᴴ * toHermMat i A * U = Matrix.diagonal (fun j => (d j : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let u : α i → ℂ := fun s => U s k
  have hsum_u : ∑ s : α i, ‖u s‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hUU k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun s _ => ?_
    change ‖U s k‖ ^ 2 = (star (U s k) * U s k).re
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hquad_u : ∑ s : α i, (star (u s) * ∑ t : α i, (A s t : ℂ) * u t) = (d k : ℂ) := by
    have h1 := congrFun (congrFun hdiag k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at h1
    rw [← h1]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
      simp [toHermMat, u, mul_assoc]
  have hc : (0 : ℝ) < (Fintype.card (α i) : ℝ) := by exact_mod_cast Fintype.card_pos (α := α i)
  have hsn : sNormSq i u = (Fintype.card (α i) : ℝ)⁻¹ := by unfold sNormSq; rw [hsum_u, mul_one]
  have hsi : (sInner i u (matOp i A u)).re = (Fintype.card (α i) : ℝ)⁻¹ * d k := by
    unfold sInner matOp
    rw [hquad_u, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hq0 := hA.quad_nonneg u
  have hq1 := hA.quad_le u
  rw [hsi] at hq0 hq1
  rw [hsn] at hq1
  have hinv_pos : 0 < (Fintype.card (α i) : ℝ)⁻¹ := inv_pos.mpr hc
  exact ⟨nonneg_of_mul_nonneg_right hq0 hinv_pos, le_of_mul_le_mul_left (by
    simpa using hq1) hinv_pos⟩

/-- For any positive contraction `A`, `‖A u‖₂² ≤ ⟨u, A u⟩`. -/
lemma IsPosContr.normSq_le_quad {i : ι} {A : α i → α i → ℝ} (hA : IsPosContr i A)
    (u : α i → ℂ) :
    sNormSq i (matOp i A u) ≤ (sInner i u (matOp i A u)).re := by
  set hH := toHermMat_isHermitian i hA.symm
  set U : Matrix (α i) (α i) ℂ := (hH.eigenvectorUnitary : Matrix (α i) (α i) ℂ)
  set d := hH.eigenvalues
  have hspec : toHermMat i A = U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ := by
    have := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  set c : α i → ℂ := fun k => ∑ s : α i, star (U s k) * u s
  have hmat_c : ∀ s, matOp i A u s = ∑ k : α i, U s k * ((d k : ℂ) * c k) := by
    intro s; unfold matOp
    change ∑ t : α i, toHermMat i A s t * u t = _
    rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hnorm_sum : ∑ s : α i, ‖matOp i A u s‖ ^ 2 = ∑ k : α i, d k ^ 2 * ‖c k‖ ^ 2 := by
    have hC : ((∑ s : α i, ‖matOp i A u s‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : α i, d k ^ 2 * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hL : ∑ s : α i, ((‖matOp i A u s‖ : ℝ) : ℂ) ^ 2 =
          ∑ k : α i, ∑ l : α i, (∑ s : α i, star (U s l) * U s k) *
            (star ((d l : ℂ) * c l) * ((d k : ℂ) * c k)) := by
        have h1 : ∀ s : α i, ((‖matOp i A u s‖ : ℝ) : ℂ) ^ 2 =
            star (matOp i A u s) * matOp i A u s := fun s => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        calc ∑ s : α i, ((‖matOp i A u s‖ : ℝ) : ℂ) ^ 2
            = ∑ s : α i, ∑ l : α i, ∑ k : α i,
                star ((d l : ℂ) * c l) * star (U s l) * (U s k * ((d k : ℂ) * c k)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [h1 s, hmat_c s, star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [star_mul', Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ l : α i, ∑ s : α i, ∑ k : α i,
                star ((d l : ℂ) * c l) * star (U s l) * (U s k * ((d k : ℂ) * c k)) :=
              Finset.sum_comm
          _ = ∑ l : α i, ∑ k : α i, ∑ s : α i,
                star ((d l : ℂ) * c l) * star (U s l) * (U s k * ((d k : ℂ) * c k)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k : α i, ∑ l : α i, ∑ s : α i,
                star ((d l : ℂ) * c l) * star (U s l) * (U s k * ((d k : ℂ) * c k)) :=
              Finset.sum_comm
          _ = ∑ k : α i, ∑ l : α i, (∑ s : α i, star (U s l) * U s k) *
                (star ((d l : ℂ) * c l) * ((d k : ℂ) * c k)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · have horth := congrFun (congrFun hUU k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at horth
        change (∑ s : α i, star (U s k) * U s k) * _ = _
        rw [horth, one_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hc2 : star (c k) * c k = ((‖c k‖ : ℝ) : ℂ) ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        calc (d k : ℂ) * starRingEnd ℂ (c k) * ((d k : ℂ) * c k)
            = (d k : ℂ) ^ 2 * (star (c k) * c k) := by rw [Complex.star_def]; ring
          _ = (d k : ℂ) ^ 2 * ((‖c k‖ : ℝ) : ℂ) ^ 2 := by rw [hc2]
      · intro l _ hlk
        have horth := congrFun (congrFun hUU l) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hlk] at horth
        change (∑ s : α i, star (U s l) * U s k) * _ = 0
        rw [horth, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    exact_mod_cast hC
  have hquad_sum : (∑ s : α i, star (u s) * matOp i A u s).re =
      ∑ k : α i, d k * ‖c k‖ ^ 2 := by
    have hC : ∑ s : α i, star (u s) * matOp i A u s =
        ((∑ k : α i, d k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hmat_c, Finset.mul_sum]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsc : star (c k) = ∑ s : α i, star (u s) * U s k := by
        simp only [c, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h2 : ∑ s : α i, star (u s) * (U s k * ((d k : ℂ) * c k)) =
          (∑ s : α i, star (u s) * U s k) * ((d k : ℂ) * c k) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [h2, ← hsc]
      have hc2 : star (c k) * c k = ((‖c k‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [show star (c k) * ((d k : ℂ) * c k) = (d k : ℂ) * (star (c k) * c k) by ring, hc2,
        ← Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]
  unfold sNormSq sInner
  rw [hnorm_sum, Complex.re_ofReal_mul, hquad_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  have ⟨hd0, hd1⟩ := toHermMat_eigenvalues_bounds i hA k
  have hsq : d k ^ 2 ≤ d k := by nlinarith only [hd0, hd1]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖c k‖)

/-- For any positive contraction `A`, `0 ≤ λ ≤ 1/2` and unit `v`,
`‖2^(P/2) (Id - λ A) u‖₂² ≤ ‖3^(P/2) u‖₂²`,
i.e. `‖(Id - λ A) u‖₂² + ‖P (Id - λ A) u‖₂² ≤ ‖u‖₂² + 2 ‖P u‖₂²`. -/
lemma local_contr_deg_bound (i : ι) {A : α i → α i → ℝ} (hA : IsPosContr i A)
    {v : α i → ℂ} (hv : IsUnitSite i v) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2)
    (u : α i → ℂ) :
    sNormSq i (u - (lam : ℂ) • matOp i A u) +
      sNormSq i (sComplProj i v (u - (lam : ℂ) • matOp i A u)) ≤
    sNormSq i u + 2 * sNormSq i (sComplProj i v u) := by
  have hAnorm := hA.normSq_le_quad u
  have hAq0 := hA.quad_nonneg u
  have hsub_norm : ∀ x y : α i → ℂ,
      sNormSq i (x - y) = sNormSq i x + sNormSq i y - 2 * (sInner i x y).re := by
    intro x y
    have : x - y = x + (-1 : ℂ) • y := by ext s; simp [sub_eq_add_neg]
    rw [this, sNormSq_add, sNormSq_smul, sInner_smul_right]; simp; ring
  have h1 : sNormSq i (u - (lam : ℂ) • matOp i A u) ≤
      sNormSq i u + (lam ^ 2 - 2 * lam) * (sInner i u (matOp i A u)).re := by
    rw [hsub_norm, sNormSq_smul, sInner_smul_right, Complex.norm_real,
      Real.norm_of_nonneg hlam0, Complex.re_ofReal_mul]
    nlinarith
  have hPadd2 : ∀ x y : α i → ℂ, sNormSq i (x - y) ≤ 2 * sNormSq i x + 2 * sNormSq i y := by
    intro x y
    have h := sNormSq_add i x y
    rw [hsub_norm]; linarith [sNormSq_nonneg i (x + y)]
  have h2 : sNormSq i (sComplProj i v (u - (lam : ℂ) • matOp i A u)) ≤
      2 * sNormSq i (sComplProj i v u) + 2 * lam ^ 2 * (sInner i u (matOp i A u)).re := by
    have hPlin : sComplProj i v (u - (lam : ℂ) • matOp i A u) =
        sComplProj i v u - (lam : ℂ) • sComplProj i v (matOp i A u) := by
      unfold sComplProj sRankOne
      rw [sInner_sub_right, sInner_smul_right, sub_smul, mul_smul, smul_sub]
      abel
    rw [hPlin]
    refine (hPadd2 _ _).trans ?_
    rw [sNormSq_smul, Complex.norm_real, Real.norm_of_nonneg hlam0]
    have hPcontr := sComplProj_normSq_le i hv (matOp i A u)
    nlinarith
  have hdiff : 0 ≤ (2 * lam - 3 * lam ^ 2) * (sInner i u (matOp i A u)).re :=
    mul_nonneg (by nlinarith) hAq0
  linarith [h1, h2, hdiff]

/-- Tensorized contraction estimate. For `T = ⊗_i (Id - λ A_i)` with `A_i` positive contractions and `0 ≤ λ ≤ 1/2`,
`‖(Id - P(V, 8d)) T P(V, d) f‖₂ ≤ 2^(-4d) * 3^(d/2) * ‖f‖₂`. -/
lemma norm_high_deg_tensor_contr {V : ∀ i, α i → ℂ} (hV : IsUnitProd V)
    (A : ∀ i, α i → α i → ℝ) (hA : ∀ i, IsPosContr i (A i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2)
    (d : ℕ) (f : (∀ j, α j) → ℂ) :
    let T := fun g => Finset.univ.toList.foldr
      (fun i h => liftSite i (fun u => u - (lam : ℂ) • matOp i (A i) u) h) g
    pNorm (T (degProj V d f) - degProj V (8 * d) (T (degProj V d f))) ≤
      (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2) * pNorm f := by
  intro T
  -- Define single-site operators `D_t = [v] + √t P_v` (`t = 2` and `t = 3`)
  let D : ℝ → ∀ i, (α i → ℂ) → (α i → ℂ) := fun t i u =>
    sRankOne i (V i) u + (Real.sqrt t : ℂ) • sComplProj i (V i) u
  have hD_eq : ∀ t : ℝ, 0 < t → ∀ i u, D t i u = sExpProj i (Real.log t / 2) (V i) u := by
    intro t ht i u; unfold D sExpProj
    congr 2; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]; congr 1; ring
  have hD_smul : ∀ t : ℝ, ∀ i (c : ℂ) u, D t i (c • u) = c • D t i u := fun t i c u => by
    unfold D; rw [sRankOne_smul, sComplProj_smul, smul_add, smul_comm c]
  have hD_add : ∀ t : ℝ, ∀ i u v, D t i (u + v) = D t i u + D t i v := fun t i u v => by
    unfold D; rw [sRankOne_add, sComplProj_add, smul_add]; abel
  -- One-site operator inequality: ‖D₂ (Id - λ A) u‖² ≤ ‖D₃ u‖²
  have hsite : ∀ i (u : α i → ℂ),
      sNormSq i (D 2 i (u - (lam : ℂ) • matOp i (A i) u)) ≤ sNormSq i (D 3 i u) := by
    intro i u
    have hDnorm : ∀ t : ℝ, 0 ≤ t → ∀ w, sNormSq i (D t i w) =
        sNormSq i (sRankOne i (V i) w) + t * sNormSq i (sComplProj i (V i) w) := by
      intro t ht w
      have horth : sInner i (sRankOne i (V i) w) ((Real.sqrt t : ℂ) • sComplProj i (V i) w) = 0 :=
        by
        rw [sInner_smul_right]; unfold sRankOne
        rw [sInner_smul_left, show sInner i (V i) (sComplProj i (V i) w) = 0 by
          unfold sComplProj sRankOne; rw [sInner_sub_right, sInner_smul_right, sInner_self, hV i]
          simp]
        simp
      unfold D
      rw [sNormSq_add, horth, sNormSq_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht]
      simp
    rw [hDnorm 2 (by norm_num), hDnorm 3 (by norm_num)]
    have hd1 := sNormSq_decomp i (hV i) (u - (lam : ℂ) • matOp i (A i) u)
    have hd2 := sNormSq_decomp i (hV i) u
    have hl := local_contr_deg_bound i (hA i) (hV i) hlam0 hlam1 u
    linarith
  -- Tensorize by induction on the list of sites: ‖(⊗ D₂) T g‖² ≤ ‖(⊗ D₃) g‖²
  have htensor : ∀ (L : List ι) (hnd : L.Nodup) (g : (∀ j, α j) → ℂ),
      pNormSq (L.foldr (fun i h => liftSite i (D 2 i) h)
        (L.foldr (fun i h => liftSite i (fun u => u - (lam : ℂ) • matOp i (A i) u) h) g)) ≤
      pNormSq (L.foldr (fun i h => liftSite i (D 3 i) h) g) := by
    intro L hnd g
    induction L generalizing g with
    | nil => simp
    | cons i L ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      have hsub_s : ∀ j (c : ℂ) u, (c • u) - (lam : ℂ) • matOp j (A j) (c • u) =
          c • (u - (lam : ℂ) • matOp j (A j) u) := fun j c u => by
        rw [matOp_smul, smul_sub, smul_comm c]
      have hsub_a : ∀ j u v, (u + v) - (lam : ℂ) • matOp j (A j) (u + v) =
          (u - (lam : ℂ) • matOp j (A j) u) + (v - (lam : ℂ) • matOp j (A j) v) := fun j u v => by
        rw [matOp_add, smul_add]; abel
      -- Pull `D 2 i` past `L.foldr (Id - λ A)`
      have hpull : ∀ (M : List ι), i ∉ M → ∀ w,
          M.foldr (fun j h => liftSite j (D 2 j) h)
            (liftSite i (fun u => u - (lam : ℂ) • matOp i (A i) u) w) =
          liftSite i (fun u => u - (lam : ℂ) • matOp i (A i) u)
            (M.foldr (fun j h => liftSite j (D 2 j) h) w) := by
        intro M hi w; induction M with
        | nil => rfl
        | cons j M ihM =>
          simp only [List.mem_cons, not_or] at hi
          simp only [List.foldr_cons]
          rw [ihM hi.2,
            liftSite_comm (Ne.symm hi.1) (D 2 j) _ (hD_smul 2 j) (hD_add 2 j) (hsub_s i) (hsub_a i)]
      rw [hpull L hnd.1]
      -- Now apply `hsite i` fiberwise on coordinate `i`!
      let e : α i × (∀ j : {j : ι // j ≠ i}, α j.1) ≃ (∀ j, α j) :=
        { toFun := fun ⟨s, y⟩ j => if h : j = i then h ▸ s else y ⟨j, h⟩
          invFun := fun x => (x i, fun j => x j.1)
          left_inv := fun ⟨s, y⟩ => by apply Prod.ext <;> [simp; (funext ⟨j, hj⟩; simp [hj])]
          right_inv := fun x => by funext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*] }
      have hupd : ∀ (s : α i) (y : ∀ j : {j : ι // j ≠ i}, α j.1) (t : α i),
          Function.update (e (s, y)) i t = e (t, y) := fun s y t => by
        funext j; by_cases h : j = i <;> [subst h; skip] <;> simp [e, *]
      have hcard : prodCard α =
          (Fintype.card (α i) : ℝ) * ∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ) := by
        unfold prodCard
        rw [← Finset.mul_prod_erase Finset.univ (fun j =>
          (Fintype.card (α j) : ℝ)) (Finset.mem_univ i)]
        congr 1
        refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) (fun _ _ => rfl)
      have hfib : ∀ (R : (α i → ℂ) → (α i → ℂ)) (w : (∀ j, α j) → ℂ),
          pNormSq (liftSite i R w) =
          (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
            ∑ y : ∀ j : {j : ι // j ≠ i}, α j.1, sNormSq i (R (fun t => w (e (t, y)))) := by
        intro R w; unfold pNormSq sNormSq
        rw [← e.sum_comp, Fintype.sum_prod_type_right, hcard, mul_inv, mul_assoc, Finset.mul_sum]
        have hswap : ∀ y : ∀ j : {j : ι // j ≠ i}, α j.1,
            (Fintype.card (α i) : ℝ)⁻¹ * ((∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
              ∑ x, ‖liftSite i R w (e (x, y))‖ ^ 2) =
            (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
              ((Fintype.card (α i) : ℝ)⁻¹ * ∑ s, ‖R (fun t => w (e (t, y))) s‖ ^ 2) := fun y => by
          have hs : ∀ s, liftSite i R w (e (s, y)) = R (fun t => w (e (t, y))) s := fun s => by
            unfold liftSite
            rw [show (fun t => w (Function.update (e (s, y)) i t)) = fun t => w (e (t, y)) from
              funext fun t => by rw [hupd]]
            simp [e]
          simp_rw [hs]; ring
        simpa [Finset.mul_sum] using Finset.sum_congr rfl fun y _ => hswap y
      have hstep1 : pNormSq (liftSite i (D 2 i)
          (liftSite i (fun u => u - (lam : ℂ) • matOp i (A i) u)
            (L.foldr (fun j h => liftSite j (D 2 j) h)
              (L.foldr (fun j h => liftSite j (fun u => u - (lam : ℂ) • matOp j (A j) u) h) g)))) ≤
          pNormSq (liftSite i (D 3 i)
            (L.foldr (fun j h => liftSite j (D 2 j) h)
              (L.foldr (fun j h => liftSite j (fun u => u - (lam : ℂ) • matOp j (A j) u) h) g))) :=
                by
        rw [liftSite_comp, hfib, hfib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => hsite i _)
          (inv_nonneg.mpr (Finset.prod_nonneg (s := (Finset.univ : Finset {j : ι // j ≠ i}))
            fun j _ => Nat.cast_nonneg (Fintype.card (α j.1))))
      -- Pull `D 3 i` inside the `L` folds!
      have hpull3 : ∀ (M : List ι), i ∉ M → ∀ (R : ∀ j, (α j → ℂ) → (α j → ℂ)),
          (∀ j (c : ℂ) u, R j (c • u) = c • R j u) → (∀ j u v, R j (u + v) = R j u + R j v) →
          ∀ w, liftSite i (D 3 i) (M.foldr (fun j h => liftSite j (R j) h) w) =
            M.foldr (fun j h => liftSite j (R j) h) (liftSite i (D 3 i) w) := by
        intro M hi R hRs hRa w; induction M with
        | nil => rfl
        | cons j M ihM =>
          simp only [List.mem_cons, not_or] at hi; simp only [List.foldr_cons]
          rw [liftSite_comm hi.1 (D 3 i) (R j) (hD_smul 3 i) (hD_add 3 i) (hRs j) (hRa j), ihM hi.2]
      refine hstep1.trans ?_
      rw [hpull3 L hnd.1 (D 2) (hD_smul 2) (hD_add 2),
        hpull3 L hnd.1 (fun j u => u - (lam : ℂ) • matOp j (A j) u) hsub_s hsub_a]
      exact (ih hnd.2 (liftSite i (D 3 i) g)).trans_eq
        (hpull3 L hnd.1 (D 3) (hD_smul 3) (hD_add 3) g |> congrArg pNormSq).symm
  -- Convert `D 2` / `D 3` to `expDegOp` and compare on `degProj V`
  have hD_fold : ∀ t : ℝ, 0 < t → ∀ g,
      Finset.univ.toList.foldr (fun i h => liftSite i (D t i) h) g =
      expDegOp V (Real.log t / 2) g := by
    intro t ht g; unfold expDegOp
    refine foldr_liftSite_congr Finset.univ.toList _ _ (fun i _ => ?_) g
    funext h x; unfold liftSite
    exact congrFun (hD_eq t ht i _) (x i)
  have hbound_exp : pNormSq (expDegOp V (Real.log 2 / 2) (T (degProj V d f))) ≤
      pNormSq (expDegOp V (Real.log 3 / 2) (degProj V d f)) := by
    rw [← hD_fold 2 (by norm_num), ← hD_fold 3 (by norm_num)]
    exact htensor Finset.univ.toList (Finset.nodup_toList _) (degProj V d f)
  -- Upper bound RHS: ‖exp((log 3 / 2) N) P(V, d) f‖² ≤ 3^d * ‖f‖²
  have hrhs : pNormSq (expDegOp V (Real.log 3 / 2) (degProj V d f)) ≤
      (3 : ℝ) ^ d * pNormSq f := by
    have h1 := pNormSq_expDegOp_degProj hV (by positivity : 0 ≤ Real.log 3 / 2) d f
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [show (2 : ℝ) * (Real.log 3 / 2) * (d : ℝ) = (d : ℝ) * Real.log 3 by ring,
      mul_comm (d : ℝ) (Real.log 3), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.rpow_natCast]
  -- Lower bound LHS: ‖exp((log 2 / 2) N) w‖² ≥ 2^(8d) * ‖(Id - P(V, 8d)) w‖²
  have hlhs : (2 : ℝ) ^ (8 * d) *
    pNormSq (T (degProj V d f) - degProj V (8 * d) (T (degProj V d f))) ≤
      pNormSq (expDegOp V (Real.log 2 / 2) (T (degProj V d f))) := by
    set w := T (degProj V d f)
    have h1 : expDegOp V (Real.log 2 / 2) w =
        ∑ S : Finset ι, (Real.exp (Real.log 2 / 2 * (S.card : ℝ)) : ℂ) • projAt V S w := by
      conv_lhs => rw [← sum_projAt_eq V w]
      unfold expDegOp
      rw [foldr_liftSite_sum Finset.univ.toList _
        (fun i => sExpProj_smul i _ (V i)) (fun i => sExpProj_add i _ (V i))]
      exact Finset.sum_congr rfl fun S _ => expDegOp_projAt hV _ S w
    rw [h1, pNormSq_sum_orth _ _ fun S _ T' _ hST => by
      rw [pInner_smul_left, pInner_smul_right, projAt_orth hV hST]; simp]
    rw [pNormSq_sub_degProj hV, Finset.mul_sum]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 8 * d < S.card),
          (2 : ℝ) ^ (8 * d) * pNormSq (projAt V S w)
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 8 * d < S.card),
            pNormSq ((Real.exp (Real.log 2 / 2 * (S.card : ℝ)) : ℂ) • projAt V S w) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [pNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            ← Real.exp_nat_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pNormSq_nonneg _)
          have hpow : Real.exp ((2 : ℕ) * (Real.log 2 / 2 * (S.card : ℝ))) = (2 : ℝ) ^ S.card := by
            rw [show (2 : ℕ) * (Real.log 2 / 2 * (S.card : ℝ)) = Real.log 2 * (S.card : ℝ) by
              push_cast; ring, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
              Real.rpow_natCast]
          rw [hpow]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_filter.mp hS).2.le
      _ ≤ ∑ S : Finset ι,
            pNormSq ((Real.exp (Real.log 2 / 2 * (S.card : ℝ)) : ℂ) • projAt V S w) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => pNormSq_nonneg _
  have hsq : pNormSq (T (degProj V d f) - degProj V (8 * d) (T (degProj V d f))) ≤
      ((2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * pNormSq f := by
    have hcoeff : ((2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 =
        (3 : ℝ) ^ d / (2 : ℝ) ^ (8 * d) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show -(4 * (d : ℝ)) * (2 : ℕ) = -(8 * (d : ℝ)) by push_cast; ring,
        show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv, mul_comm]
      congr 2; exact_mod_cast (Real.rpow_natCast (2 : ℝ) (8 * d))
    rw [hcoeff, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [hlhs, hbound_exp, hrhs]
  rw [← pNorm_sq, ← pNorm_sq f, ← mul_pow] at hsq
  nlinarith only [hsq, pNorm_nonneg (T (degProj V d f) - degProj V (8 * d) (T (degProj V d f))),
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(4 * (d : ℝ)))).le
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((d : ℝ) / 2)).le) (pNorm_nonneg f)]

/-- Elementary Bernoulli inequality: `1 - ∏_{i ∈ s} (1 - a i) ≤
  ∑_{i ∈ s} a i` for `a i ∈ [0, 1]`. -/
lemma one_sub_prod_one_sub_le_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hp0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => by linarith [ha1 i (Finset.mem_insert_of_mem hi)]
    have hp1 : ∏ i ∈ s, (1 - a i) ≤ 1 := by
      have haux : ∀ t : Finset κ, t ⊆ insert j s → ∏ i ∈ t, (1 - a i) ≤ 1 := by
        intro t
        induction t using Finset.induction with
        | empty => intro _; simp
        | @insert k t hk iht =>
          intro hsub
          rw [Finset.prod_insert hk]
          have hkm : k ∈ insert j s := hsub (Finset.mem_insert_self k t)
          have h0k : 0 ≤ 1 - a k := by linarith [ha1 k hkm]
          have h1k : 1 - a k ≤ 1 := by linarith [ha0 k hkm]
          have htsub : t ⊆ insert j s := fun i hi => hsub (Finset.mem_insert_of_mem hi)
          have h0t : 0 ≤ ∏ i ∈ t, (1 - a i) :=
            Finset.prod_nonneg fun i hi => by linarith [ha1 i (htsub hi)]
          have h1t : ∏ i ∈ t, (1 - a i) ≤ 1 := iht htsub
          nlinarith only [h0k, h1k, h0t, h1t]
      exact haux s (Finset.subset_insert j s)
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hj0 := ha0 j (Finset.mem_insert_self j s)
    nlinarith

/-- Tensorized bound `(I - T)² ≤ I - T ≤ λ ∑_i A_i` for `T = ⊗_i (Id - λ A_i)`:
via simultaneous diagonalization of the commuting single-site positive contractions `A_i`. -/
lemma normSq_sub_tensor_le (A : ∀ i, α i → α i → ℝ) (hA : ∀ i, IsPosContr i (A i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (f : (∀ j, α j) → ℂ) :
    let T := Finset.univ.toList.foldr
      (fun i h => liftSite i (fun u => u - (lam : ℂ) • matOp i (A i) u) h) f
    pNormSq (f - T) ≤
      lam * ∑ i : ι, (pInner f (liftSite i (matOp i (A i)) f)).re := by
  intro T
  -- Diagonalize each single-site `A i` into unitary `U i` and eigenvalues `d i ∈ [0, 1]`
  let U : ∀ i, Matrix (α i) (α i) ℂ := fun i =>
    (toHermMat_isHermitian i (hA i).symm).eigenvectorUnitary
  let d : ∀ i, α i → ℝ := fun i => (toHermMat_isHermitian i (hA i).symm).eigenvalues
  have hd_bd : ∀ i k, 0 ≤ d i k ∧ d i k ≤ 1 := fun i k => toHermMat_eigenvalues_bounds i (hA i) k
  have hU_l : ∀ i, (U i)ᴴ * U i = 1 := fun i => Unitary.coe_star_mul_self _
  have hU_r : ∀ i, U i * (U i)ᴴ = 1 := fun i => Unitary.coe_mul_star_self _
  have hspec : ∀ i, toHermMat i (A i) = U i * Matrix.diagonal (fun k => (d i k : ℂ)) * (U i)ᴴ :=
    fun i => by have := (toHermMat_isHermitian i (hA i).symm).spectral_theorem
                rwa [Unitary.conjStarAlgAut_apply] at this
  -- Define tensor unitary change-of-basis `V_fwd` and `V_inv` as folds of `liftSite`
  let fwd1 : ∀ i, (α i → ℂ) → (α i → ℂ) := fun i u k => ∑ s : α i, star (U i s k) * u s
  let inv1 : ∀ i, (α i → ℂ) → (α i → ℂ) := fun i c s => ∑ k : α i, U i s k * c k
  have hfwd_s : ∀ i (c : ℂ) u, fwd1 i (c • u) = c • fwd1 i u := fun i c u => by
    funext k; simp only [fwd1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hfwd_a : ∀ i u v, fwd1 i (u + v) = fwd1 i u + fwd1 i v := fun i u v => by
    funext k; simp only [fwd1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hinv_s : ∀ i (c : ℂ) u, inv1 i (c • u) = c • inv1 i u := fun i c u => by
    funext s; simp only [inv1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hinv_a : ∀ i u v, inv1 i (u + v) = inv1 i u + inv1 i v := fun i u v => by
    funext s; simp only [inv1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hfwd_iso : ∀ i u, sNormSq i (fwd1 i u) = sNormSq i u := fun i u => by
    unfold sNormSq; congr 1
    have hC : ((∑ k : α i, ‖fwd1 i u k‖ ^ 2 : ℝ) : ℂ) = ((∑ s : α i, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have h1 : ∀ k, ((‖fwd1 i u k‖ : ℝ) : ℂ) ^ 2 = star (fwd1 i u k) * fwd1 i u k := fun k => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hC' : ∑ k : α i, ((‖fwd1 i u k‖ : ℝ) : ℂ) ^ 2 = ∑ s : α i, ((‖u s‖ : ℝ) : ℂ) ^ 2 := by
        simp_rw [h1, fwd1, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : ∑ s, ∑ k, ∑ t, (U i s k * star (u s)) * (star (U i t k) * u t) =
            ∑ s, ∑ t, (∑ k, U i s k * star (U i t k)) * (star (u s) * u t) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hswap]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s]
        · have h := congrFun (congrFun (hU_r i) s) s
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
          change (∑ k, U i s k * star (U i s k)) * _ = _
          rw [h, one_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        · intro t _ hts
          have h := congrFun (congrFun (hU_r i) s) t
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply_ne hts.symm] at h
          change (∑ k, U i s k * star (U i t k)) * _ = 0
          rw [h, zero_mul]
        · intro h; exact absurd (Finset.mem_univ s) h
      simpa only [Complex.ofReal_pow] using hC'
    exact_mod_cast hC
  -- `fwd1 i` diagonalizes `matOp i (A i)`
  have hfwd_diag : ∀ i u k, fwd1 i (matOp i (A i) u) k = (d i k : ℂ) * fwd1 i u k := by
    intro i u k
    unfold fwd1 matOp
    change ∑ s, star (U i s k) * ∑ t, toHermMat i (A i) s t * u t = _
    rw [hspec i]
    have hmul : (U i)ᴴ * (U i * Matrix.diagonal (fun j => (d i j : ℂ)) * (U i)ᴴ) =
        Matrix.diagonal (fun j => (d i j : ℂ)) * (U i)ᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_l i, Matrix.one_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have heq : ∀ t, ∑ s, star (U i s k) * ((U i * Matrix.diagonal (fun j =>
      (d i j : ℂ)) * (U i)ᴴ) s t * u t) =
        ((U i)ᴴ * (U i * Matrix.diagonal (fun j => (d i j : ℂ)) * (U i)ᴴ)) k t * u t := by
      intro t
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def]; ring
    simp_rw [heq, hmul]
    simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun t _ => by ring
  -- Fold `fwd1` over all coordinates
  let c : (∀ j, α j) → ℂ := Finset.univ.toList.foldr (fun i h => liftSite i (fwd1 i) h) f
  -- Helper: folding `fwd1` is an isometry
  have hfold_iso : ∀ (L : List ι) (g : (∀ j, α j) → ℂ),
      pNormSq (L.foldr (fun i h => liftSite i (fwd1 i) h) g) = pNormSq g := by
    intro L g; induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldr_cons]
      have hstep : ∀ w : (∀ j, α j) → ℂ, pNormSq (liftSite i (fwd1 i) w) = pNormSq w := by
        intro w
        let e : α i × (∀ j : {j : ι // j ≠ i}, α j.1) ≃ (∀ j, α j) :=
          { toFun := fun ⟨s, y⟩ j => if h : j = i then h ▸ s else y ⟨j, h⟩
            invFun := fun x => (x i, fun j => x j.1)
            left_inv := fun ⟨s, y⟩ => by apply Prod.ext <;> [simp; (funext ⟨j, hj⟩; simp [hj])]
            right_inv := fun x => by funext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*] }
        have hupd : ∀ (s : α i) (y : ∀ j : {j : ι // j ≠ i}, α j.1) (t : α i),
            Function.update (e (s, y)) i t = e (t, y) := fun s y t => by
          funext j; by_cases h : j = i <;> [subst h; skip] <;> simp [e, *]
        have hcard : prodCard α =
            (Fintype.card (α i) : ℝ) * ∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ) := by
          unfold prodCard
          rw [← Finset.mul_prod_erase Finset.univ (fun j =>
            (Fintype.card (α j) : ℝ)) (Finset.mem_univ i)]
          congr 1
          refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) (fun _ _ =>
              rfl)
        have hfib : ∀ h : (∀ j, α j) → ℂ,
            pNormSq h = (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
              ∑ y : ∀ j : {j : ι // j ≠ i}, α j.1, sNormSq i (fun s => h (e (s, y))) := by
          intro h; unfold pNormSq sNormSq
          rw [← e.sum_comp, Fintype.sum_prod_type_right, hcard, mul_inv, mul_assoc, Finset.mul_sum]
          have hswap : ∀ y : ∀ j : {j : ι // j ≠ i}, α j.1,
              (Fintype.card (α i) : ℝ)⁻¹ * ((∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
                ∑ x, ‖h (e (x, y))‖ ^ 2) =
              (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ *
                ((Fintype.card (α i) : ℝ)⁻¹ * ∑ s, ‖h (e (s, y))‖ ^ 2) := fun _ => by ring
          simpa [Finset.mul_sum] using Finset.sum_congr rfl fun y _ => hswap y
        rw [hfib, hfib]; congr 1; refine Finset.sum_congr rfl fun y _ => ?_
        have hs : (fun s => liftSite i (fwd1 i) w (e (s, y))) = fwd1 i (fun t => w (e (t, y))) := by
          funext s; unfold liftSite
          rw [show (fun t => w (Function.update (e (s, y)) i t)) = fun t => w (e (t, y)) from
            funext fun t => by rw [hupd]]; simp [e]
        rw [hs, hfwd_iso]
      rw [hstep, ih]
  -- Helper: folding `fwd1` preserves inner product
  have hfold_inner : ∀ (L : List ι) (g h : (∀ j, α j) → ℂ),
      pInner (L.foldr (fun i w => liftSite i (fwd1 i) w) g)
             (L.foldr (fun i w => liftSite i (fwd1 i) w) h) = pInner g h := by
    intro L g h
    have hpol : ∀ x y : (∀ j, α j) → ℂ,
        4 * pInner x y =
          (pNormSq (x + y) : ℂ) - (pNormSq (x - y) : ℂ) +
          Complex.I *
            ((pNormSq (x + (-Complex.I) • y) : ℂ) - (pNormSq (x - (-Complex.I) • y) : ℂ)) := by
      intro x y
      have h1 := pNormSq_add x y
      have h2 := pNormSq_sub x y
      have h3 := pNormSq_add x ((-Complex.I) • y)
      have h4 := pNormSq_sub x ((-Complex.I) • y)
      rw [pInner_smul_right] at h3 h4
      have him : ((-Complex.I) * pInner x y).re = (pInner x y).im := by simp [Complex.mul_re]
      rw [him] at h3 h4
      have hre : (pNormSq (x + y) : ℂ) - (pNormSq (x - y) : ℂ) = 4 * ((pInner x y).re : ℂ) := by
        have : pNormSq (x + y) - pNormSq (x - y) = 4 * (pInner x y).re := by linarith
        exact_mod_cast this
      have himc : (pNormSq (x + (-Complex.I) • y) : ℂ) - (pNormSq (x - (-Complex.I) • y) : ℂ) =
          4 * ((pInner x y).im : ℂ) := by
        have : pNormSq (x + (-Complex.I) • y) - pNormSq (x - (-Complex.I) • y) =
            4 * (pInner x y).im := by linarith
        exact_mod_cast this
      rw [hre, himc]
      have := Complex.re_add_im (pInner x y)
      linear_combination -4 * this
    have hfl : ∀ (a : ℂ) x y,
        L.foldr (fun i w => liftSite i (fwd1 i) w) (x + a • y) =
        L.foldr (fun i w => liftSite i (fwd1 i) w) x +
        a • L.foldr (fun i w => liftSite i (fwd1 i) w) y := by
      intro a x y; induction L with
      | nil => rfl
      | cons i L ih =>
        simp only [List.foldr_cons, ih]
        funext z; unfold liftSite
        set fx : α i → ℂ := fun s =>
          L.foldr (fun i w => liftSite i (fwd1 i) w) x (Function.update z i s)
        set fy : α i → ℂ := fun s =>
          L.foldr (fun i w => liftSite i (fwd1 i) w) y (Function.update z i s)
        have ha := congrFun (hfwd_a i fx (a • fy)) (z i)
        have hs := congrFun (hfwd_s i a fy) (z i)
        change fwd1 i (fx + a • fy) (z i) = _
        rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]; rfl
    have hfl_sub : ∀ x y,
        L.foldr (fun i w => liftSite i (fwd1 i) w) (x - y) =
        L.foldr (fun i w => liftSite i (fwd1 i) w) x -
        L.foldr (fun i w => liftSite i (fwd1 i) w) y := by
      intro x y
      have := hfl (-1) x y
      simpa [sub_eq_add_neg] using this
    have h4 : 4 * pInner (L.foldr (fun i w => liftSite i (fwd1 i) w) g)
        (L.foldr (fun i w => liftSite i (fwd1 i) w) h) = 4 * pInner g h := by
      rw [hpol, hpol]
      have ha1 := hfl 1 g h; simp only [one_smul] at ha1
      have ha2 := hfl_sub g h
      have ha3 := hfl (-Complex.I) g h
      have ha4 : L.foldr (fun i w => liftSite i (fwd1 i) w) (g - (-Complex.I) • h) =
          L.foldr (fun i w => liftSite i (fwd1 i) w) g -
          (-Complex.I) • L.foldr (fun i w => liftSite i (fwd1 i) w) h := by
        have := hfl Complex.I g h; simpa [sub_eq_add_neg] using this
      rw [← ha1, ← ha2, ← ha3, ← ha4, hfold_iso, hfold_iso, hfold_iso, hfold_iso]
    linear_combination h4 / 4
  -- `fwd` maps `T` to pointwise multiplication by `∏ i, (1 - λ d i (k i))`
  have hfwd_T : Finset.univ.toList.foldr (fun i w => liftSite i (fwd1 i) w) T =
      fun k => (∏ i : ι, (1 - lam * d i (k i)) : ℝ) * c k := by
    have hcomp : Finset.univ.toList.foldr (fun i w => liftSite i (fwd1 i) w) T =
        Finset.univ.toList.foldr (fun i w =>
          liftSite i (fun u s => ((1 - lam * d i s : ℝ) : ℂ) * fwd1 i u s) w) f := by
      dsimp only [T]
      rw [foldr_liftSite_compose Finset.univ.toList (Finset.nodup_toList _) _ _ hfwd_s hfwd_a
        (fun i a u => by rw [matOp_smul, smul_sub, smul_comm a])
        (fun i u v => by rw [matOp_add, smul_add]; abel)]
      refine foldr_liftSite_congr Finset.univ.toList _ _ (fun i _ => ?_) f
      funext w x; unfold liftSite
      have : ∀ u s, fwd1 i (u - (lam : ℂ) • matOp i (A i) u) s =
          ((1 - lam * d i s : ℝ) : ℂ) * fwd1 i u s := by
        intro u s
        have hfsub : fwd1 i (u - (lam : ℂ) • matOp i (A i) u) =
            fwd1 i u - (lam : ℂ) • fwd1 i (matOp i (A i) u) := by
          have ha := hfwd_a i u (-(lam : ℂ) • matOp i (A i) u)
          have hs := hfwd_s i (-(lam : ℂ)) (matOp i (A i) u)
          rw [sub_eq_add_neg, show -((lam : ℂ) • matOp i (A i) u) =
            (-(lam : ℂ)) • matOp i (A i) u by simp,
            ha, hs, neg_smul, ← sub_eq_add_neg]
        rw [hfsub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfwd_diag]
        push_cast; ring
      exact this _ (x i)
    rw [hcomp]
    have hdiag_pull : ∀ (L : List ι) (hnd : L.Nodup) (g : (∀ j, α j) → ℂ),
        L.foldr (fun i w => liftSite i (fun u s => ((1 - lam * d i s : ℝ) : ℂ) * fwd1 i u s) w) g =
        fun k => (L.map fun i => ((1 - lam * d i (k i) : ℝ) : ℂ)).prod *
          L.foldr (fun i w => liftSite i (fwd1 i) w) g k := by
      intro L hnd g; induction L with
      | nil => funext k; simp
      | cons i L ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih hnd.2]
        funext k; unfold liftSite
        have hconst : (fun s => (L.map fun j =>
            ((1 - lam * d j (Function.update k i s j) : ℝ) : ℂ)).prod *
            L.foldr (fun j w => liftSite j (fwd1 j) w) g (Function.update k i s)) =
          (L.map fun j => ((1 - lam * d j (k j) : ℝ) : ℂ)).prod •
            (fun s => L.foldr (fun j w => liftSite j (fwd1 j) w) g (Function.update k i s)) := by
          funext s; simp only [Pi.smul_apply, smul_eq_mul]
          congr 1; congr 1
          exact List.map_congr_left fun j hj => by
            have hji : j ≠ i := fun h => hnd.1 (by subst h; exact hj)
            rw [Function.update_of_ne hji]
        change ((1 - lam * d i (k i) : ℝ) : ℂ) * fwd1 i (fun s => (L.map fun j =>
            ((1 - lam * d j (Function.update k i s j) : ℝ) : ℂ)).prod *
            L.foldr (fun j w => liftSite j (fwd1 j) w) g (Function.update k i s)) (k i) = _
        rw [hconst, hfwd_s]; simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc]; rfl
    rw [hdiag_pull Finset.univ.toList (Finset.nodup_toList _) f]
    funext k
    congr 1
    rw [show (Finset.univ.toList.map fun i => ((1 - lam * d i (k i) : ℝ) : ℂ)).prod =
      ∏ i : ι, ((1 - lam * d i (k i) : ℝ) : ℂ) by
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList]; rfl]
    rw [← Complex.ofReal_prod]
  -- `fwd` maps `liftSite i (matOp i (A i)) f` to `k ↦ d i (k i) * c k`
  have hfwd_Ai : ∀ i : ι,
      Finset.univ.toList.foldr (fun j w => liftSite j (fwd1 j) w) (liftSite i (matOp i (A i)) f) =
      fun k => (d i (k i) : ℂ) * c k := by
    intro i
    have hpull : ∀ (L : List ι) (hnd : L.Nodup) (g : (∀ j, α j) → ℂ), i ∈ L →
        L.foldr (fun j w => liftSite j (fwd1 j) w) (liftSite i (matOp i (A i)) g) =
        fun k => (d i (k i) : ℂ) * (L.foldr (fun j w => liftSite j (fwd1 j) w) g k) := by
      intro L hnd g hmem; induction L with
      | nil => cases hmem
      | cons j L ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hnot : i ∉ L := hnd.1
          have hcomm : L.foldr (fun j w => liftSite j (fwd1 j) w) (liftSite i (matOp i (A i)) g) =
              liftSite i (matOp i (A i)) (L.foldr (fun j w => liftSite j (fwd1 j) w) g) := by
            have haux : ∀ M : List ι, i ∉ M →
                M.foldr (fun j w => liftSite j (fwd1 j) w) (liftSite i (matOp i (A i)) g) =
                liftSite i (matOp i (A i)) (M.foldr (fun j w => liftSite j (fwd1 j) w) g) := by
              intro M; induction M with
              | nil => intro _; rfl
              | cons m M ihM =>
                intro hni
                have him : i ≠ m := fun h => hni (by simp [h])
                have hnotM : i ∉ M := fun h => hni (by simp [h])
                simp only [List.foldr_cons]
                rw [ihM hnotM, liftSite_comm him.symm (fwd1 m) (matOp i (A i))
                  (hfwd_s m) (hfwd_a m) (matOp_smul i _) (matOp_add i _)]
            exact haux L hnot
          rw [hcomm]; funext k; unfold liftSite
          simp only [Function.update_idem, Function.update_self]
          exact hfwd_diag i (fun s =>
            L.foldr (fun j w => liftSite j (fwd1 j) w) g (Function.update k i s)) (k i)
        · have hji : i ≠ j := fun h => hnd.1 (h ▸ hmem')
          rw [ih hnd.2 hmem']
          funext k; unfold liftSite
          have hconst : (fun s => (d i (Function.update k j s i) : ℂ) *
              L.foldr (fun m w => liftSite m (fwd1 m) w) g (Function.update k j s)) =
            (d i (k i) : ℂ) • (fun s => L.foldr (fun m w => liftSite m (fwd1 m) w) g
              (Function.update k j s)) := by
            funext s; simp [Function.update_of_ne hji]
          change fwd1 j (fun s => (d i (Function.update k j s i) : ℂ) *
            L.foldr (fun m w => liftSite m (fwd1 m) w) g (Function.update k j s)) (k j) = _
          rw [hconst, hfwd_s]; simp only [Pi.smul_apply, smul_eq_mul]; rfl
    exact hpull Finset.univ.toList (Finset.nodup_toList _) f
      (Finset.mem_toList.mpr (Finset.mem_univ i))
  -- Compare in the eigenbasis!
  have hlhs : pNormSq (f - T) =
      (prodCard α)⁻¹ * ∑ k : ∀ j, α j, (1 - ∏ i : ι, (1 - lam * d i (k i))) ^ 2 * ‖c k‖ ^ 2 := by
    rw [← hfold_iso Finset.univ.toList (f - T)]
    have hfl_sub : Finset.univ.toList.foldr (fun i w => liftSite i (fwd1 i) w) (f - T) =
        c - fun k => (∏ i : ι, (1 - lam * d i (k i)) : ℝ) * c k := by
      rw [← hfwd_T]
      suffices h : ∀ (L : List ι) x y,
          L.foldr (fun i w => liftSite i (fwd1 i) w) (x - y) =
          L.foldr (fun i w => liftSite i (fwd1 i) w) x -
          L.foldr (fun i w => liftSite i (fwd1 i) w) y from h Finset.univ.toList f T
      intro L x y; induction L with
      | nil => rfl
      | cons i L ih =>
        simp only [List.foldr_cons, ih]; funext z; unfold liftSite
        set fx := fun s => L.foldr (fun i w => liftSite i (fwd1 i) w) x (Function.update z i s)
        set fy := fun s => L.foldr (fun i w => liftSite i (fwd1 i) w) y (Function.update z i s)
        have ha := hfwd_a i fx ((-1 : ℂ) • fy)
        have hs := hfwd_s i (-1) fy
        have hsub : fx - fy = fx + (-1 : ℂ) • fy := by funext s; simp [sub_eq_add_neg]
        change fwd1 i (fx - fy) (z i) = fwd1 i fx (z i) - fwd1 i fy (z i)
        rw [hsub, ha, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfl_sub]; unfold pNormSq; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply]
    rw [show c k - ((∏ i : ι, (1 - lam * d i (k i)) : ℝ) : ℂ) * c k =
      ((1 - ∏ i : ι, (1 - lam * d i (k i)) : ℝ) : ℂ) * c k by push_cast; ring,
      norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hrhs : lam * ∑ i : ι, (pInner f (liftSite i (matOp i (A i)) f)).re =
      (prodCard α)⁻¹ * ∑ k : ∀ j, α j, (∑ i : ι, lam * d i (k i)) * ‖c k‖ ^ 2 := by
    have hterm : ∀ i : ι, (pInner f (liftSite i (matOp i (A i)) f)).re =
        (prodCard α)⁻¹ * ∑ k : ∀ j, α j, d i (k i) * ‖c k‖ ^ 2 := by
      intro i
      rw [← hfold_inner Finset.univ.toList f (liftSite i (matOp i (A i)) f), hfwd_Ai i]
      unfold pInner; rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star (c k) * ((d i (k i) : ℂ) * c k) =
        ((d i (k i) : ℂ)) * (star (c k) * c k) by ring,
        Complex.star_def, mul_comm (starRingEnd ℂ (c k)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    calc lam * ∑ i : ι, (pInner f (liftSite i (matOp i (A i)) f)).re
        = lam * ∑ i : ι, (prodCard α)⁻¹ * ∑ k : ∀ j, α j, d i (k i) * ‖c k‖ ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ => hterm i
      _ = (prodCard α)⁻¹ * ∑ i : ι, ∑ k : ∀ j, α j, lam * d i (k i) * ‖c k‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = (prodCard α)⁻¹ * ∑ k : ∀ j, α j, (∑ i : ι, lam * d i (k i)) * ‖c k‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    ?_) (inv_nonneg.mpr prodCard_pos.le)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  set t := 1 - ∏ i : ι, (1 - lam * d i (k i))
  have ha0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ lam * d i (k i) := fun i _ =>
    mul_nonneg hlam0 (hd_bd i (k i)).1
  have ha1 : ∀ i ∈ (Finset.univ : Finset ι), lam * d i (k i) ≤ 1 := fun i _ =>
    (mul_le_mul_of_nonneg_left (hd_bd i (k i)).2 hlam0).trans (by linarith)
  have ht0 : 0 ≤ t := by
    have : ∏ i ∈ (Finset.univ : Finset ι), (1 - lam * d i (k i)) ≤ 1 := by
      clear ha0 ha1; induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj]
        have h0j : 0 ≤ 1 - lam * d j (k j) := by
          have := mul_le_mul_of_nonneg_left (hd_bd j (k j)).2 hlam0; linarith
        have h1j : 1 - lam * d j (k j) ≤ 1 := by
          have := mul_nonneg hlam0 (hd_bd j (k j)).1; linarith
        have h0s : 0 ≤ ∏ i ∈ s, (1 - lam * d i (k i)) :=
          Finset.prod_nonneg fun i _ => by
            have := mul_le_mul_of_nonneg_left (hd_bd i (k i)).2 hlam0; linarith
        nlinarith only [h0j, h1j, h0s, ih]
    linarith
  have ht1 : t ≤ 1 := by
    have : 0 ≤ ∏ i : ι, (1 - lam * d i (k i)) :=
      Finset.prod_nonneg fun i hi => by linarith [ha1 i hi]
    linarith
  calc t ^ 2 ≤ t := by nlinarith
    _ ≤ ∑ i : ι, lam * d i (k i) := one_sub_prod_one_sub_le_sum Finset.univ _ ha0 ha1

/-- Energy inequality for `T = ⊗_i (Id - λ A_i)`:
`∑_i ⟨x, A_i x⟩ ≤ 2 S(V) + 2 ∑_i ‖P_{V_i} x‖₂²` for any unit product `V` and unit/arbitrary `x`. -/
lemma sum_quad_le_two_S_add_deg {V : ∀ i, α i → ℂ} (hV : IsUnitProd V)
    (A : ∀ i, α i → α i → ℝ) (hA : ∀ i, IsPosContr i (A i))
    (x : (∀ j, α j) → ℂ) :
    ∑ i : ι, (pInner x (liftSite i (matOp i (A i)) x)).re ≤
      2 * (∑ i : ι, (sInner i (V i) (matOp i (A i) (V i))).re) * pNormSq x +
      2 * ∑ i : ι, pNormSq (siteCompl V i x) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Fiber over coordinates other than `i`
  let e : α i × (∀ j : {j : ι // j ≠ i}, α j.1) ≃ (∀ j, α j) :=
    { toFun := fun ⟨s, y⟩ j => if h : j = i then h ▸ s else y ⟨j, h⟩
      invFun := fun z => (z i, fun j => z j.1)
      left_inv := fun ⟨s, y⟩ => by apply Prod.ext <;> [simp; (funext ⟨j, hj⟩; simp [hj])]
      right_inv := fun z => by funext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*] }
  have hupd : ∀ (s : α i) (y : ∀ j : {j : ι // j ≠ i}, α j.1) (t : α i),
      Function.update (e (s, y)) i t = e (t, y) := fun s y t => by
    funext j; by_cases h : j = i <;> [subst h; skip] <;> simp [e, *]
  have hcard : prodCard α =
      (Fintype.card (α i) : ℝ) * ∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ) := by
    unfold prodCard
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (Fintype.card (α j) : ℝ)) (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) (fun _ _ => rfl)
  set w : ℝ := (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹
  have hw0 : 0 ≤ w :=
    inv_nonneg.mpr (Finset.prod_nonneg fun (_ : {j : ι // j ≠ i}) _ => Nat.cast_nonneg (α := ℝ) _)
  have hfib_n : ∀ h : (∀ j, α j) → ℂ,
      pNormSq h = w * ∑ y, sNormSq i (fun s => h (e (s, y))) := by
    intro h; unfold pNormSq sNormSq
    rw [← e.sum_comp, Fintype.sum_prod_type_right, hcard, mul_inv,
      mul_comm ((Fintype.card (α i) : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
  have hfib_q : (pInner x (liftSite i (matOp i (A i)) x)).re =
      w * ∑ y, (sInner i (fun s => x (e (s, y))) (matOp i (A i) (fun s => x (e (s, y))))).re := by
    unfold pInner sInner
    rw [← e.sum_comp, Fintype.sum_prod_type_right, hcard, mul_inv,
      mul_comm ((Fintype.card (α i) : ℝ)⁻¹)]
    rw [show (∏ j : {j : ι // j ≠ i}, (Fintype.card (α j.1) : ℝ))⁻¹ = w from rfl]
    push_cast
    rw [mul_assoc, Finset.mul_sum]
    have hswap : ∀ y : ∀ j : {j : ι // j ≠ i}, α j.1,
        (w : ℂ) *
          (((Fintype.card (α i) : ℝ) : ℂ)⁻¹ * ∑ s, star (x (e (s, y))) *
            liftSite i (matOp i (A i)) x (e (s, y))) =
        (w : ℂ) *
          (((Fintype.card (α i) : ℝ) : ℂ)⁻¹ * ∑ s, star (x (e (s, y))) * matOp i (A i) (fun t =>
            x (e (t, y))) s) :=
      fun y => by
        congr 2; refine Finset.sum_congr rfl fun s _ => ?_
        congr 1; unfold liftSite
        rw [show (fun t => x (Function.update (e (s, y)) i t)) = fun t => x (e (t, y)) from
          funext fun t => by rw [hupd]]; simp [e]
    have hsum_eq : ∀ y : ∀ j : {j : ι // j ≠ i}, α j.1,
        ∑ s, star (x (e (s, y))) * liftSite i (matOp i (A i)) x (e (s, y)) =
        ∑ s, star (x (e (s, y))) * matOp i (A i) (fun t => x (e (t, y))) s :=
      fun y => Finset.sum_congr rfl fun s _ => by
        congr 1; unfold liftSite
        rw [show (fun t => x (Function.update (e (s, y)) i t)) = fun t => x (e (t, y)) from
          funext fun t => by rw [hupd]]; simp [e]
    simp_rw [hsum_eq]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
  have hfib_c : pNormSq (siteCompl V i x) =
      w * ∑ y, sNormSq i (sComplProj i (V i) (fun s => x (e (s, y)))) := by
    rw [hfib_n]; congr 1; refine Finset.sum_congr rfl fun y _ => congrArg _ (funext fun s => ?_)
    unfold siteCompl liftSite
    rw [show (fun t => x (Function.update (e (s, y)) i t)) = fun t => x (e (t, y)) from
      funext fun t => by rw [hupd]]; simp [e]
  rw [hfib_q, hfib_n x, hfib_c]
  rw [show 2 * (sInner i (V i) (matOp i (A i) (V i))).re * (w * ∑ y, sNormSq i (fun s =>
    x (e (s, y)))) +
      2 * (w * ∑ y, sNormSq i (sComplProj i (V i) (fun s => x (e (s, y))))) =
    w * ∑ y, (2 * (sInner i (V i) (matOp i (A i) (V i))).re * sNormSq i (fun s => x (e (s, y))) +
      2 * sNormSq i (sComplProj i (V i) (fun s => x (e (s, y))))) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hw0
  -- One-site inequality: ⟨u, A u⟩ ≤ 2 ⟨v, A v⟩ ‖u‖² + 2 ‖P_v u‖²
  set u : α i → ℂ := fun s => x (e (s, y))
  set a : ℂ := sInner i (V i) u
  set r : α i → ℂ := sComplProj i (V i) u
  have hu_eq : u = a • V i + r := by unfold r sComplProj sRankOne a; abel
  have hqa : ∀ y₁ y₂ : α i → ℂ,
      (sInner i (y₁ + y₂) (matOp i (A i) (y₁ + y₂))).re ≤
      2 * (sInner i y₁ (matOp i (A i) y₁)).re + 2 * (sInner i y₂ (matOp i (A i) y₂)).re := by
    intro y₁ y₂
    have hnn := (hA i).quad_nonneg (y₁ - y₂)
    have hadd : ∀ p q : α i → ℂ, (sInner i (p + q) (matOp i (A i) (p + q))).re =
        (sInner i p (matOp i (A i) p)).re + (sInner i q (matOp i (A i) q)).re +
        2 * (sInner i p (matOp i (A i) q)).re := by
      intro p q
      have hadd_l : ∀ (c d e : α i → ℂ), sInner i (c + d) e = sInner i c e + sInner i d e := by
        intro c d e; unfold sInner; rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun s _ => by simp [star_add, add_mul]
      rw [matOp_add, hadd_l, sInner_add_right, sInner_add_right]
      have hsym : (sInner i q (matOp i (A i) p)).re = (sInner i p (matOp i (A i) q)).re := by
        rw [← matOp_self_adj i (hA i).symm, ← sInner_conj_symm, Complex.star_def, Complex.conj_re]
      simp only [Complex.add_re, hsym]; ring
    have hsub : (sInner i (y₁ - y₂) (matOp i (A i) (y₁ - y₂))).re =
        (sInner i y₁ (matOp i (A i) y₁)).re + (sInner i y₂ (matOp i (A i) y₂)).re -
        2 * (sInner i y₁ (matOp i (A i) y₂)).re := by
      have : y₁ - y₂ = y₁ + (-1 : ℂ) • y₂ := by ext s; simp [sub_eq_add_neg]
      rw [this, hadd]
      have hcr : sInner i y₁ (matOp i (A i) ((-1 : ℂ) • y₂)) = -sInner i y₁ (matOp i (A i) y₂) := by
        rw [matOp_smul, sInner_smul_right]; ring
      have h1 : sInner i ((-1 : ℂ) • y₂) (matOp i (A i) ((-1 : ℂ) • y₂)) =
          sInner i y₂ (matOp i (A i) y₂) := by
        unfold sInner; simp only [matOp_smul, Pi.smul_apply, smul_eq_mul,
          star_neg, neg_mul, one_mul, mul_neg, neg_neg]
      rw [h1, hcr]; simp; ring
    linarith [hadd y₁ y₂, hsub, hnn]
  have h1 : (sInner i u (matOp i (A i) u)).re ≤
      2 * (sInner i (a • V i) (matOp i (A i) (a • V i))).re +
      2 * (sInner i r (matOp i (A i) r)).re := by
    conv_lhs => rw [hu_eq]
    exact hqa _ _
  have h2 : (sInner i (a • V i) (matOp i (A i) (a • V i))).re =
      ‖a‖ ^ 2 * (sInner i (V i) (matOp i (A i) (V i))).re := by
    rw [matOp_smul]
    unfold sInner; simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    have : ∀ s, (star a * star (V i s)) * (a * matOp i (A i) (V i) s) =
        ((‖a‖ ^ 2 : ℝ) : ℂ) * (star (V i s) * matOp i (A i) (V i) s) := fun s => by
      have ha2 : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination (star (V i s) * matOp i (A i) (V i) s) * ha2
    simp_rw [this, ← Finset.mul_sum]
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have h3 : ‖a‖ ^ 2 ≤ sNormSq i u := by
    have := sNormSq_decomp i (hV i) u
    rw [sRankOne_normSq i (hV i)] at this
    linarith [sNormSq_nonneg i (sComplProj i (V i) u)]
  have h4 : (sInner i r (matOp i (A i) r)).re ≤ sNormSq i r := (hA i).quad_le r
  have hv0 : 0 ≤ (sInner i (V i) (matOp i (A i) (V i))).re := (hA i).quad_nonneg (V i)
  nlinarith

end ProductL2

end BinarySteps.Multiscale

namespace BinarySteps.Bridge

open Finset BinarySteps BinarySteps.Averaging BinarySteps.Multiscale

set_option autoImplicit false

/-- `Entropy.phaseProd` and `Multiscale.phaseProd` are identical. -/
theorem phaseProd_signEntropy_eq_multiscale {n : ℕ} (u : Fin n → ZMod 3 → ℂ)
    (x : Fin n → ZMod 3) :
    BinarySteps.Entropy.phaseProd u x = BinarySteps.Multiscale.phaseProd u x :=
  rfl

/-- `Entropy.condExp` and `Multiscale.condExp` coincide. -/
theorem condExp_signEntropy_eq_multiscale {n : ℕ} (I : Finset (Fin n))
    (f : (Fin n → ZMod 3) → ℂ) (x : Fin n → ZMod 3) :
    BinarySteps.Entropy.condExp I f x = BinarySteps.Multiscale.condExp I f x := by
  unfold BinarySteps.Entropy.condExp BinarySteps.Multiscale.condExp
  rw [Finset.compl_eq_univ_sdiff, Finset.sum_filter]

/-- `Entropy.decayEnergy` and `Multiscale.decayEnergy` coincide. -/
theorem decayEnergy_signEntropy_eq_multiscale {n : ℕ} (f : (Fin n → ZMod 3) → ℂ)
    (u : Fin n → ZMod 3 → ℂ) :
    BinarySteps.Entropy.decayEnergy f u = BinarySteps.Multiscale.decayEnergy f u := by
  unfold BinarySteps.Entropy.decayEnergy BinarySteps.Multiscale.decayEnergy
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [condExp_signEntropy_eq_multiscale]
  rfl

end BinarySteps.Bridge

namespace BinarySteps.Inverse

open Finset Matrix MeasureTheory BinarySteps.Entropy
open scoped ComplexOrder

set_option autoImplicit false

/-- Rescaling to functions bounded by one: two-copy form `β` gives quarter damping energy
`β ^ 768`. -/
theorem exists_quarter_damping {n : ℕ} {f : (Fin n → ZMod 3) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {β : ℝ}
    (hβ : 0 < β) (h : β * 9 ^ n ≤ (qf (tens fun _ : Fin n => swapMix) (dbl f)).re) :
    ∃ v : Fin n → ZMod 3 → ℂ, (∀ i, ∑ a, ‖v i a‖ ^ 2 = 1) ∧
      β ^ (768) * 3 ^ n ≤ (qf (tens fun i => Vm (1 / 4) (v i)) f).re := by
  set N := ∑ x, ‖f x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN3 : N ≤ 3 ^ n := by
    calc N ≤ ∑ _x : Fin n → ZMod 3, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
      _ = 3 ^ n := by simp [ZMod.card]
  have hNpos : 0 < N := by
    refine lt_of_le_of_ne hN0 fun h0 => ?_
    have hz : ∀ x, f x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm x
        (Finset.mem_univ x)
      simpa using this
    have hd : dbl f = 0 := by funext p; simp [dbl, hz]
    have h00 : (qf (tens fun _ : Fin n => swapMix) 0).re = 0 := by simp [qf]
    rw [hd, h00] at h
    have : (0 : ℝ) < β * 9 ^ n := by positivity
    linarith
  set c := (Real.sqrt N)⁻¹ with hc
  have hc2 : c ^ 2 = N⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hN0]
  set ψ : (Fin n → ZMod 3) → ℂ := fun x => (c : ℂ) * f x with hψdef
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
    simp only [hψdef, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    rw [hc2, ← hN, inv_mul_cancel₀ hNpos.ne']
  have scale : ∀ {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (y : α → ℂ) (r : ℝ),
      (qf A fun x => (r : ℂ) * y x).re = r ^ 2 * (qf A y).re := by
    intro α _ _ A y r
    rw [← Complex.re_ofReal_mul, qf_eq_sum, qf_eq_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hdbl : dbl ψ = fun p => ((c ^ 2 : ℝ) : ℂ) * dbl f p := by
    funext p; simp only [dbl, hψdef]; push_cast; ring
  set B := (qf (tens fun _ : Fin n => swapMix) (dbl ψ)).re with hB
  have hBeq : B * N ^ 2 = (qf (tens fun _ : Fin n => swapMix) (dbl f)).re := by
    rw [hB, hdbl, scale, hc2]
    field_simp
  have h9 : N ^ 2 ≤ 9 ^ n := by
    calc N ^ 2 ≤ (3 ^ n) ^ 2 := pow_le_pow_left₀ hN0 hN3 2
      _ = 9 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hBN : β * 9 ^ n ≤ B * N ^ 2 := by rw [hBeq]; exact h
  have hBβ : β ≤ B := by
    have h90 : (0 : ℝ) < 9 ^ n := by positivity
    have hBpos : 0 < B := by
      by_contra hneg
      push Not at hneg
      have : B * N ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
      have : (0 : ℝ) < β * 9 ^ n := by positivity
      linarith
    refine le_of_mul_le_mul_right (hBN.trans ?_) h90
    exact mul_le_mul_of_nonneg_left h9 hBpos.le
  have hBpos : 0 < B := lt_of_lt_of_le hβ hBβ
  obtain ⟨v, hv, h2⟩ := exists_unit_quarter_damping hψ hBpos
  refine ⟨v, hv, ?_⟩
  rw [hψdef, scale, hc2, inv_mul_eq_div, le_div_iff₀ hNpos] at h2
  refine le_trans ?_ h2
  -- `β ^ K 3 ^ n ≤ B ^ K N`
  have h3 : β * 3 ^ n ≤ B * N := by
    have hp : (0 : ℝ) < 3 ^ n := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    calc β * 3 ^ n * 3 ^ n = β * 9 ^ n := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ B * N ^ 2 := hBN
      _ = B * N * N := by ring
      _ ≤ B * N * 3 ^ n := mul_le_mul_of_nonneg_left hN3 (mul_nonneg hBpos.le hN0)
  obtain ⟨m, hm⟩ : ∃ m, 768 = m + 1 := ⟨767, by norm_num⟩
  rw [hm, pow_succ, pow_succ, mul_assoc, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hβ.le hBβ m) h3 (by positivity) (pow_nonneg hBpos.le m)

/-- The exponent of the global inverse. -/
theorem exponent_eq : 16 * (8 * 96) * 3 = 36864 := by norm_num

/-- **Global inverse for cyclic Lev correlations**, with exponent `36864`. -/
theorem inverse_energy_bound {n : ℕ} {π : Equiv.Perm (Fin 3)}
    (hπ : π ∈ ({1, BinarySteps.cyc123, BinarySteps.cyc123⁻¹} :
      Set (Equiv.Perm (Fin 3))))
    {ε : ℝ} (hε : 0 < ε)
    {f g h : (Fin n → ZMod 3) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1)
    (hcor : ε ≤ ‖BinarySteps.levExp π f g h‖) :
    ∃ u : Fin n → ZMod 3 → ℂ, (∀ i s, ‖u i s‖ = 1) ∧
      ε ^ (36864 : ℕ) ≤ BinarySteps.Entropy.decayEnergy f u := by
  have hπ' : π = 1 ∨ π = BinarySteps.cyc123 ∨
      π = BinarySteps.cyc123⁻¹ := by simpa using hπ
  obtain ⟨v, hv, hV⟩ := exists_quarter_damping hf (pow_pos hε 16)
    (swapMix_ge hπ' hε.le hf hg hh hcor)
  obtain ⟨u, hu, hE⟩ := phase_conversion hf hv (by positivity) hV
  refine ⟨u, hu, ?_⟩
  rwa [← pow_mul, ← pow_mul, show 16 * 768 * 3 = 36864 by norm_num] at hE

/-- The same inverse in the form used by the multiscale argument. -/
theorem global_inverse :
    ∀ n : ℕ, ∀ π : Equiv.Perm (Fin 3),
      π ∈ ({1, BinarySteps.cyc123, BinarySteps.cyc123⁻¹} :
        Set (Equiv.Perm (Fin 3))) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ f g h : (Fin n → ZMod 3) → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ε ≤ ‖BinarySteps.levExp π f g h‖ →
      ∃ u : Fin n → ZMod 3 → ℂ, (∀ i s, ‖u i s‖ = 1) ∧
        ε ^ (36864 : ℕ) ≤ BinarySteps.Multiscale.decayEnergy f u := by
  intro n π hπ ε hε _ f g h hf hg hh hcor
  obtain ⟨u, hu, hE⟩ := inverse_energy_bound hπ hε hf hg hh hcor
  exact ⟨u, hu, by
    rwa [← BinarySteps.Bridge.decayEnergy_signEntropy_eq_multiscale]⟩

end BinarySteps.Inverse

namespace BinarySteps.Multiscale

open Finset BinarySteps BinarySteps.Averaging
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

/-! ## Disjoint-binary-support copies, `BlockKernel`, and large-`R` case -/

section Copies

/-- Binary step vector supported on `e : Finset (Fin n)`. -/
def suppStep {n : ℕ} (e : Finset (Fin n)) (i : Fin n) : ZMod 3 :=
  if i ∈ e then 1 else 0

lemma suppStep_binary {n : ℕ} (e : Finset (Fin n)) (i : Fin n) :
    suppStep e i = 0 ∨ suppStep e i = 1 := by
  unfold suppStep; split_ifs <;> simp

lemma suppStep_ne_zero {n : ℕ} {e : Finset (Fin n)} (he : e.Nonempty) : suppStep e ≠ 0 := by
  obtain ⟨i, hi⟩ := he
  intro h; have := congrFun h i; simp [suppStep, hi] at this

/-- A translated copy `x + ∑_{e ∈ dirs} t_e • suppStep e` with pairwise disjoint nonempty binary
supports inside `Fin n → ZMod 3`. -/
structure Copy (n : ℕ) where
  base : Fin n → ZMod 3
  dirs : Finset (Finset (Fin n))
  nonempty : ∀ e ∈ dirs, e.Nonempty
  disjoint : (dirs : Set (Finset (Fin n))).PairwiseDisjoint id

/-- Dimension of a copy. -/
def Copy.dim {n : ℕ} (C : Copy n) : ℕ := C.dirs.card

/-- Singleton copy `{x}`. -/
def Copy.singleton {n : ℕ} (x : Fin n → ZMod 3) : Copy n :=
  { base := x
    dirs := ∅
    nonempty := fun _ h => absurd h (Finset.notMem_empty _)
    disjoint := by simp }

@[simp] lemma Copy.singleton_dim {n : ℕ} (x : Fin n → ZMod 3) : (Copy.singleton x).dim = 0 := rfl

/-- Evaluation map `t ↦ base + ∑_{e ∈ dirs} t e • suppStep e`. -/
def Copy.eval {n : ℕ} (C : Copy n) (t : C.dirs → ZMod 3) : Fin n → ZMod 3 :=
  C.base + ∑ e : C.dirs, t e • suppStep e.1

/-- Membership in a copy. -/
def Copy.contains {n : ℕ} (C : Copy n) (y : Fin n → ZMod 3) : Prop :=
  ∃ t : C.dirs → ZMod 3, C.eval t = y

/-- `C` is supported inside a coordinate subset `I`. -/
def Copy.supportedIn {n : ℕ} (C : Copy n) (I : Finset (Fin n)) : Prop :=
  ∀ e ∈ C.dirs, e ⊆ I

/-- `C.eval` is injective because directions are nonempty and pairwise disjoint. -/
lemma Copy.eval_injective {n : ℕ} (C : Copy n) : Function.Injective C.eval := by
  intro t₁ t₂ h
  funext ⟨e, he⟩
  obtain ⟨i, hi⟩ := C.nonempty e he
  have hi' := congrFun h i
  simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply] at hi'
  have hsum : ∀ t : C.dirs → ZMod 3,
      ∑ e' : C.dirs, t e' • suppStep e'.1 i = t ⟨e, he⟩ := by
    intro t
    rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp [suppStep, hi]
    · intro ⟨e', he'⟩ _ hne
      have hdisj : Disjoint e' e := C.disjoint he' he (fun h => hne (Subtype.ext h))
      have hnot : i ∉ e' := Finset.disjoint_left.mp hdisj.symm hi
      simp [suppStep, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum t₁, hsum t₂] at hi'
  exact add_left_cancel hi'

/-- Uniform average of a real function over a copy. -/
noncomputable def Copy.avg {n : ℕ} (C : Copy n) (f : (Fin n → ZMod 3) → ℝ) : ℝ :=
  (3 : ℝ) ^ (-(C.dim : ℤ)) * ∑ t : C.dirs → ZMod 3, f (C.eval t)

/-- Probability mass of a word `y` under the uniform measure on `C`. -/
noncomputable def Copy.pointMass {n : ℕ} (C : Copy n) (y : Fin n → ZMod 3) : ℝ :=
  open scoped Classical in if C.contains y then (3 : ℝ) ^ (-(C.dim : ℤ)) else 0

lemma Copy.avg_eq_sum_pointMass {n : ℕ} (C : Copy n) (f : (Fin n → ZMod 3) → ℝ) :
    C.avg f = ∑ y : Fin n → ZMod 3, C.pointMass y * f y := by
  classical
  unfold Copy.avg Copy.pointMass
  have h1 : ∀ y : Fin n → ZMod 3,
      (if C.contains y then (3 : ℝ) ^ (-(C.dim : ℤ)) else 0) * f y =
      if C.contains y then (3 : ℝ) ^ (-(C.dim : ℤ)) * f y else 0 := fun y => by
    split_ifs <;> simp
  simp_rw [h1, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun t _ => C.eval t)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, rfl⟩⟩)
    (fun t₁ _ t₂ _ h => C.eval_injective h)
    (fun y hy => by
      obtain ⟨t, rfl⟩ := (Finset.mem_filter.mp hy).2
      exact ⟨t, Finset.mem_univ t, rfl⟩)
    (fun _ _ => rfl)

lemma Copy.contains_base {n : ℕ} (C : Copy n) : C.contains C.base :=
  ⟨0, by simp [Copy.eval]⟩

lemma Copy.eval_eq_off {n : ℕ} {C : Copy n} {I : Finset (Fin n)} (hI : C.supportedIn I)
    (t : C.dirs → ZMod 3) {i : Fin n} (hi : i ∉ I) :
    C.eval t i = C.base i := by
  simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  have h0 : ∑ e : C.dirs, t e • suppStep e.1 i = 0 :=
    Finset.sum_eq_zero fun e _ => by
      have hnot : i ∉ e.1 := fun h => hi (hI e.1 e.2 h)
      simp [suppStep, hnot]
  rw [h0, add_zero]

lemma Copy.pointMass_nonneg {n : ℕ} (C : Copy n) (y : Fin n → ZMod 3) : 0 ≤ C.pointMass y := by
  unfold Copy.pointMass; split_ifs <;> positivity

lemma Copy.sum_pointMass {n : ℕ} (C : Copy n) : ∑ y, C.pointMass y = 1 := by
  have := C.avg_eq_sum_pointMass (fun _ => 1)
  simp only [mul_one] at this
  rw [← this]; unfold Copy.avg Copy.dim
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel₀ (by positivity)

/-- Disjoint union of two copies supported in disjoint sets `I₁, I₂` with the same base `x`. -/
def Copy.disjUnion {n : ℕ} (C₁ C₂ : Copy n) (x : Fin n → ZMod 3)
    (hdisj : ∀ e₁ ∈ C₁.dirs, ∀ e₂ ∈ C₂.dirs, Disjoint e₁ e₂) : Copy n :=
  { base := x
    dirs := C₁.dirs ∪ C₂.dirs
    nonempty := fun e he => (Finset.mem_union.mp he).elim (C₁.nonempty e) (C₂.nonempty e)
    disjoint := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.mem_coe, Finset.mem_union] at he₁ he₂
      rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
      · exact C₁.disjoint h1 h2 hne
      · exact hdisj e₁ h1 e₂ h2
      · exact (hdisj e₂ h2 e₁ h1).symm
      · exact C₂.disjoint h1 h2 hne }

lemma Copy.disjUnion_dim {n : ℕ} (C₁ C₂ : Copy n) (x : Fin n → ZMod 3)
    (hdisj : ∀ e₁ ∈ C₁.dirs, ∀ e₂ ∈ C₂.dirs, Disjoint e₁ e₂) :
    (C₁.disjUnion C₂ x hdisj).dim = C₁.dim + C₂.dim := by
  unfold Copy.dim Copy.disjUnion
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨i, hi⟩ := C₁.nonempty e h1
  exact Finset.disjoint_left.mp (hdisj e h1 e h2) hi hi

/-- Rebase a copy to start at `z`. -/
def Copy.rebase {n : ℕ} (C : Copy n) (z : Fin n → ZMod 3) : Copy n :=
  { C with base := z }

lemma Copy.pointMass_disjUnion {n : ℕ} {I₁ I₂ : Finset (Fin n)} (hI : Disjoint I₁ I₂)
    {C₁ C₂ : Copy n} (h1 : C₁.supportedIn I₁) (h2 : C₂.supportedIn I₂) (x : Fin n → ZMod 3)
    (_hb1 : C₁.base = x) (hb2 : C₂.base = x) :
    let hdisj : ∀ e₁ ∈ C₁.dirs, ∀ e₂ ∈ C₂.dirs, Disjoint e₁ e₂ :=
      fun e₁ he₁ e₂ he₂ => hI.mono (h1 e₁ he₁) (h2 e₂ he₂)
    ∀ y : Fin n → ZMod 3,
      ∑ z : Fin n → ZMod 3, C₂.pointMass z * (C₁.rebase z).pointMass y =
        (C₁.disjUnion C₂ x hdisj).pointMass y := by
  intro hdisj y
  have hdd : Disjoint C₁.dirs C₂.dirs := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨i, hi⟩ := C₁.nonempty e he₁
    exact Finset.disjoint_left.mp (hdisj e he₁ e he₂) hi hi
  let e_t : ((C₁.dirs → ZMod 3) × (C₂.dirs → ZMod 3)) ≃ (↥(C₁.dirs ∪ C₂.dirs) → ZMod 3) :=
    { toFun := fun ⟨t₁, t₂⟩ e => if h : e.1 ∈ C₁.dirs then t₁ ⟨e.1, h⟩
        else t₂ ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h⟩
      invFun := fun t => (fun e => t ⟨e.1, Finset.mem_union_left _ e.2⟩,
        fun e => t ⟨e.1, Finset.mem_union_right _ e.2⟩)
      left_inv := fun ⟨t₁, t₂⟩ => by
        apply Prod.ext
        · funext ⟨e, he⟩; dsimp only; rw [dite_eq_left he]
        · funext ⟨e, he⟩; dsimp only; rw [dite_eq_right (Finset.disjoint_left.mp hdd.symm he)]
      right_inv := fun t => by
        funext ⟨e, he⟩; dsimp only; by_cases h : e ∈ C₁.dirs <;> simp [h] }
  have heval : ∀ t₁ t₂, (C₁.rebase (C₂.eval t₂)).eval t₁ =
    (C₁.disjUnion C₂ x hdisj).eval (e_t (t₁, t₂)) := by
    intro t₁ t₂; unfold Copy.eval Copy.rebase Copy.disjUnion
    rw [hb2, add_assoc]; congr 1
    have hsplit : ∑ e : ↥(C₁.dirs ∪ C₂.dirs), e_t (t₁, t₂) e • suppStep e.1 =
        (∑ e ∈ C₁.dirs, (if h : e ∈ C₁.dirs then t₁ ⟨e, h⟩ else 0) • suppStep e) +
        (∑ e ∈ C₂.dirs, (if h : e ∈ C₂.dirs then t₂ ⟨e, h⟩ else 0) • suppStep e) := by
      let g : Finset (Fin n) → (Fin n → ZMod 3) := fun e =>
        if h : e ∈ C₁.dirs then t₁ ⟨e, h⟩ • suppStep e
        else if h' : e ∈ C₂.dirs then t₂ ⟨e, h'⟩ • suppStep e else 0
      have h1 : ∑ e : ↥(C₁.dirs ∪ C₂.dirs), e_t (t₁, t₂) e • suppStep e.1 =
          ∑ e ∈ C₁.dirs ∪ C₂.dirs, g e := by
        rw [← Finset.sum_coe_sort (C₁.dirs ∪ C₂.dirs) g]
        refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => by
          dsimp only [e_t, g]
          by_cases h : e ∈ C₁.dirs
          · simp [h]
          · simp [h, (Finset.mem_union.mp he).resolve_left h]
      rw [h1, Finset.sum_union hdd]
      congr 1
      · refine Finset.sum_congr rfl fun e he => by simp [g, he]
      · refine Finset.sum_congr rfl fun e he => by
          have hn : e ∉ C₁.dirs := Finset.disjoint_left.mp hdd.symm he
          simp [g, he, hn]
    rw [add_comm]
    have hsum_eq : ∑ e : ↥(C₁.dirs ∪ C₂.dirs), e_t (t₁, t₂) e • suppStep e.1 =
        ∑ e : C₁.dirs, t₁ e • suppStep e.1 + ∑ e : C₂.dirs, t₂ e • suppStep e.1 := by
      let g : Finset (Fin n) → (Fin n → ZMod 3) := fun e =>
        if h : e ∈ C₁.dirs then t₁ ⟨e, h⟩ • suppStep e
        else if h' : e ∈ C₂.dirs then t₂ ⟨e, h'⟩ • suppStep e else 0
      have h1' : ∑ e : ↥(C₁.dirs ∪ C₂.dirs), e_t (t₁, t₂) e • suppStep e.1 =
          ∑ e ∈ C₁.dirs ∪ C₂.dirs, g e := by
        rw [← Finset.sum_coe_sort (C₁.dirs ∪ C₂.dirs) g]
        refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => by
          dsimp only [e_t, g]
          by_cases h : e ∈ C₁.dirs
          · simp [h]
          · simp [h, (Finset.mem_union.mp he).resolve_left h]
      rw [h1', Finset.sum_union hdd]
      congr 1
      · rw [← Finset.sum_coe_sort C₁.dirs g]
        exact Finset.sum_congr rfl fun ⟨e, he⟩ _ => by simp [g, he]
      · rw [← Finset.sum_coe_sort C₂.dirs g]
        exact Finset.sum_congr rfl fun ⟨e, he⟩ _ => by
          simp [g, he, Finset.disjoint_left.mp hdd.symm he]
    rw [hsum_eq, add_comm]
  have hL : ∀ f : (Fin n → ZMod 3) → ℝ,
      ∑ z, C₂.pointMass z * (C₁.rebase z).avg f = (C₁.disjUnion C₂ x hdisj).avg f := by
    intro f
    rw [← C₂.avg_eq_sum_pointMass]
    unfold Copy.avg
    have hdim_rb : ∀ z, (C₁.rebase z).dim = C₁.dim := fun _ => rfl
    simp_rw [hdim_rb]
    rw [Copy.disjUnion_dim, ← Finset.mul_sum, ← mul_assoc]
    have hpow : (3 : ℝ) ^ (-(C₂.dim : ℤ)) * (3 : ℝ) ^ (-(C₁.dim : ℤ)) =
        (3 : ℝ) ^ (-((C₁.dim + C₂.dim : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [hpow]
    congr 1
    rw [show ∑ i, ∑ t, f ((C₁.rebase (C₂.eval i)).eval t) =
      ∑ p : (C₁.dirs → ZMod 3) × (C₂.dirs → ZMod 3), f ((C₁.disjUnion C₂ x hdisj).eval (e_t p)) by
        rw [Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun t₁ _ =>
          congrArg f (heval t₁ t₂)]
    exact Equiv.sum_comp e_t (fun t => f ((C₁.disjUnion C₂ x hdisj).eval t))
  have hres := hL (fun w => if w = y then 1 else 0)
  have h1 : ∀ z, (C₁.rebase z).avg (fun w => if w = y then 1 else 0) = (C₁.rebase z).pointMass y :=
    fun z => by rw [Copy.avg_eq_sum_pointMass]; simp
  have h2 : (C₁.disjUnion C₂ x hdisj).avg (fun w => if w = y then 1 else 0) =
      (C₁.disjUnion C₂ x hdisj).pointMass y := by rw [Copy.avg_eq_sum_pointMass]; simp
  simpa [h1, h2] using hres

/-- A Lev-free set pulled back along a copy `C` is Lev-free on `Fin C.dim → ZMod 3`. -/
lemma Copy.pullback_isLevFree {n : ℕ} (C : Copy n) {A : Finset (Fin n → ZMod 3)}
    (hA : IsLevFree A) :
    let e : C.dirs ≃ Fin C.dim :=
      (Fintype.equivFin C.dirs).trans (finCongr (Fintype.card_coe C.dirs))
    let A' : Finset (Fin C.dim → ZMod 3) :=
      Finset.univ.filter (fun u => C.eval (u ∘ e) ∈ A)
    IsLevFree A' ∧ (A'.card : ℝ) / (3 : ℝ) ^ C.dim = C.avg (fun y => if y ∈ A then 1 else 0) := by
  intro e A'
  refine ⟨?_, ?_⟩
  · intro u d hdb hdne hu hdu h2du
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hu hdu h2du
    let D : Fin n → ZMod 3 := ∑ k : C.dirs, d (e k) • suppStep k.1
    have hD_bin : ∀ i, D i = 0 ∨ D i = 1 := by
      intro i
      by_cases hex : ∃ k : C.dirs, i ∈ k.1
      · obtain ⟨k, hk⟩ := hex
        have hval : D i = d (e k) := by
          simp only [D, Finset.sum_apply, Pi.smul_apply]
          rw [Finset.sum_eq_single k]
          · simp [suppStep, hk]
          · intro k' _ hne
            have hnot : i ∉ k'.1 := Finset.disjoint_left.mp
              (C.disjoint k.2 k'.2 (fun h => hne (Subtype.ext h.symm))) hk
            simp [suppStep, hnot]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hval]; exact hdb (e k)
      · left; push Not at hex
        simp only [D, Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [suppStep, hex k]
    have hD_ne : D ≠ 0 := by
      have ⟨j, hj⟩ : ∃ j : Fin C.dim, d j ≠ 0 := by
        by_contra h; push Not at h; exact hdne (funext h)
      let k : C.dirs := e.symm j
      obtain ⟨i, hi⟩ := C.nonempty k.1 k.2
      have hval : D i = d j := by
        simp only [D, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single k]
        · simp [suppStep, hi, k]
        · intro k' _ hne
          have hnot : i ∉ k'.1 := Finset.disjoint_left.mp
            (C.disjoint k.2 k'.2 (fun h => hne (Subtype.ext h.symm))) hi
          simp [suppStep, hnot]
        · intro h; exact absurd (Finset.mem_univ k) h
      intro h0; exact hj (by rw [← hval]; exact congrFun h0 i)
    have h1 : C.eval ((u + d) ∘ e) = C.eval (u ∘ e) + D := by
      unfold Copy.eval D
      simp only [Function.comp_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]
    have h2 : C.eval ((u + 2 • d) ∘ e) = C.eval (u ∘ e) + 2 • D := by
      unfold Copy.eval D
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, add_smul,
        Finset.sum_add_distrib, Finset.smul_sum, add_assoc]
      congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by
        funext i
        have : (2 : ℕ) • (d (e k) • suppStep k.1) =
          d (e k) • suppStep k.1 + d (e k) • suppStep k.1 :=
          two_nsmul _
        simp only [two_nsmul, add_smul]
    rw [h1] at hdu; rw [h2] at h2du
    exact hA (C.eval (u ∘ e)) D hD_bin hD_ne hu hdu h2du
  · unfold Copy.avg
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
    congr 1
    have hsum : ∑ t : C.dirs → ZMod 3, (if C.eval t ∈ A then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun t : C.dirs → ZMod 3 => C.eval t ∈ A).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    congr 1
    refine Finset.card_bij (fun u _ => u ∘ e)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ h => funext fun j => by
        have := congrFun h (e.symm j); simpa using this)
      (fun t ht => ⟨t ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hcomp : (t ∘ e.symm) ∘ e = t := funext fun k => by simp
        rw [hcomp]; exact (Finset.mem_filter.mp ht).2⟩, funext fun k => by simp⟩)

/-- The polynomial threshold `P(R) = 2^512 * (1 + R)^22`. -/
def P_R (R : ℕ) : ℕ := (2 ^ 32) ^ 16 * (1 + R) ^ 22

lemma P_R_eq (R : ℕ) : P_R R = 2 ^ 512 * (1 + R) ^ 22 := by
  unfold P_R; rw [← pow_mul]

lemma P_R_pos (R : ℕ) : 0 < P_R R := by unfold P_R; positivity

lemma P_R_ge_pow512 (R : ℕ) : 2 ^ 512 ≤ P_R R := by
  rw [P_R_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

lemma P_R_ge_12 (R : ℕ) : 12 ≤ P_R R :=
  ((by norm_num : 12 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))).trans
    (P_R_ge_pow512 R)

lemma P_R_ge_648 (R : ℕ) : 648 ≤ P_R R :=
  ((by norm_num : 648 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))).trans
    (P_R_ge_pow512 R)

lemma P_R_ge_mul (R c : ℕ) (hc : c ≤ 2 ^ 512) (d : ℕ) (hd : d ≤ 22) :
    c * (1 + R) ^ d ≤ P_R R := by
  rw [P_R_eq]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)

/-- The block averaging kernel, together with the exact sub-copy
representation used by the Chernoff truncation. -/
structure BlockKernel (N Q R n : ℕ) (φ : Fin N → ZMod 3 → (Fin R → ZMod Q)) where
  K : (Fin N → ZMod 3) → (Fin N → ZMod 3) → ℝ
  nonneg : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  rowSum_le_one : ∀ x, ∑ y, K x y ≤ 1
  psd : ∀ f : (Fin N → ZMod 3) → ℝ, 0 ≤ ∑ x, ∑ y, f x * K x y * f y
  loss_le : (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, (1 - ∑ y, K x y) ≤ (n : ℝ) ^ (-20 : ℤ)
  phase_eq : ∀ x y, 0 < K x y → ∑ i, φ i (x i) = ∑ i, φ i (y i)
  copies : (Fin N → ZMod 3) → Finset (Copy N)
  weight : (Fin N → ZMod 3) → Copy N → ℝ
  goodSet : (Fin N → ZMod 3) → Copy N → Finset (Fin N → ZMod 3)
  weight_nonneg : ∀ x C, 0 ≤ weight x C
  weight_sum : ∀ x, ∑ C ∈ copies x, weight x C = 1
  contains_self : ∀ x C, C ∈ copies x → C.contains x
  K_eq_subcopy : ∀ x y, K x y =
    ∑ C ∈ copies x, weight x C * (if y ∈ goodSet x C then C.pointMass y else 0)
  dim_prob : (1 : ℝ) / (P_R R : ℝ) ≤
    (3 : ℝ) ^ (-(N : ℤ)) *
      ∑ x, ∑ C ∈ copies x, (if N ≤ C.dim * P_R R then weight x C else 0)

/-- Large-`R` case (`192 * R > log N / 100`), reusing
`BinarySteps.Averaging.block_lev_lines_cover` directly! -/
theorem block_averaging_kernel_large_R {N Q R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
    (hN_def : N = Nat.sqrt n) (hQ_def : Q = 32 * n)
    (hN_ge : P_R R ≤ N)
    (hlarge : Real.log (N : ℝ) / 100 < 192 * (R : ℝ))
    (φ : Fin N → ZMod 3 → (Fin R → ZMod Q)) :
    Nonempty (BlockKernel N Q R n φ) := by
  classical
  have hQpos : 0 < Q := by omega
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hNpos : 0 < N := lt_of_lt_of_le (P_R_pos R) hN_ge
  have hN_ge12 : 12 ≤ N := (P_R_ge_12 R).trans hN_ge
  have hPge648 : 648 ≤ P_R R := P_R_ge_648 R
  have hH10_le_of : ∀ H : ℕ, H ≤ 2 ^ 22 * R ^ 2 → 1296 * H ^ 10 ≤ P_R R := fun H hH_ub => by
    have h1 : H ^ 10 ≤ (2 ^ 22 * R ^ 2) ^ 10 := Nat.pow_le_pow_left hH_ub 10
    have h2 : (2 ^ 22 * R ^ 2) ^ 10 = 2 ^ 220 * R ^ 20 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have h3 : R ^ 20 ≤ (1 + R) ^ 20 := Nat.pow_le_pow_left (Nat.le_add_left R 1) 20
    have hc : 1296 * 2 ^ 220 ≤ 2 ^ 512 := by
      have h11 : 1296 ≤ 2 ^ 11 := by norm_num
      have h231 : 2 ^ 11 * 2 ^ 220 = 2 ^ 231 := by rw [← pow_add]
      have hle : 2 ^ 231 ≤ 2 ^ 512 := by
        have h1 : 2 ^ 231 ≤ 2 ^ 231 * 2 ^ 141 :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide))
        have h2 : 2 ^ 231 * 2 ^ 141 ≤ (2 ^ 231 * 2 ^ 141) * 2 ^ 140 :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide))
        exact (h1.trans h2).trans_eq (by rw [← pow_add, ← pow_add])
      exact (Nat.mul_le_mul_right _ h11).trans (h231.le.trans hle)
    have h4 : 1296 * H ^ 10 ≤ (1296 * 2 ^ 220) * (1 + R) ^ 20 := by
      calc 1296 * H ^ 10 ≤ 1296 * (2 ^ 220 * R ^ 20) := Nat.mul_le_mul_left _ (h1.trans_eq h2)
        _ = (1296 * 2 ^ 220) * R ^ 20 := (mul_assoc _ _ _).symm
        _ ≤ (1296 * 2 ^ 220) * (1 + R) ^ 20 := Nat.mul_le_mul_left _ h3
    exact h4.trans (P_R_ge_mul R (1296 * 2 ^ 220) hc 20 (by norm_num))
  generalize hP_eq : P_R R = P at hN_ge hPge648 hH10_le_of
  -- `n ≤ 4 N^2` and `Q = 32 n ≤ 128 N^2 ≤ N^4`
  have hn_le : n ≤ 4 * N ^ 2 := by
    have hlt : n < (N + 1) ^ 2 := by rw [hN_def]; exact Nat.lt_succ_sqrt' n
    have h1 : N + 1 ≤ 2 * N := by omega
    calc n ≤ (N + 1) ^ 2 := hlt.le
      _ ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * N ^ 2 := by ring
  have hQ_le : Q ≤ N ^ 4 := by
    rw [hQ_def]
    have h128 : 128 ≤ N ^ 2 :=
      (by norm_num : 128 ≤ 12 ^ 2).trans (Nat.pow_le_pow_left hN_ge12 2)
    calc 32 * n ≤ 32 * (4 * N ^ 2) := by omega
      _ = 128 * N ^ 2 := by ring
      _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ h128
      _ = N ^ 4 := by ring
  set H : ℕ := max 64 (Nat.ceil (32 * (R : ℝ) * Real.log (Q : ℝ))) with hH_def
  have hH64 : 64 ≤ H := le_max_left _ _
  have hG_log : Real.log (Fintype.card (Fin R → ZMod Q)) ≤ (H : ℝ) / 32 := by
    have hcard : Fintype.card (Fin R → ZMod Q) = Q ^ R := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, Real.log_pow]
    have hc : 32 * (R : ℝ) * Real.log (Q : ℝ) ≤ (H : ℝ) := by
      have h1 := Nat.le_ceil (32 * (R : ℝ) * Real.log (Q : ℝ))
      have h2 : (Nat.ceil (32 * (R : ℝ) * Real.log (Q : ℝ)) : ℝ) ≤ (H : ℝ) := by
        rw [hH_def]; exact_mod_cast (le_max_right 64 (Nat.ceil (32 * (R : ℝ) * Real.log (Q : ℝ))))
      exact h1.trans h2
    linarith
  -- Bound `H ≤ 2^22 * R^2` and `1296 * H^10 ≤ P`
  have hH_ub : H ≤ 2 ^ 22 * R ^ 2 := by
    have hlogQ : Real.log (Q : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have h1 : (Q : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast hQ_le
      calc Real.log (Q : ℝ) ≤ Real.log ((N : ℝ) ^ 4) :=
            Real.log_le_log (by exact_mod_cast hQpos) h1
        _ = 4 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    have h32 : 32 * (R : ℝ) * Real.log (Q : ℝ) ≤ (128 * 19200 : ℝ) * (R : ℝ) ^ 2 := by
      nlinarith only [hlogQ, hlarge, Nat.cast_nonneg (α := ℝ) R]
    have hceil : Nat.ceil (32 * (R : ℝ) * Real.log (Q : ℝ)) ≤ 1 + 128 * 19200 * R ^ 2 := by
      have h0 : 0 ≤ 32 * (R : ℝ) * Real.log (Q : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q)))
      have := Nat.ceil_lt_add_one h0
      have hle : (Nat.ceil (32 * (R : ℝ) * Real.log (Q : ℝ)) : ℝ) ≤
          (1 + 128 * 19200 * R ^ 2 : ℕ) := by push_cast; linarith
      exact_mod_cast hle
    have hR1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
    have h1 : 1 + 128 * 19200 * R ^ 2 ≤ 2 ^ 22 * R ^ 2 := by
      have hc : 1 + 128 * 19200 ≤ 2 ^ 22 := by norm_num
      have hmul : (1 + 128 * 19200) * R ^ 2 ≤ 2 ^ 22 * R ^ 2 := Nat.mul_le_mul_right _ hc
      have hadd : 1 + 128 * 19200 * R ^ 2 ≤ (1 + 128 * 19200) * R ^ 2 := by
        rw [add_mul, one_mul]; exact Nat.add_le_add_right hR1 _
      exact hadd.trans hmul
    exact max_le ((by
      norm_num : 64 ≤ 2 ^ 22).trans (Nat.le_mul_of_pos_right _ (by omega))) (hceil.trans h1)
  have hH10_le : 1296 * H ^ 10 ≤ P := hH10_le_of H hH_ub
  generalize hH10_eq : H ^ 10 = H10 at hH10_le ⊢
  set b : ℕ := N / H10 with hb_def
  have hb_pos : 1 ≤ b := by
    rw [hb_def, Nat.le_div_iff_mul_le (by rw [← hH10_eq]; positivity)]
    have : H10 ≤ 1296 * H10 := Nat.le_mul_of_pos_left _ (by norm_num)
    exact (by omega : 1 * H10 ≤ 1296 * H10).trans (hH10_le.trans hN_ge)
  have h2b_ge : N ≤ 2 * b * H10 := by
    have hdm := Nat.div_add_mod N H10
    have hmod : N % H10 < H10 := Nat.mod_lt N (by rw [← hH10_eq]; positivity)
    have h1 : H10 ≤ b * H10 := Nat.le_mul_of_pos_left _ hb_pos
    calc N = H10 * b + N % H10 := hdm.symm
      _ ≤ b * H10 + H10 := by rw [mul_comm]; exact Nat.add_le_add_left hmod.le _
      _ ≤ b * H10 + b * H10 := Nat.add_le_add_left h1 _
      _ = 2 * b * H10 := by ring
  -- Apply `block_lev_lines_cover` on each of the `b` full blocks
  have hblock_mem : ∀ (j : Fin b) (m : Fin H10), j.1 * H10 + m.1 < N := by
    intro j m
    calc j.1 * H10 + m.1 < j.1 * H10 + H10 := Nat.add_lt_add_left m.2 _
      _ = (j.1 + 1) * H10 := by ring
      _ ≤ b * H10 := Nat.mul_le_mul_right _ j.2
      _ ≤ N := Nat.div_mul_le_self N H10
  let blkIdx : Fin b → Fin H10 → Fin N := fun j m => ⟨j.1 * H10 + m.1, hblock_mem j m⟩
  have hblk_inj : ∀ j₁ j₂ m₁ m₂, blkIdx j₁ m₁ = blkIdx j₂ m₂ → j₁ = j₂ ∧ m₁ = m₂ := by
    intro j₁ j₂ m₁ m₂ h
    have hv := congrArg Fin.val h
    simp only [blkIdx] at hv
    have hj : j₁.1 = j₂.1 := by nlinarith [m₁.2, m₂.2]
    exact ⟨Fin.ext hj, Fin.ext (by nlinarith)⟩
  let φ_blk : ∀ j : Fin b, Fin H10 → ZMod 3 → (Fin R → ZMod Q) :=
    fun j m => φ (blkIdx j m)
  have hcover : ∀ j : Fin b,
      ∃ e : (Fin H10 → ZMod 3) → Fin H10 → ZMod 3,
        IsLineField (φ_blk j) e ∧
        1 / 324 ≤ ((Finset.univ.filter fun w => e w ≠ 0).card : ℝ) / 3 ^ H10 :=
    fun j => by
      have hcov_j := block_lev_lines_cover H hH64 hG_log (by
        rw [Fintype.card_fin, hH10_eq]) (φ_blk j)
      simpa [Fintype.card_fin] using hcov_j
  choose e he hcov using hcover
  -- Build the cell `cellOf x` as the union of all active block lines
  let restrictBlk : (Fin N → ZMod 3) → ∀ j : Fin b, Fin H10 → ZMod 3 :=
    fun x j m => x (blkIdx j m)
  let lineSupp : (Fin N → ZMod 3) → Fin b → Finset (Fin N) := fun x j =>
    Finset.univ.filter fun i => ∃ m : Fin H10, blkIdx j m = i ∧ e j (restrictBlk x j) m = 1
  have hlineSupp_ne : ∀ x j, e j (restrictBlk x j) ≠ 0 → (lineSupp x j).Nonempty := by
    intro x j hne
    have ⟨m, hm⟩ : ∃ m, e j (restrictBlk x j) m ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h1 : e j (restrictBlk x j) m = 1 := ((he j).binary (restrictBlk x j) m).resolve_left hm
    exact ⟨blkIdx j m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, rfl, h1⟩⟩
  have hlineSupp_disj : ∀ x j₁ j₂, j₁ ≠ j₂ → Disjoint (lineSupp x j₁) (lineSupp x j₂) := by
    intro x j₁ j₂ hne
    rw [Finset.disjoint_left]; intro i h1 h2
    obtain ⟨m₁, hm₁, _⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨m₂, hm₂, _⟩ := (Finset.mem_filter.mp h2).2
    exact hne (hblk_inj j₁ j₂ m₁ m₂ (hm₁.trans hm₂.symm)).1
  let activeBlocks : (Fin N → ZMod 3) → Finset (Fin b) :=
    fun x => Finset.univ.filter fun j => e j (restrictBlk x j) ≠ 0
  let cellOf : (Fin N → ZMod 3) → Copy N := fun x =>
    { base := x
      dirs := (activeBlocks x).image (lineSupp x)
      nonempty := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
        exact hlineSupp_ne x j (Finset.mem_filter.mp hj).2
      disjoint := by
        intro s₁ hs₁ s₂ hs₂ hne
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hs₂
        have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
        exact hlineSupp_disj x j₁ j₂ hj }
  -- Key invariance: moving inside `cellOf x` preserves `restrictBlk` lines and `activeBlocks`!
  have hsupp_eq_vec : ∀ x j m, suppStep (lineSupp x j) (blkIdx j m) = e j (restrictBlk x j) m := by
    intro x j m; unfold suppStep
    have hmem : blkIdx j m ∈ lineSupp x j ↔ e j (restrictBlk x j) m = 1 := by
      simp only [lineSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨m', hm', he'⟩ => by rw [(hblk_inj j j m' m hm').2] at he'; exact he',
             fun h1 => ⟨m, rfl, h1⟩⟩
    rcases (he j).binary (restrictBlk x j) m with h0 | h1
    · rw [h0, ite_eq_right (by rw [hmem, h0]; decide)]
    · rw [h1, ite_eq_left (hmem.mpr h1)]
  have hsupp_off : ∀ x j i, (∀ m, blkIdx j m ≠ i) → suppStep (lineSupp x j) i = 0 := by
    intro x j i hi; unfold suppStep
    exact ite_eq_right (fun h => by obtain ⟨m, hm, _⟩ := (Finset.mem_filter.mp h).2; exact hi m hm)
  have hcell_dim : ∀ x, (cellOf x).dim = (activeBlocks x).card := by
    intro x; unfold Copy.dim cellOf
    refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq => ?_
    by_contra hne
    obtain ⟨i, hi⟩ := hlineSupp_ne x j₁ (Finset.mem_filter.mp hj₁).2
    exact Finset.disjoint_left.mp (hlineSupp_disj x j₁ j₂ hne) hi (heq ▸ hi)
  have hcell_inv : ∀ x y, (cellOf x).contains y →
      activeBlocks y = activeBlocks x ∧
      (∀ j, lineSupp y j = lineSupp x j) ∧
      (∀ y', (cellOf y).contains y' ↔ (cellOf x).contains y') ∧
      (cellOf y).dim = (cellOf x).dim ∧
      (∑ i, φ i (y i) = ∑ i, φ i (x i)) := by
    intro x y ⟨t, ht⟩
    have hdir_val : ∀ j, ∃ c : ZMod 3, ∀ m, y (blkIdx j m) =
      (restrictBlk x j + c • e j (restrictBlk x j)) m := by
      intro j
      by_cases hj : j ∈ activeBlocks x
      · have hs : lineSupp x j ∈ (cellOf x).dirs := Finset.mem_image_of_mem _ hj
        refine ⟨t ⟨lineSupp x j, hs⟩, fun m => ?_⟩
        rw [← ht]; simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single ⟨lineSupp x j, hs⟩]
        · rw [hsupp_eq_vec]
        · intro ⟨s', hs'⟩ _ hne
          obtain ⟨j', _, hj'eq⟩ := Finset.mem_image.mp hs'
          have hjj : j' ≠ j := fun h => hne (Subtype.ext (by dsimp only; rw [← hj'eq, h]))
          have hnot : blkIdx j m ∉ s' := by
            rw [← hj'eq]; intro hm; obtain ⟨m', hm', _⟩ := (Finset.mem_filter.mp hm).2
            exact hjj (hblk_inj j' j m' m hm').1
          change t ⟨s', hs'⟩ • suppStep s' (blkIdx j m) = 0
          simp [suppStep, hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine ⟨0, fun m => ?_⟩
        rw [zero_smul, add_zero, ← ht]
        simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
        have h0 : ∑ s : (cellOf x).dirs, t s • suppStep s.1 (blkIdx j m) = 0 :=
          Finset.sum_eq_zero fun ⟨s', hs'⟩ _ => by
            obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hs'
            have hjj : j' ≠ j := fun h => hj (h ▸ hj')
            rw [hsupp_off x j' _ fun m' h => hjj (hblk_inj j' j m' m h).1, smul_zero]
        rw [h0, add_zero]
    have he_inv : ∀ j, e j (restrictBlk y j) = e j (restrictBlk x j) := fun j => by
      obtain ⟨c, hc⟩ := hdir_val j
      have : restrictBlk y j = restrictBlk x j + c • e j (restrictBlk x j) := funext hc
      rw [this, (he j).invariant]
    have hact_eq : activeBlocks y = activeBlocks x := by
      ext j; simp [activeBlocks, he_inv]
    have hline_eq : ∀ j, lineSupp y j = lineSupp x j := fun j => by
      ext i; simp [lineSupp, he_inv]
    have hdirs_eq : (cellOf y).dirs = (cellOf x).dirs := by
      change (activeBlocks y).image (lineSupp y) = (activeBlocks x).image (lineSupp x)
      rw [hact_eq]; exact Finset.image_congr fun j _ => hline_eq j
    have hdim_eq : (cellOf y).dim = (cellOf x).dim := by simp [hcell_dim, hact_eq]
    have hcont : ∀ y', (cellOf y).contains y' ↔ (cellOf x).contains y' := by
      have hcont_shift : ∀ (C₁ C₂ : Copy N) (h : C₁.dirs = C₂.dirs)
          (s : C₁.dirs → ZMod 3), C₂.base = C₁.eval s →
          ∀ y', C₂.contains y' ↔ C₁.contains y' := by
        intro C₁ C₂ hd s hb y'
        cases C₁ with | mk b₁ d₁ n₁ p₁ =>
        cases C₂ with | mk b₂ d₂ n₂ p₂ =>
        dsimp only at hd hb; subst hd
        constructor
        · rintro ⟨t', ht'⟩
          refine ⟨fun e => s e + t' e, ?_⟩
          rw [← ht']; unfold Copy.eval; dsimp only; rw [hb]
          unfold Copy.eval; dsimp only
          simp only [add_smul, Finset.sum_add_distrib, add_assoc]
        · rintro ⟨t', ht'⟩
          refine ⟨fun e => t' e - s e, ?_⟩
          rw [← ht']; unfold Copy.eval; dsimp only; rw [hb]
          unfold Copy.eval; dsimp only
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun e _ => by rw [← add_smul, add_sub_cancel]
      exact hcont_shift (cellOf x) (cellOf y) hdirs_eq.symm t ht.symm
    -- Phase conservation
    have hphase : ∑ i : Fin N, φ i (y i) = ∑ i : Fin N, φ i (x i) := by
      have hH10_pos : 0 < H10 := by rw [← hH10_eq]; positivity
      have hsplit : ∀ z : Fin N → ZMod 3,
          ∑ i : Fin N, φ i (z i) =
            (∑ j : Fin b, ∑ m : Fin H10, φ (blkIdx j m) (z (blkIdx j m))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => b * H10 ≤ i.1), φ i (z i) := by
        intro z
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin N => i.1 < b * H10)]
        congr 1
        · rw [← Fintype.sum_prod_type']
          symm
          refine Finset.sum_bij (fun (p : Fin b × Fin H10) _ => blkIdx p.1 p.2)
            (fun (p : Fin b × Fin H10) _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              calc p.1.1 * H10 + p.2.1 < p.1.1 * H10 + H10 := Nat.add_lt_add_left p.2.2 _
                _ = (p.1.1 + 1) * H10 := by ring
                _ ≤ b * H10 := Nat.mul_le_mul_right _ p.1.2⟩)
            (fun p₁ _ p₂ _ h => Prod.ext (hblk_inj _ _ _ _ h).1 (hblk_inj _ _ _ _ h).2)
            (fun i hi => by
              have hlt := (Finset.mem_filter.mp hi).2
              refine ⟨(⟨i.1 / H10, (Nat.div_lt_iff_lt_mul hH10_pos).mpr hlt⟩,
                ⟨i.1 % H10, Nat.mod_lt _ hH10_pos⟩), Finset.mem_univ _,
                Fin.ext (by simp [blkIdx, mul_comm, Nat.div_add_mod])⟩)
            (fun _ _ => rfl)
        · congr 1; ext i; simp [not_lt]
      rw [hsplit y, hsplit x]; congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨c, hc⟩ := hdir_val j
        simp_rw [hc]
        exact (he j).phase (restrictBlk x j) c
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hge := (Finset.mem_filter.mp hi).2
        rw [← ht]; simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
        have h0 : ∑ s : (cellOf x).dirs, t s • suppStep s.1 i = 0 :=
          Finset.sum_eq_zero fun ⟨s', hs'⟩ _ => by
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hs'
            rw [hsupp_off x j' i fun m h => by
              have hval := congrArg Fin.val h; dsimp only [blkIdx] at hval
              have hlt : j'.1 * H10 + m.1 < b * H10 := by
                calc j'.1 * H10 + m.1 < j'.1 * H10 + H10 := Nat.add_lt_add_left m.2 _
                  _ = (j'.1 + 1) * H10 := by ring
                  _ ≤ b * H10 := Nat.mul_le_mul_right H10 j'.2
              omega, smul_zero]
        rw [h0, add_zero]
    exact ⟨hact_eq, hline_eq, hcont, hdim_eq, hphase⟩
  -- Build the `BlockKernel`
  let K : (Fin N → ZMod 3) → (Fin N → ZMod 3) → ℝ := fun x y => (cellOf x).pointMass y
  have hK_symm : ∀ x y, K x y = K y x := by
    intro x y; unfold K Copy.pointMass
    by_cases h : (cellOf x).contains y
    · obtain ⟨_, _, hcont, hdim, _⟩ := hcell_inv x y h
      have h' : (cellOf y).contains x := (hcont x).mpr (cellOf x).contains_base
      rw [ite_eq_left h, ite_eq_left h', hdim]
    · have h' : ¬ (cellOf y).contains x := fun hc => by
        obtain ⟨_, _, hcont, _, _⟩ := hcell_inv y x hc
        exact h ((hcont y).mpr (cellOf y).contains_base)
      rw [ite_eq_right h, ite_eq_right h']
  have hK_psd : ∀ f : (Fin N → ZMod 3) → ℝ, 0 ≤ ∑ x, ∑ y, f x * K x y * f y := by
    intro f
    have hsq : ∑ x, ∑ y, f x * K x y * f y =
        ∑ x, ∑ y, (if (cellOf x).contains y then (3 : ℝ) ^ (-((cellOf x).dim : ℤ)) else 0) *
          (f x * f y) := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      unfold K Copy.pointMass; split_ifs <;> ring
    rw [hsq]
    -- Group by equivalence class (each `y` contributes `avg_{z ∈ cell y} f z` squared!)
    have hsum_eq : ∑ x, ∑ y, K x y * (f x * f y) =
        ∑ x, (∑ z, K x z * f z) ^ 2 := by
      symm
      calc ∑ x, (∑ z, K x z * f z) ^ 2
          = ∑ x, ∑ y, ∑ z, K x y * K x z * (f y * f z) :=
            Finset.sum_congr rfl fun x _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ y, ∑ z, (∑ x, K y x * K x z) * (f y * f z) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [hK_symm x y]
        _ = ∑ y, ∑ z, K y z * (f y * f z) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
            congr 1
            have hidem : ∑ x, K y x * K x z = K y z := by
              have h1 : ∀ x, K y x * K x z = K y x * K y z := fun x => by
                by_cases h : (cellOf y).contains x
                · obtain ⟨_, _, hcont, hdim, _⟩ := hcell_inv y x h
                  unfold K Copy.pointMass
                  rw [ite_eq_left h, hdim, hcont z]
                · simp [K, Copy.pointMass, h]
              simp_rw [h1]
              rw [← Finset.sum_mul, (cellOf y).sum_pointMass, one_mul]
            exact hidem
    have : ∑ x, ∑ y, (if (cellOf x).contains y then (3 : ℝ) ^ (-((cellOf x).dim : ℤ)) else 0) *
        (f x * f y) = ∑ x, ∑ y, K x y * (f x * f y) := rfl
    rw [this, hsum_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Expected dimension ≥ b / 324, reverse Markov gives Pr[dim ≥ b / 648] ≥ 1 / 648
  have hE_dim : (b : ℝ) / 324 ≤ (3 : ℝ) ^ (-(N : ℤ)) * ∑ x : Fin N →
    ZMod 3, ((cellOf x).dim : ℝ) := by
    simp_rw [hcell_dim]
    have hsum_ind : ∑ x : Fin N → ZMod 3, ((activeBlocks x).card : ℝ) =
        ∑ j : Fin b, ((Finset.univ.filter fun x : Fin N → ZMod 3 =>
          e j (restrictBlk x j) ≠ 0).card : ℝ) := by
      have : ∀ x : Fin N → ZMod 3, ((activeBlocks x).card : ℝ) =
          ∑ j : Fin b, if e j (restrictBlk x j) ≠ 0 then (1 : ℝ) else 0 := fun x => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [this]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_ind, Finset.mul_sum]
    have hterm : ∀ j : Fin b, (1 : ℝ) / 324 ≤
        (3 : ℝ) ^ (-(N : ℤ)) *
          ((Finset.univ.filter fun x : Fin N → ZMod 3 => e j (restrictBlk x j) ≠ 0).card : ℝ) := by
      intro j
      -- Fiber over coordinates outside block `j`
      let S_j : Finset (Fin N) := Finset.univ.image (blkIdx j)
      have hSj_card : S_j.card = H10 := by
        rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => (hblk_inj j j m₁ m₂ h).2),
          Finset.card_univ, Fintype.card_fin]
      let e_j : (Fin H10 → ZMod 3) × (↥(S_jᶜ) → ZMod 3) ≃ (Fin N → ZMod 3) :=
        { toFun := fun ⟨w, r⟩ i =>
            if h : ∃ m : Fin H10, blkIdx j m = i then w h.choose
            else r ⟨i, Finset.mem_compl.mpr fun hm => by
              obtain ⟨m, _, hmi⟩ := Finset.mem_image.mp hm; exact h ⟨m, hmi⟩⟩
          invFun := fun x => (restrictBlk x j, fun i => x i.1)
          left_inv := fun ⟨w, r⟩ => by
            apply Prod.ext
            · funext m; simp only [restrictBlk]
              have hex : ∃ m', blkIdx j m' = blkIdx j m := ⟨m, rfl⟩
              rw [dite_eq_left hex, (hblk_inj j j hex.choose m hex.choose_spec).2]
            · funext ⟨i, hi⟩
              have hne : ¬ ∃ m, blkIdx j m = i := fun ⟨m, hm⟩ =>
                (Finset.mem_compl.mp hi) (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
              simp [hne]
          right_inv := fun x => by
            funext i; by_cases h : ∃ m, blkIdx j m = i
            · simp only [dite_eq_left h, restrictBlk, h.choose_spec]
            · simp [h] }
      have hcard_eq : (Finset.univ.filter fun x : Fin N → ZMod 3 =>
        e j (restrictBlk x j) ≠ 0).card =
          (Finset.univ.filter fun w : Fin H10 → ZMod 3 => e j w ≠ 0).card * 3 ^ (N - H10) := by
        have h1 : (Finset.univ.filter fun x : Fin N → ZMod 3 => e j (restrictBlk x j) ≠ 0).card =
            ((Finset.univ.filter fun w : Fin H10 → ZMod 3 => e j w ≠ 0) ×ˢ
              (Finset.univ : Finset (↥(S_jᶜ) → ZMod 3))).card := by
          refine Finset.card_bij (fun x _ => (restrictBlk x j, fun i => x i.1))
            (fun x hx => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩)
            (fun x₁ _ x₂ _ h => e_j.symm.injective h)
            (fun ⟨w, r⟩ hwr => ⟨e_j (w, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hrb : restrictBlk (e_j (w, r)) j = w := congrArg Prod.fst (e_j.left_inv (w, r))
              rw [hrb]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hwr).1).2⟩,
              e_j.left_inv (w, r)⟩)
        rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hSj_card]
      rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (3 : ℝ) ^ (-(N : ℤ)) * (3 : ℝ) ^ (N - H10) = ((3 : ℝ) ^ H10)⁻¹ := by
        have hle : H10 ≤ N := (Nat.le_mul_of_pos_left _ hb_pos).trans (Nat.div_mul_le_self N H10)
        rw [← zpow_natCast (3 : ℝ), ← zpow_add₀ (by norm_num),
          show -(N : ℤ) + ((N - H10 : ℕ) : ℤ) = -((H10 : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast]
      rw [mul_left_comm, hpow, ← div_eq_mul_inv]
      exact hcov j
    calc (b : ℝ) / 324 = ∑ _j : Fin b, (1 : ℝ) / 324 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
  have hprob : (1 : ℝ) / 648 ≤ (3 : ℝ) ^ (-(N : ℤ)) *
      ∑ x : Fin N → ZMod 3, if N ≤ (cellOf x).dim * P then (1 : ℝ) else 0 := by
    have hdim_le : ∀ x, ((cellOf x).dim : ℝ) ≤ (b : ℝ) := fun x => by
      rw [hcell_dim]; exact_mod_cast (Finset.card_le_univ (activeBlocks x)).trans (by simp)
    have hpt : ∀ x, ((cellOf x).dim : ℝ) ≤
        (b : ℝ) / 648 + (b : ℝ) * (if N ≤ (cellOf x).dim * P then (1 : ℝ) else 0) := by
      intro x
      by_cases hbig : N ≤ (cellOf x).dim * P
      · rw [ite_eq_left hbig, mul_one]; linarith [hdim_le x, (by
          positivity : (0 : ℝ) ≤ (b : ℝ) / 648)]
      · rw [ite_eq_right hbig, mul_zero, add_zero]
        have hlt : ((cellOf x).dim : ℝ) * (P : ℝ) < (N : ℝ) := by exact_mod_cast not_le.mp hbig
        have hN_le : (N : ℝ) ≤ 2 * (b : ℝ) * (H10 : ℝ) := by exact_mod_cast h2b_ge
        have hH_le : 1296 * (H10 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hH10_le
        have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
        have h1 : ((cellOf x).dim : ℝ) * (1296 * (H10 : ℝ)) ≤ 2 * (b : ℝ) * (H10 : ℝ) :=
          (mul_le_mul_of_nonneg_left hH_le (Nat.cast_nonneg _)).trans (hlt.le.trans hN_le)
        have hHpos : (0 : ℝ) < (H10 : ℝ) := by
          exact_mod_cast (by rw [← hH10_eq]; positivity : 0 < H10)
        nlinarith only [h1, hHpos]
    have havg : (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, ((cellOf x).dim : ℝ) ≤
        (b : ℝ) / 648 + (b : ℝ) * ((3 : ℝ) ^ (-(N : ℤ)) *
          ∑ x, if N ≤ (cellOf x).dim * P then (1 : ℝ) else 0) := by
      have hcard : (3 : ℝ) ^ (-(N : ℤ)) * ∑ _x : Fin N → ZMod 3, (1 : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        exact inv_mul_cancel₀ (by positivity)
      calc (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, ((cellOf x).dim : ℝ)
          ≤ (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, ((b : ℝ) / 648 +
              (b : ℝ) * (if N ≤ (cellOf x).dim * P then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
        _ = (b : ℝ) / 648 * ((3 : ℝ) ^ (-(N : ℤ)) * ∑ _x : Fin N → ZMod 3, (1 : ℝ)) +
            (b : ℝ) * ((3 : ℝ) ^ (-(N : ℤ)) *
              ∑ x, if N ≤ (cellOf x).dim * P then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
            congr 1
            · rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
            · ring
        _ = _ := by rw [hcard, mul_one]
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    nlinarith [hE_dim, havg]
  refine ⟨{
    K := K
    nonneg := fun x y => (cellOf x).pointMass_nonneg y
    symm := hK_symm
    rowSum_le_one := fun x => (cellOf x).sum_pointMass.le
    psd := hK_psd
    loss_le := by
      have : ∀ x, 1 - ∑ y, K x y = 0 := fun x => by rw [(cellOf x).sum_pointMass, sub_self]
      simp_rw [this, Finset.sum_const_zero, mul_zero]; positivity
    phase_eq := fun x y hpos => by
      have hcont : (cellOf x).contains y := by
        by_contra hn; simp [K, Copy.pointMass, hn] at hpos
      exact (hcell_inv x y hcont).2.2.2.2.symm
    copies := fun x => {cellOf x}
    weight := fun _ _ => 1
    goodSet := fun _ _ => Finset.univ
    weight_nonneg := fun _ _ => zero_le_one
    weight_sum := fun _ => by simp
    contains_self := fun x C hC => by
      rw [Finset.mem_singleton.mp hC]; exact (cellOf x).contains_base
    K_eq_subcopy := fun x y => by simp [K]
    dim_prob := by
      rw [hP_eq]
      have hPge : (648 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPge648
      calc (1 : ℝ) / (P : ℝ) ≤ 1 / 648 := one_div_le_one_div_of_le (by norm_num) hPge
        _ ≤ _ := by simpa only [Finset.sum_singleton, mul_one] using hprob
  }⟩

end Copies

end BinarySteps.Multiscale

namespace BinarySteps.Multiscale

open Finset BinarySteps BinarySteps.Averaging
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

/-! ## Small-`R` block averaging via short supports and Shearer weights -/

section SmallR

/-- Elementary Hoeffding lemma for a Bernoulli variable: for `0 ≤ p ≤ 1` and any `h : ℝ`,
`(1 - p) + p * exp h ≤ exp (p * h + h ^ 2 / 8)`. -/
lemma hoeffding_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    (1 - p) + p * Real.exp h ≤ Real.exp (p * h + h ^ 2 / 8) := by
  let ψ : ℝ → ℝ := fun t => Real.log ((1 - p) + p * Real.exp t) - p * t
  let g : ℝ → ℝ := fun t => t ^ 2 / 8 - ψ t
  have hpos : ∀ t : ℝ, 0 < (1 - p) + p * Real.exp t := fun t => by
    by_cases hp : p = 0
    · simp [hp]
    · have : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have : 0 < p * Real.exp t := mul_pos this (Real.exp_pos t)
      linarith
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (p * Real.exp t / ((1 - p) + p * Real.exp t) - p) t := by
    intro t
    have hd1 : HasDerivAt (fun s => (1 - p) + p * Real.exp s) (p * Real.exp t) t := by
      have := (hasDerivAt_const t (1 - p)).add ((Real.hasDerivAt_exp t).const_mul p)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun s => Real.log ((1 - p) + p * Real.exp s))
        (p * Real.exp t / ((1 - p) + p * Real.exp t)) t := hd1.log (hpos t).ne'
    have hd3 : HasDerivAt (fun s => p * s) p t := by simpa using (hasDerivAt_id t).const_mul p
    exact hd2.sub hd3
  let φ : ℝ → ℝ := fun t => t / 4 - (p * Real.exp t / ((1 - p) + p * Real.exp t) - p)
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (1 / 4 - (p * Real.exp t / ((1 - p) + p * Real.exp t)) *
        (1 - p * Real.exp t / ((1 - p) + p * Real.exp t))) t := by
    intro t
    have hq_pos : 0 < (1 - p) + p * Real.exp t := hpos t
    have hd_num : HasDerivAt (fun s => p * Real.exp s) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hd_den : HasDerivAt (fun s => (1 - p) + p * Real.exp s) (p * Real.exp t) t := by
      convert (hasDerivAt_const t (1 - p)).add hd_num using 1; ring
    have hd_q : HasDerivAt (fun s => p * Real.exp s / ((1 - p) + p * Real.exp s))
        ((p * Real.exp t * ((1 - p) + p * Real.exp t) - p * Real.exp t * (p * Real.exp t)) /
          ((1 - p) + p * Real.exp t) ^ 2) t := hd_num.div hd_den hq_pos.ne'
    have hderiv_eq :
        (p * Real.exp t * ((1 - p) + p * Real.exp t) - p * Real.exp t * (p * Real.exp t)) /
          ((1 - p) + p * Real.exp t) ^ 2 =
        (p * Real.exp t / ((1 - p) + p * Real.exp t)) *
          (1 - p * Real.exp t / ((1 - p) + p * Real.exp t)) := by
      field_simp [hq_pos.ne']
    rw [hderiv_eq] at hd_q
    have hd_t : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    exact hd_t.sub (hd_q.sub_const p)
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun t => (hφ_deriv t).differentiableAt)
    (fun t => by
      rw [(hφ_deriv t).deriv]
      have hq := p * Real.exp t / ((1 - p) + p * Real.exp t)
      nlinarith [sq_nonneg (p * Real.exp t / ((1 - p) + p * Real.exp t) - 1 / 2)])
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (φ t) t := fun t => by
    have hd1 : HasDerivAt (fun s : ℝ => s ^ 2 / 8) (t / 4) t := by
      have := ((hasDerivAt_pow 2 t).div_const 8)
      convert this using 1; ring
    exact hd1.sub (hψ_deriv t)
  have hg0 : g 0 = 0 := by simp [g, ψ]
  have hg_nonneg : 0 ≤ g h := by
    by_cases hh : 0 ≤ h
    · have hm : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t).deriv, ← hφ0]
            exact hφ_mono (le_of_lt (by simpa using ht)))
      rw [← hg0]; exact hm (by simp) hh hh
    · push Not at hh
      have ha : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t).deriv, ← hφ0]
            exact hφ_mono (le_of_lt (by simpa using ht)))
      rw [← hg0]; exact ha hh.le (by simp) hh.le
  have hψ_le : ψ h ≤ h ^ 2 / 8 := by dsimp only [g] at hg_nonneg; linarith
  have hlog : Real.log ((1 - p) + p * Real.exp h) ≤ p * h + h ^ 2 / 8 := by
    dsimp only [ψ] at hψ_le; linarith
  calc (1 - p) + p * Real.exp h
      = Real.exp (Real.log ((1 - p) + p * Real.exp h)) := (Real.exp_log (hpos h)).symm
    _ ≤ Real.exp (p * h + h ^ 2 / 8) := Real.exp_le_exp.mpr hlog

/-- Scaled Bernoulli Hoeffding MGF bound: for `0 ≤ p ≤ 1`, `0 ≤ r`, `lam : ℝ`,
`(1 - p) + p * exp (lam * r) ≤ exp (lam * (p * r) + lam ^ 2 * r ^ 2 / 8)`. -/
lemma hoeffding_scaled_bernoulli {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    (1 - p) + p * Real.exp (lam * r) ≤ Real.exp (lam * (p * r) + lam ^ 2 * r ^ 2 / 8) := by
  have := hoeffding_bernoulli hp0 hp1 (lam * r)
  convert this using 2; ring

/-- Hoeffding upper-tail bound for a weighted sum of independent Bernoulli variables:
if `∑_{j ∈ J} p_j * r_j ≤ μ`, `0 < V`, `∑_{j ∈ J} r_j^2 ≤ V`, and `0 ≤ δ`, then
`∑_{S ⊆ J} 1_{∑_{j∈S} r_j > μ + δ} ∏_{j∈S} p_j ∏_{j∉S} (1-p_j) ≤ exp(-2 δ^2 / V)`. -/
lemma hoeffding_indep_upper {κ : Type*} [DecidableEq κ] (J : Finset κ)
    (p r : κ → ℝ) (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    {μ δ V : ℝ} (hμ : ∑ j ∈ J, p j * r j ≤ μ) (hδ : 0 ≤ δ) (hV : 0 < V)
    (hVbd : ∑ j ∈ J, r j ^ 2 ≤ V) :
    ∑ S ∈ J.powerset, (if μ + δ < ∑ j ∈ S, r j then
      (∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j)) else 0) ≤
    Real.exp (-2 * δ ^ 2 / V) := by
  set lam : ℝ := 4 * δ / V
  have hlam : 0 ≤ lam := by positivity
  have hmarkov : ∑ S ∈ J.powerset, (if μ + δ < ∑ j ∈ S, r j then
      (∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j)) else 0) ≤
      Real.exp (-lam * (μ + δ)) * ∑ S ∈ J.powerset,
        Real.exp (lam * ∑ j ∈ S, r j) * ((∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
    have hw : 0 ≤ (∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j)) :=
      mul_nonneg (Finset.prod_nonneg fun j hj => hp0 j (Finset.mem_powerset.mp hS hj))
        (Finset.prod_nonneg fun j hj => by linarith [hp1 j (Finset.mem_sdiff.mp hj).1])
    split_ifs with hgt
    · rw [← mul_assoc, ← Real.exp_add]
      have h1 : 1 ≤ Real.exp (-lam * (μ + δ) + lam * ∑ j ∈ S, r j) :=
        Real.one_le_exp (by nlinarith)
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hw)
  have hmgf : ∑ S ∈ J.powerset,
      Real.exp (lam * ∑ j ∈ S, r j) * ((∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j))) =
      ∏ j ∈ J, ((1 - p j) + p j * Real.exp (lam * r j)) := by
    have hpa : ∏ j ∈ J, ((1 - p j) + p j * Real.exp (lam * r j)) =
        ∑ S ∈ J.powerset, (∏ j ∈ S, p j * Real.exp (lam * r j)) * ∏ j ∈ J \ S, (1 - p j) := by
      rw [Finset.prod_add]
      refine Finset.sum_bij (fun S _ => J \ S)
        (fun S hS => Finset.mem_powerset.mpr Finset.sdiff_subset)
        (fun S₁ h₁ S₂ h₂ heq => by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₁), heq,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₂)])
        (fun T hT => ⟨J \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
        (fun S hS => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS), mul_comm])
    rw [hpa]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]; ring
  refine hmarkov.trans ?_; rw [hmgf]
  have hprod : ∏ j ∈ J, ((1 - p j) + p j * Real.exp (lam * r j)) ≤
      ∏ j ∈ J, Real.exp (lam * (p j * r j) + lam ^ 2 * r j ^ 2 / 8) := by
    have haux : ∀ s : Finset κ, (∀ j ∈ s, 0 ≤ p j) → (∀ j ∈ s, p j ≤ 1) →
        ∏ j ∈ s, ((1 - p j) + p j * Real.exp (lam * r j)) ≤
        ∏ j ∈ s, Real.exp (lam * (p j * r j) + lam ^ 2 * r j ^ 2 / 8) := by
      intro s; induction s using Finset.induction with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro h0 h1
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 := h0 a (Finset.mem_insert_self a t)
        have ha1 := h1 a (Finset.mem_insert_self a t)
        have ht0 : 0 ≤ ∏ j ∈ t, ((1 - p j) + p j * Real.exp (lam * r j)) :=
          Finset.prod_nonneg fun j hj => by
            linarith [h1 j (Finset.mem_insert_of_mem hj),
              mul_nonneg (h0 j (Finset.mem_insert_of_mem hj)) (Real.exp_pos (lam * r j)).le]
        exact mul_le_mul (hoeffding_scaled_bernoulli ha0 ha1 lam)
          (ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
            (fun j hj => h1 j (Finset.mem_insert_of_mem hj)))
          ht0 (Real.exp_pos (lam * (p a * r a) + lam ^ 2 * r a ^ 2 / 8)).le
    exact haux J hp0 hp1
  refine (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : lam * ∑ j ∈ J, p j * r j ≤ lam * μ := mul_le_mul_of_nonneg_left hμ hlam
  have h2 : lam ^ 2 * (∑ j ∈ J, r j ^ 2) / 8 ≤ lam ^ 2 * V / 8 := by
    have : 0 ≤ lam ^ 2 := sq_nonneg lam
    nlinarith
  have hopt : -lam * δ + lam ^ 2 * V / 8 = -2 * δ ^ 2 / V := by
    dsimp only [lam]; field_simp [hV.ne']; ring
  linarith

/-- A family of short supports with pairwise intersections `≤ 1`, degree `≤ L`, and cyclic
phase-conservation assignments. -/
structure ShortSupports (N Q R l k M L : ℕ) (φ : Fin N → ZMod 3 → (Fin R → ZMod Q)) where
  E : Finset (Finset (Fin N))
  card_E : E.card = M
  card_ge : ∀ e ∈ E, 3 ≤ e.card
  card_le : ∀ e ∈ E, e.card ≤ k
  deg_le : ∀ i : Fin N, (E.filter fun e => i ∈ e).card ≤ L
  pair_deg_le : ∀ i j : Fin N, i ≠ j → (E.filter fun e => i ∈ e ∧ j ∈ e).card ≤ 1
  assign : Finset (Fin N) → Fin N → ZMod 3
  phase_const : ∀ e ∈ E, ∀ t : ZMod 3,
    ∑ i ∈ e, φ i (assign e i + t) = ∑ i ∈ e, φ i (assign e i)

set_option maxHeartbeats 800000 in
-- Large finite-combinatorics proof body (greedy short-support construction + 3-petal spread core).
/-- Construction of `M = ⌊N^(5/4)⌋` short supports of size `∈ [3, 3l]` with `deg(i) ≤ L`,
`deg(i, j) ≤ 1`, and pre-chosen cyclic shift assignments `a_e` preserving `∑_{i ∈ e} φ_i`. -/
lemma exists_short_supports {N Q R : ℕ} (hR : 1 ≤ R) (hQpos : 1 ≤ Q) (hQ_le : Q ≤ N ^ 4)
    (hsmall : 192 * (R : ℝ) ≤ Real.log (N : ℝ) / 100)
    (φ : Fin N → ZMod 3 → (Fin R → ZMod Q)) :
    let l := 64 * R
    let k := 3 * l
    let M := Nat.floor ((N : ℝ) ^ ((5 : ℝ) / 4))
    let L := (4 * k * M + N - 1) / N
    Nonempty (ShortSupports N Q R l k M L φ) := by
  intro l k M L
  classical
  have hl_pos : 1 ≤ l := by dsimp only [l]; omega
  have hk_eq : k = 192 * R := by dsimp only [k, l]; ring
  have hk_ge : 192 ≤ k := by omega
  have hk_log : (k : ℝ) ≤ Real.log (N : ℝ) / 100 := by
    rw [hk_eq]; push_cast; exact hsmall
  have hlog_ge : (19200 : ℝ) ≤ Real.log (N : ℝ) := by
    have : (192 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hN_pos : 1 ≤ N := by
    by_contra h; push Not at h
    have hN0 : N = 0 := Nat.lt_one_iff.mp h
    rw [hN0, Nat.cast_zero, Real.log_zero] at hlog_ge; linarith
  have hN_Rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  -- `N^α = exp(α * log N)` helper
  have hpow_exp : ∀ a : ℝ, (N : ℝ) ^ a = Real.exp (a * Real.log (N : ℝ)) := fun a => by
    rw [Real.rpow_def_of_pos hN_Rpos, mul_comm]
  have hN_ge_exp4 : ∀ (m : ℕ) (a : ℝ), 0 < a →
      (a * Real.log (N : ℝ)) ^ m / (m.factorial : ℝ) ≤ (N : ℝ) ^ a := fun m a ha => by
    rw [hpow_exp]; exact Real.pow_div_factorial_le_exp _ (by positivity) m
  -- `M ≤ N^(5/4)` and `L ≤ 5 * k * N^(1/4)`
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hN14_ge : (1000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have := hN_ge_exp4 1 (1 / 4) (by norm_num)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this; linarith
  have hL_le : (L : ℝ) ≤ 5 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hLN : L * N ≤ 4 * k * M + N :=
      (Nat.div_mul_le_self (4 * k * M + N - 1) N).trans (Nat.sub_le _ _)
    have hLN_R : (L : ℝ) * (N : ℝ) ≤ 4 * (k : ℝ) * (M : ℝ) + (N : ℝ) := by exact_mod_cast hLN
    have hM_N : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) := by
      calc (M : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := hM_le
        _ = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) := by
          rw [show (5 : ℝ) / 4 = 1 / 4 + 1 by norm_num, Real.rpow_add hN_Rpos, Real.rpow_one]
    have h1 : (L : ℝ) * (N : ℝ) ≤ 5 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    exact le_of_mul_le_mul_right h1 hN_Rpos
  have h4kM_le : 4 * k * M ≤ L * N := by
    dsimp only [L]
    have hdm := Nat.div_add_mod (4 * k * M + N - 1) N
    have hmod : (4 * k * M + N - 1) % N ≤ N - 1 := by
      have := Nat.mod_lt (4 * k * M + N - 1) hN_pos; omega
    have h1 : 4 * k * M + N - 1 ≤ N * ((4 * k * M + N - 1) / N) + (N - 1) := by
      have := Nat.add_le_add_left hmod (N * ((4 * k * M + N - 1) / N)); omega
    have h2 : N * ((4 * k * M + N - 1) / N) = ((4 * k * M + N - 1) / N) * N := mul_comm _ _
    omega
  -- Key numerical bounds for the induction step
  have hkl_bound : 2 * (l : ℝ) * (1 + (k : ℝ) * (L : ℝ)) ≤
    12 * (k : ℝ) ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hlk : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : l ≤ k)
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hN_pos) (by norm_num)
    have h1 : 1 + (k : ℝ) * (L : ℝ) ≤ 6 * (k : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      nlinarith only [hkR, hL_le, hN14_ge1]
    have h2 : 0 ≤ 1 + (k : ℝ) * (L : ℝ) := by positivity
    nlinarith only [hlk, h1, h2, hkR]
  have hpoly_N14 : 12 * (k : ℝ) ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4 := hN_ge_exp4 4 (1 / 4) (by norm_num)
    simp only [Nat.factorial] at h4; norm_num at h4
    have hkt : (k : ℝ) ≤ Real.log (N : ℝ) / 100 := hk_log
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) ^ 3 ≤ (Real.log (N : ℝ) / 100) ^ 3 := pow_le_pow_left₀ hk0 hkt 3
    nlinarith [sq_nonneg (Real.log (N : ℝ))]
  have hindep_bd : l * (k * L + 1) ≤ N / 4 := by
    have hR_bd : (l : ℝ) * ((k : ℝ) * (L : ℝ) + 1) ≤ (N : ℝ) / 4 := by
      have h1 : 2 * (l : ℝ) * (1 + (k : ℝ) * (L : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        calc 2 * (l : ℝ) * (1 + (k : ℝ) * (L : ℝ))
            ≤ 12 * (k : ℝ) ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := hkl_bound
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hN_Rpos]; norm_num
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / 2 := by
        have hsq : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have := hN_ge_exp4 1 (1 / 2) (by norm_num)
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this; linarith
        have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
          rw [← Real.rpow_add hN_Rpos]; norm_num
        nlinarith
      linarith
    have hnat : 4 * (l * (k * L + 1)) ≤ N := by
      exact_mod_cast (by linarith : 4 * ((l : ℝ) * ((k : ℝ) * (L : ℝ) + 1)) ≤ (N : ℝ))
    omega
  have hpetal_bd : 2 * (l : ℝ) * (1 + (k : ℝ) * (L : ℝ)) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hpoly_lt : 12 * (k : ℝ) ^ 3 < (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h4 := hN_ge_exp4 4 (1 / 4) (by norm_num)
      simp only [Nat.factorial] at h4; norm_num at h4
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k : ℝ) ^ 3 ≤ (Real.log (N : ℝ) / 100) ^ 3 := pow_le_pow_left₀ hk0 hk_log 3
      have ht_pos : 0 < Real.log (N : ℝ) ^ 3 := by positivity
      nlinarith
    calc 2 * (l : ℝ) * (1 + (k : ℝ) * (L : ℝ))
        ≤ 12 * (k : ℝ) ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := hkl_bound
      _ < (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_lt_mul_of_pos_right hpoly_lt (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hN_Rpos]; norm_num
  have hpigeon_bd : (N : ℝ) ^ ((l : ℝ) / 2) <
    ((N : ℝ) / (2 * (l : ℝ))) ^ l * (N : ℝ) ^ (-(12 * (R : ℝ))) := by
    have h2l_lt : 2 * (l : ℝ) < (N : ℝ) ^ ((5 : ℝ) / 16) := by
      have h1 := hN_ge_exp4 1 (5 / 16) (by norm_num)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
      have hlk : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : l ≤ k)
      linarith
    have hpow : (2 * (l : ℝ)) ^ l < (N : ℝ) ^ ((5 : ℝ) * (l : ℝ) / 16) := by
      calc (2 * (l : ℝ)) ^ l < ((N : ℝ) ^ ((5 : ℝ) / 16)) ^ l :=
            pow_lt_pow_left₀ h2l_lt (by positivity) (by omega)
        _ = (N : ℝ) ^ ((5 : ℝ) * (l : ℝ) / 16) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_Rpos.le]; congr 1; ring
    have heq_rhs : ((N : ℝ) / (2 * (l : ℝ))) ^ l * (N : ℝ) ^ (-(12 * (R : ℝ))) =
        (N : ℝ) ^ ((l : ℝ) - 12 * (R : ℝ)) / (2 * (l : ℝ)) ^ l := by
      rw [div_pow, div_mul_eq_mul_div, ← Real.rpow_natCast (N : ℝ) l,
        ← Real.rpow_add hN_Rpos, sub_eq_add_neg]
    rw [heq_rhs, lt_div_iff₀ (by positivity)]
    have hmul : (N : ℝ) ^ ((l : ℝ) / 2) * (N : ℝ) ^ ((5 : ℝ) * (l : ℝ) / 16) =
        (N : ℝ) ^ ((l : ℝ) - 12 * (R : ℝ)) := by
      rw [← Real.rpow_add hN_Rpos]; congr 1; dsimp only [l]; push_cast; ring
    rw [← hmul]
    exact mul_lt_mul_of_pos_left hpow (by positivity)
  -- Induction on `m ≤ M`
  have hind : ∀ m : ℕ, m ≤ M →
      ∃ (E : Finset (Finset (Fin N))) (assign : Finset (Fin N) → Fin N → ZMod 3),
        E.card = m ∧
        (∀ e ∈ E, 3 ≤ e.card) ∧
        (∀ e ∈ E, e.card ≤ k) ∧
        (∀ i : Fin N, (E.filter fun e => i ∈ e).card ≤ L) ∧
        (∀ i j : Fin N, i ≠ j → (E.filter fun e => i ∈ e ∧ j ∈ e).card ≤ 1) ∧
        (∀ e ∈ E, ∀ t : ZMod 3, ∑ i ∈ e, φ i (assign e i + t) = ∑ i ∈ e, φ i (assign e i)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨∅, fun _ _ => 0, rfl, by simp, by simp, by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨E, assign, hcard, hge, hle, hdeg, hpdeg, hph⟩ := ih (by omega)
      -- Active vertices: `deg(i) < L`
      let act : Finset (Fin N) := Finset.univ.filter fun i => (E.filter fun e => i ∈ e).card < L
      have hbad_card : (Finset.univ \ act).card ≤ N / 4 := by
        have hsum_deg : ∑ i : Fin N, (E.filter fun e => i ∈ e).card ≤ k * m := by
          calc ∑ i : Fin N, (E.filter fun e => i ∈ e).card
              = ∑ e ∈ E, e.card := by
                simp_rw [Finset.card_filter]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun e _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; simp
            _ ≤ ∑ _e ∈ E, k := Finset.sum_le_sum fun e he => hle e he
            _ = k * m := by simp [hcard, mul_comm]
        have hlb : L * (Finset.univ \ act).card ≤ ∑ i : Fin N, (E.filter fun e => i ∈ e).card := by
          calc L * (Finset.univ \ act).card
              = ∑ _i ∈ Finset.univ \ act, L := by simp [mul_comm]
            _ ≤ ∑ i ∈ Finset.univ \ act, (E.filter fun e => i ∈ e).card :=
                Finset.sum_le_sum fun i hi => by
                  have hnot : i ∉ act := (Finset.mem_sdiff.mp hi).2
                  simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  exact hnot
            _ ≤ ∑ i : Fin N, (E.filter fun e => i ∈ e).card :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have h4 : 4 * (L * (Finset.univ \ act).card) ≤ L * N := by
          have hcm : k * m ≤ k * M := Nat.mul_le_mul_left k (le_of_lt hm)
          calc 4 * (L * (Finset.univ \ act).card)
              ≤ 4 * (k * m) := Nat.mul_le_mul_left 4 (hlb.trans hsum_deg)
            _ ≤ 4 * (k * M) := Nat.mul_le_mul_left 4 hcm
            _ = 4 * k * M := by ring
            _ ≤ L * N := h4kM_le
        have hLpos : 0 < L := by
          by_contra h0; push Not at h0
          have hLeq : L = 0 := Nat.eq_zero_of_le_zero h0
          have h4kM0 : 4 * k * M = 0 := by
            rw [hLeq, zero_mul] at h4kM_le; exact Nat.eq_zero_of_le_zero h4kM_le
          have hMpos : 1 ≤ M := Nat.floor_pos.mpr (by
            calc (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
              _ ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := by
                have := Real.rpow_le_rpow_of_exponent_le (by
                  exact_mod_cast hN_pos : (1 : ℝ) ≤ (N : ℝ))
                  (by norm_num : (1 : ℝ) ≤ 5 / 4)
                simpa using this)
          have : 0 < 4 * k * M := by positivity
          omega
        have h4card : 4 * (Finset.univ \ act).card ≤ N :=
          Nat.le_of_mul_le_mul_left (by nlinarith) hLpos
        omega
      have hact_card : 3 * N ≤ 4 * act.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ act)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      -- Co-occurrence adjacency: `adj i j` iff `i = j` or some `e ∈ E` contains both `i` and `j`
      let adj : Fin N → Fin N → Prop := fun i j => i = j ∨ ∃ e ∈ E, i ∈ e ∧ j ∈ e
      let nbrs : Fin N → Finset (Fin N) := fun i => Finset.univ.filter (adj i)
      have hnbrs_card : ∀ i : Fin N, (nbrs i).card ≤ k * L + 1 := by
        intro i
        have hsub : nbrs i ⊆ insert i ((E.filter fun e => i ∈ e).biUnion id) := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with rfl | ⟨e, he, hi, hj'⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e,
              Finset.mem_filter.mpr ⟨he, hi⟩, hj'⟩)
        calc (nbrs i).card ≤ (insert i ((E.filter fun e => i ∈ e).biUnion id)).card :=
              Finset.card_le_card hsub
          _ ≤ 1 + ((E.filter fun e => i ∈ e).biUnion id).card := by
              have := Finset.card_insert_le i ((E.filter fun e => i ∈ e).biUnion id); omega
          _ ≤ 1 + ∑ e ∈ E.filter fun e => i ∈ e, e.card := by gcongr; exact Finset.card_biUnion_le
          _ ≤ 1 + ∑ _e ∈ E.filter fun e => i ∈ e, k :=
              Nat.add_le_add_left (Finset.sum_le_sum fun e he =>
                hle e (Finset.mem_filter.mp he).1) 1
          _ = 1 + (E.filter fun e => i ∈ e).card * k := by simp
          _ ≤ k * L + 1 := by
              have := Nat.mul_le_mul_right k (hdeg i)
              rw [mul_comm k L]; omega
      -- Family of independent `l`-subsets of `act`
      let isIndep : Finset (Fin N) → Prop :=
        fun S => S ⊆ act ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ adj i j
      let indSets : Finset (Finset (Fin N)) :=
        (act.powersetCard l).filter isIndep
      -- Double-count ordered independent `r`-tuples for `r ≤ l`: `r! * |Ind_r| ≥ (N / 2)^r`
      have hord_count : ∀ r : ℕ, r ≤ l →
          ((N : ℝ) / 2) ^ r ≤
            (r.factorial : ℝ) * (((act.powersetCard r).filter isIndep).card : ℝ) := by
        intro r hr
        induction r with
        | zero =>
          have : (act.powersetCard 0).filter isIndep = {∅} := by
            ext S
            simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton, isIndep]
            exact ⟨fun h => h.1, fun h => by subst h; simp⟩
          rw [this]; simp
        | succ r ih =>
          have hih := ih (by omega)
          let prev := (act.powersetCard r).filter isIndep
          let curr := (act.powersetCard (r + 1)).filter isIndep
          have hstep : ∀ S ∈ prev,
              (act \ S.biUnion nbrs).card ≥ N / 2 := by
            intro S hS
            have hSc : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            have hun : (S.biUnion nbrs).card ≤ r * (k * L + 1) := by
              calc (S.biUnion nbrs).card ≤ ∑ i ∈ S, (nbrs i).card := Finset.card_biUnion_le
                _ ≤ ∑ _i ∈ S, (k * L + 1) := Finset.sum_le_sum fun i _ => hnbrs_card i
                _ = r * (k * L + 1) := by simp [hSc]
            have h1 : act.card ≤ (act \ S.biUnion nbrs).card + (S.biUnion nbrs).card := by
              have hsub : act ⊆ (act \ S.biUnion nbrs) ∪ S.biUnion nbrs := fun x hx =>
                if h : x ∈ S.biUnion nbrs then Finset.mem_union_right _ h
                else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 : r * (k * L + 1) ≤ N / 4 := (Nat.mul_le_mul_right _ (by
              omega : r ≤ l)).trans hindep_bd
            omega
          have hdc : ∑ S ∈ prev, (act \ S.biUnion nbrs).card = (r + 1) * curr.card := by
            have h1 : ∑ S ∈ prev, (act \ S.biUnion nbrs).card =
                ((prev.sigma fun S => act \ S.biUnion nbrs)).card := by
              rw [Finset.card_sigma]
            have h2 : (r + 1) * curr.card =
                ((curr.sigma fun T => T)).card := by
              rw [Finset.card_sigma]
              have : ∀ T ∈ curr, T.card = r + 1 :=
                fun T hT => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
            rw [h1, h2]
            refine Finset.card_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_
            · intro ⟨S, v⟩ hp
              have hS := (Finset.mem_sigma.mp hp).1
              have hv := (Finset.mem_sigma.mp hp).2
              have hSp := Finset.mem_filter.mp hS
              have hSc := (Finset.mem_powersetCard.mp hSp.1).2
              have hv_act := (Finset.mem_sdiff.mp hv).1
              have hv_not := (Finset.mem_sdiff.mp hv).2
              have hv_not_S : v ∉ S := fun h => hv_not
                (Finset.mem_biUnion.mpr ⟨v, h,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
              refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset hv_act hSp.2.1, by
                  rw [Finset.card_insert_of_notMem hv_not_S, hSc]⟩,
                Finset.insert_subset hv_act hSp.2.1, ?_⟩, Finset.mem_insert_self _ _⟩
              intro i hi j hj hij hadj
              rcases Finset.mem_insert.mp hi with rfl | hi' <;>
                rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact hij rfl
              · apply hv_not; refine Finset.mem_biUnion.mpr ⟨j, hj', Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hadj.elim (fun h => Or.inl h.symm)
                    (fun ⟨e, he, h1, h2⟩ => Or.inr ⟨e, he, h2, h1⟩)⟩⟩
              · apply hv_not; refine Finset.mem_biUnion.mpr ⟨i, hi', Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hadj⟩⟩
              · exact hSp.2.2 i hi' j hj' hij hadj
            · intro ⟨S₁, v₁⟩ hp₁ ⟨S₂, v₂⟩ hp₂ heq
              have hv_eq : v₁ = v₂ := by
                have := congrArg Sigma.snd heq; exact this
              subst hv_eq
              have hset : insert v₁ S₁ = insert v₁ S₂ := congrArg Sigma.fst heq
              have hnot₁ : v₁ ∉ S₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₁).2).2
                (Finset.mem_biUnion.mpr ⟨v₁, h,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
              have hnot₂ : v₁ ∉ S₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₂).2).2
                (Finset.mem_biUnion.mpr ⟨v₁, h,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
              have hS_eq : S₁ = S₂ := by
                have := congrArg (fun T => T.erase v₁) hset
                simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
              subst hS_eq; rfl
            · intro ⟨T, v⟩ hTv
              have hT := (Finset.mem_sigma.mp hTv).1
              have hv := (Finset.mem_sigma.mp hTv).2
              have hTp := Finset.mem_filter.mp hT
              have hTc := (Finset.mem_powersetCard.mp hTp.1).2
              refine ⟨⟨T.erase v, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset v T).trans hTp.2.1,
                  by rw [Finset.card_erase_of_mem hv, hTc]; omega⟩,
                  (Finset.erase_subset v T).trans hTp.2.1,
                  fun i hi j hj =>
                    hTp.2.2 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)⟩,
                Finset.mem_sdiff.mpr ⟨hTp.2.1 hv, fun h => by
                  obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp h
                  exact hTp.2.2 u (Finset.mem_of_mem_erase hu) v hv (Finset.ne_of_mem_erase hu)
                    (Finset.mem_filter.mp huv).2⟩⟩, ?_⟩
              simp [Finset.insert_erase hv]
          have hhalf_R : (N : ℝ) / 2 ≤ ((N / 2 : ℕ) : ℝ) + 1 := by
            have := Nat.div_add_mod N 2
            have := Nat.mod_lt N (by norm_num : 0 < 2)
            have hR1 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
            linarith
          have hstep_R : ∀ S ∈ prev, (N : ℝ) / 2 ≤ ((act \ S.biUnion nbrs).card : ℝ) := by
            intro S hS
            have hSc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            have h1 : act.card ≤ (act \ S.biUnion nbrs).card + (S.biUnion nbrs).card := by
              have hsub : act ⊆ (act \ S.biUnion nbrs) ∪ S.biUnion nbrs := fun x hx =>
                if h : x ∈ S.biUnion nbrs then Finset.mem_union_right _ h
                else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hun : (S.biUnion nbrs).card ≤ r * (k * L + 1) := by
              calc (S.biUnion nbrs).card ≤ ∑ i ∈ S, (nbrs i).card := Finset.card_biUnion_le
                _ ≤ ∑ _i ∈ S, (k * L + 1) := Finset.sum_le_sum fun i _ => hnbrs_card i
                _ = r * (k * L + 1) := by simp [hSc]
            have h2 : r * (k * L + 1) ≤ N / 4 := (Nat.mul_le_mul_right _ (by
              omega : r ≤ l)).trans hindep_bd
            have hnat : N ≤ 2 * (act \ S.biUnion nbrs).card := by omega
            have hnatR : (N : ℝ) ≤ 2 * ((act \ S.biUnion nbrs).card : ℝ) := by exact_mod_cast hnat
            linarith
          have hdcR : ∑ S ∈ prev, ((act \ S.biUnion nbrs).card : ℝ) =
            ((r + 1 : ℕ) : ℝ) * (curr.card : ℝ) := by
            exact_mod_cast hdc
          calc ((N : ℝ) / 2) ^ (r + 1)
              = ((N : ℝ) / 2) ^ r * ((N : ℝ) / 2) := by ring
            _ ≤ ((r.factorial : ℝ) * (prev.card : ℝ)) * ((N : ℝ) / 2) := by gcongr
            _ = (r.factorial : ℝ) * (∑ _S ∈ prev, (N : ℝ) / 2) := by simp [mul_assoc]
            _ ≤ (r.factorial : ℝ) * ∑ S ∈ prev, ((act \ S.biUnion nbrs).card : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => hstep_R S hS) (by
                  positivity)
            _ = ((r + 1).factorial : ℝ) * (curr.card : ℝ) := by
                rw [hdcR, Nat.factorial_succ]; push_cast; ring
      have hind_lb : ((N : ℝ) / (2 * (l : ℝ))) ^ l ≤ (indSets.card : ℝ) := by
        have h1 := hord_count l le_rfl
        have hfac : (l.factorial : ℝ) ≤ (l : ℝ) ^ l := by
          exact_mod_cast Nat.factorial_le_pow l
        have h2 : (l.factorial : ℝ) * (indSets.card : ℝ) ≤ (l : ℝ) ^ l * (indSets.card : ℝ) :=
          mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
        rw [show (N : ℝ) / (2 * (l : ℝ)) = ((N : ℝ) / 2) / (l : ℝ) by ring, div_pow,
          div_le_iff₀ (by positivity)]
        linarith
      -- Pigeonhole over 3-sum colors `(ZMod 3 → Fin R → ZMod Q)`
      let color : Finset (Fin N) → (ZMod 3 → Fin R → ZMod Q) :=
        fun S s => ∑ i ∈ S, φ i s
      have : NeZero Q := ⟨by omega⟩
      let Gcard : ℕ := Fintype.card (ZMod 3 → Fin R → ZMod Q)
      have hGcard_le : (Gcard : ℝ) ≤ (N : ℝ) ^ (12 * (R : ℝ)) := by
        have hGeq : Gcard = (Q ^ R) ^ 3 := by
          simp [Gcard, ZMod.card, Fintype.card_fin]
        rw [hGeq, Nat.cast_pow, Nat.cast_pow]
        calc ((Q : ℝ) ^ R) ^ 3 = (Q : ℝ) ^ (3 * R) := by ring
          _ ≤ ((N : ℝ) ^ 4) ^ (3 * R) := by gcongr; exact_mod_cast hQ_le
          _ = (N : ℝ) ^ (12 * R) := by ring
          _ = (N : ℝ) ^ (12 * (R : ℝ)) := by rw [← Real.rpow_natCast]; push_cast; rfl
      have hex_fiber : ∃ c : ZMod 3 → Fin R → ZMod Q,
          (N : ℝ) ^ ((l : ℝ) / 2) < ((indSets.filter fun S => color S = c).card : ℝ) := by
        have hsum_c : ∑ c : ZMod 3 → Fin R → ZMod Q, (indSets.filter fun S => color S = c).card =
            indSets.card := by
          simpa using (Finset.card_eq_sum_card_fiberwise (s := indSets) (t := Finset.univ)
            (f := color) (fun _ _ => Finset.mem_univ _)).symm
        by_contra hno; push Not at hno
        have hsum_le : (indSets.card : ℝ) ≤ (Gcard : ℝ) * (N : ℝ) ^ ((l : ℝ) / 2) := by
          rw [show (indSets.card : ℝ) = ∑ c : ZMod 3 → Fin R → ZMod Q,
            ((indSets.filter fun S => color S = c).card : ℝ) by exact_mod_cast hsum_c.symm]
          calc ∑ c, ((indSets.filter fun S => color S = c).card : ℝ)
              ≤ ∑ _c : ZMod 3 → Fin R → ZMod Q, (N : ℝ) ^ ((l : ℝ) / 2) :=
                Finset.sum_le_sum fun c _ => hno c
            _ = (Gcard : ℝ) * (N : ℝ) ^ ((l : ℝ) / 2) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hGpos : (0 : ℝ) < (Gcard : ℝ) := by
          have : 0 < Gcard := Fintype.card_pos; exact_mod_cast this
        have hcontra := hpigeon_bd.trans_le (mul_le_mul_of_nonneg_right
          (hind_lb.trans hsum_le) (by positivity))
        have hcancel : (Gcard : ℝ) * (N : ℝ) ^ (-(12 * (R : ℝ))) ≤ 1 := by
          calc (Gcard : ℝ) * (N : ℝ) ^ (-(12 * (R : ℝ)))
              ≤ (N : ℝ) ^ (12 * (R : ℝ)) * (N : ℝ) ^ (-(12 * (R : ℝ))) := by gcongr
            _ = 1 := by rw [← Real.rpow_add hN_Rpos]; simp
        nlinarith [Real.rpow_pos_of_pos hN_Rpos ((l : ℝ) / 2)]
      obtain ⟨col, hF_gt⟩ := hex_fiber
      let F : Finset (Finset (Fin N)) := indSets.filter fun S => color S = col
      -- Spread core: choose `J ⊆ Fin N` maximizing `|J|` with `|F_J| ≥ |F| * N^(-|J|/2)`
      let goodCore : Finset (Fin N) → Prop := fun J =>
        (F.card : ℝ) * (N : ℝ) ^ (-((J.card : ℝ) / 2)) ≤ ((F.filter fun S => J ⊆ S).card : ℝ)
      let cores := (Finset.univ : Finset (Fin N)).powerset.filter goodCore
      have hcores_ne : cores.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
        simp [goodCore]⟩⟩
      obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image cores Finset.card hcores_ne
      have hJ_good : goodCore J := (Finset.mem_filter.mp hJ_mem).2
      let F_J := F.filter fun S => J ⊆ S
      have hFJ_pos : 0 < F_J.card := by
        have hF_pos : (0 : ℝ) < (F.card : ℝ) := lt_trans (Real.rpow_pos_of_pos hN_Rpos _) hF_gt
        have hpos : (0 : ℝ) < (F_J.card : ℝ) :=
          lt_of_lt_of_le (mul_pos hF_pos (Real.rpow_pos_of_pos hN_Rpos _)) hJ_good
        exact_mod_cast hpos
      have hJ_lt_l : J.card < l := by
        by_contra hge_l; push Not at hge_l
        obtain ⟨S0, hS0⟩ := Finset.card_pos.mp hFJ_pos
        have hS0_sub : J ⊆ S0 := (Finset.mem_filter.mp hS0).2
        have hS0_card : S0.card = l :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS0).1).1).1).2
        have hJ_eq : J = S0 := Finset.eq_of_subset_of_card_le hS0_sub (by omega)
        have hFJ_card : F_J.card ≤ 1 := by
          refine (Finset.card_le_one.mpr ?_)
          intro S₁ hS₁ S₂ hS₂
          have h1 := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hS₁).2
            (by
              rw [hJ_eq, hS0_card,
                (Finset.mem_powersetCard.mp
                  (Finset.mem_filter.mp
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).1).1).2])
          have h2 := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hS₂).2
            (by
              rw [hJ_eq, hS0_card,
                (Finset.mem_powersetCard.mp
                  (Finset.mem_filter.mp
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).1).1).2])
          exact h1.symm.trans h2
        have h1 : (F.card : ℝ) * (N : ℝ) ^ (-((l : ℝ) / 2)) ≤ 1 := by
          calc (F.card : ℝ) * (N : ℝ) ^ (-((l : ℝ) / 2))
              = (F.card : ℝ) * (N : ℝ) ^ (-((J.card : ℝ) / 2)) := by rw [hJ_eq, hS0_card]
            _ ≤ (F_J.card : ℝ) := hJ_good
            _ ≤ 1 := by exact_mod_cast hFJ_card
        have h2 : 1 < (F.card : ℝ) * (N : ℝ) ^ (-((l : ℝ) / 2)) := by
          have := mul_lt_mul_of_pos_right hF_gt (Real.rpow_pos_of_pos hN_Rpos (-((l : ℝ) / 2)))
          rw [← Real.rpow_add hN_Rpos] at this; simpa using this
        linarith
      -- Spread bound: for any `v ∉ J`, `|{S ∈ F_J : v ∈ S}| < |F_J| * N^(-1/2)`
      have hspread : ∀ v : Fin N, v ∉ J →
          ((F_J.filter fun S => v ∈ S).card : ℝ) < (F_J.card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        intro v hv
        by_contra hge_v; push Not at hge_v
        have hJv_card : (insert v J).card = J.card + 1 := Finset.card_insert_of_notMem hv
        have hJv_eq : F.filter (fun S => insert v J ⊆ S) = F_J.filter (fun S => v ∈ S) := by
          ext S
          simp only [F_J, Finset.mem_filter, Finset.insert_subset_iff]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
        have hJv_good : goodCore (insert v J) := by
          unfold goodCore; rw [hJv_eq, hJv_card]
          calc (F.card : ℝ) * (N : ℝ) ^ (-(((J.card + 1 : ℕ) : ℝ) / 2))
              = ((F.card : ℝ) * (N : ℝ) ^ (-((J.card : ℝ) / 2))) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
                rw [mul_assoc, ← Real.rpow_add hN_Rpos]; congr 2; push_cast; ring
            _ ≤ (F_J.card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by gcongr
            _ ≤ ((F_J.filter fun S => v ∈ S).card : ℝ) := hge_v
        have hmax :=
          hJ_max (insert v J)
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hJv_good⟩)
        omega
      -- Helper to pick a petal `P = S \ J` avoiding a forbidden set `forb` of size `≤ 2 * l * (1 +
      -- k * L)`
      have hpick_petal : ∀ forb : Finset (Fin N), forb.card ≤ 2 * l * (1 + k * L) →
          ∃ S ∈ F_J, Disjoint (S \ J) forb := by
        intro forb hfc
        have hbad_sum : ((F_J.filter fun S =>
          ¬ Disjoint (S \ J) forb).card : ℝ) < (F_J.card : ℝ) := by
          have hsub : (F_J.filter fun S => ¬ Disjoint (S \ J) forb) ⊆
              (forb \ J).biUnion (fun v => F_J.filter fun S => v ∈ S) := by
            intro S hS
            have h1 := Finset.mem_filter.mp hS
            obtain ⟨v, hvS, hvf⟩ := Finset.not_disjoint_iff.mp h1.2
            exact Finset.mem_biUnion.mpr ⟨v,
              Finset.mem_sdiff.mpr ⟨hvf, (Finset.mem_sdiff.mp hvS).2⟩,
              Finset.mem_filter.mpr ⟨h1.1, (Finset.mem_sdiff.mp hvS).1⟩⟩
          calc ((F_J.filter fun S => ¬ Disjoint (S \ J) forb).card : ℝ)
              ≤ (((forb \ J).biUnion (fun v => F_J.filter fun S => v ∈ S)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ ≤ ∑ v ∈ forb \ J, ((F_J.filter fun S => v ∈ S).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ forb \ J, (F_J.card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
                Finset.sum_le_sum fun v hv => (hspread v (Finset.mem_sdiff.mp hv).2).le
            _ = ((forb \ J).card : ℝ) * ((F_J.card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by simp
            _ ≤
              (2 * (l : ℝ) * (1 + (k : ℝ) * (L : ℝ))) *
                ((F_J.card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (by
                  have hcard_le : (forb \ J).card ≤ 2 * l * (1 + k * L) :=
                    (Finset.card_le_card Finset.sdiff_subset).trans hfc
                  exact_mod_cast hcard_le)
                  (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hN_Rpos _).le)
            _ < (N : ℝ) ^ ((1 : ℝ) / 2) * ((F_J.card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
                have hFJ_Rpos : (0 : ℝ) < (F_J.card : ℝ) := by exact_mod_cast hFJ_pos
                exact mul_lt_mul_of_pos_right hpetal_bd
                  (mul_pos hFJ_Rpos (Real.rpow_pos_of_pos hN_Rpos _))
            _ = (F_J.card : ℝ) := by
                rw [mul_left_comm, ← Real.rpow_add hN_Rpos,
                  show ((1 : ℝ) / 2) + (-(1 : ℝ) / 2) = 0 by ring, Real.rpow_zero, mul_one]
        have hlt : (F_J.filter fun S => ¬ Disjoint (S \ J) forb).card < F_J.card := by
          exact_mod_cast hbad_sum
        obtain ⟨S, hS_mem, hS_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨S, hS_mem, by
          by_contra hnd; exact hS_not (Finset.mem_filter.mpr ⟨hS_mem, hnd⟩)⟩
      -- Pick 3 petals `P₀, P₁, P₂` sequentially
      obtain ⟨S₀, hS₀, _⟩ := hpick_petal ∅ (by simp)
      let P₀ := S₀ \ J
      have hP₀_card : P₀.card ≤ l := by
        have hSc : S₀.card = l :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₀).1).1).1).2
        exact (Finset.card_le_card Finset.sdiff_subset).trans hSc.le
      let forb₁ := P₀.biUnion nbrs
      have hf₁ : forb₁.card ≤ 2 * l * (1 + k * L) := by
        calc forb₁.card ≤ ∑ i ∈ P₀, (nbrs i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ P₀, (k * L + 1) := Finset.sum_le_sum fun i _ => hnbrs_card i
          _ = P₀.card * (k * L + 1) := by simp
          _ ≤ 2 * l * (1 + k * L) := by
              rw [add_comm 1 (k * L)]; exact Nat.mul_le_mul_right _ (by omega : P₀.card ≤ 2 * l)
      obtain ⟨S₁, hS₁, hdisj₁⟩ := hpick_petal forb₁ hf₁
      let P₁ := S₁ \ J
      have hP₁_card : P₁.card ≤ l := by
        have hSc : S₁.card = l :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).1).1).2
        exact (Finset.card_le_card Finset.sdiff_subset).trans hSc.le
      let forb₂ := (P₀ ∪ P₁).biUnion nbrs
      have hf₂ : forb₂.card ≤ 2 * l * (1 + k * L) := by
        calc forb₂.card ≤ ∑ i ∈ P₀ ∪ P₁, (nbrs i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ P₀ ∪ P₁, (k * L + 1) := Finset.sum_le_sum fun i _ => hnbrs_card i
          _ = (P₀ ∪ P₁).card * (k * L + 1) := by simp
          _ ≤ (P₀.card + P₁.card) * (k * L + 1) := by gcongr; exact Finset.card_union_le _ _
          _ ≤ 2 * l * (1 + k * L) := by
              rw [add_comm 1 (k * L)]; exact Nat.mul_le_mul_right _ (by
                omega : P₀.card + P₁.card ≤ 2 * l)
      obtain ⟨S₂, hS₂, hdisj₂⟩ := hpick_petal forb₂ hf₂
      let P₂ := S₂ \ J
      have hP₂_card : P₂.card ≤ l := by
        have hSc : S₂.card = l :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).1).1).2
        exact (Finset.card_le_card Finset.sdiff_subset).trans hSc.le
      -- Petals are nonempty, pairwise disjoint, and their union `e := P₀ ∪ P₁ ∪ P₂` is independent!
      have hP_ne : ∀ S ∈ F_J, (S \ J).Nonempty := fun S hS => by
        have hSc : S.card = l :=
          (Finset.mem_powersetCard.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).1).2
        have hsub : J ⊆ S := (Finset.mem_filter.mp hS).2
        exact Finset.sdiff_nonempty.mpr (fun h => by
          have heq_SJ : S = J := Finset.Subset.antisymm h hsub
          exact absurd (by rw [← heq_SJ, hSc] : J.card = l) (by omega))
      have h01 : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun i hi₀ hi₁ =>
        Finset.disjoint_left.mp hdisj₁ hi₁ (Finset.mem_biUnion.mpr
          ⟨i, hi₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
      have h02 : Disjoint P₀ P₂ := Finset.disjoint_left.mpr fun i hi₀ hi₂ =>
        Finset.disjoint_left.mp hdisj₂ hi₂ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_union_left _ hi₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
      have h12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
        Finset.disjoint_left.mp hdisj₂ hi₂ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_union_right _ hi₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
      let enew : Finset (Fin N) := P₀ ∪ P₁ ∪ P₂
      have henew_ge : 3 ≤ enew.card := by
        have h1 : 1 ≤ P₀.card := Finset.card_pos.mpr (hP_ne S₀ hS₀)
        have h2 : 1 ≤ P₁.card := Finset.card_pos.mpr (hP_ne S₁ hS₁)
        have h3 : 1 ≤ P₂.card := Finset.card_pos.mpr (hP_ne S₂ hS₂)
        rw [show enew = (P₀ ∪ P₁) ∪ P₂ from rfl,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
          Finset.card_union_of_disjoint h01]
        omega
      have henew_le : enew.card ≤ k := by
        rw [show enew = (P₀ ∪ P₁) ∪ P₂ from rfl,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
          Finset.card_union_of_disjoint h01]
        dsimp only [k]; omega
      have henew_indep : ∀ i ∈ enew, ∀ j ∈ enew, i ≠ j → ¬ adj i j := by
        have hF_ind : ∀ S ∈ F_J, ∀ i ∈ S \ J, ∀ j ∈ S \ J, i ≠ j → ¬ adj i j :=
          fun S hS i hi j hj =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2.2
            i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1
        intro i hi j hj hij hadj
        have hmem_case : ∀ x ∈ enew, x ∈ P₀ ∨ x ∈ P₁ ∨ x ∈ P₂ := fun x hx => by
          rcases Finset.mem_union.mp hx with h | h
          · rcases Finset.mem_union.mp h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h)
        rcases hmem_case i hi with hi0 | hi1 | hi2 <;> rcases hmem_case j hj with hj0 | hj1 | hj2
        · exact hF_ind S₀ hS₀ i hi0 j hj0 hij hadj
        · exact Finset.disjoint_left.mp hdisj₁ hj1 (Finset.mem_biUnion.mpr
            ⟨i, hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
        · exact Finset.disjoint_left.mp hdisj₂ hj2 (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_union_left _ hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
        · exact Finset.disjoint_left.mp hdisj₁ hi1 (Finset.mem_biUnion.mpr
            ⟨j, hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.elim (fun h => Or.inl h.symm)
              (fun ⟨e, he, h1, h2⟩ => Or.inr ⟨e, he, h2, h1⟩)⟩⟩)
        · exact hF_ind S₁ hS₁ i hi1 j hj1 hij hadj
        · exact Finset.disjoint_left.mp hdisj₂ hj2 (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_union_right _ hi1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
        · exact Finset.disjoint_left.mp hdisj₂ hi2 (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_union_left _ hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hadj.elim (fun h => Or.inl h.symm) (fun ⟨e, he, h1, h2⟩ => Or.inr ⟨e, he, h2, h1⟩)⟩⟩)
        · exact Finset.disjoint_left.mp hdisj₂ hi2 (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_union_right _ hj1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hadj.elim (fun h => Or.inl h.symm) (fun ⟨e, he, h1, h2⟩ => Or.inr ⟨e, he, h2, h1⟩)⟩⟩)
        · exact hF_ind S₂ hS₂ i hi2 j hj2 hij hadj
      have henew_sub_act : enew ⊆ act := by
        intro i hi
        have hF_act : ∀ S ∈ F_J, S \ J ⊆ act := fun S hS =>
          Finset.sdiff_subset.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2.1
        rcases Finset.mem_union.mp hi with h | h
        · rcases Finset.mem_union.mp h with h' | h'
          · exact hF_act S₀ hS₀ h'
          · exact hF_act S₁ hS₁ h'
        · exact hF_act S₂ hS₂ h
      have henew_not_E : enew ∉ E := by
        intro hmem
        have ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ enew, ∃ j ∈ enew, i ≠ j := by
          have : 1 < enew.card := by omega
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp this
          exact ⟨i, hi, j, hj, hij⟩
        exact henew_indep i hi j hj hij (Or.inr ⟨enew, hmem, hi, hj⟩)
      -- Assign constant trits `0, 1, 2` on `P₀, P₁, P₂`
      let anew : Fin N → ZMod 3 := fun i => if i ∈ P₀ then 0 else if i ∈ P₁ then 1 else 2
      have hpetal_sum_eq : ∀ s : ZMod 3,
          ∑ i ∈ P₁, φ i s = ∑ i ∈ P₀, φ i s ∧ ∑ i ∈ P₂, φ i s = ∑ i ∈ P₀, φ i s := by
        intro s
        have hsum_split : ∀ S ∈ F_J, ∑ i ∈ S \ J, φ i s + ∑ i ∈ J, φ i s = col s := fun S hS => by
          rw [Finset.sum_sdiff (Finset.mem_filter.mp hS).2]
          exact congrFun (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 s
        exact ⟨add_right_cancel ((hsum_split S₁ hS₁).trans (hsum_split S₀ hS₀).symm),
               add_right_cancel ((hsum_split S₂ hS₂).trans (hsum_split S₀ hS₀).symm)⟩
      have henew_phase : ∀ t : ZMod 3,
          ∑ i ∈ enew, φ i (anew i + t) = ∑ i ∈ enew, φ i (anew i) := by
        have hval : ∀ t : ZMod 3, ∑ i ∈ enew, φ i (anew i + t) =
            ∑ i ∈ P₀, φ i t + ∑ i ∈ P₀, φ i (1 + t) + ∑ i ∈ P₀, φ i (2 + t) := fun t => by
          rw [show enew = (P₀ ∪ P₁) ∪ P₂ from rfl,
            Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
            Finset.sum_union h01]
          have h0 : ∑ i ∈ P₀, φ i (anew i + t) = ∑ i ∈ P₀, φ i t :=
            Finset.sum_congr rfl fun i hi => by simp [anew, hi]
          have h1 : ∑ i ∈ P₁, φ i (anew i + t) = ∑ i ∈ P₀, φ i (1 + t) := by
            calc ∑ i ∈ P₁, φ i (anew i + t) = ∑ i ∈ P₁, φ i (1 + t) :=
                  Finset.sum_congr rfl fun i hi => by
                    simp [anew, Finset.disjoint_left.mp h01.symm hi, hi]
              _ = ∑ i ∈ P₀, φ i (1 + t) := (hpetal_sum_eq (1 + t)).1
          have h2 : ∑ i ∈ P₂, φ i (anew i + t) = ∑ i ∈ P₀, φ i (2 + t) := by
            calc ∑ i ∈ P₂, φ i (anew i + t) = ∑ i ∈ P₂, φ i (2 + t) :=
                  Finset.sum_congr rfl fun i hi => by
                    simp [anew, Finset.disjoint_left.mp h02.symm hi,
                      Finset.disjoint_left.mp h12.symm hi]
              _ = ∑ i ∈ P₀, φ i (2 + t) := (hpetal_sum_eq (2 + t)).2
          rw [h0, h1, h2]
        intro t
        have := hval t
        have h0' := hval 0
        simp only [add_zero] at h0'
        rw [this, h0']
        fin_cases t
        · change (∑ i ∈ P₀, φ i 0 + ∑ i ∈ P₀, φ i (1 + 0) + ∑ i ∈ P₀, φ i (2 + 0)) = _
          simp only [add_zero]
        · change (∑ i ∈ P₀, φ i 1 + ∑ i ∈ P₀, φ i (1 + 1) + ∑ i ∈ P₀, φ i (2 + 1)) = _
          rw [show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide]; abel
        · change (∑ i ∈ P₀, φ i 2 + ∑ i ∈ P₀, φ i (1 + 2) + ∑ i ∈ P₀, φ i (2 + 2)) = _
          rw [show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide]; abel
      refine ⟨insert enew E, fun e => if e = enew then anew else assign e,
        by rw [Finset.card_insert_of_notMem henew_not_E, hcard],
        fun e he => (Finset.mem_insert.mp he).elim (fun h => h ▸ henew_ge) (hge e),
        fun e he => (Finset.mem_insert.mp he).elim (fun h => h ▸ henew_le) (hle e),
        fun i => ?_, fun i j hij => ?_, fun e he t => ?_⟩
      · by_cases hi : i ∈ enew
        · rw [Finset.filter_insert, ite_eq_left hi, Finset.card_insert_of_notMem
            (fun h => henew_not_E (Finset.mem_filter.mp h).1)]
          have hact_i := henew_sub_act hi
          exact (Finset.mem_filter.mp hact_i).2
        · rw [Finset.filter_insert, ite_eq_right hi]; exact hdeg i
      · by_cases hij_in : i ∈ enew ∧ j ∈ enew
        · rw [Finset.filter_insert, ite_eq_left hij_in]
          have h0 : (E.filter fun e => i ∈ e ∧ j ∈ e) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he ⟨hi, hj⟩ =>
              henew_indep i hij_in.1 j hij_in.2 hij (Or.inr ⟨e, he, hi, hj⟩)
          rw [h0]; simp
        · rw [Finset.filter_insert, ite_eq_right hij_in]; exact hpdeg i j hij
      · rcases Finset.mem_insert.mp he with rfl | he'
        · simpa using henew_phase t
        · have hne : e ≠ enew := fun h => henew_not_E (h ▸ he')
          simpa [hne] using hph e he' t
  obtain ⟨E, assign, hcard, hge, hle, hdeg, hpdeg, hph⟩ := hind M le_rfl
  exact ⟨⟨E, hcard, hge, hle, hdeg, hpdeg, assign, hph⟩⟩

set_option maxHeartbeats 2400000 in
-- Large single-theorem proof body (Hoeffding, Shearer weights, PSD kernel, first-exit control).
/-- Small-`R` case of the block averaging kernel (`192 * R ≤ log N / 100`),
using short supports, Hoeffding concentration on good words, Shearer inclusion-exclusion
weights on disjoint compatible supports, and first-exit control on the resampling chain. -/
theorem block_averaging_kernel_small_R {N Q R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
    (hN_def : N = Nat.sqrt n) (hQ_def : Q = 32 * n)
    (hN_ge : P_R R ≤ N)
    (hsmall : 192 * (R : ℝ) ≤ Real.log (N : ℝ) / 100)
    (φ : Fin N → ZMod 3 → (Fin R → ZMod Q)) :
    Nonempty (BlockKernel N Q R n φ) := by
  classical
  set l : ℕ := 64 * R with hl_def
  set k : ℕ := 3 * l with hk_def
  set M : ℕ := Nat.floor ((N : ℝ) ^ ((5 : ℝ) / 4)) with hM_def
  set L : ℕ := (4 * k * M + N - 1) / N with hL_def
  have hNpos : 0 < N := lt_of_lt_of_le (P_R_pos R) hN_ge
  have hN_Rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hk_eq : k = 192 * R := by dsimp only [k, l]; ring
  have hk_ge : 192 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_log : (k : ℝ) ≤ Real.log (N : ℝ) / 100 := by
    rw [hk_eq]; push_cast; exact hsmall
  have hlog_ge : (19200 : ℝ) ≤ Real.log (N : ℝ) := by
    have : (192 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hN_ge12 : 12 ≤ N := (P_R_ge_12 R).trans hN_ge
  have hn_le : n ≤ 4 * N ^ 2 := by
    have hlt : n < (N + 1) ^ 2 := by rw [hN_def]; exact Nat.lt_succ_sqrt' n
    have h1 : (N + 1) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    omega
  have hQ_le : Q ≤ N ^ 4 := by
    rw [hQ_def]
    have h128 : 128 ≤ N ^ 2 := by
      have h12 : 12 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN_ge12 2
      have h144 : 128 ≤ 12 ^ 2 := by norm_num
      exact h144.trans h12
    calc 32 * n ≤ 32 * (4 * N ^ 2) := Nat.mul_le_mul_left 32 hn_le
      _ = 128 * N ^ 2 := by ring
      _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ h128
      _ = N ^ 4 := by ring
  have hQpos : 1 ≤ Q := by rw [hQ_def]; omega
  obtain ⟨SS⟩ := exists_short_supports hR hQpos hQ_le hsmall φ
  -- Weight parameters
  let p_e : Finset (Fin N) → ℝ := fun e => (3 : ℝ) ^ (1 - (e.card : ℤ))
  let τ : ℝ := (N : ℝ) / (100 * (k : ℝ) ^ 2)
  let a : ℝ := τ / (M : ℝ)
  have hpow_exp : ∀ α : ℝ, (N : ℝ) ^ α = Real.exp (α * Real.log (N : ℝ)) := fun α => by
    rw [Real.rpow_def_of_pos hN_Rpos, mul_comm]
  have hN_ge_exp : ∀ (m : ℕ) (α : ℝ), 0 < α →
      (α * Real.log (N : ℝ)) ^ m / (m.factorial : ℝ) ≤ (N : ℝ) ^ α := fun m α hα => by
    rw [hpow_exp]; exact Real.pow_div_factorial_le_exp _ (by positivity) m
  have hN54_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have := hN_ge_exp 1 (5 / 4) (by norm_num)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this; linarith
  have hM_pos : 1 ≤ M := Nat.floor_pos.mpr (by linarith)
  have hM_Rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_lb : (N : ℝ) ^ ((5 : ℝ) / 4) / 2 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ ((5 : ℝ) / 4)); linarith
  have hM_ub : (M : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hN_le_M : (N : ℝ) ≤ (M : ℝ) := by
    have h14 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have := hN_ge_exp 1 (1 / 4) (by norm_num)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this; linarith
    have : (N : ℝ) ^ ((5 : ℝ) / 4) = (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add hN_Rpos, Real.rpow_one]
    nlinarith
  have ha_pos : 0 < a := by dsimp only [a, τ]; positivity
  -- Compatibility predicate & weights `z_e(x)`, `D_i(x)`
  let compat : Finset (Fin N) → (Fin N → ZMod 3) → Prop :=
    fun e x => ∃ t : ZMod 3, ∀ i ∈ e, x i = SS.assign e i + t
  let z_e : (Fin N → ZMod 3) → Finset (Fin N) → ℝ :=
    fun x e => if compat e x then a / p_e e else 0
  let D_i : (Fin N → ZMod 3) → Fin N → ℝ :=
    fun x i => ∑ e ∈ SS.E.filter (fun e => i ∈ e), z_e x e
  let isGood : (Fin N → ZMod 3) → Prop :=
    fun x => ∀ i : Fin N, D_i x i ≤ 1 / (4 * (k : ℝ))
  have hz_nonneg : ∀ x e, 0 ≤ z_e x e := fun x e => by
    dsimp only [z_e, p_e]; split_ifs <;> positivity
  have hpe_pos : ∀ e, 0 < p_e e := fun e => by dsimp only [p_e]; positivity
  have hinv_pe_le : ∀ e ∈ SS.E, (p_e e)⁻¹ ≤ (3 : ℝ) ^ k := fun e he => by
    dsimp only [p_e]; rw [← zpow_neg, show -(1 - (e.card : ℤ)) = ((e.card - 1 : ℕ) : ℤ) by
      have := SS.card_ge e he; omega, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by have := SS.card_le e he; omega)
  -- `3^k ≤ exp(2k)` and `3^(2k) ≤ N^(1/25)`
  have h3k_le : (3 : ℝ) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := by
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num); linarith
    rw [show (3 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 3) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm],
      hpow_exp]
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * Real.log 3 ≤ 2 * (k : ℝ) := by nlinarith
    linarith
  have h32k_le : (3 : ℝ) ^ (2 * k) ≤ (N : ℝ) ^ ((1 : ℝ) / 25) := by
    calc (3 : ℝ) ^ (2 * k) = ((3 : ℝ) ^ k) ^ 2 := by ring
      _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 := by gcongr
      _ = (N : ℝ) ^ ((1 : ℝ) / 25) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_Rpos.le]; norm_num
  -- Hoeffding bound: `Pr[¬ isGood] ≤ exp(-N^(1/6))`
  have hPr_bad : (3 : ℝ) ^ (-(N : ℤ)) *
      ((Finset.univ.filter fun x : Fin N → ZMod 3 => ¬ isGood x).card : ℝ) ≤
      Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 6)) := by
    -- Conditional on `x i = c`, the events `compat e x` for `e ∈ J_i := {e ∈ E | i ∈ e}` depend on
    -- pairwise disjoint subsets `e.erase i` and each has probability `p_e e`!
    have hcond : ∀ (i : Fin N) (c : ZMod 3),
        (3 : ℝ) ^ (-(N : ℤ)) *
          ((Finset.univ.filter fun x : Fin N → ZMod 3 =>
            x i = c ∧ 1 / (4 * (k : ℝ)) < D_i x i).card : ℝ) ≤
        (1 / 3 : ℝ) * Real.exp (-2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := by
      intro i c
      let J := SS.E.filter fun e => i ∈ e
      let r : Finset (Fin N) → ℝ := fun e => a / p_e e
      have hJ_disj : (J : Set (Finset (Fin N))).PairwiseDisjoint (fun e => e.erase i) := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint (e₁.erase i) (e₂.erase i)
        rw [Finset.disjoint_left]; intro j hj₁ hj₂
        have hji : i ≠ j := (Finset.mem_erase.mp hj₁).1.symm
        have hpd := SS.pair_deg_le i j hji
        have h2sub : ({e₁, e₂} : Finset (Finset (Fin N))) ⊆
            SS.E.filter fun e => i ∈ e ∧ j ∈ e := fun e he => by
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1,
              (Finset.mem_filter.mp he₁).2, Finset.mem_of_mem_erase hj₁⟩
          · rw [Finset.mem_singleton.mp he']
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1,
              (Finset.mem_filter.mp he₂).2, Finset.mem_of_mem_erase hj₂⟩
        have hcard2 := (Finset.card_le_card h2sub).trans hpd
        rw [Finset.card_pair hne] at hcard2; omega
      let rem : Finset (Fin N) := (Finset.univ.erase i) \ J.biUnion (fun e => e.erase i)
      -- Decompose `x` with `x i = c` into `(x|_{e.erase i})_{e ∈ J}` and `x|_{rem}`
      have hfiber_sum :
          ((Finset.univ.filter fun x : Fin N → ZMod 3 =>
            x i = c ∧ 1 / (4 * (k : ℝ)) < D_i x i).card : ℝ) =
          (3 : ℝ) ^ (N - 1) * ∑ S ∈ J.powerset,
            (if 1 / (4 * (k : ℝ)) < ∑ e ∈ S, r e then
              (∏ e ∈ S, p_e e) * (∏ e ∈ J \ S, (1 - p_e e)) else 0) := by
        -- Partition by the exact set `S = {e ∈ J : compat e x}`
        have hpart :
            (Finset.univ.filter fun x : Fin N → ZMod 3 =>
              x i = c ∧ 1 / (4 * (k : ℝ)) < D_i x i).card =
            ∑ S ∈ J.powerset,
              if 1 / (4 * (k : ℝ)) < ∑ e ∈ S, r e then
                (Finset.univ.filter fun x : Fin N → ZMod 3 =>
                  x i = c ∧ (∀ e ∈ S, compat e x) ∧ (∀ e ∈ J \ S, ¬ compat e x)).card
              else 0 := by
          let cls : (Fin N → ZMod 3) → Finset (Finset (Fin N)) :=
            fun x => J.filter fun e => compat e x
          rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := J.powerset)
            (fun x _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSsub := Finset.mem_powerset.mp hS
          split_ifs with hgt
          · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
            constructor
            · rintro ⟨⟨hxc, _⟩, hceq⟩
              refine ⟨hxc, fun e he => by
                have := hceq ▸ he; exact (Finset.mem_filter.mp this).2,
                fun e he hcomp => (Finset.mem_sdiff.mp he).2
                  (hceq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hcomp⟩)⟩
            · rintro ⟨hxc, h1, h2⟩
              have hceq : J.filter (fun e => compat e x) = S := by
                ext e; constructor
                · intro he; by_contra hnot
                  exact h2 e (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, hnot⟩)
                    (Finset.mem_filter.mp he).2
                · intro he; exact Finset.mem_filter.mpr ⟨hSsub he, h1 e he⟩
              have hDi : D_i x i = ∑ e ∈ S, r e := by
                dsimp only [D_i, z_e]
                rw [← Finset.sum_filter, hceq]
              exact ⟨⟨hxc, hDi ▸ hgt⟩, hceq⟩
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx hceq
            have hDi_gt := ((Finset.mem_filter.mp hx).2).2
            have hDi : D_i x i = ∑ e ∈ S, r e := by
              dsimp only [D_i, z_e]
              rw [← Finset.sum_filter]
              exact congrArg (fun T => ∑ e ∈ T, a / p_e e) hceq
            exact hgt (hDi ▸ hDi_gt)
        rw [hpart, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSsub := Finset.mem_powerset.mp hS
        split_ifs with hgt
        · -- Count exact factorized words: `∏_{e ∈ S} 1 * ∏_{e ∈ J \ S} (3^(|e|-1) - 1) * 3^(|rem|)`
          let eCoord : (Fin N → ZMod 3) ≃
              (ZMod 3 × ((e : J) → (↥(e.1.erase i) → ZMod 3)) × (↥rem → ZMod 3)) :=
            { toFun := fun x => (x i, fun e j => x j.1, fun j => x j.1)
              invFun := fun ⟨c0, fJ, fR⟩ j =>
                if hji : j = i then c0
                else if hj : ∃ e : J, j ∈ e.1.erase i then fJ hj.choose ⟨j, hj.choose_spec⟩
                else fR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
                  fun hb => by
                    obtain ⟨e, heJ, hje⟩ := Finset.mem_biUnion.mp hb
                    exact hj ⟨⟨e, heJ⟩, hje⟩⟩⟩
              left_inv := fun x => funext fun j => by
                dsimp only; split_ifs with h1 h2
                · rw [h1]
                · rfl
                · rfl
              right_inv := fun ⟨c0, fJ, fR⟩ => by
                refine Prod.ext (by simp) (Prod.ext ?_ ?_)
                · funext ⟨e, he⟩ ⟨j, hj⟩
                  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                  have hex : ∃ e' : J, j ∈ e'.1.erase i := ⟨⟨e, he⟩, hj⟩
                  simp only [dite_eq_right hji, dite_eq_left hex]
                  have heeq : hex.choose = ⟨e, he⟩ := by
                    by_contra hne
                    exact Finset.disjoint_left.mp
                      (hJ_disj hex.choose.2 he (fun h => hne (Subtype.ext h)))
                      hex.choose_spec hj
                  have hf : ∀ (a b : J) (h : a = b) (ha : j ∈ a.1.erase i) (hb : j ∈ b.1.erase i),
                      fJ a ⟨j, ha⟩ = fJ b ⟨j, hb⟩ := by
                    rintro a _ rfl _ _; rfl
                  exact hf hex.choose ⟨e, he⟩ heeq hex.choose_spec hj
                · funext ⟨j, hj⟩
                  have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
                  have hn : ¬ ∃ e : J, j ∈ e.1.erase i := fun ⟨e, he⟩ =>
                    (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨e.1, e.2, he⟩)
                  dsimp only; rw [dite_eq_right hji, dite_eq_right hn] }
          have hcompat_iff : ∀ (x : Fin N → ZMod 3) (e : Finset (Fin N)),
              e ∈ J → x i = c →
              (compat e x ↔ ∀ j ∈ e.erase i, x j = SS.assign e j + (c - SS.assign e i)) := by
            intro x e he hxc
            have hi_e : i ∈ e := (Finset.mem_filter.mp he).2
            constructor
            · rintro ⟨t, ht⟩ j hj
              have hti : t = c - SS.assign e i := by
                have := ht i hi_e; rw [hxc] at this; linear_combination -this
              rw [hti] at ht; exact ht j (Finset.mem_of_mem_erase hj)
            · intro h; refine ⟨c - SS.assign e i, fun j hj => ?_⟩
              by_cases hji : j = i
              · subst hji; simp [hxc]
              · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
          let goodFun : ∀ e : J, Finset (↥(e.1.erase i) → ZMod 3) := fun e =>
            if e.1 ∈ S then {fun j => SS.assign e.1 j.1 + (c - SS.assign e.1 i)}
            else Finset.univ.erase (fun j => SS.assign e.1 j.1 + (c - SS.assign e.1 i))
          have hcard_eq :
              (Finset.univ.filter fun x : Fin N → ZMod 3 =>
                x i = c ∧ (∀ e ∈ S, compat e x) ∧ (∀ e ∈ J \ S, ¬ compat e x)).card =
              (∏ e : J, (goodFun e).card) * 3 ^ rem.card := by
            have h1 : (Finset.univ.filter fun x : Fin N → ZMod 3 =>
                x i = c ∧ (∀ e ∈ S, compat e x) ∧ (∀ e ∈ J \ S, ¬ compat e x)).card =
                (({c} : Finset (ZMod 3)) ×ˢ
                  ((Fintype.piFinset goodFun) ×ˢ (Finset.univ : Finset (↥rem → ZMod 3)))).card := by
              refine Finset.card_bij (fun x _ => eCoord x) ?_ (fun _ _ _ _ h =>
                eCoord.injective h) ?_
              · intro x hx
                obtain ⟨hxc, hS1, hS2⟩ := (Finset.mem_filter.mp hx).2
                refine Finset.mem_product.mpr ⟨by simp [eCoord, hxc],
                  Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun e => ?_, Finset.mem_univ _⟩⟩
                dsimp only [goodFun, eCoord]
                by_cases heS : e.1 ∈ S
                · rw [ite_eq_left heS, Finset.mem_singleton]
                  funext ⟨j, hj⟩; exact (hcompat_iff x e.1 e.2 hxc).mp (hS1 e.1 heS) j hj
                · rw [ite_eq_right heS]
                  exact Finset.mem_erase.mpr ⟨fun heq => hS2 e.1 (Finset.mem_sdiff.mpr ⟨e.2, heS⟩)
                    ((hcompat_iff x e.1 e.2 hxc).mpr fun j hj => by
                      have := congrFun heq ⟨j, hj⟩; exact this), Finset.mem_univ _⟩
              · intro ⟨c0, fJ, fR⟩ hp
                have hc0 : c0 = c := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
                have hfJ :=
                  Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
                refine ⟨eCoord.symm (c0, fJ, fR), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  eCoord.apply_symm_apply _⟩
                have hxi : eCoord.symm (c0, fJ, fR) i = c := by
                  have := congrArg Prod.fst (eCoord.apply_symm_apply (c0, fJ, fR))
                  exact this.trans hc0
                refine ⟨hxi, fun e heS => ?_, fun e heD => ?_⟩
                · have hfe := hfJ ⟨e, hSsub heS⟩
                  simp only [goodFun, ite_eq_left heS, Finset.mem_singleton] at hfe
                  refine (hcompat_iff _ e (hSsub heS) hxi).mpr fun j hj => ?_
                  have hcoord : eCoord.symm (c0, fJ, fR) j = fJ ⟨e, hSsub heS⟩ ⟨j, hj⟩ := by
                    have := congrFun (congrFun (congrArg (fun p => p.2.1)
                      (eCoord.apply_symm_apply (c0, fJ, fR))) ⟨e, hSsub heS⟩) ⟨j, hj⟩
                    exact this
                  rw [hcoord, hfe]
                · have heJ := (Finset.mem_sdiff.mp heD).1
                  have heNot := (Finset.mem_sdiff.mp heD).2
                  have hfe := hfJ ⟨e, heJ⟩
                  simp only [goodFun, ite_eq_right heNot, Finset.mem_erase] at hfe
                  intro hcomp
                  apply hfe.1; funext ⟨j, hj⟩
                  have hcoord : eCoord.symm (c0, fJ, fR) j = fJ ⟨e, heJ⟩ ⟨j, hj⟩ := by
                    have := congrFun (congrFun (congrArg (fun p => p.2.1)
                      (eCoord.apply_symm_apply (c0, fJ, fR))) ⟨e, heJ⟩) ⟨j, hj⟩
                    exact this
                  rw [← hcoord]
                  exact (hcompat_iff _ e heJ hxi).mp hcomp j hj
            rw [h1, Finset.card_product, Finset.card_singleton, one_mul,
              Finset.card_product, Fintype.card_piFinset, Finset.card_univ,
              Fintype.card_fun, ZMod.card, Fintype.card_coe]
          rw [hcard_eq, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
          -- Rewrite each factor as `3^(|e|-1) * p_e e` (if `e ∈ S`) or `3^(|e|-1) * (1 - p_e e)`
          have hsum_er : ∑ e : J, (e.1.erase i).card + rem.card = N - 1 := by
            have hbu : (J.biUnion fun e => e.erase i).card = ∑ e : J, (e.1.erase i).card := by
              rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hJ_disj he₁ he₂ hne),
                ← Finset.sum_coe_sort J (fun e => (e.erase i).card)]
            have hsub_u : J.biUnion (fun e => e.erase i) ⊆ Finset.univ.erase i := fun j hj => by
              obtain ⟨e, _, hje⟩ := Finset.mem_biUnion.mp hj
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hje).1, Finset.mem_univ _⟩
            rw [← hbu, show rem = (Finset.univ.erase i) \ J.biUnion (fun e => e.erase i) from rfl,
              add_comm, Finset.card_sdiff_add_card_eq_card hsub_u,
                Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          have hprod_eq :
              (∏ e : J, ((goodFun e).card : ℝ)) =
              (∏ e : J, (3 : ℝ) ^ (e.1.erase i).card) *
              ((∏ e ∈ S, p_e e) * (∏ e ∈ J \ S, (1 - p_e e))) := by
            have hfval : ∀ e : J, ((goodFun e).card : ℝ) =
                (3 : ℝ) ^ (e.1.erase i).card * (if e.1 ∈ S then p_e e.1 else 1 - p_e e.1) := by
              intro e
              have hcard_e : (e.1.erase i).card = e.1.card - 1 :=
                Finset.card_erase_of_mem (Finset.mem_filter.mp e.2).2
              have hpe_eq : (3 : ℝ) ^ (e.1.erase i).card * p_e e.1 = 1 := by
                dsimp only [p_e]; rw [← zpow_natCast (3 : ℝ), ← zpow_add₀ (by norm_num),
                  show ((e.1.erase i).card : ℤ) + (1 - (e.1.card : ℤ)) = 0 by
                    have := SS.card_ge e.1 (Finset.mem_filter.mp e.2).1; omega, zpow_zero]
              dsimp only [goodFun]
              split_ifs with heS
              · simp [hpe_eq]
              · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fun, ZMod.card, Fintype.card_coe,
                  Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
                  Nat.cast_one]
                linarith
            simp_rw [hfval, Finset.prod_mul_distrib]; congr 1
            rw [Finset.prod_coe_sort J (fun e => if e ∈ S then p_e e else 1 - p_e e),
              ← Finset.prod_filter_mul_prod_filter_not J (fun e => e ∈ S)]
            congr 1
            · refine Finset.prod_congr (by
                ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hSsub h)
                fun e he => by rw [ite_eq_left he]
            · refine Finset.prod_congr (by ext e; simp [Finset.mem_sdiff]) fun e he => by
                rw [ite_eq_right (Finset.mem_sdiff.mp he).2]
          rw [hprod_eq, mul_right_comm, Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_er]
        · simp
      -- Apply `hoeffding_indep_upper`
      have hμ_le : ∑ e ∈ J, p_e e * r e ≤ 1 / (20 * (k : ℝ)) := by
        have hterm : ∀ e ∈ J, p_e e * r e = a := fun e _ => mul_div_cancel₀ a (hpe_pos e).ne'
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hdeg_J : (J.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast SS.deg_le i
        have hL_le : (L : ℝ) ≤ 4 * (k : ℝ) * (M : ℝ) / (N : ℝ) + 1 := by
          have h1 : L * N ≤ 4 * k * M + N :=
            (Nat.div_mul_le_self (4 * k * M + N - 1) N).trans (Nat.sub_le _ _)
          have h1R : (L : ℝ) * (N : ℝ) ≤ 4 * (k : ℝ) * (M : ℝ) + (N : ℝ) := by exact_mod_cast h1
          have h2 : (4 * (k : ℝ) * (M : ℝ) / (N : ℝ) + 1) * (N : ℝ) =
            4 * (k : ℝ) * (M : ℝ) + (N : ℝ) := by
            field_simp [hN_Rpos.ne']
          exact (mul_le_mul_iff_left₀ hN_Rpos).mp (by rw [h2]; exact h1R)
        have hLa : (L : ℝ) * a ≤ 1 / (25 * (k : ℝ)) + a := by
          have : (4 * (k : ℝ) * (M : ℝ) / (N : ℝ)) * a = 1 / (25 * (k : ℝ)) := by
            dsimp only [a, τ]; field_simp [hN_Rpos.ne', hM_Rpos.ne', hk_pos.ne']; ring
          have h1 : (L : ℝ) * a ≤ (4 * (k : ℝ) * (M : ℝ) / (N : ℝ) + 1) * a :=
            mul_le_mul_of_nonneg_right hL_le ha_pos.le
          linarith [this]
        have ha_le : a ≤ 1 / (100 * (k : ℝ)) := by
          dsimp only [a, τ]
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hNM_k : (N : ℝ) * (100 * (k : ℝ)) ≤ 1 * (100 * (k : ℝ) ^ 2 * (M : ℝ)) := by
            rw [one_mul, mul_comm (100 * (k : ℝ) ^ 2) (M : ℝ)]
            exact mul_le_mul hN_le_M (by nlinarith only [hk1] : (100 * (k : ℝ)) ≤ 100 * (k : ℝ) ^ 2)
              (by positivity) (by positivity)
          exact hNM_k
        have h1 : (J.card : ℝ) * a ≤ (L : ℝ) * a := mul_le_mul_of_nonneg_right hdeg_J ha_pos.le
        have h2 : 1 / (25 * (k : ℝ)) + 1 / (100 * (k : ℝ)) = 1 / (20 * (k : ℝ)) := by
          field_simp [hk_pos.ne']; ring
        linarith
      set V : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 25) / (1000 * (k : ℝ) ^ 3)
      have hV_pos : 0 < V := by dsimp only [V]; positivity
      have hV_bd : ∑ e ∈ J, r e ^ 2 ≤ V := by
        have hterm : ∀ e ∈ J, r e ^ 2 ≤ a ^ 2 * (3 : ℝ) ^ (2 * k) := fun e he => by
          dsimp only [r]
          rw [div_eq_mul_inv, mul_pow, show ((3 : ℝ) ^ (2 * k)) = ((3 : ℝ) ^ k) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (hinv_pe_le e (Finset.mem_filter.mp he).1) 2) (sq_nonneg a)
        have hsum1 : ∑ e ∈ J, r e ^ 2 ≤ (L : ℝ) * a * a * (3 : ℝ) ^ (2 * k) := by
          calc ∑ e ∈ J, r e ^ 2 ≤ ∑ _e ∈ J, a ^ 2 * (3 : ℝ) ^ (2 * k) :=
                Finset.sum_le_sum hterm
            _ = (J.card : ℝ) * (a ^ 2 * (3 : ℝ) ^ (2 * k)) := by simp
            _ ≤ (L : ℝ) * (a ^ 2 * (3 : ℝ) ^ (2 * k)) := by
                gcongr; exact_mod_cast SS.deg_le i
            _ = (L : ℝ) * a * a * (3 : ℝ) ^ (2 * k) := by ring
        have hLa : (L : ℝ) * a ≤ 1 / (20 * (k : ℝ)) := by
          have hL_le : (L : ℝ) ≤ 4 * (k : ℝ) * (M : ℝ) / (N : ℝ) + 1 := by
            have h1 : L * N ≤ 4 * k * M + N :=
              (Nat.div_mul_le_self (4 * k * M + N - 1) N).trans (Nat.sub_le _ _)
            have h1R : (L : ℝ) * (N : ℝ) ≤ 4 * (k : ℝ) * (M : ℝ) + (N : ℝ) := by exact_mod_cast h1
            have h2 : (4 * (k : ℝ) * (M : ℝ) / (N : ℝ) + 1) * (N : ℝ) =
              4 * (k : ℝ) * (M : ℝ) + (N : ℝ) := by
              field_simp [hN_Rpos.ne']
            exact (mul_le_mul_iff_left₀ hN_Rpos).mp (by rw [h2]; exact h1R)
          have h1 : (4 * (k : ℝ) * (M : ℝ) / (N : ℝ)) * a = 1 / (25 * (k : ℝ)) := by
            dsimp only [a, τ]; field_simp [hN_Rpos.ne', hM_Rpos.ne', hk_pos.ne']; ring
          have ha_le : a ≤ 1 / (100 * (k : ℝ)) := by
            dsimp only [a, τ]; rw [div_div, div_le_div_iff₀ (by
              positivity) (by positivity), one_mul]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            rw [mul_comm (100 * (k : ℝ) ^ 2) (M : ℝ)]
            exact mul_le_mul hN_le_M (by nlinarith only [hk1]) (by positivity) (by positivity)
          have h2 : (L : ℝ) * a ≤ (4 * (k : ℝ) * (M : ℝ) / (N : ℝ) + 1) * a :=
            mul_le_mul_of_nonneg_right hL_le ha_pos.le
          have h3 : 1 / (25 * (k : ℝ)) + 1 / (100 * (k : ℝ)) = 1 / (20 * (k : ℝ)) := by
            field_simp [hk_pos.ne']; ring
          linarith
        have ha_ub : a ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) / (100 * (k : ℝ) ^ 2) := by
          dsimp only [a, τ]
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((5 : ℝ) / 4) := by
            rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add hN_Rpos, Real.rpow_one]
          have h2 : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
            rw [← Real.rpow_add hN_Rpos]; norm_num
          have hM_ge : (N : ℝ) ^ ((5 : ℝ) / 4) ≤ 2 * (M : ℝ) := by
            have hlt : (N : ℝ) ^ ((5 : ℝ) / 4) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
            linarith
          have h3 : (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) := by
            calc (N : ℝ)
                = (N : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by
                  rw [h2, mul_one]
              _ = (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4) := by rw [← h1]; ring
              _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) * (2 * (M : ℝ)) :=
                  mul_le_mul_of_nonneg_left hM_ge (Real.rpow_nonneg hN_Rpos.le _)
              _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) := by ring
          nlinarith only [h3, show (0 : ℝ) < 100 * (k : ℝ) ^ 2 by positivity]
        calc ∑ e ∈ J, r e ^ 2
            ≤ (L : ℝ) * a * a * (3 : ℝ) ^ (2 * k) := hsum1
          _ ≤ (1 / (20 * (k : ℝ))) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 4) / (100 * (k : ℝ) ^ 2)) *
              (N : ℝ) ^ ((1 : ℝ) / 25) := by
                gcongr
          _ = V := by dsimp only [V]; field_simp [hk_pos.ne']; ring
      have hhoeff := hoeffding_indep_upper J p_e r
        (fun e _ => (hpe_pos e).le)
        (fun e he => by
          dsimp only [p_e]; rw [zpow_le_one_iff_right₀ (by norm_num)]
          have := SS.card_ge e (Finset.mem_filter.mp he).1; omega)
        hμ_le (by positivity : (0 : ℝ) ≤ 1 / (5 * (k : ℝ))) hV_pos hV_bd
      have hsum_eq_arg : 1 / (20 * (k : ℝ)) + 1 / (5 * (k : ℝ)) = 1 / (4 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      rw [hsum_eq_arg] at hhoeff
      have hexp_cmp : -2 * (1 / (5 * (k : ℝ))) ^ 2 / V ≤ -2 * (N : ℝ) ^ ((1 : ℝ) / 6) := by
        have h1 : 2 * (1 / (5 * (k : ℝ))) ^ 2 / V = 80 * (k : ℝ) * (N : ℝ) ^ ((21 : ℝ) / 100) := by
          dsimp only [V]
          have hpow : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 25) =
              ((N : ℝ) ^ ((21 : ℝ) / 100))⁻¹ := by
            rw [← Real.rpow_add hN_Rpos, ← Real.rpow_neg hN_Rpos.le]; congr 1; norm_num
          rw [hpow]; field_simp [hk_pos.ne']; ring
        have h2 : 2 * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) ^ ((21 : ℝ) / 100) := by
          have : (2 : ℝ) ≤ (N : ℝ) ^ ((13 : ℝ) / 300) := by
            have := hN_ge_exp 1 (13 / 300) (by norm_num)
            simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this; linarith
          calc 2 * (N : ℝ) ^ ((1 : ℝ) / 6)
              ≤ (N : ℝ) ^ ((13 : ℝ) / 300) * (N : ℝ) ^ ((1 : ℝ) / 6) := by gcongr
            _ = (N : ℝ) ^ ((21 : ℝ) / 100) := by rw [← Real.rpow_add hN_Rpos]; norm_num
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        rw [show -2 * (1 / (5 * (k : ℝ))) ^ 2 / V = -(2 * (1 / (5 * (k : ℝ))) ^ 2 / V) by ring, h1]
        nlinarith [Real.rpow_pos_of_pos hN_Rpos ((1 : ℝ) / 6)]
      rw [hfiber_sum, ← mul_assoc,
        show (3 : ℝ) ^ (-(N : ℤ)) * (3 : ℝ) ^ (N - 1) = (1 / 3 : ℝ) by
          rw [← zpow_natCast (3 : ℝ), ← zpow_add₀ (by norm_num),
            show -(N : ℤ) + ((N - 1 : ℕ) : ℤ) = -1 by omega]; norm_num]
      exact mul_le_mul_of_nonneg_left (hhoeff.trans (Real.exp_le_exp.mpr hexp_cmp)) (by norm_num)
    -- Union bound over all `i : Fin N` and `c : ZMod 3`
    have hsub_u : (Finset.univ.filter fun x : Fin N → ZMod 3 => ¬ isGood x) ⊆
        (Finset.univ : Finset (Fin N × ZMod 3)).biUnion fun p =>
          Finset.univ.filter fun x => x p.1 = p.2 ∧ 1 / (4 * (k : ℝ)) < D_i x p.1 := by
      intro x hx
      have hbad := (Finset.mem_filter.mp hx).2
      simp only [isGood, not_forall, not_le] at hbad
      obtain ⟨i, hi⟩ := hbad
      exact Finset.mem_biUnion.mpr ⟨(i, x i), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi⟩⟩
    calc (3 : ℝ) ^ (-(N : ℤ)) *
            ((Finset.univ.filter fun x : Fin N → ZMod 3 => ¬ isGood x).card : ℝ)
        ≤ (3 : ℝ) ^ (-(N : ℤ)) * ∑ p : Fin N × ZMod 3,
            ((Finset.univ.filter fun x => x p.1 = p.2 ∧ 1 / (4 * (k : ℝ)) < D_i x p.1).card : ℝ) :=
              by
          gcongr; exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      _ = ∑ p : Fin N × ZMod 3, (3 : ℝ) ^ (-(N : ℤ)) *
            ((Finset.univ.filter fun x => x p.1 = p.2 ∧ 1 / (4 * (k : ℝ)) < D_i x p.1).card : ℝ) :=
              by
          rw [Finset.mul_sum]
      _ ≤ ∑ _p : Fin N × ZMod 3, (1 / 3 : ℝ) * Real.exp (-2 * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
          Finset.sum_le_sum fun p _ => hcond p.1 p.2
      _ = (N : ℝ) * Real.exp (-2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            ZMod.card, nsmul_eq_mul]; push_cast; ring
      _ ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 6)) := by
          nth_rw 1 [show (N : ℝ) = Real.exp (Real.log (N : ℝ)) from (Real.exp_log hN_Rpos).symm]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 := hN_ge_exp 2 (1 / 6) (by norm_num)
          have h2 : (Real.log (N : ℝ)) ^ 2 / 72 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [show (Real.log (N : ℝ)) ^ 2 / 72 =
              ((1 / 6 : ℝ) * Real.log (N : ℝ)) ^ 2 / ((2 : ℕ).factorial : ℝ) by
              norm_num; ring]
            exact h1
          have h3 : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
            nlinarith only [h2, hlog_ge]
          linarith
  -- Hamming ball `W` of radius `k` around bad words: `Pr[W] ≤ exp(-N^(1/7))`
  let Wbad : Finset (Fin N → ZMod 3) :=
    Finset.univ.filter fun x => ∃ y, ¬ isGood y ∧
      (Finset.univ.filter fun i : Fin N => x i ≠ y i).card ≤ k
  have hPr_W : (3 : ℝ) ^ (-(N : ℤ)) * (Wbad.card : ℝ) ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 7)) := by
    let ball : (Fin N → ZMod 3) → Finset (Fin N → ZMod 3) := fun y =>
      Finset.univ.filter fun x => (Finset.univ.filter fun i : Fin N => x i ≠ y i).card ≤ k
    have hball_card : ∀ y, ((ball y).card : ℝ) ≤ (3 * (N : ℝ)) ^ (k + 1) := by
      intro y
      -- Map each `x ∈ ball y` injectively to a `Fin k → Option (Fin N × ZMod 3)`
      have hcard_opt : Fintype.card (Fin k → Option (Fin N × ZMod 3)) = (1 + 3 * N) ^ k := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
          ZMod.card, Fintype.card_fin]
        ring
      have hle_opt : (ball y).card ≤ (1 + 3 * N) ^ k := by
        rw [← hcard_opt]
        let enc : ∀ x : Fin N → ZMod 3, (Fin k → Option (Fin N × ZMod 3)) := fun x idx =>
          let D := Finset.univ.filter fun i : Fin N => x i ≠ y i
          let L := D.toList
          if h : idx.1 < L.length then some (L[idx.1], x L[idx.1]) else none
        refine Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) ?_
        intro x₁ hx₁ x₂ hx₂ heq
        have hD1 : (Finset.univ.filter fun i => x₁ i ≠ y i).card ≤ k := (Finset.mem_filter.mp hx₁).2
        have hD2 : (Finset.univ.filter fun i => x₂ i ≠ y i).card ≤ k := (Finset.mem_filter.mp hx₂).2
        funext i
        by_cases h1 : x₁ i ≠ y i
        · have hi_mem : i ∈ (Finset.univ.filter fun j => x₁ j ≠ y j).toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi_mem
          have hlen1 : (Finset.univ.filter fun j => x₁ j ≠ y j).toList.length ≤ k := by
            rw [Finset.length_toList]; exact hD1
          have hfi := congrFun heq ⟨idx, by omega⟩
          dsimp only [enc] at hfi
          rw [dite_eq_left hidx] at hfi
          split_ifs at hfi with hidx2
          · simp only [Option.some.injEq, Prod.mk.injEq] at hfi
            rw [← hget, hfi.2, ← hfi.1]
        · push Not at h1
          by_cases h2 : x₂ i ≠ y i
          · have hi_mem : i ∈ (Finset.univ.filter fun j => x₂ j ≠ y j).toList :=
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi_mem
            have hlen2 : (Finset.univ.filter fun j => x₂ j ≠ y j).toList.length ≤ k := by
              rw [Finset.length_toList]; exact hD2
            have hfi := congrFun heq ⟨idx, by omega⟩
            simp only [enc, dite_eq_left hidx] at hfi
            split_ifs at hfi with hidx1
            · simp only [Option.some.injEq, Prod.mk.injEq] at hfi
              have hi_d1 : i ∈ (Finset.univ.filter fun j => x₁ j ≠ y j) := by
                rw [← hget, ← hfi.1]; exact Finset.mem_toList.mp (List.getElem_mem hidx1)
              exact absurd h1 (Finset.mem_filter.mp hi_d1).2
          · push Not at h2; rw [h1, h2]
      have h13N : (1 + 3 * (N : ℝ)) ^ k ≤ (3 * (N : ℝ)) ^ (k + 1) := by
        have hfac : (1 + 3 * (N : ℝ)) / (3 * (N : ℝ)) = 1 + 1 / (3 * (N : ℝ)) := by
          field_simp [hN_Rpos.ne']; ring
        have hexp : (1 + 1 / (3 * (N : ℝ))) ^ k ≤ Real.exp ((k : ℝ) / (3 * (N : ℝ))) := by
          calc (1 + 1 / (3 * (N : ℝ))) ^ k
              ≤ (Real.exp (1 / (3 * (N : ℝ)))) ^ k :=
                pow_le_pow_left₀ (by
                  positivity) (by linarith [Real.add_one_le_exp (1 / (3 * (N : ℝ)))]) k
            _ = Real.exp ((k : ℝ) / (3 * (N : ℝ))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hkt : (k : ℝ) / (3 * (N : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h1 := hN_ge_exp 1 1 one_pos
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
            Real.rpow_one] at h1
          linarith
        have h2 : Real.exp ((k : ℝ) / (3 * (N : ℝ))) ≤ 3 * (N : ℝ) := by
          calc Real.exp ((k : ℝ) / (3 * (N : ℝ))) ≤ Real.exp 1 := Real.exp_le_exp.mpr hkt
            _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
            _ ≤ 3 * (N : ℝ) := by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hNpos]
        have hdiv : ((1 + 3 * (N : ℝ)) / (3 * (N : ℝ))) ^ k ≤ 3 * (N : ℝ) :=
          (hfac ▸ hexp).trans h2
        rw [div_pow, div_le_iff₀ (by positivity)] at hdiv
        calc (1 + 3 * (N : ℝ)) ^ k ≤ 3 * (N : ℝ) * (3 * (N : ℝ)) ^ k := hdiv
          _ = (3 * (N : ℝ)) ^ (k + 1) := by ring
      exact (by exact_mod_cast hle_opt : ((ball y).card : ℝ) ≤ (1 + 3 * (N : ℝ)) ^ k).trans h13N
    have hsub_W : Wbad ⊆ (Finset.univ.filter fun y => ¬ isGood y).biUnion ball := by
      intro x hx
      obtain ⟨y, hny, hd⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hny⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    calc (3 : ℝ) ^ (-(N : ℤ)) * (Wbad.card : ℝ)
        ≤ (3 : ℝ) ^ (-(N : ℤ)) *
            ∑ y ∈ Finset.univ.filter (fun y => ¬ isGood y), ((ball y).card : ℝ) := by
          gcongr; exact_mod_cast (Finset.card_le_card hsub_W).trans Finset.card_biUnion_le
      _ ≤ (3 : ℝ) ^ (-(N : ℤ)) *
            ∑ _y ∈ Finset.univ.filter (fun y => ¬ isGood y), (3 * (N : ℝ)) ^ (k + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hball_card y) (by
            positivity)
      _ = (3 * (N : ℝ)) ^ (k + 1) * ((3 : ℝ) ^ (-(N : ℤ)) *
            ((Finset.univ.filter fun y => ¬ isGood y).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (3 * (N : ℝ)) ^ (k + 1) * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
      _ ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 7)) := by
          have hl3N : Real.log (3 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
            rw [Real.log_mul (by norm_num) hN_Rpos.ne']
            have : Real.log 3 ≤ 2 := by
              have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num); linarith
            linarith
          have hpow_exp3 : (3 * (N : ℝ)) ^ (k + 1) =
              Real.exp (((k : ℝ) + 1) * Real.log (3 * (N : ℝ))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]; push_cast; rfl
          rw [hpow_exp3, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : ((k : ℝ) + 1) * Real.log (3 * (N : ℝ)) ≤ Real.log (N : ℝ) ^ 2 / 2 := by
            have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
              linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
            nlinarith
          have h2 : Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
            have h3 := hN_ge_exp 3 (1 / 6) (by norm_num)
            simp only [Nat.factorial] at h3; norm_num at h3
            nlinarith [sq_nonneg (Real.log (N : ℝ))]
          have h3 : 2 * (N : ℝ) ^ ((1 : ℝ) / 7) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
            have hgap : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 42) := by
              have := hN_ge_exp 1 (1 / 42) (by norm_num)
              simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this; linarith
            calc 2 * (N : ℝ) ^ ((1 : ℝ) / 7)
                ≤ (N : ℝ) ^ ((1 : ℝ) / 42) * (N : ℝ) ^ ((1 : ℝ) / 7) := by gcongr
              _ = (N : ℝ) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_add hN_Rpos]; norm_num
          linarith
  -- Shearer inclusion-exclusion partition function `Z_x(V)` and law `π_x(S)`
  let isDisjIn : Finset (Fin N) → Finset (Finset (Fin N)) → Prop := fun V T =>
    T ⊆ SS.E ∧ (∀ e ∈ T, e ⊆ V) ∧ (T : Set (Finset (Fin N))).PairwiseDisjoint id
  let shearerZ : (Fin N → ZMod 3) → Finset (Fin N) → ℝ := fun x V =>
    ∑ T ∈ SS.E.powerset.filter (fun T : Finset (Finset (Fin N)) => (∀ e ∈ T, e ⊆ V) ∧
      (T : Set (Finset (Fin N))).PairwiseDisjoint id),
      (-1 : ℝ) ^ T.card * ∏ e ∈ T, z_e x e
  have hZ_empty : ∀ x, shearerZ x ∅ = 1 := by
    intro x
    have hf : SS.E.powerset.filter (fun T : Finset (Finset (Fin N)) => (∀ e ∈ T, e ⊆ ∅) ∧
        (T : Set (Finset (Fin N))).PairwiseDisjoint id) = {∅} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hTE, hsub, _⟩
        by_contra hne
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have he0 := SS.card_ge e (hTE he)
        have he_emp := Finset.subset_empty.mp (hsub e he)
        simp [he_emp] at he0
      · rintro rfl; simp
    dsimp only [shearerZ]; rw [hf]; simp
  have hZ_step : ∀ (x : Fin N → ZMod 3) (V : Finset (Fin N)) (i : Fin N), i ∈ V →
      shearerZ x V = shearerZ x (V.erase i) -
        ∑ e ∈ SS.E.filter (fun e => i ∈ e ∧ e ⊆ V), z_e x e * shearerZ x (V \ e) := by
    intro x V i hi
    let fam : Finset (Fin N) → Finset (Finset (Finset (Fin N))) := fun W =>
      SS.E.powerset.filter (fun T => (∀ e ∈ T, e ⊆ W) ∧
        (T : Set (Finset (Fin N))).PairwiseDisjoint id)
    -- Split `fam V` into families containing no `e ∋ i`, and those containing a unique `e ∋ i`
    have hsplit : shearerZ x V =
        (∑ T ∈ (fam V).filter (fun T => ∀ e ∈ T, i ∉ e),
          (-1 : ℝ) ^ T.card * ∏ e ∈ T, z_e x e) +
        (∑ T ∈ (fam V).filter (fun T => ∃ e ∈ T, i ∈ e),
          (-1 : ℝ) ^ T.card * ∏ e ∈ T, z_e x e) := by
      unfold shearerZ
      simpa [fam, not_forall] using (Finset.sum_filter_add_sum_filter_not (fam V)
        (fun T => ∀ e ∈ T, i ∉ e) (fun T => (-1 : ℝ) ^ T.card * ∏ e ∈ T, z_e x e)).symm
    have hno : (fam V).filter (fun T => ∀ e ∈ T, i ∉ e) = fam (V.erase i) := by
      ext T; simp only [fam, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, fun e he => Finset.subset_erase.mpr ⟨h2 e he, h4 e he⟩, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, fun e he => (h2 e he).trans (Finset.erase_subset _ _), h3⟩,
          fun e he => (Finset.subset_erase.mp (h2 e he)).2⟩
    have hyes : (∑ T ∈ (fam V).filter (fun T => ∃ e ∈ T, i ∈ e),
          (-1 : ℝ) ^ T.card * ∏ e ∈ T, z_e x e) =
        - ∑ e ∈ SS.E.filter (fun e => i ∈ e ∧ e ⊆ V), z_e x e * shearerZ x (V \ e) := by
      rw [← Finset.sum_neg_distrib]
      have hpart_e : (fam V).filter (fun T => ∃ e ∈ T, i ∈ e) =
          (SS.E.filter fun e => i ∈ e ∧ e ⊆ V).biUnion
            (fun e => (fam (V \ e)).image (fun T' => insert e T')) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, fam,
          Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hTE, hsub, hpd⟩, e, heT, hie⟩
          refine ⟨e, ⟨hTE heT, hie, hsub e heT⟩, T.erase e,
            ⟨(Finset.erase_subset e T).trans hTE, fun e' he' => ?_,
              fun e₁ he₁ e₂ he₂ => hpd (Finset.mem_of_mem_erase he₁) (Finset.mem_of_mem_erase he₂)⟩,
            Finset.insert_erase heT⟩
          exact Finset.subset_sdiff.mpr ⟨hsub e' (Finset.mem_of_mem_erase he'),
            hpd (Finset.mem_of_mem_erase he') heT (Finset.ne_of_mem_erase he')⟩
        · rintro ⟨e, ⟨heE, hie, heV⟩, T', ⟨hT'E, hT'sub, hT'pd⟩, rfl⟩
          have hdisj_e : ∀ e' ∈ T', Disjoint e e' := fun e' he' =>
            (Finset.subset_sdiff.mp (hT'sub e' he')).2.symm
          refine ⟨⟨Finset.insert_subset heE hT'E, fun e' he' => ?_, ?_⟩,
            e, Finset.mem_insert_self _ _, hie⟩
          · rcases Finset.mem_insert.mp he' with rfl | he''
            · exact heV
            · exact (Finset.subset_sdiff.mp (hT'sub e' he'')).1
          · intro e₁ he₁ e₂ he₂ hne
            simp only [Finset.mem_coe, Finset.mem_insert] at he₁ he₂
            rcases he₁ with rfl | h1 <;> rcases he₂ with rfl | h2
            · exact absurd rfl hne
            · exact hdisj_e e₂ h2
            · exact (hdisj_e e₁ h1).symm
            · exact hT'pd h1 h2 hne
      rw [hpart_e, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun e he => ?_
        have heE := (Finset.mem_filter.mp he).1
        have hie := (Finset.mem_filter.mp he).2.1
        have hnot_mem : ∀ T' ∈ fam (V \ e), e ∉ T' := fun T' hT' hm => by
          have hdisj := (Finset.subset_sdiff.mp ((Finset.mem_filter.mp hT').2.1 e hm)).2
          exact Finset.disjoint_left.mp hdisj hie hie
        rw [Finset.sum_image]
        · dsimp only [shearerZ]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T' hT' => ?_
          rw [Finset.card_insert_of_notMem (hnot_mem T' hT'),
            Finset.prod_insert (hnot_mem T' hT'), pow_succ]; ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have := congrArg (fun S => S.erase e) heq
          simpa [Finset.erase_insert (hnot_mem T₁ hT₁),
            Finset.erase_insert (hnot_mem T₂ hT₂)] using this
      · intro e₁ he₁ e₂ he₂ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro T h1 h2
        obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨T₂, hT₂, hTeq⟩ := Finset.mem_image.mp h2
        have he2_in : e₂ ∈ insert e₁ T₁ := by rw [← hTeq]; exact Finset.mem_insert_self _ _
        have he2_T1 : e₂ ∈ T₁ := (Finset.mem_insert.mp he2_in).resolve_left hne.symm
        have hdisj := (Finset.subset_sdiff.mp ((Finset.mem_filter.mp hT₁).2.1 e₂ he2_T1)).2
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp he₂).2.1
          (Finset.mem_filter.mp he₁).2.1
    rw [hsplit, hno, hyes]; ring
  -- For good `x`, `Z_x(V) ≥ (1 - 1/(2k)) Z_x(V.erase i) > 0`
  have hbernoulli_2k : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (k : ℝ))) ^ (k - 1) := by
    have h1 := one_add_mul_le_pow (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith : (-2 : ℝ) ≤ -(1 / (2 * (k : ℝ)))) (k - 1)
    have h2 : (k - 1 : ℕ) * (1 / (2 * (k : ℝ))) ≤ 1 / 2 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
      rw [show (k - 1 : ℕ) * (1 / (2 * (k : ℝ))) = ((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [show 1 - 1 / (2 * (k : ℝ)) = 1 + -(1 / (2 * (k : ℝ))) by ring]
    linarith
  have hZ_bounds : ∀ x, isGood x → ∀ V : Finset (Fin N),
      0 < shearerZ x V ∧
      (∀ i ∈ V, (1 - 1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) ≤ shearerZ x V) ∧
      (∀ W : Finset (Fin N), W ⊆ V → shearerZ x W ≤ shearerZ x V * 2 ^ (V.card - W.card) → True) :=
        by
    intro x hx
    -- Strong induction on `V.card`
    have hmain : ∀ m : ℕ, ∀ V : Finset (Fin N), V.card ≤ m →
        0 < shearerZ x V ∧
        (∀ i ∈ V, (1 - 1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) ≤ shearerZ x V) ∧
        (∀ W : Finset (Fin N), W ⊆ V → (V \ W).card ≤ k - 1 →
          shearerZ x W ≤ 2 * shearerZ x V) := by
      intro m
      induction m with
      | zero =>
        intro V hV
        have hVe : V = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hVe
        refine ⟨by simp [hZ_empty], by simp, fun W hW _ => by
          rw [Finset.subset_empty.mp hW, hZ_empty]; norm_num⟩
      | succ m ih =>
        intro V hV
        have hratio_step : ∀ i ∈ V, (1 - 1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) ≤
          shearerZ x V := by
          intro i hi
          have hVi_card : (V.erase i).card ≤ m := by rw [Finset.card_erase_of_mem hi]; omega
          have hih_i := ih (V.erase i) hVi_card
          rw [hZ_step x V i hi]
          have hsum_le : ∑ e ∈ SS.E.filter (fun e => i ∈ e ∧ e ⊆ V), z_e x e * shearerZ x (V \ e) ≤
              (1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) := by
            have hterm : ∀ e ∈ SS.E.filter (fun e => i ∈ e ∧ e ⊆ V),
                z_e x e * shearerZ x (V \ e) ≤ z_e x e * (2 * shearerZ x (V.erase i)) := by
              intro e he
              have heE := (Finset.mem_filter.mp he).1
              have hie := (Finset.mem_filter.mp he).2.1
              have hsub : V \ e ⊆ V.erase i := fun j hj =>
                Finset.mem_erase.mpr ⟨fun hji => (Finset.mem_sdiff.mp hj).2 (hji ▸ hie),
                  (Finset.mem_sdiff.mp hj).1⟩
              have hdiff_card : ((V.erase i) \ (V \ e)).card ≤ k - 1 := by
                have hsd : (V.erase i) \ (V \ e) ⊆ e.erase i := fun j hj => by
                  have h1 := Finset.mem_sdiff.mp hj
                  have h2 := Finset.mem_erase.mp h1.1
                  exact Finset.mem_erase.mpr ⟨h2.1, by
                    by_contra hne; exact h1.2 (Finset.mem_sdiff.mpr ⟨h2.2, hne⟩)⟩
                exact (Finset.card_le_card hsd).trans (by
                  rw [Finset.card_erase_of_mem hie]
                  have := SS.card_le e heE; omega)
              exact mul_le_mul_of_nonneg_left (hih_i.2.2 (V \ e) hsub hdiff_card) (hz_nonneg x e)
            calc ∑ e ∈ SS.E.filter (fun e => i ∈ e ∧ e ⊆ V), z_e x e * shearerZ x (V \ e)
                ≤ ∑ e ∈ SS.E.filter (fun e =>
                  i ∈ e ∧ e ⊆ V), z_e x e * (2 * shearerZ x (V.erase i)) :=
                  Finset.sum_le_sum hterm
              _ = (∑ e ∈ SS.E.filter (fun e =>
                i ∈ e ∧ e ⊆ V), z_e x e) * (2 * shearerZ x (V.erase i)) := by
                  rw [← Finset.sum_mul]
              _ ≤ D_i x i * (2 * shearerZ x (V.erase i)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) hih_i.1.le)
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
                      (Finset.mem_filter.mp he).2.1⟩) (fun e _ _ => hz_nonneg x e)
              _ ≤ (1 / (4 * (k : ℝ))) * (2 * shearerZ x (V.erase i)) := by
                  exact mul_le_mul_of_nonneg_right (hx i) (mul_nonneg (by norm_num) hih_i.1.le)
              _ = (1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) := by ring
          linarith
        have hpos_V : 0 < shearerZ x V := by
          by_cases hne : V.Nonempty
          · obtain ⟨i, hi⟩ := hne
            have hih_i := ih (V.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
            have h1 : 0 < 1 - 1 / (2 * (k : ℝ)) := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              have : 1 / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
              linarith
            exact lt_of_lt_of_le (mul_pos h1 hih_i.1) (hratio_step i hi)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, hZ_empty]; norm_num
        have hmono_chain : ∀ W : Finset (Fin N), W ⊆ V →
            (1 - 1 / (2 * (k : ℝ))) ^ (V \ W).card * shearerZ x W ≤ shearerZ x V := by
          intro W hWV
          generalize hd_def : (V \ W).card = d
          induction d generalizing V with
          | zero =>
            have hVW : V = W := Finset.Subset.antisymm
              (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd_def)) hWV
            subst hVW; simp
          | succ d ihd =>
            have hsne : (V \ W).Nonempty := Finset.card_pos.mp (by rw [hd_def]; omega)
            obtain ⟨i, hi⟩ := hsne
            have hiV := (Finset.mem_sdiff.mp hi).1
            have hiW := (Finset.mem_sdiff.mp hi).2
            have hW_sub : W ⊆ V.erase i := Finset.subset_erase.mpr ⟨hWV, hiW⟩
            have hsd_eq : V.erase i \ W = (V \ W).erase i := by
              ext j; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
            have hsd_card : (V.erase i \ W).card = d := by
              rw [hsd_eq, Finset.card_erase_of_mem hi, hd_def]; simp
            by_cases hVcard : V.card ≤ m
            · have hih_v := ih V hVcard
              have hstep := hih_v.2.1 i hiV
              have hih_e := ih (V.erase i) (by have := Finset.card_erase_of_mem hiV; omega)
              have hrec := ihd (V.erase i) (by have := Finset.card_erase_of_mem hiV; omega)
                hih_e.2.1 hih_e.1 hW_sub hsd_card
              have hbase0 : 0 ≤ 1 - 1 / (2 * (k : ℝ)) := by
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
                linarith
              calc (1 - 1 / (2 * (k : ℝ))) ^ (d + 1) * shearerZ x W
                  = (1 - 1 / (2 * (k : ℝ))) * ((1 - 1 / (2 * (k : ℝ))) ^ d * shearerZ x W) := by
                    rw [pow_succ]; ring
                _ ≤ (1 - 1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) :=
                    mul_le_mul_of_nonneg_left hrec hbase0
                _ ≤ shearerZ x V := hstep
            · have hstep := hratio_step i hiV
              have hih_e := ih (V.erase i) (by have := Finset.card_erase_of_mem hiV; omega)
              have hrec := ihd (V.erase i) (by have := Finset.card_erase_of_mem hiV; omega)
                hih_e.2.1 hih_e.1 hW_sub hsd_card
              have hbase0 : 0 ≤ 1 - 1 / (2 * (k : ℝ)) := by
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
                linarith
              calc (1 - 1 / (2 * (k : ℝ))) ^ (d + 1) * shearerZ x W
                  = (1 - 1 / (2 * (k : ℝ))) * ((1 - 1 / (2 * (k : ℝ))) ^ d * shearerZ x W) := by
                    rw [pow_succ]; ring
                _ ≤ (1 - 1 / (2 * (k : ℝ))) * shearerZ x (V.erase i) :=
                    mul_le_mul_of_nonneg_left hrec hbase0
                _ ≤ shearerZ x V := hstep
        refine ⟨hpos_V, hratio_step, fun W hWV hdk => ?_⟩
        have h1 := hmono_chain W hWV
        have hbase_le1 : 1 - 1 / (2 * (k : ℝ)) ≤ 1 := by
          linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * k)]
        have hbase0 : 0 ≤ 1 - 1 / (2 * (k : ℝ)) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        have hpow_ge : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (k : ℝ))) ^ (V \ W).card :=
          hbernoulli_2k.trans (pow_le_pow_of_le_one hbase0 hbase_le1 hdk)
        have hZW_pos : 0 < shearerZ x W := by
          by_cases hWcard : W.card ≤ m
          · exact (ih W hWcard).1
          · have hWVeq : W = V := Finset.eq_of_subset_of_card_le hWV (by omega)
            rw [hWVeq]; exact hpos_V
        nlinarith
    intro V; exact ⟨(hmain V.card V le_rfl).1, (hmain V.card V le_rfl).2.1, fun _ _ _ => trivial⟩
  -- Inclusion-exclusion law `π_x(S)` on disjoint compatible families `S ⊆ SS.E`
  let allDisj : Finset (Finset (Finset (Fin N))) :=
    SS.E.powerset.filter (fun S => (S : Set (Finset (Fin N))).PairwiseDisjoint id)
  let piW : (Fin N → ZMod 3) → Finset (Finset (Fin N)) → ℝ := fun x S =>
    (∏ e ∈ S, z_e x e) * shearerZ x (Finset.univ \ S.biUnion id)
  have hpiW_nonneg : ∀ x, isGood x → ∀ S ∈ allDisj, 0 ≤ piW x S := fun x hx S _ =>
    mul_nonneg (Finset.prod_nonneg fun e _ => hz_nonneg x e) (hZ_bounds x hx _).1.le
  -- Exact marginal identity: for any disjoint `T ∈ allDisj`, `∑_{S ⊇ T} π_x(S) = ∏_{e ∈ T} z_e(x)`!
  have hpiW_marg : ∀ (x : Fin N → ZMod 3) (T : Finset (Finset (Fin N))), T ∈ allDisj →
      ∑ S ∈ allDisj.filter (fun S => T ⊆ S), piW x S = ∏ e ∈ T, z_e x e := by
    intro x T hT
    have hT_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hT_pd := (Finset.mem_filter.mp hT).2
    -- Expand `shearerZ x (U \ ⋃S)` and group by `R := S ∪ T'`
    have hexp : ∑ S ∈ allDisj.filter (fun S => T ⊆ S), piW x S =
        ∑ R ∈ allDisj.filter (fun R => T ⊆ R),
          (∏ e ∈ R, z_e x e) * ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (R \ S).card :=
            by
      -- Map `(S, T')` with `T ⊆ S ∈ allDisj`, `T' ∈ fam(U \ ⋃S)` bijectively to `(R, S)` with `T ⊆
      -- S ⊆ R ∈ allDisj`
      let lhsPairs := (allDisj.filter (fun S => T ⊆ S)).sigma fun S =>
        SS.E.powerset.filter (fun T' : Finset (Finset (Fin N)) =>
          (∀ e ∈ T', e ⊆ Finset.univ \ S.biUnion id) ∧
          (T' : Set (Finset (Fin N))).PairwiseDisjoint id)
      let rhsPairs := (allDisj.filter (fun R => T ⊆ R)).sigma fun R =>
        R.powerset.filter (fun S => T ⊆ S)
      have hL : ∑ S ∈ allDisj.filter (fun S => T ⊆ S), piW x S =
          ∑ p ∈ lhsPairs, (-1 : ℝ) ^ p.2.card * ∏ e ∈ p.1 ∪ p.2, z_e x e := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun S hS => ?_
        unfold piW shearerZ; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T' hT' => ?_
        have hdisj_ST' : Disjoint S T' := by
          rw [Finset.disjoint_left]; intro e heS heT'
          have hsub := (Finset.mem_filter.mp hT').2.1 e heT'
          have hne : e.Nonempty := Finset.card_pos.mp (by
            have :=
              SS.card_ge e
                ((Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1) heS)
            omega)
          obtain ⟨i, hi⟩ := hne
          exact (Finset.mem_sdiff.mp (hsub hi)).2 (Finset.mem_biUnion.mpr ⟨e, heS, hi⟩)
        rw [Finset.prod_union hdisj_ST']; ring
      have hR : ∑ R ∈ allDisj.filter (fun R => T ⊆ R),
            (∏ e ∈ R, z_e x e) * ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (R \ S).card =
          ∑ p ∈ rhsPairs, (-1 : ℝ) ^ (p.1 \ p.2).card * ∏ e ∈ p.1, z_e x e := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun R _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨S, T'⟩ hp
        have hS := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
        have hT' := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        have hSE := Finset.mem_powerset.mp (Finset.mem_filter.mp hS.1).1
        have hSpd := (Finset.mem_filter.mp hS.1).2
        have hT'E := Finset.mem_powerset.mp hT'.1
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hSE hT'E), ?_⟩,
          hS.2.trans (Finset.subset_union_left)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, hS.2⟩⟩
        intro e₁ he₁ e₂ he₂ hne
        simp only [Finset.mem_coe, Finset.mem_union] at he₁ he₂
        rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
        · exact hSpd h1 h2 hne
        · exact Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
            (Finset.mem_sdiff.mp (hT'.2.1 e₂ h2 hi₂)).2 (Finset.mem_biUnion.mpr ⟨e₁, h1, hi₁⟩)
        · exact Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
            (Finset.mem_sdiff.mp (hT'.2.1 e₁ h1 hi₁)).2 (Finset.mem_biUnion.mpr ⟨e₂, h2, hi₂⟩)
        · exact hT'.2.2 h1 h2 hne
      · intro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ heq
        have hS_eq : S₁ = S₂ := congrArg Sigma.snd heq
        subst hS_eq
        have hU_eq : S₁ ∪ T₁ = S₁ ∪ T₂ := congrArg Sigma.fst heq
        have hd1 : Disjoint S₁ T₁ := Finset.disjoint_left.mpr fun e heS heT' => by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
            have h3 :=
              SS.card_ge e
                ((Finset.mem_powerset.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).1).1)
                    heS)
            exact lt_of_lt_of_le (by decide) h3)
          exact
            (Finset.mem_sdiff.mp
              ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1 e heT' hi)).2
            (Finset.mem_biUnion.mpr ⟨e, heS, hi⟩)
        have hd2 : Disjoint S₁ T₂ := Finset.disjoint_left.mpr fun e heS heT' => by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
            have h3 :=
              SS.card_ge e
                ((Finset.mem_powerset.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).1).1)
                    heS)
            exact lt_of_lt_of_le (by decide) h3)
          exact
            (Finset.mem_sdiff.mp
              ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1 e heT' hi)).2
            (Finset.mem_biUnion.mpr ⟨e, heS, hi⟩)
        have hT_eq : T₁ = T₂ := by
          have := congrArg (fun U => U \ S₁) hU_eq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        subst hT_eq; rfl
      · intro ⟨R, S⟩ hp
        have hR := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
        have hS := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        have hSR := Finset.mem_powerset.mp hS.1
        have hRE := Finset.mem_powerset.mp (Finset.mem_filter.mp hR.1).1
        have hRpd := (Finset.mem_filter.mp hR.1).2
        refine ⟨⟨S, R \ S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSR.trans hRE),
            fun e₁ he₁ e₂ he₂ => hRpd (hSR he₁) (hSR he₂)⟩, hS.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hRE),
            fun e he => Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
              Finset.disjoint_left.mpr fun i hi hbi => by
                obtain ⟨e', he', hi'⟩ := Finset.mem_biUnion.mp hbi
                exact Finset.disjoint_left.mp
                  (hRpd (Finset.mem_sdiff.mp he).1 (hSR he')
                    (fun heq => (Finset.mem_sdiff.mp he).2 (heq ▸ he'))) hi hi'⟩,
            fun e₁ he₁ e₂ he₂ => hRpd (Finset.mem_sdiff.mp he₁).1 (Finset.mem_sdiff.mp he₂).1⟩⟩, ?_⟩
        simp [Finset.union_sdiff_of_subset hSR]
      · intro ⟨S, T'⟩ hp
        have hd : Disjoint S T' := Finset.disjoint_left.mpr fun e heS heT' => by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
            have h3 :=
              SS.card_ge e
                ((Finset.mem_powerset.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1).1) heS)
            exact lt_of_lt_of_le (by decide) h3)
          exact
            (Finset.mem_sdiff.mp
              ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1 e heT' hi)).2
            (Finset.mem_biUnion.mpr ⟨e, heS, hi⟩)
        simp [Finset.union_sdiff_cancel_left hd]
    rw [hexp]
    rw [Finset.sum_eq_single T]
    · have hf : T.powerset.filter (fun S => T ⊆ S) = {T} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
      simp [hf]
    · intro R hR hne
      have hTR : T ⊆ R := (Finset.mem_filter.mp hR).2
      have hDne : (R \ T).Nonempty :=
        Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm h hTR))
      have hcancel : ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (R \ S).card = 0 := by
        have hbij : ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (R \ S).card =
            ∑ A ∈ (R \ T).powerset, (-1 : ℝ) ^ A.card := by
          refine Finset.sum_bij (fun S _ => R \ S) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro S hS
            exact Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff Subset.rfl (Finset.mem_filter.mp hS).2)
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
            have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
            rw [← Finset.sdiff_sdiff_eq_self h1, heq, Finset.sdiff_sdiff_eq_self h2]
          · intro A hA
            have hAD := Finset.mem_powerset.mp hA
            refine ⟨R \ A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
              fun e he =>
                Finset.mem_sdiff.mpr ⟨hTR he, fun h => (Finset.mem_sdiff.mp (hAD h)).2 he⟩⟩,
              Finset.sdiff_sdiff_eq_self (hAD.trans Finset.sdiff_subset)⟩
        have hcast : ∑ A ∈ (R \ T).powerset, (-1 : ℝ) ^ A.card =
            ((∑ A ∈ (R \ T).powerset, (-1 : ℤ) ^ A.card : ℤ) : ℝ) := by push_cast; rfl
        rw [hbij, hcast, Finset.sum_powerset_neg_one_pow_card, ite_eq_right hDne.ne_empty,
          Int.cast_zero]
      rw [hcancel, mul_zero]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hT, Subset.rfl⟩) h
  have hpiW_sum_one : ∀ x, ∑ S ∈ allDisj, piW x S = 1 := fun x => by
    have h :=
      hpiW_marg x ∅ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
        simp⟩)
    simpa using h
  -- Copy construction `mkCopy x S` (only used for compatible `S`)
  let compatDisj : (Fin N → ZMod 3) → Finset (Finset (Finset (Fin N))) :=
    fun x => allDisj.filter (fun S => ∀ e ∈ S, compat e x)
  have hpiW_zero_incompat : ∀ x S, S ∈ allDisj → ¬ (∀ e ∈ S, compat e x) → piW x S = 0 := by
    intro x S _ hnc; push Not at hnc; obtain ⟨e, heS, hne⟩ := hnc
    unfold piW; rw [Finset.prod_eq_zero heS (by simp [z_e, hne]), zero_mul]
  have hcompat_sum_one : ∀ x, ∑ S ∈ compatDisj x, piW x S = 1 := fun x => by
    rw [← hpiW_sum_one x]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot =>
      hpiW_zero_incompat x S hS (fun hc => hnot (Finset.mem_filter.mpr ⟨hS, hc⟩))
  let mkCopy : (Fin N → ZMod 3) → Finset (Finset (Fin N)) → Copy N := fun x S =>
    if h : S ∈ allDisj then
      { base := x
        dirs := S
        nonempty := fun e he => Finset.card_pos.mp (by
          have := SS.card_ge e ((Finset.mem_powerset.mp (Finset.mem_filter.mp h).1) he); omega)
        disjoint := (Finset.mem_filter.mp h).2 }
    else Copy.singleton x
  have hmkCopy_base : ∀ x S, (mkCopy x S).base = x := fun x S => by
    dsimp only [mkCopy]; split_ifs <;> rfl
  have hmkCopy_dim : ∀ x S, S ∈ allDisj → (mkCopy x S).dim = S.card := fun x S hS => by
    simp [mkCopy, hS, Copy.dim]
  -- Invariance of `mkCopy x S` and `piW x S` along `mkCopy x S` for compatible `S`!
  have hcopy_inv : ∀ x S, S ∈ compatDisj x → ∀ y, (mkCopy x S).contains y →
      S ∈ compatDisj y ∧
      piW y S = piW x S ∧
      (∀ y', (mkCopy y S).contains y' ↔ (mkCopy x S).contains y') ∧
      (mkCopy y S).dim = (mkCopy x S).dim ∧
      (∑ i, φ i (y i) = ∑ i, φ i (x i)) := by
    intro x S hSc y hcont
    have hS : S ∈ allDisj := (Finset.mem_filter.mp hSc).1
    have hcompat : ∀ e ∈ S, compat e x := (Finset.mem_filter.mp hSc).2
    have hSE := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSpd := (Finset.mem_filter.mp hS).2
    obtain ⟨t, ht⟩ := hcont
    -- Compatibility preserved on every `e ∈ S`, and letters unchanged outside `⋃S`!
    have hval_in : ∀ e (he : e ∈ S) i, i ∈ e → y i = x i + t ⟨e, by simp [mkCopy, hS, he]⟩ := by
      intro e he i hi; rw [← ht]
      simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [hmkCopy_base]
      have hsub_e : e ∈ (mkCopy x S).dirs := by simp [mkCopy, hS, he]
      rw [Finset.sum_eq_single ⟨e, hsub_e⟩]
      · simp [suppStep, hi]
      · intro e' _ hne
        have he'_S : e'.1 ∈ S := by simpa [mkCopy, hS] using e'.2
        have hnot : i ∉ e'.1 := Finset.disjoint_left.mp
          (hSpd he he'_S (fun h => hne (Subtype.ext h.symm))) hi
        simp [suppStep, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hval_out : ∀ i, i ∉ S.biUnion id → y i = x i := by
      intro i hi; rw [← ht]
      simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [hmkCopy_base]
      have h0 : ∑ e : (mkCopy x S).dirs, t e • suppStep e.1 i = 0 :=
        Finset.sum_eq_zero fun e _ => by
          have heS : e.1 ∈ S := by simpa [mkCopy, hS] using e.2
          have hnot : i ∉ e.1 := fun h => hi (Finset.mem_biUnion.mpr ⟨e.1, heS, h⟩)
          simp [suppStep, hnot]
      rw [h0, add_zero]
    have hcompat_y : ∀ e ∈ S, compat e y := fun e he => by
      obtain ⟨s, hs⟩ := hcompat e he
      refine ⟨s + t ⟨e, by simp [mkCopy, hS, he]⟩, fun i hi => ?_⟩
      rw [hval_in e he i hi, hs i hi, add_assoc]
    have hz_eq_S : ∀ e ∈ S, z_e y e = z_e x e := fun e he => by
      simp [z_e, hcompat e he, hcompat_y e he]
    have hZ_eq_off : shearerZ y (Finset.univ \ S.biUnion id) =
      shearerZ x (Finset.univ \ S.biUnion id) := by
      unfold shearerZ
      refine Finset.sum_congr rfl fun T hT => ?_
      congr 1; refine Finset.prod_congr rfl fun e he => ?_
      have hsub := (Finset.mem_filter.mp hT).2.1 e he
      have heq_on : ∀ i ∈ e, y i = x i := fun i hi => hval_out i (Finset.mem_sdiff.mp (hsub hi)).2
      have hiff : compat e y ↔ compat e x := by
        constructor <;> rintro ⟨s, hs⟩ <;> exact ⟨s, fun i hi => by
          first | rw [← heq_on i hi]; exact hs i hi | rw [heq_on i hi]; exact hs i hi⟩
      simp [z_e, hiff]
    have hpi_eq : piW y S = piW x S := by
      unfold piW; rw [Finset.prod_congr rfl hz_eq_S, hZ_eq_off]
    have hcont_iff : ∀ y', (mkCopy y S).contains y' ↔ (mkCopy x S).contains y' := by
      have hd_y : (mkCopy y S).dirs = S := by simp [mkCopy, hS]
      have hd_x : (mkCopy x S).dirs = S := by simp [mkCopy, hS]
      let eXY : ↥(mkCopy x S).dirs ≃ ↥(mkCopy y S).dirs :=
        Equiv.subtypeEquivRight fun _ => by rw [hd_x, hd_y]
      intro y'; constructor
      · rintro ⟨t', ht'⟩
        refine ⟨fun e => t e + t' (eXY e), ?_⟩
        calc (mkCopy x S).eval (fun e => t e + t' (eXY e))
            = (mkCopy x S).base + ∑ e : (mkCopy x S).dirs, (t e + t' (eXY e)) • suppStep e.1 := rfl
          _ = (mkCopy x S).base + ∑ e : (mkCopy x S).dirs, t e • suppStep e.1 +
                ∑ e : (mkCopy x S).dirs, t' (eXY e) • suppStep e.1 := by
              simp_rw [add_smul, Finset.sum_add_distrib, add_assoc]
          _ = (mkCopy x S).eval t + ∑ e : (mkCopy y S).dirs, t' e • suppStep e.1 := by
              congr 1; exact Fintype.sum_equiv eXY _ _ fun _ => rfl
          _ = y + ∑ e : (mkCopy y S).dirs, t' e • suppStep e.1 := by rw [ht]
          _ = (mkCopy y S).eval t' := by dsimp only [Copy.eval]; rw [hmkCopy_base]
          _ = y' := ht'
      · rintro ⟨t', ht'⟩
        refine ⟨fun e => t' (eXY.symm e) - t (eXY.symm e), ?_⟩
        calc (mkCopy y S).eval (fun e => t' (eXY.symm e) - t (eXY.symm e))
            = y + ∑ e : (mkCopy y S).dirs, (t' (eXY.symm e) - t (eXY.symm e)) • suppStep e.1 := by
              dsimp only [Copy.eval]; rw [hmkCopy_base]
          _ = (mkCopy x S).eval t + ∑ e : (mkCopy x S).dirs, (t' e - t e) • suppStep e.1 := by
              refine congrArg₂ (· + ·) ?_ ?_
              · exact ht.symm
              · exact (Fintype.sum_equiv eXY _ _ fun e => by simp [eXY]).symm
          _ = (mkCopy x S).base + ∑ e : (mkCopy x S).dirs, t' e • suppStep e.1 := by
              dsimp only [Copy.eval]; rw [add_assoc, ← Finset.sum_add_distrib]
              congr 1; exact Finset.sum_congr rfl fun e _ => by rw [← add_smul, add_sub_cancel]
          _ = (mkCopy x S).eval t' := rfl
          _ = y' := ht'
    have hphase_eq : ∑ i, φ i (y i) = ∑ i, φ i (x i) := by
      have hsplit : ∀ z : Fin N → ZMod 3, ∑ i : Fin N, φ i (z i) =
          (∑ e ∈ S, ∑ i ∈ e, φ i (z i)) + ∑ i ∈ Finset.univ \ S.biUnion id, φ i (z i) := by
        intro z
        have hbu : ∑ i ∈ S.biUnion id, φ i (z i) = ∑ e ∈ S, ∑ i ∈ e, φ i (z i) :=
          Finset.sum_biUnion hSpd
        rw [← hbu, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
      rw [hsplit y, hsplit x]; congr 1
      · refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨s, hs⟩ := hcompat e he
        have h1 : ∑ i ∈ e, φ i (y i) = ∑ i ∈ e, φ i (SS.assign e i + (s + t ⟨e, by
          simp [mkCopy, hS, he]⟩)) :=
          Finset.sum_congr rfl fun i hi => by rw [hval_in e he i hi, hs i hi, add_assoc]
        have h2 : ∑ i ∈ e, φ i (x i) = ∑ i ∈ e, φ i (SS.assign e i + s) :=
          Finset.sum_congr rfl fun i hi => by rw [hs i hi]
        rw [h1, h2, SS.phase_const e (hSE he), SS.phase_const e (hSE he)]
      · exact Finset.sum_congr rfl fun i hi => by rw [hval_out i (Finset.mem_sdiff.mp hi).2]
    exact ⟨Finset.mem_filter.mpr ⟨hS, hcompat_y⟩, hpi_eq, hcont_iff, by
      simp [mkCopy, hS, Copy.dim], hphase_eq⟩
  -- Build the `BlockKernel`! (Summing over `allDisj`; incompatible terms vanish automatically.)
  let K : (Fin N → ZMod 3) → (Fin N → ZMod 3) → ℝ := fun x y =>
    if isGood x then
      ∑ S ∈ allDisj, piW x S * (if isGood y then (mkCopy x S).pointMass y else 0)
    else if x = y then 1 else 0
  have hK_symm : ∀ x y, K x y = K y x := by
    intro x y; dsimp only [K]
    by_cases hx : isGood x <;> by_cases hy : isGood y
    · simp only [ite_eq_left hx, ite_eq_left hy]
      refine Finset.sum_congr rfl fun S hS => ?_
      by_cases hcx : ∀ e ∈ S, compat e x
      · have hSc : S ∈ compatDisj x := Finset.mem_filter.mpr ⟨hS, hcx⟩
        by_cases hcont : (mkCopy x S).contains y
        · obtain ⟨hSy, hpi, hiff, hdim, _⟩ := hcopy_inv x S hSc y hcont
          have hcy : (mkCopy y S).contains x := (hiff x).mpr (by
            have h := (mkCopy x S).contains_base; rwa [hmkCopy_base] at h)
          rw [hpi]; simp [Copy.pointMass, hcont, hcy, hdim]
        · rw [show (mkCopy x S).pointMass y = 0 by simp [Copy.pointMass, hcont], mul_zero]
          by_cases hcy : ∀ e ∈ S, compat e y
          · have hSy : S ∈ compatDisj y := Finset.mem_filter.mpr ⟨hS, hcy⟩
            have hncont : ¬ (mkCopy y S).contains x := fun hcont' => by
              obtain ⟨_, _, hiff, _, _⟩ := hcopy_inv y S hSy x hcont'
              exact hcont ((hiff y).mpr (by
                have h := (mkCopy y S).contains_base; rwa [hmkCopy_base] at h))
            simp [Copy.pointMass, hncont]
          · rw [hpiW_zero_incompat y S hS hcy, zero_mul]
      · rw [hpiW_zero_incompat x S hS hcx, zero_mul]
        by_cases hcy : ∀ e ∈ S, compat e y
        · have hSy : S ∈ compatDisj y := Finset.mem_filter.mpr ⟨hS, hcy⟩
          have hncont : ¬ (mkCopy y S).contains x := fun hcont =>
            hcx (Finset.mem_filter.mp (hcopy_inv y S hSy x hcont).1).2
          simp [Copy.pointMass, hncont]
        · rw [hpiW_zero_incompat y S hS hcy, zero_mul]
    · simp [hx, hy, show y ≠ x from fun h => hy (h.symm ▸ hx)]
    · simp [hx, hy, show x ≠ y from fun h => hx (h ▸ hy)]
    · simp [hx, hy, eq_comm]
  have hK_nonneg : ∀ x y, 0 ≤ K x y := by
    intro x y; dsimp only [K]
    by_cases hx : isGood x
    · simp only [ite_eq_left hx]
      refine Finset.sum_nonneg fun S hS => mul_nonneg (hpiW_nonneg x hx S hS) ?_
      split_ifs
      · exact (mkCopy x S).pointMass_nonneg y
      · exact le_rfl
    · simp only [ite_eq_right hx]; split_ifs <;> norm_num
  have hK_row : ∀ x, ∑ y, K x y ≤ 1 := by
    intro x; dsimp only [K]
    by_cases hx : isGood x
    · simp only [ite_eq_left hx]
      rw [Finset.sum_comm]
      calc ∑ S ∈ allDisj, ∑ y, piW x S * (if isGood y then (mkCopy x S).pointMass y else 0)
          ≤ ∑ S ∈ allDisj, ∑ y, piW x S * (mkCopy x S).pointMass y :=
            Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (by
                split_ifs <;> [exact le_rfl; exact (mkCopy x S).pointMass_nonneg y])
                (hpiW_nonneg x hx S hS)
        _ = ∑ S ∈ allDisj, piW x S :=
            Finset.sum_congr rfl fun S _ => by
              rw [← Finset.mul_sum, (mkCopy x S).sum_pointMass, mul_one]
        _ = 1 := hpiW_sum_one x
    · simp [hx]
  have hK_psd : ∀ f : (Fin N → ZMod 3) → ℝ, 0 ≤ ∑ x, ∑ y, f x * K x y * f y := by
    intro f
    -- Split into bad diagonal (`∑_{bad} f(x)^2 ≥ 0`) + sum over `S ∈ allDisj`
    have hsplit : ∑ x, ∑ y, f x * K x y * f y =
        (∑ x ∈ Finset.univ.filter (fun x => ¬ isGood x), f x ^ 2) +
        ∑ S ∈ allDisj, ∑ x, ∑ y,
          (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
            piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) := by
      have hbad : ∑ x ∈ Finset.univ.filter (fun x => ¬ isGood x), ∑ y, f x * K x y * f y =
          ∑ x ∈ Finset.univ.filter (fun x => ¬ isGood x), f x ^ 2 :=
        Finset.sum_congr rfl fun x hx => by
          have hnx := (Finset.mem_filter.mp hx).2
          rw [Finset.sum_eq_single x]
          · simp [K, hnx, sq]
          · intro y _ hne; simp [K, hnx, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ x) h
      have hgood : ∑ x ∈ Finset.univ.filter isGood, ∑ y, f x * K x y * f y =
          ∑ S ∈ allDisj, ∑ x, ∑ y,
            (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
              piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) := by
        calc ∑ x ∈ Finset.univ.filter isGood, ∑ y, f x * K x y * f y
            = ∑ x, ∑ y, ∑ S ∈ allDisj,
                (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
                  piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood]
              have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬ isGood x), ∑ y, ∑ S ∈ allDisj,
                  (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
                    piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) = 0 :=
                Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ =>
                  Finset.sum_eq_zero fun S _ => by
                  simp [(Finset.mem_filter.mp hx).2]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
              have hgx := (Finset.mem_filter.mp hx).2
              simp only [K, ite_eq_left hgx, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun S hS => ?_
              by_cases hgy : isGood y <;> by_cases hcx : ∀ e ∈ S, compat e x
              · rw [ite_eq_left hgy, ite_eq_left ⟨hgx, hgy, hcx⟩]; ring
              · rw [ite_eq_left hgy, ite_eq_right (fun h =>
                  hcx h.2.2), hpiW_zero_incompat x S hS hcx]; ring
              · rw [ite_eq_right hgy, ite_eq_right (fun h => hgy h.2.1)]; ring
              · rw [ite_eq_right hgy, ite_eq_right (fun h => hgy h.2.1)]; ring
          _ = ∑ S ∈ allDisj, ∑ x, ∑ y,
                (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
                  piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) := by
              rw [Finset.sum_comm]
              have hswap : ∀ y, ∑ x, ∑ S ∈ allDisj,
                  (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
                    piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) =
                  ∑ S ∈ allDisj, ∑ x,
                  (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
                    piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) := fun _ =>
                      Finset.sum_comm
              simp_rw [hswap]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood, add_comm, hbad, hgood]
    rw [hsplit]
    refine add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun S hS => ?_)
    -- Group `compatGood` by equivalence class `C(x, S) = {y | (mkCopy x S).contains y}`
    let compatGood : Finset (Fin N → ZMod 3) :=
      Finset.univ.filter fun x => isGood x ∧ ∀ e ∈ S, compat e x
    let cls : (Fin N → ZMod 3) → Finset (Fin N → ZMod 3) :=
      fun x => Finset.univ.filter (mkCopy x S).contains
    have hcls_eq : ∀ x ∈ compatGood, ∀ y ∈ cls x,
        cls y = cls x ∧ piW y S = piW x S ∧ (mkCopy y S).dim = (mkCopy x S).dim ∧
        (∀ e ∈ S, compat e y) := by
      intro x hx y hy
      have hSc : S ∈ compatDisj x := Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp hx).2.2⟩
      obtain ⟨hSy, hpi, hiff, hdim, _⟩ := hcopy_inv x S hSc y (Finset.mem_filter.mp hy).2
      exact ⟨by ext z; simp [cls, hiff], hpi, hdim, (Finset.mem_filter.mp hSy).2⟩
    let classes : Finset (Finset (Fin N → ZMod 3)) := compatGood.image cls
    have hpart_sum : ∑ x, ∑ y,
        (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
          piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) =
        ∑ C ∈ classes, ∑ x ∈ C ∩ compatGood, ∑ y ∈ C ∩ compatGood,
          piW x S * (3 : ℝ) ^ (-((mkCopy x S).dim : ℤ)) * (f x * f y) := by
      have hL : ∑ x, ∑ y,
          (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
            piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) =
          ∑ x ∈ compatGood, ∑ y ∈ cls x ∩ compatGood,
            piW x S * (3 : ℝ) ^ (-((mkCopy x S).dim : ℤ)) * (f x * f y) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x => isGood x ∧ ∀ e ∈ S, compat e x)]
        have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬(isGood x ∧ ∀ e ∈ S, compat e x)),
            ∑ y, (if isGood x ∧ isGood y ∧ (∀ e ∈ S, compat e x) then
              piW x S * (mkCopy x S).pointMass y * (f x * f y) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
            have hnx := (Finset.mem_filter.mp hx).2
            rw [ite_eq_right]; intro h; exact hnx ⟨h.1, h.2.2⟩
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hgx := (Finset.mem_filter.mp hx).2.1
        have hcx := (Finset.mem_filter.mp hx).2.2
        have hsub : cls x ∩ compatGood = Finset.univ.filter
            (fun y => isGood y ∧ (mkCopy x S).contains y) := by
          ext y
          simp only [Finset.mem_inter, cls, compatGood, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨hc, hg, _⟩ => ⟨hg, hc⟩,
                 fun ⟨hg, hc⟩ =>
                   ⟨hc, hg, (hcls_eq x hx y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)).2.2.2⟩⟩
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hgy : isGood y
        · by_cases hcy : (mkCopy x S).contains y
          · rw [ite_eq_left ⟨hgx, hgy, hcx⟩, ite_eq_left ⟨hgy, hcy⟩]; simp [Copy.pointMass, hcy]
          · rw [ite_eq_left ⟨hgx, hgy, hcx⟩, ite_eq_right (fun h => hcy h.2)]
            simp [Copy.pointMass, hcy]
        · rw [ite_eq_right (fun h => hgy h.2.1), ite_eq_right (fun h => hgy h.1)]
      rw [hL]
      have hdisj_fib : ∑ C ∈ classes, ∑ x ∈ C ∩ compatGood,
          ∑ y ∈ C ∩ compatGood, piW x S * (3 : ℝ) ^ (-((mkCopy x S).dim : ℤ)) * (f x * f y) =
          ∑ C ∈ classes, ∑ x ∈ compatGood.filter (fun x => cls x = C),
            ∑ y ∈ cls x ∩ compatGood, piW x S * (3 : ℝ) ^ (-((mkCopy x S).dim : ℤ)) *
              (f x * f y) := by
        refine Finset.sum_congr rfl fun C hC => ?_
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hC
        have heq_set : cls x0 ∩ compatGood = compatGood.filter (fun x => cls x = cls x0) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨hx_in, hx_g⟩; exact ⟨hx_g, (hcls_eq x0 hx0 x hx_in).1⟩
          · rintro ⟨hx_g, hx_eq⟩
            refine ⟨?_, hx_g⟩
            rw [← hx_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have h := (mkCopy x S).contains_base; rwa [hmkCopy_base] at h⟩
        refine Finset.sum_congr heq_set fun x hx => ?_
        have hxc : cls x = cls x0 := (Finset.mem_filter.mp hx).2
        exact Finset.sum_congr (congrArg (· ∩ compatGood) hxc.symm) fun _ _ => rfl
      rw [hdisj_fib, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, classes, Finset.mem_image]
        exact ⟨fun hx => ⟨cls x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart_sum]
    refine Finset.sum_nonneg fun C hC => ?_
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hC
    have hconst : ∑ x ∈ cls x0 ∩ compatGood, ∑ y ∈ cls x0 ∩ compatGood,
        piW x S * (3 : ℝ) ^ (-((mkCopy x S).dim : ℤ)) * (f x * f y) =
        piW x0 S * (3 : ℝ) ^ (-((mkCopy x0 S).dim : ℤ)) * (∑ x ∈ cls x0 ∩ compatGood, f x) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_in := (Finset.mem_inter.mp hx).1
      obtain ⟨_, hpi, hdim, _⟩ := hcls_eq x0 hx0 x hx_in
      rw [hpi, hdim, Finset.mul_sum, Finset.mul_sum]
    rw [hconst]
    exact mul_nonneg (mul_nonneg (hpiW_nonneg x0 (Finset.mem_filter.mp hx0).2.1 S hS) (by
      positivity))
      (sq_nonneg _)
  -- First-exit loss bound via resampling chain on `S.toList`
  have hK_loss : (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, (1 - ∑ y, K x y) ≤ (n : ℝ) ^ (-20 : ℤ) := by
    let shift : Finset (Fin N) → ZMod 3 → (Fin N → ZMod 3) → (Fin N → ZMod 3) :=
      fun e t x i => if i ∈ e then x i + t else x i
    have hshift_zero : ∀ e x, shift e 0 x = x := fun e x => funext fun i => by simp [shift]
    have hshift_add : ∀ e s t x, shift e s (shift e t x) = shift e (t + s) x := fun e s t x =>
      funext fun i => by simp only [shift]; split_ifs <;> ring
    have hshift_neg : ∀ e t x, shift e (-t) (shift e t x) = x := fun e t x => by
      rw [hshift_add]; simp [hshift_zero]
    have hshift_bij : ∀ e t, Function.Bijective (shift e t) := fun e t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift e (-t),
        fun x => hshift_neg e t x, fun x => by rw [hshift_add]; simp [hshift_zero]⟩
    -- For fixed `S ∈ allDisj`, `shift e t` preserves `compatDisj`, `piW · S`, and `mkCopy · S` for
    -- `e ∈ S`
    have hshift_pi : ∀ S ∈ allDisj, ∀ e ∈ S, ∀ t x, S ∈ compatDisj x →
        S ∈ compatDisj (shift e t x) ∧ piW (shift e t x) S = piW x S := by
      intro S hS e heS t x hcx
      have hcont : (mkCopy x S).contains (shift e t x) := by
        refine ⟨fun e' => if e'.1 = e then t else 0, ?_⟩
        funext i
        simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, shift, hmkCopy_base]
        by_cases hi : i ∈ e
        · rw [ite_eq_left hi, Finset.sum_eq_single ⟨e, by simp [mkCopy, hS, heS]⟩]
          · simp [suppStep, hi]
          · intro e' _ hne; simp [show e'.1 ≠ e from fun h => hne (Subtype.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hi]
          have h0 : ∑ e' : (mkCopy x S).dirs, (if e'.1 = e then t else 0) • suppStep e'.1 i = 0 :=
            Finset.sum_eq_zero fun e' _ => by
              by_cases heq : e'.1 = e
              · simp [heq, suppStep, hi]
              · simp [heq]
          rw [h0, add_zero]
      exact ⟨(hcopy_inv x S hcx _ hcont).1, (hcopy_inv x S hcx _ hcont).2.1⟩
    -- For any `S ∈ allDisj`, define `step e`, forward chain `ν_j`, backward survival `g_j`,
    -- unkilled `u_j`
    let step : Finset (Fin N) → ((Fin N → ZMod 3) → ℝ) → (Fin N → ZMod 3) → ℝ :=
      fun e h x => if isGood x then (1 / 3 : ℝ) * ∑ t : ZMod 3, h (shift e t x) else 0
    have hchain : ∀ S ∈ allDisj,
        ∑ x,
          (if isGood x then piW x S *
            (1 - ∑ y, (if isGood y then (mkCopy x S).pointMass y else 0)) else 0) ≤
        ∑ x ∈ Wbad, (if isGood x then piW x S else 0) * (S.card : ℝ) := by
      intro S hS
      let L := S.toList
      have hL_mem : ∀ e ∈ L, e ∈ S := fun e he => Finset.mem_toList.mp he
      have hL_nd : L.Nodup := Finset.nodup_toList S
      have hL_len : L.length = S.card := Finset.length_toList S
      let ν0 : (Fin N → ZMod 3) → ℝ := fun x => if isGood x then piW x S else 0
      have hν0_nonneg : ∀ x, 0 ≤ ν0 x := fun x => by
        dsimp only [ν0]; split_ifs with hx
        · exact hpiW_nonneg x hx S hS
        · exact le_rfl
      have hstep_sum_eq : ∀ e ∈ S, ∀ (ν h : (Fin N → ZMod 3) → ℝ),
          (∀ x, ¬ isGood x → ν x = 0) →
          (∀ x, ¬ isGood x → h x = 0) →
          ∑ x, ν x * step e h x = ∑ x, step e ν x * h x := by
        intro e heS ν h hν_bad hh_bad
        have h1 : ∑ x, ν x * step e h x =
            (1 / 3 : ℝ) * ∑ t : ZMod 3, ∑ x, (if isGood x then ν x else 0) * h (shift e t x) := by
          calc ∑ x, ν x * step e h x
              = ∑ x, (1 / 3 : ℝ) * ∑ t : ZMod 3, ν x * h (shift e t x) :=
                Finset.sum_congr rfl fun x _ => by
                  dsimp only [step]; split_ifs with hx
                  · rw [← mul_assoc, mul_comm (ν x), mul_assoc, Finset.mul_sum]
                  · simp [hν_bad x hx]
            _ = (1 / 3 : ℝ) * ∑ t : ZMod 3, ∑ x, (if isGood x then ν x else 0) * h (shift e t x) :=
              by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by
                  split_ifs with hx
                  · rfl
                  · rw [hν_bad x hx, zero_mul]
        have h2 : ∑ x, step e ν x * h x =
            (1 / 3 : ℝ) * ∑ t : ZMod 3, ∑ y, ν (shift e (-t) y) * (if isGood y then h y else 0) :=
              by
          calc ∑ x, step e ν x * h x
              = ∑ x, (1 / 3 : ℝ) * ∑ t : ZMod 3, ν (shift e t x) * (if isGood x then h x else 0) :=
                Finset.sum_congr rfl fun x _ => by
                  dsimp only [step]; split_ifs with hx
                  · rw [mul_assoc, Finset.sum_mul]
                  · simp
            _ =
              (1 / 3 : ℝ) * ∑ t : ZMod 3, ∑ y, ν (shift e (-t) y) *
                (if isGood y then h y else 0) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1
                exact (Equiv.sum_comp (Equiv.neg (ZMod 3))
                  (fun t => ∑ y, ν (shift e t y) * (if isGood y then h y else 0))).symm
        rw [h1, h2]; congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hbij := Equiv.sum_comp (Equiv.ofBijective (shift e (-t)) (hshift_bij e (-t)))
          (fun x => (if isGood x then ν x else 0) * h (shift e t x))
        rw [← hbij]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Equiv.ofBijective_apply, hshift_add, neg_add_cancel, hshift_zero]
        by_cases hgy : isGood y
        · by_cases hgsh : isGood (shift e (-t) y)
          · simp [hgy, hgsh]
          · simp [hgy, hgsh, hν_bad _ hgsh]
        · by_cases hgsh : isGood (shift e (-t) y)
          · simp [hgy, hgsh, hh_bad _ hgy]
          · simp [hgy, hgsh, hν_bad _ hgsh]
      -- Recursive chains `ν`, `g`, `u` over a prefix `P : List (Finset (Fin N))`
      let rec_ν : List (Finset (Fin N)) → (Fin N → ZMod 3) → ℝ := fun P =>
        P.foldr step ν0
      let g0 : (Fin N → ZMod 3) → ℝ := fun x => if isGood x then 1 else 0
      let rec_g : List (Finset (Fin N)) → (Fin N → ZMod 3) → ℝ := fun P =>
        P.foldr step g0
      let ustep : Finset (Fin N) → ((Fin N → ZMod 3) → ℝ) → (Fin N → ZMod 3) → ℝ :=
        fun e h x => (1 / 3 : ℝ) * ∑ t : ZMod 3, h (shift e t x)
      let rec_u : List (Finset (Fin N)) → (Fin N → ZMod 3) → ℝ := fun P =>
        P.foldr ustep g0
      -- `0 ≤ rec_ν P x ≤ ν0 x` for every sublist `P` of `L`
      have hν_bd : ∀ P : List (Finset (Fin N)), (∀ e ∈ P, e ∈ S) →
          ∀ x, 0 ≤ rec_ν P x ∧ rec_ν P x ≤ ν0 x := by
        intro P hPS
        induction P with
        | nil => intro x; exact ⟨hν0_nonneg x, le_rfl⟩
        | cons e P ih =>
          have hP := ih (fun e' he' => hPS e' (List.mem_cons_of_mem _ he'))
          have heS := hPS e List.mem_cons_self
          intro x; dsimp only [rec_ν, List.foldr_cons, step]
          split_ifs with hx
          · refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => (hP _).1), ?_⟩
            calc (1 / 3 : ℝ) * ∑ t : ZMod 3, rec_ν P (shift e t x)
                ≤ (1 / 3 : ℝ) * ∑ t : ZMod 3, ν0 (shift e t x) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => (hP _).2) (by norm_num)
              _ ≤ (1 / 3 : ℝ) * ∑ _t : ZMod 3, ν0 x :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => by
                    dsimp only [ν0]; split_ifs with hgt
                    · by_cases hcx : ∀ e' ∈ S, compat e' x
                      · rw [(hshift_pi S hS e heS t x (Finset.mem_filter.mpr ⟨hS, hcx⟩)).2]
                      · have hnc : ¬ (∀ e' ∈ S, compat e' (shift e t x)) := fun hc' => by
                          have := (hshift_pi S hS e heS (-t) (shift e t x)
                            (Finset.mem_filter.mpr ⟨hS, hc'⟩)).1
                          rw [hshift_neg] at this; exact hcx (Finset.mem_filter.mp this).2
                        rw [hpiW_zero_incompat _ S hS hnc, hpiW_zero_incompat _ S hS hcx]
                    · exact hpiW_nonneg x hx S hS) (by norm_num)
              _ = ν0 x := by
                  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring
          · exact ⟨le_rfl, hν0_nonneg x⟩
      -- One-step loss: `∑ rec_ν P - ∑ step e (rec_ν P) ≤ ∑_{x ∈ Wbad} ν0 x`
      have hloss_step : ∀ P : List (Finset (Fin N)), (∀ e ∈ P, e ∈ S) → ∀ e ∈ S,
          ∑ x, rec_ν P x - ∑ x, step e (rec_ν P) x ≤ ∑ x ∈ Wbad, ν0 x := by
        intro P hPS e heS
        have he_le : e.card ≤ k :=
          SS.card_le e ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) heS)
        have havg_eq : ∑ x, (1 / 3 : ℝ) * ∑ t : ZMod 3, rec_ν P (shift e t x) = ∑ x, rec_ν P x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hbij : ∀ t : ZMod 3, ∑ x, rec_ν P (shift e t x) = ∑ x, rec_ν P x := fun t =>
            Equiv.sum_comp (Equiv.ofBijective (shift e t) (hshift_bij e t)) (rec_ν P)
          simp_rw [hbij, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast
          ring
        calc ∑ x, rec_ν P x - ∑ x, step e (rec_ν P) x
            = ∑ x, (if ¬ isGood x then (1 / 3 : ℝ) * ∑ t : ZMod 3, rec_ν P (shift e t x) else 0) :=
              by
              rw [← havg_eq, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ => by dsimp only [step]; split_ifs <;> linarith
          _ = (1 / 3 : ℝ) * ∑ t : ZMod 3, ∑ x,
                (if ¬ isGood x then rec_ν P (shift e t x) else 0) := by
              rw [Finset.mul_sum]
              calc (∑ x, if ¬isGood x then (1 / 3 : ℝ) * ∑ t : ZMod 3, rec_ν P (shift e t x) else 0)
                  = ∑ x, ∑ t : ZMod 3,
                    (if ¬isGood x then (1 / 3 : ℝ) * rec_ν P (shift e t x) else 0) :=
                    Finset.sum_congr rfl fun x _ => by
                      by_cases hx : ¬isGood x <;> simp [hx, Finset.mul_sum]
                _ =
                  ∑ t : ZMod 3, ∑ x,
                    (if ¬isGood x then (1 / 3 : ℝ) * rec_ν P (shift e t x) else 0) :=
                    Finset.sum_comm
                _ =
                  ∑ t : ZMod 3, (1 / 3 : ℝ) * ∑ x,
                    (if ¬isGood x then rec_ν P (shift e t x) else 0) :=
                    Finset.sum_congr rfl fun t _ => by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun x _ => by
                        by_cases hx : ¬isGood x <;> simp [hx]
          _ ≤ (1 / 3 : ℝ) * ∑ _t : ZMod 3, ∑ y ∈ Wbad, ν0 y :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => by
                have hre : ∑ x, (if ¬ isGood x then rec_ν P (shift e t x) else 0) =
                    ∑ y, (if ¬ isGood (shift e (-t) y) then rec_ν P y else 0) := by
                  have := Equiv.sum_comp (Equiv.ofBijective (shift e t) (hshift_bij e t))
                    (fun y => if ¬ isGood (shift e (-t) y) then rec_ν P y else 0)
                  rw [← this]
                  exact Finset.sum_congr rfl fun x _ => by simp [hshift_neg]
                rw [hre]
                calc ∑ y, (if ¬ isGood (shift e (-t) y) then rec_ν P y else 0)
                    ≤ ∑ y ∈ Wbad, rec_ν P y := by
                      rw [← Finset.sum_filter]
                      exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
                        have hny := (Finset.mem_filter.mp hy).2
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, shift e (-t) y, hny, ?_⟩
                        have hsub : (Finset.univ.filter fun i : Fin N =>
                          y i ≠ shift e (-t) y i) ⊆ e :=
                          fun i hi => by
                            by_contra hn; exact (Finset.mem_filter.mp hi).2 (by simp [shift, hn])
                        exact (Finset.card_le_card hsub).trans he_le)
                        (fun y _ _ => (hν_bd P hPS y).1)
                  _ ≤ ∑ y ∈ Wbad, ν0 y := Finset.sum_le_sum fun y _ => (hν_bd P hPS y).2) (by
                    norm_num)
          _ = ∑ y ∈ Wbad, ν0 y := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring
      -- Total loss over `L`: `∑ ν0 - ∑ rec_ν L ≤ S.card * ∑_{Wbad} ν0`
      have htotal_loss : ∑ x, ν0 x - ∑ x, rec_ν L x ≤ (S.card : ℝ) * ∑ x ∈ Wbad, ν0 x := by
        have hind_loss : ∀ P : List (Finset (Fin N)), (∀ e ∈ P, e ∈ S) →
            ∑ x, ν0 x - ∑ x, rec_ν P x ≤ (P.length : ℝ) * ∑ x ∈ Wbad, ν0 x := by
          intro P hPS
          induction P with
          | nil => simp [rec_ν]
          | cons e P ih =>
            have h1 := ih (fun e' he' => hPS e' (List.mem_cons_of_mem _ he'))
            have h2 :=
              hloss_step P (fun e' he' =>
                hPS e' (List.mem_cons_of_mem _ he')) e (hPS e List.mem_cons_self)
            simp only [rec_ν, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
            linarith
        rw [← hL_len]; exact hind_loss L hL_mem
      -- Adjoint identity: `∑ ν0 * rec_g P = ∑ rec_ν P`
      have hadj : ∀ (P : List (Finset (Fin N))), (∀ e ∈ P, e ∈ S) →
          ∑ x, ν0 x * rec_g P x = ∑ x, rec_ν P.reverse x := by
        have hgen : ∀ (P Q : List (Finset (Fin N))), (∀ e ∈ P, e ∈ S) → (∀ e ∈ Q, e ∈ S) →
            ∑ x, rec_ν Q x * rec_g P x = ∑ x, rec_ν (P.reverse ++ Q) x := by
          intro P Q hPS hQS
          induction P generalizing Q with
          | nil =>
            simp only [rec_g, List.foldr_nil, List.reverse_nil, List.nil_append]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [g0]; split_ifs with hx
            · ring
            · have h0 : rec_ν Q x = 0 := by
                cases Q with
                | nil => simp [rec_ν, ν0, hx]
                | cons e Q' => simp [rec_ν, List.foldr_cons, step, hx]
              simp [h0]
          | cons e P ih =>
            simp only [rec_g, List.foldr_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append]
            have hQbad : ∀ x, ¬ isGood x → rec_ν Q x = 0 := fun x hx => by
              cases Q with
              | nil => simp [rec_ν, ν0, hx]
              | cons e' Q' => simp [rec_ν, List.foldr_cons, step, hx]
            have hPbad : ∀ x, ¬ isGood x → rec_g P x = 0 := fun x hx => by
              cases P with
              | nil => simp [rec_g, g0, hx]
              | cons e' P' => simp [rec_g, List.foldr_cons, step, hx]
            rw [hstep_sum_eq e (hPS e List.mem_cons_self) (rec_ν Q) (rec_g P) hQbad hPbad]
            exact ih (e :: Q) (fun e' he' => hPS e' (List.mem_cons_of_mem _ he'))
              (fun e' he' => (List.mem_cons.mp he').elim
                (fun h => h ▸ hPS e List.mem_cons_self) (hQS e'))
        intro P hPS
        simpa [rec_ν] using hgen P [] hPS (by simp)
      -- Pointwise domination: `0 ≤ rec_g P x ≤ rec_u P x`
      have hg_le_u : ∀ (P : List (Finset (Fin N))) x, 0 ≤ rec_g P x ∧ rec_g P x ≤ rec_u P x := by
        intro P; induction P with
        | nil => intro x; dsimp only [rec_g, rec_u, List.foldr_nil, g0]; split_ifs <;> norm_num
        | cons e P ih =>
          intro x; dsimp only [rec_g, rec_u, List.foldr_cons, step, ustep]
          split_ifs with hx
          · exact ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => (ih _).1),
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => (ih _).2) (by norm_num)⟩
          · exact ⟨le_rfl, mul_nonneg (by
              norm_num) (Finset.sum_nonneg fun t _ => (ih _).1.trans (ih _).2)⟩
      -- Exact average identity: `rec_u P x = 3^(-|P|) * ∑_{t : P → ZMod 3} g0(x + ∑ t_r • suppStep
      -- e_r)`
      have hrec_u_eq : ∀ (P : List (Finset (Fin N))) (hnd : P.Nodup) (x : Fin N → ZMod 3),
          rec_u P x = (3 : ℝ) ^ (-(P.length : ℤ)) *
            ∑ t : Fin P.length → ZMod 3, g0 (x + ∑ r : Fin P.length, t r • suppStep P[r.1]) := by
        intro P hnd; induction P with
        | nil =>
          intro x; dsimp only [rec_u, List.foldr_nil, List.length_nil]
          rw [CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul]
          have hcard1 : (Finset.univ : Finset (Fin 0 → ZMod 3)).card = 1 := by simp
          have hsum_eq : ∑ t : Fin 0 → ZMod 3, g0 (x + ∑ r : Fin 0, t r • suppStep ([][r.1])) =
              ∑ _t : Fin 0 → ZMod 3, g0 x :=
            Finset.sum_congr rfl fun t _ => congrArg g0 (funext fun i => by
              simp [Pi.add_apply])
          rw [hsum_eq, Finset.sum_const, hcard1, one_smul]
        | cons e P ih =>
          simp only [List.nodup_cons] at hnd
          intro x; dsimp only [rec_u, List.foldr_cons, ustep]
          have hih_eq : ∀ t : ZMod 3, rec_u P (shift e t x) =
              (3 : ℝ) ^ (-(P.length : ℤ)) *
                ∑ tr : Fin P.length →
                  ZMod 3, g0 (shift e t x + ∑ r : Fin P.length, tr r • suppStep P[r.1]) :=
            fun t => ih hnd.2 (shift e t x)
          change (1 / 3 : ℝ) * ∑ t : ZMod 3, rec_u P (shift e t x) = _
          simp_rw [hih_eq]
          rw [← Finset.mul_sum, ← mul_assoc,
            show (1 / 3 : ℝ) * (3 : ℝ) ^ (-(P.length : ℤ)) =
              (3 : ℝ) ^ (-(((e :: P).length : ℕ) : ℤ)) by
              rw [List.length_cons, one_div, ← zpow_neg_one (3 : ℝ), ← zpow_add₀ (by
                norm_num)]; congr 1; omega]
          congr 1
          rw [← Fintype.sum_prod_type']
          let eFin : (ZMod 3 × (Fin P.length → ZMod 3)) ≃ (Fin (e :: P).length → ZMod 3) :=
            { toFun := fun ⟨t0, tr⟩ r => Fin.cases t0 tr r
              invFun := fun t => (t 0, fun r => t r.succ)
              left_inv := fun ⟨t0, tr⟩ => by apply Prod.ext <;> [rfl; (funext r; rfl)]
              right_inv := fun t => funext fun r => by cases r using Fin.cases <;> rfl }
          refine Fintype.sum_equiv eFin _ _ fun ⟨t0, tr⟩ => ?_
          congr 1
          have hrhs : ∑ r : Fin (e :: P).length, eFin (t0, tr) r • suppStep (e :: P)[r.1] =
              t0 • suppStep e + ∑ r : Fin P.length, tr r • suppStep P[r.1] := by
            change ∑ r : Fin (P.length + 1), eFin (t0, tr) r • suppStep (e :: P)[r.1] = _
            rw [Fin.sum_univ_succ]; rfl
          rw [hrhs]; funext i
          simp only [Pi.add_apply, Pi.smul_apply, shift, suppStep]
          split_ifs <;> ring
      have hrec_u_L : ∀ x, rec_u L x = ∑ y, (if isGood y then (mkCopy x S).pointMass y else 0) := by
        intro x
        have havg : ∑ y, (if isGood y then (mkCopy x S).pointMass y else 0) =
          (mkCopy x S).avg g0 := by
          rw [(mkCopy x S).avg_eq_sum_pointMass]
          exact Finset.sum_congr rfl fun y _ => by dsimp only [g0]; split_ifs <;> ring
        rw [havg, hrec_u_eq L hL_nd x]; unfold Copy.avg
        rw [show (3 : ℝ) ^ (-(L.length : ℤ)) = (3 : ℝ) ^ (-((mkCopy x S).dim : ℤ)) by
          rw [hmkCopy_dim x S hS, hL_len]]
        congr 1
        let eL : Fin L.length ≃ (mkCopy x S).dirs :=
          { toFun := fun r => ⟨L[r.1], by simp [mkCopy, hS, hL_mem _ (List.getElem_mem r.2)]⟩
            invFun := fun ⟨e, he⟩ =>
              have hm : e ∈ L := Finset.mem_toList.mpr (by simpa [mkCopy, hS] using he)
              ⟨(List.mem_iff_getElem.mp hm).choose, (List.mem_iff_getElem.mp hm).choose_spec.1⟩
            left_inv := fun r => Fin.ext (by
              have hm : L[r.1] ∈ L := List.getElem_mem r.2
              have hspec := (List.mem_iff_getElem.mp hm).choose_spec
              have : L[(List.mem_iff_getElem.mp hm).choose]'(hspec.1) = L[r.1]'r.2 := hspec.2
              exact (List.Nodup.getElem_inj_iff hL_nd).mp this)
            right_inv := fun ⟨e, he⟩ => Subtype.ext
              (List.mem_iff_getElem.mp (Finset.mem_toList.mpr (by
                simpa [mkCopy, hS] using he))).choose_spec.2 }
        refine Fintype.sum_equiv (Equiv.arrowCongr eL (Equiv.refl (ZMod 3))) _ _ fun t => ?_
        congr 1; unfold Copy.eval; rw [hmkCopy_base]; congr 1
        refine Fintype.sum_equiv eL _ _ fun r => ?_
        simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
          Equiv.symm_apply_apply]; rfl
      have hloss_rev : ∑ x, ν0 x - ∑ x, rec_ν L.reverse x ≤ (S.card : ℝ) * ∑ x ∈ Wbad, ν0 x := by
        have hind_loss : ∀ P : List (Finset (Fin N)), (∀ e ∈ P, e ∈ S) →
            ∑ x, ν0 x - ∑ x, rec_ν P x ≤ (P.length : ℝ) * ∑ x ∈ Wbad, ν0 x := by
          intro P hPS; induction P with
          | nil => simp [rec_ν]
          | cons e P ih =>
            have h1 := ih (fun e' he' => hPS e' (List.mem_cons_of_mem _ he'))
            have h2 :=
              hloss_step P (fun e' he' =>
                hPS e' (List.mem_cons_of_mem _ he')) e (hPS e List.mem_cons_self)
            simp only [rec_ν, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
            linarith
        have := hind_loss L.reverse (fun e he => hL_mem e (List.mem_reverse.mp he))
        rwa [List.length_reverse, hL_len] at this
      calc ∑ x,
        (if isGood x then piW x S *
          (1 - ∑ y, (if isGood y then (mkCopy x S).pointMass y else 0)) else 0)
          = ∑ x, ν0 x * (1 - rec_u L x) :=
            Finset.sum_congr rfl fun x _ => by
              rw [hrec_u_L x]; dsimp only [ν0]; split_ifs <;> ring
        _ ≤ ∑ x, ν0 x * (1 - rec_g L x) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
              linarith [(hg_le_u L x).2]) (hν0_nonneg x)
        _ = ∑ x, ν0 x - ∑ x, rec_ν L.reverse x := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
            congr 1; exact hadj L hL_mem
        _ ≤ (S.card : ℝ) * ∑ x ∈ Wbad, ν0 x := hloss_rev
        _ = ∑ x ∈ Wbad, (if isGood x then piW x S else 0) * (S.card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    -- Sum over `S ∈ allDisj`: `E(1 - K 1) ≤ N * Pr[Wbad] ≤ N * exp(-N^(1/7)) ≤ n^(-20)`!
    have hsum_loss : (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, (1 - ∑ y, K x y) ≤
        (N : ℝ) * ((3 : ℝ) ^ (-(N : ℤ)) * (Wbad.card : ℝ)) := by
      have hrow_eq : ∀ x, 1 - ∑ y, K x y =
          if isGood x then ∑ S ∈ allDisj,
            piW x S * (1 - ∑ y, (if isGood y then (mkCopy x S).pointMass y else 0)) else 0 := by
        intro x; dsimp only [K]; split_ifs with hx
        · rw [Finset.sum_comm]
          have : ∑ S ∈ allDisj, piW x S = 1 := hpiW_sum_one x
          calc 1 - ∑ S ∈ allDisj, ∑ y, piW x S * (if isGood y then (mkCopy x S).pointMass y else 0)
              = ∑ S ∈ allDisj, piW x S - ∑ S ∈ allDisj, piW x S * ∑ y,
                (if isGood y then (mkCopy x S).pointMass y else 0) := by
                rw [this]; congr 1
                exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
            _ = _ := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun S _ => by ring
        · simp
      have hsub_sum : ∑ x ∈ Wbad, ∑ S ∈ allDisj, (if isGood x then piW x S else 0) ≤
        (Wbad.card : ℝ) := by
        calc ∑ x ∈ Wbad, ∑ S ∈ allDisj, (if isGood x then piW x S else 0)
            ≤ ∑ _x ∈ Wbad, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              split_ifs
              · rw [hpiW_sum_one]
              · simp
          _ = (Wbad.card : ℝ) := by simp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_sum (by
        positivity)) hN_Rpos.le)
      calc (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, (1 - ∑ y, K x y)
          = (3 : ℝ) ^ (-(N : ℤ)) * ∑ S ∈ allDisj, ∑ x,
              (if isGood x then piW x S *
                (1 - ∑ y, (if isGood y then (mkCopy x S).pointMass y else 0)) else 0) := by
            congr 1; simp_rw [hrow_eq]
            rw [← Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        _ ≤
          (3 : ℝ) ^ (-(N : ℤ)) * ∑ S ∈ allDisj, ∑ x ∈ Wbad, (if isGood x then piW x S else 0) *
            (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchain) (by positivity)
        _ ≤
          (3 : ℝ) ^ (-(N : ℤ)) * ∑ S ∈ allDisj, ∑ x ∈ Wbad, (if isGood x then piW x S else 0) *
            (N : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun x _ => by
              have hSc : S.card ≤ N := by
                have hpd := (Finset.mem_filter.mp hS).2
                have hbu : (S.biUnion id).card = ∑ e ∈ S, e.card := Finset.card_biUnion hpd
                have hge : S.card ≤ ∑ e ∈ S, e.card := by
                  calc S.card = ∑ _e ∈ S, 1 := by simp
                    _ ≤ ∑ e ∈ S, e.card := Finset.sum_le_sum fun e he => by
                        have :=
                          SS.card_ge e ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) he)
                        omega
                have hle : (S.biUnion id).card ≤ N := (Finset.card_le_univ _).trans (by simp)
                omega
              refine mul_le_mul_of_nonneg_left (by exact_mod_cast hSc) ?_
              split_ifs with hx
              · exact hpiW_nonneg x hx S hS
              · exact le_rfl) (by positivity)
        _ =
          (N : ℝ) *
            ((3 : ℝ) ^ (-(N : ℤ)) * ∑ x ∈ Wbad, ∑ S ∈ allDisj,
              (if isGood x then piW x S else 0)) := by
            rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]; ring
    refine hsum_loss.trans ?_
    have htail : (N : ℝ) * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 7)) ≤ (n : ℝ) ^ (-20 : ℤ) := by
      have hn_le_N3 : (n : ℝ) ≤ (N : ℝ) ^ 3 := by
        have h1 : (n : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast hn_le
        have h2 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
        nlinarith
      have hN60 : (N : ℝ) ^ (-60 : ℤ) ≤ (n : ℝ) ^ (-20 : ℤ) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (by positivity) (by
          rw [show (n : ℝ) ^ (20 : ℤ) = (n : ℝ) ^ 20 by rfl,
              show (N : ℝ) ^ (60 : ℤ) = (N : ℝ) ^ 60 by rfl]
          calc (n : ℝ) ^ 20 ≤ ((N : ℝ) ^ 3) ^ 20 := by gcongr
            _ = (N : ℝ) ^ 60 := by ring)
      have hN61 : (N : ℝ) * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 7)) ≤ (N : ℝ) ^ (-60 : ℤ) := by
        rw [zpow_neg, show (N : ℝ) ^ (60 : ℤ) = (N : ℝ) ^ 60 by rfl,
          ← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 60)]
        rw [mul_inv_cancel₀ (by positivity : (N : ℝ) ^ 60 ≠ 0)]
        have harg : (61 : ℝ) * Real.log (N : ℝ) - (N : ℝ) ^ ((1 : ℝ) / 7) =
            Real.log (N : ℝ) * 61 - (N : ℝ) ^ ((1 : ℝ) / 7) := by ring
        rw [show (N : ℝ) ^ 60 * ((N : ℝ) * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 7))) =
          Real.exp (61 * Real.log (N : ℝ) - (N : ℝ) ^ ((1 : ℝ) / 7)) by
            rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_mul, Real.exp_log hN_Rpos,
              show (N : ℝ) ^ (61 : ℝ) = (N : ℝ) ^ 61 by rw [← Real.rpow_natCast]; norm_num]
            ring]
        rw [Real.exp_le_one_iff]
        have h2 := hN_ge_exp 2 (1 / 7) (by norm_num)
        simp only [Nat.factorial] at h2; norm_num at h2
        nlinarith
      exact hN61.trans hN60
    exact (mul_le_mul_of_nonneg_left hPr_W hN_Rpos.le).trans htail
  -- Expected dimension ≥ τ / 2, reverse Markov gives Pr[good ∧ dim ≥ τ / 4] ≥ τ / (4N) ≥ 1 /
  -- P_R R
  have hE_dim : τ / 2 ≤ (3 : ℝ) ^ (-(N : ℤ)) *
      ∑ x, if isGood x then ∑ S ∈ allDisj, piW x S * (S.card : ℝ) else 0 := by
    have hgood_sum : ∀ x, ∑ S ∈ allDisj, piW x S * (S.card : ℝ) = ∑ e ∈ SS.E, z_e x e := by
      intro x
      calc ∑ S ∈ allDisj, piW x S * (S.card : ℝ)
          = ∑ S ∈ allDisj, ∑ e ∈ S, piW x S :=
            Finset.sum_congr rfl fun S _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ e ∈ SS.E, ∑ S ∈ allDisj.filter (fun S => e ∈ S), piW x S := by
            have h1 : ∀ S ∈ allDisj, ∑ e ∈ S, piW x S =
                ∑ e ∈ SS.E, if e ∈ S then piW x S else 0 := fun S hS => by
              rw [← Finset.sum_filter]
              congr 1; ext e; simp only [Finset.mem_filter, iff_and_self]
              exact fun h => (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) h
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_filter]
        _ = ∑ e ∈ SS.E, z_e x e :=
            Finset.sum_congr rfl fun e he => by
              have h := hpiW_marg x {e} (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                (Finset.singleton_subset_iff.mpr he), by simp⟩)
              simpa using h
    simp_rw [hgood_sum]
    have hE_total : (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, ∑ e ∈ SS.E, z_e x e = τ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have he_avg : ∀ e ∈ SS.E, (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, z_e x e = a := by
        intro e he
        have hcomp_card : (Finset.univ.filter fun x : Fin N → ZMod 3 => compat e x).card =
            3 * 3 ^ (N - e.card) := by
          let eSub : (Fin N → ZMod 3) ≃ ((↥e → ZMod 3) × (↥(eᶜ) → ZMod 3)) :=
            { toFun := fun x => (fun i => x i.1, fun i => x i.1)
              invFun := fun ⟨f, g⟩ i =>
                if h : i ∈ e then f ⟨i, h⟩ else g ⟨i, Finset.mem_compl.mpr h⟩
              left_inv := fun x => funext fun i => by by_cases h : i ∈ e <;> simp [h]
              right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
                (funext fun ⟨i, hi⟩ => by simp [Finset.mem_compl.mp hi]) }
          let shifts : Finset (↥e → ZMod 3) :=
            Finset.univ.image (fun t : ZMod 3 => fun i : ↥e => SS.assign e i.1 + t)
          have hsh_card : shifts.card = 3 := by
            rw [Finset.card_image_of_injective _ fun t₁ t₂ h => by
              obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (SS.card_ge e he))
              have := congrFun h ⟨i, hi⟩; exact add_left_cancel this]
            simp
          have hbij : (Finset.univ.filter fun x : Fin N → ZMod 3 => compat e x).card =
              (shifts ×ˢ (Finset.univ : Finset (↥(eᶜ) → ZMod 3))).card := by
            refine Finset.card_bij (fun x _ => eSub x) ?_ (fun _ _ _ _ h => eSub.injective h) ?_
            · intro x hx
              obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx).2
              exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _,
                funext fun ⟨i, hi⟩ => (ht i hi).symm⟩, Finset.mem_univ _⟩
            · intro ⟨f, g⟩ hp
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
              refine ⟨eSub.symm (fun i : ↥e => SS.assign e i.1 + t, g),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, fun i hi => by
                  simp [eSub, hi]⟩, eSub.apply_symm_apply _⟩
          rw [hbij, Finset.card_product, hsh_card, Finset.card_univ, Fintype.card_fun,
            ZMod.card, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
        calc (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, z_e x e
            = (3 : ℝ) ^ (-(N : ℤ)) * ((Finset.univ.filter (compat e)).card : ℝ) * (a / p_e e) := by
              rw [show ∑ x, z_e x e = ∑ x ∈ Finset.univ.filter (compat e), a / p_e e by
                rw [Finset.sum_filter], Finset.sum_const, nsmul_eq_mul]; ring
          _ = a := by
              rw [hcomp_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              dsimp only [p_e]
              have hle : e.card ≤ N := (Finset.card_le_univ e).trans (by simp)
              have hpow : (3 : ℝ) ^ (-(N : ℤ)) * (3 * (3 : ℝ) ^ (N - e.card)) =
                (3 : ℝ) ^ (1 - (e.card : ℤ)) := by
                rw [← zpow_natCast (3 : ℝ) (N - e.card), show (3 : ℝ) *
                  (3 : ℝ) ^ ((N - e.card : ℕ) : ℤ) =
                  (3 : ℝ) ^ (1 : ℤ) * (3 : ℝ) ^ ((N - e.card : ℕ) : ℤ) by rw [zpow_one],
                  ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
                congr 1; omega
              have hpe_ne : (3 : ℝ) ^ (1 - (e.card : ℤ)) ≠ 0 := by positivity
              calc (3 : ℝ) ^ (-(N : ℤ)) * (3 * (3 : ℝ) ^ (N - e.card)) *
                (a / (3 : ℝ) ^ (1 - (e.card : ℤ)))
                  = (3 : ℝ) ^ (1 - (e.card : ℤ)) * (a / (3 : ℝ) ^ (1 - (e.card : ℤ))) := by
                    rw [hpow]
                _ = a := mul_div_cancel₀ a hpe_ne
      rw [Finset.sum_congr rfl he_avg, Finset.sum_const, SS.card_E, nsmul_eq_mul]
      dsimp only [a]; exact mul_div_cancel₀ τ hM_Rpos.ne'
    have hbad_sum : (3 : ℝ) ^ (-(N : ℤ)) *
        ∑ x ∈ Finset.univ.filter (fun x => ¬ isGood x), ∑ e ∈ SS.E, z_e x e ≤ τ / 2 := by
      have hpt : ∀ x, ∑ e ∈ SS.E, z_e x e ≤ τ * (3 : ℝ) ^ k := fun x => by
        calc ∑ e ∈ SS.E, z_e x e ≤ ∑ _e ∈ SS.E, a * (3 : ℝ) ^ k :=
              Finset.sum_le_sum fun e he => by
                dsimp only [z_e]; split_ifs
                · rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hinv_pe_le e he) ha_pos.le
                · positivity
          _ = (M : ℝ) * (a * (3 : ℝ) ^ k) := by rw [Finset.sum_const, SS.card_E, nsmul_eq_mul]
          _ = τ * (3 : ℝ) ^ k := by dsimp only [a]; field_simp [hM_Rpos.ne']
      have h3e : (3 : ℝ) ^ k * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 6)) ≤ 1 / 2 := by
        have h1 : (3 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 3) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        rw [h1, ← Real.exp_add, show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
        apply Real.exp_le_exp.mpr
        have hl3 : Real.log 3 ≤ 2 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num); linarith
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hN16 := hN_ge_exp 1 (1 / 6) (by norm_num)
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hN16
        nlinarith
      calc (3 : ℝ) ^ (-(N : ℤ)) * ∑ x ∈ Finset.univ.filter (fun x =>
        ¬ isGood x), ∑ e ∈ SS.E, z_e x e
          ≤ (3 : ℝ) ^ (-(N : ℤ)) * ∑ _x ∈ Finset.univ.filter (fun x =>
            ¬ isGood x), (τ * (3 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
        _ = τ * ((3 : ℝ) ^ k * ((3 : ℝ) ^ (-(N : ℤ)) *
              ((Finset.univ.filter fun x => ¬ isGood x).card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ τ * ((3 : ℝ) ^ k * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 6))) := by gcongr
        _ ≤ τ * (1 / 2) := by gcongr
        _ = τ / 2 := by ring
    have hsplit : ∑ x, ∑ e ∈ SS.E, z_e x e =
        (∑ x, if isGood x then ∑ e ∈ SS.E, z_e x e else 0) +
        ∑ x ∈ Finset.univ.filter (fun x => ¬ isGood x), ∑ e ∈ SS.E, z_e x e := by
      rw [← Finset.sum_filter, Finset.sum_filter_add_sum_filter_not]
    have hmul : τ = ((3 : ℝ) ^ (-(N : ℤ)) * ∑ x, if isGood x then ∑ e ∈ SS.E, z_e x e else 0) +
        (3 : ℝ) ^ (-(N : ℤ)) * ∑ x ∈ Finset.univ.filter (fun x =>
          ¬ isGood x), ∑ e ∈ SS.E, z_e x e := by
      rw [← mul_add, ← hsplit, hE_total]
    linarith
  -- Package `BlockKernel`!
  have h400_le : 400 * k ^ 2 ≤ P_R R := by
    rw [P_R_eq, hk_eq]
    have h1 : 400 * (192 * R) ^ 2 ≤ 2 ^ 25 * (1 + R) ^ 2 := by
      have : R ^ 2 ≤ (1 + R) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hconst : 400 * 192 ^ 2 ≤ 2 ^ 25 := by norm_num
      calc 400 * (192 * R) ^ 2 = (400 * 192 ^ 2) * R ^ 2 := by ring
        _ ≤ 2 ^ 25 * (1 + R) ^ 2 := Nat.mul_le_mul hconst this
    have h2 : 2 ^ 25 ≤ 2 ^ 512 := by
      have ha : 2 ^ 25 ≤ 2 ^ 25 * 2 ^ 200 :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide))
      have hb : 2 ^ 25 * 2 ^ 200 ≤ (2 ^ 25 * 2 ^ 200) * 2 ^ 200 :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide))
      have hc : (2 ^ 25 * 2 ^ 200) * 2 ^ 200 ≤ ((2 ^ 25 * 2 ^ 200) * 2 ^ 200) * 2 ^ 87 :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide))
      exact (ha.trans (hb.trans hc)).trans_eq (by rw [← pow_add, ← pow_add, ← pow_add])
    have h3 : (1 + R) ^ 2 ≤ (1 + R) ^ 22 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact h1.trans (Nat.mul_le_mul h2 h3)
  let copyFam : (Fin N → ZMod 3) → Finset (Copy N) := fun x =>
    if isGood x then allDisj.image (mkCopy x) else {Copy.singleton x}
  let copyW : (Fin N → ZMod 3) → Copy N → ℝ := fun x C =>
    if isGood x then ∑ S ∈ allDisj.filter (fun S => mkCopy x S = C), piW x S else 1
  let copyG : (Fin N → ZMod 3) → Copy N → Finset (Fin N → ZMod 3) := fun x _ =>
    if isGood x then Finset.univ.filter isGood else {x}
  have hmk_inj : ∀ x S₁ S₂, S₁ ∈ allDisj → S₂ ∈ allDisj → mkCopy x S₁ = mkCopy x S₂ → S₁ = S₂ := by
    intro x S₁ S₂ h1 h2 heq
    have := congrArg Copy.dirs heq
    simpa [mkCopy, h1, h2] using this
  have hw_eq : ∀ x S, S ∈ allDisj →
      ∑ S' ∈ allDisj.filter (fun S' => mkCopy x S' = mkCopy x S), piW x S' = piW x S := by
    intro x S hS
    let F := allDisj.filter (fun S' => mkCopy x S' = mkCopy x S)
    have hmemS : S ∈ F := Finset.mem_filter.mpr ⟨hS, rfl⟩
    exact Finset.sum_eq_single S
      (fun S' hS' hne =>
        absurd (hmk_inj x S' S (Finset.mem_filter.mp hS').1 hS (Finset.mem_filter.mp hS').2) hne)
      (fun h => absurd hmemS h)
  refine ⟨{
    K := K
    nonneg := hK_nonneg
    symm := hK_symm
    rowSum_le_one := hK_row
    psd := hK_psd
    loss_le := hK_loss
    phase_eq := fun x y hpos => by
      dsimp only [K] at hpos
      by_cases hx : isGood x
      · rw [ite_eq_left hx] at hpos
        obtain ⟨S, hS, hSpos⟩ : ∃ S ∈ allDisj, 0 <
          piW x S * (if isGood y then (mkCopy x S).pointMass y else 0) := by
          by_contra hall; push Not at hall
          have hle0 := Finset.sum_nonpos hall
          linarith
        have hcx : ∀ e ∈ S, compat e x := by
          by_contra hnc; rw [hpiW_zero_incompat x S hS hnc, zero_mul] at hSpos; linarith
        have hcont : (mkCopy x S).contains y := by
          by_contra hnc; simp [Copy.pointMass, hnc] at hSpos
        exact (hcopy_inv x S (Finset.mem_filter.mpr ⟨hS, hcx⟩) y hcont).2.2.2.2.symm
      · rw [ite_eq_right hx] at hpos
        split_ifs at hpos with heq
        · rw [heq]
        · linarith
    copies := copyFam
    weight := copyW
    goodSet := copyG
    weight_nonneg := fun x C => by
      dsimp only [copyW]; split_ifs with hx
      · exact Finset.sum_nonneg fun S hS => hpiW_nonneg x hx S (Finset.mem_filter.mp hS).1
      · exact zero_le_one
    weight_sum := fun x => by
      dsimp only [copyFam, copyW]; split_ifs with hx
      · rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ h => hmk_inj x S₁ S₂ h₁ h₂ h)]
        rw [← hpiW_sum_one x]
        exact Finset.sum_congr rfl fun S hS => hw_eq x S hS
      · simp
    contains_self := fun x C hC => by
      dsimp only [copyFam] at hC; split_ifs at hC with hx
      · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hC
        have h := (mkCopy x S).contains_base; rwa [hmkCopy_base] at h
      · rw [Finset.mem_singleton.mp hC]; exact (Copy.singleton x).contains_base
    K_eq_subcopy := fun x y => by
      dsimp only [K, copyFam, copyW, copyG]
      by_cases hx : isGood x
      · simp only [ite_eq_left hx]
        rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ h => hmk_inj x S₁ S₂ h₁ h₂ h)]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hw_eq x S hS]
        by_cases hy : isGood y <;> simp [hy]
      · simp only [ite_eq_right hx, Finset.sum_singleton, one_mul, Finset.mem_singleton]
        by_cases hxy : x = y
        · subst hxy
          have hc : (Copy.singleton x).contains x := (Copy.singleton x).contains_base
          have hd : (Copy.singleton x).dim = 0 := by simp [Copy.singleton, Copy.dim]
          rw [ite_eq_left rfl, Copy.pointMass, ite_eq_left hc, hd, Nat.cast_zero, neg_zero,
            zpow_zero,
            ite_eq_left rfl]
        · simp [hxy, Ne.symm hxy]
    dim_prob := by
      have hdim_eq : ∀ x, ∑ C ∈ copyFam x, (if N ≤ C.dim * P_R R then copyW x C else 0) =
          if isGood x then ∑ S ∈ allDisj, (if N ≤ S.card * P_R R then piW x S else 0) else 0 := by
        intro x; dsimp only [copyFam, copyW]; split_ifs with hx
        · rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ h => hmk_inj x S₁ S₂ h₁ h₂ h)]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hmkCopy_dim x S hS, hw_eq x S hS]
        · have hlt : (Copy.singleton x).dim * P_R R < N := by
            change 0 * P_R R < N; simpa using hNpos
          rw [Finset.sum_singleton, ite_eq_right (not_le.mpr hlt)]
      rw [Finset.sum_congr rfl fun x _ => hdim_eq x]
      -- Reverse Markov: `τ / 2 ≤ τ / 4 + N * Pr[good ∧ S.card ≥ τ / 4]`
      have hmarkov : ∀ x, isGood x →
          ∑ S ∈ allDisj, piW x S * (S.card : ℝ) ≤
          τ / 4 + (N : ℝ) * ∑ S ∈ allDisj, (if N ≤ S.card * P_R R then piW x S else 0) := by
        intro x hx
        have hpt : ∀ S ∈ allDisj, piW x S * (S.card : ℝ) ≤
            piW x S * (τ / 4) + (N : ℝ) * (if N ≤ S.card * P_R R then piW x S else 0) := by
          intro S hS
          have hpi0 := hpiW_nonneg x hx S hS
          have hSc : S.card ≤ N := by
            have hpd := (Finset.mem_filter.mp hS).2
            have hbu : (S.biUnion id).card = ∑ e ∈ S, e.card := Finset.card_biUnion hpd
            have hge : S.card ≤ ∑ e ∈ S, e.card := by
              calc S.card = ∑ _e ∈ S, 1 := by simp
                _ ≤ ∑ e ∈ S, e.card := Finset.sum_le_sum fun e he => by
                    have := SS.card_ge e ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) he)
                    omega
            exact hge.trans (hbu ▸ (Finset.card_le_univ _).trans (by simp))
          by_cases hbig : N ≤ S.card * P_R R
          · rw [ite_eq_left hbig]; have hSR : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSc
            nlinarith [show 0 ≤ τ / 4 by dsimp only [τ]; positivity]
          · rw [ite_eq_right hbig, mul_zero, add_zero]
            have hlt : (S.card : ℝ) * (P_R R : ℝ) < (N : ℝ) := by exact_mod_cast not_le.mp hbig
            have h400R : (400 * (k : ℝ) ^ 2) ≤ (P_R R : ℝ) := by exact_mod_cast h400_le
            have hSle : (S.card : ℝ) ≤ τ / 4 := by
              dsimp only [τ]
              have hden : 0 < 100 * (k : ℝ) ^ 2 * 4 :=
                mul_pos (mul_pos (by norm_num) (pow_pos hk_pos 2)) (by norm_num)
              rw [div_div, le_div_iff₀ hden]
              have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
              nlinarith
            exact mul_le_mul_of_nonneg_left hSle hpi0
        calc ∑ S ∈ allDisj, piW x S * (S.card : ℝ)
            ≤ ∑ S ∈ allDisj, (piW x S * (τ / 4) + (N : ℝ) * (if N ≤
              S.card * P_R R then piW x S else 0)) :=
              Finset.sum_le_sum hpt
          _ =
            (∑ S ∈ allDisj, piW x S) * (τ / 4) + (N : ℝ) * ∑ S ∈ allDisj, (if N ≤
              S.card * P_R R then piW x S else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = _ := by rw [hpiW_sum_one, one_mul]
      have havg : (3 : ℝ) ^ (-(N : ℤ)) * ∑ x,
        (if isGood x then ∑ S ∈ allDisj, piW x S * (S.card : ℝ) else 0) ≤
          τ / 4 + (N : ℝ) * ((3 : ℝ) ^ (-(N : ℤ)) *
            ∑ x, if isGood x then ∑ S ∈ allDisj, (if N ≤
              S.card * P_R R then piW x S else 0) else 0) := by
        have hcard1 : (3 : ℝ) ^ (-(N : ℤ)) * ∑ _x : Fin N → ZMod 3, (1 : ℝ) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          exact inv_mul_cancel₀ (by positivity)
        calc (3 : ℝ) ^ (-(N : ℤ)) * ∑ x,
          (if isGood x then ∑ S ∈ allDisj, piW x S * (S.card : ℝ) else 0)
            ≤ (3 : ℝ) ^ (-(N : ℤ)) * ∑ x, (τ / 4 + (N : ℝ) *
                (if isGood x then ∑ S ∈ allDisj, (if N ≤
                  S.card * P_R R then piW x S else 0) else 0)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
              split_ifs with hx
              · exact hmarkov x hx
              · dsimp only [τ]; positivity
          _ = τ / 4 * ((3 : ℝ) ^ (-(N : ℤ)) * ∑ _x : Fin N → ZMod 3, (1 : ℝ)) +
              (N : ℝ) * ((3 : ℝ) ^ (-(N : ℤ)) *
                ∑ x, if isGood x then ∑ S ∈ allDisj, (if N ≤
                  S.card * P_R R then piW x S else 0) else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
          _ = _ := by rw [hcard1, mul_one]
      have h400R : (400 * (k : ℝ) ^ 2) ≤ (P_R R : ℝ) := by exact_mod_cast h400_le
      have hPR_pos : (0 : ℝ) < (P_R R : ℝ) := by exact_mod_cast P_R_pos R
      have h1 : (1 : ℝ) / (P_R R : ℝ) ≤ τ / (4 * (N : ℝ)) := by
        dsimp only [τ]; rw [div_div, div_le_div_iff₀ hPR_pos (by positivity)]
        nlinarith
      have h2 : τ / (4 * (N : ℝ)) ≤ (3 : ℝ) ^ (-(N : ℤ)) *
          ∑ x, if isGood x then ∑ S ∈ allDisj, (if N ≤
            S.card * P_R R then piW x S else 0) else 0 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hE_dim, havg]
      exact h1.trans h2
  }⟩

/-- Combined block averaging kernel. -/
theorem block_averaging_kernel {N Q R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
    (hN_def : N = Nat.sqrt n) (hQ_def : Q = 32 * n)
    (hN_ge : P_R R ≤ N)
    (φ : Fin N → ZMod 3 → (Fin R → ZMod Q)) :
    Nonempty (BlockKernel N Q R n φ) := by
  by_cases h : Real.log (N : ℝ) / 100 < 192 * (R : ℝ)
  · exact block_averaging_kernel_large_R hR hn hN_def hQ_def hN_ge h φ
  · exact block_averaging_kernel_small_R hR hn hN_def hQ_def hN_ge (not_lt.mp h) φ

end SmallR

end BinarySteps.Multiscale

namespace BinarySteps.Multiscale

open Finset BinarySteps BinarySteps.Averaging
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

/-! ## Prescribed-site positive averaging -/

section PrescribedSite

/-- Elementary Chernoff lower-tail bound for a sum of independent Bernoulli indicators:
`Pr[∑_{j ∈ J} X_j ≤ μ / 2] ≤ exp(-μ / 8)` whenever `μ ≤ ∑_{j ∈ J} p_j`. -/
lemma chernoff_bernoulli_lower {κ : Type*} [DecidableEq κ] (J : Finset κ)
    (p : κ → ℝ) (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    {μ : ℝ} (hμ : μ ≤ ∑ j ∈ J, p j) :
    ∑ S ∈ J.powerset, (if (S.card : ℝ) ≤ μ / 2 then
      (∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j)) else 0) ≤
    Real.exp (-μ / 8) := by
  have hexp_half : Real.exp (-(1 : ℝ) / 2) ≤ 5 / 8 := by
    have h1 : (1 : ℝ) + (1 / 2) + (1 / 2) ^ 2 / 2 ≤ Real.exp (1 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum ⊢; linarith
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by norm_num) h1).trans (by norm_num)
  have hmarkov : ∑ S ∈ J.powerset, (if (S.card : ℝ) ≤ μ / 2 then
      (∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j)) else 0) ≤
      Real.exp (μ / 4) * ∑ S ∈ J.powerset,
        Real.exp (-(1 : ℝ) / 2 * (S.card : ℝ)) * ((∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
    have hw : 0 ≤ (∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j)) :=
      mul_nonneg (Finset.prod_nonneg fun j hj => hp0 j (Finset.mem_powerset.mp hS hj))
        (Finset.prod_nonneg fun j hj => by linarith [hp1 j (Finset.mem_sdiff.mp hj).1])
    split_ifs with hle
    · rw [← mul_assoc, ← Real.exp_add]
      have h1 : 1 ≤ Real.exp (μ / 4 + -(1 : ℝ) / 2 * (S.card : ℝ)) :=
        Real.one_le_exp (by linarith)
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hw)
  have hmgf : ∑ S ∈ J.powerset,
      Real.exp (-(1 : ℝ) / 2 * (S.card : ℝ)) * ((∏ j ∈ S, p j) * (∏ j ∈ J \ S, (1 - p j))) =
      ∏ j ∈ J, ((1 - p j) + p j * Real.exp (-(1 : ℝ) / 2)) := by
    have hpa : ∏ j ∈ J, ((1 - p j) + p j * Real.exp (-(1 : ℝ) / 2)) =
        ∑ S ∈ J.powerset, (∏ j ∈ S, p j * Real.exp (-(1 : ℝ) / 2)) * ∏ j ∈ J \ S, (1 - p j) := by
      rw [Finset.prod_add]
      refine Finset.sum_bij (fun S _ => J \ S)
        (fun S _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
        (fun S₁ h₁ S₂ h₂ heq => by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₁), heq,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₂)])
        (fun T hT => ⟨J \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
        (fun S hS => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS), mul_comm])
    rw [hpa]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
    rw [show (S.card : ℝ) * (-(1 : ℝ) / 2) = -(1 : ℝ) / 2 * (S.card : ℝ) by ring]; ring
  refine hmarkov.trans ?_; rw [hmgf]
  have hprod : ∏ j ∈ J, ((1 - p j) + p j * Real.exp (-(1 : ℝ) / 2)) ≤
      ∏ j ∈ J, Real.exp (-(3 : ℝ) / 8 * p j) := by
    have haux : ∀ s : Finset κ, (∀ j ∈ s, 0 ≤ p j) → (∀ j ∈ s, p j ≤ 1) →
        ∏ j ∈ s, ((1 - p j) + p j * Real.exp (-(1 : ℝ) / 2)) ≤
        ∏ j ∈ s, Real.exp (-(3 : ℝ) / 8 * p j) := by
      intro s; induction s using Finset.induction with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro h0 h1
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 := h0 a (Finset.mem_insert_self a t)
        have ha1 := h1 a (Finset.mem_insert_self a t)
        have hexp : Real.exp (-(1 : ℝ) / 2) ≤ 5 / 8 := by
          have h1e := Real.exp_neg_one_lt_d9
          have hsq : (Real.exp (-(1 : ℝ) / 2)) ^ 2 = Real.exp (-1) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          nlinarith only [h1e, hsq, Real.exp_pos (-(1 : ℝ) / 2)]
        have hstep : (1 - p a) + p a * Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-(3 : ℝ) / 8 * p a) := by
          have hlin : (1 - p a) + p a * Real.exp (-(1 : ℝ) / 2) ≤ 1 - (3 : ℝ) / 8 * p a := by
            nlinarith only [ha0, hexp]
          exact hlin.trans (by linarith [Real.add_one_le_exp (-(3 : ℝ) / 8 * p a)])
        have hl0 : 0 ≤ (1 - p a) + p a * Real.exp (-(1 : ℝ) / 2) := by
          linarith [ha1, mul_nonneg ha0 (Real.exp_pos (-(1 : ℝ) / 2)).le]
        have ht0 : 0 ≤ ∏ j ∈ t, ((1 - p j) + p j * Real.exp (-(1 : ℝ) / 2)) :=
          Finset.prod_nonneg fun j hj => by
            linarith [h1 j (Finset.mem_insert_of_mem hj),
              mul_nonneg (h0 j (Finset.mem_insert_of_mem hj)) (Real.exp_pos (-(1 : ℝ) / 2)).le]
        exact mul_le_mul hstep
          (ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
            (fun j hj => h1 j (Finset.mem_insert_of_mem hj)))
          ht0 (Real.exp_pos _).le
    exact haux J hp0 hp1
  refine (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Round any unit complex number `z` (`‖z‖ =
  1`) to a `Q`-th root of unity within distance `2π/Q`. -/
lemma exists_round_root_of_unity {Q : ℕ} (hQ : 1 ≤ Q) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ZMod Q,
      ‖z - Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℝ) / (Q : ℝ)))‖ ≤
        2 * Real.pi / (Q : ℝ) := by
  have : NeZero Q := ⟨by omega⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg z]
  have hθ2 : θ ≤ 2 * Real.pi := by
    dsimp only [θ]; split_ifs with h
    · linarith [Complex.arg_le_pi z]
    · linarith
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnorm := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hnorm
    rw [← hnorm]; dsimp only [θ]; split_ifs
    · rfl
    · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let m : ℕ := Nat.floor ((Q : ℝ) * θ / (2 * Real.pi))
  let r : ZMod Q := (m : ZMod Q)
  refine ⟨r, ?_⟩
  have hangle : |θ - 2 * Real.pi * ((r.val : ℝ) / (Q : ℝ))| ≤ 2 * Real.pi / (Q : ℝ) ∨
      |θ - 2 * Real.pi * ((r.val : ℝ) / (Q : ℝ)) - 2 * Real.pi| ≤ 2 * Real.pi / (Q : ℝ) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    by_cases hm : m < Q
    · left
      have hr : r.val = m := by simp [r, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
      rw [hr]
      have h1 : (m : ℝ) ≤ (Q : ℝ) * θ / (2 * Real.pi) := Nat.floor_le (by positivity)
      have h2 : (Q : ℝ) * θ / (2 * Real.pi) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hl : 2 * Real.pi * ((m : ℝ) / (Q : ℝ)) ≤ θ := by
        rw [mul_div_assoc', div_le_iff₀ hQpos]; linarith [(le_div_iff₀ hpi).mp h1]
      have hu : θ < 2 * Real.pi * ((m : ℝ) / (Q : ℝ)) + 2 * Real.pi / (Q : ℝ) := by
        rw [show 2 * Real.pi * ((m : ℝ) / (Q : ℝ)) + 2 * Real.pi / (Q : ℝ) =
          2 * Real.pi * (((m : ℝ) + 1) / (Q : ℝ)) by ring, mul_div_assoc', lt_div_iff₀ hQpos]
        have := (div_lt_iff₀ hpi).mp h2; linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · right
      have hm_eq : m = Q := by
        have h1 : (m : ℝ) ≤ (Q : ℝ) * θ / (2 * Real.pi) := Nat.floor_le (by positivity)
        have h2 : (Q : ℝ) * θ / (2 * Real.pi) ≤ (Q : ℝ) := by
          rw [div_le_iff₀ hpi]; nlinarith
        have hle : m ≤ Q := by exact_mod_cast (h1.trans h2)
        omega
      have hθ_eq : θ = 2 * Real.pi := by
        have h1 : (Q : ℝ) ≤ (Q : ℝ) * θ / (2 * Real.pi) := by
          have := Nat.floor_le (by positivity : 0 ≤ (Q : ℝ) * θ / (2 * Real.pi))
          have hge : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Q ≤ m)
          linarith
        have := (le_div_iff₀ hpi).mp h1
        have : 2 * Real.pi ≤ θ := by nlinarith
        linarith
      have hr : r.val = 0 := by simp [r, hm_eq]
      rw [hr, hθ_eq]
      simp only [CharP.cast_eq_zero, zero_div, mul_zero, sub_zero, sub_self, abs_zero, ge_iff_le]
      positivity
  have hchord : ∀ a b : ℝ,
      ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
    intro a b
    have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin ((a - b) / 2)| :=
      by
      have hre : (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1).re = Real.cos (a - b) - 1 := by
        rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, mul_one, sub_zero, add_zero]
      have him : (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1).im = Real.sin (a - b) := by
        rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, mul_one, add_zero, zero_add, sub_zero]
      have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
          (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
        have hcos : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
          have := Real.cos_two_mul ((a - b) / 2)
          rw [show 2 * ((a - b) / 2) = a - b by ring] at this
          linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
        have hsin2 : Real.sin (a - b) = 2 * Real.sin ((a - b) / 2) * Real.cos ((a - b) / 2) := by
          have := Real.sin_two_mul ((a - b) / 2)
          rwa [show 2 * ((a - b) / 2) = a - b by ring] at this
        rw [hcos, hsin2]
        nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
      nlinarith [norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1),
        abs_nonneg (Real.sin ((a - b) / 2))]
    rw [hsin]
    have hsb : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsb
    linarith
  rw [hz_eq, show 2 * Real.pi * Complex.I * ((r.val : ℝ) / (Q : ℝ)) =
    ((2 * Real.pi * ((r.val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rcases hangle with h1 | h2
  · exact (hchord θ _).trans h1
  · have := hchord (θ - 2 * Real.pi) (2 * Real.pi * ((r.val : ℝ) / (Q : ℝ)))
    have hper : Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hper] at this
    exact this.trans (by simpa [sub_right_comm] using h2)

/-- Helper: `levForm` telescoping bound for any 1-bounded functions. -/
lemma abs_levForm_sub_le_three {n : ℕ} {f g : (Fin n → ZMod 3) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) {η : ℝ}
    (h1 : ∀ h₁ h₂ : (Fin n → ZMod 3) → ℝ, (∀ x, |h₁ x| ≤ 1) → (∀ x, |h₂ x| ≤ 1) →
      |levForm (fun x => f x - g x) h₁ h₂| ≤ η) :
    |levForm f f f - levForm g g g| ≤ 3 * η := by
  have htel : levForm f f f - levForm g g g =
      levForm (fun x => f x - g x) f f +
      levForm (fun x => f x - g x) f g +
      levForm (fun x => f x - g x) g g := by
    have hs1 : levForm f f f - levForm g f f = levForm (fun x => f x - g x) f f := by
      unfold levForm; rw [← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun x _ => by ring
    have hs2 : levForm g f f - levForm g g f = levForm (fun x => f x - g x) f g := by
      rw [levForm_second g f f, levForm_second g g f]
      unfold levForm; rw [← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun x _ => by ring
    have hs3 : levForm g g f - levForm g g g = levForm (fun x => f x - g x) g g := by
      rw [levForm_third g g f, levForm_third g g g]
      unfold levForm; rw [← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun x _ => by ring
    linarith
  rw [htel]
  calc _ ≤ |levForm (fun x => f x - g x) f f| +
          |levForm (fun x => f x - g x) f g| +
          |levForm (fun x => f x - g x) g g| :=
        (abs_add_le _ _).trans (by
          linarith [abs_add_le (levForm (fun x => f x - g x) f f) (levForm (fun x =>
            f x - g x) f g)])
    _ ≤ η + η + η := add_le_add (add_le_add (h1 f f hf hf) (h1 f g hf hg)) (h1 g g hg hg)
    _ = 3 * η := by ring

/-- Helper: `|levForm (f₁ - f₂) h₁ h₂| ≤ E|f₁ - f₂|` when `|h₁|, |h₂| ≤ 1`. -/
lemma abs_levForm_diff_le_L1 {n : ℕ} {d h₁ h₂ : (Fin n → ZMod 3) → ℝ}
    (hh1 : ∀ x, |h₁ x| ≤ 1) (hh2 : ∀ x, |h₂ x| ≤ 1) :
    |levForm d h₁ h₂| ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, |d x| := by
  unfold levForm
  calc |𝔼 x, d x * dualFn h₁ h₂ x|
      ≤ 𝔼 x, |d x * dualFn h₁ h₂ x| := Finset.abs_expect_le _ _
    _ ≤ 𝔼 x, |d x| := Finset.expect_le_expect fun x _ => by
        rw [abs_mul]; have := abs_dualFn_le hh1 hh2 x; nlinarith [abs_nonneg (d x)]
    _ = (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, |d x| := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_inv_mul]

end PrescribedSite
end BinarySteps.Multiscale

namespace BinarySteps.Increment

open Finset BinarySteps BinarySteps.Multiscale

set_option autoImplicit false

/-- Correlation at least `ε` with the binary-step progression law forces averaged energy at least
`ε ^ C₀` after multiplication by some product of one-site phases. -/
def PolyGlobalInverseHyp (C₀ : ℕ) : Prop :=
  ∀ n : ℕ, ∀ π : Equiv.Perm (Fin 3),
    π ∈ ({1, BinarySteps.cyc123, BinarySteps.cyc123⁻¹} :
      Set (Equiv.Perm (Fin 3))) →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∀ f g h : (Fin n → ZMod 3) → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
    ε ≤ ‖BinarySteps.levExp π f g h‖ →
    ∃ u : Fin n → ZMod 3 → ℂ, (∀ i s, ‖u i s‖ = 1) ∧
      ε ^ C₀ ≤ BinarySteps.Multiscale.decayEnergy f u

/-- Arithmetic conditions on the inverse exponent `C₀`, the degree constant `D` and the dimension
constant `H`. -/
structure Margins (C₀ D H : ℕ) : Prop where
  three_le : 3 ≤ C₀
  degree : 1 + 9 * C₀ ≤ D
  list : 644 ≤ D
  dimension : 50 * D + 200 ≤ H

/-- The constants for the inverse exponent `36864`. -/
theorem margins_explicit : Margins 36864 332000 (2 ^ 24) := by
  constructor <;> norm_num

/-- Energy at least `(2 ^ (-9 q)) ^ C₀` gives a component of degree at most `1 + 9 C₀ q` with
norm at least `2 ^ (-(1 + 9 C₀ q) / 2)`. -/
theorem degProj_ge_of_decayEnergy {n : ℕ} (C₀ q : ℕ)
    {f : (Fin n → ZMod 3) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {u : Fin n → ZMod 3 → ℂ} (hu : ∀ i s, ‖u i s‖ = 1)
    (hE : ((2 : ℝ) ^ (-(9 * (q : ℤ)))) ^ C₀ ≤ decayEnergy f u) {d : ℕ}
    (hd : d = 1 + 9 * C₀ * q) :
    (2 : ℝ) ^ (-(d : ℝ) / 2) ≤ pNorm (degProj (α := fun _ : Fin n => ZMod 3) u d f) := by
  have hunit := isUnitProd_of_phase hu
  have hlow : (2 : ℝ) ^ (-(d : ℤ) + 1) ≤ decayEnergy f u := by
    refine le_trans (le_of_eq ?_) hE
    rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul]
    congr 1; rw [hd]; push_cast; ring
  have hup : decayEnergy f u ≤
      pNormSq (degProj (α := fun _ : Fin n => ZMod 3) u d f) + (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [decayEnergy_eq_sum_projAt f hu, pNormSq_degProj hunit]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤ d)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun S _ => ?_
      have hle : (2 : ℝ) ^ (-(S.card : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast, inv_le_one_iff₀]; right; exact one_le_pow₀ (by norm_num)
      nlinarith [pNormSq_nonneg (projAt u S f)]
    · calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ d),
            (2 : ℝ) ^ (-(S.card : ℤ)) * pNormSq (projAt u S f)
          ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ d),
              (2 : ℝ) ^ (-(d : ℤ)) * pNormSq (projAt u S f) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hlt : d < S.card := not_le.mp (Finset.mem_filter.mp hS).2
            refine mul_le_mul_of_nonneg_right ?_ (pNormSq_nonneg _)
            exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = (2 : ℝ) ^ (-(d : ℤ)) *
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ d),
                pNormSq (projAt u S f) := by rw [← Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ (-(d : ℤ)) * pNormSq f := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [pNormSq_eq_sum_projAt hunit]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => pNormSq_nonneg _
        _ ≤ (2 : ℝ) ^ (-(d : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (pNormSq_le_one_of_norm_le_one hf) (by positivity)
        _ = (2 : ℝ) ^ (-(d : ℤ)) := mul_one _
  have hsq : (2 : ℝ) ^ (-(d : ℤ)) ≤ pNormSq (degProj (α := fun _ : Fin n => ZMod 3) u d f) := by
    have htwo : (2 : ℝ) ^ (-(d : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    linarith
  have hrpow : ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]
    congr 1; push_cast; ring
  rw [← pNorm_sq, ← hrpow] at hsq
  exact le_of_sq_le_sq hsq (pNorm_nonneg _)

/-! ### Numerical estimates -/

/-- The covering list has at most `2 ^ (d + 5)` members, and the block polynomial at this list
length is at most `2 ^ (644 + 22 d)`. -/
theorem P_R_list_le (d : ℕ) : P_R (2 ^ (d + 5)) ≤ 2 ^ (644 + 22 * d) := by
  rw [P_R_eq]
  have h1 : 1 + 2 ^ (d + 5) ≤ 2 ^ (d + 6) := by
    have : 1 ≤ 2 ^ (d + 5) := Nat.one_le_two_pow
    calc 1 + 2 ^ (d + 5) ≤ 2 ^ (d + 5) + 2 ^ (d + 5) := Nat.add_le_add_right this _
      _ = 2 ^ (d + 6) := by ring
  calc 2 ^ 512 * (1 + 2 ^ (d + 5)) ^ 22 ≤ 2 ^ 512 * (2 ^ (d + 6)) ^ 22 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 22)
    _ = 2 ^ (644 + 22 * d) := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- The comparison of the noise rate `2 ^ (-2 d)` with the covering radius `1024 d`. -/
theorem linear_lt_two_pow {d : ℕ} (hd : 20 ≤ d) : 4 + 4098 * d < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- Consequences of the margins at stage `q`, for `d = 1 + 9 C₀ q`. -/
theorem Margins.stage {C₀ D H : ℕ} (hM : Margins C₀ D H) {q d : ℕ} (hq : 1 ≤ q)
    (hd : d = 1 + 9 * C₀ * q) :
    20 ≤ d ∧ d ≤ D * q ∧ 644 ≤ D * q ∧ 50 * (D * q) + 200 * q ≤ H * q := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  have e1 : (1 + 9 * C₀) * q ≤ D * q := Nat.mul_le_mul_right q h2
  have e2 : 644 * q ≤ D * q := Nat.mul_le_mul_right q h3
  have e3 : (50 * D + 200) * q ≤ H * q := Nat.mul_le_mul_right q h4
  have e4 : 3 * q ≤ C₀ * q := Nat.mul_le_mul_right q h1
  have e5 : 9 * C₀ * q = 9 * (C₀ * q) := Nat.mul_assoc ..
  exact ⟨by omega, by linarith only [hd, e1, hq], by omega, by linarith only [e3]⟩

/-- The size estimates of the truncation step.  Here `N = ⌊√n⌋`, `b = ⌊|I| / N⌋`, and `μ` is the
lower bound for the mean number of activated blocks with a large copy. -/
theorem Margins.sizes {C₀ D H : ℕ} (hM : Margins C₀ D H) {n q d c : ℕ} (hq : 1 ≤ q)
    (hd : d = 1 + 9 * C₀ * q)
    (hc : (n : ℝ) * (2 : ℝ) ^ (-((q : ℤ) + 2)) ≤ (c : ℝ))
    (hn : (2 : ℝ) ^ (H * q) ≤ (n : ℝ)) :
    16 ≤ n ∧ P_R (2 ^ (d + 5)) ≤ Nat.sqrt n ∧ Nat.sqrt n ≤ c ∧
    160 * (q : ℝ) ≤ ((c / Nat.sqrt n : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (d : ℤ))) /
      (P_R (2 ^ (d + 5)) : ℝ) ∧
    (n : ℝ) * (2 : ℝ) ^ (-((H * q : ℕ) : ℤ)) ≤
      ((c / Nat.sqrt n : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (d : ℤ))) / (P_R (2 ^ (d + 5)) : ℝ) / 2 *
        ((Nat.sqrt n : ℝ) / (P_R (2 ^ (d + 5)) : ℝ)) := by
  obtain ⟨hd20, hdD, hD, hH⟩ := hM.stage hq hd
  set P : ℕ := P_R (2 ^ (d + 5)) with hPdef
  set N : ℕ := Nat.sqrt n with hNdef
  obtain ⟨p, hp⟩ : ∃ p, p = 644 + 22 * d := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 25 * (D * q) + 100 * q := ⟨_, rfl⟩
  have hP : P ≤ 2 ^ p := hp ▸ P_R_list_le d
  have hP0 : 0 < P := P_R_pos _
  have hnN : 2 ^ (H * q) ≤ n := by exact_mod_cast hn
  -- `2 ^ h ≤ √n`
  have hhn : 2 ^ h * 2 ^ h ≤ n := by
    rw [← pow_add]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hnN
  have hN : 2 ^ h ≤ N := Nat.le_sqrt.mpr hhn
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNN : N * N ≤ n := Nat.sqrt_le n
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos hN0 hN0) hNN
  have hcN : n ≤ c * 2 ^ (q + 2) := by
    rw [zpow_neg, show ((q : ℤ) + 2) = ((q + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hc
    exact_mod_cast hc
  have hq3 : 2 ^ (q + 3) ≤ N := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN
  have h2N : 2 * N ≤ c := by
    have h1 : 2 ^ (q + 3) * N ≤ c * 2 ^ (q + 2) := (Nat.mul_le_mul_right N hq3).trans
      (hNN.trans hcN)
    have h2 : (2 * N) * 2 ^ (q + 2) ≤ c * 2 ^ (q + 2) := by
      calc (2 * N) * 2 ^ (q + 2) = 2 ^ (q + 3) * N := by ring
        _ ≤ _ := h1
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  -- `n ≤ b N 2 ^ (q + 3)`
  set b : ℕ := c / N with hb
  have hbN : n ≤ b * N * 2 ^ (q + 3) := by
    have h1 : c < b * N + N := by
      have := Nat.div_add_mod c N; have h3 := Nat.mod_lt c hN0
      rw [Nat.mul_comm N, ← hb] at this; omega
    have h2 : c ≤ 2 * (b * N) := by omega
    calc n ≤ c * 2 ^ (q + 2) := hcN
      _ ≤ 2 * (b * N) * 2 ^ (q + 2) := Nat.mul_le_mul_right _ h2
      _ = b * N * 2 ^ (q + 3) := by ring
  have hbNn : N ≤ b * 2 ^ (q + 3) := by
    have : N * N ≤ (b * 2 ^ (q + 3)) * N := by
      calc N * N ≤ n := hNN
        _ ≤ b * N * 2 ^ (q + 3) := hbN
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hN0
  have hz2d : (2 : ℝ) ^ (-(2 * (d : ℤ))) = ((2 : ℝ) ^ (2 * d))⁻¹ := by
    rw [zpow_neg, show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hzH : (2 : ℝ) ^ (-((H * q : ℕ) : ℤ)) = ((2 : ℝ) ^ (H * q))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨?_, ?_, by omega, ?_, ?_⟩
  · refine le_trans ?_ hnN
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (H * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact hP.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN)
  · rw [hz2d, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    have h160 : 160 * q ≤ 2 ^ (8 + q) := by
      have := (Nat.lt_two_pow_self (n := q)).le
      rw [pow_add]; omega
    have key : 160 * q * (2 ^ (2 * d) * P) * 2 ^ (q + 3) ≤ b * 2 ^ (q + 3) := by
      calc 160 * q * (2 ^ (2 * d) * P) * 2 ^ (q + 3)
          ≤ 2 ^ (8 + q) * (2 ^ (2 * d) * 2 ^ p) * 2 ^ (q + 3) := by gcongr
        _ = 2 ^ (8 + q + (2 * d + p) + (q + 3)) := by rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N := hN
        _ ≤ _ := hbNn
    exact_mod_cast Nat.le_of_mul_le_mul_right key (by positivity)
  · have key : n * (2 ^ (2 * d) * P * 2 * P) ≤ b * N * 2 ^ (H * q) := by
      calc n * (2 ^ (2 * d) * P * 2 * P)
          ≤ (b * N * 2 ^ (q + 3)) * (2 ^ (2 * d) * 2 ^ p * 2 * 2 ^ p) := by gcongr
        _ = b * N * 2 ^ ((q + 3) + (2 * d + p + 1 + p)) := by
            rw [pow_add 2 (q + 3), pow_add 2 (2 * d + p + 1), pow_add 2 (2 * d + p),
              pow_add 2 (2 * d)]
            ring
        _ ≤ b * N * 2 ^ (H * q) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have keyR : (n : ℝ) * ((2 : ℝ) ^ (2 * d) * P * 2 * P) ≤ b * N * (2 : ℝ) ^ (H * q) := by
      exact_mod_cast key
    rw [hz2d, hzH, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq_of_le (by ring) keyR

/-- The truncation loss is at most the accuracy. -/
theorem exp_loss_le {q : ℕ} {μ : ℝ} (hμ : 160 * (q : ℝ) ≤ μ) :
    Real.exp (-μ / 8) ≤ (2 : ℝ) ^ (-(9 * (q : ℤ))) := by
  rw [show (2 : ℝ) ^ (-(9 * (q : ℤ))) = Real.exp (-(9 * (q : ℝ) * Real.log 2)) by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring]
  apply Real.exp_le_exp.mpr
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

end BinarySteps.Increment

namespace BinarySteps.Increment

open Finset BinarySteps BinarySteps.Averaging BinarySteps.Multiscale

set_option autoImplicit false

/-- A nonnegative operator with row and column sums at most one which changes only the sites in
`I`.  Each row is dominated by a subprobability mixture of averages over full copies supported in
`I` of dimension at least `m`, with coefficients depending only on the letters on `I`.  For the
input `g` the mean loss is at most `2 ε` and the progression form changes by at most `6 ε`. -/
structure AveragingOp {n : ℕ} (I : Finset (Fin n)) (m ε : ℝ)
    (g : (Fin n → ZMod 3) → ℝ) where
  B : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ
  nonneg : ∀ x y, 0 ≤ B x y
  rowSum_le_one : ∀ x, ∑ y, B x y ≤ 1
  colSum_le_one : ∀ y, ∑ x, B x y ≤ 1
  local_eq_off : ∀ x y, 0 < B x y → ∀ i ∉ I, y i = x i
  local_dep : ∀ x₁ x₂ y₁ y₂,
    (∀ i ∈ I, x₁ i = x₂ i) →
    (∀ i ∈ I, y₁ i = y₂ i) →
    (∀ i ∉ I, y₁ i = x₁ i) →
    (∀ i ∉ I, y₂ i = x₂ i) →
    B x₁ y₁ = B x₂ y₂
  domDirs : (I → ZMod 3) → Finset (Finset (Finset (Fin n)))
  domDirW : (I → ZMod 3) → Finset (Finset (Fin n)) → ℝ
  domDirW_nonneg : ∀ z D, 0 ≤ domDirW z D
  domDirW_sum_le : ∀ z, ∑ D ∈ domDirs z, domDirW z D ≤ 1
  domDir_ok : ∀ z D, D ∈ domDirs z →
    (∀ e ∈ D, e.Nonempty ∧ e ⊆ I) ∧
    (D : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    m ≤ (D.card : ℝ)
  dom_row_dir : ∀ x y,
    let z : I → ZMod 3 := fun i => x i.1
    B x y ≤ ∑ D ∈ domDirs z,
      domDirW z D * (@dite ℝ ((∀ e ∈ D, e.Nonempty) ∧
        (D : Set (Finset (Fin n))).PairwiseDisjoint id)
        (Classical.propDecidable _) (fun h => (Copy.mk x D h.1 h.2).pointMass y) (fun _ => 0))
  lev_err :
    let Bg : (Fin n → ZMod 3) → ℝ := fun x => ∑ y, B x y * g y
    |levForm Bg Bg Bg - levForm g g g| ≤ 6 * ε
  mean_err :
    let Bg : (Fin n → ZMod 3) → ℝ := fun x => ∑ y, B x y * g y
    0 ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Bg x) ∧
    (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Bg x) ≤ 2 * ε
/-- The kernel `K` is nonnegative with row sums at most one.  Its row at each word is dominated by a
subprobability mixture of uniform averages over copies supported in `S` containing that word, with
coefficients depending only on the letters on `S`. -/
def MixtureDominated {n : ℕ} (S : Finset (Fin n))
    (K : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y ≤ 1) ∧
  ∃ (domDirs : (S → ZMod 3) → Finset (Finset (Finset (Fin n))))
    (domW : (S → ZMod 3) → Finset (Finset (Fin n)) → ℝ),
    (∀ z D, 0 ≤ domW z D) ∧
    (∀ z, ∑ D ∈ domDirs z, domW z D ≤ 1) ∧
    (∀ z D, D ∈ domDirs z → (∀ e ∈ D, e.Nonempty ∧ e ⊆ S) ∧
      (D : Set (Finset (Fin n))).PairwiseDisjoint id) ∧
    (∀ x y, K x y ≤ ∑ D ∈ domDirs (fun i => x i.1),
      domW (fun i => x i.1) D *
        @dite ℝ ((∀ e ∈ D, e.Nonempty) ∧ (D : Set (Finset (Fin n))).PairwiseDisjoint id)
          (Classical.propDecidable _) (fun h => (Copy.mk x D h.1 h.2).pointMass y) (fun _ => 0))

/-- The identity kernel is dominated by averages over single points. -/
theorem mixtureDominated_id {n : ℕ} :
    MixtureDominated (∅ : Finset (Fin n)) (fun x y => if x = y then 1 else 0) := by
  refine ⟨fun x y => by dsimp only; split_ifs <;> norm_num, fun x => by simp,
    fun _ => {∅}, fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp, fun _ D hD => ?_,
    fun x y => ?_⟩
  · rw [Finset.mem_singleton.mp hD]
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  · dsimp only [Copy.pointMass, Copy.contains, Copy.eval, Copy.dim]
    by_cases hxy : x = y
    · subst hxy; simp [eq_comm]
    · simp [hxy]

/-- Composition of an averaging operator on `I` with a kernel dominated on the disjoint set `S`.  If
every copy of dimension at least `m` has average of `f` at most `M`, so has the output. -/
theorem MixtureDominated.comp {n : ℕ} {S I : Finset (Fin n)} (hdisj : Disjoint S I)
    {K : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ} (hK : MixtureDominated S K)
    {m ε : ℝ} {g : (Fin n → ZMod 3) → ℝ} (B : AveragingOp I m ε g)
    {f : (Fin n → ZMod 3) → ℝ} (hf0 : ∀ y, 0 ≤ f y) {M : ℝ} (hM0 : 0 ≤ M)
    (hcopy_bd : ∀ C : Copy n, m ≤ (C.dim : ℝ) → C.avg f ≤ M) :
    let BK : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ := fun x y => ∑ z, B.B x z * K z y
    MixtureDominated (S ∪ I) BK ∧ ∀ x, ∑ y, BK x y * f y ≤ M := by
  classical
  intro BK
  obtain ⟨hK_nn, hK_row, domDirs₁, domW₁, hW1_nn, hW1_sum, hD1_ok, hdom1⟩ := hK
  have hBK_nn : ∀ x y, 0 ≤ BK x y := fun x y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (B.nonneg x z) (hK_nn z y)
  have hBK_row : ∀ x, ∑ y, BK x y ≤ 1 := fun x => by
    dsimp only [BK]; rw [Finset.sum_comm]
    calc ∑ z, ∑ y, B.B x z * K z y
        = ∑ z, B.B x z * ∑ y, K z y := Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ z, B.B x z * 1 := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hK_row z) (B.nonneg x z)
      _ = ∑ z, B.B x z := by simp
      _ ≤ 1 := B.rowSum_le_one x
  -- Key product domination for `BK x y`
  let domDirs' : (↥(S ∪ I) → ZMod 3) → Finset (Finset (Finset (Fin n))) := fun w =>
    let wS : S → ZMod 3 := fun i => w ⟨i.1, Finset.mem_union_left _ i.2⟩
    let wI : I → ZMod 3 := fun i => w ⟨i.1, Finset.mem_union_right _ i.2⟩
    ((domDirs₁ wS) ×ˢ (B.domDirs wI)).image fun p => p.1 ∪ p.2
  let domW' : (↥(S ∪ I) → ZMod 3) → Finset (Finset (Fin n)) → ℝ := fun w D =>
    let wS : S → ZMod 3 := fun i => w ⟨i.1, Finset.mem_union_left _ i.2⟩
    let wI : I → ZMod 3 := fun i => w ⟨i.1, Finset.mem_union_right _ i.2⟩
    ∑ p ∈ ((domDirs₁ wS) ×ˢ (B.domDirs wI)).filter (fun p => p.1 ∪ p.2 = D),
      domW₁ wS p.1 * B.domDirW wI p.2
  have hW'_nn : ∀ w D, 0 ≤ domW' w D := fun w D =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hW1_nn _ p.1) (B.domDirW_nonneg _ p.2)
  have hW'_sum : ∀ w, ∑ D ∈ domDirs' w, domW' w D ≤ 1 := fun w => by
    let wS : S → ZMod 3 := fun i => w ⟨i.1, Finset.mem_union_left _ i.2⟩
    let wI : I → ZMod 3 := fun i => w ⟨i.1, Finset.mem_union_right _ i.2⟩
    dsimp only [domDirs', domW']
    rw [← Finset.sum_biUnion]
    · have hEq : ((domDirs₁ wS ×ˢ B.domDirs wI).image fun p => p.1 ∪ p.2).biUnion
          (fun D => (domDirs₁ wS ×ˢ B.domDirs wI).filter fun p => p.1 ∪ p.2 = D) =
          domDirs₁ wS ×ˢ B.domDirs wI := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨p.1 ∪ p.2, ⟨p, hp, rfl⟩, hp, rfl⟩⟩
      rw [hEq, Finset.sum_product]
      calc ∑ D₁ ∈ domDirs₁ wS, ∑ D₂ ∈ B.domDirs wI, domW₁ wS D₁ * B.domDirW wI D₂
          = (∑ D₁ ∈ domDirs₁ wS, domW₁ wS D₁) * (∑ D₂ ∈ B.domDirs wI, B.domDirW wI D₂) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ 1 * 1 := mul_le_mul (hW1_sum wS) (B.domDirW_sum_le wI)
            (Finset.sum_nonneg fun _ _ => B.domDirW_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    · intro D₁ _ D₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hD'_ok : ∀ w D, D ∈ domDirs' w →
      (∀ e ∈ D, e.Nonempty ∧ e ⊆ S ∪ I) ∧ (D : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro w D hD
    obtain ⟨⟨D₁, D₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    obtain ⟨h1e, h1d⟩ := hD1_ok _ D₁ h1
    obtain ⟨h2e, h2d, _⟩ := B.domDir_ok _ D₂ h2
    refine ⟨fun e he => (Finset.mem_union.mp he).elim
      (fun hm => ⟨(h1e e hm).1, (h1e e hm).2.trans Finset.subset_union_left⟩)
      (fun hm => ⟨(h2e e hm).1, (h2e e hm).2.trans Finset.subset_union_right⟩), ?_⟩
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_coe, Finset.mem_union] at he₁ he₂
    rcases he₁ with ha | ha <;> rcases he₂ with hb | hb
    · exact h1d ha hb hne
    · exact hdisj.mono (h1e e₁ ha).2 (h2e e₂ hb).2
    · exact (hdisj.mono (h1e e₂ hb).2 (h2e e₁ ha).2).symm
    · exact h2d ha hb hne
  have hBK_dom : ∀ x y, BK x y ≤ ∑ D ∈ domDirs' (fun i => x i.1),
      domW' (fun i => x i.1) D *
        if h : (∀ e ∈ D, e.Nonempty) ∧ (D : Set (Finset (Fin n))).PairwiseDisjoint id then
          (Copy.mk x D h.1 h.2).pointMass y else 0 := by
    intro x y
    let xS : S → ZMod 3 := fun i => x i.1
    let xI : I → ZMod 3 := fun i => x i.1
    have hstep1 : BK x y ≤ ∑ D₂ ∈ B.domDirs xI, ∑ D₁ ∈ domDirs₁ xS,
        (domW₁ xS D₁ * B.domDirW xI D₂) *
          (if h : (∀ e ∈ D₁ ∪ D₂, e.Nonempty) ∧
            (↑(D₁ ∪ D₂) : Set (Finset (Fin n))).PairwiseDisjoint id then
            (Copy.mk x (D₁ ∪ D₂) h.1 h.2).pointMass y else 0) := by
      dsimp only [BK]
      calc ∑ z, B.B x z * K z y
          ≤ ∑ z, (∑ D₂ ∈ B.domDirs xI, B.domDirW xI D₂ *
              if h2 : (∀ e ∈ D₂, e.Nonempty) ∧ (D₂ : Set (Finset (Fin n))).PairwiseDisjoint id then
                (Copy.mk x D₂ h2.1 h2.2).pointMass z else 0) * K z y :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
              (by simpa [xI] using B.dom_row_dir x z) (hK_nn z y)
        _ = ∑ D₂ ∈ B.domDirs xI, B.domDirW xI D₂ * ∑ z,
              (if h2 : (∀ e ∈ D₂, e.Nonempty) ∧ (D₂ : Set (Finset (Fin n))).PairwiseDisjoint id then
                (Copy.mk x D₂ h2.1 h2.2).pointMass z else 0) * K z y := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun D₂ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ ∑ D₂ ∈ B.domDirs xI, B.domDirW xI D₂ * ∑ D₁ ∈ domDirs₁ xS, domW₁ xS D₁ *
              (if h : (∀ e ∈ D₁ ∪ D₂, e.Nonempty) ∧
                (↑(D₁ ∪ D₂) : Set (Finset (Fin n))).PairwiseDisjoint id then
                (Copy.mk x (D₁ ∪ D₂) h.1 h.2).pointMass y else 0) := by
            refine Finset.sum_le_sum fun D₂ hD₂ =>
              mul_le_mul_of_nonneg_left ?_ (B.domDirW_nonneg _ D₂)
            obtain ⟨h2e, h2d, _⟩ := B.domDir_ok xI D₂ hD₂
            have h2ok : (∀ e ∈ D₂, e.Nonempty) ∧ (D₂ : Set (Finset (Fin n))).PairwiseDisjoint id :=
              ⟨fun e he => (h2e e he).1, h2d⟩
            let C₂ : Copy n := Copy.mk x D₂ h2ok.1 h2ok.2
            have hC₂_supp : C₂.supportedIn I := fun e he => (h2e e he).2
            have hz_eq : ∀ z, C₂.pointMass z * K z y ≤ C₂.pointMass z *
                ∑ D₁ ∈ domDirs₁ xS, domW₁ xS D₁ *
                  if h1 : (∀ e ∈ D₁, e.Nonempty) ∧
                    (D₁ : Set (Finset (Fin n))).PairwiseDisjoint id then
                    (Copy.mk z D₁ h1.1 h1.2).pointMass y else 0 := by
              intro z
              by_cases hc : C₂.contains z
              · obtain ⟨t, rfl⟩ := hc
                have hzS : (fun i : S => C₂.eval t i.1) = xS := funext fun ⟨i, hi⟩ =>
                  Copy.eval_eq_off hC₂_supp t (Finset.disjoint_left.mp hdisj hi)
                have hdomz := hdom1 (C₂.eval t) y
                rw [hzS] at hdomz
                exact mul_le_mul_of_nonneg_left (by simpa [xS] using hdomz) (C₂.pointMass_nonneg _)
              · simp [Copy.pointMass, hc]
            calc ∑ z, (if h2 : (∀ e ∈ D₂, e.Nonempty) ∧
              (D₂ : Set (Finset (Fin n))).PairwiseDisjoint id then
                    (Copy.mk x D₂ h2.1 h2.2).pointMass z else 0) * K z y
                = ∑ z, C₂.pointMass z * K z y := Finset.sum_congr rfl fun z _ => by
                    rw [dite_eq_left h2ok]
              _ ≤ ∑ z, C₂.pointMass z * ∑ D₁ ∈ domDirs₁ xS, domW₁ xS D₁ *
                    if h1 : (∀ e ∈ D₁, e.Nonempty) ∧
                      (D₁ : Set (Finset (Fin n))).PairwiseDisjoint id then
                      (Copy.mk z D₁ h1.1 h1.2).pointMass y else 0 :=
                  Finset.sum_le_sum fun z _ => hz_eq z
              _ = ∑ D₁ ∈ domDirs₁ xS, domW₁ xS D₁ *
                    ∑ z, C₂.pointMass z *
                      (if h1 : (∀ e ∈ D₁, e.Nonempty) ∧
                        (D₁ : Set (Finset (Fin n))).PairwiseDisjoint id then
                        (Copy.mk z D₁ h1.1 h1.2).pointMass y else 0) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun D₁ _ =>
                    Finset.sum_congr rfl fun z _ => by ring
              _ = ∑ D₁ ∈ domDirs₁ xS, domW₁ xS D₁ *
                    (if h : (∀ e ∈ D₁ ∪ D₂, e.Nonempty) ∧
                      (↑(D₁ ∪ D₂) : Set (Finset (Fin n))).PairwiseDisjoint id then
                      (Copy.mk x (D₁ ∪ D₂) h.1 h.2).pointMass y else 0) := by
                  refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
                  obtain ⟨h1e, h1d⟩ := hD1_ok xS D₁ hD₁
                  have h1ok : (∀ e ∈ D₁, e.Nonempty) ∧
                    (D₁ : Set (Finset (Fin n))).PairwiseDisjoint id :=
                    ⟨fun e he => (h1e e he).1, h1d⟩
                  have hdisj12 : ∀ e₁ ∈ D₁, ∀ e₂ ∈ D₂, Disjoint e₁ e₂ :=
                    fun e₁ he₁ e₂ he₂ => hdisj.mono (h1e e₁ he₁).2 (h2e e₂ he₂).2
                  have hUok : (∀ e ∈ D₁ ∪ D₂, e.Nonempty) ∧
                      (↑(D₁ ∪ D₂) : Set (Finset (Fin n))).PairwiseDisjoint id :=
                    hD'_ok (fun i => x i.1) (D₁ ∪ D₂)
                      (Finset.mem_image.mpr ⟨(D₁, D₂), Finset.mem_product.mpr ⟨hD₁, hD₂⟩, rfl⟩) |>
                      fun ⟨a, b⟩ => ⟨fun e he => (a e he).1, b⟩
                  let C₁ : Copy n := Copy.mk x D₁ h1ok.1 h1ok.2
                  have hC₁_supp : C₁.supportedIn S := fun e he => (h1e e he).2
                  rw [show ((D₁ ∪ D₂) : Finset (Finset (Fin n))) = D₁ ∪ D₂ from rfl]
                  simp only [dite_eq_left h1ok, dite_eq_left hUok]
                  refine congrArg (domW₁ xS D₁ * ·) ?_
                  exact Copy.pointMass_disjUnion hdisj hC₁_supp hC₂_supp x rfl rfl y
        _ = _ := Finset.sum_congr rfl fun D₂ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D₁ _ => by ring
    refine hstep1.trans (le_of_eq ?_)
    rw [Finset.sum_comm, ← Finset.sum_product']
    dsimp only [domDirs', domW']
    have hregroup : ∑ D ∈ (domDirs₁ xS ×ˢ B.domDirs xI).image (fun p => p.1 ∪ p.2),
        (∑ p ∈ (domDirs₁ xS ×ˢ B.domDirs xI).filter (fun p => p.1 ∪ p.2 = D),
          domW₁ xS p.1 * B.domDirW xI p.2) *
          (if h : (∀ e ∈ D, e.Nonempty) ∧ (D : Set (Finset (Fin n))).PairwiseDisjoint id then
            (Copy.mk x D h.1 h.2).pointMass y else 0) =
        ∑ D ∈ (domDirs₁ xS ×ˢ B.domDirs xI).image (fun p => p.1 ∪ p.2),
          ∑ p ∈ (domDirs₁ xS ×ˢ B.domDirs xI).filter (fun p => p.1 ∪ p.2 = D),
            (domW₁ xS p.1 * B.domDirW xI p.2) *
              (if h : (∀ e ∈ p.1 ∪ p.2, e.Nonempty) ∧
                (↑(p.1 ∪ p.2) : Set (Finset (Fin n))).PairwiseDisjoint id then
                (Copy.mk x (p.1 ∪ p.2) h.1 h.2).pointMass y else 0) :=
      Finset.sum_congr rfl fun D _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp => by
          simp [(Finset.mem_filter.mp hp).2]
    rw [hregroup, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; constructor
      · intro hp
        exact Finset.mem_biUnion.mpr ⟨p.1 ∪ p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      · intro hp
        obtain ⟨D, _, hpf⟩ := Finset.mem_biUnion.mp hp
        exact (Finset.mem_filter.mp hpf).1
    · intro D₁ _ D₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Pointwise upper bound on `BK f x`
  have hBK_bd : ∀ x, ∑ y, BK x y * f y ≤ M := fun x => by
    let w : ↥(S ∪ I) → ZMod 3 := fun i => x i.1
    calc ∑ y, BK x y * f y
        ≤ ∑ y, (∑ D ∈ domDirs' w, domW' w D *
            if h : (∀ e ∈ D, e.Nonempty) ∧ (D : Set (Finset (Fin n))).PairwiseDisjoint id then
              (Copy.mk x D h.1 h.2).pointMass y else 0) * f y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hBK_dom x y) (hf0 y)
      _ = ∑ D ∈ domDirs' w, domW' w D *
            ∑ y, (if h : (∀ e ∈ D, e.Nonempty) ∧ (D : Set (Finset (Fin n))).PairwiseDisjoint id then
              (Copy.mk x D h.1 h.2).pointMass y else 0) * f y := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ D ∈ domDirs' w, domW' w D * M := by
          refine Finset.sum_le_sum fun D hD => mul_le_mul_of_nonneg_left ?_ (hW'_nn w D)
          obtain ⟨⟨D₁, D₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hD
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
          obtain ⟨h2e, h2d, h2dim⟩ := B.domDir_ok _ D₂ h2
          obtain ⟨hUe, hUd⟩ := hD'_ok w (D₁ ∪ D₂) hD
          have hUok : (∀ e ∈ D₁ ∪ D₂, e.Nonempty) ∧
              (↑(D₁ ∪ D₂) : Set (Finset (Fin n))).PairwiseDisjoint id :=
            ⟨fun e he => (hUe e he).1, hUd⟩
          simp only [dite_eq_left hUok]
          rw [← (Copy.mk x (D₁ ∪ D₂) hUok.1 hUok.2).avg_eq_sum_pointMass]
          refine hcopy_bd _ ?_
          have hle_dim : D₂.card ≤ (D₁ ∪ D₂).card := Finset.card_le_card Finset.subset_union_right
          exact h2dim.trans (by exact_mod_cast hle_dim)
      _ = (∑ D ∈ domDirs' w, domW' w D) * M := (Finset.sum_mul ..).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hW'_sum w) hM0
      _ = M := one_mul M
  exact ⟨⟨hBK_nn, hBK_row, domDirs', domW', hW'_nn, hW'_sum, hD'_ok,
    fun x y => by convert hBK_dom x y⟩, hBK_bd⟩

end BinarySteps.Increment

namespace BinarySteps.Increment

open Finset BinarySteps BinarySteps.Averaging BinarySteps.Multiscale
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

private lemma prod_le_one_of_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi =>
        h1 i (Finset.mem_insert_of_mem hi))
    nlinarith only [ha0, ha1, hs0, hs1]

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hal := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsl :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi =>
        hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hal hsl hs0 (ha0.trans hal)

private lemma prod_sum_piFinset {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : ι → Finset α) (f : ι → α → ℝ) :
    ∏ i : ι, ∑ a ∈ s i, f i a = ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) := by
  have h1 : ∏ i : ι, ∑ a ∈ s i, f i a = ∏ i : ι, ∑ a : s i, f i a.1 :=
    Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort (s i) (f i)).symm
  rw [h1, Fintype.prod_sum]
  symm
  refine Finset.sum_bij (fun g hg i => ⟨g i, Fintype.mem_piFinset.mp hg i⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun g₁ _ g₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
    (fun h _ => ⟨fun i => (h i).1, Fintype.mem_piFinset.mpr fun i => (h i).2,
      funext fun i => Subtype.ext rfl⟩)
    (fun _ _ => rfl)

private abbrev P4BlkSpace {n : ℕ} (b N : ℕ) (fullSites : Finset (Fin n)) :
    (Fin b ⊕ {i : Fin n // i ∉ fullSites}) → Type
  | Sum.inl _ => Fin N → ZMod 3
  | Sum.inr _ => ZMod 3

private instance P4BlkSpace_fintype {n b N : ℕ} {fullSites : Finset (Fin n)} :
    ∀ p : Fin b ⊕ {i : Fin n // i ∉ fullSites}, Fintype (P4BlkSpace b N fullSites p)
  | Sum.inl _ => inferInstanceAs (Fintype (Fin N → ZMod 3))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod 3))

private instance P4BlkSpace_decEq {n b N : ℕ} {fullSites : Finset (Fin n)} :
    ∀ p : Fin b ⊕ {i : Fin n // i ∉ fullSites}, DecidableEq (P4BlkSpace b N fullSites p)
  | Sum.inl _ => inferInstanceAs (DecidableEq (Fin N → ZMod 3))
  | Sum.inr _ => inferInstanceAs (DecidableEq (ZMod 3))

private instance P4BlkSpace_nonempty {n b N : ℕ} {fullSites : Finset (Fin n)} :
    ∀ p : Fin b ⊕ {i : Fin n // i ∉ fullSites}, Nonempty (P4BlkSpace b N fullSites p)
  | Sum.inl _ => inferInstanceAs (Nonempty (Fin N → ZMod 3))
  | Sum.inr _ => inferInstanceAs (Nonempty (ZMod 3))

set_option maxHeartbeats 1600000 in
-- The proof is one long construction, as in the promoted version, which has the same limit.
/-- **Positive averaging on prescribed sites.**  Suppose that correlation at least `ε` forces a
component of degree at most `d` and norm at least `2 ^ (-d / 2)`.  Put `N = ⌊√n⌋`, `b = ⌊|I| / N⌋`
and `P = P_R (2 ^ (d + 5))`.  If `P ≤ N ≤ |I|`, and the mean `μ = b 2 ^ (-2 d) / P` satisfies
`exp (-μ / 8) ≤ ε` and `m ≤ (μ / 2) (N / P)`, then there is an averaging operator on `I` for `g`
with accuracy `ε` and copies of dimension at least `m`. -/
theorem prescribed_site_averaging {n d : ℕ} {I : Finset (Fin n)} {ε m : ℝ}
    (hd20 : 20 ≤ d) (hn16 : 16 ≤ n)
    (hbridge : ∀ w h₁ h₂ : (Fin n → ZMod 3) → ℂ, (∀ x, ‖w x‖ ≤ 1) → (∀ x, ‖h₁ x‖ ≤ 1) →
      (∀ x, ‖h₂ x‖ ≤ 1) →
      ε ≤ ‖BinarySteps.levExp (1 : Equiv.Perm (Fin 3)) w h₁ h₂‖ →
      ∃ v : Fin n → ZMod 3 → ℂ, (∀ i s, ‖v i s‖ = 1) ∧
        (2 : ℝ) ^ (-(d : ℝ) / 2) ≤ pNorm (degProj (α := fun _ : Fin n => ZMod 3) v d w))
    (hP : P_R (2 ^ (d + 5)) ≤ Nat.sqrt n) (hNI : Nat.sqrt n ≤ I.card)
    (hloss : Real.exp (-(((I.card / Nat.sqrt n : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (d : ℤ))) /
      (P_R (2 ^ (d + 5)) : ℝ)) / 8) ≤ ε)
    (hdim_ge : m ≤ ((I.card / Nat.sqrt n : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (d : ℤ))) /
      (P_R (2 ^ (d + 5)) : ℝ) / 2 * ((Nat.sqrt n : ℝ) / (P_R (2 ^ (d + 5)) : ℝ)))
    {g : (Fin n → ZMod 3) → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    Nonempty (AveragingOp I m ε g) := by
  classical
  set s_dist : ℕ := 1024 * d with hs_def
  set R : ℕ := 2 ^ (d + 5) with hR_def
  set lam : ℝ := (2 : ℝ) ^ (-(2 * (d : ℤ))) with hlam_def
  set N : ℕ := Nat.sqrt n with hN_def
  set Q : ℕ := 32 * n with hQ_def
  set b : ℕ := I.card / N with hb_def
  have hd_ge10 : 10 ≤ d := by omega
  have hn_pos : 1 ≤ n := by omega
  have hN_ge_half : Real.sqrt (n : ℝ) / 2 ≤ (N : ℝ) := by
    have hlt : (n : ℝ) < ((N : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
    have hsq2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by
        have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
        linarith)
    have h1 : Real.sqrt (n : ℝ) < (N : ℝ) + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr hlt
    linarith
  have hN_ge_PR : P_R R ≤ N := hP
  have hN_pos : 1 ≤ N := lt_of_lt_of_le (P_R_pos R) hN_ge_PR
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 / 2 := by
    dsimp only [lam]
    rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hb_pos : 1 ≤ b := Nat.div_pos hNI hN_pos
  -- Construct the block partition index type `ι := Fin b ⊕ {i : Fin n // i ∉ fullSites}`
  let eI := Fintype.equivFin I
  let blkSite : Fin b → Fin N → Fin n := fun j m => (eI.symm ⟨j.1 * N + m.1, by
    rw [Fintype.card_coe]
    calc j.1 * N + m.1 < j.1 * N + N := by omega
      _ = (j.1 + 1) * N := by ring
      _ ≤ b * N := Nat.mul_le_mul_right _ j.2
      _ ≤ I.card := Nat.div_mul_le_self I.card N⟩).1
  have hblk_mem_I : ∀ j m, blkSite j m ∈ I := fun j m => (eI.symm _).2
  have hblk_inj : ∀ j₁ j₂ m₁ m₂, blkSite j₁ m₁ = blkSite j₂ m₂ → j₁ = j₂ ∧ m₁ = m₂ := by
    intro j₁ j₂ m₁ m₂ h
    have hsub := eI.symm.injective (Subtype.ext h)
    have hv := congrArg Fin.val hsub
    dsimp only at hv
    have hj : j₁.1 = j₂.1 := by
      have h1 := congrArg (· / N) hv
      have hd1 : (j₁.1 * N + m₁.1) / N = j₁.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt m₁.2,
          Nat.zero_add]
      have hd2 : (j₂.1 * N + m₂.1) / N = j₂.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt m₂.2,
          Nat.zero_add]
      rwa [hd1, hd2] at h1
    exact ⟨Fin.ext hj, Fin.ext (by rw [hj] at hv; exact Nat.add_left_cancel hv)⟩
  let fullSites : Finset (Fin n) := Finset.univ.biUnion fun j : Fin b =>
    Finset.univ.image (blkSite j)
  have hfull_sub_I : fullSites ⊆ I := fun i hi => by
    obtain ⟨j, _, hi'⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi'
    exact hblk_mem_I j m
  -- Build the finite product space `(p : BlkIdx) → α p` isomorphic to `Fin n → ZMod 3`
  let BlkIdx := Fin b ⊕ {i : Fin n // i ∉ fullSites}
  let BlkSpace : BlkIdx → Type := P4BlkSpace b N fullSites
  -- Equivalences between `Fin n → ZMod 3` and `(p : BlkIdx) → BlkSpace p`
  let pack : (Fin n → ZMod 3) ≃ ((p : BlkIdx) → BlkSpace p) :=
    { toFun := fun x p => match p with
        | Sum.inl j => fun m => x (blkSite j m)
        | Sum.inr i => x i.1
      invFun := fun y i =>
        if h : i ∈ fullSites then
          have hex : ∃ p : Fin b × Fin N, blkSite p.1 p.2 = i := by
            obtain ⟨j, _, hi'⟩ := Finset.mem_biUnion.mp h
            obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hi'
            exact ⟨(j, m), hm⟩
          y (Sum.inl hex.choose.1) hex.choose.2
        else y (Sum.inr ⟨i, h⟩)
      left_inv := fun x => funext fun i => by
        by_cases h : i ∈ fullSites
        · simp only [dite_eq_left h]
          have hex : ∃ p : Fin b × Fin N, blkSite p.1 p.2 = i := by
            obtain ⟨j, _, hi'⟩ := Finset.mem_biUnion.mp h
            obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hi'
            exact ⟨(j, m), hm⟩
          exact congrArg x hex.choose_spec
        · simp [h]
      right_inv := fun y => funext fun p => by
        cases p with
        | inl j =>
          funext m
          have hmem : blkSite j m ∈ fullSites := Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩
          simp only [dite_eq_left hmem]
          have hex : ∃ p : Fin b × Fin N, blkSite p.1 p.2 = blkSite j m := ⟨(j, m), rfl⟩
          have heq := hblk_inj hex.choose.1 j hex.choose.2 m hex.choose_spec
          rw [heq.1, heq.2]
        | inr i => simp [i.2] }
  -- Lift any one-site unit phase `u : Fin n → ZMod 3 → ℂ` to a unit product on `BlkIdx`
  let liftPhase : (Fin n → ZMod 3 → ℂ) → (p : BlkIdx) → BlkSpace p → ℂ := fun u p =>
    match p with
    | Sum.inl j => fun w => ∏ m : Fin N, u (blkSite j m) (w m)
    | Sum.inr i => fun s => u i.1 s
  have hlift_unit : ∀ u : Fin n → ZMod 3 → ℂ, (∀ i s, ‖u i s‖ = 1) →
      IsUnitProd (α := BlkSpace) (liftPhase u) := by
    intro u hu p; cases p with
    | inl j =>
      unfold IsUnitSite sNormSq
      have h1 : ∀ w : Fin N → ZMod 3, ‖liftPhase u (Sum.inl j) w‖ ^ 2 = 1 := fun w => by
        simp only [liftPhase, norm_prod]
        have := Finset.prod_eq_one fun m (_ : m ∈ Finset.univ) => hu (blkSite j m) (w m)
        rw [this]; norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos (α := Fin N → ZMod 3) |>.ne')
    | inr i =>
      unfold IsUnitSite sNormSq
      have h1 : ∀ s : ZMod 3, ‖liftPhase u (Sum.inr i) s‖ ^ 2 = 1 := fun s => by
        simp only [liftPhase, hu i.1 s]; norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos (α := ZMod 3) |>.ne')
  -- `pack` is an isometry between `Fin n → ZMod 3` and `BlkIdx → BlkSpace`
  have hpack_normSq : ∀ f : (Fin n → ZMod 3) → ℂ,
      pNormSq (α := BlkSpace) (fun y => f (pack.symm y)) =
      pNormSq (α := fun _ : Fin n => ZMod 3) f := by
    intro f; unfold pNormSq
    rw [prodCard_eq_card_pi, prodCard_eq_card_pi,
      show Fintype.card ((p : BlkIdx) → BlkSpace p) = Fintype.card (Fin n → ZMod 3) from
        Fintype.card_congr pack.symm]
    congr 1; exact Equiv.sum_comp pack.symm (fun x => ‖f x‖ ^ 2)
  -- Helper: which block a site `i : Fin n` belongs to
  let blkOf : Fin n → BlkIdx := fun i =>
    if h : i ∈ fullSites then
      Sum.inl (by
        have hex : ∃ p : Fin b × Fin N, blkSite p.1 p.2 = i := by
          obtain ⟨j, _, hi'⟩ := Finset.mem_biUnion.mp h
          obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hi'
          exact ⟨(j, m), hm⟩
        exact hex.choose.1)
    else Sum.inr ⟨i, h⟩
  have hblkOf_blk : ∀ j m, blkOf (blkSite j m) = Sum.inl j := fun j m => by
    have hmem : blkSite j m ∈ fullSites := Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩
    simp only [blkOf, dite_eq_left hmem]
    have hex : ∃ p : Fin b × Fin N, blkSite p.1 p.2 = blkSite j m := ⟨(j, m), rfl⟩
    exact congrArg Sum.inl (hblk_inj hex.choose.1 j hex.choose.2 m hex.choose_spec).1
  have hblkOf_off : ∀ i (hi : i ∉ fullSites), blkOf i = Sum.inr ⟨i, hi⟩ := fun i hi => by
    simp [blkOf, hi]
  -- Block degree projection dominates trit degree projection!
  have hdeg_transfer : ∀ (u : Fin n → ZMod 3 → ℂ), (∀ i s, ‖u i s‖ = 1) →
      ∀ f : (Fin n → ZMod 3) → ℂ,
      pNorm (α := fun _ : Fin n => ZMod 3) (degProj u d f) ≤
      pNorm (α := BlkSpace) (degProj (liftPhase u) d (fun y => f (pack.symm y))) := by
    intro u hu f
    have hu_unit : IsUnitProd (α := fun _ : Fin n => ZMod 3) u := isUnitProd_of_phase hu
    have hlp_unit : IsUnitProd (α := BlkSpace) (liftPhase u) := hlift_unit u hu
    -- Key fact: for any trit set `S`, `projAt u S f ∘ pack.symm` is fixed by `[liftPhase u p]`
    -- whenever `p` contains no site of `S`, hence `projAt (liftPhase u) T (projAt u S f ∘
    -- pack.symm) = 0`
    -- unless `T ⊆ S.image blkOf`!
    have hpack_inner : ∀ h₁ h₂ : (Fin n → ZMod 3) → ℂ,
        pInner (α := BlkSpace) (fun y => h₁ (pack.symm y)) (fun y => h₂ (pack.symm y)) =
        pInner (α := fun _ : Fin n => ZMod 3) h₁ h₂ := by
      intro h₁ h₂; unfold pInner
      rw [prodCard_eq_card_pi, prodCard_eq_card_pi,
        show Fintype.card ((p : BlkIdx) → BlkSpace p) = Fintype.card (Fin n → ZMod 3) from
          Fintype.card_congr pack.symm]
      congr 1; exact Equiv.sum_comp pack.symm (fun x => star (h₁ x) * h₂ x)
    have hfix_site : ∀ (i : Fin n) (g : (Fin n → ZMod 3) → ℂ),
        liftSite (α := fun _ : Fin n =>
          ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i)) g = g →
        ∀ x : Fin n → ZMod 3, ∀ s : ZMod 3,
          g (Function.update x i s) = u i s * (star (u i (x i)) * g x) := by
      intro i g hfix x s
      have h1 := congrFun hfix (Function.update x i s)
      have h2 := congrFun hfix x
      have heq_upd : (fun t => g (Function.update (Function.update x i s) i t)) =
          (fun t => g (Function.update x i t)) := funext fun t => by simp [Function.update_idem]
      simp only [liftSite, sRankOne, Pi.smul_apply, smul_eq_mul, heq_upd,
        Function.update_self] at h1 h2
      have hunit : u i (x i) * star (u i (x i)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i (x i)]; simp
      have h3 : star (u i (x i)) * g x = sInner (α := fun _ : Fin n => ZMod 3) i (u i) (fun t =>
        g (Function.update x i t)) := by
        have h2' : sInner (α := fun _ : Fin n => ZMod 3) i (u i) (fun t =>
          g (Function.update x i t)) * u i (x i) = g x := h2
        calc star (u i (x i)) * g x
            = star (u i (x i)) * (sInner (α := fun _ : Fin n => ZMod 3) i (u i) (fun t =>
              g (Function.update x i t)) * u i (x i)) :=
              congrArg (star (u i (x i)) * ·) h2'.symm
          _ = (u i (x i) * star (u i (x i))) * sInner (α := fun _ : Fin n =>
            ZMod 3) i (u i) (fun t => g (Function.update x i t)) := by ring
          _ = sInner (α := fun _ : Fin n => ZMod 3) i (u i) (fun t => g (Function.update x i t)) :=
            by rw [hunit, one_mul]
      have h1' : g (Function.update x i s) =
          sInner (α := fun _ : Fin n => ZMod 3) i (u i) (fun t =>
            g (Function.update x i t)) * u i s := h1.symm
      rw [h1', ← h3, mul_comm]
    have hproj_rankOne_fix : ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
        liftSite (α := fun _ : Fin n =>
          ZMod 3) i (sRankOne (α := fun _ : Fin n =>
            ZMod 3) i (u i)) (projAt u S f) = projAt u S f := by
      intro S i hi
      unfold projAt
      have hcomm : ∀ (L : List (Fin n)), i ∉ L → ∀ w,
          liftSite (α := fun _ : Fin n =>
            ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i))
            (L.foldr (fun j h =>
              liftSite (α := fun _ : Fin n =>
                ZMod 3) j (if j ∈ S then sComplProj (α := fun _ : Fin n =>
                  ZMod 3) j (u j) else sRankOne (α := fun _ : Fin n => ZMod 3) j (u j)) h) w) =
          L.foldr (fun j h =>
            liftSite (α := fun _ : Fin n =>
              ZMod 3) j (if j ∈ S then sComplProj (α := fun _ : Fin n =>
                ZMod 3) j (u j) else sRankOne (α := fun _ : Fin n => ZMod 3) j (u j)) h)
            (liftSite (α := fun _ : Fin n =>
              ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i)) w) := by
        intro L hni w; induction L with
        | nil => rfl
        | cons j L ih =>
          simp only [List.mem_cons, not_or] at hni; simp only [List.foldr_cons]
          rw [liftSite_comm (α := fun _ : Fin n => ZMod 3) hni.1
            (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i))
            (if j ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) j (u j) else sRankOne (α :=
              fun _ : Fin n => ZMod 3) j (u j))
            (sRankOne_smul (α := fun _ : Fin n => ZMod 3) i _)
            (sRankOne_add (α := fun _ : Fin n => ZMod 3) i _)
            (fun c v => by
              split_ifs
              · exact sComplProj_smul (α := fun _ : Fin n => ZMod 3) j _ c v
              · exact sRankOne_smul (α := fun _ : Fin n => ZMod 3) j _ c v)
            (fun v w => by
              split_ifs
              · exact sComplProj_add (α := fun _ : Fin n => ZMod 3) j _ v w
              · exact sRankOne_add (α := fun _ : Fin n => ZMod 3) j _ v w), ih hni.2]
      have hpull : ∀ (L : List (Fin n)), L.Nodup → i ∈ L → ∀ w,
          liftSite (α := fun _ : Fin n =>
            ZMod 3) i (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i))
            (L.foldr (fun j h =>
              liftSite (α := fun _ : Fin n =>
                ZMod 3) j (if j ∈ S then sComplProj (α := fun _ : Fin n =>
                  ZMod 3) j (u j) else sRankOne (α := fun _ : Fin n => ZMod 3) j (u j)) h) w) =
          L.foldr (fun j h =>
            liftSite (α := fun _ : Fin n =>
              ZMod 3) j (if j ∈ S then sComplProj (α := fun _ : Fin n =>
                ZMod 3) j (u j) else sRankOne (α := fun _ : Fin n => ZMod 3) j (u j)) h) w := by
        intro L hnd hmem w; induction L with
        | nil => cases hmem
        | cons j L ih =>
          simp only [List.nodup_cons] at hnd; simp only [List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [ite_eq_right hi, liftSite_comp]
            have : ∀ v, sRankOne (α := fun _ : Fin n => ZMod 3) i (u i)
                (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i) v) =
                sRankOne (α := fun _ : Fin n => ZMod 3) i (u i) v :=
              fun v => sRankOne_idem (α := fun _ : Fin n => ZMod 3) i (hu_unit i) v
            simp_rw [this]
          · rw [liftSite_comm (α := fun _ : Fin n => ZMod 3) (fun h => by
              subst h; exact hnd.1 hmem')
              (sRankOne (α := fun _ : Fin n => ZMod 3) i (u i))
              (if j ∈ S then sComplProj (α := fun _ : Fin n => ZMod 3) j (u j) else sRankOne (α :=
                fun _ : Fin n => ZMod 3) j (u j))
              (sRankOne_smul (α := fun _ : Fin n => ZMod 3) i _)
              (sRankOne_add (α := fun _ : Fin n => ZMod 3) i _)
              (fun c v => by
                split_ifs
                · exact sComplProj_smul (α := fun _ : Fin n => ZMod 3) j _ c v
                · exact sRankOne_smul (α := fun _ : Fin n => ZMod 3) j _ c v)
              (fun v w => by
                split_ifs
                · exact sComplProj_add (α := fun _ : Fin n => ZMod 3) j _ v w
                · exact sRankOne_add (α := fun _ : Fin n => ZMod 3) j _ v w),
              ih hnd.2 hmem']
      exact hpull Finset.univ.toList (Finset.nodup_toList _)
        (Finset.mem_toList.mpr (Finset.mem_univ _)) f
    have hblk_rankOne_fix : ∀ (S : Finset (Fin n)) (p : BlkIdx), p ∉ S.image blkOf →
        liftSite (α := BlkSpace) p (sRankOne p (liftPhase u p)) (fun y =>
          projAt u S f (pack.symm y)) =
        (fun y => projAt u S f (pack.symm y)) := by
      intro S p hp
      funext y; unfold liftSite
      set x := pack.symm y
      have hfactor : ∀ w : BlkSpace p,
          projAt u S f (pack.symm (Function.update y p w)) =
          liftPhase u p w * (star (liftPhase u p (y p)) * projAt u S f x) := by
        intro w; cases p with
        | inl j =>
          have hnot_m : ∀ m : Fin N, blkSite j m ∉ S := fun m hm =>
            hp (Finset.mem_image.mpr ⟨blkSite j m, hm, hblkOf_blk j m⟩)
          have hstep_m : ∀ (k : ℕ) (hk : k ≤ N),
              let z_k : Fin n → ZMod 3 := fun i =>
                if h : ∃ m : Fin N, m.1 < k ∧ blkSite j m = i then w h.choose else x i
              projAt u S f z_k =
                (∏ m ∈ Finset.univ.filter (fun m : Fin N => m.1 < k),
                  u (blkSite j m) (w m) * star (u (blkSite j m) (x (blkSite j m)))) *
                projAt u S f x := by
            intro k; induction k with
            | zero =>
              intro _
              simp
            | succ k ih =>
              intro hk
              let mk : Fin N := ⟨k, hk⟩
              let z_k : Fin n → ZMod 3 := fun i =>
                if h : ∃ m : Fin N, m.1 < k ∧ blkSite j m = i then w h.choose else x i
              let z_s : Fin n → ZMod 3 := fun i =>
                if h : ∃ m : Fin N, m.1 < k + 1 ∧ blkSite j m = i then w h.choose else x i
              have hz_upd : z_s = Function.update z_k (blkSite j mk) (w mk) := by
                funext i; dsimp only [z_s, z_k]
                by_cases heq : i = blkSite j mk
                · subst heq; rw [Function.update_self]
                  have hex : ∃ m : Fin N, m.1 < k + 1 ∧ blkSite j m = blkSite j mk := ⟨mk, by
                    simp [mk], rfl⟩
                  rw [dite_eq_left hex]
                  congr 1; exact (hblk_inj j j hex.choose mk hex.choose_spec.2).2
                · rw [Function.update_of_ne heq]
                  have hiff : (∃ m : Fin N, m.1 < k + 1 ∧ blkSite j m = i) ↔
                      (∃ m : Fin N, m.1 < k ∧ blkSite j m = i) :=
                    ⟨fun ⟨m, hm, hmi⟩ => ⟨m, by
                      have hne_m : m ≠ mk := fun h => heq (by rw [← hmi, h])
                      have hmv : m.1 ≠ k := fun h => hne_m (Fin.ext h)
                      omega, hmi⟩,
                     fun ⟨m, hm, hmi⟩ => ⟨m, by omega, hmi⟩⟩
                  by_cases h : ∃ m : Fin N, m.1 < k ∧ blkSite j m = i
                  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
                    congr 1; exact (hblk_inj j j (hiff.mpr h).choose h.choose
                      ((hiff.mpr h).choose_spec.2.trans h.choose_spec.2.symm)).2
                  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]
              have hzk_at : z_k (blkSite j mk) = x (blkSite j mk) := by
                dsimp only [z_k]; rw [dite_eq_right]
                rintro ⟨m, hm, hmi⟩
                have := (hblk_inj j j m mk hmi).2
                have := congrArg Fin.val this; simp only [mk] at this; omega
              change projAt u S f z_s = _
              rw [hz_upd,
                hfix_site (blkSite j mk) (projAt u S f) (hproj_rankOne_fix S _ (hnot_m mk)) z_k
                  (w mk),
                hzk_at, ih (by omega)]
              have hfilt : Finset.univ.filter (fun m : Fin N => m.1 < k + 1) =
                  insert mk (Finset.univ.filter (fun m : Fin N => m.1 < k)) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, mk]; omega
              rw [hfilt, Finset.prod_insert (by simp [mk])]; ring
          have hfin := hstep_m N le_rfl
          have hz_eq : (fun i =>
            if h : ∃ m : Fin N, m.1 < N ∧ blkSite j m = i then w h.choose else x i) =
              pack.symm (Function.update y (Sum.inl j) w) := by
            apply pack.injective; rw [pack.apply_symm_apply]; funext q; cases q with
            | inl j' =>
              funext m'
              by_cases hjj : j' = j
              · rw [hjj]; simp only [pack, Equiv.coe_fn_mk, Function.update_self]
                have hex : ∃ m : Fin N, m.1 < N ∧ blkSite j m = blkSite j m' := ⟨m', m'.2, rfl⟩
                rw [dite_eq_left hex]; congr 1
                exact (hblk_inj j j hex.choose m' hex.choose_spec.2).2
              · simp only [pack, Equiv.coe_fn_mk,
                  Function.update_of_ne (show Sum.inl j' ≠ Sum.inl j from fun h =>
                    hjj (Sum.inl.inj h))]
                rw [dite_eq_right (by
                  rintro ⟨m, _, hmi⟩; exact hjj (hblk_inj j j' m m' hmi).1.symm)]
                exact congrFun (congrArg (fun z => z (Sum.inl j')) (pack.apply_symm_apply y)) m'
            | inr i =>
              simp only [pack, Equiv.coe_fn_mk,
                Function.update_of_ne (show Sum.inr i ≠ Sum.inl j by simp)]
              rw [dite_eq_right (by rintro ⟨m, _, hmi⟩; exact i.2 (hmi ▸ Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩))]
              exact congrArg (fun z => z (Sum.inr i)) (pack.apply_symm_apply y)
          rw [← hz_eq, hfin]
          have hfiltN : Finset.univ.filter (fun m : Fin N => m.1 < N) = Finset.univ := by
            ext m; simp
          rw [hfiltN, Finset.prod_mul_distrib]
          have hy_j : ∀ m : Fin N, x (blkSite j m) = y (Sum.inl j) m := fun m =>
            congrFun (congrArg (fun z => z (Sum.inl j)) (pack.apply_symm_apply y)) m
          simp_rw [hy_j, ← star_prod]
          exact mul_assoc _ _ _
        | inr i =>
          have hnot_i : i.1 ∉ S := fun hm => hp (Finset.mem_image.mpr ⟨i.1, hm, hblkOf_off i.1 i.2⟩)
          have heq_u : pack.symm (Function.update y (Sum.inr i) w) = Function.update x i.1 w := by
            apply pack.injective; rw [pack.apply_symm_apply]; funext q; cases q with
            | inl j =>
              funext m; have hne : blkSite j m ≠ i.1 := fun h => i.2 (h ▸ Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩)
              simp only [pack, Equiv.coe_fn_mk, Function.update_of_ne hne,
                Function.update_of_ne (show Sum.inl j ≠ Sum.inr i by simp)]
              exact (congrFun (congrArg (fun z => z (Sum.inl j)) (pack.apply_symm_apply y)) m).symm
            | inr i' =>
              by_cases hii : i' = i
              · subst hii; simp [pack]
              · have hne : i'.1 ≠ i.1 := fun h => hii (Subtype.ext h)
                simp only [pack, Equiv.coe_fn_mk,
                  Function.update_of_ne (show Sum.inr i' ≠ Sum.inr i from fun h =>
                    hii (Sum.inr.inj h)),
                  Function.update_of_ne hne]
                exact (congrArg (fun z => z (Sum.inr i')) (pack.apply_symm_apply y)).symm.trans rfl
          rw [heq_u]
          change projAt u S f (Function.update x i.1 w) =
            u i.1 w * (star (u i.1 (y (Sum.inr i))) * projAt u S f x)
          have hyi : y (Sum.inr i) = x i.1 :=
            (congrArg (fun z => z (Sum.inr i)) (pack.apply_symm_apply y)).symm
          rw [hyi]
          exact hfix_site i.1 (projAt u S f) (hproj_rankOne_fix S _ hnot_i) x w
      simp only [sRankOne, Pi.smul_apply, smul_eq_mul]
      simp_rw [hfactor]
      have hcomm : sInner p (liftPhase u p) (fun w =>
        liftPhase u p w * (star (liftPhase u p (y p)) * projAt u S f x)) =
          sInner p (liftPhase u p) (liftPhase u p) *
            (star (liftPhase u p (y p)) * projAt u S f x) := by
        unfold sInner
        rw [mul_assoc]
        congr 1; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm, sInner_self, hlp_unit p, Complex.ofReal_one, one_mul]
      have hunit_p : liftPhase u p (y p) * star (liftPhase u p (y p)) = 1 := by
        cases p with
        | inl j =>
          simp only [liftPhase, star_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun m _ => by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu _ _]; simp
        | inr i =>
          simp only [liftPhase, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hu _ _]; simp
      calc star (liftPhase u p (y p)) * projAt u S f x * liftPhase u p (y p)
          = (liftPhase u p (y p) * star (liftPhase u p (y p))) * projAt u S f x := by ring
        _ = projAt u S f x := by rw [hunit_p, one_mul]
    -- Conclude via self-adjointness and Cauchy-Schwarz:
    -- `degProj (liftPhase u) d (degProj u d f ∘ pack.symm) = degProj u d f ∘ pack.symm`!
    have hdeg_fix : degProj (liftPhase u) d (fun y => degProj u d f (pack.symm y)) =
        fun y => degProj u d f (pack.symm y) := by
      have hS_fix : ∀ S : Finset (Fin n), S.card ≤ d →
          degProj (liftPhase u) d (fun y => projAt u S f (pack.symm y)) =
          fun y => projAt u S f (pack.symm y) := by
        intro S hSd
        have hzero : ∀ T : Finset BlkIdx, d < T.card →
            projAt (liftPhase u) T (fun y => projAt u S f (pack.symm y)) = 0 := by
          intro T hTd
          have hex : ∃ p ∈ T, p ∉ S.image blkOf := by
            by_contra hall; push Not at hall
            have hle := (Finset.card_le_card hall).trans (Finset.card_image_le)
            omega
          obtain ⟨p, hpT, hpNot⟩ := hex
          unfold projAt
          have hpull : ∀ (L : List BlkIdx), L.Nodup → p ∈ L → ∀ w,
              liftSite p (sRankOne p (liftPhase u p)) w = w →
              L.foldr (fun q h =>
                liftSite q
                  (if q ∈ T then sComplProj q (liftPhase u q) else sRankOne q (liftPhase u q)) h) w
                    = 0 := by
            intro L hnd hpL w hw; induction L generalizing w with
            | nil => cases hpL
            | cons q L ih =>
              simp only [List.nodup_cons] at hnd; simp only [List.foldr_cons]
              rcases List.mem_cons.mp hpL with rfl | hpL'
              · rw [ite_eq_left hpT]
                have hcomm : L.foldr (fun q h =>
                  liftSite q
                    (if q ∈ T then sComplProj q (liftPhase u q) else sRankOne q (liftPhase u q)) h)
                      w =
                    liftSite p (sRankOne p (liftPhase u p)) (L.foldr (fun q h =>
                      liftSite q
                        (if q ∈ T then sComplProj q (liftPhase u q) else sRankOne q
                          (liftPhase u q)) h) w) := by
                  conv_lhs => rw [← hw]
                  have haux : ∀ (M : List BlkIdx), p ∉ M →
                      M.foldr (fun q h =>
                        liftSite q
                          (if q ∈ T then sComplProj q (liftPhase u q) else sRankOne q
                            (liftPhase u q)) h)
                        (liftSite p (sRankOne p (liftPhase u p)) w) =
                      liftSite p (sRankOne p (liftPhase u p))
                        (M.foldr (fun q h =>
                          liftSite q
                            (if q ∈ T then sComplProj q (liftPhase u q) else sRankOne q
                              (liftPhase u q)) h) w) := by
                    intro M; induction M with
                    | nil => intro _; rfl
                    | cons r M ihM =>
                      intro hpM; simp only [List.mem_cons, not_or] at hpM
                      simp only [List.foldr_cons]
                      rw [ihM hpM.2, liftSite_comm (Ne.symm hpM.1)
                        (if r ∈ T then sComplProj r (liftPhase u r) else sRankOne r (liftPhase u r))
                        (sRankOne p (liftPhase u p))
                        (fun c v => by
                          split_ifs <;>
                            [exact sComplProj_smul r _ c v; exact sRankOne_smul r _ c v])
                        (fun v z => by
                          split_ifs <;> [exact sComplProj_add r _ v z; exact sRankOne_add r _ v z])
                        (sRankOne_smul p _) (sRankOne_add p _)]
                  exact haux L hnd.1
                rw [hcomm, liftSite_comp]
                have h0 : ∀ v, sComplProj p (liftPhase u p) (sRankOne p (liftPhase u p) v) = 0 :=
                  fun v => sComplProj_rankOne p (hlp_unit p) v
                funext y; simp [liftSite, h0]
              · have h0 := ih hnd.2 hpL' w hw
                rw [h0]; funext y; unfold liftSite
                have hzero_f : (fun s : BlkSpace q =>
                  (0 : ((r : BlkIdx) → BlkSpace r) → ℂ) (Function.update y q s)) = 0 := rfl
                change (if q ∈ T then sComplProj q (liftPhase u q) else sRankOne q (liftPhase u q))
                  (fun s => (0 : ((r : BlkIdx) → BlkSpace r) → ℂ) (Function.update y q s)) (y q) = 0
                rw [hzero_f]
                split_ifs
                · have := sComplProj_smul q (liftPhase u q) 0 0; simpa using congrFun this (y q)
                · have := sRankOne_smul q (liftPhase u q) 0 0; simpa using congrFun this (y q)
          exact hpull Finset.univ.toList (Finset.nodup_toList _)
            (Finset.mem_toList.mpr (Finset.mem_univ _)) _
            (hblk_rankOne_fix S p hpNot)
        have hsub :=
          sub_degProj_eq (α := BlkSpace) (liftPhase u) d (fun y => projAt u S f (pack.symm y))
        have hsum0 : ∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx => d < T.card),
            projAt (liftPhase u) T (fun y => projAt u S f (pack.symm y)) = 0 :=
          Finset.sum_eq_zero fun T hT => hzero T (Finset.mem_filter.mp hT).2
        rw [hsum0] at hsub
        exact (sub_eq_zero.mp hsub).symm
      unfold degProj
      rw [show (fun y =>
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card ≤ d), projAt u S f) (pack.symm y)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d), (fun y =>
          projAt u S f (pack.symm y)) by
          funext y; simp]
      have h1 : degProj (liftPhase u) d
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d), (fun y =>
          projAt u S f (pack.symm y))) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card ≤ d), degProj (liftPhase u) d (fun y => projAt u S f (pack.symm y)) := by
          unfold degProj
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => by
            unfold projAt
            exact foldr_liftSite_sum Finset.univ.toList _
              (fun p c v => by
                split_ifs <;> [exact sComplProj_smul p _ c v; exact sRankOne_smul p _ c v])
              (fun p v w => by
                split_ifs <;> [exact sComplProj_add p _ v w; exact sRankOne_add p _ v w]) _ _
      change degProj (liftPhase u) d
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
          (fun y => projAt u S f (pack.symm y))) = _
      rw [h1]
      exact Finset.sum_congr rfl fun S hS => hS_fix S (Finset.mem_filter.mp hS).2
    have hsq : pNormSq (α := fun _ : Fin n => ZMod 3) (degProj u d f) ≤
        pNorm (α := fun _ : Fin n => ZMod 3) (degProj u d f) *
        pNorm (α := BlkSpace) (degProj (liftPhase u) d (fun y => f (pack.symm y))) := by
      set w := fun y => degProj u d f (pack.symm y)
      calc pNormSq (α := fun _ : Fin n => ZMod 3) (degProj u d f)
          = (pInner (α := fun _ : Fin n => ZMod 3) (degProj u d f) f).re := by
            have h1 : (pNormSq (α := fun _ : Fin n => ZMod 3) (degProj u d f) : ℂ) =
                pInner (α := fun _ : Fin n => ZMod 3) (degProj u d f) f := by
              rw [← pInner_self, ← degProj_self_adj u d (degProj u d f) f, degProj_idem hu_unit d f]
            exact_mod_cast congrArg Complex.re h1
        _ = (pInner (α := BlkSpace) w (fun y => f (pack.symm y))).re := by rw [← hpack_inner]
        _ = (pInner (α := BlkSpace) (degProj (liftPhase u) d w) (fun y => f (pack.symm y))).re := by
            rw [hdeg_fix]
        _ = (pInner (α := BlkSpace) w (degProj (liftPhase u) d (fun y => f (pack.symm y)))).re := by
            rw [degProj_self_adj]
        _ ≤ ‖pInner (α := BlkSpace) w (degProj (liftPhase u) d (fun y => f (pack.symm y)))‖ :=
            Complex.re_le_norm _
        _ ≤ pNorm (α := BlkSpace) w *
            pNorm (α := BlkSpace) (degProj (liftPhase u) d (fun y => f (pack.symm y))) :=
            pInner_norm_le _ _
        _ = _ := by unfold pNorm; rw [hpack_normSq]
    rw [← pNorm_sq] at hsq
    by_cases hz : pNorm (α := fun _ : Fin n => ZMod 3) (degProj u d f) = 0
    · rw [hz]; exact pNorm_nonneg _
    · have hpos : 0 < pNorm (α := fun _ : Fin n => ZMod 3) (degProj u d f) :=
        lt_of_le_of_ne (pNorm_nonneg _) (Ne.symm hz)
      nlinarith
  -- Greedy covering list `UList : Finset (Fin n → ZMod 3 → ℂ)` of size ≤ `R`
  let gC : (p : BlkIdx) → BlkSpace p → ℂ := fun _ _ => 0
  let gBlk : ((p : BlkIdx) → BlkSpace p) → ℂ := fun y => (g (pack.symm y) : ℂ)
  let qualPhase : (Fin n → ZMod 3 → ℂ) → Prop := fun u =>
    (∀ i s, ‖u i s‖ = 1) ∧
    (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) ≤ pNorm (α := BlkSpace) (degProj (liftPhase u) (8 * d) gBlk)
  -- Helper: any separated finite set of qualifying phases has card ≤ `R`
  have hlist_bd : ∀ L : List (Fin n → ZMod 3 → ℂ), L.Nodup →
      (∀ u ∈ L, qualPhase u) →
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v →
        (s_dist : ℝ) < prodDist (α := BlkSpace) (liftPhase u) (liftPhase v)) →
      L.length ≤ R := by
    intro L hnd hqL hsep
    by_contra hgt; push Not at hgt
    let S := L.toFinset
    have hScard : S.card = L.length := List.toFinset_card_of_nodup hnd
    have hgram := gram_sum_projections_le (α := BlkSpace) S
      (fun u => degProj (liftPhase u) (8 * d))
      (fun u _ => degProj_self_adj (liftPhase u) (8 * d))
      (fun u hu => degProj_idem (hlift_unit u (hqL u (List.mem_toFinset.mp hu)).1) (8 * d))
      (η := (2 : ℝ) ^ (-((d : ℤ) + 5))) (by positivity)
      (by
        have hR1 : 1 ≤ R := by dsimp only [R]; exact Nat.one_le_two_pow
        have hne : L ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le (by omega : 0 < R) hgt.le)
        obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil L hne
        exact ⟨u, List.mem_toFinset.mpr hu⟩)
      (fun u hu v hv huv f => by
        have h1 := lev_swap_refinement_bound (α := BlkSpace)
          (hlift_unit u (hqL u (List.mem_toFinset.mp hu)).1)
          (hlift_unit v (hqL v (List.mem_toFinset.mp hv)).1) (8 * d) (8 * d) f
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pNorm_nonneg f))
        have hds := hsep u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
        rw [show (2 : ℝ) ^ (-((d : ℤ) + 5)) = Real.exp (-((d : ℝ) + 5) * Real.log 2) by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring]
        apply Real.exp_le_exp.mpr
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hsR : (s_dist : ℝ) = 1024 * (d : ℝ) := by dsimp only [s_dist]; push_cast; rfl
        have hdR : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge10
        have hdd : ((8 * d : ℕ) : ℝ) = 8 * (d : ℝ) := by push_cast; rfl
        rw [hdd]; nlinarith [hds, hsR, hdR, hl2])
      gBlk
    have hgn : pNormSq (α := BlkSpace) gBlk ≤ 1 :=
      pNormSq_le_one_of_norm_le_one fun y => by
        change ‖(g (pack.symm y) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (hg0 _)]; exact hg1 _
    have hlhs_lb : (S.card : ℝ) * (2 : ℝ) ^ (-((d : ℤ) + 4)) ≤
        ∑ u ∈ S, pNormSq (α := BlkSpace) (degProj (liftPhase u) (8 * d) gBlk) := by
      calc (S.card : ℝ) * (2 : ℝ) ^ (-((d : ℤ) + 4))
          = ∑ _u ∈ S, (2 : ℝ) ^ (-((d : ℤ) + 4)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun u hu => by
            have h := (hqL u (List.mem_toFinset.mp hu)).2
            have hsq := pow_le_pow_left₀ (by positivity) h 2
            rw [pNorm_sq, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hsq
            refine le_trans (le_of_eq ?_) hsq
            rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    have hcomb : (S.card : ℝ) * (2 : ℝ) ^ (-((d : ℤ) + 4)) ≤
        1 + ((S.card : ℝ) - 1) * (2 : ℝ) ^ (-((d : ℤ) + 5)) := by
      have hpos : 0 ≤ 1 + ((S.card : ℝ) - 1) * (2 : ℝ) ^ (-((d : ℤ) + 5)) := by
        have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          have hR1 : 1 ≤ R := by dsimp only [R]; exact Nat.one_le_two_pow
          have : 1 ≤ S.card := by rw [hScard]; exact hR1.trans hgt.le
          exact_mod_cast this
        positivity
      nlinarith only [hlhs_lb, hgram, hgn, hpos]
    have hR_eq : (R : ℝ) * (2 : ℝ) ^ (-((d : ℤ) + 5)) = 1 := by
      dsimp only [R]; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ),
        ← zpow_add₀ (by norm_num)]
      have : ((d + 5 : ℕ) : ℤ) + -((d : ℤ) + 5) = 0 := by push_cast; ring
      rw [this, zpow_zero]
    have h2 : (2 : ℝ) ^ (-((d : ℤ) + 4)) = 2 * (2 : ℝ) ^ (-((d : ℤ) + 5)) := by
      rw [show -((d : ℤ) + 4) = 1 + -((d : ℤ) + 5) by ring,
        zpow_add₀ (by norm_num), zpow_one]
    have hS_gt : (R : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : R < S.card)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-((d : ℤ) + 5))]
  -- Extract a maximal separated list `U_list` of length `m ≤ R` (padded to `Fin R`)
  have hex_max_list : ∃ (U : Fin R → Fin n → ZMod 3 → ℂ),
      (∀ j i s, ‖U j i s‖ = 1) ∧
      (∀ v : Fin n → ZMod 3 → ℂ, qualPhase v →
        ∃ j : Fin R, prodDist (α := BlkSpace) (liftPhase v) (liftPhase (U j)) ≤ (s_dist : ℝ)) := by
    let P_len : ℕ → Prop := fun m => ∃ L : List (Fin n → ZMod 3 → ℂ),
      L.length = m ∧ L.Nodup ∧ (∀ u ∈ L, qualPhase u) ∧
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v →
        (s_dist : ℝ) < prodDist (α := BlkSpace) (liftPhase u) (liftPhase v))
    have h0 : P_len 0 := ⟨[], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    have hbd : ∀ m, P_len m → m ≤ R := fun m ⟨L, hl, hnd, hq, hsep⟩ => hl ▸ hlist_bd L hnd hq hsep
    let valid := (Finset.range (R + 1)).filter P_len
    have hv_ne : valid.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos R), h0⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image valid id hv_ne
    obtain ⟨L, hlen, hnd, hqL, hsep⟩ := (Finset.mem_filter.mp hm_mem).2
    have hm_le : m ≤ R := hbd m ⟨L, hlen, hnd, hqL, hsep⟩
    let U : Fin R → Fin n → ZMod 3 → ℂ := fun j =>
      if hj : j.1 < L.length then L[j.1] else fun _ _ => 1
    refine ⟨U, fun j i s => by
        dsimp only [U]
        split_ifs with hj
        · exact (hqL _ (List.getElem_mem hj)).1 i s
        · simp, fun v hv => ?_⟩
    by_cases hmem : v ∈ L
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨idx, by omega⟩, ?_⟩
      have hU_eq : U ⟨idx, by omega⟩ = v := by simp [U, hidx, hget]
      rw [hU_eq]
      have h0d : prodDist (α := BlkSpace) (liftPhase v) (liftPhase v) = 0 := by
        unfold prodDist; refine Finset.sum_eq_zero fun p _ => ?_
        rw [sInner_self, hlift_unit v hv.1 p]; simp
      rw [h0d]; positivity
    · by_contra hfar; push Not at hfar
      have hv_sep : ∀ u ∈ v :: L, ∀ w ∈ v :: L, u ≠ w →
          (s_dist : ℝ) < prodDist (α := BlkSpace) (liftPhase u) (liftPhase w) := by
        have hsym_d : ∀ u w, prodDist (α := BlkSpace) (liftPhase u) (liftPhase w) =
            prodDist (α := BlkSpace) (liftPhase w) (liftPhase u) := fun u w =>
          Finset.sum_congr rfl fun p _ => by
            rw [← sInner_conj_symm p (liftPhase u p) (liftPhase w p), norm_star]
        intro u hu w hw hne
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd rfl hne
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hw'
          have := hfar ⟨idx, by omega⟩
          simpa [U, hidx, hget] using this
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hu'
          have := hfar ⟨idx, by omega⟩
          rw [hsym_d]; simpa [U, hidx, hget] using this
        · exact hsep u hu' w hw' hne
      have hsucc : P_len (m + 1) := ⟨v :: L, by simp [hlen], List.nodup_cons.mpr ⟨hmem, hnd⟩,
        fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hv) (hqL u), hv_sep⟩
      have hs_le : m + 1 ≤ R := hbd (m + 1) hsucc
      have := hm_max (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩)
      dsimp only [id] at this; omega
  obtain ⟨U, hU_unit, hU_cover⟩ := hex_max_list
  -- Round every one-site factor of `U j` to a `Q`-th root of unity and build block kernels
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  have hround : ∀ (j : Fin R) (i : Fin n) (s : ZMod 3),
      ∃ r : ZMod Q, ‖U j i s - Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℝ) / (Q : ℝ)))‖ ≤
        2 * Real.pi / (Q : ℝ) := fun j i s => exists_round_root_of_unity hQ_pos (hU_unit j i s)
  choose rExp hrExp using hround
  let φ_blk : ∀ j : Fin b, Fin N → ZMod 3 → (Fin R → ZMod Q) :=
    fun j m s r => rExp r (blkSite j m) s
  have hK_exists : ∀ j : Fin b, Nonempty (BlockKernel N Q R n (φ_blk j)) := fun j =>
    block_averaging_kernel (by
      dsimp only [R]; exact Nat.one_le_two_pow) hn_pos hN_def rfl hN_ge_PR (φ_blk j)
  let BK : ∀ j : Fin b, BlockKernel N Q R n (φ_blk j) := fun j => (hK_exists j).some
  -- Define `A_p := Id - K_p` on each block `p : BlkIdx` (`0` on singletons)
  let K_blk : ∀ p : BlkIdx, BlkSpace p → BlkSpace p → ℝ := fun p => match p with
    | Sum.inl j => (BK j).K
    | Sum.inr _ => fun s t => if s = t then 1 else 0
  let A_blk : ∀ p : BlkIdx, BlkSpace p → BlkSpace p → ℝ :=
    fun p s t => (if s = t then 1 else 0) - K_blk p s t
  have hA_contr : ∀ p : BlkIdx, IsPosContr (α := BlkSpace) p (A_blk p) := fun p => by
    cases p with
    | inl j =>
      exact isPosContr_sub_of_stoch (BK j).nonneg (BK j).symm (BK j).rowSum_le_one (BK j).psd
    | inr i =>
      refine ⟨fun s t => by simp [A_blk, K_blk], fun u => ?_, fun u => ?_⟩
      · have h0 : matOp (α := BlkSpace) (Sum.inr i) (A_blk (Sum.inr i)) u = 0 := by
          funext s; simp [matOp, A_blk, K_blk]
        simp [h0, sInner]
      · have h0 : matOp (α := BlkSpace) (Sum.inr i) (A_blk (Sum.inr i)) u = 0 := by
          funext s; simp [matOp, A_blk, K_blk]
        simp [h0, sInner, sNormSq_nonneg]
  -- Define `S(V) = ∑_p ⟨V_p, A_p V_p⟩` and verify `S(U j) ≤ 1`
  let S_energy : (Fin n → ZMod 3 → ℂ) → ℝ := fun v =>
    ∑ p : BlkIdx, (sInner (α := BlkSpace) p (liftPhase v p)
      (matOp (α := BlkSpace) p (A_blk p) (liftPhase v p))).re
  have hS_U_le : ∀ j : Fin R, S_energy (U j) ≤ 1 := by
    intro j
    have hA_tri : ∀ (p : BlkIdx) (u w : BlkSpace p → ℂ),
        (sInner (α := BlkSpace) p u (matOp (α := BlkSpace) p (A_blk p) u)).re ≤
        2 * (sInner (α := BlkSpace) p w (matOp (α := BlkSpace) p (A_blk p) w)).re +
        2 * sNormSq (α := BlkSpace) p (u - w) := by
      intro p u w
      have hlin : ∀ x y, matOp (α := BlkSpace) p (A_blk p) (x - y) =
          matOp (α := BlkSpace) p (A_blk p) x - matOp (α := BlkSpace) p (A_blk p) y := fun x y => by
        funext s; unfold matOp; simp [mul_sub, Finset.sum_sub_distrib]
      have hsub_l : ∀ (x y z : BlkSpace p → ℂ),
          sInner (α := BlkSpace) p (x - y) z =
          sInner (α := BlkSpace) p x z - sInner (α := BlkSpace) p y z := fun x y z => by
        unfold sInner; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [star_sub, sub_mul]
      have hsym_re : ∀ x y, (sInner (α := BlkSpace) p y (matOp (α := BlkSpace) p (A_blk p) x)).re =
          (sInner (α := BlkSpace) p x (matOp (α := BlkSpace) p (A_blk p) y)).re := fun x y => by
        rw [← sInner_conj_symm p (matOp (α := BlkSpace) p (A_blk p) y) x,
          Complex.star_def, Complex.conj_re]
        exact congrArg Complex.re (matOp_self_adj p (hA_contr p).symm y x).symm
      have hquad_2 : 0 ≤ (sInner (α := BlkSpace) p (u - (2 : ℂ) • w)
          (matOp (α := BlkSpace) p (A_blk p) (u - (2 : ℂ) • w))).re := (hA_contr p).quad_nonneg _
      have hadd_sm : ∀ (c : ℂ) (x : BlkSpace p → ℂ),
          matOp (α := BlkSpace) p (A_blk p) (c • x) = c • matOp (α := BlkSpace) p (A_blk p) x :=
            fun c x => by
        funext s; unfold matOp; dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      have hsm_l : ∀ (c : ℂ) (x z : BlkSpace p → ℂ),
          sInner (α := BlkSpace) p (c • x) z = star c * sInner (α := BlkSpace) p x z :=
            fun c x z => by
        unfold sInner
        simp only [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]; ring
      have hsm_r : ∀ (c : ℂ) (x z : BlkSpace p → ℂ),
          sInner (α := BlkSpace) p x (c • z) = c * sInner (α := BlkSpace) p x z := fun c x z => by
        unfold sInner; dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [show (∑ s : BlkSpace p, star (x s) * (c * z s)) =
          c * ∑ s : BlkSpace p, star (x s) * z s by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        ring
      rw [hlin, hadd_sm, hsub_l, sInner_sub_right, sInner_sub_right, hsm_l, hsm_r, hsm_l,
        hsm_r] at hquad_2
      simp only [show star (2 : ℂ) = 2 by norm_num, Complex.sub_re,
        show ∀ z : ℂ, (2 * z).re = 2 * z.re from fun z => by simp [Complex.mul_re]] at hquad_2
      have hdiff := (hA_contr p).quad_le (u - w)
      rw [hlin, hsub_l, sInner_sub_right, sInner_sub_right] at hdiff
      simp only [Complex.sub_re] at hdiff
      linarith [hsym_re u w]
    have hsum_full : S_energy (U j) =
        ∑ jb : Fin b, (sInner (α := BlkSpace) (Sum.inl jb) (liftPhase (U j) (Sum.inl jb))
          (matOp (α := BlkSpace) (Sum.inl jb) (A_blk (Sum.inl jb))
            (liftPhase (U j) (Sum.inl jb)))).re := by
      dsimp only [S_energy]; rw [Fintype.sum_sum_type]
      have h0 : ∑ i : {i : Fin n // i ∉ fullSites},
          (sInner (α := BlkSpace) (Sum.inr i) (liftPhase (U j) (Sum.inr i))
            (matOp (α :=
              BlkSpace) (Sum.inr i) (A_blk (Sum.inr i)) (liftPhase (U j) (Sum.inr i)))).re = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : matOp (α :=
            BlkSpace) (Sum.inr i) (A_blk (Sum.inr i)) (liftPhase (U j) (Sum.inr i)) = 0 := by
            funext s; simp [matOp, A_blk, K_blk]
          simp [this, sInner]
      rw [h0, add_zero]
    rw [hsum_full]
    have hblk_bd : ∀ jb : Fin b,
        (sInner (α := BlkSpace) (Sum.inl jb) (liftPhase (U j) (Sum.inl jb))
          (matOp (α := BlkSpace) (Sum.inl jb) (A_blk (Sum.inl jb))
            (liftPhase (U j) (Sum.inl jb)))).re ≤
        2 * ((n : ℝ) ^ (-20 : ℤ) + (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2) := by
      intro jb
      let W : (Fin N → ZMod 3) → ℂ := fun w =>
        ∏ m : Fin N,
          Complex.exp (2 * Real.pi * Complex.I *
            (((rExp j (blkSite jb m) (w m)).val : ℝ) / (Q : ℝ)))
      have hW_norm : ∀ w, ‖W w‖ = 1 := fun w => by
        dsimp only [W]; rw [norm_prod]
        exact Finset.prod_eq_one fun m _ => by
          rw [show 2 * Real.pi * Complex.I * (((rExp j (blkSite jb m) (w m)).val : ℝ) / (Q : ℝ)) =
            ((2 * Real.pi * (((rExp j (blkSite jb m) (w m)).val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) *
              Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hW_eq_phi : ∀ w₁ w₂, (∑ m : Fin N, φ_blk jb m (w₁ m)) =
        (∑ m : Fin N, φ_blk jb m (w₂ m)) →
          W w₁ = W w₂ := by
        intro w₁ w₂ hsum
        have hr_eq := congrFun hsum j
        simp only [Finset.sum_apply, φ_blk] at hr_eq
        have : NeZero Q := ⟨by omega⟩
        have hdiv : ((∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val : ℕ) : ZMod Q) =
            ((∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val : ℕ) : ZMod Q) := by
          calc ((∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val : ℕ) : ZMod Q)
              = ∑ m : Fin N, rExp j (blkSite jb m) (w₁ m) := by
                rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun m _ => ZMod.natCast_zmod_val _
            _ = ∑ m : Fin N, rExp j (blkSite jb m) (w₂ m) := hr_eq
            _ = ((∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val : ℕ) : ZMod Q) := by
                rw [Nat.cast_sum]
                exact Finset.sum_congr rfl fun m _ => (ZMod.natCast_zmod_val _).symm
        have hmod : (∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val) ≡
            (∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val) [MOD Q] :=
          (ZMod.natCast_eq_natCast_iff _ _ Q).mp hdiv
        obtain ⟨k1, k2, hk⟩ : ∃ k1 k2 : ℕ,
            (∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val) + k1 * Q =
            (∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val) + k2 * Q := by
          change _ % Q = _ % Q at hmod
          refine ⟨(∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val) / Q,
                  (∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val) / Q, ?_⟩
          have hd1 := Nat.div_add_mod (∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val) Q
          have hd2 := Nat.div_add_mod (∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val) Q
          rw [mul_comm _ Q, mul_comm _ Q]; omega
        dsimp only [W]; rw [← Complex.exp_sum, ← Complex.exp_sum]
        have harg : ∀ w : Fin N → ZMod 3,
            ∑ m : Fin N, 2 * Real.pi * Complex.I *
              (((rExp j (blkSite jb m) (w m)).val : ℝ) / (Q : ℝ)) =
            2 * Real.pi * Complex.I *
              (((∑ m : Fin N, (rExp j (blkSite jb m) (w m)).val : ℕ) : ℝ) / (Q : ℝ)) := by
          intro w
          rw [← Finset.mul_sum]
          congr 1
          have hr : (∑ m : Fin N, ((rExp j (blkSite jb m) (w m)).val : ℝ) / (Q : ℝ)) =
              ((∑ m : Fin N, (rExp j (blkSite jb m) (w m)).val : ℕ) : ℝ) / (Q : ℝ) := by
            rw [← Finset.sum_div, Nat.cast_sum]
          exact_mod_cast hr
        rw [harg w₁, harg w₂]
        have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
        have hdiff_eq :
            2 * Real.pi * Complex.I *
              (((∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val : ℕ) : ℝ) / (Q : ℝ)) -
            2 * Real.pi * Complex.I *
              (((∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val : ℕ) : ℝ) / (Q : ℝ)) =
            (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hkC : ((∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val : ℕ) : ℂ) + (k1 : ℂ) *
            (Q : ℂ) =
              ((∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val : ℕ) : ℂ) + (k2 : ℂ) * (Q : ℂ) := by
            exact_mod_cast hk
          have hsub_C : ((∑ m : Fin N, (rExp j (blkSite jb m) (w₁ m)).val : ℕ) : ℂ) -
              ((∑ m : Fin N, (rExp j (blkSite jb m) (w₂ m)).val : ℕ) : ℂ) =
              ((k2 : ℂ) - (k1 : ℂ)) * (Q : ℂ) := by
            linear_combination hkC
          field_simp [hQne]
          have hsub_C' : (∑ m : Fin N, ((rExp j (blkSite jb m) (w₁ m)).val : ℂ)) -
              (∑ m : Fin N, ((rExp j (blkSite jb m) (w₂ m)).val : ℂ)) =
              ((k2 : ℂ) - (k1 : ℂ)) * (Q : ℂ) := by
            simpa only [Nat.cast_sum] using hsub_C
          have : (∑ m : Fin N, ((rExp j (blkSite jb m) (w₁ m)).val : ℂ)) -
              (∑ m : Fin N, ((rExp j (blkSite jb m) (w₂ m)).val : ℂ)) =
              (Q : ℂ) * ((k2 : ℂ) - (k1 : ℂ)) := hsub_C'.trans (mul_comm _ _)
          simpa only [Nat.cast_sum, Int.cast_sub, Int.cast_natCast, Complex.ofReal_natCast,
            Complex.ofReal_sum] using this
        rw [show _ = _ + (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from
          eq_add_of_sub_eq' hdiff_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hW_quad : (sInner (α := BlkSpace) (Sum.inl jb) W
          (matOp (α := BlkSpace) (Sum.inl jb) (A_blk (Sum.inl jb)) W)).re ≤ (n : ℝ) ^ (-20 : ℤ) :=
            by
        have hK_W : ∀ w : Fin N → ZMod 3,
            matOp (α := BlkSpace) (Sum.inl jb) (A_blk (Sum.inl jb)) W w =
            W w * ((1 - ∑ t, (BK jb).K w t : ℝ) : ℂ) := by
          intro w; unfold matOp
          have hsum_K : ∑ t, ((A_blk (Sum.inl jb) w t : ℝ) : ℂ) * W t =
              W w * ∑ t, ((A_blk (Sum.inl jb) w t : ℝ) : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            by_cases hwt : w = t
            · subst hwt; ring
            · by_cases hpos : 0 < (BK jb).K w t
              · rw [hW_eq_phi w t ((BK jb).phase_eq w t hpos)]; ring
              · have hK0 : (BK jb).K w t = 0 := le_antisymm (not_lt.mp hpos) ((BK jb).nonneg w t)
                simp [A_blk, K_blk, hwt, hK0]
          rw [hsum_K]; congr 1
          have h1 : ∑ t, A_blk (Sum.inl jb) w t = 1 - ∑ t, (BK jb).K w t := by
            simp only [A_blk, K_blk, Finset.sum_sub_distrib]; congr 1
            rw [Finset.sum_eq_single w]
            · simp
            · intro t _ ht; simp [ht.symm]
            · intro h; exact absurd (Finset.mem_univ w) h
          rw [← Complex.ofReal_sum, h1]
        unfold sInner; simp_rw [hK_W]
        have hcard : (Fintype.card (BlkSpace (Sum.inl jb)) : ℝ)⁻¹ = (3 : ℝ) ^ (-(N : ℤ)) := by
          change (Fintype.card (Fin N → ZMod 3) : ℝ)⁻¹ = _
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
            zpow_neg, zpow_natCast]
        rw [hcard, Complex.re_ofReal_mul, Complex.re_sum]
        have hpt : ∀ w, (star (W w) * (W w * ((1 - ∑ t, (BK jb).K w t : ℝ) : ℂ))).re =
            1 - ∑ t, (BK jb).K w t := fun w => by
          rw [← mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ (W w)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, hW_norm w]; simp
        simp_rw [hpt]; exact (BK jb).loss_le
      have hUW_diff : sNormSq (α := BlkSpace) (Sum.inl jb) (liftPhase (U j) (Sum.inl jb) - W) ≤
          (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2 := by
        let uQ : Fin N → ZMod 3 → ℂ := fun r s =>
          Complex.exp (2 * Real.pi * Complex.I * (((rExp j (blkSite jb r) s).val : ℝ) / (Q : ℝ)))
        have hprod_diff : ∀ (m : ℕ) (hm : m ≤ N) (w : Fin N → ZMod 3),
            ‖(∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < m), U j (blkSite jb r) (w r)) -
             (∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < m), uQ r (w r))‖ ≤
            (m : ℝ) * (2 * Real.pi / (Q : ℝ)) := by
          intro m; induction m with
          | zero =>
            intro _ _
            have hf0 : Finset.univ.filter (fun r : Fin N => r.1 < 0) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
                Nat.not_lt_zero r.1 (Finset.mem_filter.mp hr).2
            rw [hf0]
            simp only [Finset.prod_empty, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
          | succ m ih =>
            intro hm w
            let rm : Fin N := ⟨m, hm⟩
            have hfilt : Finset.univ.filter (fun r : Fin N => r.1 < m + 1) =
                insert rm (Finset.univ.filter (fun r : Fin N => r.1 < m)) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, rm]; omega
            rw [hfilt, Finset.prod_insert (by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
                  not_false_eq_true, rm]),
              Finset.prod_insert (by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
                  not_false_eq_true, rm])]
            set a1 := U j (blkSite jb rm) (w rm)
            set b1 := uQ rm (w rm)
            set p1 := ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < m), U j (blkSite jb r) (w r)
            set p2 := ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < m), uQ r (w r)
            have hnb : ‖b1‖ = 1 := by
              dsimp only [b1, uQ]
              rw [show 2 * Real.pi * Complex.I *
                (((rExp j (blkSite jb rm) (w rm)).val : ℝ) / (Q : ℝ)) =
                ((2 * Real.pi * (((rExp j (blkSite jb rm) (w rm)).val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) *
                  Complex.I by
                  push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            have hnp : ‖p1‖ = 1 := by
              dsimp only [p1]; rw [norm_prod]
              exact Finset.prod_eq_one fun r _ => hU_unit j _ _
            calc ‖a1 * p1 - b1 * p2‖
                = ‖(a1 - b1) * p1 + b1 * (p1 - p2)‖ := by ring_nf
              _ ≤ ‖(a1 - b1) * p1‖ + ‖b1 * (p1 - p2)‖ := norm_add_le _ _
              _ = ‖a1 - b1‖ + ‖p1 - p2‖ := by rw [norm_mul, norm_mul, hnp, hnb, mul_one, one_mul]
              _ ≤ 2 * Real.pi / (Q : ℝ) + (m : ℝ) * (2 * Real.pi / (Q : ℝ)) :=
                  add_le_add (hrExp j (blkSite jb rm) (w rm)) (ih (by omega) w)
              _ = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi / (Q : ℝ)) := by push_cast; ring
        have hpt : ∀ w : Fin N → ZMod 3,
            ‖(liftPhase (U j) (Sum.inl jb) - W) w‖ ^ 2 ≤ (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2 := by
          intro w
          have h := hprod_diff N le_rfl w
          have hfN : Finset.univ.filter (fun r : Fin N => r.1 < N) = Finset.univ := by
            ext r; simp
          rw [hfN] at h
          have : ‖liftPhase (U j) (Sum.inl jb) w - W w‖ ≤ 2 * Real.pi * (N : ℝ) / (Q : ℝ) := by
            dsimp only [liftPhase, W]; convert h using 1; ring
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        unfold sNormSq
        calc (Fintype.card (Fin N → ZMod 3) : ℝ)⁻¹ * ∑ w : Fin N →
          ZMod 3, ‖(liftPhase (U j) (Sum.inl jb) - W) w‖ ^ 2
            ≤ (Fintype.card (Fin N → ZMod 3) : ℝ)⁻¹ * ∑ _w : Fin N →
              ZMod 3, (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
          _ = (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (by
                  exact_mod_cast Fintype.card_pos (α := Fin N → ZMod 3) |>.ne'), one_mul]
      exact (hA_tri (Sum.inl jb) _ W).trans (by linarith [hW_quad, hUW_diff])
    have hb_le : (b : ℝ) * (N : ℝ) ≤ (n : ℝ) := by
      have h1 : b * N ≤ I.card := Nat.div_mul_le_self I.card N
      have h2 : I.card ≤ n := (Finset.card_le_univ I).trans (by simp)
      exact_mod_cast (h1.trans h2)
    have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg N)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' n)
    have hn_ge_16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hN_ge_4 : (4 : ℝ) ≤ (N : ℝ) := by
      have hsq : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hn_ge_16
      have h1 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) / 2 := by linarith
      have : (2 : ℝ) ≤ (N : ℝ) := h1.trans hN_ge_half
      have hN12 : 12 ≤ N := (P_R_ge_12 R).trans hN_ge_PR
      exact_mod_cast (by omega : 4 ≤ N)
    calc ∑ jb : Fin b, (sInner (α := BlkSpace) (Sum.inl jb) (liftPhase (U j) (Sum.inl jb))
            (matOp (α := BlkSpace) (Sum.inl jb) (A_blk (Sum.inl jb))
              (liftPhase (U j) (Sum.inl jb)))).re
        ≤ ∑ _jb : Fin b, 2 * ((n : ℝ) ^ (-20 : ℤ) + (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun jb _ => hblk_bd jb
      _ = 2 * (b : ℝ) * ((n : ℝ) ^ (-20 : ℤ) + (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((n : ℝ) / (N : ℝ)) * ((n : ℝ) ^ (-20 : ℤ) + 1 / (16 * (n : ℝ))) := by
          have hb_div : (b : ℝ) ≤ (n : ℝ) / (N : ℝ) := (le_div_iff₀ (by
            exact_mod_cast hN_pos)).mpr hb_le
          have hround_sq : (2 * Real.pi * (N : ℝ) / (Q : ℝ)) ^ 2 ≤ 1 / (16 * (n : ℝ)) := by
            have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
            have hQ_eq : (Q : ℝ) = 32 * (n : ℝ) := by dsimp only [Q]; push_cast; rfl
            have h1 : 2 * Real.pi * (N : ℝ) / (Q : ℝ) ≤ (N : ℝ) / (4 * (n : ℝ)) := by
              rw [hQ_eq, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hpi, show (0 : ℝ) ≤ (N : ℝ) * (n : ℝ) by positivity]
            have h2 : ((N : ℝ) / (4 * (n : ℝ))) ^ 2 ≤ 1 / (16 * (n : ℝ)) := by
              rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
              have hN2 : (N : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
              nlinarith
            exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2
          gcongr
      _ ≤ 1 := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
          have h20 : (n : ℝ) ^ (-20 : ℤ) ≤ 1 / (16 * (n : ℝ)) := by
            rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            have : (16 : ℝ) ≤ (n : ℝ) ^ 19 := calc (16 : ℝ) ≤ (n : ℝ) := hn_ge_16
              _ = (n : ℝ) ^ 1 := by ring
              _ ≤ (n : ℝ) ^ 19 := pow_le_pow_right₀ (by linarith [hn_ge_16]) (by norm_num)
            have hmul : (16 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 20 := by
              calc (16 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 19 * (n : ℝ) := by gcongr
                _ = (n : ℝ) ^ 20 := by ring
            exact_mod_cast hmul
          calc 2 * ((n : ℝ) / (N : ℝ)) * ((n : ℝ) ^ (-20 : ℤ) + 1 / (16 * (n : ℝ)))
              ≤ 2 * ((n : ℝ) / (N : ℝ)) * (1 / (16 * (n : ℝ)) + 1 / (16 * (n : ℝ))) := by gcongr
            _ = 1 / (4 * (N : ℝ)) := by field_simp [hNpos.ne', hn_posR.ne']; ring
            _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  -- Untruncated tensor operator `T = ⊗_p (Id - λ A_p)` on `BlkIdx → BlkSpace`
  let T_op : (((p : BlkIdx) → BlkSpace p) → ℂ) → (((p : BlkIdx) → BlkSpace p) → ℂ) := fun h =>
    Finset.univ.toList.foldr
      (fun p w => liftSite (α := BlkSpace) p (fun u => u - (lam : ℂ) • matOp p (A_blk p) u) w) h
  -- Real kernel `T_mat x y = ∏_{j : Fin b} ((1 - λ) δ_{x_j, y_j} + λ K_j(x_j, y_j))` (identity off
  -- `fullSites`)
  let T_blk_mat : ∀ p : BlkIdx, BlkSpace p → BlkSpace p → ℝ :=
    fun p s t => (if s = t then 1 else 0) - lam * A_blk p s t
  have hT_blk_eq : ∀ p s t, T_blk_mat p s t =
    (1 - lam) * (if s = t then 1 else 0) + lam * K_blk p s t :=
    fun p s t => by dsimp only [T_blk_mat, A_blk]; ring
  have hT_blk_nn : ∀ p s t, 0 ≤ T_blk_mat p s t := fun p s t => by
    rw [hT_blk_eq]; have hKnn : 0 ≤ K_blk p s t := by
      cases p with
      | inl j => exact (BK j).nonneg s t
      | inr _ =>
        dsimp only [K_blk]
        split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg (by linarith) (by split_ifs <;> norm_num)) (mul_nonneg hlam0 hKnn)
  have hT_blk_symm : ∀ p s t, T_blk_mat p s t = T_blk_mat p t s := fun p s t => by
    rw [hT_blk_eq, hT_blk_eq]
    have hKs : K_blk p s t = K_blk p t s := by
      cases p with | inl j => exact (BK j).symm s t | inr _ => simp [K_blk, eq_comm]
    rw [hKs]; simp only [eq_comm]
  have hT_blk_row : ∀ p s, ∑ t, T_blk_mat p s t ≤ 1 := fun p s => by
    simp_rw [hT_blk_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd : ∑ t : BlkSpace p, (if s = t then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    have hKr : ∑ t : BlkSpace p, K_blk p s t ≤ 1 := by
      cases p with
      | inl j => exact (BK j).rowSum_le_one s
      | inr _ =>
        change ∑ t : ZMod 3, (if s = t then (1 : ℝ) else 0) ≤ 1
        simp
    rw [hd]; nlinarith
  let T_mat : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ := fun x y =>
    ∏ p : BlkIdx, T_blk_mat p (pack x p) (pack y p)
  have hT_mat_nn : ∀ x y, 0 ≤ T_mat x y := fun x y => Finset.prod_nonneg fun p _ => hT_blk_nn p _ _
  have hT_mat_symm : ∀ x y, T_mat x y = T_mat y x := fun x y =>
    Finset.prod_congr rfl fun p _ => hT_blk_symm p _ _
  have hT_mat_row : ∀ x, ∑ y, T_mat x y ≤ 1 := fun x => by
    have h1 : ∑ y : Fin n → ZMod 3, T_mat x y =
        ∑ y : (p : BlkIdx) → BlkSpace p, ∏ p : BlkIdx, T_blk_mat p (pack x p) (y p) :=
      Equiv.sum_comp pack.symm _ |>.symm.trans (by
        refine Finset.sum_congr rfl fun y _ => by simp [T_mat])
    rw [h1, ← Fintype.prod_sum]
    exact prod_le_one_of_le_one Finset.univ _
      (fun p _ => Finset.sum_nonneg fun t _ => hT_blk_nn p _ t)
      (fun p _ => hT_blk_row p _)
  let Tg : (Fin n → ZMod 3) → ℝ := fun x => ∑ y, T_mat x y * g y
  have hTg0 : ∀ x, 0 ≤ Tg x := fun x => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hT_mat_nn x y) (hg0 y)
  have hTg1 : ∀ x, Tg x ≤ 1 := fun x =>
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg1 y) (hT_mat_nn x y)).trans
      (by simpa using hT_mat_row x)
  have hTg_eq_op : ∀ y : (p : BlkIdx) → BlkSpace p, (Tg (pack.symm y) : ℂ) = T_op gBlk y := by
    have hfold_mat : ∀ (L : List BlkIdx) (hnd : L.Nodup) (h : ((p : BlkIdx) → BlkSpace p) → ℂ) y,
        L.foldr (fun p w =>
          liftSite (α := BlkSpace) p (fun u => u - (lam : ℂ) • matOp p (A_blk p) u) w) h y =
        ∑ z : (p : BlkIdx) → BlkSpace p,
          (if ∀ p ∉ L, z p = y p then (L.map fun p =>
            (T_blk_mat p (y p) (z p) : ℂ)).prod else 0) * h z := by
      intro L hnd h; induction L with
      | nil =>
        intro y; simp only [List.foldr_nil, List.not_mem_nil]
        -- Wait: `∀ p ∉ [], z p = y p` means `z = y`!
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy; simp [show ¬ ∀ p, z p = y p from fun h => hzy (funext h)]
        · intro h; exact absurd (Finset.mem_univ y) h
      | cons p L ih =>
        simp only [List.nodup_cons] at hnd; intro y
        simp only [List.foldr_cons, liftSite, List.map_cons, List.prod_cons]
        have hsite_mat : ∀ (u : BlkSpace p → ℂ) s,
            (u - (lam : ℂ) • matOp p (A_blk p) u) s =
              ∑ t : BlkSpace p, (T_blk_mat p s t : ℂ) * u t := by
          intro u s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matOp, T_blk_mat,
            Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_eq_single s]
            · simp
            · intro t _ ht; simp [ht.symm]
            · intro h; exact absurd (Finset.mem_univ s) h
          · exact Finset.sum_congr rfl fun t _ => by ring
        rw [hsite_mat]
        simp_rw [ih hnd.2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (z p)]
        · have hiff : (∀ q ∉ L, z q = Function.update y p (z p) q) ↔ ∀ q ∉ p :: L, z q = y q := by
            constructor
            · intro H q hq; simp only [List.mem_cons, not_or] at hq
              have := H q hq.2; rwa [Function.update_of_ne hq.1] at this
            · intro H q hq; by_cases hqp : q = p
              · subst hqp; simp
              · rw [Function.update_of_ne hqp]; exact H q (by simp [hqp, hq])
          have hprod_eq : (L.map fun q =>
            (T_blk_mat q (Function.update y p (z p) q) (z q) : ℂ)).prod =
              (L.map fun q => (T_blk_mat q (y q) (z q) : ℂ)).prod := by
            congr 1; refine List.map_congr_left fun q hq => ?_
            rw [Function.update_of_ne (fun h => hnd.1 (by subst h; exact hq))]
          by_cases hcond : ∀ q ∉ p :: L, z q = y q
          · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, hprod_eq]; ring
          · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]; ring
        · intro t _ ht
          rw [ite_eq_right (fun H => ht (by have := H p hnd.1; simpa using this.symm))]; ring
        · intro h; exact absurd (Finset.mem_univ (z p)) h
    intro y; dsimp only [T_op]
    rw [hfold_mat Finset.univ.toList (Finset.nodup_toList _) gBlk y]
    dsimp only [Tg, gBlk]
    rw [Complex.ofReal_sum]
    have hcomp := Equiv.sum_comp pack.symm (fun z => ((T_mat (pack.symm y) z * g z : ℝ) : ℂ))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hall : ∀ p : BlkIdx, p ∈ Finset.univ.toList := fun p =>
      Finset.mem_toList.mpr (Finset.mem_univ p)
    rw [ite_eq_left (fun p hp => absurd (hall p) hp)]
    have hprod_list : (Finset.univ.toList.map fun p => (T_blk_mat p (y p) (z p) : ℂ)).prod =
        ∏ p : BlkIdx, (T_blk_mat p (y p) (z p) : ℂ) := by
      rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList]; rfl
    rw [hprod_list, ← Complex.ofReal_prod]
    simp [T_mat, pack.apply_symm_apply]
  -- For any 1-bounded `h₁, h₂`, `|Λ(g - Tg, h₁, h₂)| < ε`!
  have h17 : ∀ h₁ h₂ : (Fin n → ZMod 3) → ℝ, (∀ x, |h₁ x| ≤ 1) → (∀ x, |h₂ x| ≤ 1) →
      |levForm (fun x => g x - Tg x) h₁ h₂| < ε := by
    intro h₁ h₂ hh1 hh2
    by_contra hge; push Not at hge
    let w : (Fin n → ZMod 3) → ℂ := fun x => ((g x - Tg x : ℝ) : ℂ)
    have hw_bd : ∀ x, ‖w x‖ ≤ 1 := fun x => by
      dsimp only [w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hg0 x, hTg1 x], by linarith [hg1 x, hTg0 x]⟩
    have hlev_lb : ε ≤ ‖BinarySteps.levExp (1 : Equiv.Perm (Fin 3)) w
        (fun x => (h₁ x : ℂ)) (fun x => (h₂ x : ℂ))‖ := by
      have heq := levExp_ofReal (fun x => g x - Tg x) h₁ h₂
      rw [heq, Complex.norm_real, Real.norm_eq_abs]; exact hge
    obtain ⟨v, hv_unit, h14_trit⟩ := hbridge
      w (fun x => (h₁ x : ℂ)) (fun x => (h₂ x : ℂ)) hw_bd
      (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hh1 x)
      (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hh2 x) hlev_lb
    have h14_blk : (2 : ℝ) ^ (-(d : ℝ) / 2) ≤
        pNorm (α := BlkSpace) (degProj (liftPhase v) d (gBlk - T_op gBlk)) := by
      have h1 := hdeg_transfer v hv_unit w
      have hw_eq : (fun y => w (pack.symm y)) = gBlk - T_op gBlk := funext fun y => by
        dsimp only [w, gBlk, Pi.sub_apply]; rw [Complex.ofReal_sub, hTg_eq_op]
      rw [hw_eq] at h1
      exact h14_trit.trans h1
    have hP_sub_add : ∀ x y : ((p : BlkIdx) → BlkSpace p) → ℂ,
        degProj (liftPhase v) d (x - y) = degProj (liftPhase v) d x - degProj (liftPhase v) d y :=
          by
      intro x y; unfold degProj; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
      have := foldr_liftSite_sum Finset.univ.toList
        (fun p => if p ∈ S then sComplProj p (liftPhase v p) else sRankOne p (liftPhase v p))
        (fun p c u => by split_ifs <;> [exact sComplProj_smul p _ c u; exact sRankOne_smul p _ c u])
        (fun p u₁ u₂ => by
          split_ifs <;> [exact sComplProj_add p _ u₁ u₂; exact sRankOne_add p _ u₁ u₂])
        ({true, false} : Finset Bool) (fun b => if b then x else -y)
      have hneg : projAt (liftPhase v) S (-y) = -projAt (liftPhase v) S y := by
        unfold projAt
        have := foldr_liftSite_smul Finset.univ.toList
          (fun p => if p ∈ S then sComplProj p (liftPhase v p) else sRankOne p (liftPhase v p))
          (fun p c u => by
            split_ifs <;> [exact sComplProj_smul p _ c u; exact sRankOne_smul p _ c u]) (-1) y
        simpa using this
      simp only [Finset.sum_pair (by decide : true ≠ false), ↓reduceIte, Bool.false_eq_true] at this
      have hsub_eq : projAt (liftPhase v) S (x + -y) =
        projAt (liftPhase v) S x + projAt (liftPhase v) S (-y) := this
      change projAt (liftPhase v) S (x - y) = _
      rw [sub_eq_add_neg, hsub_eq, hneg]; abel
    have hsInner_add_l : ∀ (p : BlkIdx) (x y z : BlkSpace p → ℂ),
        sInner (α := BlkSpace) p (x + y) z = sInner (α := BlkSpace) p x z + sInner (α :=
          BlkSpace) p y z := by
      intro p x y z; unfold sInner; rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [star_add, add_mul]
    have hsInner_sub_l : ∀ (p : BlkIdx) (x y z : BlkSpace p → ℂ),
        sInner (α := BlkSpace) p (x - y) z = sInner (α := BlkSpace) p x z - sInner (α :=
          BlkSpace) p y z := by
      intro p x y z; unfold sInner; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [star_sub, sub_mul]
    have hsNormSq_sub_l : ∀ (p : BlkIdx) (x y : BlkSpace p → ℂ),
        sNormSq (α := BlkSpace) p (x - y) =
        sNormSq (α := BlkSpace) p x + sNormSq (α :=
          BlkSpace) p y - 2 * (sInner (α := BlkSpace) p x y).re := by
      intro p x y
      have hC : (sNormSq (α := BlkSpace) p (x - y) : ℂ) = sInner (α :=
        BlkSpace) p (x - y) (x - y) :=
        (sInner_self p (x - y)).symm
      rw [hsInner_sub_l, sInner_sub_right, sInner_sub_right, sInner_self, sInner_self] at hC
      have hre := congrArg Complex.re hC
      simp only [Complex.ofReal_re, Complex.sub_re] at hre
      have hs : (sInner (α := BlkSpace) p y x).re = (sInner (α := BlkSpace) p x y).re := by
        rw [← sInner_conj_symm p x y, Complex.star_def, Complex.conj_re]
      linarith
    have hpInner_sub_l : ∀ (x y z : ((p : BlkIdx) → BlkSpace p) → ℂ),
        pInner (α := BlkSpace) (x - y) z = pInner (α := BlkSpace) x z - pInner (α :=
          BlkSpace) y z := by
      intro x y z; unfold pInner; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [star_sub, sub_mul]
    have hdegProj_comp_l : ∀ (u : ∀ p, BlkSpace p → ℂ), IsUnitProd (α := BlkSpace) u →
        ∀ (d₁ d₂ : ℕ) (x : ((p : BlkIdx) → BlkSpace p) → ℂ),
          degProj u d₁ (degProj u d₂ x) = degProj u (min d₁ d₂) x := by
      intro u hu d₁ d₂ x; unfold degProj
      have hlin : ∀ S, projAt u S (∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx =>
        T.card ≤ d₂), projAt u T x) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx =>
            T.card ≤ d₂), projAt u S (projAt u T x) := by
        intro S; unfold projAt
        exact foldr_liftSite_sum Finset.univ.toList _
          (fun p c w => by
            split_ifs <;> [exact sComplProj_smul p _ c w; exact sRankOne_smul p _ c w])
          (fun p w₁ w₂ => by
            split_ifs <;> [exact sComplProj_add p _ w₁ w₂; exact sRankOne_add p _ w₁ w₂]) _ _
      simp_rw [hlin, projAt_comp hu]
      rw [show (Finset.univ.filter fun S : Finset BlkIdx => S.card ≤ min d₁ d₂) =
        (Finset.univ.filter fun S : Finset BlkIdx => S.card ≤ d₁).filter (fun S => S.card ≤ d₂) by
          ext S; simp]
      have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset BlkIdx => S.card ≤ d₁),
          (∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx => T.card ≤ d₂),
            if S = T then projAt u S x else 0) =
          if S.card ≤ d₂ then projAt u S x else 0 := fun S _ => by
        by_cases hSd2 : S.card ≤ d₂
        · rw [ite_eq_left hSd2,
            Finset.sum_eq_single_of_mem S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSd2⟩)
            (fun T _ hTS => ite_eq_right (Ne.symm hTS)), ite_eq_left rfl]
        · rw [ite_eq_right hSd2]
          exact Finset.sum_eq_zero fun T hT => by
            rw [ite_eq_right (fun h => hSd2 (by rw [h]; exact (Finset.mem_filter.mp hT).2))]
      calc ∑ S ∈ Finset.univ.filter (fun S : Finset BlkIdx => S.card ≤ d₁),
              ∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx => T.card ≤ d₂),
                (if S = T then projAt u S x else 0)
          = ∑ S ∈ Finset.univ.filter (fun S : Finset BlkIdx => S.card ≤ d₁),
              if S.card ≤ d₂ then projAt u S x else 0 := Finset.sum_congr rfl h1
        _ = ∑ S ∈ (Finset.univ.filter fun S : Finset BlkIdx => S.card ≤ d₁).filter (fun S =>
          S.card ≤ d₂),
              projAt u S x := (Finset.sum_filter ..).symm
    have hT_sa : ∀ x y, pInner (α := BlkSpace) (T_op x) y = pInner (α := BlkSpace) x (T_op y) := by
      intro x y; dsimp only [T_op]
      refine foldr_liftSite_self_adj_nodup Finset.univ.toList (Finset.nodup_toList _) _
        (fun p c u => by rw [matOp_smul, smul_sub, smul_comm c])
        (fun p u₁ u₂ => by rw [matOp_add, smul_add]; abel)
        (fun p u₁ u₂ => by
          rw [hsInner_sub_l, sInner_sub_right, sInner_smul_left, sInner_smul_right,
            Complex.star_def, Complex.conj_ofReal, matOp_self_adj p (hA_contr p).symm]) x y
    have hgn_le1 : pNorm (α := BlkSpace) gBlk ≤ 1 := by
      have := pNormSq_le_one_of_norm_le_one (f := gBlk) fun y => by
        change ‖(g (pack.symm y) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (hg0 _)]; exact hg1 _
      rw [← pNorm_sq] at this; nlinarith [pNorm_nonneg gBlk]
    -- Split into Case 1 (`‖P(v, 8d) g‖ < 2^(-d/2-2)`) and Case 2 (`‖P(v, 8d) g‖ ≥ 2^(-d/2-2)`)
    by_cases hqual : qualPhase v
    · -- Case 2: `v` is covered by some `U j`, giving `S(v) ≤ 2 + 2 s_dist`!
      obtain ⟨j, hj_dist⟩ := hU_cover v hqual
      have hS_v_le : S_energy v ≤ 2 + 2 * (s_dist : ℝ) := by
        have htri_p : ∀ p : BlkIdx,
            (sInner (α := BlkSpace) p (liftPhase v p) (matOp p (A_blk p) (liftPhase v p))).re ≤
            2 * (sInner (α :=
              BlkSpace) p (liftPhase (U j) p) (matOp p (A_blk p) (liftPhase (U j) p))).re +
            2 * (1 - ‖sInner (α := BlkSpace) p (liftPhase (U j) p) (liftPhase v p)‖ ^ 2) := by
          intro p
          set vp := liftPhase v p; set up := liftPhase (U j) p
          set c := sInner (α := BlkSpace) p up vp
          set r := sComplProj p up vp
          have hv_eq : vp = c • up + r := by unfold r sComplProj sRankOne c; abel
          have hsub := (hA_contr p).quad_nonneg (c • up - r)
          have hadd_eq : vp = c • up + r := hv_eq
          have hlin_a : ∀ x y, matOp p (A_blk p) (x + y) =
            matOp p (A_blk p) x + matOp p (A_blk p) y :=
            fun x y => matOp_add p _ x y
          have hlin_s : ∀ (a : ℂ) x, matOp p (A_blk p) (a • x) = a • matOp p (A_blk p) x :=
            fun a x => matOp_smul p _ a x
          have hq_exp : (sInner (α := BlkSpace) p vp (matOp p (A_blk p) vp)).re ≤
              2 * (sInner (α := BlkSpace) p (c • up) (matOp p (A_blk p) (c • up))).re +
              2 * (sInner (α := BlkSpace) p r (matOp p (A_blk p) r)).re := by
            have h1 := (hA_contr p).quad_nonneg (c • up - r)
            have hq_sub : ∀ x y, (sInner (α := BlkSpace) p (x - y) (matOp p (A_blk p) (x - y))).re =
                (sInner p x (matOp p (A_blk p) x)).re + (sInner p y (matOp p (A_blk p) y)).re -
                2 * (sInner p x (matOp p (A_blk p) y)).re := fun x y => by
              have hls : matOp p (A_blk p) (x - y) = matOp p (A_blk p) x - matOp p (A_blk p) y := by
                funext s; unfold matOp; simp [mul_sub, Finset.sum_sub_distrib]
              rw [hls, hsInner_sub_l, sInner_sub_right, sInner_sub_right]
              have hs : (sInner p y (matOp p (A_blk p) x)).re =
                (sInner p x (matOp p (A_blk p) y)).re := by
                rw [← sInner_conj_symm p (matOp p (A_blk p) x) y,
                  matOp_self_adj p (hA_contr p).symm,
                  Complex.star_def, Complex.conj_re]
              simp only [Complex.sub_re]; linarith
            have hq_add : ∀ x y, (sInner (α := BlkSpace) p (x + y) (matOp p (A_blk p) (x + y))).re =
                (sInner p x (matOp p (A_blk p) x)).re + (sInner p y (matOp p (A_blk p) y)).re +
                2 * (sInner p x (matOp p (A_blk p) y)).re := fun x y => by
              rw [hlin_a, hsInner_add_l, sInner_add_right, sInner_add_right]
              have hs : (sInner p y (matOp p (A_blk p) x)).re =
                (sInner p x (matOp p (A_blk p) y)).re := by
                rw [← sInner_conj_symm p (matOp p (A_blk p) x) y,
                  matOp_self_adj p (hA_contr p).symm,
                  Complex.star_def, Complex.conj_re]
              simp only [Complex.add_re]; linarith
            rw [hv_eq, hq_add]; linarith [hq_sub (c • up) r]
          have hc_le1 : ‖c‖ ^ 2 ≤ 1 := by
            have hd := sNormSq_decomp p (hlift_unit (U j) (hU_unit j) p) vp
            rw [hlift_unit v hv_unit p] at hd
            have hro : sNormSq p (sRankOne p up vp) = ‖c‖ ^ 2 := by
              unfold sRankOne; rw [sNormSq_smul, hlift_unit (U j) (hU_unit j) p, mul_one]
            linarith [sNormSq_nonneg p r]
          have hr_eq : sNormSq p r = 1 - ‖c‖ ^ 2 := by
            have hd := sNormSq_decomp p (hlift_unit (U j) (hU_unit j) p) vp
            rw [hlift_unit v hv_unit p] at hd
            have hro : sNormSq p (sRankOne p up vp) = ‖c‖ ^ 2 := by
              unfold sRankOne; rw [sNormSq_smul, hlift_unit (U j) (hU_unit j) p, mul_one]
            linarith
          have hcu : (sInner (α := BlkSpace) p (c • up) (matOp p (A_blk p) (c • up))).re ≤
              (sInner (α := BlkSpace) p up (matOp p (A_blk p) up)).re := by
            rw [hlin_s, sInner_smul_left, sInner_smul_right, ← mul_assoc, Complex.star_def,
              mul_comm (starRingEnd ℂ c), Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.re_ofReal_mul]
            nlinarith [(hA_contr p).quad_nonneg up]
          have hru := (hA_contr p).quad_le r
          linarith
        calc S_energy v ≤ ∑ p : BlkIdx,
              (2 * (sInner (α :=
                BlkSpace) p (liftPhase (U j) p) (matOp p (A_blk p) (liftPhase (U j) p))).re +
               2 * (1 - ‖sInner (α := BlkSpace) p (liftPhase (U j) p) (liftPhase v p)‖ ^ 2)) :=
              Finset.sum_le_sum fun p _ => htri_p p
          _ = 2 * S_energy (U j) + 2 * prodDist (α := BlkSpace) (liftPhase (U j)) (liftPhase v) :=
            by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
          _ = 2 * S_energy (U j) + 2 * prodDist (α := BlkSpace) (liftPhase v) (liftPhase (U j)) :=
            by
              congr 2; exact Finset.sum_congr rfl fun p _ => by
                rw [← sInner_conj_symm p (liftPhase v p) (liftPhase (U j) p), Complex.star_def,
                  Complex.norm_conj]
          _ ≤ 2 + 2 * (s_dist : ℝ) := by linarith [hS_U_le j, hj_dist]
      -- Bound `‖P(v, d)(g - T g)‖ = ‖(Id - T) P(v, d) g‖ ≤ √(λ (4 + 4 s_dist + 2 d)) < 2^(-d/2)`!
      have hopt_bd : pNorm (α := BlkSpace) (degProj (liftPhase v) d (gBlk - T_op gBlk)) ≤
          Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) := by
        set z := degProj (liftPhase v) d (gBlk - T_op gBlk)
        have hz_fix : degProj (liftPhase v) d z = z := degProj_idem (hlift_unit v hv_unit) d _
        have hsq : pNormSq (α := BlkSpace) z ≤
            pNorm (α := BlkSpace) (z - T_op z) * pNorm (α := BlkSpace) gBlk := by
          calc pNormSq (α := BlkSpace) z
              = (pInner (α := BlkSpace) z (gBlk - T_op gBlk)).re := by
                have h1 : (pNormSq (α := BlkSpace) z : ℂ) = pInner (α :=
                  BlkSpace) z (gBlk - T_op gBlk) := by
                  rw [← pInner_self, ← degProj_self_adj (liftPhase v) d z (gBlk - T_op gBlk),
                    hz_fix]
                exact_mod_cast congrArg Complex.re h1
            _ = (pInner (α := BlkSpace) (z - T_op z) gBlk).re := by
                rw [pInner_sub_right, ← hT_sa z gBlk, hpInner_sub_l]
            _ ≤ ‖pInner (α := BlkSpace) (z - T_op z) gBlk‖ := Complex.re_le_norm _
            _ ≤ pNorm (α := BlkSpace) (z - T_op z) * pNorm (α := BlkSpace) gBlk :=
              pInner_norm_le _ _
        have hdeg_z : ∑ p : BlkIdx, pNormSq (α := BlkSpace) (siteCompl (liftPhase v) p z) ≤
            (d : ℝ) * pNormSq (α := BlkSpace) z := by
          have hv_b := hlift_unit v hv_unit
          have h1 : ∀ p : BlkIdx, pNormSq (α := BlkSpace) (siteCompl (liftPhase v) p z) =
              ∑ S ∈ Finset.univ.filter (fun S : Finset BlkIdx => p ∈ S),
                pNormSq (α := BlkSpace) (projAt (liftPhase v) S z) := fun p => by
            have hact : ∀ S : Finset BlkIdx,
                siteCompl (liftPhase v) p (projAt (liftPhase v) S z) =
                if p ∈ S then projAt (liftPhase v) S z else 0 := fun S => by
              unfold siteCompl projAt
              have hpull : ∀ (L : List BlkIdx), L.Nodup → p ∈ L → ∀ w,
                  liftSite (α := BlkSpace) p (sComplProj p (liftPhase v p))
                    (L.foldr (fun q h =>
                      liftSite q
                        (if q ∈ S then sComplProj q (liftPhase v q) else sRankOne q
                          (liftPhase v q)) h) w) =
                  if p ∈ S then
                    L.foldr (fun q h =>
                      liftSite q
                        (if q ∈ S then sComplProj q (liftPhase v q) else sRankOne q
                          (liftPhase v q)) h) w
                  else 0 := by
                intro L hnd hpL w; induction L with
                | nil => cases hpL
                | cons q L ih =>
                  simp only [List.nodup_cons] at hnd; simp only [List.foldr_cons]
                  rcases List.mem_cons.mp hpL with rfl | hpL'
                  · by_cases hpS : p ∈ S
                    · simp only [ite_eq_left hpS, liftSite_comp]
                      have hi : ∀ u, sComplProj p (liftPhase v p) (sComplProj p (liftPhase v p) u) =
                          sComplProj p (liftPhase v p) u := fun u => sComplProj_idem p (hv_b p) u
                      simp_rw [hi]
                    · simp only [ite_eq_right hpS, liftSite_comp]
                      have hz0 : ∀ u, sComplProj p (liftPhase v p) (sRankOne p (liftPhase v p) u) =
                        0 :=
                        fun u => sComplProj_rankOne p (hv_b p) u
                      funext y; simp [liftSite, hz0]
                  · rw [liftSite_comm (fun h => by
                      subst h; exact hnd.1 hpL') (sComplProj p (liftPhase v p)) _
                      (sComplProj_smul p _) (sComplProj_add p _)
                      (fun c u => by
                        by_cases hq : q ∈ S <;> simp only [hq,
                          ↓reduceIte] <;>
                            [exact sComplProj_smul q _ c u; exact sRankOne_smul q _ c u])
                      (fun u₁ u₂ => by
                        by_cases hq : q ∈ S <;> simp only [hq,
                          ↓reduceIte] <;>
                            [exact sComplProj_add q _ u₁ u₂; exact sRankOne_add q _ u₁ u₂]),
                      ih hnd.2 hpL']
                    split_ifs with hpS
                    · rfl
                    · funext y; unfold liftSite
                      have h0 : (fun s : BlkSpace q =>
                        (0 : ((r : BlkIdx) → BlkSpace r) → ℂ) (Function.update y q s)) = 0 := rfl
                      have hsm := sComplProj_smul q (liftPhase v q) 0 0
                      simp only [zero_smul] at hsm
                      exact (congrArg (fun f =>
                        f (y q)) (congrArg (sComplProj q (liftPhase v q)) h0)).trans
                          (congrFun hsm (y q))
                    · rfl
                    · funext y; unfold liftSite
                      have h0 : (fun s : BlkSpace q =>
                        (0 : ((r : BlkIdx) → BlkSpace r) → ℂ) (Function.update y q s)) = 0 := rfl
                      have hsm := sRankOne_smul q (liftPhase v q) 0 0
                      simp only [zero_smul] at hsm
                      exact (congrArg (fun f =>
                        f (y q)) (congrArg (sRankOne q (liftPhase v q)) h0)).trans
                          (congrFun hsm (y q))
              exact hpull Finset.univ.toList (Finset.nodup_toList _)
                (Finset.mem_toList.mpr (Finset.mem_univ _)) z
            have hlin : siteCompl (liftPhase v) p z =
                ∑ S ∈ Finset.univ.filter (fun S : Finset BlkIdx =>
                  p ∈ S), projAt (liftPhase v) S z := by
              conv_lhs => rw [← sum_projAt_eq (liftPhase v) z]
              unfold siteCompl
              have hsc_sum : ∀ (S₀ : Finset (Finset BlkIdx)) (g₀ : Finset BlkIdx →
                ((r : BlkIdx) → BlkSpace r) → ℂ),
                  liftSite (α := BlkSpace) p (sComplProj p (liftPhase v p)) (∑ S ∈ S₀, g₀ S) =
                  ∑ S ∈ S₀, liftSite (α := BlkSpace) p (sComplProj p (liftPhase v p)) (g₀ S) := by
                intro S₀ g₀; induction S₀ using Finset.induction with
                | empty =>
                  funext y; unfold liftSite
                  have h0 : (fun s : BlkSpace p =>
                    (0 : ((r : BlkIdx) → BlkSpace r) → ℂ) (Function.update y p s)) = 0 := rfl
                  simp only [Finset.sum_empty]; rw [h0]
                  have := sComplProj_smul p (liftPhase v p) 0 0; simpa using congrFun this (y p)
                | insert a s ha ih =>
                  simp only [Finset.sum_insert ha]; funext y; unfold liftSite
                  have hadd : (fun s' : BlkSpace p =>
                    (g₀ a + ∑ b ∈ s, g₀ b) (Function.update y p s')) =
                      (fun s' => g₀ a (Function.update y p s')) + (fun s' =>
                        (∑ b ∈ s, g₀ b) (Function.update y p s')) := rfl
                  rw [hadd, sComplProj_add]; exact congrArg (_ + ·) (congrFun ih y)
              rw [hsc_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun S _ => hact S
            rw [hlin]
            exact pNormSq_sum_orth _ _ fun S _ T _ hST => projAt_orth hv_b hST z z
          simp_rw [h1]
          have hswap : ∑ p : BlkIdx, ∑ S ∈ Finset.univ.filter (fun S : Finset BlkIdx => p ∈ S),
              pNormSq (α := BlkSpace) (projAt (liftPhase v) S z) =
              ∑ S : Finset BlkIdx, (S.card : ℝ) * pNormSq (α :=
                BlkSpace) (projAt (liftPhase v) S z) := by
            have hl : ∀ p : BlkIdx, ∑ S ∈ Finset.univ.filter (fun S : Finset BlkIdx => p ∈ S),
                pNormSq (projAt (liftPhase v) S z) =
                ∑ S : Finset BlkIdx, if p ∈ S then pNormSq (projAt (liftPhase v) S z) else 0 :=
              fun p => Finset.sum_filter _ _
            simp_rw [hl]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => by
              rw [← Finset.sum_filter, show Finset.univ.filter (fun p => p ∈ S) = S by ext p; simp,
                Finset.sum_const, nsmul_eq_mul]
          rw [hswap]
          have hz_high : ∀ S : Finset BlkIdx, d < S.card → projAt (liftPhase v) S z = 0 :=
            fun S hSd => by
            have hz_exp : projAt (liftPhase v) S z =
                projAt (liftPhase v) S (degProj (liftPhase v) d z) := by rw [hz_fix]
            rw [hz_exp]; unfold degProj
            rw [show projAt (liftPhase v) S (∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx =>
              T.card ≤ d),
              projAt (liftPhase v) T z) =
              ∑ T ∈ Finset.univ.filter (fun T : Finset BlkIdx => T.card ≤ d),
                projAt (liftPhase v) S (projAt (liftPhase v) T z) by
                unfold projAt
                exact foldr_liftSite_sum Finset.univ.toList _
                  (fun p c u => by
                    split_ifs <;> [exact sComplProj_smul p _ c u; exact sRankOne_smul p _ c u])
                  (fun p u₁ u₂ => by
                    split_ifs <;> [exact sComplProj_add p _ u₁ u₂; exact sRankOne_add p _ u₁ u₂]) _
                      _]
            exact Finset.sum_eq_zero fun T hT => by
              rw [projAt_comp hv_b, ite_eq_right (by
                have hTd := (Finset.mem_filter.mp hT).2; intro h; rw [h] at hSd; omega)]
          calc ∑ S : Finset BlkIdx, (S.card : ℝ) * pNormSq (projAt (liftPhase v) S z)
              ≤ ∑ S : Finset BlkIdx, (d : ℝ) * pNormSq (projAt (liftPhase v) S z) :=
                Finset.sum_le_sum fun S _ => by
                  by_cases hSd : S.card ≤ d
                  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSd) (pNormSq_nonneg _)
                  · rw [hz_high S (by omega)]; simp [pNormSq]
            _ = (d : ℝ) * pNormSq z := by rw [← Finset.mul_sum, pNormSq_eq_sum_projAt hv_b z]
        have hAT := normSq_sub_tensor_le (α := BlkSpace) A_blk hA_contr hlam0 (by linarith) z
        have hE_z :=
          sum_quad_le_two_S_add_deg (α := BlkSpace) (hlift_unit v hv_unit) A_blk hA_contr z
        have hz_sub_sq : pNormSq (α := BlkSpace) (z - T_op z) ≤
            lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ)) * pNormSq (α := BlkSpace) z := by
          have : 2 * S_energy v * pNormSq z + 2 * ∑ p : BlkIdx,
            pNormSq (siteCompl (liftPhase v) p z) ≤
              (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ)) * pNormSq z := by
            nlinarith [pNormSq_nonneg z]
          exact hAT.trans (by nlinarith)
        have hz_sub : pNorm (α := BlkSpace) (z - T_op z) ≤
            Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) * pNorm (α := BlkSpace) z := by
          have hrad_nn : 0 ≤ lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ)) := by positivity
          rw [← pNorm_sq, ← pNorm_sq z] at hz_sub_sq
          have hrhs_sq : (Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) * pNorm z) ^ 2 =
              lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ)) * pNorm z ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hrad_nn]
          have hsq_le : pNorm (α := BlkSpace) (z - T_op z) ^ 2 ≤
              (Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) * pNorm z) ^ 2 := by
            rw [hrhs_sq]; exact hz_sub_sq
          have hr_nn : 0 ≤ Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) * pNorm z :=
            mul_nonneg (Real.sqrt_nonneg _) (pNorm_nonneg z)
          nlinarith only [hsq_le, pNorm_nonneg (z - T_op z), hr_nn]
        rw [← pNorm_sq] at hsq
        have hmul : pNorm z ^ 2 ≤
          Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) * pNorm z := by
          calc pNorm z ^ 2 ≤ pNorm (z - T_op z) * pNorm gBlk := hsq
            _ ≤ (Real.sqrt _ * pNorm z) * 1 := mul_le_mul hz_sub hgn_le1 (pNorm_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) (pNorm_nonneg _))
            _ = _ := mul_one _
        by_cases hzz : pNorm z = 0
        · rw [hzz]; positivity
        · nlinarith [lt_of_le_of_ne (pNorm_nonneg z) (Ne.symm hzz)]
      have hsmall_rad : Real.sqrt (lam * (4 + 4 * (s_dist : ℝ) + 2 * (d : ℝ))) <
        (2 : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_lt' (by positivity)]
        have hrhs : ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(d : ℤ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [show (-(d : ℝ) / 2 * ((2 : ℕ) : ℝ)) = (-(d : ℝ)) by push_cast; ring]
          rw [← Real.rpow_intCast (2 : ℝ) (-(d : ℤ))]; congr 1; push_cast; rfl
        rw [hrhs]; dsimp only [lam, s_dist]
        have hfactor : (2 : ℝ) ^ (-(2 * (d : ℤ))) = (2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ d)⁻¹ := by
          rw [← zpow_natCast (2 : ℝ) d, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        rw [hfactor, mul_assoc]
        have hlt1 : ((2 : ℝ) ^ d)⁻¹ * (4 + 4 * ((1024 * d : ℕ) : ℝ) + 2 * (d : ℝ)) < 1 := by
          rw [inv_mul_lt_one₀ (by positivity)]
          have hpow : (4 : ℝ) + 4098 * (d : ℝ) < (2 : ℝ) ^ d := by
            exact_mod_cast linear_lt_two_pow hd20
          push_cast; linarith only [hpow]
        exact (mul_lt_mul_of_pos_left hlt1 (by positivity)).trans_eq (mul_one _)
      linarith
    · -- Case 1: `‖P(v, 8d) g‖ < 2^(-d/2-2)` → contradiction via `norm_high_deg_tensor_contr`!
      have hlow_g : pNorm (α :=
        BlkSpace) (degProj (liftPhase v) (8 * d) gBlk) < (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) := by
        by_contra hge'; push Not at hge'; exact hqual ⟨hv_unit, hge'⟩
      have hhigh := norm_high_deg_tensor_contr (α := BlkSpace) (hlift_unit v hv_unit)
        A_blk hA_contr hlam0 hlam1 d (degProj (liftPhase v) d (gBlk - T_op gBlk))
      -- Bound `‖P(v, d)(g - T g)‖ ≤ 2^(-d/2-1) + 2^(-4d) * 3^(d/2) < 2^(-d/2)`!
      set z := degProj (liftPhase v) d (gBlk - T_op gBlk)
      have hz_fix : degProj (liftPhase v) d z = z := degProj_idem (hlift_unit v hv_unit) d _
      have hP8d : ∀ x, degProj (liftPhase v) d x =
        degProj (liftPhase v) d (degProj (liftPhase v) (8 * d) x) :=
        fun x => by
          have := hdegProj_comp_l (liftPhase v) (hlift_unit v hv_unit) d (8 * d) x
          simpa [Nat.min_eq_left (by omega : d ≤ 8 * d)] using this.symm
      have hPg_d : pNorm (α := BlkSpace) (degProj (liftPhase v) d gBlk) ≤
          (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) := by
        rw [hP8d gBlk]; exact (pNorm_degProj_le (hlift_unit v hv_unit) d _).trans hlow_g.le
      have hPTg_d : pNorm (α := BlkSpace) (degProj (liftPhase v) d (T_op gBlk)) ≤
          (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) + (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2) := by
        set u := degProj (liftPhase v) d (T_op gBlk)
        have hsq : pNormSq (α := BlkSpace) u ≤
            pNorm u *
              ((2 : ℝ) ^ (-(d : ℝ) / 2 - 2) +
                (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2)) := by
          have hsplit_g : gBlk =
            degProj (liftPhase v) (8 * d) gBlk + (gBlk - degProj (liftPhase v) (8 * d) gBlk) := by
              abel
          calc pNormSq (α := BlkSpace) u
              = (pInner (α := BlkSpace) (T_op u) gBlk).re := by
                rw [hT_sa u gBlk]
                have h1 : (pNormSq (α := BlkSpace) u : ℂ) = pInner (α := BlkSpace) u (T_op gBlk) :=
                  by
                  rw [← pInner_self, ← degProj_self_adj (liftPhase v) d u (T_op gBlk),
                    degProj_idem (hlift_unit v hv_unit) d (T_op gBlk)]
                exact_mod_cast congrArg Complex.re h1
            _ = (pInner (α := BlkSpace) (T_op u) (degProj (liftPhase v) (8 * d) gBlk)).re +
                (pInner (α :=
                  BlkSpace) (T_op u - degProj (liftPhase v) (8 * d) (T_op u)) gBlk).re := by
                conv_lhs => rw [hsplit_g]
                rw [pInner_add_right, Complex.add_re]; congr 1
                have horth2 : pInner (α :=
                  BlkSpace) (T_op u - degProj (liftPhase v) (8 * d) (T_op u))
                    (degProj (liftPhase v) (8 * d) gBlk) = 0 := by
                  rw [hpInner_sub_l, ← degProj_self_adj (liftPhase v) (8 * d),
                    ← degProj_self_adj (liftPhase v) (8 * d), degProj_idem (hlift_unit v hv_unit),
                      sub_self]
                have hrem : pInner (α :=
                  BlkSpace) (T_op u) (gBlk - degProj (liftPhase v) (8 * d) gBlk) =
                    pInner (α :=
                      BlkSpace) (T_op u - degProj (liftPhase v) (8 * d) (T_op u)) gBlk := by
                  calc pInner (α := BlkSpace) (T_op u) (gBlk - degProj (liftPhase v) (8 * d) gBlk)
                      = pInner (α := BlkSpace) (T_op u) gBlk -
                        pInner (α := BlkSpace) (T_op u) (degProj (liftPhase v) (8 * d) gBlk) :=
                        pInner_sub_right ..
                    _ = pInner (α := BlkSpace) (T_op u) gBlk -
                        pInner (α := BlkSpace) (degProj (liftPhase v) (8 * d) (T_op u)) gBlk := by
                        rw [degProj_self_adj]
                    _ = pInner (α :=
                      BlkSpace) (T_op u - degProj (liftPhase v) (8 * d) (T_op u)) gBlk :=
                        (hpInner_sub_l ..).symm
                exact congrArg Complex.re hrem
            _ ≤ pNorm (T_op u) * pNorm (degProj (liftPhase v) (8 * d) gBlk) +
                pNorm (T_op u - degProj (liftPhase v) (8 * d) (T_op u)) * pNorm gBlk :=
                add_le_add ((Complex.re_le_norm _).trans (pInner_norm_le _ _))
                  ((Complex.re_le_norm _).trans (pInner_norm_le _ _))
            _ ≤ pNorm u * (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) +
                ((2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2) * pNorm u) * 1 := by
                have hTu_le : pNorm (T_op u) ≤ pNorm u := by
                  have hsq_t : pNormSq (T_op u) ≤ pNormSq u := by
                    have hsite_c : ∀ (p : BlkIdx) (w : BlkSpace p → ℂ),
                        sNormSq (α := BlkSpace) p (w - (lam : ℂ) • matOp p (A_blk p) w) ≤
                        1 * sNormSq (α := BlkSpace) p w := fun p w => by
                      rw [one_mul]
                      have hlin : matOp p (A_blk p) w = matOp p (A_blk p) w := rfl
                      have hq0 := (hA_contr p).quad_nonneg w
                      have hns := (hA_contr p).normSq_le_quad w
                      rw [hsNormSq_sub_l, sInner_smul_right, Complex.re_ofReal_mul, sNormSq_smul,
                        Complex.norm_real, Real.norm_of_nonneg hlam0]
                      have h1 : lam ^ 2 * sNormSq (α := BlkSpace) p (matOp p (A_blk p) w) ≤
                          lam ^ 2 * (sInner (α := BlkSpace) p w (matOp p (A_blk p) w)).re :=
                        mul_le_mul_of_nonneg_left hns (sq_nonneg lam)
                      have h2 : 0 ≤ lam * (2 - lam) * (sInner (α :=
                        BlkSpace) p w (matOp p (A_blk p) w)).re :=
                        mul_nonneg (mul_nonneg hlam0 (by linarith only [hlam1])) hq0
                      linarith only [h1, h2]
                    exact foldr_liftSite_contract Finset.univ.toList
                      (fun p w => w - (lam : ℂ) • matOp p (A_blk p) w)
                      (fun _ => 1) (fun _ => zero_le_one) hsite_c u |>.trans_eq (by simp)
                  rw [← pNorm_sq, ← pNorm_sq u] at hsq_t
                  nlinarith [pNorm_nonneg (T_op u), pNorm_nonneg u]
                have hhh := norm_high_deg_tensor_contr (α := BlkSpace) (hlift_unit v hv_unit)
                  A_blk hA_contr hlam0 hlam1 d u
                rw [degProj_idem (hlift_unit v hv_unit) d (T_op gBlk)] at hhh
                exact add_le_add (mul_le_mul hTu_le hlow_g.le (pNorm_nonneg _) (pNorm_nonneg _))
                  (mul_le_mul hhh hgn_le1 (pNorm_nonneg _) (mul_nonneg (by
                    positivity) (pNorm_nonneg _)))
            _ = _ := by ring
        rw [← pNorm_sq] at hsq
        by_cases hu0 : pNorm u = 0
        · rw [hu0]; positivity
        · nlinarith [lt_of_le_of_ne (pNorm_nonneg u) (Ne.symm hu0)]
      have htri : pNorm (α := BlkSpace) (degProj (liftPhase v) d (gBlk - T_op gBlk)) ≤
          2 * (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) +
            (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2) := by
        rw [hP_sub_add]
        have := pNorm_sub_le (degProj (liftPhase v) d gBlk) (degProj (liftPhase v) d (T_op gBlk))
        linarith
      have hnum : 2 * (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) +
            (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2) <
          (2 : ℝ) ^ (-(d : ℝ) / 2) := by
        have hd10R : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge10
        have h2pos : (0 : ℝ) < 2 := by norm_num
        have h12 : (1 : ℝ) < 2 := by norm_num
        have hhalf : (2 : ℝ) ^ (-(d : ℝ) / 2) / 2 = (2 : ℝ) ^ (-(d : ℝ) / 2 - 1) := by
          rw [Real.rpow_sub h2pos, Real.rpow_one]
        have h1 : 2 * (2 : ℝ) ^ (-(d : ℝ) / 2 - 2) = (2 : ℝ) ^ (-(d : ℝ) / 2) / 2 := by
          rw [show -(d : ℝ) / 2 - 2 = -(d : ℝ) / 2 - 1 - 1 by ring, Real.rpow_sub h2pos _ 1,
            Real.rpow_one, hhalf]
          ring
        have h2 : (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2) <
          (2 : ℝ) ^ (-(d : ℝ) / 2) / 2 := by
          rw [hhalf]
          have h34 : (3 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ (d : ℝ) := by
            calc (3 : ℝ) ^ ((d : ℝ) / 2) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) :=
                  Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith only [hd10R])
              _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((d : ℝ) / 2) := by congr 1; norm_num
              _ = (2 : ℝ) ^ (d : ℝ) := by rw [← Real.rpow_mul h2pos.le]; congr 1; ring
          calc (2 : ℝ) ^ (-(4 * (d : ℝ))) * (3 : ℝ) ^ ((d : ℝ) / 2)
              ≤ (2 : ℝ) ^ (-(4 * (d : ℝ))) * (2 : ℝ) ^ (d : ℝ) :=
                mul_le_mul_of_nonneg_left h34 (Real.rpow_nonneg h2pos.le _)
            _ = (2 : ℝ) ^ (-(3 * (d : ℝ))) := by rw [← Real.rpow_add h2pos]; congr 1; ring
            _ < (2 : ℝ) ^ (-(d : ℝ) / 2 - 1) :=
                Real.rpow_lt_rpow_of_exponent_lt h12 (by linarith only [hd10R])
        linarith only [h1, h2]
      linarith
  -- Chernoff truncation of `T` to `B`
  -- Parameters: `μ = b * λ / P_R R`
  set μ : ℝ := (b : ℝ) * lam / (P_R R : ℝ) with hμ_def
  -- Build the truncated operator `B` from independent per-block choices of `(active, copy_dirs)`
  -- Each block `jb : Fin b` chooses either `none` (identity, weight `1 - λ`) or `some D`
  -- (activate `BK jb` and pick a copy whose direction family is `D`, weight `λ * ∑_{C.dirs = D}
  -- w(C)`).
  let Opt : Type := Option (Finset (Finset (Fin N)))
  let isBigOpt : Opt → Prop := fun o => match o with
    | none => False
    | some D => N ≤ D.card * P_R R
  let bigCount : (Fin b → Opt) → ℕ := fun c =>
    (Finset.univ.filter fun jb : Fin b => isBigOpt (c jb)).card
  let isLarge : (Fin b → Opt) → Prop := fun c => μ / 2 ≤ (bigCount c : ℝ)
  -- Per-block finite support of `Opt` (all `none` plus all `some D` with `D` occurring in `BK jb`)
  let blockOpts : Fin b → Finset Opt := fun jb =>
    insert none ((Finset.univ : Finset (Fin N → ZMod 3)).biUnion fun w =>
      ((BK jb).copies w).image fun C => some C.dirs)
  let optW : ∀ (jb : Fin b), (Fin N → ZMod 3) → Opt → ℝ := fun jb w o =>
    match o with
    | none => 1 - lam
    | some D => lam * ∑ C ∈ ((BK jb).copies w).filter (fun C => C.dirs = D), (BK jb).weight w C
  let optK : ∀ (jb : Fin b), (Fin N → ZMod 3) → (Fin N → ZMod 3) → Opt → ℝ := fun jb w₁ w₂ o =>
    match o with
    | none => (1 - lam) * (if w₁ = w₂ then 1 else 0)
    | some D => lam * ∑ C ∈ ((BK jb).copies w₁).filter (fun C => C.dirs = D),
        (BK jb).weight w₁ C * (if w₂ ∈ (BK jb).goodSet w₁ C then C.pointMass w₂ else 0)
  let validD : Finset (Finset (Fin N)) → Prop := fun D =>
    (∀ e ∈ D, e.Nonempty) ∧ (D : Set (Finset (Fin N))).PairwiseDisjoint id
  have hoptW_nn : ∀ jb w o, 0 ≤ optW jb w o := fun jb w o => by
    cases o with
    | none => dsimp only [optW]; linarith
    | some D => exact mul_nonneg hlam0 (Finset.sum_nonneg fun C _ => (BK jb).weight_nonneg w C)
  have hoptK_nn : ∀ jb w₁ w₂ o, 0 ≤ optK jb w₁ w₂ o := fun jb w₁ w₂ o => by
    cases o with
    | none => dsimp only [optK]; split_ifs <;> linarith
    | some D => exact mul_nonneg hlam0 (Finset.sum_nonneg fun C _ =>
        mul_nonneg ((BK jb).weight_nonneg w₁ C) (ite_nonneg (C.pointMass_nonneg w₂) le_rfl))
  have hoptW_sum : ∀ jb w, ∑ o ∈ blockOpts jb, optW jb w o = 1 := fun jb w => by
    dsimp only [blockOpts]
    rw [Finset.sum_insert (by simp)]
    have hnone : optW jb w none = 1 - lam := rfl
    have hsome : ∑ o ∈ (Finset.univ.biUnion fun w' => ((BK jb).copies w').image fun C =>
      some C.dirs),
        optW jb w o = lam := by
      have hsub : ((BK jb).copies w).image (fun C => some C.dirs) ⊆
          (Finset.univ.biUnion fun w' => ((BK jb).copies w').image fun C => some C.dirs) :=
        Finset.subset_biUnion_of_mem (fun w' => ((BK jb).copies w').image fun C =>
          some C.dirs) (Finset.mem_univ w)
      have hzero : ∀ o ∈ (Finset.univ.biUnion fun w' => ((BK jb).copies w').image fun C =>
        some C.dirs),
          o ∉ ((BK jb).copies w).image (fun C => some C.dirs) → optW jb w o = 0 := by
        intro o ho hnot
        obtain ⟨_, _, ho'⟩ := Finset.mem_biUnion.mp ho
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp ho'
        dsimp only [optW]
        have hemp : ((BK jb).copies w).filter (fun C' => C'.dirs = C.dirs) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun C' hC' heq => hnot
            (Finset.mem_image.mpr ⟨C', hC', congrArg some heq⟩)
        rw [hemp]; simp
      rw [← Finset.sum_subset hsub hzero, ← Finset.sum_coe_sort]
      have hpart : ∑ o ∈ ((BK jb).copies w).image (fun C => some C.dirs), optW jb w o =
          lam * ∑ D ∈ ((BK jb).copies w).image Copy.dirs,
            ∑ C ∈ ((BK jb).copies w).filter (fun C => C.dirs = D), (BK jb).weight w C := by
        rw [Finset.mul_sum, show ((BK jb).copies w).image (fun C => some C.dirs) =
          (((BK jb).copies w).image Copy.dirs).image some by rw [Finset.image_image]; rfl]
        rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      rw [show ∑ o : ↥(((BK jb).copies w).image fun C => some C.dirs), optW jb w o.1 =
        ∑ o ∈ ((BK jb).copies w).image fun C =>
          some C.dirs, optW jb w o from Finset.sum_coe_sort _ _,
        hpart]
      have hbi := Finset.sum_biUnion (s := ((BK jb).copies w).image Copy.dirs)
        (t := fun D => ((BK jb).copies w).filter fun C => C.dirs = D)
        (f := fun C => (BK jb).weight w C)
        (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have heq_u : (((BK jb).copies w).image Copy.dirs).biUnion
          (fun D => ((BK jb).copies w).filter fun C => C.dirs = D) = (BK jb).copies w := by
        ext C; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hC, _⟩ => hC, fun hC => ⟨C.dirs, ⟨C, hC, rfl⟩, hC, rfl⟩⟩
      rw [← hbi, heq_u, (BK jb).weight_sum w, mul_one]
    rw [hnone, hsome]; ring
  have hoptK_sum : ∀ jb w₁ w₂, ∑ o ∈ blockOpts jb, optK jb w₁ w₂ o =
    T_blk_mat (Sum.inl jb) w₁ w₂ := by
    intro jb w₁ w₂; rw [hT_blk_eq (Sum.inl jb) w₁ w₂]; dsimp only [blockOpts, K_blk]
    rw [Finset.sum_insert (by simp)]
    congr 1
    have hsub : ((BK jb).copies w₁).image (fun C => some C.dirs) ⊆
        (Finset.univ.biUnion fun w' => ((BK jb).copies w').image fun C => some C.dirs) :=
      Finset.subset_biUnion_of_mem (fun w' => ((BK jb).copies w').image fun C =>
        some C.dirs) (Finset.mem_univ w₁)
    have hzero : ∀ o ∈ (Finset.univ.biUnion fun w' => ((BK jb).copies w').image fun C =>
      some C.dirs),
        o ∉ ((BK jb).copies w₁).image (fun C => some C.dirs) → optK jb w₁ w₂ o = 0 := by
      intro o ho hnot
      obtain ⟨_, _, ho'⟩ := Finset.mem_biUnion.mp ho
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp ho'
      dsimp only [optK]
      have hemp : ((BK jb).copies w₁).filter (fun C' => C'.dirs = C.dirs) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun C' hC' heq => hnot
          (Finset.mem_image.mpr ⟨C', hC', congrArg some heq⟩)
      rw [hemp]; simp
    rw [← Finset.sum_subset hsub hzero, show ((BK jb).copies w₁).image (fun C => some C.dirs) =
      (((BK jb).copies w₁).image Copy.dirs).image some by rw [Finset.image_image]; rfl,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    change ∑ D ∈ ((BK jb).copies w₁).image Copy.dirs,
        lam * ∑ C ∈ ((BK jb).copies w₁).filter (fun C => C.dirs = D),
          (BK jb).weight w₁ C * (if w₂ ∈ (BK jb).goodSet w₁ C then C.pointMass w₂ else 0) =
            lam * (BK jb).K w₁ w₂
    rw [← Finset.mul_sum, (BK jb).K_eq_subcopy w₁ w₂]; congr 1
    have hbi := Finset.sum_biUnion (s := ((BK jb).copies w₁).image Copy.dirs)
      (t := fun D => ((BK jb).copies w₁).filter fun C => C.dirs = D)
      (f := fun C =>
        (BK jb).weight w₁ C * (if w₂ ∈ (BK jb).goodSet w₁ C then C.pointMass w₂ else 0))
      (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have heq_u : (((BK jb).copies w₁).image Copy.dirs).biUnion
        (fun D => ((BK jb).copies w₁).filter fun C => C.dirs = D) = (BK jb).copies w₁ := by
      ext C; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hC, _⟩ => hC, fun hC => ⟨C.dirs, ⟨C, hC, rfl⟩, hC, rfl⟩⟩
    rw [← hbi, heq_u]
  have hoptK_dom : ∀ jb w₁ w₂ o,
      optK jb w₁ w₂ o ≤ optW jb w₁ o *
        (match o with
         | none => (Copy.singleton w₁).pointMass w₂
         | some D => if h : validD D then (Copy.mk w₁ D h.1 h.2).pointMass w₂ else 0) := by
    intro jb w₁ w₂ o; cases o with
    | none =>
      dsimp only [optK, optW]
      by_cases hw : w₁ = w₂
      · subst hw
        have hc : (Copy.singleton w₁).contains w₁ := (Copy.singleton w₁).contains_base
        have hd : (Copy.singleton w₁).dim = 0 := by simp [Copy.singleton, Copy.dim]
        rw [Copy.pointMass, ite_eq_left hc, hd, ite_eq_left rfl, Nat.cast_zero, neg_zero, zpow_zero]
      · have hnc : ¬ (Copy.singleton w₁).contains w₂ := by
          rintro ⟨t, ht⟩
          have h0 : ∑ e : (Copy.singleton w₁).dirs, t e • suppStep e.1 = 0 :=
            Finset.sum_eq_zero fun e _ => absurd e.2 (by simp [Copy.singleton])
          rw [Copy.eval, h0, add_zero] at ht
          exact hw ht
        rw [Copy.pointMass, ite_eq_right hnc, ite_eq_right hw, mul_zero]
    | some D =>
      dsimp only [optK, optW]
      by_cases hC_ex : ∃ C ∈ (BK jb).copies w₁, C.dirs = D
      · obtain ⟨C₀, _, hC₀D⟩ := hC_ex
        have hvd : validD D := ⟨hC₀D ▸ C₀.nonempty, hC₀D ▸ C₀.disjoint⟩
        rw [dite_eq_left hvd, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hlam0
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun C hC => ?_
        have hCD : C.dirs = D := (Finset.mem_filter.mp hC).2
        have hpm_eq : C.pointMass w₂ = (Copy.mk w₁ D hvd.1 hvd.2).pointMass w₂ := by
          obtain ⟨t, ht⟩ := (BK jb).contains_self w₁ C (Finset.mem_filter.mp hC).1
          have hdim_eq : C.dim = (Copy.mk w₁ D hvd.1 hvd.2).dim := by simp [Copy.dim, hCD]
          have hcont_iff : C.contains w₂ ↔ (Copy.mk w₁ D hvd.1 hvd.2).contains w₂ := by
            have hsc : ∀ (S₁ S₂ : Finset (Finset (Fin N))) (h : S₁ = S₂) (f : S₁ → ZMod 3),
                ∃ g : S₂ → ZMod 3, ∑ s : S₁, f s • suppStep s.1 = ∑ s : S₂, g s • suppStep s.1 := by
              rintro S₁ _ rfl f; exact ⟨f, rfl⟩
            constructor
            · rintro ⟨t', ht'⟩
              obtain ⟨g, hg⟩ := hsc C.dirs D hCD (fun s => t' s - t s)
              refine ⟨g, ?_⟩; rw [← ht', ← ht]; unfold Copy.eval
              rw [add_assoc, ← hg, ← Finset.sum_add_distrib]
              congr 1; exact Finset.sum_congr rfl fun s _ => by rw [← add_smul, add_sub_cancel]
            · rintro ⟨t', ht'⟩
              obtain ⟨g, hg⟩ := hsc D C.dirs hCD.symm t'
              refine ⟨fun s => t s + g s, ?_⟩; rw [← ht', ← ht]; unfold Copy.eval
              simp only [add_smul, Finset.sum_add_distrib, add_assoc, hg]
          unfold Copy.pointMass; rw [hcont_iff, hdim_eq]
        refine mul_le_mul_of_nonneg_left ?_ ((BK jb).weight_nonneg w₁ C)
        split_ifs
        · exact hpm_eq.le
        · exact (Copy.mk w₁ D hvd.1 hvd.2).pointMass_nonneg w₂
      · push Not at hC_ex
        have hemp : ((BK jb).copies w₁).filter (fun C => C.dirs = D) = ∅ :=
          Finset.filter_eq_empty_iff.mpr hC_ex
        simp [hemp]
  -- Full realization set `allC := Fintype.piFinset blockOpts` and large realizations `largeC`
  let allC : Finset (Fin b → Opt) := Fintype.piFinset blockOpts
  let largeC : Finset (Fin b → Opt) := allC.filter isLarge
  let B : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ := fun x y =>
    (if ∀ i ∉ fullSites, y i = x i then 1 else 0) *
      ∑ c ∈ largeC, ∏ jb : Fin b, optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (c jb)
  have hB_le_T : ∀ x y, B x y ≤ T_mat x y := fun x y => by
    dsimp only [B, T_mat]
    rw [Fintype.prod_sum_type]
    have hrem : ∏ i : {i : Fin n // i ∉ fullSites},
      T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) (pack y (Sum.inr i)) =
        if ∀ i ∉ fullSites, y i = x i then 1 else 0 := by
      have h1 : ∀ i : {i : Fin n // i ∉ fullSites},
          T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) (pack y (Sum.inr i)) = if y i.1 =
            x i.1 then 1 else 0 :=
        fun i => by simp [T_blk_mat, A_blk, K_blk, pack, eq_comm]
      simp_rw [h1]
      split_ifs with hall
      · exact Finset.prod_eq_one fun i _ => ite_eq_left (hall i.1 i.2)
      · push Not at hall; obtain ⟨i, hi, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (ite_eq_right hne)
    rw [hrem, mul_comm]
    have hnn : 0 ≤ (if ∀ i ∉ fullSites, y i = x i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    refine mul_le_mul_of_nonneg_right ?_ hnn
    calc ∑ c ∈ largeC, ∏ jb : Fin b, optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (c jb)
        ≤ ∑ c ∈ allC, ∏ jb : Fin b, optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (c jb) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun c _ _ => Finset.prod_nonneg fun jb _ => hoptK_nn jb _ _ _
      _ = ∏ jb : Fin b, ∑ o ∈ blockOpts jb, optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) o :=
          (prod_sum_piFinset _ _).symm
      _ = ∏ jb : Fin b, T_blk_mat (Sum.inl jb) (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) :=
          Finset.prod_congr rfl fun jb _ => hoptK_sum jb _ _
  have hB_nn : ∀ x y, 0 ≤ B x y := fun x y => by
    refine mul_nonneg ?_ (Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun jb _ =>
      hoptK_nn jb _ _ _)
    split_ifs <;> norm_num
  -- Mean loss of truncation: `E(T - B)1 ≤ exp(-μ / 8) ≤ ε` by `chernoff_bernoulli_lower`!
  have hTB_loss : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, ∑ y, (T_mat x y - B x y) ≤ ε := by
    let p_blk : Fin b → ℝ := fun jb =>
      (3 : ℝ) ^ (-(N : ℤ)) * ∑ w : Fin N → ZMod 3,
        ∑ o ∈ (blockOpts jb).filter isBigOpt, optW jb w o
    have hp_lb : ∀ jb : Fin b, lam / (P_R R : ℝ) ≤ p_blk jb := fun jb => by
      have hdim := (BK jb).dim_prob
      have hge : ∀ w : Fin N → ZMod 3,
          lam * ∑ C ∈ (BK jb).copies w, (if N ≤ C.dim * P_R R then (BK jb).weight w C else 0) ≤
          ∑ o ∈ (blockOpts jb).filter isBigOpt, optW jb w o := fun w => by
        have hsub : (((BK jb).copies w).filter fun C => N ≤ C.dim * P_R R).image (fun C =>
          some C.dirs) ⊆
            (blockOpts jb).filter isBigOpt := fun o ho => by
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ho
          refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨C, (Finset.mem_filter.mp hC).1, rfl⟩⟩),
            (Finset.mem_filter.mp hC).2⟩
        calc lam * ∑ C ∈ (BK jb).copies w, (if N ≤ C.dim * P_R R then (BK jb).weight w C else 0)
            = lam * ∑ D ∈ (((BK jb).copies w).filter fun C => N ≤ C.dim * P_R R).image Copy.dirs,
                ∑ C ∈ ((BK jb).copies w).filter (fun C => C.dirs = D), (BK jb).weight w C := by
              congr 1; rw [← Finset.sum_filter]
              have hbi := Finset.sum_biUnion
                (s := (((BK jb).copies w).filter fun C => N ≤ C.dim * P_R R).image Copy.dirs)
                (t := fun D => ((BK jb).copies w).filter fun C => C.dirs = D)
                (f := fun C => (BK jb).weight w C)
                (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
              have heq_u : ((((BK jb).copies w).filter fun C =>
                N ≤ C.dim * P_R R).image Copy.dirs).biUnion
                  (fun D => ((BK jb).copies w).filter fun C => C.dirs = D) =
                  ((BK jb).copies w).filter fun C => N ≤ C.dim * P_R R := by
                ext C; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
                constructor
                · rintro ⟨D, ⟨C', ⟨_, hbig⟩, hC'D⟩, hC, hCD⟩
                  exact ⟨hC, by change N ≤ C.dirs.card * P_R R; rw [hCD, ← hC'D]; exact hbig⟩
                · rintro ⟨hC, hbig⟩; exact ⟨C.dirs, ⟨C, ⟨hC, hbig⟩, rfl⟩, hC, rfl⟩
              rw [← hbi, heq_u]
          _ = ∑ o ∈ (((BK jb).copies w).filter fun C => N ≤ C.dim * P_R R).image (fun C =>
            some C.dirs),
                optW jb w o := by
              rw [Finset.mul_sum, show (((BK jb).copies w).filter fun C =>
                N ≤ C.dim * P_R R).image (fun C => some C.dirs) =
                ((((BK jb).copies w).filter fun C =>
                  N ≤ C.dim * P_R R).image Copy.dirs).image some by
                  rw [Finset.image_image]; rfl]
              rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
          _ ≤ ∑ o ∈ (blockOpts jb).filter isBigOpt, optW jb w o :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun o _ _ => hoptW_nn jb w o
      calc lam / (P_R R : ℝ) = lam * (1 / (P_R R : ℝ)) := by ring
        _ ≤ lam * ((3 : ℝ) ^ (-(N : ℤ)) * ∑ w, ∑ C ∈ (BK jb).copies w,
              (if N ≤ C.dim * P_R R then (BK jb).weight w C else 0)) :=
            mul_le_mul_of_nonneg_left hdim hlam0
        _ = (3 : ℝ) ^ (-(N : ℤ)) * ∑ w, lam * ∑ C ∈ (BK jb).copies w,
              (if N ≤ C.dim * P_R R then (BK jb).weight w C else 0) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ p_blk jb := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hge w) (by
          positivity)
    have hp0 : ∀ jb ∈ (Finset.univ : Finset (Fin b)), 0 ≤ p_blk jb := fun jb _ =>
      mul_nonneg (by
        positivity) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun o _ => hoptW_nn jb w o)
    have hp1 : ∀ jb ∈ (Finset.univ : Finset (Fin b)), p_blk jb ≤ 1 := fun jb _ => by
      have h1 : ∀ w, ∑ o ∈ (blockOpts jb).filter isBigOpt, optW jb w o ≤ 1 := fun w =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun o _ _ => hoptW_nn jb w o).trans_eq (hoptW_sum jb w)
      calc p_blk jb ≤ (3 : ℝ) ^ (-(N : ℤ)) * ∑ _w : Fin N → ZMod 3, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => h1 w) (by positivity)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
              nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
            exact inv_mul_cancel₀ (by positivity)
    have hμ_le_sum : μ ≤ ∑ jb : Fin b, p_blk jb := by
      calc μ = ∑ _jb : Fin b, lam / (P_R R : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [μ]
            ring
        _ ≤ ∑ jb : Fin b, p_blk jb := Finset.sum_le_sum fun jb _ => hp_lb jb
    -- Bound `T_mat x y - B x y` by `∏ (1 - λ) + ...` over small `c ∈ allC \ largeC`!
    have hrow_diff : ∀ x, ∑ y, (T_mat x y - B x y) ≤
        ∑ c ∈ allC.filter (fun c =>
          ¬ isLarge c), ∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb) := by
      intro x
      have hsum_T : ∑ y, T_mat x y = ∑ c ∈ allC,
          ∏ jb : Fin b, ∑ w₂ : Fin N → ZMod 3, optK jb (pack x (Sum.inl jb)) w₂ (c jb) := by
        calc ∑ y : Fin n → ZMod 3, T_mat x y
            = ∑ y : (p : BlkIdx) → BlkSpace p, ∏ p : BlkIdx, T_blk_mat p (pack x p) (y p) :=
              (Equiv.sum_comp pack.symm _).symm.trans (Finset.sum_congr rfl fun y _ => by
                simp [T_mat])
          _ = ∏ p : BlkIdx, ∑ t : BlkSpace p, T_blk_mat p (pack x p) t := (Fintype.prod_sum _).symm
          _ = ∏ jb : Fin b, ∑ w₂ : Fin N →
            ZMod 3, T_blk_mat (Sum.inl jb) (pack x (Sum.inl jb)) w₂ := by
              rw [Fintype.prod_sum_type]
              have h1 : ∏ i : {i : Fin n // i ∉ fullSites}, ∑ t : BlkSpace (Sum.inr i),
                  T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) t = 1 :=
                Finset.prod_eq_one fun i _ => by
                  have : ∀ t : ZMod 3, T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) t =
                      if pack x (Sum.inr i) = t then 1 else 0 := fun t => by
                    simp [T_blk_mat, A_blk, K_blk]
                  change ∑ t : ZMod 3, T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) t = 1
                  simp_rw [this]
                  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
              have h1' : (∏ a₂ : {i : Fin n // i ∉ fullSites}, ∑ t : BlkSpace (Sum.inr a₂),
                  T_blk_mat (Sum.inr a₂) (pack x (Sum.inr a₂)) t) = 1 :=
                Finset.prod_eq_one fun i _ => by
                  have : ∀ t : ZMod 3, T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) t =
                      if pack x (Sum.inr i) = t then 1 else 0 := fun t => by
                    simp [T_blk_mat, A_blk, K_blk]
                  change ∑ t : ZMod 3, T_blk_mat (Sum.inr i) (pack x (Sum.inr i)) t = 1
                  simp_rw [this]
                  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
              convert mul_one (∏ a₁ : Fin b, ∑ t : BlkSpace (Sum.inl a₁),
                T_blk_mat (Sum.inl a₁) (pack x (Sum.inl a₁)) t) using 2
              exact h1'
          _ = ∏ jb : Fin b, ∑ o ∈ blockOpts jb, ∑ w₂ : Fin N →
            ZMod 3, optK jb (pack x (Sum.inl jb)) w₂ o :=
              Finset.prod_congr rfl fun jb _ => by
                simp_rw [← hoptK_sum jb (pack x (Sum.inl jb))]; exact Finset.sum_comm
          _ = _ := prod_sum_piFinset _ _
      have hsum_B : ∑ y, B x y = ∑ c ∈ largeC,
          ∏ jb : Fin b, ∑ w₂ : Fin N → ZMod 3, optK jb (pack x (Sum.inl jb)) w₂ (c jb) := by
        calc ∑ y : Fin n → ZMod 3, B x y
            = ∑ y : (p : BlkIdx) → BlkSpace p,
                (if ∀ i : {i : Fin n // i ∉ fullSites}, y (Sum.inr i) =
                  pack x (Sum.inr i) then 1 else 0) *
                  ∑ c ∈ largeC, ∏ jb : Fin b,
                    optK jb (pack x (Sum.inl jb)) (y (Sum.inl jb)) (c jb) :=
              (Equiv.sum_comp pack.symm _).symm.trans (Finset.sum_congr rfl fun y _ => by
                dsimp only [B]; congr 1
                · have hiff : (∀ i ∉ fullSites, pack.symm y i = x i) ↔
                      (∀ i : {i : Fin n // i ∉ fullSites}, y (Sum.inr i) = pack x (Sum.inr i)) :=
                    ⟨fun h i => by simpa [pack, i.2] using h i.1 i.2,
                     fun h i hi => by simpa [pack, hi] using h ⟨i, hi⟩⟩
                  by_cases h1 : ∀ i ∉ fullSites, pack.symm y i = x i
                  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
                  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
                · exact Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun jb _ => by
                    rw [pack.apply_symm_apply])
          _ = ∑ c ∈ largeC, ∑ y : (p : BlkIdx) → BlkSpace p,
                (if ∀ i : {i : Fin n // i ∉ fullSites}, y (Sum.inr i) =
                  pack x (Sum.inr i) then 1 else 0) *
                  ∏ jb : Fin b, optK jb (pack x (Sum.inl jb)) (y (Sum.inl jb)) (c jb) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun c _ => by
                let eSplit : ((p : BlkIdx) → BlkSpace p) ≃
                    ((Fin b → Fin N → ZMod 3) × ({i : Fin n // i ∉ fullSites} → ZMod 3)) :=
                  { toFun := fun y => (fun jb => y (Sum.inl jb), fun i => y (Sum.inr i))
                    invFun := fun ⟨y1, y2⟩ p =>
                      match p with
                      | Sum.inl jb => y1 jb
                      | Sum.inr i => y2 i
                    left_inv := fun y => funext fun p => by cases p <;> rfl
                    right_inv := fun ⟨_, _⟩ => rfl }
                rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
                simp_rw [show ∀ (y1 : Fin b → Fin N → ZMod 3) (y2 : {i : Fin n // i ∉ fullSites} →
                  ZMod 3),
                  (if ∀ i, eSplit.symm (y1, y2) (Sum.inr i) =
                    pack x (Sum.inr i) then (1 : ℝ) else 0) *
                    ∏ jb, optK jb (pack x (Sum.inl jb)) (eSplit.symm (y1, y2) (Sum.inl jb)) (c jb) =
                  (if y2 = fun i => pack x (Sum.inr i) then 1 else 0) *
                    ∏ jb, optK jb (pack x (Sum.inl jb)) (y1 jb) (c jb) from fun y1 y2 => by
                    simp [eSplit, funext_iff]]
                simp_rw [← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
                exact (Fintype.prod_sum (fun jb w₂ => optK jb (pack x (Sum.inl jb)) w₂ (c jb))).symm
      rw [Finset.sum_sub_distrib, hsum_T, hsum_B]
      rw [← Finset.sum_filter_add_sum_filter_not allC isLarge,
        show allC.filter isLarge = largeC from rfl, add_sub_cancel_left]
      refine Finset.sum_le_sum fun c _ => prod_le_prod_of_nonneg Finset.univ _ _
        (fun jb _ => Finset.sum_nonneg fun w₂ _ => hoptK_nn jb _ w₂ _)
        (fun jb _ => by
          have hle : ∀ w₂, optK jb (pack x (Sum.inl jb)) w₂ (c jb) ≤
              optW jb (pack x (Sum.inl jb)) (c jb) *
                (match c jb with
                 | none => (Copy.singleton (pack x (Sum.inl jb))).pointMass w₂
                 | some D =>
                   if h : validD D then (Copy.mk (pack x (Sum.inl jb)) D h.1 h.2).pointMass w₂ else
                     0) :=
            fun w₂ => hoptK_dom jb _ w₂ _
          calc ∑ w₂, optK jb (pack x (Sum.inl jb)) w₂ (c jb)
              ≤ optW jb (pack x (Sum.inl jb)) (c jb) *
                  ∑ w₂, (match c jb with
                    | none => (Copy.singleton (pack x (Sum.inl jb))).pointMass w₂
                    | some D =>
                      if h : validD D then (Copy.mk (pack x (Sum.inl jb)) D h.1 h.2).pointMass w₂
                        else 0) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w₂ _ => hle w₂
            _ ≤ optW jb (pack x (Sum.inl jb)) (c jb) * 1 :=
                mul_le_mul_of_nonneg_left (by
                  cases hcj : c jb with
                  | none => exact (Copy.singleton _).sum_pointMass.le
                  | some D =>
                    dsimp only
                    split_ifs with hvd
                    · exact (Copy.mk _ D hvd.1 hvd.2).sum_pointMass.le
                    · norm_num)
                  (hoptW_nn jb _ _)
            _ = _ := mul_one _)
    -- Average over uniform `x` and partition `allC.filter (¬ isLarge)` by the set `S = {jb |
    -- isBigOpt (c jb)}`!
    have havg_eq : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x : Fin n → ZMod 3,
        ∑ c ∈ allC.filter (fun c =>
          ¬ isLarge c), ∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb) =
        ∑ S ∈ (Finset.univ : Finset (Fin b)).powerset,
          (if (S.card : ℝ) <
            μ / 2 then (∏ jb ∈ S, p_blk jb) * (∏ jb ∈ Finset.univ \ S, (1 - p_blk jb)) else 0) := by
      have hswap : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x : Fin n → ZMod 3,
          ∑ c ∈ allC.filter (fun c =>
            ¬ isLarge c), ∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb) =
          ∑ c ∈ allC.filter (fun c => ¬ isLarge c),
            ∏ jb : Fin b, ((3 : ℝ) ^ (-(N : ℤ)) * ∑ w : Fin N → ZMod 3, optW jb w (c jb)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        let eSplit : (Fin n → ZMod 3) ≃
            ((Fin b → Fin N → ZMod 3) × ({i : Fin n // i ∉ fullSites} → ZMod 3)) :=
          pack.trans
            { toFun := fun y => (fun jb => y (Sum.inl jb), fun i => y (Sum.inr i))
              invFun := fun ⟨y1, y2⟩ p => match p with | Sum.inl jb => y1 jb | Sum.inr i => y2 i
              left_inv := fun y => funext fun p => by cases p <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        have hsum_x : ∑ x : Fin n → ZMod 3, ∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb) =
            (3 : ℝ) ^ (n - b * N) * ∏ jb : Fin b, ∑ w : Fin N → ZMod 3, optW jb w (c jb) := by
          rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
          have hcard_r : Fintype.card ({i : Fin n // i ∉ fullSites} → ZMod 3) = 3 ^ (n - b * N) :=
            by
            rw [Fintype.card_fun, ZMod.card]
            have hfs : fullSites.card = b * N := by
              rw [Finset.card_biUnion]
              · have : ∀ jb : Fin b, (Finset.univ.image (blkSite jb)).card = N := fun jb => by
                  rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => (hblk_inj jb jb m₁ m₂ h).2),
                    Finset.card_univ, Fintype.card_fin]
                simp [this]
              · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
                obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp h2
                exact hne (hblk_inj j₁ j₂ m₁ m₂ hm₂.symm).1
            have : (Finset.univ.filter fun i : Fin n => i ∉ fullSites).card = n - b * N := by
              rw [show (Finset.univ.filter fun i : Fin n => i ∉ fullSites) = fullSitesᶜ by
                ext i; simp,
                Finset.card_compl, Fintype.card_fin, hfs]
            rw [show Fintype.card {i : Fin n // i ∉ fullSites} =
              (Finset.univ.filter fun i : Fin n => i ∉ fullSites).card by
              rw [Fintype.card_subtype], this]
          simp_rw [show ∀ y1 y2, ∏ jb : Fin b,
            optW jb (pack (eSplit.symm (y1, y2)) (Sum.inl jb)) (c jb) =
            ∏ jb : Fin b, optW jb (y1 jb) (c jb) from fun y1 y2 =>
              Finset.prod_congr rfl fun jb _ => by
              simp [eSplit]]
          rw [Finset.sum_congr rfl fun y1 _ => by
            rw [Finset.sum_const, Finset.card_univ, hcard_r, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat],
            ← Finset.mul_sum, Fintype.prod_sum]
        rw [hsum_x, ← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1
        have hbN : b * N ≤ n :=
          (Nat.div_mul_le_self I.card N).trans ((Finset.card_le_univ I).trans (by simp))
        rw [← zpow_natCast (3 : ℝ), ← zpow_add₀ (by
          norm_num), ← zpow_natCast ((3 : ℝ) ^ (-(N : ℤ))),
          ← zpow_mul]
        congr 1; rw [Nat.cast_sub hbN, Nat.cast_mul]; ring
      rw [hswap]
      -- Group `c` by `S(c) := Finset.univ.filter (fun jb => isBigOpt (c jb))`
      let q_blk : Fin b → Opt → ℝ := fun jb o =>
        (3 : ℝ) ^ (-(N : ℤ)) * ∑ w : Fin N → ZMod 3, optW jb w o
      have hq_sum_big : ∀ jb, ∑ o ∈ (blockOpts jb).filter isBigOpt, q_blk jb o = p_blk jb :=
        fun jb => by
        dsimp only [q_blk, p_blk]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hq_sum_small : ∀ jb, ∑ o ∈ (blockOpts jb).filter (fun o =>
        ¬ isBigOpt o), q_blk jb o = 1 - p_blk jb := fun jb => by
        rw [← hq_sum_big jb]
        have htot : ∑ o ∈ blockOpts jb, q_blk jb o = 1 := by
          dsimp only [q_blk]; rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [hoptW_sum jb]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          exact inv_mul_cancel₀ (by positivity)
        have := Finset.sum_filter_add_sum_filter_not (blockOpts jb) isBigOpt (q_blk jb)
        linarith
      -- Group `c` by `S(c) := Finset.univ.filter (fun jb => isBigOpt (c jb))`
      have hprod_S : ∀ S : Finset (Fin b),
          ∑ c ∈ allC.filter (fun c => Finset.univ.filter (fun jb => isBigOpt (c jb)) = S),
            ∏ jb : Fin b, q_blk jb (c jb) =
          (∏ jb ∈ S, p_blk jb) * (∏ jb ∈ Finset.univ \ S, (1 - p_blk jb)) := fun S => by
        let allowed : Fin b → Finset Opt := fun jb =>
          if jb ∈ S then (blockOpts jb).filter isBigOpt else (blockOpts jb).filter (fun o =>
            ¬ isBigOpt o)
        have hf_eq : allC.filter (fun c => Finset.univ.filter (fun jb => isBigOpt (c jb)) = S) =
            Fintype.piFinset allowed := by
          ext c; simp only [Finset.mem_filter, allC, Fintype.mem_piFinset, allowed]
          constructor
          · rintro ⟨hc, hS⟩ jb; split_ifs with hjb
            · have hm : jb ∈ Finset.univ.filter (fun jb => isBigOpt (c jb)) := by rwa [hS]
              exact Finset.mem_filter.mpr ⟨hc jb, (Finset.mem_filter.mp hm).2⟩
            · exact Finset.mem_filter.mpr ⟨hc jb, fun hb => hjb (by
                rw [← hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩
          · intro hc; refine ⟨fun jb => by
              have := hc jb; split_ifs at this <;> exact (Finset.mem_filter.mp this).1, ?_⟩
            ext jb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hc jb; split_ifs at this with hjb
            · simp [hjb, (Finset.mem_filter.mp this).2]
            · simp [hjb, (Finset.mem_filter.mp this).2]
        rw [hf_eq, (prod_sum_piFinset allowed q_blk).symm,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun jb => jb ∈ S)]
        congr 1
        · refine Finset.prod_congr (by ext jb; simp) fun jb hjb => by
            simp [allowed, hjb, hq_sum_big]
        · refine Finset.prod_congr (by ext jb; simp [Finset.mem_sdiff]) fun jb hjb => by
            have hj : jb ∉ S := (Finset.mem_sdiff.mp hjb).2
            simp [allowed, hj, hq_sum_small]
      have hsum_part : ∑ c ∈ allC.filter (fun c => ¬ isLarge c), ∏ jb : Fin b, q_blk jb (c jb) =
          ∑ S ∈ (Finset.univ : Finset (Fin b)).powerset,
            if (S.card : ℝ) <
              μ / 2 then (∏ jb ∈ S, p_blk jb) * (∏ jb ∈ Finset.univ \ S, (1 - p_blk jb)) else 0 :=
                by
        rw [← Finset.sum_fiberwise_of_maps_to (s := allC.filter (fun c => ¬ isLarge c))
          (t := (Finset.univ : Finset (Fin b)).powerset)
          (g := fun c => Finset.univ.filter fun jb => isBigOpt (c jb))
          (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
        refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
        split_ifs with hlt
        · rw [← hprod_S S]; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext c; simp only [Finset.mem_filter, isLarge, not_le, bigCount]
          exact ⟨fun ⟨⟨hc, _⟩, hS⟩ => ⟨hc, hS⟩, fun ⟨hc, hS⟩ => ⟨⟨hc, hS ▸ hlt⟩, hS⟩⟩
        · exact Finset.sum_eq_zero fun c hc => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
            have h2 := (Finset.mem_filter.mp hc).2
            simp only [isLarge, not_le, bigCount, h2] at h1
            exact absurd h1 hlt
      exact hsum_part
    have hch := chernoff_bernoulli_lower (Finset.univ : Finset (Fin b)) p_blk hp0 hp1 hμ_le_sum
    calc (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, ∑ y, (T_mat x y - B x y)
        ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, ∑ c ∈ allC.filter (fun c => ¬ isLarge c),
            ∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hrow_diff x) (by positivity)
      _ = ∑ S ∈ (Finset.univ : Finset (Fin b)).powerset,
            if (S.card : ℝ) <
              μ / 2 then (∏ jb ∈ S, p_blk jb) * (∏ jb ∈ Finset.univ \ S, (1 - p_blk jb)) else 0 :=
          havg_eq
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin b)).powerset,
            if (S.card : ℝ) ≤
              μ / 2 then (∏ jb ∈ S, p_blk jb) * (∏ jb ∈ Finset.univ \ S, (1 - p_blk jb)) else 0 :=
          Finset.sum_le_sum fun S hS => by
            have hw : 0 ≤ (∏ jb ∈ S, p_blk jb) * (∏ jb ∈ Finset.univ \ S, (1 - p_blk jb)) :=
              mul_nonneg (Finset.prod_nonneg fun jb _ => hp0 jb (Finset.mem_univ _))
                (Finset.prod_nonneg fun jb _ => by linarith [hp1 jb (Finset.mem_univ _)])
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.le h2
            · exact hw
            · exact le_rfl
      _ ≤ Real.exp (-μ / 8) := hch
      _ ≤ ε := hloss
  -- Lift realized direction families from blocks to `I ⊆ Fin n`
  let liftOptDirs : Fin b → Opt → Finset (Finset (Fin n)) := fun jb o =>
    match o with
    | none => ∅
    | some D => D.image (Finset.image (blkSite jb))
  let liftDirs : (Fin b → Opt) → Finset (Finset (Fin n)) := fun c =>
    (Finset.univ : Finset (Fin b)).biUnion fun jb => liftOptDirs jb (c jb)
  let extI : (I → ZMod 3) → Fin n → ZMod 3 := fun z i => if h : i ∈ I then z ⟨i, h⟩ else 0
  let domDirs : (I → ZMod 3) → Finset (Finset (Finset (Fin n))) := fun _ =>
    (largeC.filter fun c => ∀ jb,
      match c jb with
      | none => True
      | some D => validD D).image liftDirs
  let domDirW : (I → ZMod 3) → Finset (Finset (Fin n)) → ℝ := fun z D =>
    ∑ c ∈ (largeC.filter fun c => ∀ jb,
      match c jb with
      | none => True
      | some D' => validD D').filter
      (fun c => liftDirs c = D), ∏ jb : Fin b, optW jb (pack (extI z) (Sum.inl jb)) (c jb)
  -- Package the operator
  let Bg : (Fin n → ZMod 3) → ℝ := fun x => ∑ y, B x y * g y
  have hBg0 : ∀ x, 0 ≤ Bg x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hB_nn x y) (hg0 y)
  have hBg1 : ∀ x, Bg x ≤ 1 := fun x =>
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg1 y) (hB_nn x y)).trans
      (by simpa using (Finset.sum_le_sum fun y _ => hB_le_T x y).trans (hT_mat_row x))
  have hTBg_L1 : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, |Tg x - Bg x| ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by
      positivity)).trans hTB_loss
    have hnn : 0 ≤ Tg x - Bg x := by
      dsimp only [Tg, Bg]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun y _ => by
        rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (hB_le_T x y)) (hg0 y)
    rw [abs_of_nonneg hnn]; dsimp only [Tg, Bg]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun y _ => by
      rw [← sub_mul]
      simpa using mul_le_mul_of_nonneg_left (hg1 y) (sub_nonneg.mpr (hB_le_T x y))
  have hTg_lev : |levForm Tg Tg Tg - levForm g g g| ≤ 3 * ε := by
    have h := abs_levForm_sub_le_three
      (fun x => abs_le.mpr ⟨by linarith [hg0 x], hg1 x⟩)
      (fun x => abs_le.mpr ⟨by linarith [hTg0 x], hTg1 x⟩)
      (fun h₁ h₂ hh1 hh2 => (h17 h₁ h₂ hh1 hh2).le)
    rw [abs_sub_comm]; exact h
  have hBg_Tg_lev : |levForm Bg Bg Bg - levForm Tg Tg Tg| ≤ 3 * ε := by
    have h := abs_levForm_sub_le_three
      (fun x => abs_le.mpr ⟨by linarith [hTg0 x], hTg1 x⟩)
      (fun x => abs_le.mpr ⟨by linarith [hBg0 x], hBg1 x⟩)
      (fun h₁ h₂ hh1 hh2 => (abs_levForm_diff_le_L1 hh1 hh2).trans hTBg_L1)
    rw [abs_sub_comm]; exact h
  refine ⟨{
    B := B
    nonneg := hB_nn
    rowSum_le_one := fun x => (Finset.sum_le_sum fun y _ => hB_le_T x y).trans (hT_mat_row x)
    colSum_le_one := fun y =>
      (Finset.sum_le_sum fun x _ => (hB_le_T x y).trans_eq (hT_mat_symm x y)).trans (hT_mat_row y)
    local_eq_off := fun x y hpos i hi => by
      dsimp only [B] at hpos; split_ifs at hpos with hall
      · exact hall i (fun hm => hi (hfull_sub_I hm))
      · linarith
    local_dep := fun x₁ x₂ y₁ y₂ hx hy h1 h2 => by
      dsimp only [B]
      have hiff : (∀ i ∉ fullSites, y₁ i = x₁ i) ↔ (∀ i ∉ fullSites, y₂ i = x₂ i) := by
        constructor
        · intro H i hi
          by_cases hI : i ∈ I
          · rw [← hy i hI, ← hx i hI]; exact H i hi
          · exact h2 i hI
        · intro H i hi
          by_cases hI : i ∈ I
          · rw [hy i hI, hx i hI]; exact H i hi
          · exact h1 i hI
      by_cases hf1 : ∀ i ∉ fullSites, y₁ i = x₁ i
      · rw [ite_eq_left hf1, ite_eq_left (hiff.mp hf1)]
        congr 1; refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun jb _ => ?_
        have hpx : pack x₁ (Sum.inl jb) = pack x₂ (Sum.inl jb) := funext fun m =>
          hx _ (hblk_mem_I jb m)
        have hpy : pack y₁ (Sum.inl jb) = pack y₂ (Sum.inl jb) := funext fun m =>
          hy _ (hblk_mem_I jb m)
        rw [hpx, hpy]
      · rw [ite_eq_right hf1, ite_eq_right (mt hiff.mpr hf1)]; ring
    domDirs := domDirs
    domDirW := domDirW
    domDirW_nonneg := fun z D => Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun jb _ =>
      hoptW_nn jb _ _
    domDirW_sum_le := fun z => by
      dsimp only [domDirs, domDirW]
      let okC := largeC.filter fun c => ∀ jb, match c jb with | none => True | some D => validD D
      rw [← Finset.sum_biUnion (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have heq_u : (okC.image liftDirs).biUnion (fun D => okC.filter fun c =>
        liftDirs c = D) = okC := by
        ext c; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hc, _⟩ => hc, fun hc => ⟨liftDirs c, ⟨c, hc, rfl⟩, hc, rfl⟩⟩
      rw [heq_u]
      calc ∑ c ∈ okC, ∏ jb : Fin b, optW jb (pack (extI z) (Sum.inl jb)) (c jb)
          ≤ ∑ c ∈ allC, ∏ jb : Fin b, optW jb (pack (extI z) (Sum.inl jb)) (c jb) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
              fun c _ _ => Finset.prod_nonneg fun jb _ => hoptW_nn jb _ _
        _ = ∏ jb : Fin b, ∑ o ∈ blockOpts jb, optW jb (pack (extI z) (Sum.inl jb)) o :=
            (prod_sum_piFinset _ _).symm
        _ = 1 := Finset.prod_eq_one fun jb _ => hoptW_sum jb _
    domDir_ok := fun z D hD => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hD
      have hcl : c ∈ largeC := (Finset.mem_filter.mp hc).1
      have hcv : ∀ jb, match c jb with | none => True | some D' => validD D' :=
        (Finset.mem_filter.mp hc).2
      have hdisj_jb : ∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ e₁ ∈ liftOptDirs j₁ (c j₁), ∀ e₂ ∈ liftOptDirs j₂ (c j₂), Disjoint e₁ e₂ := by
        intro j₁ j₂ hne e₁ h1 e₂ h2
        dsimp only [liftOptDirs] at h1 h2
        cases hc1 : c j₁ with
        | none => rw [hc1] at h1; simp at h1
        | some D₁ =>
          rw [hc1] at h1
          cases hc2 : c j₂ with
          | none => rw [hc2] at h2; simp at h2
          | some D₂ =>
            rw [hc2] at h2
            obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp h2
            rw [Finset.disjoint_left]; intro i hi1 hi2
            obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hi1
            obtain ⟨m₂, _, hm2⟩ := Finset.mem_image.mp hi2
            exact hne (hblk_inj j₁ j₂ m₁ m₂ hm2.symm).1
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨jb, _, he'⟩ := Finset.mem_biUnion.mp he
        have hv := hcv jb; cases hc_j : c jb with
        | none => simp [liftOptDirs, hc_j] at he'
        | some D' =>
          simp only [hc_j] at hv; simp only [liftOptDirs, hc_j, Finset.mem_image] at he'
          obtain ⟨f, hf, rfl⟩ := he'
          exact ⟨(hv.1 f hf).image _, fun i hi => by
            obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi; exact hblk_mem_I jb m⟩
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨j₁, _, h1⟩ := Finset.mem_biUnion.mp he₁
        obtain ⟨j₂, _, h2⟩ := Finset.mem_biUnion.mp he₂
        by_cases hjj : j₁ = j₂
        · subst hjj; have hv := hcv j₁; cases hc_j : c j₁ with
          | none => simp [liftOptDirs, hc_j] at h1
          | some D' =>
            simp only [hc_j] at hv; simp only [liftOptDirs, hc_j, Finset.mem_image] at h1 h2
            obtain ⟨f₁, hf₁, rfl⟩ := h1; obtain ⟨f₂, hf₂, rfl⟩ := h2
            have hff : f₁ ≠ f₂ := fun h => hne (by rw [h])
            change Disjoint (f₁.image (blkSite j₁)) (f₂.image (blkSite j₁))
            rw [Finset.disjoint_left]; intro i hi1 hi2
            obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hi1
            obtain ⟨m₂, hm₂, hm2eq⟩ := Finset.mem_image.mp hi2
            have hmm : m₁ = m₂ := (hblk_inj j₁ j₁ m₁ m₂ hm2eq.symm).2
            exact Finset.disjoint_left.mp (hv.2 hf₁ hf₂ hff) hm₁ (hmm ▸ hm₂)
        · exact hdisj_jb j₁ j₂ hjj e₁ h1 e₂ h2
      · have hcard_sum : (liftDirs c).card = ∑ jb : Fin b, (liftOptDirs jb (c jb)).card :=
          Finset.card_biUnion fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
            have hv1 := hcv j₁; cases hc1 : c j₁ with
            | none => simp [liftOptDirs, hc1] at h1
            | some D' =>
              simp only [hc1] at hv1; simp only [liftOptDirs, hc1, Finset.mem_image] at h1
              obtain ⟨f, hf, rfl⟩ := h1; obtain ⟨m, hm⟩ := hv1.1 f hf
              exact Finset.disjoint_left.mp (hdisj_jb j₁ j₂ hne _ (by
                simp only [liftOptDirs, hc1, Finset.mem_image]; exact ⟨f, hf, rfl⟩) _ h2)
                (Finset.mem_image_of_mem _ hm) (Finset.mem_image_of_mem _ hm)
        have hPR_pos : (0 : ℝ) < (P_R R : ℝ) := by exact_mod_cast P_R_pos R
        have hcard_lb : (bigCount c : ℝ) * ((N : ℝ) / (P_R R : ℝ)) ≤ ((liftDirs c).card : ℝ) := by
          rw [hcard_sum, Nat.cast_sum]
          calc (bigCount c : ℝ) * ((N : ℝ) / (P_R R : ℝ))
              = ∑ jb : Fin b, if isBigOpt (c jb) then (N : ℝ) / (P_R R : ℝ) else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ jb : Fin b, ((liftOptDirs jb (c jb)).card : ℝ) := Finset.sum_le_sum fun jb _ => by
                split_ifs with hbig
                · cases hc_j : c jb with
                  | none => simp [isBigOpt, hc_j] at hbig
                  | some D' =>
                    simp only [isBigOpt, hc_j] at hbig
                    have hinj : (D'.image (Finset.image (blkSite jb))).card = D'.card :=
                      Finset.card_image_of_injective _ fun f₁ f₂ heq => by
                        ext m; constructor <;> intro hm
                        · obtain ⟨m', hm', hm'eq⟩ :=
                            Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem (blkSite jb) hm)
                          exact (hblk_inj jb jb m' m hm'eq).2 ▸ hm'
                        · obtain ⟨m', hm', hm'eq⟩ :=
                            Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem (blkSite jb) hm)
                          exact (hblk_inj jb jb m' m hm'eq).2 ▸ hm'
                    rw [show liftOptDirs jb (some D') =
                      D'.image (Finset.image (blkSite jb)) from rfl, hinj,
                      div_le_iff₀ hPR_pos]; exact_mod_cast hbig
                · exact Nat.cast_nonneg _
        have hbig_c : μ / 2 ≤ (bigCount c : ℝ) := (Finset.mem_filter.mp hcl).2
        have hstep1 : (μ / 2) * ((N : ℝ) / (P_R R : ℝ)) ≤
          (bigCount c : ℝ) * ((N : ℝ) / (P_R R : ℝ)) :=
          mul_le_mul_of_nonneg_right hbig_c (by positivity)
        exact hdim_ge.trans (hstep1.trans hcard_lb)
    dom_row_dir := fun x y => by
      dsimp only [B, domDirs, domDirW]
      let okC := largeC.filter fun c => ∀ jb, match c jb with | none => True | some D' => validD D'
      have hpw : ∀ jb : Fin b, pack (extI (fun i => x i.1)) (Sum.inl jb) = pack x (Sum.inl jb) :=
        fun jb => funext fun m => by simp [pack, extI, hblk_mem_I jb m]
      simp_rw [hpw]
      have hpm_prod : ∀ c ∈ okC,
          (if ∀ i ∉ fullSites, y i = x i then (1 : ℝ) else 0) *
            ∏ jb : Fin b, (match c jb with
              | none => (Copy.singleton (pack x (Sum.inl jb))).pointMass (pack y (Sum.inl jb))
              | some D' =>
                if h : validD D' then (Copy.mk (pack x (Sum.inl jb)) D' h.1 h.2).pointMass
                  (pack y (Sum.inl jb)) else 0) =
          (if h : (∀ e ∈ liftDirs c, e.Nonempty) ∧
            ((liftDirs c) : Set (Finset (Fin n))).PairwiseDisjoint id then
            (Copy.mk x (liftDirs c) h.1 h.2).pointMass y else 0) := by
        intro c hc
        have hcv : ∀ jb, match c jb with | none => True | some D' => validD D' :=
          (Finset.mem_filter.mp hc).2
        have hdisj_jb : ∀ j₁ j₂, j₁ ≠ j₂ →
          ∀ e₁ ∈ liftOptDirs j₁ (c j₁), ∀ e₂ ∈ liftOptDirs j₂ (c j₂), Disjoint e₁ e₂ := by
          intro j₁ j₂ hne e₁ h1 e₂ h2
          dsimp only [liftOptDirs] at h1 h2
          cases hc1 : c j₁ with
          | none => rw [hc1] at h1; simp at h1
          | some D₁ =>
            rw [hc1] at h1
            cases hc2 : c j₂ with
            | none => rw [hc2] at h2; simp at h2
            | some D₂ =>
              rw [hc2] at h2
              obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp h2
              rw [Finset.disjoint_left]; intro i hi1 hi2
              obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hi1
              obtain ⟨m₂, _, hm2⟩ := Finset.mem_image.mp hi2
              exact hne (hblk_inj j₁ j₂ m₁ m₂ hm2.symm).1
        have hvalid_all : (∀ e ∈ liftDirs c, e.Nonempty) ∧
            ((liftDirs c) : Set (Finset (Fin n))).PairwiseDisjoint id := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
          · obtain ⟨jb, _, he'⟩ := Finset.mem_biUnion.mp he
            have hv := hcv jb; cases hc_j : c jb with
            | none => simp [liftOptDirs, hc_j] at he'
            | some D' =>
              simp only [hc_j] at hv; simp only [liftOptDirs, hc_j, Finset.mem_image] at he'
              obtain ⟨f, hf, rfl⟩ := he'; exact (hv.1 f hf).image _
          · obtain ⟨j₁, _, h1⟩ := Finset.mem_biUnion.mp he₁
            obtain ⟨j₂, _, h2⟩ := Finset.mem_biUnion.mp he₂
            by_cases hjj : j₁ = j₂
            · subst hjj; have hv := hcv j₁; cases hc_j : c j₁ with
              | none => simp [liftOptDirs, hc_j] at h1
              | some D' =>
                simp only [hc_j] at hv; simp only [liftOptDirs, hc_j, Finset.mem_image] at h1 h2
                obtain ⟨f₁, hf₁, rfl⟩ := h1; obtain ⟨f₂, hf₂, rfl⟩ := h2
                change Disjoint (f₁.image (blkSite j₁)) (f₂.image (blkSite j₁))
                rw [Finset.disjoint_left]; intro i hi1 hi2
                obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hi1
                obtain ⟨m₂, hm₂, hm2eq⟩ := Finset.mem_image.mp hi2
                exact Finset.disjoint_left.mp (hv.2 hf₁ hf₂ (fun h => hne (by rw [h]))) hm₁
                  ((hblk_inj j₁ j₁ m₁ m₂ hm2eq.symm).2 ▸ hm₂)
            · exact hdisj_jb j₁ j₂ hjj e₁ h1 e₂ h2
        rw [dite_eq_left hvalid_all]
        have hdim_eq : (liftDirs c).card =
            ∑ jb : Fin b, (match c jb with | none => 0 | some D' => D'.card) := by
          rw [Finset.card_biUnion fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
            have hv1 := hcv j₁; cases hc1 : c j₁ with
            | none => simp [liftOptDirs, hc1] at h1
            | some D' =>
              simp only [hc1] at hv1; simp only [liftOptDirs, hc1, Finset.mem_image] at h1
              obtain ⟨f, hf, rfl⟩ := h1; obtain ⟨m, hm⟩ := hv1.1 f hf
              exact Finset.disjoint_left.mp (hdisj_jb j₁ j₂ hne _
                (by simp only [liftOptDirs, hc1, Finset.mem_image]; exact ⟨f, hf, rfl⟩) _ h2)
                (Finset.mem_image_of_mem _ hm) (Finset.mem_image_of_mem _ hm)]
          refine Finset.sum_congr rfl fun jb _ => ?_
          cases hc_j : c jb with
          | none => simp [liftOptDirs]
          | some D' =>
            dsimp only [liftOptDirs]
            exact Finset.card_image_of_injective _ fun f₁ f₂ heq => by
              ext m; constructor <;> intro hm
              · obtain ⟨m', hm', hm'eq⟩ :=
                  Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem (blkSite jb) hm)
                exact (hblk_inj jb jb m' m hm'eq).2 ▸ hm'
              · obtain ⟨m', hm', hm'eq⟩ :=
                  Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem (blkSite jb) hm)
                exact (hblk_inj jb jb m' m hm'eq).2 ▸ hm'
        have hcont_iff :
            ((∀ i ∉ fullSites, y i = x i) ∧
             ∀ jb : Fin b, match c jb with
               | none => pack y (Sum.inl jb) = pack x (Sum.inl jb)
               | some D' =>
                 ∃ h : validD D',
                   (Copy.mk (pack x (Sum.inl jb)) D' h.1 h.2).contains (pack y (Sum.inl jb))) ↔
            (Copy.mk x (liftDirs c) hvalid_all.1 hvalid_all.2).contains y := by
          let optDirs (jb : Fin b) : Finset (Finset (Fin N)) :=
            match c jb with
            | none => ∅
            | some D' => D'
          let eD : ((jb : Fin b) × ↥(optDirs jb)) ≃ ↥(liftDirs c) :=
            { toFun := fun ⟨jb, ⟨f, hf⟩⟩ => ⟨f.image (blkSite jb), by
                refine Finset.mem_biUnion.mpr ⟨jb, Finset.mem_univ _, ?_⟩
                cases hc_j : c jb with
                | none => simp [optDirs, hc_j] at hf
                | some D' => simp only [optDirs, hc_j] at hf; exact Finset.mem_image_of_mem _ hf⟩
              invFun := fun ⟨e, he⟩ =>
                have hex : ∃ jb : Fin b, ∃ f ∈ optDirs jb, f.image (blkSite jb) = e := by
                  obtain ⟨jb, _, he'⟩ := Finset.mem_biUnion.mp he
                  cases hc_j : c jb with
                  | none => simp [liftOptDirs, hc_j] at he'
                  | some D' =>
                    simp only [liftOptDirs, hc_j, Finset.mem_image] at he'
                    obtain ⟨f, hf, hfe⟩ := he'
                    exact ⟨jb, f, by simpa [optDirs, hc_j] using hf, hfe⟩
                ⟨hex.choose, ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.1⟩⟩
              left_inv := fun ⟨jb, ⟨f, hf⟩⟩ => by
                have hv := hcv jb; cases hc_j : c jb with
                | none => simp [optDirs, hc_j] at hf
                | some D' =>
                  simp only [hc_j] at hv; simp only [optDirs, hc_j] at hf
                  obtain ⟨m0, hm0⟩ := hv.1 f hf
                  have hex : ∃ jb' : Fin b, ∃ f' ∈ optDirs jb',
                      f'.image (blkSite jb') = f.image (blkSite jb) :=
                    ⟨jb, f, by simpa [optDirs, hc_j] using hf, rfl⟩
                  have hfeq := hex.choose_spec.choose_spec
                  obtain ⟨m', hm', hm'eq⟩ :=
                    Finset.mem_image.mp (hfeq.2 ▸ Finset.mem_image_of_mem (blkSite jb) hm0)
                  have hjj : hex.choose = jb := (hblk_inj hex.choose jb m' m0 hm'eq).1
                  change (⟨hex.choose,
                    ⟨hex.choose_spec.choose, hfeq.1⟩⟩ : (jb : Fin b) × ↥(optDirs jb)) =
                    ⟨jb, ⟨f, by simpa [optDirs, hc_j] using hf⟩⟩
                  refine Sigma.ext hjj ?_
                  have hf_eq : hex.choose_spec.choose = f := by
                    ext m; constructor <;> intro hm
                    · obtain ⟨m1, hm1, hm1e⟩ :=
                        Finset.mem_image.mp
                          (hfeq.2 ▸ Finset.mem_image_of_mem (blkSite hex.choose) hm)
                      exact (hblk_inj jb hex.choose m1 m hm1e).2 ▸ hm1
                    · obtain ⟨m1, hm1, hm1e⟩ :=
                        Finset.mem_image.mp (hfeq.2.symm ▸ Finset.mem_image_of_mem (blkSite jb) hm)
                      exact (hblk_inj hex.choose jb m1 m hm1e).2 ▸ hm1
                  have hheq : ∀ (j₁ j₂ : Fin b) (hj : j₁ = j₂)
                      (a : ↥(optDirs j₁)) (b : ↥(optDirs j₂)), a.1 = b.1 → HEq a b := by
                    rintro j₁ _ rfl a b hab; exact heq_of_eq (Subtype.ext hab)
                  exact hheq hex.choose jb hjj ⟨hex.choose_spec.choose, hfeq.1⟩
                    ⟨f, by simpa [optDirs, hc_j] using hf⟩ hf_eq
              right_inv := fun ⟨e, he⟩ => Subtype.ext (Classical.choose_spec
                (Classical.choose_spec (show ∃ jb : Fin b, ∃ f ∈ optDirs jb, f.image (blkSite jb) =
                  e by
                  obtain ⟨jb, _, he'⟩ := Finset.mem_biUnion.mp he
                  cases hc_j : c jb with
                  | none => simp [liftOptDirs, hc_j] at he'
                  | some D' =>
                    simp only [liftOptDirs, hc_j, Finset.mem_image] at he'
                    obtain ⟨f, hf, hfe⟩ := he'
                    exact ⟨jb, f, by simpa [optDirs, hc_j] using hf, hfe⟩))).2 }
          constructor
          · rintro ⟨hoff, hblks⟩
            choose t_blk ht_blk using fun jb : Fin b => show ∃ t : ↥(optDirs jb) → ZMod 3,
              ∀ m : Fin N, y (blkSite jb m) =
                x (blkSite jb m) + ∑ f : ↥(optDirs jb), t f * suppStep f.1 m by
                have hb := hblks jb; cases hc_j : c jb with
                | none =>
                  simp only [hc_j] at hb
                  exact ⟨fun _ => 0, fun m => by
                    have hmy : y (blkSite jb m) = x (blkSite jb m) := congrFun hb m
                    rw [hmy]; simp⟩
                | some D' =>
                  simp only [hc_j] at hb; obtain ⟨hvd, t, ht⟩ := hb
                  refine ⟨fun f => t ⟨f.1, by simpa [optDirs, hc_j] using f.2⟩, fun m => ?_⟩
                  have hm := congrFun ht m
                  simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    pack, Equiv.coe_fn_mk] at hm
                  rw [← hm]; congr 1
                  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun f => by
                    simp [optDirs, hc_j]) _ _ fun _ => rfl
            refine ⟨fun e => t_blk (eD.symm e).1 (eD.symm e).2, funext fun i => ?_⟩
            by_cases hi : i ∈ fullSites
            · obtain ⟨jb, _, hi'⟩ := Finset.mem_biUnion.mp hi
              obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi'
              simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [ht_blk jb m]; congr 1
              have hsum_eD : ∑ p : (jb' : Fin b) × ↥(optDirs jb'),
                  t_blk p.1 p.2 * suppStep (eD p).1 (blkSite jb m) =
                  ∑ e : ↥(liftDirs c), t_blk (eD.symm e).1 (eD.symm e).2 *
                    suppStep e.1 (blkSite jb m) :=
                Fintype.sum_equiv eD _ _ fun p => by rw [Equiv.symm_apply_apply]
              rw [← hsum_eD, Fintype.sum_sigma, Finset.sum_eq_single jb]
              · refine Finset.sum_congr rfl fun f _ => ?_
                have hmem_iff : blkSite jb m ∈ f.1.image (blkSite jb) ↔ m ∈ f.1 := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨m', hm', heq⟩ => (hblk_inj jb jb m' m heq).2 ▸ hm', fun hm =>
                    ⟨m, hm, rfl⟩⟩
                simp [eD, suppStep, hmem_iff]
              · intro jb' _ hne; refine Finset.sum_eq_zero fun f _ => ?_
                have hnot : blkSite jb m ∉ f.1.image (blkSite jb') := fun hm => by
                  obtain ⟨m', _, heq⟩ := Finset.mem_image.mp hm
                  exact hne (hblk_inj jb' jb m' m heq).1
                simp [eD, suppStep, hnot]
              · intro h; exact absurd (Finset.mem_univ jb) h
            · simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              have h0 : ∑ e : ↥(liftDirs c), t_blk (eD.symm e).1 (eD.symm e).2 * suppStep e.1 i =
                0 :=
                Finset.sum_eq_zero fun e _ => by
                  have hnot : i ∉ e.1 := fun hm => hi (by
                    obtain ⟨jb, _, he'⟩ := Finset.mem_biUnion.mp e.2
                    cases hc_j : c jb with
                    | none => simp [liftOptDirs, hc_j] at he'
                    | some D' =>
                      simp only [liftOptDirs, hc_j, Finset.mem_image] at he'
                      obtain ⟨f, _, hfe⟩ := he'
                      rw [← hfe] at hm; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hm
                      exact Finset.mem_biUnion.mpr ⟨jb, Finset.mem_univ _,
                        Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩)
                  simp [suppStep, hnot]
              rw [h0, add_zero, hoff i hi]
          · rintro ⟨t, ht⟩
            refine ⟨fun i hi => by
              have hmi := congrFun ht i
              simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul] at hmi
              rw [← hmi]
              have h0 : ∑ e : ↥(liftDirs c), t e * suppStep e.1 i = 0 :=
                Finset.sum_eq_zero fun e _ => by
                  have hnot : i ∉ e.1 := fun hm => hi (by
                    obtain ⟨jb, _, he'⟩ := Finset.mem_biUnion.mp e.2
                    cases hc_j : c jb with
                    | none => simp [liftOptDirs, hc_j] at he'
                    | some D' =>
                      simp only [liftOptDirs, hc_j, Finset.mem_image] at he'
                      obtain ⟨f, _, hfe⟩ := he'
                      rw [← hfe] at hm; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hm
                      exact Finset.mem_biUnion.mpr ⟨jb, Finset.mem_univ _,
                        Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩)
                  simp [suppStep, hnot]
              rw [h0, add_zero], fun jb => ?_⟩
            have hjb_eq : ∀ m : Fin N, y (blkSite jb m) = x (blkSite jb m) +
                ∑ f : ↥(optDirs jb), t (eD ⟨jb, f⟩) * suppStep f.1 m := fun m => by
              have hm := congrFun ht (blkSite jb m)
              simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul] at hm
              rw [← hm]; congr 1
              rw [← Fintype.sum_equiv eD _ _ fun _ =>
                rfl, Fintype.sum_sigma, Finset.sum_eq_single jb]
              · refine Finset.sum_congr rfl fun f _ => ?_
                have hmem_iff : blkSite jb m ∈ f.1.image (blkSite jb) ↔ m ∈ f.1 := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨m', hm', heq⟩ => (hblk_inj jb jb m' m heq).2 ▸ hm', fun hm =>
                    ⟨m, hm, rfl⟩⟩
                simp [eD, suppStep, hmem_iff]
              · intro jb' _ hne; refine Finset.sum_eq_zero fun f _ => ?_
                have hnot : blkSite jb m ∉ f.1.image (blkSite jb') := fun hm => by
                  obtain ⟨m', _, heq⟩ := Finset.mem_image.mp hm
                  exact hne (hblk_inj jb' jb m' m heq).1
                simp [eD, suppStep, hnot]
              · intro h; exact absurd (Finset.mem_univ jb) h
            cases hc_j : c jb with
            | none =>
              funext m
              simp only [pack, Equiv.coe_fn_mk, hjb_eq m]
              have h0 : ∑ f : ↥(optDirs jb), t (eD ⟨jb, f⟩) * suppStep f.1 m = 0 :=
                Finset.sum_eq_zero fun f _ => absurd f.2 (by simp [optDirs, hc_j])
              rw [h0, add_zero]
            | some D' =>
              have hvd : validD D' := by simpa [hc_j] using hcv jb
              refine ⟨hvd, fun f => t (eD ⟨jb, ⟨f.1, by simp [optDirs, hc_j]⟩⟩), funext fun m => ?_⟩
              simp only [Copy.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                pack, Equiv.coe_fn_mk]
              rw [hjb_eq m]; congr 1
              exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun f => by
                simp [optDirs, hc_j]) _ _ fun _ => rfl
        by_cases hC : (Copy.mk x (liftDirs c) hvalid_all.1 hvalid_all.2).contains y
        · obtain ⟨hoff, hblks⟩ := hcont_iff.mpr hC
          rw [ite_eq_left hoff, one_mul, Copy.pointMass, ite_eq_left hC]
          have hfac : ∀ jb : Fin b, (match c jb with
              | none => (Copy.singleton (pack x (Sum.inl jb))).pointMass (pack y (Sum.inl jb))
              | some D' =>
                if h : validD D' then (Copy.mk (pack x (Sum.inl jb)) D' h.1 h.2).pointMass
                  (pack y (Sum.inl jb)) else 0) =
              (3 : ℝ) ^ (-((match c jb with | none => 0 | some D' => D'.card : ℕ) : ℤ)) :=
                fun jb => by
            have hb := hblks jb; cases hc_j : c jb with
            | none =>
              simp only [hc_j] at hb
              change (Copy.singleton (pack x (Sum.inl jb))).pointMass (pack y (Sum.inl jb)) =
                (3 : ℝ) ^ (-(0 : ℤ))
              rw [Copy.pointMass, ite_eq_left (by rw [hb]; exact (Copy.singleton _).contains_base)]
              simp [Copy.singleton, Copy.dim]
            | some D' =>
              simp only [hc_j] at hb; obtain ⟨hvd, hc_jb⟩ := hb
              change
                (if h : validD D' then (Copy.mk (pack x (Sum.inl jb)) D' h.1 h.2).pointMass
                  (pack y (Sum.inl jb)) else 0) =
                (3 : ℝ) ^ (-(D'.card : ℤ))
              rw [dite_eq_left hvd, Copy.pointMass, ite_eq_left hc_jb]; rfl
          simp_rw [hfac]
          rw [show (Copy.mk x (liftDirs c) hvalid_all.1 hvalid_all.2).dim =
            (liftDirs c).card from rfl, hdim_eq]
          rw [show ∏ jb : Fin b,
                (3 : ℝ) ^ (-((match c jb with | none => 0 | some D' => D'.card : ℕ) : ℤ)) =
              (3 : ℝ) ^ (∑ jb : Fin b,
                -((match c jb with | none => 0 | some D' => D'.card : ℕ) : ℤ)) from by
              clear hfac hC hcont_iff hdim_eq hvalid_all hdisj_jb
              induction (Finset.univ : Finset (Fin b)) using Finset.induction with
                | empty => simp
                | @insert j s hj ih =>
                  rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ (by norm_num), ih]]
          congr 1; simp [Nat.cast_sum]
        · rw [Copy.pointMass, ite_eq_right hC]
          by_cases hoff : ∀ i ∉ fullSites, y i = x i
          · rw [ite_eq_left hoff, one_mul]
            have hnot_all : ¬ ∀ jb : Fin b, match c jb with
                | none => pack y (Sum.inl jb) = pack x (Sum.inl jb)
                | some D' =>
                  ∃ h : validD D',
                    (Copy.mk (pack x (Sum.inl jb)) D' h.1 h.2).contains (pack y (Sum.inl jb)) :=
              fun hall => hC (hcont_iff.mp ⟨hoff, hall⟩)
            push Not at hnot_all; obtain ⟨jb, hjb⟩ := hnot_all
            refine Finset.prod_eq_zero (Finset.mem_univ jb) ?_
            cases hc_j : c jb with
            | none =>
              simp only [hc_j] at hjb
              change (Copy.singleton (pack x (Sum.inl jb))).pointMass (pack y (Sum.inl jb)) = 0
              have hnc : ¬ (Copy.singleton (pack x (Sum.inl jb))).contains (pack y (Sum.inl jb)) :=
                by
                rintro ⟨t, ht⟩
                have h0 : ∑ e : (Copy.singleton (pack x (Sum.inl jb))).dirs, t e • suppStep e.1 =
                  0 :=
                  Finset.sum_eq_zero fun e _ => absurd e.2 (by simp [Copy.singleton])
                rw [Copy.eval, h0, add_zero] at ht
                exact hjb ht.symm
              rw [Copy.pointMass, ite_eq_right hnc]
            | some D' =>
              simp only [hc_j] at hjb; have hvd : validD D' := by simpa [hc_j] using hcv jb
              change
                (if h : validD D' then (Copy.mk (pack x (Sum.inl jb)) D' h.1 h.2).pointMass
                  (pack y (Sum.inl jb)) else 0) = 0
              rw [dite_eq_left hvd, Copy.pointMass, ite_eq_right (fun hc => hjb ⟨hvd, hc⟩)]
          · rw [ite_eq_right hoff, zero_mul]
      calc (if ∀ i ∉ fullSites, y i = x i then 1 else 0) *
              ∑ c ∈ largeC, ∏ jb : Fin b, optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (c jb)
          = ∑ c ∈ okC, (if ∀ i ∉ fullSites, y i = x i then 1 else 0) *
              ∏ jb : Fin b, optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (c jb) := by
            rw [Finset.mul_sum]
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hcl hnot => ?_).symm
            have hinv : ∃ jb, ¬ match c jb with | none => True | some D' => validD D' := by
              by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨hcl, h⟩)
            obtain ⟨jb, hjb⟩ := hinv
            cases hc_j : c jb with
            | none => simp [hc_j] at hjb
            | some D' =>
              simp only [hc_j] at hjb
              have h0 : optK jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (some D') = 0 := by
                have := hoptK_dom jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (some D')
                simp only [dite_eq_right hjb, mul_zero] at this
                exact le_antisymm this
                  (hoptK_nn jb (pack x (Sum.inl jb)) (pack y (Sum.inl jb)) (some D'))
              rw [Finset.prod_eq_zero (Finset.mem_univ jb) (by rw [hc_j, h0]), mul_zero]
        _ ≤ ∑ c ∈ okC, (∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb)) *
              (if h : (∀ e ∈ liftDirs c, e.Nonempty) ∧
                ((liftDirs c) : Set (Finset (Fin n))).PairwiseDisjoint id then
                (Copy.mk x (liftDirs c) h.1 h.2).pointMass y else 0) :=
            Finset.sum_le_sum fun c hc => by
              rw [← hpm_prod c hc, mul_left_comm, ← Finset.prod_mul_distrib]
              refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
              exact prod_le_prod_of_nonneg Finset.univ _ _ (fun jb _ =>
                hoptK_nn jb _ _ _) (fun jb _ => hoptK_dom jb _ _ _)
        _ = _ := by
            have hbi := Finset.sum_biUnion (s := okC.image liftDirs)
              (t := fun D => okC.filter fun c => liftDirs c = D)
              (f := fun c => (∏ jb : Fin b, optW jb (pack x (Sum.inl jb)) (c jb)) *
                (if h : (∀ e ∈ liftDirs c, e.Nonempty) ∧
                  ((liftDirs c) : Set (Finset (Fin n))).PairwiseDisjoint id then
                  (Copy.mk x (liftDirs c) h.1 h.2).pointMass y else 0))
              (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            have heq_u : (okC.image liftDirs).biUnion (fun D => okC.filter fun c =>
              liftDirs c = D) = okC := by
              ext c; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun ⟨_, _, hc, _⟩ => hc, fun hc => ⟨liftDirs c, ⟨c, hc, rfl⟩, hc, rfl⟩⟩
            rw [← heq_u, hbi]
            refine Finset.sum_congr rfl fun D _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c hc => congrArg _ (by
              have h := (Finset.mem_filter.mp hc).2
              generalize liftDirs c = D' at h ⊢; subst h
              by_cases hP : (∀ e ∈ D', e.Nonempty) ∧ (D' : Set (Finset (Fin n))).PairwiseDisjoint id
              · simp only [dite_eq_left hP]
              · simp only [dite_eq_right hP])
    lev_err := by
      dsimp only
      calc |levForm Bg Bg Bg - levForm g g g|
          ≤ |levForm Bg Bg Bg - levForm Tg Tg Tg| + |levForm Tg Tg Tg - levForm g g g| := by
            simpa [sub_eq_add_neg, add_assoc] using abs_add_le (levForm Bg Bg Bg - levForm Tg Tg Tg)
              (levForm Tg Tg Tg - levForm g g g)
        _ ≤ 3 * ε + 3 * ε := add_le_add hBg_Tg_lev hTg_lev
        _ = 6 * ε := by ring
    mean_err := by
      dsimp only
      have hEg_Tg : 0 ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Tg x) := by
        refine mul_nonneg (by positivity) ?_
        rw [Finset.sum_sub_distrib]
        have hsum_Tg : ∑ x, Tg x ≤ ∑ x, g x := by
          calc ∑ x, ∑ y, T_mat x y * g y = ∑ y, (∑ x, T_mat x y) * g y := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
            _ ≤ ∑ y, 1 * g y := Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right
                  (by
                    rw [Finset.sum_congr rfl fun x _ => hT_mat_symm x y]
                    exact hT_mat_row y) (hg0 y)
            _ = ∑ y, g y := by simp
        linarith
      have hETg_Bg : 0 ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (Tg x - Bg x) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
        dsimp only [Tg, Bg]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg fun y _ => by
          rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (hB_le_T x y)) (hg0 y)
      have h1_gTg : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Tg x) ≤ ε := by
        have hlev1 := (h17 (fun _ => 1) (fun _ => 1) (fun _ => by
          norm_num) (fun _ => by norm_num)).le
        have heq1 : levForm (fun x => g x - Tg x) (fun _ => 1) (fun _ => 1) =
            (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Tg x) := by
          unfold levForm dualFn
          simp [Fintype.expect_eq_sum_div_card, ZMod.card, Fintype.card_fin,
            zpow_neg, zpow_natCast, div_eq_inv_mul]
        rw [heq1] at hlev1; exact (le_abs_self _).trans hlev1
      have h1_TgBg : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (Tg x - Bg x) ≤ ε :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => le_abs_self _) (by
          positivity)).trans hTBg_L1
      have hsplit_sum : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Bg x) =
          (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (g x - Tg x) + (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (Tg x - Bg x) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨by linarith [hsplit_sum], by linarith [hsplit_sum]⟩
  }⟩

end BinarySteps.Increment

namespace BinarySteps.Increment

open Finset BinarySteps BinarySteps.Averaging BinarySteps.Multiscale
open scoped BigOperators

set_option autoImplicit false

/-- `√2 ^ (2 ^ (j + 1)) = 2 ^ (2 ^ j)`. -/
theorem sqrt_two_pow_succ (j : ℕ) : Real.sqrt 2 ^ 2 ^ (j + 1) = (2 : ℝ) ^ 2 ^ j := by
  rw [pow_succ, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

/-- The sum of `r ^ (2 ^ j)` is at most the sum of all positive powers of `r`. -/
theorem sum_pow_two_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (s : Finset ℕ) :
    ∑ j ∈ s, r ^ 2 ^ j ≤ r / (1 - r) := by
  have hsum := summable_geometric_of_lt_one h0 h1
  calc ∑ j ∈ s, r ^ 2 ^ j ≤ ∑ j ∈ s, r * r ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← pow_succ']
        exact pow_le_pow_of_le_one h0 h1.le (Nat.lt_two_pow_self (n := j))
    _ = r * ∑ j ∈ s, r ^ j := (Finset.mul_sum ..).symm
    _ ≤ r * ∑' j, r ^ j :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum s fun j _ => pow_nonneg h0 j) h0
    _ = r / (1 - r) := by rw [tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

/-- The progression form is homogeneous of degree three. -/
theorem levForm_smul {n : ℕ} (b : ℝ) (h : (Fin n → ZMod 3) → ℝ) :
    levForm (fun x => b * h x) (fun x => b * h x) (fun x => b * h x) = b ^ 3 * levForm h h h := by
  unfold levForm dualFn
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  have hinner : (𝔼 e, b * h (x + binWord e) * (b * h (x - binWord e))) =
      b ^ 2 * 𝔼 e, h (x + binWord e) * h (x - binWord e) := by
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun e _ => by ring
  rw [hinner]; ring

/-- A function between `0` and `b` has progression form at least `b ^ 2 (3 E v - 2 b)`. -/
theorem levForm_ge {n : ℕ} {v : (Fin n → ZMod 3) → ℝ} {b : ℝ} (hb0 : 0 ≤ b)
    (hv0 : ∀ x, 0 ≤ v x) (hvb : ∀ x, v x ≤ b) :
    b ^ 2 * (3 * ((3 : ℝ) ^ (-(n : ℤ)) * ∑ x, v x) - 2 * b) ≤ levForm v v v := by
  have hEv : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, v x = 𝔼 x, v x := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_inv_mul]
  rw [hEv]
  have hdu : ∀ x, dualFn v v x ≤ b * b := fun x =>
    Finset.expect_le Finset.univ_nonempty fun e _ => mul_le_mul (hvb _) (hvb _) (hv0 _) hb0
  have h1 : levForm (fun _ => b) v v - levForm v v v ≤ b ^ 2 * (b - 𝔼 x, v x) := by
    unfold levForm; rw [← Finset.expect_sub_distrib]
    calc _ ≤ 𝔼 x, b ^ 2 * (b - v x) := Finset.expect_le_expect fun x _ => by
            nlinarith [hdu x, hvb x, sub_nonneg.mpr (hvb x)]
      _ = _ := by rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const]
  have hdu2 : ∀ x, dualFn v (fun _ => b) x ≤ b * b := fun x =>
    Finset.expect_le Finset.univ_nonempty fun e _ => mul_le_mul (hvb _) le_rfl hb0 hb0
  have h2 : levForm (fun _ => b) (fun _ => b) v - levForm (fun _ => b) v v ≤
      b ^ 2 * (b - 𝔼 x, v x) := by
    rw [levForm_second _ _ v, levForm_second _ v v, ← Finset.expect_sub_distrib]
    calc _ ≤ 𝔼 x, b ^ 2 * (b - v x) := Finset.expect_le_expect fun x _ => by
            nlinarith [hdu2 x, hvb x, sub_nonneg.mpr (hvb x)]
      _ = _ := by rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const]
  have hconst : ∀ x : Fin n → ZMod 3, dualFn (fun _ => b) (fun _ => b) x = b * b := fun x =>
    Fintype.expect_const _
  have h3 : b ^ 3 - levForm (fun _ => b) (fun _ => b) v = b ^ 2 * (b - 𝔼 x, v x) := by
    rw [levForm_third]; simp_rw [hconst]; rw [← Finset.expect_mul]; ring
  linarith

/-- Disjoint site sets of prescribed sizes exist if the sizes add up to at most `n`. -/
theorem exists_disjoint_sites {n : ℕ} (s : ℕ → ℕ) (K : ℕ)
    (hs : ∑ j ∈ Finset.range (K + 1), s j ≤ n) :
    ∃ I : ℕ → Finset (Fin n), (∀ j ≤ K, (I j).card = s j) ∧
      ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := by
  let off : ℕ → ℕ := fun j => ∑ r ∈ Finset.range j, s r
  have hmono : ∀ a b, a ≤ b → off a ≤ off b := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => Nat.zero_le _
  refine ⟨fun j => Finset.univ.filter fun i : Fin n => off j ≤ i.1 ∧ i.1 < off (j + 1),
    fun j hj => ?_, fun j₁ j₂ hne => ?_⟩
  · have hup : off (j + 1) ≤ n := (hmono _ _ (by omega)).trans hs
    have hdiff : off (j + 1) = off j + s j := Finset.sum_range_succ s j
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (s j))))
      (fun i hi => ⟨i.1 - off j, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ h₁ i₂ h₂ heq => Fin.ext (by
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        have := congrArg Fin.val heq
        dsimp only at this; omega))
      (fun m _ => ⟨⟨off j + m.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans (Fintype.card_fin _)
  · rw [Finset.disjoint_left]; intro i h1 h2
    have h1 := (Finset.mem_filter.mp h1).2
    have h2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (j₁ + 1) j₂ hlt; omega
    · have := hmono (j₂ + 1) j₁ hgt; omega

/-- **Successive averaging.**  The stages are `j = K, …, 1, 0`, on disjoint site sets `I j`, with
accuracies `ε j` and minimal copy dimensions `m j`. -/
theorem iterate_scales {n K : ℕ} {I : ℕ → Finset (Fin n)}
    (hI : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂))
    {f : (Fin n → ZMod 3) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {α : ℝ} (hα : 0 < α) (hK : 1 ≤ α * 2 ^ 2 ^ K) {m ε : ℕ → ℝ}
    (hop : ∀ j ≤ K, ∀ g : (Fin n → ZMod 3) → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      Nonempty (AveragingOp (I j) (m j) (ε j) g))
    (hcopy : ∀ j ≤ K, ∀ C : Copy n, m j ≤ (C.dim : ℝ) → C.avg f ≤ α * Real.sqrt 2 ^ 2 ^ j) :
    ∃ v : (Fin n → ZMod 3) → ℝ, (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ α * Real.sqrt 2) ∧
      (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (f x - v x) ≤
        ∑ j ∈ Finset.Ico 0 (K + 1), α * 2 ^ 2 ^ j * (2 * ε j) ∧
      |levForm v v v - levForm f f f| ≤
        ∑ j ∈ Finset.Ico 0 (K + 1), (α * 2 ^ 2 ^ j) ^ 3 * (6 * ε j) := by
  classical
  have hstage : ∀ t ≤ K + 1, ∃ j, j + t = K + 1 ∧
      ∃ P : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℝ,
        MixtureDominated ((Finset.Ico j (K + 1)).biUnion I) P ∧
        (∀ x, ∑ y, P x y * f y ≤ α * Real.sqrt 2 ^ 2 ^ j) ∧
        (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (f x - ∑ y, P x y * f y) ≤
          ∑ i ∈ Finset.Ico j (K + 1), α * 2 ^ 2 ^ i * (2 * ε i) ∧
        |levForm (fun x => ∑ y, P x y * f y) (fun x => ∑ y, P x y * f y)
            (fun x => ∑ y, P x y * f y) - levForm f f f| ≤
          ∑ i ∈ Finset.Ico j (K + 1), (α * 2 ^ 2 ^ i) ^ 3 * (6 * ε i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨K + 1, rfl, fun x y => if x = y then 1 else 0, ?_, fun x => ?_, ?_, ?_⟩
      · simpa using mixtureDominated_id
      · simpa [sqrt_two_pow_succ] using (hf1 x).trans hK
      · simp
      · simp
    | succ t ih =>
      intro ht
      obtain ⟨j', hj', P, hP, hPb, hmean, hlev⟩ := ih (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
      have hjK : j ≤ K := by omega
      set v : (Fin n → ZMod 3) → ℝ := fun x => ∑ y, P x y * f y with hv
      have hv0 : ∀ x, 0 ≤ v x := fun x =>
        Finset.sum_nonneg fun y _ => mul_nonneg (hP.1 x y) (hf0 y)
      set β : ℝ := α * 2 ^ 2 ^ j with hβ
      have hβ0 : 0 < β := by positivity
      have hvβ : ∀ x, v x ≤ β := fun x => by
        have := hPb x
        rwa [sqrt_two_pow_succ] at this
      let g : (Fin n → ZMod 3) → ℝ := fun x => v x / β
      have hgv : ∀ x, β * g x = v x := fun x => mul_div_cancel₀ _ hβ0.ne'
      obtain ⟨B⟩ := hop j hjK g (fun x => div_nonneg (hv0 x) hβ0.le)
        fun x => (div_le_one hβ0).mpr (hvβ x)
      have hdisj : Disjoint ((Finset.Ico (j + 1) (K + 1)).biUnion I) (I j) := by
        rw [Finset.disjoint_biUnion_left]
        intro i hi
        exact hI i j (by have := (Finset.mem_Ico.mp hi).1; omega)
      obtain ⟨hdom, hbd⟩ := hP.comp hdisj B hf0
        (by positivity : 0 ≤ α * Real.sqrt 2 ^ 2 ^ j) (hcopy j hjK)
      have hunion : (Finset.Ico (j + 1) (K + 1)).biUnion I ∪ I j =
          (Finset.Ico j (K + 1)).biUnion I := by
        rw [Finset.union_comm, ← Finset.biUnion_insert]
        congr 1; ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hsum : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.Ico j (K + 1), F i =
          F j + ∑ i ∈ Finset.Ico (j + 1) (K + 1), F i := fun F =>
        Finset.sum_eq_sum_Ico_succ_bot (by omega) F
      rw [hunion] at hdom
      refine ⟨j, by omega, fun x y => ∑ z, B.B x z * P z y, hdom, hbd, ?_⟩
      have hout : ∀ x, ∑ y, (∑ z, B.B x z * P z y) * f y = β * ∑ z, B.B x z * g z := fun x => by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_left_comm, hgv z, hv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp only [hout, hsum]
      constructor
      · have hstep : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (v x - β * ∑ z, B.B x z * g z) ≤
            β * (2 * ε j) := by
          have heq : ∑ x, (v x - β * ∑ z, B.B x z * g z) =
              β * ∑ x, (g x - ∑ z, B.B x z * g z) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [mul_sub, hgv x]
          rw [heq, mul_left_comm]
          exact mul_le_mul_of_nonneg_left B.mean_err.2 hβ0.le
        have hsplit : ∑ x, (f x - β * ∑ z, B.B x z * g z) =
            ∑ x, (v x - β * ∑ z, B.B x z * g z) + ∑ x, (f x - v x) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hsplit, mul_add]
        exact add_le_add hstep hmean
      · have hstep : |levForm (fun x => β * ∑ z, B.B x z * g z) (fun x => β * ∑ z, B.B x z * g z)
            (fun x => β * ∑ z, B.B x z * g z) - levForm v v v| ≤ β ^ 3 * (6 * ε j) := by
          rw [levForm_smul, show v = fun x => β * g x from funext fun x => (hgv x).symm,
            levForm_smul, ← mul_sub, abs_mul, abs_of_pos (pow_pos hβ0 3)]
          exact mul_le_mul_of_nonneg_left B.lev_err (by positivity)
        exact (abs_sub_le _ (levForm v v v) _).trans (add_le_add hstep hlev)
  obtain ⟨j, hj, P, hP, hPb, hmean, hlev⟩ := hstage (K + 1) le_rfl
  obtain rfl : j = 0 := by omega
  exact ⟨fun x => ∑ y, P x y * f y,
    fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hP.1 x y) (hf0 y),
    fun x => by simpa using hPb x, hmean, hlev⟩

end BinarySteps.Increment

namespace BinarySteps.Increment

open Finset BinarySteps BinarySteps.Averaging BinarySteps.Multiscale
open scoped BigOperators

set_option autoImplicit false

/-- The averaging statement.  For `q ≥ 1`, sites `I` with `|I| ≥ n 2 ^ (-q - 2)`,
`n ≥ 2 ^ (H q)` and `0 ≤ g ≤ 1`, there is an averaging operator on `I` for `g` with accuracy
`2 ^ (-9 q)` and copies of dimension at least `n 2 ^ (-H q)`. -/
def AveragingStatement (H : ℕ) : Prop :=
  ∀ n q : ℕ, 1 ≤ q → ∀ I : Finset (Fin n),
    (n : ℝ) * (2 : ℝ) ^ (-((q : ℤ) + 2)) ≤ (I.card : ℝ) → (2 : ℝ) ^ (H * q) ≤ (n : ℝ) →
    ∀ g : (Fin n → ZMod 3) → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      Nonempty (AveragingOp I ((n : ℝ) * (2 : ℝ) ^ (-((H * q : ℕ) : ℤ)))
        ((2 : ℝ) ^ (-(9 * (q : ℤ)))) g)

/-! ## Bounding the density of sets without binary-step progressions -/

/-- Each line in a coordinate direction contains at most two points of the set. -/
theorem three_mul_card_le {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)} (hA : IsLevFree A) :
    3 * A.card ≤ 2 * 3 ^ n := by
  classical
  let e : Fin n → ZMod 3 := Pi.single ⟨0, hn⟩ 1
  have he : e ≠ 0 := fun h => by
    have := congrFun h ⟨0, hn⟩
    simp [e] at this
  have hb : ∀ i, e i = 0 ∨ e i = 1 := fun i => by
    by_cases hi : i = ⟨0, hn⟩
    · right; rw [hi]; simp [e]
    · left; simp [e, Pi.single_eq_of_ne hi]
  let F : (Fin n → ZMod 3) → ℕ := fun x => if x ∈ A then 1 else 0
  have hF : ∑ x, F x = A.card := by simp [F]
  have hshift : ∀ c : Fin n → ZMod 3, ∑ x, F (x + c) = A.card := fun c =>
    (Equiv.sum_comp (Equiv.addRight c) F).trans hF
  have hpt : ∀ x, F x + F (x + e) + F (x + 2 • e) ≤ 2 := fun x => by
    have := hA x e hb he
    dsimp only [F]
    split_ifs with h1 h2 h3 <;> first | exact absurd (this h1 h2 h3) id | norm_num
  calc 3 * A.card = ∑ x, (F x + F (x + e) + F (x + 2 • e)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hF, hshift, hshift]; ring
    _ ≤ ∑ _x : Fin n → ZMod 3, 2 := Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * 3 ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          smul_eq_mul, mul_comm]

/-- A copy inside the cube of dimension `n` has dimension at most `n`. -/
theorem copy_dim_le {n : ℕ} (C : Copy n) : C.dim ≤ n := by
  classical
  calc C.dim = ∑ _e ∈ C.dirs, 1 := by simp [Copy.dim]
    _ ≤ ∑ e ∈ C.dirs, e.card :=
        Finset.sum_le_sum fun e he => Finset.card_pos.mpr (C.nonempty e he)
    _ = (C.dirs.biUnion id).card := (Finset.card_biUnion C.disjoint).symm
    _ ≤ n := (Finset.card_le_univ _).trans (by simp)

/-- The progression form of a set without binary-step progressions counts the zero steps only. -/
theorem levForm_indicator {n : ℕ} {A : Finset (Fin n → ZMod 3)} (hA : IsLevFree A) :
    levForm (fun x => if x ∈ A then (1 : ℝ) else 0) (fun x => if x ∈ A then (1 : ℝ) else 0)
      (fun x => if x ∈ A then (1 : ℝ) else 0) =
      (A.card : ℝ) / (3 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
  have hofR := levExp_ofReal (fun x => if x ∈ A then (1 : ℝ) else 0)
    (fun x => if x ∈ A then (1 : ℝ) else 0) (fun x => if x ∈ A then (1 : ℝ) else 0)
  have hfun : (fun x : Fin n → ZMod 3 =>
      (((if x ∈ A then (1 : ℝ) else 0) : ℝ) : ℂ)) = indC A := by
    funext x; unfold indC; split_ifs <;> simp
  rw [hfun, levExp_ind_eq A hA, zpow_neg, zpow_natCast] at hofR
  exact_mod_cast hofR.symm

/-! ### The contradiction at a maximal weighted density -/

/-- Let `A` have no binary-step progressions and density `0 < α ≤ 2 / 3` with `α ^ (-2 H) ≤ n`.  It
is impossible that for all `j` every copy of dimension at least `n 2 ^ (-H 2 ^ j)` has density at
most `α √2 ^ (2 ^ j)`. -/
theorem false_of_copy_bounds {H n : ℕ} (hH : 4 ≤ H) (hav : AveragingStatement H)
    {A : Finset (Fin n → ZMod 3)} (hA : IsLevFree A) {α : ℝ}
    (hα : α = (A.card : ℝ) / (3 : ℝ) ^ n) (hα0 : 0 < α) (hα1 : α ≤ 2 / 3)
    (hn : α⁻¹ ^ (2 * H) ≤ (n : ℝ))
    (hcopy : ∀ (j : ℕ) (C : Copy n),
      (n : ℝ) * (2 : ℝ) ^ (-((H * 2 ^ j : ℕ) : ℤ)) ≤ (C.dim : ℝ) →
      C.avg (fun x => if x ∈ A then (1 : ℝ) else 0) ≤ α * Real.sqrt 2 ^ 2 ^ j) :
    False := by
  classical
  set f : (Fin n → ZMod 3) → ℝ := fun x => if x ∈ A then 1 else 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by dsimp only [f]; split_ifs <;> norm_num
  have hf1 : ∀ x, f x ≤ 1 := fun x => by dsimp only [f]; split_ifs <;> norm_num
  have hEf : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, f x = α := by
    rw [hα, zpow_neg, zpow_natCast, div_eq_inv_mul]; congr 1
    simp [f]
  -- The square `y = α ^ (-2)` is at least `9 / 4`, and `y ^ H ≤ n`.
  set y : ℝ := α⁻¹ ^ 2 with hy
  have hinv : 3 / 2 ≤ α⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hα0]; linarith
  have hy94 : 9 / 4 ≤ y := by rw [hy]; nlinarith only [hinv]
  have hyH : y ^ H ≤ (n : ℝ) := by rw [hy, ← pow_mul]; exact hn
  have hαy : α ^ 2 * y = 1 := by rw [hy, ← mul_pow, mul_inv_cancel₀ hα0.ne', one_pow]
  -- The first scale.
  have hex : ∃ K : ℕ, 1 ≤ α * (2 : ℝ) ^ 2 ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt α⁻¹ (by norm_num : (1 : ℝ) < 2)
    refine ⟨K, ?_⟩
    have h1 : α⁻¹ ≤ (2 : ℝ) ^ 2 ^ K := hK.le.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self (n := K)).le)
    calc 1 = α * α⁻¹ := (mul_inv_cancel₀ hα0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hα0.le
  obtain ⟨K, hK, hKy⟩ : ∃ K : ℕ, 1 ≤ α * (2 : ℝ) ^ 2 ^ K ∧ (2 : ℝ) ^ 2 ^ K ≤ y := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hk : Nat.find hex with
    | zero => norm_num; linarith
    | succ k =>
      have hlt : α * (2 : ℝ) ^ 2 ^ k < 1 := not_le.mp (Nat.find_min hex (by omega))
      have h1 : (2 : ℝ) ^ 2 ^ k ≤ α⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hα0, ← one_div, le_div_iff₀ (by positivity)]
        exact hlt.le
      rw [pow_succ 2 k, pow_mul, hy]
      exact pow_le_pow_left₀ (by positivity) h1 2
  -- The size thresholds of all stages.
  have hthr : ∀ j ≤ K, (2 : ℝ) ^ (H * 2 ^ j) ≤ (n : ℝ) := fun j hj => by
    calc (2 : ℝ) ^ (H * 2 ^ j) ≤ (2 : ℝ) ^ (H * 2 ^ K) :=
          pow_le_pow_right₀ (by norm_num)
            (Nat.mul_le_mul_left H (Nat.pow_le_pow_right (by norm_num) hj))
      _ = ((2 : ℝ) ^ 2 ^ K) ^ H := by rw [← pow_mul, mul_comm]
      _ ≤ y ^ H := pow_le_pow_left₀ (by positivity) hKy H
      _ ≤ n := hyH
  have hKn : 2 * (K + 1) ≤ n := by
    have h1 : 2 ^ (H * 2 ^ K) ≤ n := by exact_mod_cast hthr K le_rfl
    have h2 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have h3 : 2 ^ K + 1 ≤ H * 2 ^ K := by nlinarith only [hH, h2]
    calc 2 * (K + 1) ≤ 2 * 2 ^ K := by omega
      _ ≤ 2 * 2 ^ 2 ^ K := Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := 2 ^ K)).le
      _ = 2 ^ (2 ^ K + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := (Nat.pow_le_pow_right (by norm_num) h3).trans h1
  -- Disjoint site sets for all stages.
  let size : ℕ → ℕ := fun j => Nat.ceil ((n : ℝ) * (2 : ℝ) ^ (-(((2 ^ j : ℕ) : ℤ) + 2)))
  have hsize : ∑ j ∈ Finset.range (K + 1), size j ≤ n := by
    have hterm : ∀ j : ℕ, (2 : ℝ) ^ (-(((2 ^ j : ℕ) : ℤ) + 2)) = 1 / 4 * (1 / 2 : ℝ) ^ 2 ^ j :=
      fun j => by
        rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div_pow]
        norm_num; ring
    have h1 : (∑ j ∈ Finset.range (K + 1), (size j : ℝ)) ≤ n / 4 + ((K + 1 : ℕ) : ℝ) := by
      calc ∑ j ∈ Finset.range (K + 1), (size j : ℝ)
          ≤ ∑ j ∈ Finset.range (K + 1), ((n : ℝ) / 4 * (1 / 2 : ℝ) ^ 2 ^ j + 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine (Nat.ceil_lt_add_one (by positivity)).le.trans (le_of_eq ?_)
            rw [hterm]; ring
        _ = (n : ℝ) / 4 * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ 2 ^ j + ((K + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ (n : ℝ) / 4 * 1 + ((K + 1 : ℕ) : ℝ) := by
            gcongr
            exact (sum_pow_two_pow_le (by norm_num) (by norm_num) _).trans (by norm_num)
        _ = _ := by rw [mul_one]
    have h2 : (2 : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hKn
    have h3 : ((∑ j ∈ Finset.range (K + 1), size j : ℕ) : ℝ) ≤ n := by
      push_cast at h1 h2 ⊢; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast h3
  obtain ⟨I, hIcard, hIdisj⟩ := exists_disjoint_sites size K hsize
  -- All stages.
  obtain ⟨v, hv0, hvb, hmean, hlev⟩ := iterate_scales hIdisj hf0 hf1 hα0 hK
    (m := fun j => (n : ℝ) * (2 : ℝ) ^ (-((H * 2 ^ j : ℕ) : ℤ)))
    (ε := fun j => (2 : ℝ) ^ (-(9 * ((2 ^ j : ℕ) : ℤ))))
    (fun j hj g hg0 hg1 => hav n (2 ^ j) Nat.one_le_two_pow (I j)
      (by rw [hIcard j hj]; exact Nat.le_ceil _) (hthr j hj) g hg0 hg1)
    (fun j _ C hC => hcopy j C hC)
  have hε : ∀ j : ℕ, (2 : ℝ) ^ (-(9 * ((2 ^ j : ℕ) : ℤ))) = (1 / 512 : ℝ) ^ 2 ^ j := fun j => by
    rw [zpow_neg, zpow_mul, zpow_natCast, ← inv_pow]; norm_num
  have hmean' : (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, (f x - v x) ≤ 2 * α * (1 / 255) := by
    refine hmean.trans ?_
    calc ∑ j ∈ Finset.Ico 0 (K + 1), α * 2 ^ 2 ^ j * (2 * (2 : ℝ) ^ (-(9 * ((2 ^ j : ℕ) : ℤ))))
        = 2 * α * ∑ j ∈ Finset.Ico 0 (K + 1), (1 / 256 : ℝ) ^ 2 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hε, show (1 / 256 : ℝ) = 2 * (1 / 512) by norm_num, mul_pow]; ring
      _ ≤ 2 * α * (1 / 255) := by
          gcongr
          exact (sum_pow_two_pow_le (by norm_num) (by norm_num) _).trans (by norm_num)
  have hlev' : |levForm v v v - levForm f f f| ≤ 6 * α ^ 3 * (1 / 63) := by
    refine hlev.trans ?_
    calc ∑ j ∈ Finset.Ico 0 (K + 1),
          (α * 2 ^ 2 ^ j) ^ 3 * (6 * (2 : ℝ) ^ (-(9 * ((2 ^ j : ℕ) : ℤ))))
        = 6 * α ^ 3 * ∑ j ∈ Finset.Ico 0 (K + 1), (1 / 64 : ℝ) ^ 2 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hε, show (1 / 64 : ℝ) = 2 ^ 3 * (1 / 512) by norm_num, mul_pow (2 ^ 3 : ℝ),
            mul_pow α, ← pow_mul (2 : ℝ), ← pow_mul (2 : ℝ), mul_comm (2 ^ j) 3]
          ring
      _ ≤ 6 * α ^ 3 * (1 / 63) := by
          gcongr
          exact (sum_pow_two_pow_le (by norm_num) (by norm_num) _).trans (by norm_num)
  -- The zero steps.
  have hdiag : levForm f f f ≤ α ^ 3 / 8 := by
    have h2n : 8 * y ≤ (2 : ℝ) ^ n := by
      have h1 : 8 ≤ y ^ 3 := by nlinarith only [hy94, sq_nonneg y, mul_self_nonneg (y - 9 / 4)]
      have h2 : y ^ 4 ≤ y ^ H := pow_le_pow_right₀ (by linarith) hH
      have h3 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h4 : 8 * y ≤ y ^ 4 := by
        calc 8 * y ≤ y ^ 3 * y := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = y ^ 4 := by ring
      linarith
    rw [levForm_indicator hA, ← hα]
    have h5 : ((2 : ℝ) ^ n)⁻¹ ≤ α ^ 2 / 8 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) = α ^ 2 / 8 * (8 * y) := by linear_combination -hαy
        _ ≤ α ^ 2 / 8 * 2 ^ n := by gcongr
    calc α * ((2 : ℝ) ^ n)⁻¹ ≤ α * (α ^ 2 / 8) := mul_le_mul_of_nonneg_left h5 hα0.le
      _ = α ^ 3 / 8 := by ring
  -- The lower bound.
  have hEv : 253 / 255 * α ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∑ x, v x := by
    rw [Finset.sum_sub_distrib, mul_sub, hEf] at hmean'
    linarith
  have hlow := levForm_ge (by positivity : 0 ≤ α * Real.sqrt 2) hv0 hvb
  have hs : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq : (α * Real.sqrt 2) ^ 2 = 2 * α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsq] at hlow
  have hfin : 2 * α ^ 2 * (146 / 1000 * α) ≤ levForm v v v := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlow
    have := mul_le_mul_of_nonneg_left hs hα0.le
    linarith
  have hup := (abs_le.mp hlev').2
  nlinarith only [hfin, hup, hdiag, pow_pos hα0 3]

/-- **Density bound from the averaging statement**, with no constant factor and for all `n ≥ 1`. -/
theorem density_le_of_averaging {H : ℕ} (hH : 4 ≤ H) (hav : AveragingStatement H) :
    ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (Fin n → ZMod 3), IsLevFree A →
      (A.card : ℝ) / (3 : ℝ) ^ n ≤ (n : ℝ) ^ (-(1 / (2 * (H : ℝ)))) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn A₀ hA₀
  by_contra hlt
  push Not at hlt
  set c : ℝ := 1 / (2 * (H : ℝ)) with hc
  have hHR : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hc0 : 0 < c := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- A set of maximal size in dimension `n`.
  obtain ⟨A, hAmem, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B : Finset (Fin n → ZMod 3) => IsLevFree B) Finset.card
    ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀⟩⟩
  have hA : IsLevFree A := (Finset.mem_filter.mp hAmem).2
  set α : ℝ := (A.card : ℝ) / (3 : ℝ) ^ n with hα
  have hmax' : ∀ k : ℕ, k = n → ∀ B : Finset (Fin k → ZMod 3), IsLevFree B →
      (B.card : ℝ) / (3 : ℝ) ^ k ≤ α := by
    rintro k rfl B hB
    have := hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
    rw [hα]; gcongr
  have hαn : (n : ℝ) ^ (-c) < α := hlt.trans_le (hmax' n rfl A₀ hA₀)
  have hα0 : 0 < α := (Real.rpow_pos_of_pos hnR _).trans hαn
  have hα1 : α ≤ 2 / 3 := by
    have h1 : (3 : ℝ) * A.card ≤ 2 * 3 ^ n := by exact_mod_cast three_mul_card_le hn hA
    rw [hα, div_le_iff₀ (by positivity)]; linarith
  refine false_of_copy_bounds hH hav hA hα hα0 hα1 ?_ fun j C hC => ?_
  · have h1 : α⁻¹ ≤ (n : ℝ) ^ c := by
      rw [inv_le_comm₀ hα0 (by positivity), ← Real.rpow_neg hnR.le]; exact hαn.le
    calc α⁻¹ ^ (2 * H) ≤ ((n : ℝ) ^ c) ^ (2 * H) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hα0.le) h1 _
      _ = (n : ℝ) ^ (c * (2 * H : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      _ = n := by
          rw [show c * ((2 * H : ℕ) : ℝ) = 1 by rw [hc]; push_cast; field_simp, Real.rpow_one]
  · obtain ⟨hfree, hdens⟩ := C.pullback_isLevFree hA
    have hk0 : (0 : ℝ) < C.dim := lt_of_lt_of_le (by positivity) hC
    have hk1 : 1 ≤ C.dim := by exact_mod_cast hk0
    have h1s : (1 : ℝ) ≤ Real.sqrt 2 ^ 2 ^ j :=
      one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
    rw [← hdens]
    rcases lt_or_eq_of_le (copy_dim_le C) with hkn | hkn
    · refine (ih C.dim hkn hk1 _ hfree).trans ?_
      calc (C.dim : ℝ) ^ (-c) ≤ ((n : ℝ) * (2 : ℝ) ^ (-((H * 2 ^ j : ℕ) : ℤ))) ^ (-c) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hC (by linarith)
        _ = (n : ℝ) ^ (-c) * Real.sqrt 2 ^ 2 ^ j := by
            rw [Real.mul_rpow hnR.le (by positivity)]
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
            congr 1
            rw [hc]; push_cast; field_simp
        _ ≤ α * Real.sqrt 2 ^ 2 ^ j := mul_le_mul_of_nonneg_right hαn.le (by positivity)
    · exact (hmax' C.dim hkn _ hfree).trans (le_mul_of_one_le_right hα0.le h1s)

end BinarySteps.Increment

namespace BinarySteps.Increment

open Finset BinarySteps BinarySteps.Multiscale

set_option autoImplicit false

/-- **Quantitative averaging on prescribed sites**, from the inverse hypothesis. -/
theorem averagingStatement_of_inverse {C₀ D H : ℕ} (hM : Margins C₀ D H)
    (hInv : PolyGlobalInverseHyp C₀) : AveragingStatement H := by
  intro n q hq I hI hn g hg0 hg1
  obtain ⟨h16, hP, hNI, hμ, hdim⟩ := hM.sizes hq rfl hI hn
  refine prescribed_site_averaging (hM.stage hq rfl).1 h16 ?_ hP hNI (exp_loss_le hμ) hdim hg0 hg1
  intro w h₁ h₂ hw hh₁ hh₂ hcor
  obtain ⟨v, hv, hE⟩ := hInv n 1 (Or.inl rfl) ((2 : ℝ) ^ (-(9 * (q : ℤ)))) (by positivity)
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) w h₁ h₂ hw hh₁ hh₂ hcor
  exact ⟨v, hv, degProj_ge_of_decayEnergy C₀ q hw hv hE rfl⟩

/-- The density bound for general constants. -/
theorem lev_free_density_of_margins {C₀ D H : ℕ} (hM : Margins C₀ D H)
    (hInv : PolyGlobalInverseHyp C₀) (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 3))
    (hA : BinarySteps.IsLevFree A) :
    (A.card : ℝ) / (3 : ℝ) ^ n ≤ (n : ℝ) ^ (-(1 / (2 * (H : ℝ)))) :=
  density_le_of_averaging (by have := hM.dimension; omega) (averagingStatement_of_inverse hM hInv)
    n hn A hA

/-- **Density bound for sets without binary-step progressions.**  If the global inverse holds with
exponent `36864`, then for all `n ≥ 1` the density is at most `n ^ (-1 / 33554432)`. -/
theorem density_of_inverse
    (hInv : PolyGlobalInverseHyp 36864)
    (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 3))
    (hA : BinarySteps.IsLevFree A) :
    (A.card : ℝ) / (3 : ℝ) ^ n ≤ (n : ℝ) ^ (-(1 : ℝ) / 33554432) := by
  refine (lev_free_density_of_margins margins_explicit hInv n hn A hA).trans (le_of_eq ?_)
  congr 1; norm_num

end BinarySteps.Increment

namespace BinarySteps

/-- The density of a set avoiding binary-step progressions is at most
`n ^ (−1 / 33554432)` in every positive dimension. -/
theorem density : Claim :=
  Increment.density_of_inverse Inverse.global_inverse

#print axioms density

end BinarySteps
