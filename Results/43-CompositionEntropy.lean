-- STATEMENT ONLY · Release 43
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
When does entropy become Gaussian?

Distribute m identical objects among n labelled boxes, choosing uniformly
among all possible allocations. Empty boxes are allowed.

Let pⱼ be the fraction of boxes containing exactly j objects. Consider
the Shannon entropy H = −∑ pⱼ log pⱼ.

As n → ∞, the standardized entropy converges in distribution to a
standard normal if and only if

• m ≥ n^(1−ε) eventually for every ε > 0, and
• m = o(n³).

All moments converge in this range. Outside it, no choice of centering
and scaling can give a standard normal limit.

---

Choose a nonnegative integer solution to x₁ + … + xₙ = m uniformly at
random. Each xᵢ is the number of objects in box i. The total m may vary
arbitrarily with n. We use natural logarithms and set 0 log 0 = 0.

Standardizing means subtracting the mean of H and dividing by its standard
deviation, which must be positive eventually. Both signed and absolute
moments of every nonnegative integer order converge to the corresponding
standard normal moments. The alternative center and positive scale may be
any deterministic sequences.

For eventually positive m, let T be 2n times the Kullback–Leibler divergence
from this empirical distribution to the geometric law on {0, 1, …} of mean m/n.
Put L = log n / log(1 + n/m). Then (T − L)/√(2L) converges in distribution
to a standard normal exactly when the same lower condition holds and
m = o(n log n / (log log n)²).

For random weak compositions see Bevan and Threlfall, arXiv:2309.06287.
For the cubic threshold for distinct parts in positive compositions see
Czabarka, Marsili and Székely, arXiv:1209.5764, §§3–4.
For conditional moment convergence see Janson, Moment convergence in
conditional limit theorems, and for entropy estimation with Poisson counts
see Grassberger, arXiv:physics/0307138.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal

/-- Each point in the finite sample space has mass 1/card. -/
def uniformLaw (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact_mod_cast Fintype.card_ne_zero
    · exact ENNReal.natCast_ne_top _)

theorem uniformLaw_apply {α : Type} [Fintype α] [Nonempty α] (a : α) :
    uniformLaw α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

theorem uniformLaw_measure {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (s : Set α) (hs : MeasurableSet s) [Fintype s] :
    (uniformLaw α).toMeasure s = Fintype.card s / (Fintype.card α : ℝ≥0∞) := by
  classical
  rw [PMF.toMeasure_apply _ hs, tsum_fintype, Finset.sum_indicator_eq_sum_filter,
    Fintype.card_subtype]
  simp only [uniformLaw_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

namespace WeakComposition.Samples

variable {A : Type*} [Fintype A]

/-- The finite weak-composition shell: the bound on each part follows from
the total, so it does not remove any natural-valued composition. -/
def Shell (n s : ℕ) := {w : Fin n → Fin (s + 1) // ∑ i, (w i).val = s}

def NaturalShell (n s : ℕ) := {w : Fin n → ℕ // ∑ i, w i = s}

noncomputable instance shellFintype (n s : ℕ) : Fintype (Shell n s) := by
  classical
  unfold Shell
  infer_instance

/-- The bounded finite representation is exactly the full natural shell. -/
def shellEquivNatural (n s : ℕ) : Shell n s ≃ NaturalShell n s where
  toFun w := ⟨fun i => (w.1 i).val, w.2⟩
  invFun w := ⟨fun i => ⟨w.1 i, by
    have h := Finset.single_le_sum (f := w.1) (fun j _ => Nat.zero_le (w.1 j))
      (Finset.mem_univ i)
    rw [w.2] at h
    omega⟩, w.2⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv w := by
    apply Subtype.ext
    rfl

/-- Number of members of a finite type satisfying a predicate. -/
noncomputable def count (p : A → Prop) : ℕ :=
  by
    classical
    exact Fintype.card {a : A // p a}

/-- Every nonempty coordinate set supports every natural total. -/
theorem shell_nonempty {n s : ℕ} (hn : 0 < n) : Nonempty (Shell n s) := by
  classical
  let z : Fin n := ⟨0, hn⟩
  let v : Fin n → ℕ := fun i => if i = z then s else 0
  have hv : (∑ i, v i) = s := by simp [v]
  exact ⟨(shellEquivNatural n s).symm ⟨v, hv⟩⟩

/-- Histogram mass of a finite degree word. -/
noncomputable def degreeFrequency {n m : ℕ} (d : Fin n → Fin m) (k : Fin m) : ℝ :=
  (count (fun i : Fin n => d i = k) : ℝ) / n

/-- Shannon entropy of the literal histogram; zero masses contribute zero. -/
noncomputable def degreeEntropy {n m : ℕ} (d : Fin n → Fin m) : ℝ :=
  -∑ k : Fin m, degreeFrequency d k * Real.log (degreeFrequency d k)

/-- The geometric probability at a natural degree, for positive mean. -/
noncomputable def geometricMass (lam : ℝ) (k : ℕ) : ℝ :=
  (1 / (1 + lam)) * (lam / (1 + lam)) ^ k

/-- Finite empirical relative entropy against the full geometric law. -/
noncomputable def degreeDeviance {n m : ℕ} (d : Fin n → Fin m) (lam : ℝ) : ℝ :=
  ∑ k : Fin m, degreeFrequency d k *
    Real.log (degreeFrequency d k / geometricMass lam k.val)

/-- The unrestricted natural-valued weak-composition type is finite via the
    already checked bounded-shell equivalence. -/
noncomputable instance naturalShellFintype (n s : ℕ) : Fintype (NaturalShell n s) :=
  Fintype.ofEquiv (Shell n s) (shellEquivNatural n s)

theorem natural_shell_nonempty {n s : ℕ} (hn : 0 < n) : Nonempty (NaturalShell n s) := by
  obtain ⟨w⟩ := shell_nonempty (n := n) (s := s) hn
  exact ⟨shellEquivNatural n s w⟩

/-- Uniform finite-shell expectation, as a real-linear map. -/
noncomputable def shellAverage (n s : ℕ) : (NaturalShell n s → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ w : NaturalShell n s, f w) / Fintype.card (NaturalShell n s)
  map_add' f g := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

end WeakComposition.Samples

namespace WeakComposition.Occupancy
open WeakComposition.Samples

/-- Empirical Shannon entropy (in nats, `0 * log 0 = 0`) of a weak composition. -/
noncomputable def empEntropy {n m : ℕ} (w : NaturalShell n m) : ℝ :=
  degreeEntropy ((shellEquivNatural n m).symm w).1

/-- Geometric deviance `T = 2 n D` on `NaturalShell n m`, equal to `0` at `m = 0`. -/
noncomputable def geomDeviance {n m : ℕ} (w : NaturalShell n m) : ℝ :=
  2 * (n : ℝ) * degreeDeviance ((shellEquivNatural n m).symm w).1 ((m : ℝ) / (n : ℝ))

end WeakComposition.Occupancy

namespace WeakComposition.CompositionSparseRegime

/-- Logarithmic scale `L = log n / (-log q)` where `q = m / (m + n)`. -/
noncomputable def shellScaleL (n m : ℕ) : ℝ :=
  Real.log (n : ℝ) / (-Real.log ((m : ℝ) / ((m : ℝ) + n)))

end WeakComposition.CompositionSparseRegime

namespace WeakComposition.CompositionEntropyClassification
open Samples Occupancy CompositionSparseRegime

noncomputable def cubic (n m : ℕ → ℕ) (i : ℕ) := (m i : ℝ) / (n i : ℝ) ^ 3

def GaussianTransform {n m : ℕ → ℕ} (hn : ∀ i, 0 < n i) (F : ℕ → ℝ → ℝ) : Prop :=
  letI : ∀ i, Nonempty (NaturalShell (n i) (m i)) := fun i => natural_shell_nonempty (hn i)
  letI : ∀ i, MeasurableSpace (NaturalShell (n i) (m i)) := fun _ => ⊤
  TendstoInDistribution (fun i (w : NaturalShell (n i) (m i)) => F i (empEntropy w))
    atTop id (fun i => (uniformLaw (NaturalShell (n i) (m i))).toMeasure)
    (gaussianReal 0 1)

def shellVarianceH (n m : ℕ) := shellAverage n m
  (fun w => (empEntropy w - shellAverage n m empEntropy) ^ 2)

def standardizedH (n m : ℕ) (w : NaturalShell n m) :=
  (empEntropy w - shellAverage n m empEntropy) / Real.sqrt (shellVarianceH n m)

def GaussianMoments {n m : ℕ → ℕ} (hn : ∀ i, 0 < n i)
    (X : ∀ i, NaturalShell (n i) (m i) → ℝ) : Prop :=
  letI : ∀ i, Nonempty (NaturalShell (n i) (m i)) := fun i => natural_shell_nonempty (hn i)
  letI : ∀ i, MeasurableSpace (NaturalShell (n i) (m i)) := fun _ => ⊤
  TendstoInDistribution X atTop id
    (fun i => (uniformLaw (NaturalShell (n i) (m i))).toMeasure)
    (gaussianReal 0 1) ∧
  ∀ k : ℕ, Tendsto (fun i => shellAverage (n i) (m i) (fun w => |X i w| ^ k))
    atTop (𝓝 (∫ x, |x| ^ k ∂gaussianReal 0 1))

def StandardLimit (n m : ℕ → ℕ) (hn : ∀ i, 0 < n i) : Prop :=
  (∀ᶠ i in atTop, 0 < shellVarianceH (n i) (m i)) ∧
  GaussianMoments (m := m) hn (fun i => standardizedH (n i) (m i))

def Growth (n m : ℕ → ℕ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (n i : ℝ) ^ (1 - ε) ≤ (m i : ℝ)) ∧
  Tendsto (cubic n m) atTop (𝓝 0)

def StandardWeak (n m : ℕ → ℕ) (hn : ∀ i, 0 < n i) : Prop :=
  (∀ᶠ i in atTop, 0 < shellVarianceH (n i) (m i)) ∧
  GaussianTransform (m := m) hn (fun i x =>
    (x - shellAverage (n i) (m i) empEntropy) / Real.sqrt (shellVarianceH (n i) (m i)))

def AffineLimit (n m : ℕ → ℕ) (hn : ∀ i, 0 < n i) : Prop :=
  ∃ a b : ℕ → ℝ, (∀ᶠ i in atTop, 0 < b i) ∧
    GaussianTransform (m := m) hn (fun i x => (x - a i) / b i)

def Lstat (n m : ℕ) (w : NaturalShell n m) :=
  (geomDeviance w - shellScaleL n m) / Real.sqrt (2 * shellScaleL n m)

def LLimit (n m : ℕ → ℕ) (hn : ∀ i, 0 < n i) : Prop :=
  letI : ∀ i, Nonempty (NaturalShell (n i) (m i)) := fun i => natural_shell_nonempty (hn i)
  letI : ∀ i, MeasurableSpace (NaturalShell (n i) (m i)) := fun _ => ⊤
  TendstoInDistribution (fun i => Lstat (n i) (m i)) atTop id
    (fun i => (uniformLaw (NaturalShell (n i) (m i))).toMeasure)
    (gaussianReal 0 1)

/-- Both Gaussian classifications, together with signed moment convergence. -/
def Claim : Prop :=
  ∀ n m : ℕ → ℕ, ∀ hn : ∀ i, 0 < n i, Tendsto n atTop atTop →
    (Growth n m ↔ StandardLimit n m hn) ∧
    (StandardLimit n m hn ↔ StandardWeak n m hn) ∧
    (StandardWeak n m hn ↔ AffineLimit n m hn) ∧
    (Growth n m → ∀ k : ℕ, Tendsto (fun i => shellAverage (n i) (m i)
      (fun w => standardizedH (n i) (m i) w ^ k)) atTop
      (𝓝 (∫ z, z ^ k ∂gaussianReal 0 1))) ∧
    ((∀ᶠ i in atTop, 0 < m i) → (LLimit n m hn ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (n i : ℝ) ^ (1 - ε) ≤ (m i : ℝ)) ∧
      Tendsto (fun i => (m i : ℝ) / ((n i : ℝ) * Real.log (n i : ℝ) /
        (Real.log (Real.log (n i : ℝ))) ^ 2)) atTop (𝓝 0)))

end WeakComposition.CompositionEntropyClassification

end
