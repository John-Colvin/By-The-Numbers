-- STATEMENT ONLY · Release 48
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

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
