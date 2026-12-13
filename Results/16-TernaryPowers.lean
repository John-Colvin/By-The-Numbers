-- STATEMENT ONLY · Release 16
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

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
