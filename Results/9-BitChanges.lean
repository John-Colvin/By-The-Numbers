-- STATEMENT ONLY · Release 9
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Take any N consecutive, pairwise distinct terms of an odd Collatz orbit.

Write each in binary and count the places where neighbouring bits differ.

Fix any 0 < p < 1. For sufficiently large N, at least pN of these counts are ≥ c log N, where c > 0 depends only on p.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
Count adjacent unequal bits within each number, without leading zeros.
For example, 111001011 has four such pairs. The logarithm is natural.

The threshold for N may depend on p alone. The same c and threshold
work for every starting number.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Computability.Encoding
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- On positive odd integers this is the Syracuse map. See T. Tao,
“Almost all orbits of the Collatz map attain almost bounded values”,
eq. (1.1), https://arxiv.org/pdf/1909.03562#page=4. -/
def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- Binary digits, least significant first. Reversing the order leaves
the number of adjacent unequal pairs unchanged. -/
def canonicalWord (n : ℕ) : List Bool := Computability.encodeNat n

def changes : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b :: c :: w => if b = c then changes (c :: w) else changes (c :: w) + 1

def bitChanges (n : ℕ) : ℕ := changes (canonicalWord n)

namespace RunWindow
open Finset Filter

/-- The N terms start at x and end at the (N−1)st iterate. -/
def Distinct (x N : ℕ) : Prop :=
  Set.InjOn (fun j => T^[j] x) (Set.Iio N)

noncomputable def countAbove (x N : ℕ) (c : ℝ) : ℕ := by
  classical
  exact ((range N).filter fun j => c * Real.log N ≤ (bitChanges (T^[j] x) : ℝ)).card

def AtLeastHalf : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ x : ℕ, Odd x → Distinct x N → N ≤ 2 * countAbove x N c

def AnyFixedProportion : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℕ, Odd x → Distinct x N → p * N ≤ (countAbove x N c : ℝ)

end RunWindow
end Collatz
