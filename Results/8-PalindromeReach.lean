-- STATEMENT ONLY · Release 8
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Fix any α between 0 and ½. Among W-bit odd numbers not divisible by 3, the fraction reachable from a binary palindrome in at most αW odd Collatz steps falls exponentially as W grows.

The starting palindrome can be arbitrarily long.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros. Only the starting number must be a palindrome.
Zero steps are allowed.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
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

def BinaryPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

namespace PalindromeReach
open Finset Filter
open scoped Topology

/-- The W-bit odd positive integers not divisible by three. -/
noncomputable def targets (W : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2 ^ (W - 1)) (2 ^ W)).filter (fun y => Odd y ∧ ¬ 3 ∣ y)

/-- Count each target once, regardless of the number of starts or arrival times. -/
noncomputable def reached (W R : ℕ) : Finset ℕ := by
  classical
  exact (targets W).filter fun y =>
    ∃ n : ℕ, 0 < n ∧ BinaryPalindrome n ∧ ∃ r ≤ R, T^[r] n = y

noncomputable def fraction (W R : ℕ) : ℝ :=
  ((reached W R).card : ℝ) / (targets W).card

def ExponentialSparsity : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℕ in atTop,
      fraction W ⌊α * W⌋₊ ≤ Real.exp (-(c * W))

/-- The fraction tends to zero even for W/2 − 2√(W log W) steps,
where log is the natural logarithm. -/
def VanishingNearHalf : Prop :=
  Tendsto (fun W : ℕ => fraction W
    ⌊(W : ℝ) / 2 - 2 * Real.sqrt ((W : ℝ) * Real.log W)⌋₊) atTop (𝓝 0)

end PalindromeReach
end Collatz
