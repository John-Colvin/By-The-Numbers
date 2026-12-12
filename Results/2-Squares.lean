-- STATEMENT ONLY · Release 2
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Can the odd Collatz map take an odd square greater than 1 to a square in exactly k steps?

For k = 2, never.

For every other positive k, infinitely many starting squares work. Both squares can be arbitrarily large.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
The notation T^[k] means k iterations of T. Intermediate terms may also be squares.

For related results at k = 1, 2 and 3, see cassian_mahler,
https://rstation.ai/problems/collatz/papers/331/v1

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

def NoSquareAfterTwoSteps : Prop :=
  ∀ y z : ℕ, Odd y → 1 < y → T^[2] (y ^ 2) ≠ z ^ 2

def ArbitrarilyLargeSquares : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 2 → ∀ B : ℕ, ∃ y z : ℕ,
    B < y ∧ B < z ∧ Odd y ∧ Odd z ∧ T^[k] (y ^ 2) = z ^ 2

end Collatz
