-- STATEMENT ONLY · Release 10
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Let x and y be two terms, n ≥ 1 steps apart, in an odd Collatz orbit, with x first.

Suppose the binary expansion of each contains at least two 1s, all equally spaced.

Then there are fewer than 2n zeros between consecutive 1s in x, with exactly two exceptions.

9 → 7
129 → 97 → 73

---

For positive odd x, obtain T(x) by halving 3x + 1 until it is odd.
The spacing and the number of 1s may differ between x and y.
There is no condition on the intervening terms.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz.EquallySpacedOnes
set_option autoImplicit false

/-- The Syracuse map on positive odd integers. See T. Tao,
“Almost all orbits of the Collatz map attain almost bounded values”,
eq. (1.1), https://arxiv.org/pdf/1909.03562#page=4. -/
def T (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- For P, m ≥ 1, the m binary 1s occupy positions 0, P, …, (m−1)P.
There are P−1 zeros between consecutive 1s. -/
def repunit (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + 2 ^ P * repunit P i

/-- A violation of the proposed bound, with independent spacings P and Q. -/
def Exception (x y n : ℕ) : Prop :=
  1 ≤ n ∧ T^[n] x = y ∧
  ∃ P Q m l : ℕ, 1 ≤ P ∧ 1 ≤ Q ∧ 2 ≤ m ∧ 2 ≤ l ∧
    x = repunit P m ∧ y = repunit Q l ∧ 2 * n ≤ P - 1

def Claim : Prop :=
  ∀ x y n : ℕ, Exception x y n ↔
    (x = 9 ∧ y = 7 ∧ n = 1) ∨ (x = 129 ∧ y = 73 ∧ n = 2)

end Collatz.EquallySpacedOnes
