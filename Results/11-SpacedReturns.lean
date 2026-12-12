-- STATEMENT ONLY · Release 11
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Take n steps of the odd Collatz map. Suppose the first and last terms each have at least two 1s in binary, all equally spaced.

For n ≥ 3, each of the n+1 terms has at most n² bits.

For n = 1 to 13, the exact counts of possible starts are
2, 3, 2, 2, 6, 0, 4, 1, 2, 2, 0, 9, 0.

---

The spacing and the number of 1s may differ between the endpoints.
There is no condition on intermediate terms. For positive odd x,
obtain T(x) by halving 3x + 1 until it is odd.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz.SpacedReturns
set_option autoImplicit false

def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- The Syracuse map on positive odd integers. See T. Tao,
“Almost all orbits of the Collatz map attain almost bounded values”,
eq. (1.1), https://arxiv.org/pdf/1909.03562#page=4. -/
def T (x : ℕ) : ℕ := oddPart (3 * x + 1)

/-- For P, m ≥ 1, the m binary 1s occupy positions 0, P, …, (m−1)P.
There are P−1 zeros between consecutive 1s. -/
def repunit (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + 2 ^ P * repunit P i

def EquallySpaced (x : ℕ) : Prop :=
  ∃ P m : ℕ, 1 ≤ P ∧ 2 ≤ m ∧ x = repunit P m

def Starts (n x : ℕ) : Prop := EquallySpaced x ∧ EquallySpaced (T^[n] x)

def BitBound : Prop :=
  ∀ n x : ℕ, 3 ≤ n → Starts n x → ∀ i ≤ n, T^[i] x < 2 ^ (n ^ 2)

def Count (n c : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x, x ∈ s ↔ Starts n x) ∧ s.card = c

def ExactCounts : Prop :=
  Count 1 2 ∧ Count 2 3 ∧ Count 3 2 ∧ Count 4 2 ∧ Count 5 6 ∧ Count 6 0 ∧
  Count 7 4 ∧ Count 8 1 ∧ Count 9 2 ∧ Count 10 2 ∧ Count 11 0 ∧ Count 12 9 ∧ Count 13 0

end Collatz.SpacedReturns
