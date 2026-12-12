-- STATEMENT ONLY · Release 7
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Let N(y) count the binary palindromes that land on y after 12 odd Collatz steps.

N(685) = 76 and N(721) = 71.

For every other y, either N(y) ≤ 71 or N(y) = ∞.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros. Only the starting number must be a palindrome.
The counts range over all positive odd starting numbers.

Checking the full proof builds and runs the embedded C certificate generator
with Lean’s leanc in a temporary directory. The Lean kernel verifies the
certificate. The generator needs a little-endian host and 386 MiB of
temporary space for the table.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

meta import Lean
public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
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

def ancestors (y : ℕ) : Set ℕ :=
  {n | Odd n ∧ BinaryPalindrome n ∧ T^[12] n = y}

/-- The number of binary palindromes that land on y after 12 odd Collatz steps.
The value ⊤ means infinitely many. -/
noncomputable def N (y : ℕ) : ℕ∞ := (ancestors y).encard

def Record685 : Prop :=
  N 685 = 76 ∧ N 721 = 71 ∧
  ∀ y : ℕ, y ≠ 685 → y ≠ 721 → N y ≤ 71 ∨ N y = ⊤

end Collatz
