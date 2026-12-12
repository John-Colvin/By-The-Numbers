-- STATEMENT ONLY · Release 1
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
For each bit length, there is exactly one binary palindrome n whose odd Collatz successor T(n) is also a binary palindrome.

The bits of n alternate from each end to the centre.

1 → 1
11 → 101
101 → 1
1001 → 111
10101 → 1
101101 → 10001

If n has odd length, T(n) = 1.
If n has even length 2h, T(n) = 2^(h+1) + (−1)^(h+1).

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros. The six pairs above are written in binary.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

def BinaryPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

/-- Adjacent bits differ throughout the lower half, including the
central bit for odd lengths. Reflection gives the upper half. -/
def AlternatesToCentre (n : ℕ) : Prop :=
  ∀ i : ℕ, 2 * (i + 1) < (Nat.digits 2 n).length →
    n / 2 ^ i % 2 ≠ n / 2 ^ (i + 1) % 2

def OnePerLength : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃! n : ℕ, 0 < n ∧ (Nat.digits 2 n).length = L ∧
    BinaryPalindrome n ∧ BinaryPalindrome (T n)

def DigitCriterion : Prop :=
  ∀ n : ℕ, 0 < n → BinaryPalindrome n →
    (BinaryPalindrome (T n) ↔ AlternatesToCentre n)

def OddLength : Prop :=
  ∀ n h : ℕ, 0 < n → (Nat.digits 2 n).length = 2 * h + 1 →
    BinaryPalindrome n → BinaryPalindrome (T n) →
    3 * n + 1 = 2 ^ (2 * h + 2) ∧ T n = 1

def EvenLength : Prop :=
  ∀ n h : ℕ, 0 < n → (Nat.digits 2 n).length = 2 * h →
    BinaryPalindrome n → BinaryPalindrome (T n) →
    3 * n + 1 = 2 ^ h * T n ∧
    T n = (if Even h then 2 ^ (h + 1) - 1 else 2 ^ (h + 1) + 1)

end Collatz
