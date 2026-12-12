-- STATEMENT ONLY · Release 0
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
If every term of an odd Collatz orbit is a binary palindrome, it goes
straight to 1, with the sole exception of 3 → 5 → 1.

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros.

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
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

/-- Odd part: divide out all factors of 2. `oddPart 0 = 0` by convention. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

/-- Accelerated Collatz step on odd numbers: `T n = oddPart (3n+1)`.
    (Total on ℕ; only its behavior on odd n ≥ 1 matters.) -/
def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- `n` is an ancestor of 1 (equivalently: the Collatz orbit of `n` reaches 1). -/
def Reaches1 (n : ℕ) : Prop := ∃ k : ℕ, T^[k] n = 1

/-- `n` is a binary palindrome: its canonical base-2 digit list equals its
reverse. -/
def BinaryPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

/-- The two possible forms of three consecutive binary palindromes. -/
def PalindromeTriple : Prop :=
  ∀ n : ℕ, Odd n → BinaryPalindrome n → BinaryPalindrome (T n) →
    BinaryPalindrome (T (T n)) →
    (T n = 1 ∧ T (T n) = 1) ∨ (n = 3 ∧ T n = 5 ∧ T (T n) = 1)

/-- The restriction on a pair of consecutive palindromes. -/
def PalindromePair : Prop :=
  ∀ n : ℕ, Odd n → BinaryPalindrome n → BinaryPalindrome (T n) → 3 ∣ n ∨ T n = 1

/-- Only the two successors have to be palindromes. -/
def TwoStep : Prop :=
  ∀ n : ℕ, Odd n → BinaryPalindrome (T n) → BinaryPalindrome (T (T n)) → T (T n) = 1

/-- The bound for an orbit consisting entirely of palindromes. -/
def Confined : Prop :=
  ∀ n : ℕ, Odd n → (∀ j : ℕ, BinaryPalindrome (T^[j] n)) → T (T n) = 1 ∧ Reaches1 n

/-- Three is the only exception to immediate arrival among palindromic orbits. -/
def OnlyThree : Prop :=
  ∀ n : ℕ, Odd n → (∀ j : ℕ, BinaryPalindrome (T^[j] n)) → (T n ≠ 1 ↔ n = 3)

/-- The orbit of 3 attains the bound. -/
def Sharp : Prop :=
  Odd 3 ∧ T 3 = 5 ∧ T 5 = 1 ∧ T 3 ≠ 1 ∧ T (T 3) = 1 ∧
    ∀ j : ℕ, BinaryPalindrome (T^[j] 3)

end Collatz
