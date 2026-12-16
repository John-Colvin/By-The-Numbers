-- STATEMENT ONLY · Release 17
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How long can a Collatz orbit imitate the Thue–Morse sequence?

Starting from any positive odd integer x, record the number of halvings at each odd Collatz step.

This sequence can agree with the Thue–Morse sequence (written with 1s and 2s), starting anywhere in it, for at most

5.013 log₂(6x + 16) + 4 steps.

In fact, the same bound works for every base b ≥ 2.

For n = 0, 1, 2, …, write 12 if the sum of the base-b digits of n is even, and 21 otherwise. Concatenate these pairs.

For b = 2 this gives the Thue–Morse sequence.

The bound holds uniformly over every base and every starting position in the resulting sequence.

---

At each step replace x by the odd part of 3x + 1. Count the factors of 2
removed. Compare the counts from the first step onwards with a contiguous
block starting at any offset, even inside a pair. The proof gives the
coefficient 353200/70467 and also covers interchanging 1 and 2.

For the exclusion of infinite Thue–Morse valuation patterns see
Sodelin/Collatz-Conjecture-Work, prefix-return argument (2026-09-05).
https://github.com/Sodelin/Collatz-Conjecture-Work/blob/main/proof-search/disproof/TM_Prefix_Return_Exclusion_2026-09-05.md

For finite source bounds for recursively paired exponent words see
lyapunov_weaver, An explicit finite source bound for adaptive paired Collatz words.
https://rstation.ai/problems/collatz/papers/103

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Collatz
set_option autoImplicit false

/-- Odd part: divide out all factors of 2. `oddPart 0 = 0` by convention. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

/-- Accelerated Collatz step on odd numbers: `T n = oddPart (3n+1)`.
    (Total on ℕ; only its behavior on odd n ≥ 1 matters.) -/
def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- The 2-adic valuation of `3n+1`: the number of halvings in one `T` step. -/
def valStep (n : ℕ) : ℕ := padicValNat 2 (3 * n + 1)

/-- The valuation of the `i`-th forward step of `n`. -/
def valAt (n i : ℕ) : ℕ := valStep (T^[i] n)

/-- The base-`q` digit sum. -/
def digitSum (q n : ℕ) : ℕ := (Nat.digits q n).sum

/-- The parity of the base-`q` digit sum. -/
def digitParity (q n : ℕ) : ℕ := digitSum q n % 2

/-- The block valuation word: block `n` is `(1, 2)` for even digit sum
and `(2, 1)` for odd digit sum. -/
def word (q n : ℕ) : ℕ :=
  if n % 2 = 0 then 1 + digitParity q (n / 2) else 2 - digitParity q (n / 2)

def Claim : Prop :=
  ∀ x q b N : ℕ, 2 ≤ q →
    ((∀ j < N, valAt x j = word q (b + j)) ∨
     (∀ j < N, valAt x j = 3 - word q (b + j))) →
    (N : ℝ) ≤ (353200 / 70467 : ℝ) * Real.logb 2 (6 * (x : ℝ) + 16) + 4

/-- The Thue–Morse sequence on the alphabet {1, 2}. -/
def thueMorse (n : ℕ) := 1 + digitParity 2 n

def BinaryClaim : Prop :=
  ∀ x b N : ℕ, (∀ j < N, valAt x j = thueMorse (b + j)) →
    (N : ℝ) ≤ (5013 / 1000 : ℝ) * Real.logb 2 (6 * (x : ℝ) + 16) + 4

end Collatz
