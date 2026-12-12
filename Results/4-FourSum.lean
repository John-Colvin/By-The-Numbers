-- STATEMENT ONLY · Release 4
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How large can a binary B₄ code be?

Choose n-bit strings so that any four, repetitions allowed, can be uniquely recovered from the number of 1s in each bit position.

At most 16 × 2^(0.396n) strings.

---

Add the bits in each position as integers. The order of the four strings
does not matter. The bound holds for every n, so the asymptotic rate of
binary B₄ codes is at most 0.396.

We use the multiset convention of D'yachkov, §5.1.
https://arxiv.org/pdf/1401.7505#page=42
Fan, Gu, Hachimori and Miao, Lemma 3.4, give the D'yachkov–Rykov
upper bound of 0.4451 for this rate.
https://arxiv.org/pdf/1905.10180#page=8

Gabrys, Pattabiraman and Milenkovic report 0.4406 for h = 4 in
Reconstruction of Sets of Strings from Prefix/Suffix Compositions,
§III.A, p. 10. Their definition on p. 3 uses subsets of up to h strings.
The theorem here concerns multisets of exactly four strings.
https://arxiv.org/pdf/2110.02352#page=10

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BinaryCodes

/-- A binary word of length `N`, valued in `Fin 2`. -/
abbrev Word (N : ℕ) := Fin N → Fin 2

/-- A binary `B_q` code `C ⊆ {0, 1}^N`: equal `q`-tuple sums in `ℤ^N` arise only from
permutations of the `q`-tuple (i.e., injectivity of `q`-multiset sums with repetition). -/
def IsBqCode (q N : ℕ) (C : Finset (Word N)) : Prop :=
  ∀ f g : Fin q → Word N,
    (∀ t, f t ∈ C) →
    (∀ t, g t ∈ C) →
    (∀ j : Fin N, ∑ t : Fin q, ((f t j).val : ℤ) = ∑ t : Fin q, ((g t j).val : ℤ)) →
    ∃ σ : Equiv.Perm (Fin q), ∀ t, g t = f (σ t)

def FourSumBound : Prop :=
  ∀ (n : ℕ) (C : Finset (Word n)), IsBqCode 4 n C →
    (C.card : ℝ) ≤ 16 * (2 : ℝ) ^ ((99 / 250 : ℝ) * (n : ℝ))

end BinaryCodes
