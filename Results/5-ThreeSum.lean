-- STATEMENT ONLY · Release 5
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How large can a binary B₃ code be?

Choose n-bit strings so that any three, repetitions allowed, can be uniquely recovered from the number of 1s in each bit position.

For sufficiently large n, fewer than 2^(0.49n) strings.

---

For n ≥ 2, a nonempty binary B₃ code C satisfies
log₂ |C| ≤ 0.4897n + 10 + 5 log₂(n + 1).

For the multiset convention and earlier asymptotic rate bounds, see
D'yachkov, §5.1, and Fan, Gu, Hachimori and Miao, Lemma 3.4.
https://arxiv.org/pdf/1401.7505#page=42
https://arxiv.org/pdf/1905.10180#page=8

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

namespace BinaryThree

/-- A binary word of length `N`. -/
abbrev Word (N : ℕ) := Fin N → Bool

/-- Equal sums of three words agree up to permutation. -/
def IsB3 {N : ℕ} (C : Finset (Word N)) : Prop :=
  ∀ f g : Fin 3 → Word N,
    (∀ t, f t ∈ C) →
    (∀ t, g t ∈ C) →
    (∀ j : Fin N, ∑ t : Fin 3, (f t j).toNat = ∑ t : Fin 3, (g t j).toNat) →
    ∃ σ : Equiv.Perm (Fin 3), ∀ t, g t = f (σ t)

def ThreeSumBound : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ C : Finset (Word n), IsB3 C →
    (C.card : ℝ) < (2 : ℝ) ^ ((49 / 100 : ℝ) * n)

def FiniteBound : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ C : Finset (Word n), C.Nonempty → IsB3 C →
    Real.logb 2 (C.card : ℝ) ≤ (4897 / 10000 : ℝ) * n + 10 + 5 * Real.logb 2 ((n : ℝ) + 1)

end BinaryThree
