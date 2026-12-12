-- STATEMENT ONLY · Release 6
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How large can a binary Bₕ code be?

Choose n-bit strings so that any h, repetitions allowed, can be uniquely recovered from the number of 1s in each bit position.

Upper bounds for every n
B₅ ≤ 32 × 2^(0.359n)
B₆ ≤ 64 × 2^(0.306n)
B₇ ≤ 64 × 2^(0.284n)
B₈ ≤ 512 × 2^(0.252n)

---

Here Bₕ denotes the maximum size of such a code at length n.
Sums are taken in the integers and the order of the h strings is immaterial.

For the multiset convention and earlier rate bounds, see D'yachkov, §5.1,
and Fan, Gu, Hachimori and Miao, Lemma 3.4.
https://arxiv.org/pdf/1401.7505#page=42
https://arxiv.org/pdf/1905.10180#page=8

For the related convention using subsets of up to h strings, see Gabrys,
Pattabiraman and Milenkovic, pp. 3 and 10.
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

namespace BinarySums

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

def SizeBound (h : ℕ) (A rate : ℝ) : Prop :=
  ∀ (n : ℕ) (C : Finset (Word n)), IsBqCode h n C →
    (C.card : ℝ) ≤ A * (2 : ℝ) ^ (rate * n)

def Bounds : Prop :=
  SizeBound 5 32 (359 / 1000) ∧
  SizeBound 6 64 (153 / 500) ∧
  SizeBound 7 64 (71 / 250) ∧
  SizeBound 8 512 (63 / 250)

end BinarySums
