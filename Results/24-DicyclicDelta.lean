-- STATEMENT ONLY · Release 24
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
The normalized product deficit in dicyclic groups

Choose an m-element subset A uniformly from the dicyclic group of order 4n.
If m grows and m²/n tends to zero, then (|AA| − |AA⁻¹|)/m² converges in probability to −1/8.

---

For each positive integer k and m ≥ 80k, the probability of an absolute
error greater than 1/(8k) is at most 36k²/m + (1 + 64k)m²/n.
The estimate counts every repeated entry in independent sampling as a failure.

For the product and quotient comparison, see S. Mandal and Neetu,
Exact and asymptotic counts of MSTD, MDTS, and balanced sets in
dicyclic groups, Section 6.
https://arxiv.org/abs/2602.09073v1

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DicyclicDelta
open Finset QuaternionGroup

variable {n : ℕ}

def op (d : Bool) (x y : QuaternionGroup n) := if d then x * y⁻¹ else x * y


def within (m k P Q : ℕ) :=
  k * (8*P + m^2) ≤ k * (8*Q) + m^2 ∧ k * (8*Q) ≤ k * (8*P + m^2) + m^2

instance (m k P Q : ℕ) : Decidable (within m k P Q) := by unfold within; infer_instance

def choices (m n k : ℕ) [NeZero n] :=
  ((univ : Finset (QuaternionGroup n)).powersetCard m).filter fun A =>
    within m k (image₂ (op false) A A).card (image₂ (op true) A A).card

def Claim : Prop := ∀ m n k : ℕ, ∀ [NeZero n], 0 < k → 80*k ≤ m →
    n * m * (4*n)^m ≤ n * m * (m.factorial * (choices m n k).card) +
      (36*k^2*n + (1 + 64*k)*m^3) * (4*n)^m

end DicyclicDelta
