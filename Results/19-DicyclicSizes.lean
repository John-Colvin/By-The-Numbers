-- STATEMENT ONLY · Release 19
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
A change of sign at six in dicyclic groups

Fix m ≥ 2. Among m-element subsets A of a sufficiently large dicyclic group, which is more common, |AA| > |AA⁻¹| or |AA| < |AA⁻¹|?

The first wins for m ≤ 5, the second for every m ≥ 6.

---

Here AA and AA⁻¹ contain all products xy and quotients xy⁻¹ respectively,
with x,y in A. Write 4n for the group order. The bound n > 2 B suffices,
where B = 2^m m²(m²−1). For m = 6 this gives n ≥ 161281.

For each class of sets, including ties, with count S, the error in
approximating m! S / (2n)^m by the corresponding coefficient below is
at most B/n. In particular the limiting proportions at m = 6 are
21/64 for product dominance, 22/64 for quotient dominance and 21/64 for ties.

For m ≥ 32 the proportion of m-subsets with more quotients is at least
1 − 4/m − 65m²/n whenever such subsets exist. Thus it tends to one when
m grows and m²/n tends to zero. Growing gives the bound for ordered
samples with replacement, counting every repeat as a failure.

This disproves Conjecture 6.1 and proves Conjecture 6.2 of S. Mandal
and Neetu, Exact and asymptotic counts of MSTD, MDTS, and balanced sets
in dicyclic groups, Section 6.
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
namespace DicyclicSizes
open Finset QuaternionGroup

variable {n : ℕ}

def op (d : Bool) (x y : QuaternionGroup n) := if d then x * y⁻¹ else x * y

def form (A : Finset (QuaternionGroup n)) :=
  compare (image₂ (op false) A A).card (image₂ (op true) A A).card

def choices (m n : ℕ) [NeZero n] (o : Ordering) :=
  ((univ : Finset (QuaternionGroup n)).powersetCard m).filter (fun A => form A = o)

def budget (m : ℕ) := 2^m * (2 * (m*m).choose 2)

def Estimate (m n : ℕ) [NeZero n] (o : Ordering) (c : ℕ) : Prop :=
  let K := (2*n)^m
  let N := m.factorial * (choices m n o).card
  N * n ≤ (c * n + budget m) * K ∧ c * n * K ≤ N * n + budget m * K

def leading (m : ℕ) (o : Ordering) : ℕ :=
  let products := if m = 2 then 2 else m + m.choose 2
  let ties := if m = 2 then 2 else if m = 3 then 1 else 1 + m.choose 3
  match o with
  | .gt => products
  | .lt => 2^m - products - ties
  | .eq => ties

def Claim : Prop := ∀ m n : ℕ, ∀ [NeZero n], 2 ≤ m →
    (∀ o, Estimate m n o (leading m o)) ∧
    (2 * budget m < n →
      if m < 6 then (choices m n .lt).card < (choices m n .gt).card
      else (choices m n .gt).card < (choices m n .lt).card) ∧
    (2 * budget m < n → 2 * m.factorial < n → 2^m < (choices m n .gt).card)

def Growing : Prop := ∀ m n : ℕ, ∀ [NeZero n], 32 ≤ m →
    n * m * (4*n)^m ≤ n * m * (m.factorial * (choices m n .lt).card) +
      (4*n + 65*m^3) * (4*n)^m

end DicyclicSizes
