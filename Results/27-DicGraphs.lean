-- STATEMENT ONLY · Release 27
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Simultaneous product omissions in dicyclic groups

In the dicyclic group of order 4n, choose k distinct rotation labels
other than 0 and n, including d opposite pairs. Avoiding all k products
amounts to avoiding f forbidden vertices and an undirected simple graph
with (3k − 2d)n − f/2 edges and maximum degree at most 2k.
Here f ≤ 2k, with f = 0 if all chosen labels are odd.

---

For related product counts see S. Mandal and Neetu, Exact and asymptotic
counts of MSTD, MDTS, and balanced sets in dicyclic groups,
https://arxiv.org/abs/2602.09073, §§1, 6.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace GraphDegrees
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
def Bounded (B : α → Finset α) (d : ℕ) :=
  (∀ x, x ∉ B x) ∧ (∀ x y, y ∈ B x ↔ x ∈ B y) ∧ (∀ x, #(B x) ≤ d)

def valid (B : α → Finset α) (m : ℕ) := ((univ : Finset α).powersetCard m).filter
  fun A => ∀ x ∈ A, ∀ y ∈ A, y ∉ B x

def total (B : α → Finset α) := ∑ x, #(B x)
def avoid (B : α → Finset α) (F : Finset α) (m : ℕ) :=
  (valid B m).filter fun A => Disjoint A F

end GraphDegrees

namespace DicGraphs
open Finset GraphDegrees QuaternionGroup
abbrev Z (n : ℕ) := ZMod (2*n)
variable {n : ℕ} [NeZero n]

def L (n : ℕ) [NeZero n] := ((univ : Finset (Z n)).erase 0).erase n
def pairs (S : Finset (Z n)) := #(S ∩ S.image Neg.neg) / 2
def products {G : Type} [Group G] [DecidableEq G] (A : Finset G) := image₂ (· * ·) A A
def F (S : Finset (Z n)) := (univ.filter fun i : Z n => i+i ∈ S).image a
def B (S : Finset (Z n)) (x : QuaternionGroup n) :=
  univ.filter fun y => y ≠ x ∧ (x*y ∈ S.image a ∨ y*x ∈ S.image a)

def Claim : Prop := ∀ {n : ℕ} [NeZero n] (S : Finset (Z n)), S ⊆ L n → ∀ m : ℕ,
  ((univ : Finset (QuaternionGroup n)).powersetCard m).filter
    (fun A => ∀ i ∈ S, a i ∉ products A) = avoid (B S) (F S) m ∧
  Bounded (B S) (2*S.card) ∧ total (B S) + (F S).card + 4*pairs S*n = 6*S.card*n ∧
  (F S).card ≤ 2*S.card ∧ ((∀ i ∈ S, Odd i.val) → F S = ∅)
end DicGraphs
