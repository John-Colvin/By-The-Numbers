-- STATEMENT ONLY · Release 25
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Missing products and quotients in dihedral and dicyclic groups

Take a uniform m-subset of the dicyclic group of order 4n, with 1 ≤ m ≤ 2n. The probability it omits the identity as a product is exactly (1 − m/(2n)) times the probability it omits the involution as a quotient.

---

This is a comparison of two specified omissions. It does not on its own
compare the numbers of product-dominant and quotient-dominant sets.

For generalized dihedral groups of order 2n, exactly 2^m binom(n,m)
m-subsets omit a specified element of order two as a quotient. The same
formula holds for omitted central rotation products of order two without
square roots.

For the omission graph interpretation see Y. Amit et al., Product and
Quotient Set Dominance in Finite Groups, §3.
https://arxiv.org/abs/2610.12912

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Omissions
open Finset QuaternionGroup

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

def Dicyclic : Prop := ∀ n m : ℕ, ∀ [NeZero n],
  let z := (a n : QuaternionGroup n)
  let q := (misses (fun x y => x*y⁻¹) z m).card
  let p := (misses (· * ·) (1 : QuaternionGroup n) m).card
  q = 2^m * (2*n).choose m ∧ p = 2^m * (2*n-1).choose m ∧
    2*n*p + m*q = 2*n*q ∧ (1 ≤ m → m ≤ 2*n → p < q)

variable {K : Type} [AddCommGroup K]

def mul (a b : Bool × K) : Bool × K :=
  (a.1 ^^ b.1, if a.1 then a.2 - b.2 else a.2 + b.2)

def inv (a : Bool × K) : Bool × K := (a.1, if a.1 then a.2 else -a.2)

def Dihedral : Prop := ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
  ∀ (g : Bool × K) (m : ℕ),
  let q := 2^m * (Fintype.card K).choose m
  (g ≠ (false,0) → mul g g = (false,0) →
    (misses (fun x y => mul x (inv y)) g m).card = q) ∧
  (g.1 = false → mul g g = (false,0) → (∀ x, mul x x ≠ g) →
    (misses mul g m).card = q)

end Omissions
