-- STATEMENT ONLY · Release 29
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Product dominance at every subset size in generalized dihedral groups

Let K be a finite abelian group of order n with an element of order greater
than two. In its generalized dihedral group, count m-element subsets A
according to whether |AA| or |AA⁻¹| is larger.

For all sufficiently large n, the first count exceeds the second
simultaneously for every such K and every 2 ≤ m ≤ n.

---

Reflections act by inversion on K. Products and quotients range over all
ordered pairs in A, including equal entries. Ties contribute to neither count.
The threshold for n is independent of the structure of K.

R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669, Conjectures 1.4 and 1.7.
Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, §3.
For the comparison pooling all subset sizes (Conjecture 1.6), see
Ali Romman, Proof of Ascoli et al.’s Conjecture 1.6 on product-dominant
subsets of generalized dihedral groups,
https://github.com/aliromman/math/tree/5b990e778bc3ad42fc1af786703c21b04d978a31/conjectures/AscoliDihedralDominance

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace DihedralSizes
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

def wins (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ) (d : Bool) :=
  ((univ : Finset G).powersetCard n).filter fun A =>
    (image₂ (op d) A A).card < (image₂ (op (!d)) A A).card

structure D (K : Type) where
  flip : Bool
  axis : K
deriving DecidableEq

section
variable {K : Type} [AddCommGroup K]
instance : One (D K) where
  one := ⟨false,0⟩
instance : Mul (D K) where
  mul a b := ⟨a.flip ^^ b.flip, if a.flip then a.axis - b.axis else a.axis + b.axis⟩
instance : Inv (D K) where
  inv a := ⟨a.flip, if a.flip then a.axis else -a.axis⟩
theorem dmul (a b : D K) :
    a*b = ⟨a.flip ^^ b.flip, if a.flip then a.axis - b.axis else a.axis + b.axis⟩ := rfl
theorem dinv (a : D K) : a⁻¹ = ⟨a.flip, if a.flip then a.axis else -a.axis⟩ := rfl
theorem done : (1 : D K) = ⟨false,0⟩ := rfl
instance : Group (D K) where
  one_mul := by rintro ⟨s,x⟩; simp [dmul,done]
  mul_one := by rintro ⟨s,x⟩; cases s <;> simp [dmul,done]
  inv_mul_cancel := by rintro ⟨s,x⟩; cases s <;> simp [dmul,done,dinv]
  mul_assoc := by
    rintro ⟨s,x⟩ ⟨t,y⟩ ⟨u,z⟩
    cases s <;> cases t <;> cases u <;> simp [dmul,sub_eq_add_neg,add_assoc] <;> exact add_comm _ _
end

def equivD (K : Type) : (Bool × K) ≃ D K where
  toFun p := ⟨p.1,p.2⟩
  invFun d := (d.flip,d.axis)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

instance {K : Type} [Fintype K] : Fintype (D K) := Fintype.ofEquiv _ (equivD K)

def Claim : Prop := ∃ N : ℕ, ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
  (∃ x : K, x ≠ -x) → N ≤ Fintype.card K → ∀ m : ℕ, 2 ≤ m → m ≤ Fintype.card K →
  (wins (D K) m false).card < (wins (D K) m true).card

end DihedralSizes
