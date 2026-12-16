-- STATEMENT ONLY · Release 32
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Product wins before the balance threshold in generalized dihedral groups

Let K be an abelian group of order n with an element of order greater
than two. Choose an m-element subset A of its generalized dihedral group
uniformly at random.

If m tends to infinity and m²/(4n) − log n tends to minus infinity,
the probability that |AA| exceeds |AA⁻¹| tends to one.

---

The group K may vary arbitrarily. Products and quotients use all ordered
pairs in A, including equal entries. The logarithm is natural.

R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669, §5.
Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, §3.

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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace DihedralBefore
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

open Filter Topology

def probability (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (m : ℕ) : ℝ :=
  ((wins (D K) m true).card : ℝ) / (2*Fintype.card K).choose m

def Claim : Prop := ∀ (K : ℕ → Type) [∀ i, AddCommGroup (K i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (m : ℕ → ℕ), (∀ i, ∃ x : K i, x ≠ -x) →
    Tendsto m atTop atTop →
    Tendsto (fun i => (m i:ℝ)^2 / (4*Fintype.card (K i)) - Real.log (Fintype.card (K i)))
      atTop atBot →
    Tendsto (fun i => probability (K i) (m i)) atTop (𝓝 1)

end DihedralBefore
