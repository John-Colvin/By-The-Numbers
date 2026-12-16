-- STATEMENT ONLY · Release 28
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Independent Poisson limits for missing quotients and products in generalized dihedral groups

Let K be an abelian group of order n with an element of order greater than
two. Choose a uniform m-element subset A of its generalized dihedral group.
Suppose n → ∞, |K[2]|/n → α and m(m−1)/(4n) − log n → c.

The numbers of missing quotients and missing products converge jointly
to independent Poisson variables of means (1+α) exp(−c) and α exp(−c),
respectively.

---

K[2] consists of the rotations x with 2x = 0. Quotients are xy⁻¹ and
products are xy for all ordered pairs in A. The theorem gives every
joint point probability. Subtracting the missing product count from
the missing quotient count gives |AA| − |AA⁻¹|.

For the fixed-size problem see R. Ascoli et al., Sum and difference sets
in generalized dihedral groups, §§1, 5, https://arxiv.org/abs/2210.00669.
For omission graphs see Y. Amit et al., Product and quotient set dominance
in finite groups, §3, https://arxiv.org/abs/2610.12912.
For multivariate factorial moments see L. Federico, Phase transitions
and connectivity in random graphs (2020), Lemma 2.2.1.
https://pure.tue.nl/ws/portalfiles/portal/147808971/20200309_Federico.pdf#page=36

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
import Mathlib.Data.Nat.Choose.Bounds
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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace CriticalGroups
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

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

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

def J (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  univ.filter fun x : K => x = -x

def level (G : Type) [Fintype G] (m : ℕ) := (univ : Finset G).powersetCard m
end CriticalGroups
noncomputable section
namespace MomentLimit
def t (n m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)/(4*n)
end MomentLimit
namespace PoissonMoments
noncomputable def poisson (l : ℝ) (i : ℕ) := Real.exp (-l) * l^i / i.factorial
end PoissonMoments
end
noncomputable section
namespace CriticalGroups.Noise
open Finset Filter Topology
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def actual (A : Finset G) (d : Bool) :=
  Fintype.card G - (image₂ (op d) A A).card

def point (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (m a b : ℕ) (f : Finset G → Bool → ℕ) : ℝ :=
  (((level G m).filter fun A => f A true = a ∧ f A false = b).card : ℝ) / (level G m).card

end CriticalGroups.Noise
end

namespace DihedralPoisson
open Filter Topology CriticalGroups

def Claim : Prop := ∀ (K : ℕ → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (K i)] (m : ℕ → ℕ) (α c : ℝ),
    (∀ i, ∃ x : K i, x ≠ -x) →
    Tendsto (fun i => Fintype.card (K i)) atTop atTop →
    Tendsto (fun i => ((J (K i)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 α) →
    Tendsto (fun i => MomentLimit.t (Fintype.card (K i)) (m i) -
      Real.log (Fintype.card (K i) : ℝ)) atTop (𝓝 c) →
    ∀ a b : ℕ, Tendsto (fun i => Noise.point (D (K i)) (m i) a b Noise.actual) atTop
      (𝓝 (PoissonMoments.poisson ((1+α)*Real.exp (-c)) a *
        PoissonMoments.poisson (α*Real.exp (-c)) b))
end DihedralPoisson
