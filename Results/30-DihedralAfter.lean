-- STATEMENT ONLY · Release 30
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Strict sign probabilities above the balance threshold in generalized dihedral groups

For K a finite abelian group with an element of order greater than two,
write n = |K| and j = |K[2]|. Choose a uniform m-element subset A of
its generalized dihedral group, m ≤ n. Put q = 2^m binom(n,m)/binom(2n,m).
If n → ∞ and m²/(4n) − log n → ∞ then nq → 0, and

  Pr(|AA| > |AA⁻¹|) = (1 + j/n + o(1)) nq,
  Pr(|AA| < |AA⁻¹|) = (j/n + o(1)) nq.

---

The terms o(1) are additive in the coefficients. No limit for j/n is required.
The proof bounds simultaneous omissions relative to one missing matching,
then uses monotonicity of this ratio to cover the entire range up to m = n.

For the fixed-size problem see R. Ascoli et al., Sum and difference sets
in generalized dihedral groups, §§1, 5, https://arxiv.org/abs/2210.00669.
For omission graphs see Y. Amit et al., Product and quotient set dominance
in finite groups, §3, https://arxiv.org/abs/2610.12912.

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
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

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

def J (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  univ.filter fun x : K => x = -x

def level (G : Type) [Fintype G] (m : ℕ) := (univ : Finset G).powersetCard m

/-- Number of m-sets which avoid a fixed perfect matching on 2n vertices. -/
def q (n m : ℕ) := 2^m * n.choose m

/-- True selects more products, false selects more quotients. -/
def wins (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) (d : Bool) :=
  (level G m).filter fun A =>
    (image₂ (op d) A A).card < (image₂ (op (!d)) A A).card

/-- n times the probability of avoiding one perfect matching. -/
noncomputable def scaleP (n m : ℕ) : ℝ :=
  (n:ℝ) * (q n m:ℝ) / (2*n).choose m

noncomputable def probSign (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) (d : Bool) :=
  ((wins G m d).card:ℝ) / (level G m).card

end CriticalGroups

namespace DihedralAfter
open CriticalGroups Filter Topology

def Claim : Prop := ∀ (K : ℕ → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (K i)] (m : ℕ → ℕ),
    (∀ i, ∃ x : K i, x ≠ -x) →
    (∀ i, m i ≤ Fintype.card (K i)) →
    Tendsto (fun i => Fintype.card (K i)) atTop atTop →
    Tendsto (fun i => (m i:ℝ)^2/(4*Fintype.card (K i)) -
      Real.log (Fintype.card (K i) : ℝ)) atTop atTop →
    Tendsto (fun i => scaleP (Fintype.card (K i)) (m i)) atTop (𝓝 0) ∧
    ∀ d : Bool, Tendsto (fun i =>
      probSign (D (K i)) (m i) d / scaleP (Fintype.card (K i)) (m i) -
      ((if d then (1:ℝ) else 0) + ((J (K i)).card:ℝ)/Fintype.card (K i))) atTop (𝓝 0)
end DihedralAfter
