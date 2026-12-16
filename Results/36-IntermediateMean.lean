-- STATEMENT ONLY · Release 36
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
A positive mean product–quotient gap at the square-root scale

For generalized dihedral groups of order 2n, let Δ = |AA|−|AA⁻¹|
for a uniform subset A of size m. The mean of Δ/n stays uniformly
positive when 1/1028 ≤ m²/n ≤ 10⁶ and n is sufficiently large,
provided the abelian rotation group has exponent greater than two.

---

For 2 ≤ m ≤ n/3, let a = exp(−m(m−1)/(8n)). Then the mean of Δ is at
least n a²(1−a)² − 1 − 40m³/n. In the stated range of m²/n, a sufficient
condition for a mean of at least ρn/2 is ρm ≥ 10¹⁴, where
ρ = exp(−250000)/20000².

The proof bounds single-label avoidance using the total degree of a graph
and an estimate on the loss from intersections of neighborhoods.
R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669, §§4–5.
Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, §3.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
namespace CriticalGroups
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A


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

def delta (A : Finset G) : ℝ :=
  ((image₂ (op false) A A).card : ℝ) - (image₂ (op true) A A).card

def mean (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) : ℝ :=
  (∑ A ∈ (univ : Finset G).powersetCard m, delta A) / (Fintype.card G).choose m

def shape (n m : ℕ) : ℝ := Real.exp (-((m:ℝ)*(m-1))/(8*n))

def Claim : Prop := ∀ (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K],
  (∃ x : K, x ≠ -x) → ∀ m : ℕ,
  let n := Fintype.card K
  2 ≤ m → 3*m ≤ n →
  let A := shape n m
  (n:ℝ)*A^2*(1-A)^2 ≤ mean (D K) m + 1 + 40*(m:ℝ)^3/n

def ρ : ℝ := Real.exp (-250000) / 20000^2

def Uniform : Prop := ∀ (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K],
  (∃ x : K, x ≠ -x) → ∀ m : ℕ,
  let n := Fintype.card K
  n ≤ 1028*m^2 → m^2 ≤ 1000000*n → 100000000000000 ≤ ρ*m →
  ρ*n ≤ 2*mean (D K) m

end CriticalGroups
