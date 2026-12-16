-- STATEMENT ONLY · Release 34
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
The mean quotient threshold in generalized dihedral groups

Let G be generalized dihedral over an abelian group of odd order n.
Choose a uniform m-element subset A of G. The first m for which
the mean size of AA⁻¹ reaches n is asymptotic to 2√(n log φ),
where φ is the golden ratio.

---

If m²/(4n) tends to t > 0, the mean size of AA⁻¹ divided by n
tends to 2 − exp(−t) − exp(−2t).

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
namespace DihedralMean
open Finset Filter
open scoped Topology

structure D (K : Type) where
  flip : Bool
  value : K
  deriving DecidableEq

variable {K : Type} [AddCommGroup K]

def rotation (x : K) : D K := ⟨false,x⟩
def reflection (x : K) : D K := ⟨true,x⟩

def mul (a b : D K) : D K :=
  ⟨a.flip ^^ b.flip, if a.flip then a.value - b.value else a.value + b.value⟩

def inv (a : D K) : D K := ⟨a.flip, if a.flip then a.value else -a.value⟩

instance : Group (D K) where
  one := rotation 0
  mul := mul
  inv := inv
  one_mul a := by change mul (rotation 0) a = a; cases a; simp [mul,rotation]
  mul_one a := by change mul a (rotation 0) = a; cases a; simp [mul,rotation]
  inv_mul_cancel a := by
    change mul (inv a) a = rotation 0
    obtain ⟨i,x⟩ := a
    cases i <;> simp [mul,rotation,inv]
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    obtain ⟨k,z⟩ := c
    cases i <;> cases j <;> cases k <;> simp [mul] <;> abel

def coords (K : Type) : D K ≃ Bool × K :=
  ⟨fun x => (x.flip,x.value),fun y => ⟨y.1,y.2⟩,fun _ => rfl,fun _ => rfl⟩

instance [Fintype K] : Fintype (D K) := Fintype.ofEquiv _ (coords K).symm

variable [Fintype K] [DecidableEq K]

def quotients (A : Finset (D K)) := image₂ (fun x y => x*y⁻¹) A A

def mean (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (m : ℕ) : ℝ :=
  (∑ A ∈ (univ : Finset (D K)).powersetCard m, ((quotients A).card : ℝ)) /
    ((Fintype.card (D K)).choose m)

def Claim : Prop := ∀ (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Fintype (K j)]
    [∀ j, DecidableEq (K j)] (m : ℕ → ℕ) (t : ℝ),
  let n := fun j => Fintype.card (K j)
  (∀ j, Odd (n j)) → Tendsto n atTop atTop → 0 < t →
  Tendsto (fun j => (m j:ℝ)^2 / (4*n j)) atTop (𝓝 t) →
  Tendsto (fun j => mean (K j) (m j) / n j) atTop (𝓝 (2-Real.exp (-t)-Real.exp (-2*t)))

def first (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] : ℕ :=
  sInf {m : ℕ | (Fintype.card K : ℝ) ≤ mean K m}

def phi : ℝ := (1 + Real.sqrt 5)/2

def Crossing : Prop := ∀ (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Fintype (K j)]
    [∀ j, DecidableEq (K j)],
  let n := fun j => Fintype.card (K j)
  (∀ j, Odd (n j)) → Tendsto n atTop atTop →
  Tendsto (fun j => (first (K j) : ℝ) / Real.sqrt (n j)) atTop
    (𝓝 (2 * Real.sqrt (Real.log phi)))

end DihedralMean
end
