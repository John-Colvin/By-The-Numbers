-- STATEMENT ONLY · Release 20
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Product and quotient dominance in dicyclic groups

Among the subsets A of a dicyclic group for which AA and AA⁻¹ have
different sizes, the proportion with more products than quotients
tends to 3/4 as the group order tends to infinity.

---

For order 4n the two counts are asymptotic to 9^n and 9^n/3.
The square of the sum of the size differences, divided by the product
of the sum of their squares and the number of unbalanced subsets,
tends to 1/4.
The integer bounds below have exponentially small relative errors.
We use QuaternionGroup n for the dicyclic group of order 4n.

Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, Theorem 1.3 and §§3–4, 8.
Y. Zhao, Counting MSTD sets in finite abelian groups,
https://arxiv.org/abs/0911.2288.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Dominance
open Finset
variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def products (A : Finset G) := image₂ (· * ·) A A
def quotients (A : Finset G) := image₂ (fun x y => x*y⁻¹) A A
def wins (P Q : Finset G → Finset G) :=
  (univ : Finset (Finset G)).filter fun A => (Q A).card < (P A).card
def allowance (N : ℕ) := 3^(N/2+1) * 63^(N/48) / 64^(N/48)
def Close (N a b : ℕ) := a ≤ b + N * allowance N ∧ b ≤ a + 2*N*N*allowance N

end Dominance

namespace DicyclicAll
open Dominance

def S (n : ℕ) [NeZero n] := (wins (products (G:=QuaternionGroup n)) quotients).card
def D (n : ℕ) [NeZero n] := (wins (quotients (G:=QuaternionGroup n)) products).card

def Claim : Prop := ∀ (n : ℕ) [NeZero n], 2 ≤ n →
  Close (4*n) (S n) (9^n) ∧
  Close (4*n) (D n) (3^(2*n-1) + if Even n then 3^(n-1) else 3^n)

open Filter
open scoped Topology

noncomputable def moment (n k : ℕ) [NeZero n] : ℝ :=
  ∑ A : Finset (QuaternionGroup n), ((products A).card - ((quotients A).card : ℝ))^k

/-- The order is 4n with n = j+2. The moments are sums over all subsets. -/
def Limits : Prop :=
  Tendsto (fun j : ℕ => (S (j+2) : ℝ)/9^(j+2)) atTop (𝓝 1) ∧
  Tendsto (fun j : ℕ => (D (j+2) : ℝ)/9^(j+2)) atTop (𝓝 (1/3)) ∧
  Tendsto (fun j : ℕ => (S (j+2) : ℝ)/(S (j+2)+D (j+2))) atTop (𝓝 (3/4)) ∧
  Tendsto (fun j : ℕ => moment (j+2) 1 ^ 2 /
    (moment (j+2) 2 * (S (j+2)+D (j+2)))) atTop (𝓝 (1/4))

end DicyclicAll
