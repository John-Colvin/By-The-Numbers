-- STATEMENT ONLY · Release 26
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Parity of product and quotient counts in dicyclic groups

Among subsets A of any fixed size m in a dicyclic group of order 4n, the number with |AA| > |AA⁻¹| and the number with |AA| < |AA⁻¹| are both even.

The number of ties is odd exactly when every 1 in the binary expansion of m also occurs at the same position in 4n.

---

AA and AA⁻¹ are the sets of products xy and quotients xy⁻¹ with x,y in A.
Mathlib's QuaternionGroup n uses a generator a of order 2n and an element
x satisfying x² = aⁿ and xax⁻¹ = a⁻¹.

For n = 3 and m = 4 there are 126 product-dominant subsets, as in Table 1
of Mandal and Neetu. This count is divisible by neither 4 nor 12.

S. Mandal and Neetu, Exact and asymptotic counts of MSTD, MDTS, and
balanced sets in dicyclic groups, Table 1 and Section 6.
https://arxiv.org/abs/2602.09073v1

For the previously reported negative answer to Question 6.3 see
https://www.trureturing.org/research/mandal-neetu-dicyclic-question-63-refutation/

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Dicyclic
open Finset QuaternionGroup
variable {n : ℕ}

def products (A : Finset (QuaternionGroup n)) := image₂ (· * ·) A A
def quotients (A : Finset (QuaternionGroup n)) := image₂ (fun x y => x * y⁻¹) A A

def count (n m : ℕ) [NeZero n] (s : Ordering) :=
  ((univ : Finset (QuaternionGroup n)).powersetCard m |>.filter fun A =>
    compare (products A).card (quotients A).card = s).card

def Parity : Prop := ∀ (n m : ℕ) [NeZero n],
    2 ∣ count n m .gt ∧ 2 ∣ count n m .lt ∧
    (count n m .eq % 2 = 1 ↔ ∀ j, m.testBit j = true → (4*n).testBit j = true)

def Example : Prop := count 3 4 .gt = 126

end Dicyclic
