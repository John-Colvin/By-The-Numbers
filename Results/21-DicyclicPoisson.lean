-- STATEMENT ONLY · Release 21
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Two thresholds for product and quotient sets in dicyclic groups

Take a uniform m-element subset A of the dicyclic group of order 4n.
Write t = m(m−1)/(8n) and D = |AA⁻¹| − |AA|.

As n tends to infinity, if t − (2/3) log n → c, then D converges in
law to a Poisson variable of mean 2 exp(−3c/2).

The majority among unbalanced sets changes later. If
t − 3 log n + log log n → c, then eventually more sets have D < 0
when c > log(2/3), and more have D > 0 when c < log(2/3).

---

For the second limit, the difference Pr(D < 0) − Pr(D > 0), multiplied
by exp(3t/2)/n, tends to √(6 exp c) − 2. This gives no sign at equality.
More generally, if t − (2/3) log n → ∞ and m³/n² → 0, then
Pr(D < 0) − Pr(D > 0) = m q/(2n) − (2+o(1)) n exp(−3t/2),
where q = 2^m binom(2n,m) / binom(4n,m).

Products and quotients use all ordered pairs from A, including equal entries.

For fixed-size counts see S. Mandal and Neetu, Exact and asymptotic
counts of MSTD, MDTS, and balanced sets in dicyclic groups, §6,
https://arxiv.org/abs/2602.09073. For omission graphs see Y. Amit et al.,
Product and quotient set dominance in finite groups, §3,
https://arxiv.org/abs/2610.12912.
For factorial moments see L. Federico, Phase transitions and connectivity
in random graphs (2020), Lemma 2.2.1.
https://pure.tue.nl/ws/portalfiles/portal/147808971/20200309_Federico.pdf#page=36

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace DicGraphs
open Finset
def products {G : Type} [Group G] [DecidableEq G] (A : Finset G) := image₂ (· * ·) A A
end DicGraphs
namespace DicLimit
def t (n m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)/(8*n)
end DicLimit
namespace PoissonMoments
noncomputable def poisson (l : ℝ) (i : ℕ) := Real.exp (-l) * l^i / i.factorial
end PoissonMoments
namespace DicNoise
open Finset QuaternionGroup DicGraphs
variable {n : ℕ} [NeZero n]

def q (n m : ℕ) : ℝ := ((2^m * (2*n).choose m : ℕ) : ℝ) / (4*n).choose m
def level (n m : ℕ) [NeZero n] := (univ : Finset (QuaternionGroup n)).powersetCard m
def quotients (A : Finset (QuaternionGroup n)) := image₂ (fun x y => x*y⁻¹) A A
def negDelta (A : Finset (QuaternionGroup n)) : ℤ :=
  ((quotients A).card:ℤ) - (products A).card

def mass (n m : ℕ) [NeZero n] (f : Finset (QuaternionGroup n) → ℤ) (j : ℤ) : ℝ :=
  (((level n m).filter fun A => f A = j).card : ℝ) / (level n m).card

end DicNoise
namespace DicSign
open DicNoise
def value (x : ℤ) : ℝ := if x < 0 then 1 else if 0 < x then -1 else 0
def meanSign (n m : ℕ) [NeZero n] :=
  (∑ A ∈ level n m, value (negDelta A)) / (level n m).card

end DicSign

namespace DicyclicPoisson
open Filter Topology Real DicLimit DicNoise DicSign
def Claim : Prop := ∀ (N M : ℕ → ℕ) [∀ i, NeZero (N i)] (c : ℝ),
  Tendsto N atTop atTop →
  (Tendsto (fun i => t (N i) (M i) - (2/3)*log (N i : ℝ)) atTop (𝓝 c) →
    ∀ j : ℤ, Tendsto (fun i => mass (N i) (M i) negDelta j) atTop
      (𝓝 (if j < 0 then 0 else PoissonMoments.poisson (2*exp (-3*c/2)) j.toNat))) ∧
  (Tendsto (fun i => t (N i) (M i) - 3*log (N i : ℝ) + log (log (N i : ℝ))) atTop (𝓝 c) →
    Tendsto (fun i => meanSign (N i) (M i) * (exp ((3/2)*t (N i) (M i)) / N i))
      atTop (𝓝 (√(6*exp c) - 2)) ∧
    (log (2/3) < c → ∀ᶠ i in atTop, 0 < meanSign (N i) (M i)) ∧
    (c < log (2/3) → ∀ᶠ i in atTop, meanSign (N i) (M i) < 0))
  ∧ (Tendsto (fun i => t (N i) (M i) - (2/3)*log (N i : ℝ)) atTop atTop →
    Tendsto (fun i => (M i:ℝ)^3/(N i:ℝ)^2) atTop (𝓝 0) →
    Tendsto (fun i => (meanSign (N i) (M i) - (M i:ℝ)/(2*N i)*q (N i) (M i)) *
      (exp ((3/2)*t (N i) (M i)) / N i)) atTop (𝓝 (-2)))
end DicyclicPoisson
