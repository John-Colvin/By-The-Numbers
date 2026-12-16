-- STATEMENT ONLY · Release 22
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Quotient dominance before the dicyclic balance threshold

Choose an m-element subset A uniformly at random from the dicyclic group
of order 4n. If n and m tend to infinity and m²/(8n) − (2/3) log n tends
to negative infinity, then the probability that |AA⁻¹| > |AA| tends to one.

---

For fixed-size counts see S. Mandal and Neetu, Exact and asymptotic counts
of MSTD, MDTS, and balanced sets in dicyclic groups, §6.
https://arxiv.org/abs/2602.09073
For omission graphs see Y. Amit et al., Product and quotient set dominance
in finite groups, §3, https://arxiv.org/abs/2610.12912.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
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
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
namespace DicBefore
open Finset Filter Topology QuaternionGroup

def probability (n m : ℕ) [NeZero n] : ℝ :=
  let S := (univ : Finset (QuaternionGroup n)).powersetCard m
  ((S.filter fun A => (image₂ (· * ·) A A).card <
    (image₂ (fun x y => x*y⁻¹) A A).card).card : ℝ) / S.card

def Claim : Prop := ∀ (n m : ℕ → ℕ) [∀ a, NeZero (n a)],
  Tendsto n atTop atTop → Tendsto m atTop atTop →
  Tendsto (fun a => (m a : ℝ)^2 / (8*n a) - (2/3)*Real.log (n a : ℝ)) atTop atBot →
  Tendsto (fun a => probability (n a) (m a)) atTop (𝓝 1)

end DicBefore