-- STATEMENT ONLY · Release 13
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
A negative answer to Bundschuh and Väänänen’s Problem 1.4 for every composite d.

---

For each divisor l > 1 of d, form the infinite product of the l-th
cyclotomic polynomial evaluated at z, z^d, z^(d²), … .
Multiplying these functions gives 1/(1-z) throughout the open unit disk.

For composite d, all these indices belong to the proposed family T_d.
The displayed relation therefore witnesses algebraic dependence over ℂ(z).

P. Bundschuh and K. Väänänen, Arithmetic properties of infinite products of
cyclotomic polynomials, Bull. Aust. Math. Soc. 93 (2016), p. 376.
https://doi.org/10.1017/S0004972715001550

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
@[expose] public section
open Polynomial Filter
open scoped Topology

namespace CyclotomicProducts

noncomputable def F (d l : ℕ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (cyclotomic l ℂ).eval (z ^ (d ^ j))

def Claim : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ z : ℂ, ‖z‖ < 1 →
    (1-z) * ∏ l ∈ d.divisors.erase 1, F d l z = 1

end CyclotomicProducts
