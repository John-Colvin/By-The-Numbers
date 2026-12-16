-- STATEMENT ONLY · Release 18
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Simultaneous real and p-adic approximation on self-similar sets

Let K be the attractor of finitely many maps x ↦ ax + b with a, b rational and 0 < |a| < 1. Suppose K contains at least two points.

Choose a finite set S of primes. Suppose some composition using every map at least once has slope of p-adic absolute value 1 for every p in S.

Then the fixed points of nonempty finite compositions are dense in K × ∏_{p∈S} ℚₚ under the diagonal embedding.

---

Given any point of K and any target in each chosen p-adic field, one
rational fixed point can approximate all these targets simultaneously
to arbitrary precision.

Here |a| is the ordinary absolute value. The attractor K is the nonempty
compact subset of ℝ equal to the union of its images under the maps.
The images may overlap. The slope condition holds automatically if no
prime in S divides a numerator or denominator of any slope in lowest terms.

A composition is written with the outermost map first. Its slope is the
product of its constituent slopes. For a nonzero rational slope, p-adic
absolute value 1 is equivalent to p-adic valuation zero.

Related work

L. Fishman and D. Simmons, Intrinsic approximation for fractals defined
by rational iterated function systems, §4, and J. Schleischitz, On
intrinsic and extrinsic rational approximation to Cantor sets, Theorem
4.3, discuss rational points and ultimately periodic addresses.
https://arxiv.org/abs/1208.2089
https://arxiv.org/abs/1812.10689

M. Javaheri, Dynamics of semigroup actions of linear fractional
transformations (revised), §7, studies fixed-point density for two
affine generators acting on the real line.
https://arxiv.org/abs/2612.11996

For the single-prime boundedness and density dichotomy see release 15.
https://github.com/John-Colvin/By-The-Numbers/blob/main/Results/15-PadicDichotomy.lean

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Separation.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace PeriodicAffine

open Set

variable {J : ℕ}

def f (r c : Fin J → ℚ) (j : Fin J) (x : ℝ) : ℝ := (r j : ℝ) * x + (c j : ℝ)

def slope (r : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 1
  | j :: w => r j * slope r w

def shift (r c : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 0
  | j :: w => r j * shift r c w + c j

def fixedPoint (r c : Fin J → ℚ) (v : List (Fin J)) : ℚ :=
  shift r c v / (1 - slope r v)

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime]

def jointPeriodicPoints (K : Set ℝ) (r c : Fin J → ℚ) : Set (K × (∀ a, ℚ_[p a])) :=
  {z | ∃ w : List (Fin J), w ≠ [] ∧ (fixedPoint r c w : ℝ) = z.1.val ∧
    ∀ a, (fixedPoint r c w : ℚ_[p a]) = z.2 a}

def WeakApproximation : Prop :=
  ∀ (J : ℕ) (r c : Fin J → ℚ) (K : Set ℝ),
    (∀ j, r j ≠ 0) → (∀ j, |r j| < 1) →
    IsCompact K → K.Nonempty → ¬ K.Subsingleton →
    (∀ j, MapsTo (f r c j) K K) →
    (∀ x ∈ K, ∃ j, ∃ y ∈ K, f r c j y = x) →
    ∀ (ι : Type*) [Fintype ι] (p : ι → ℕ) [∀ a, Fact (p a).Prime],
    Function.Injective p →
    (∃ u : List (Fin J), (∀ j, j ∈ u) ∧ ∀ a, padicValRat (p a) (slope r u) = 0) →
    Dense (jointPeriodicPoints p K r c)

end PeriodicAffine
