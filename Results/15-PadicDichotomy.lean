-- STATEMENT ONLY · Release 15
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
A p-adic dichotomy for fixed points of affine compositions

Take finitely many maps x ↦ ax + b with a, b rational and 0 < |a| < 1.

For every prime p, the set of fixed points of all nonempty finite compositions is either bounded in ℚₚ or dense in all of ℚₚ.

---

Here |a| is the ordinary absolute value. Maps may repeat in a composition.

If some slopes have p-adic absolute value below 1 and others above 1,
boundedness holds exactly when all the maps share a fixed point.
Otherwise, boundedness holds exactly when the maps whose slopes have
p-adic absolute value 1 share a fixed point. This condition is automatic
for zero or one such map.

In the bounded case, the largest exponent of p in a reduced denominator
is already attained by a fixed point of one of the original maps,
provided the family is nonempty.

Related work

M. Javaheri, Dynamics of semigroup actions of linear fractional
transformations (revised), §7, studies density of fixed points
for two affine generators acting on the real line.
https://arxiv.org/abs/2612.11996

X. Lu, C. Jiao and J. Yang, Affine Semigroup Dynamical Systems on ℤₚ,
Acta Mathematica Scientia A 45 (2025), 305–320, §§4–6, study
minimality of affine actions on the p-adic integers.
http://actams.apm.ac.cn/sxwlxbA/article/2025/1003-3998/1003-3998-45-2-305.shtml

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Separation.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace PeriodicAffine

variable {J : ℕ}

/-- Words list maps from outermost to innermost. -/
def slope (r : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 1
  | j :: w => r j * slope r w

def shift (r c : Fin J → ℚ) : List (Fin J) → ℚ
  | [] => 0
  | j :: w => r j * shift r c w + c j

/-- A word acts by x ↦ slope * x + shift. For a nonempty word, the
real contraction hypothesis guarantees that the denominator is nonzero. -/
def fixedPoint (r c : Fin J → ℚ) (v : List (Fin J)) : ℚ :=
  shift r c v / (1 - slope r v)

def centre (r c : Fin J → ℚ) (j : Fin J) : ℚ := c j / (1 - r j)

def periodicLocalPoints (p : ℕ) [Fact p.Prime] (r c : Fin J → ℚ) : Set ℚ_[p] :=
  {q | ∃ w : List (Fin J), w ≠ [] ∧ (fixedPoint r c w : ℚ_[p]) = q}

def boundedRegime (p : ℕ) (r c : Fin J → ℚ) : Prop :=
  ((∀ j, 0 ≤ padicValRat p (r j)) ∧
    ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 → centre r c i = centre r c j) ∨
  ((∀ j, padicValRat p (r j) ≤ 0) ∧
    ∀ i j, padicValRat p (r i) = 0 → padicValRat p (r j) = 0 → centre r c i = centre r c j) ∨
  (∀ i j, centre r c i = centre r c j)

noncomputable def pureCap (p : ℕ) (r c : Fin J → ℚ) : ℕ :=
  Finset.univ.sup (fun j => multiplicity p (centre r c j).den)

def Dichotomy : Prop :=
  ∀ (J p : ℕ) [Fact p.Prime] (r c : Fin J → ℚ),
    (∀ j, r j ≠ 0) → (∀ j, |r j| < 1) →
    let P := periodicLocalPoints p r c
    (Bornology.IsBounded P ∨ Dense P) ∧
    (Bornology.IsBounded P ↔ boundedRegime p r c) ∧
    (∀ B : ℕ, (∀ w : List (Fin J), w ≠ [] →
      multiplicity p (fixedPoint r c w).den ≤ B) ↔
      boundedRegime p r c ∧ pureCap p r c ≤ B)

end PeriodicAffine
