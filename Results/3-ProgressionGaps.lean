-- STATEMENT ONLY · Release 3
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How many points do k arithmetic progressions with a common step need to produce the maximum number of distinct gaps between consecutive points?

Chung and Graham suggested a quadratic growth rate in 1976.

Four per progression suffice on the line (k ≥ 2) and circle (k ≥ 3).

---

On the line, for every k ≥ 2, the 4k points give 3k − 3 distinct gap lengths.
On the circle, for every k ≥ 3, they give 3k, counting the wraparound gap.
The same construction works in both settings after scaling to a unit circle.

The proof below gives the examples. For the upper bounds and the question
on p. 75, see F. R. K. Chung and R. L. Graham, On the set of distances
determined by the union of arithmetic progressions (1976).
https://fanchung.ucsd.edu/mypaps/fanpap/fc9set.pdf

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace ProgressionGaps

/-- Positive distances between distinct consecutive points of a real set. -/
def lineGaps (P : Set ℝ) : Set ℝ :=
  {d | ∃ x ∈ P, 0 < d ∧ x + d ∈ P ∧ ∀ y, x < y → y < x + d → y ∉ P}

/-- Equal-length real arithmetic progressions with a common difference. -/
def lineProgressions {k n : ℕ} (β : Fin k → ℝ) (α : ℝ) : Set ℝ :=
  Set.range fun p : Fin k × Fin n => β p.1 + (p.2.val : ℝ) * α

/-- Positive clockwise gaps on the unit circle.
The fractional part tests membership in the periodic lift, including at the
wraparound and, for a singleton, at the next lift of the same point. -/
def circleGaps (P : Set ℝ) : Set ℝ :=
  {d | ∃ x ∈ P, 0 < d ∧ Int.fract (x + d) ∈ P ∧
    ∀ y, x < y → y < x + d → Int.fract y ∉ P}

/-- The union of `k` circular arithmetic progressions of `n` terms
with a common difference. -/
noncomputable def progressionPoints {k n : ℕ} (β : Fin k → ℝ) (α : ℝ) : Set ℝ :=
  Set.range fun p : Fin k × Fin n => Int.fract (β p.1 + (p.2.val : ℝ) * α)

def LineClaim : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (β : Fin k → ℝ) (α : ℝ), 0 < α ∧
    let P := lineProgressions (n := 4) β α
    P.encard = (4 * k : ℕ) ∧ (lineGaps P).encard = (3 * k - 3 : ℕ)

def CircleClaim : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (β : Fin k → ℝ) (α : ℝ), 0 < α ∧ α < 1 ∧
    let P := progressionPoints (n := 4) β α
    P.encard = (4 * k : ℕ) ∧ (circleGaps P).encard = (3 * k : ℕ)

end ProgressionGaps
