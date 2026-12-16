-- STATEMENT ONLY · Release 38
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
A 475-speed cover for the shifted lonely runner problem

There are 475 distinct positive integer speeds with initial positions on the
unit circle such that at every time at least one runner is within 1/481 of
the origin. At time 6/1924 the nearest runner is exactly 1/481 away.

---

A runner (v, a, h) has speed v and initial position (a + h/481)/4.
Distances are measured modulo one. This is the shifted problem.

The local replacement method is due to D. Poliakova, More (shifted)
runners, less loneliness, https://arxiv.org/abs/2609.23952.
C. Fang gives a 476-speed construction for the same radius in
Compatible local replacements for shifted lonely runners,
https://hexagonmath.org/pdf/2611.01188v1.
For the original disproof see M. Blanco, F. Criado and F. Santos,
https://arxiv.org/abs/2603.24784.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace ShiftedRunners
set_option autoImplicit false

abbrev Runner := ℕ × ℤ × ℤ

def removed : List ℕ :=
  [4,8,12,16,20,24,32,36,40,48,60,64,80,96,108,120,128,144,160,180,192,
   216,240,256,288,320,324,360,384,432,480,540,648,768,864,960]

def replacements : List Runner :=
  [(12,2,-2),(24,2,-2),(48,2,-2),(60,2,-2),(96,2,-2),(120,2,-2),(180,2,-2),
   (216,2,-2),(432,2,-2),(192,2,2),(240,2,2),(324,2,2),(384,2,2),(480,2,2),
   (16,0,4),(64,0,4),(80,0,4),(288,0,4),(256,0,-4),(320,0,-4),(648,0,-8),
   (1,3,-1),(3,3,-1),(9,3,-1),(27,3,-1),(81,3,-1),
   (5,1,1),(15,1,1),(135,1,1),(405,1,1),(45,1,-1)]

def runners : List Runner :=
  replacements ++ (((List.range 480).map (fun i => 2*(i+1))).filter
    (fun v => v ∉ removed)).map (fun v => (v,0,0))

noncomputable def position (d t : ℝ) (r : Runner) : ℝ :=
  r.1 * t + (r.2.1 + r.2.2 * d) / 4

def Claim : Prop :=
  runners.length = 475 ∧ (runners.map Prod.fst).Nodup ∧
  (∀ r ∈ runners, 0 < r.1) ∧
  (∀ t : ℝ, ∃ r ∈ runners, ∃ j : ℤ, |position (1/481) t r - j| ≤ 1/481) ∧
  (∀ r ∈ runners, ∀ j : ℤ, 1/481 ≤ |position (1/481) (6/1924) r - j|)

end ShiftedRunners
