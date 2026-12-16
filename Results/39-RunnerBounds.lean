-- STATEMENT ONLY · Release 39
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Uniform covers for shifted lonely runners

For every n ≥ 1, place n runners with distinct positive integer speeds on a unit circle so that at every time some runner is within 1/(n+1+h) of the origin.

We can take h = max{⌊n/111⌋, ⌊(42557n−79004160)/4623043⌋}.

Every rate below 42557/4623043 is eventually a lower bound for h/n.

---

For radius d = 1/(n+1+h), a runner (v, a, b) has speed v and
initial position (a + b·d)/4.
Distances are measured modulo one. This is the shifted problem.

The local replacement method is due to D. Poliakova, More (shifted)
runners, less loneliness, https://arxiv.org/abs/2609.23952.
The counting argument follows C. Fang,
Compatible local replacements for shifted lonely runners,
https://hexagonmath.org/pdf/2611.01188v1.
For the original disproof see M. Blanco, F. Criado and F. Santos,
https://arxiv.org/abs/2603.24784.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Nat.GCD.Basic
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

noncomputable def position (d t : ℝ) (r : Runner) : ℝ :=
  r.1 * t + (r.2.1 + r.2.2 * d) / 4

def saving (n : ℕ) := max (n/111) ((42557*n-79004160)/4623043)

def Claim : Prop := ∀ n : ℕ, 0 < n →
  let d := 1 / ((n : ℝ) + saving n + 1)
  ∃ rs : List Runner, rs.length = n ∧ (rs.map Prod.fst).Nodup ∧
    (∀ r ∈ rs, 0 < r.1) ∧
    ∀ t : ℝ, ∃ r ∈ rs, ∃ j : ℤ, |position d t r - j| ≤ d

def AsymptoticClaim : Prop :=
  (1 : ℝ)/109 < 42557/4623043 ∧
  ∀ c : ℝ, c < 42557/4623043 → ∃ N : ℕ, ∀ n ≥ N, c*n ≤ (saving n : ℝ)

end ShiftedRunners
