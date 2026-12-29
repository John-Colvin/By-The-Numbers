-- STATEMENT ONLY · Release 45
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
A problem in cellular automata

Which periods are possible in reversible Rule 115?

Start with two bi-infinite rows of bits, each containing finitely many 1s.

To generate the next row, copy the older row and flip the bits wherever the newer row has a 0 or the middle 1 of a 110.

Repeat with the two most recent rows.

Formenti and Kamilya proved that every such initial configuration is periodic.

We prove that the possible least periods up to 120 are exactly

3, 6, 12, 15, 27, 30, 54, 60, 63 and 108.

Moreover, every one of these periods can be realised with both initial rows supported on the same seven consecutive sites.

Seven is best possible. Six sites cannot realise period 108.

Definition of the rule
https://arxiv.org/html/2606.13159v1#S2.E1

Periods and original questions
https://arxiv.org/html/2606.13159v1#S3

---

The sites form the whole integer line. At each step the current row becomes
the past row. At each site, flip the old past bit if the current bit is zero
or the current three-bit neighbourhood reads 110. This gives the new row.
The two starting rows share one interval in the seven-site assertion.
There is no spatial boundary or size restriction in the classification.

Formenti and Kamilya, The Curious Case of Reversible Elementary Second
Order Cellular Automaton 115, equation (1), Table 1 and section 3.
The authors prove periodicity for finite seeds and give several examples
and a construction using least common multiples.
https://arxiv.org/html/2606.13159v1#S2.T1
https://arxiv.org/html/2606.13159v1#S2.SS1.p5

Earlier work includes Korea Superintelligence Labs on short periods,
the finite period-nine exclusion in trureturing, and the Lean4Human
counterexample at 54 to the question about twin periods.
https://lean.up.railway.app/papers/caperiods-v1.pdf
https://www.trureturing.org/research/formenti-kamilya-2026-resoca-115-question-1/
https://github.com/lean4human/L4H-20261207-135219-8178-RESOCA115EveryPeriodHasATwin/pull/3

Ma and Zhang classify least periods through 36 for finite seeds and
through 24 for arbitrary states.
https://doi.org/10.5281/zenodo.25417649

For arbitrary starting rows, the same list classifies least periods
divisible by three through 120. For finite seeds, all return times
are divisible by three.

CaDiCaL supplies resolution hints for the exclusions. Lean's kernel checks
the resolution steps, the ten examples and a simultaneous calculation for
all 4096 pairs of six-bit starting rows.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Int.Basic
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic
public meta import Mathlib.Algebra.Group.Nat.Defs
import Lean.Elab.Tactic.Omega

public meta import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section
namespace RulePeriods

def rule (past left center right : Bool) : Bool :=
  past ^^ ((!center) || (left && (!right)))

def Trajectory (x : ℤ → ℤ → Bool) : Prop :=
  ∀ i t, x i (t+1) = rule (x i (t-1)) (x (i-1) t) (x i t) (x (i+1) t)

def Returns (x : ℤ → ℤ → Bool) (p : ℕ) : Prop := ∀ i t, x i (t+p) = x i t

def FiniteSeed (x : ℤ → ℤ → Bool) : Prop :=
  ∃ b : ℤ, ∀ i, (i < -b ∨ b < i) → x i (-1) = false ∧ x i 0 = false

def Least (x : ℤ → ℤ → Bool) (p : ℕ) : Prop :=
  Returns x p ∧ ∀ d, 0 < d → d < p → ¬ Returns x d

/-- Each entry gives the period, past mask and current mask, respectively. -/
def seeds : List (ℕ × ℕ × ℕ) :=
  [(3,0,0), (6,3,0), (12,6,1), (15,1,0), (27,2,1),
   (30,11,0), (54,50,1), (60,22,1), (63,5,0), (108,110,5)]

def periods := seeds.map Prod.fst

def layer (m : ℕ) (i : ℤ) : Bool :=
  if 0 ≤ i ∧ i < 7 then m.testBit i.toNat else false

def Realizes (p a b : ℕ) : Prop :=
  ∃ x, Trajectory x ∧ FiniteSeed x ∧ Least x p ∧
    ∀ i, x i (-1) = layer a i ∧ x i 0 = layer b i

def SeedClaim : Prop := ∀ c ∈ seeds, Realizes c.1 c.2.1 c.2.2

/-- Both starting rows vanish outside a common interval of length n. -/
def Fits (x : ℤ → ℤ → Bool) (n : ℕ) : Prop :=
  ∃ a : ℤ, ∀ i, (i < a ∨ a + n ≤ i) → x i (-1) = false ∧ x i 0 = false

def Classification : Prop := ∀ p : ℕ, 1 ≤ p → p ≤ 120 →
  ((∃ x, Trajectory x ∧ FiniteSeed x ∧ Least x p) ↔ p ∈ periods)

def Unrestricted : Prop := ∀ p : ℕ, 1 ≤ p → p ≤ 120 → 3 ∣ p →
  ((∃ x, Trajectory x ∧ Least x p) ↔ p ∈ periods)

def Width : Prop :=
  (∀ p ∈ periods, ∃ x, Trajectory x ∧ Fits x 7 ∧ Least x p) ∧
  ∀ x, Trajectory x → Fits x 6 → ¬ Least x 108

end RulePeriods
end
