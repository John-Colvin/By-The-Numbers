-- STATEMENT ONLY · Release 46
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Day 6 of Mathsmass 🎄

How quickly do Collatz Markov chains forget their starting state?

Take an odd positive integer, multiply by 3, add 1 and divide out all factors of 2.

For each modulus M = 2ᵃ3ᵇ, with a, b ≥ 1, this gives us a Markov chain on the odd residue classes modulo M.

For two such classes r and s, the transition probability from r to s is the limiting proportion of positive integers in r whose output lies in s.

We prove that it takes exactly a+b−1 steps for the distribution to become independent of the starting class.

This still holds if we replace 3 in both the rule and the modulus by any odd integer ≥ 3.

For the original rule, we also prove that the transition matrix has rank M/8 whenever a ≥ 3, correcting Chang’s Conjecture C.78.

https://arxiv.org/pdf/2603.11066v7#page=193

---

For input class r, use the first L positive integers congruent to r
modulo M and take L → ∞. The conclusion concerns the resulting finite
Markov chain. It makes no assertion about convergence of individual
Collatz orbits.

Write n = a−1. For odd q ≥ 3 and M = 2^(n+1) q^b, b ≥ 1, there are
d = 2^n q^b odd classes. JointKernel.Claim gives the characteristic
polynomial X^(d−1)(X−1) and the sharp time n+b. A power has identical
rows exactly when it sends all test functions to constants. The
permutation σ relabels the binary coordinates by parity sequences.

The rank calculation allows any odd factor qm with m odd and positive.
Put h = ord_q(2). JointArithmetic.Closed gives rank m·2^n for n < h
and m·(2^n − 2^(n−h)) otherwise. The exceptional rows, for inputs r
with 2^(n+1) dividing qr+1, have rank m. For q = 3 and m = 3^(b−1),
JointArithmetic.CollatzRank specialises the formula to M/8 for a ≥ 3.

Binary coordinates x,y stand for 2x+1, 2y+1. Each compatible number
k ≥ 1 of halvings contributes 2^(−k) to an entry. The rank calculation
keeps one row per input modulo m in the odd coordinate, since qr+1
modulo qm depends only on r modulo m. Repeated rows and periodic copies
of columns do not change the rank. JointArithmetic.Density gives the
limiting frequencies. JointKernel.entry_eq_row identifies the entries
of the operator with these same rows.

E. Y. Chang, Exploring Collatz Dynamics with Human-LLM Collaboration,
v7, Definition C.72, (61), (62) and Conjecture C.78. We use the odd
input domain with uniform lifts. The conjectured rank is M/8 + 3^b
for a ≥ 3 and b ≥ 2. Padding with zero rows and columns for even
classes leaves the rank unchanged.
https://arxiv.org/pdf/2603.11066v7#page=191

The case M = 72 was computed in result 40.
https://github.com/John-Colvin/By-The-Numbers/blob/main/Results/40-JointRanks.lean

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section
noncomputable section
namespace JointLabels

def h (q : ℕ) := orderOf (2 : ZMod q)

def lab (q m i : ℕ) (j : Fin m) : ZMod (q*m) :=
  ((q:ZMod (q*m))*j.val+1)*(2⁻¹)^(i+1)

end JointLabels
namespace JointBinary

def hit (q n i x y : ℕ) : Prop :=
  Nat.ModEq (2^(n+1)) (q*(2*x+1)+1) (2^(i+1)*(2*y+1))


instance decHit (q n i x y : ℕ) : Decidable (hit q n i x y) := by unfold hit; infer_instance
end JointBinary
namespace JointTail
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ}

def tail (L : ℕ → Fin m → α) (n : ℕ) (j : Fin m) (z : α) : ℝ :=
  ∑' i : ℕ, (1/2:ℝ)^(i+1) * (if z = L (n+i) j then (1:ℝ) else 0)

end JointTail
namespace JointLifts
open Finset

def input (q M x t : ℕ) := q*(x+M*t)+1

def Hit (q M x y k t : ℕ) : Prop :=
  ∃ u, input q M x t = 2^k*u ∧ Odd u ∧ u ≡ y [MOD M]

end JointLifts

namespace JointLifts
open Finset
open scoped Classical

noncomputable def freq (q M x y L : ℕ) : ℝ :=
  (((range L).filter (fun t => ∃ i : ℕ, Hit q M x y (i+1) t)).card : ℝ) / L

end JointLifts
namespace JointArithmetic
open Submodule Module Finset JointLabels JointBinary JointTail
abbrev Row (q m : ℕ) := ℕ × ZMod (q*m) → ℝ

def exceptional (q m n : ℕ) (j : Fin m) : Row q m :=
  fun p => (1/2:ℝ)^n * tail (lab q m) n j p.2

def row (q m n x : ℕ) (j : Fin m) : Row q m := fun p =>
  if hit q n n x 0 then exceptional q m n j p
  else ∑ i ∈ range n, if hit q n i x p.1 ∧ p.2 = lab q m i j then (1/2:ℝ)^(i+1) else 0

def space (q m n : ℕ) := span ℝ {v : Row q m | ∃ x < 2^n, ∃ j, v = row q m n x j}

def Claim : Prop := ∀ q m n : ℕ, 3 ≤ q → Odd q → Odd m →
    let d := m * ∑ i : Fin (min n (h q)), 2^(n-1-i.val)
    finrank ℝ (span ℝ (Set.range (exceptional q m n))) = m ∧
    finrank ℝ (space q m n) = d + if n < h q then m else 0

def Closed : Prop := ∀ q m n : ℕ, 3 ≤ q → Odd q → Odd m →
    finrank ℝ (space q m n) = if n < h q then m * 2^n else m * (2^n - 2^(n-h q))

end JointArithmetic

namespace JointArithmetic
open Filter Topology

def Density : Prop := ∀ q m n : ℕ, Odd q → Odd m →
    (∀ x y X Y : ℕ, ∀ j : Fin m,
      X ≡ 2*x+1 [MOD 2^(n+1)] → X ≡ j.val [MOD m] →
      Y ≡ 2*y+1 [MOD 2^(n+1)] → Odd Y →
      Tendsto (JointLifts.freq q (2^(n+1)*(q*m)) X Y) atTop
        (𝓝 (row q m n x j (y,(Y:ZMod (q*m)))))) ∧
    (∀ x : ℕ, ∀ j : Fin m, ∃ X : ℕ, 0 < X ∧ Odd X ∧ X ≡ 2*x+1 [MOD 2^(n+1)] ∧
      X ≡ j.val [MOD q*m] ∧ X ≡ j.val [MOD m]) ∧
    (∀ y : ℕ, ∀ z : ZMod (q*m), ∃ Y : ℕ, 0 < Y ∧ Odd Y ∧ Y ≡ 2*y+1 [MOD 2^(n+1)] ∧
      (Y:ZMod (q*m)) = z)
end JointArithmetic

namespace JointKernel
open Polynomial
abbrev Tests (n N : ℕ) := Fin (2^n) → ZMod N → ℚ

def delta {n N : ℕ} (y : Fin (2^n)) (v : ZMod N) : Tests n N :=
  fun x z => if x=y ∧ z=v then 1 else 0

def entry (q N n : ℕ) (x y : Fin (2^n)) (w v : ZMod N) : ℝ :=
  ∑' i : ℕ, if JointBinary.hit q n i x.val y.val ∧
    v = (2⁻¹)^(i+1) * (q*w+1) then (1/2:ℝ)^(i+1) else 0

def Uniform {n N : ℕ} (P : Module.End ℚ (Tests n N)) (t : ℕ) : Prop :=
  ∀ (f : Tests n N) x y w v, (P^t) f x w = (P^t) f y v

def Claim : Prop := ∀ q b n : ℕ, ∀ [NeZero (q^b)], 3 ≤ q → Odd q → 0 < b →
  ∃ (σ : Equiv.Perm (Fin (2^n))) (P : Module.End ℚ (Tests n (q^b))),
    (∀ x y w v, (P (delta (σ y) v) (σ x) w : ℝ) = entry q (q^b) n x y w v) ∧
    P.charpoly = X^(2^n*q^b-1) * (X-1) ∧ Uniform P (n+b) ∧
    ∀ t < n+b, ¬ Uniform P t
end JointKernel

namespace JointArithmetic

/-- Write a = u+3 and b = v+1. -/
def CollatzRank : Prop := ∀ u v : ℕ,
  Module.finrank ℝ (space 3 (3^v) (u+2)) = 2^(u+3) * 3^(v+1) / 8

end JointArithmetic
