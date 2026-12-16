-- STATEMENT ONLY · Release 23
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Exact counts for half-size subsets of dicyclic groups

Let G be the dicyclic group of order 4n, with n odd. Among subsets A
of size 2n, how often is |AA| larger than, smaller than or equal to
|AA⁻¹|? Divisor sums give all three counts.

We also count the interval family of Mandal and Neetu for both parities
of n ≥ 2.

---

In particular, along odd n the two strict counts are asymptotic to
4^n and 4n · 2^n respectively. Estimates gives explicit error bounds.

For earlier bounds see S. Mandal and Neetu, Exact and asymptotic counts
of MSTD, MDTS, and balanced sets in dicyclic groups, Theorems 1.8 and 1.9.
https://arxiv.org/abs/2602.09073v1

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
namespace Boundary
open Finset Function
open scoped Classical
set_option autoImplicit false

abbrev Word (N : ℕ) := ZMod N → Bool
variable {N n : ℕ} [NeZero N] [NeZero n]
abbrev C (n : ℕ) := ZMod (2*n)
def size (R : Word N) : ℕ := ∑ i, (R i).toNat

def absent (R F : Word N) (f : ZMod N → ZMod N) :=
  ∀ i, R i = true → F (f i) = false

/-- Missing labels for AA and AA⁻¹. Encode a subset as rotation exponents
R and exponents F in the coset a^i b, where b² = a^n and ba = a⁻¹b. -/
def rp (R F : Word (2*n)) (t : C n) :=
  absent R R (fun i => t-i) ∧ absent F F (fun i => i+(t-n))
def rq (R F : Word (2*n)) (t : C n) :=
  absent R R (fun i => i+t) ∧ absent F F (fun i => i+t)
def op (R F : Word (2*n)) (t : C n) :=
  absent R F (fun i => t-i) ∧ absent R F (fun i => t+i)
def oq (R F : Word (2*n)) (t : C n) :=
  absent R F (fun i => t-i) ∧ absent R F (fun i => t-i+n)

def loss {X : Type} [Fintype X] (P : X → Prop) : ℕ := #{i | P i}
def prodLoss (R F : Word (2*n)) := loss (rp R F) + loss (op R F)
def quotLoss (R F : Word (2*n)) := loss (rq R F) + loss (oq R F)
/-- More products than right quotients, hence fewer missing products. -/
def win (R F : Word (2*n)) := prodLoss R F < quotLoss R F
def lose (R F : Word (2*n)) := quotLoss R F < prodLoss R F

def Half (R F : Word (2*n)) := size R + size F = 2*n
def Sym (R : Word N) := ∀ i, R (-i) = R i
def Stable (R : Word (2*n)) := ∀ i, R (i+n) = R i
def Trans (R : Word (2*n)) := ∀ i, R (i+n) = !R i
def p (R : Word N) : ℕ := minimalPeriod (fun S : Word N => fun i => S (i+1)) R

/-- Exact-period counts, with optional negation symmetry. -/
def periods (N : ℕ) [NeZero N] (s : Prop) (d : ℕ) :=
  loss (fun R : Word N => (s → Sym R) ∧ p R = d)

def W (f : ℕ → ℕ) (k : ℕ) := ∑ d ∈ k.divisors, d*f d

def count (n : ℕ) [NeZero n] (P : Word (2*n) → Word (2*n) → Prop) :=
  ∑ R, loss (fun F => Half R F ∧ P R F)

def OddCounts (n : ℕ) [NeZero n] :=
  let U := periods (2*n) False
  let H := periods (2*n) True
  (∀ d ∈ (2*n).divisors,
      (∑ j ∈ d.divisors, U j) = 2^d ∧ (∑ j ∈ d.divisors, H j) = 2^(d/2+1)) ∧
  count n win + 3*W H n = 4^n + W U n ∧
  count n lose + 3*W H n = W H (2*n)

/-- Use the n rotation exponents r through r+n−1 modulo 2n. -/
def interval (n : ℕ) [NeZero n] (r : ℕ) : Word (2*n) := fun i => decide ((i-r).val < n)
def intervals (n : ℕ) [NeZero n] (P : Word (2*n) → Word (2*n) → Prop) :=
  ∑ r ∈ range (n+1), loss (fun F => size F = n ∧ P (interval n r) F)

def IntervalCounts (n : ℕ) [NeZero n] :=
  (Odd n → intervals n win + 2*n = (n+1)*2^n ∧ intervals n lose = 0) ∧
  (Even n → intervals n win = (n+1)*2^n ∧
     intervals n lose = ∑ r ∈ range (n+1), 2^Nat.gcd (2*n) (2*r+n-1))

def balanced (R F : Word (2*n)) := prodLoss R F = quotLoss R F
def Totals (n : ℕ) [NeZero n] :=
  count n win + count n lose + count n balanced = (4*n).choose (2*n) ∧
  intervals n win + intervals n lose + intervals n balanced =
    (n+1)*(2*n).choose n

def Estimates (n : ℕ) [NeZero n] :=
  count n win ≤ 4^n + n*2^n ∧
  4^n ≤ count n win + 3*(n*2^(n/2+1)) ∧
  count n lose ≤ 4*n*2^n ∧
  4*n*2^n ≤ count n lose + 3*(n*2^(n/2+1)) + 2*n*(2*n*2^(n/2+1))

def Claim : Prop := ∀ (n : ℕ) [NeZero n],
  (Odd n → OddCounts n) ∧ (1 < n → IntervalCounts n) ∧ Totals n

end Boundary
end
