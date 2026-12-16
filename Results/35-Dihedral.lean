-- STATEMENT ONLY · Release 35
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
More products than quotients in generalized dihedral groups

Write 2n for the group order and assume some rotation has order greater than two. For all sufficiently large n and every 2 ≤ m < √(n/1028), more m-element subsets A satisfy |AA| > |AA⁻¹| than |AA| < |AA⁻¹|.

---

Here AA and AA⁻¹ contain all products xy and quotients xy⁻¹, respectively,
with x,y in A. We use additive coordinates for the abelian rotation group K
of order n. Reflections act on K by inversion.

For m ≥ 16, the fraction with more products is at least
1 − 2048/m − 257m²/n whenever m ≤ 2n. Growing proves this for ordered
samples drawn with replacement, counting every repeat as a failure.
In particular the fraction tends to one if m grows and m²/n tends to zero.

This proves a uniform sparse case of Conjectures 1.4 and 1.7 in
R. Ascoli et al., Sum and difference sets in generalized dihedral groups.
Compare Theorem 1.8, whose range depends on the number of rotations
of order at most two.
https://arxiv.org/abs/2210.00669

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Dihedral
open Finset
variable {K : Type} [AddCommGroup K]

def mul (a b : Bool × K) : Bool × K :=
  (a.1 ^^ b.1, if a.1 then a.2 - b.2 else a.2 + b.2)

def inv (a : Bool × K) : Bool × K := (a.1, if a.1 then a.2 else -a.2)

def op (d : Bool) (a b : Bool × K) := mul a (if d then inv b else b)

variable [DecidableEq K]

def form (A : Finset (Bool × K)) :=
  compare (image₂ (op false) A A).card (image₂ (op true) A A).card

def choices (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m : ℕ) (o : Ordering) :=
  ((univ : Finset (Bool × K)).powersetCard m).filter (fun A => form A = o)

def Claim : Prop := ∀ m : ℕ, 2 ≤ m → ∃ N : ℕ,
  ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
    (∃ x : K, x ≠ -x) → N ≤ Fintype.card K → (choices K m .lt).card < (choices K m .gt).card

def Sparse : Prop := ∃ N : ℕ, ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
    (∃ a : K, a ≠ -a) → N ≤ Fintype.card K →
    ∀ m : ℕ, 2 ≤ m → 1028 * m^2 < Fintype.card K →
    (choices K m .lt).card < (choices K m .gt).card

def Growing : Prop :=
  ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K], ∀ m : ℕ,
    16 ≤ m → (∃ a : K, a ≠ -a) →
    let n := Fintype.card K
    n * m * (2*n)^m ≤ n * m * (m.factorial * (choices K m .gt).card) +
      (2048*n + 257*m^3) * (2*n)^m

def Balanced : Prop :=
  ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K], ∀ A : Finset (Bool × K),
    Fintype.card K < A.card ∨ (∀ x : K, x = -x) → form A = .eq

end Dihedral
