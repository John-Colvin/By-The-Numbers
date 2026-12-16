-- STATEMENT ONLY · Release 31
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
The product–quotient gap for sparse subsets of generalized dihedral groups

Let K be an abelian group of order n, with j elements killed by doubling.
Take a uniform m-element subset A of its generalized dihedral group. If
m tends to infinity with m²/n tending to zero, then
(|AA| − |AA⁻¹|)/m² differs from (1−j/n)/8 by a quantity tending to zero
in probability.

---

For m ≥ 32k and positive integer k, the chance of an error greater than
1/(8k) is at most 500k²/m + (1+128k)m²/n. The bound counts samples with
replacement as failures whenever a point is repeated.

For the multiplication table see equation (3) of
R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DihedralDelta
open Finset
variable {K : Type} [AddCommGroup K]

def mul (a b : Bool × K) : Bool × K :=
  (a.1 ^^ b.1, if a.1 then a.2 - b.2 else a.2 + b.2)

def inv (a : Bool × K) : Bool × K := (a.1, if a.1 then a.2 else -a.2)

def op (d : Bool) (a b : Bool × K) := mul a (if d then inv b else b)

variable [DecidableEq K]
variable [Fintype K]

def torsion (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  (univ.filter fun x : K => x = -x).card

def within (m n j k a b : ℕ) : Prop :=
  (k : ℤ) * |8*n*((a : ℤ)-b) - ((n : ℤ)-j)*m^2| ≤ (n : ℤ)*m^2

instance (m n j k a b : ℕ) : Decidable (within m n j k a b) := by
  unfold within
  infer_instance

def choices (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m k : ℕ) :=
  ((univ : Finset (Bool × K)).powersetCard m).filter fun A =>
    within m (Fintype.card K) (torsion K) k (image₂ (op false) A A).card (image₂ (op true) A A).card

def Claim : Prop := ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m k : ℕ),
  0 < k → 32*k ≤ m →
  let n := Fintype.card K
  n*m*(2*n)^m ≤ n*m*(m.factorial * (choices K m k).card) +
    (500*k^2*n + (1+128*k)*m^3)*(2*n)^m

end DihedralDelta
