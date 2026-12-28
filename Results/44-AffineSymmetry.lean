-- STATEMENT ONLY · Release 44
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How many affine symmetries can a set with more sums than differences have?

Every positive odd number is possible. No even number is.

Work modulo a prime p. A set A is sum-dominant if it produces more
distinct pairwise sums than differences. Its affine symmetries are
the maps x ↦ ax + b with a ≠ 0 that take A onto itself.

For every fixed odd k ≥ 1, every sufficiently large prime p ≡ 1 (mod k)
admits exponentially many sum-dominant sets with exactly k affine
symmetries.

---

Both sums and differences allow repeated elements. We count the identity
as a symmetry. AffineSymmetry.classification gives the equivalence over
all primes. AffineSymmetry.abundance gives at least 2^⌊p/C⌋ such sets
for some positive integer C depending only on k.

PrescribedStabilizers.result gives more information. Let H be a
multiplicative subgroup of Fₚ with −1 outside H, k = |H| and U = H ∪ (−H).
Among H-invariant sum-dominant sets, almost all have precisely the
multiplications by H as their affine symmetries, have every element as a
sum, and miss exactly one multiplicative coset of U as differences.

Let I count H-invariant sets whose differences avoid U. The number of
H-invariant sum-dominant sets is at most V = (p−1)I/(2k). At least
(1−ε)V have all three properties, where ε = 2p(1−1/W)ⁿ, W = 2^(4k+2),
and n is any nonnegative integer satisfying 4k(2k+1)n + 6k² ≤ p.
Also I ≥ (W/(W−1))ⁿ. For fixed k and the largest admissible n, the
error decays exponentially in p.

Yorick Herrmann observed that the total number M(p) of sum-dominant
subsets was divisible by p(p−1) at the small primes he examined. He also
gave a sum-dominant set modulo 43 fixed by multiplication by 6.
A symmetric example alone does not settle divisibility of the total.
PrimeSymmetry.result shows that the pattern fails at three primes.

  M(43) ≡ M(67) ≡ 2 (mod 3),    M(71) ≡ 2 (mod 5).

The prescribed symmetry result allows unions of orbits. Herrmann's
conjecture about individual multiplicative subgroups is a separate question.

Y. Herrmann, A Classification of Small MSTD Sets in Arbitrary Fields,
§4, https://arxiv.org/abs/2608.22189v2.
The independent-set interpretation of missing differences comes from
Y. Zhao, Counting MSTD Sets in Finite Abelian Groups,
https://arxiv.org/abs/0911.2288.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
namespace PrescribedStabilizers
open Finset
open scoped Pointwise
set_option autoImplicit false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
open scoped Classical

structure OddSubgroup (H : Finset F) : Prop where
  one : (1 : F) ∈ H
  nz : ∀ a ∈ H, a ≠ 0
  mul : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H
  inv : ∀ a ∈ H, a⁻¹ ∈ H
  odd : (-1 : F) ∉ H

def U (H : Finset F) := H ∪ -H

def Stable (H A : Finset F) := ∀ h ∈ H, ∀ x ∈ A, h*x ∈ A

def Free (H A : Finset F) := ∀ x ∈ A, ∀ y ∈ A, x-y ∉ U H

def Exact (H A : Finset F) :=
  A+A = univ ∧ ∀ z, z ∉ U H → z ∈ A-A

def Rigid (H A : Finset F) :=
  ∀ a b : F, a ≠ 0 → ((∀ x ∈ A, a*x+b ∈ A) ↔ a ∈ H ∧ b = 0)

noncomputable def allowed (H : Finset F) : Finset (Finset F) :=
  univ.filter fun A => Stable H A ∧ Free H A

def cost (k : ℕ) := 2*k + 2*k*(2*k)

def bits (k : ℕ) := 2 + 2*(2*k)

noncomputable def complete (H : Finset F) := (allowed H).filter (Exact H)

def scale (d : F) (A : Finset F) := A.image (d * ·)

noncomputable def winners (H : Finset F) : Finset (Finset F) :=
  univ.filter fun A => Stable H A ∧ (A-A).card < (A+A).card

noncomputable def typical (H : Finset F) :=
  (winners H).filter fun A => A+A = univ ∧ Rigid H A ∧
    ∃ d : F, d ≠ 0 ∧ ∀ z, z ∉ A-A ↔ z ∈ scale d (U H)

def Claim : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)}, OddSubgroup H → ∀ n : ℕ,
    2*cost H.card*n + 6*H.card^2 ≤ p →
    let I := (allowed H).card
    let V := (p-1)*I
    let W : ℕ := 2^bits H.card
    W^n ≤ I*(W-1)^n ∧
    (I - (complete H).card)*W^n ≤ 2*p*(I*(W-1)^n) ∧
    (typical H).card ≤ (winners H).card ∧
    (winners H).card * (2*H.card) ≤ V ∧
    (V - (typical H).card * (2*H.card))*W^n ≤ 2*p*(V*(W-1)^n)

end PrescribedStabilizers

namespace PrimeSymmetry
open scoped Fin.CommRing Pointwise
open Finset
set_option autoImplicit false

def M (p : ℕ) [NeZero p] : ℕ :=
  Fintype.card {A : Finset (Fin p) // (A - A).card < (A + A).card}

structure Claim : Prop where
  at43 : M 43 % 3 = 2
  at67 : M 67 % 3 = 2
  at71 : M 71 % 5 = 2

end PrimeSymmetry

namespace AffineSymmetry
open Finset
open scoped Pointwise
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]

/-- All invertible affine maps taking A onto itself, represented by (a,b). -/
def symmetries (A : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun t => t.1 ≠ 0 ∧ A.image (fun x => t.1*x + t.2) = A

/-- Count sum-dominant subsets with exactly k affine symmetries. -/
def count (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ :=
  (univ.filter fun A : Finset (ZMod p) =>
    (A-A).card < (A+A).card ∧ (symmetries A).card = k).card

def Classification : Prop :=
  ∀ k : ℕ, Odd k ↔ ∃ p : ℕ, ∃ _ : Fact p.Prime, 0 < count p k

def Abundance : Prop :=
  ∀ k : ℕ, Odd k → ∃ C N : ℕ, 0 < C ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → k ∣ p-1 → 2^(p/C) ≤ count p k

end AffineSymmetry
