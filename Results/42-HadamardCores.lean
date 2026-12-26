-- STATEMENT ONLY · Release 42
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
How far are large sign determinants from a Hadamard core?

For infinitely many sizes, we construct ±1 matrices with larger absolute
determinant than any matrix obtained by adding one row and one column
to a Hadamard matrix.

For every power of two q ≥ 8, put m = q². Our matrix of size m+1 has
absolute determinant m^(m/2) (q + 2 − 6/q).

Take any ±1 matrix of that size matching or beating this value. Delete
any row and any column. You must flip more than q^(3/2)/8 signs to turn
what remains into a Hadamard matrix.

We also prove that the sharp asymptotic additive constant for the
Orrick–Solomon construction is 2.

---

A Hadamard matrix is a square ±1 matrix with mutually orthogonal rows.
The order of a square matrix is its number of rows.

SignMatrices.result and SignMatrices.powers give the construction for
q = 2s whenever a Hadamard matrix of order s ≥ 4 exists, in particular
for all powers of two q ≥ 8. SignMatrices.border_bound gives the upper
bound m^(m/2) (q + 1) for every bordered Hadamard matrix of order m+1.

SignDistance.result gives the distance conclusion for every even q ≥ 8
at the stated determinant threshold. The omitted row and column are
placed first. Permuting rows and columns preserves absolute determinant.
If t entries of the remaining block differ from a given Hadamard matrix,
then 64 t² > q³.

HadamardExcess.result concerns the Orrick–Solomon construction from a
3-normalized Hadamard matrix of order m. Divide the absolute determinant
of its order m+1 output by m^(m/2) to obtain r. Then r ≤ √(m−3) + 2,
and r > √m + 2 − ε is attained at arbitrarily large orders for every
ε > 0. Thus the limsup of the best r − √m for this construction is 2.
The unrestricted maximum determinant remains a separate question.

W. P. Orrick and B. Solomon, Large-determinant sign matrices of order
4k+1, Theorem 3.1 and §4, especially Observation 4.1. Table 1 already
gives the determinant at order 65. https://arxiv.org/abs/math/0311292

For individual orders including 81, 97 and 109, and a Lean verification
of the Orrick–Solomon lift, see I. Bešević, New Lower Bounds for the
Hadamard Maximal Determinant Problem at Orders n ≡ 1 (mod 4) with
End-to-End Formal Verification in Lean 4.
https://hexagonmath.org/pdf/2612.02071v1

For related bounds with an intact Hadamard core see H. C. Jung,
Bordered Hadamard Sign Matrices in Orders n ≡ 1 (mod 4).
https://doi.org/10.5281/zenodo.25617535

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
namespace SignMatrices
open Matrix
set_option autoImplicit false

def Sign {I J : Type} (A : Matrix I J ℚ) := ∀ i j, A i j ^ 2 = 1
def Had {I J : Type} [Fintype J] [DecidableEq I] (A : Matrix I J ℚ) :=
  Sign A ∧ ∀ i j, ∑ k, A i k * A j k = if i = j then (Fintype.card J : ℚ) else 0

def Claim : Prop := ∀ s : ℕ, 4 ≤ s → (∃ U : Matrix (Fin s) (Fin s) ℚ, Had U) →
  let q := 2*s
  let m := q^2
  ∃ X : Matrix (Fin (m+1)) (Fin (m+1)) ℚ, Sign X ∧
    |X.det| = (m : ℚ)^(m/2) * (q + 2 - 6/(q : ℚ))

def PowerClaim : Prop := ∀ k : ℕ, 3 ≤ k →
  let q : ℕ := 2^k
  let m := q^2
  ∃ X : Matrix (Fin (m+1)) (Fin (m+1)) ℚ, Sign X ∧
    |X.det| = (m : ℚ)^(m/2) * (q + 2 - 6/(q : ℚ))

def BorderClaim : Prop := ∀ q : ℕ, 8 ≤ q → Even q →
  let m := q^2
  ∀ (A : Matrix Unit Unit ℚ) (B : Matrix Unit (Fin m) ℚ)
    (C : Matrix (Fin m) Unit ℚ) (H : Matrix (Fin m) (Fin m) ℚ),
    Sign A → Sign B → Sign C → Had H →
    |(fromBlocks A B C H).det| ≤ (m : ℚ)^(m/2) * (q + 1) ∧
    (m : ℚ)^(m/2) * (q + 1) < (m : ℚ)^(m/2) * (q + 2 - 6/(q : ℚ))

end SignMatrices

namespace SignDistance
open Matrix
set_option autoImplicit false
variable {I J : Type} [Fintype I] [DecidableEq I]
def Sign (A : Matrix I J ℝ) := ∀ i j, A i j ^ 2 = 1

noncomputable def distance (A H : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, if A i j = H i j then 0 else 1

def Claim : Prop := ∀ q : ℕ, 8 ≤ q → Even q →
  let m := q^2
  ∀ (A : Matrix Unit Unit ℝ) (B : Matrix Unit (Fin m) ℝ)
    (C : Matrix (Fin m) Unit ℝ) (D H : Matrix (Fin m) (Fin m) ℝ),
    Sign A → Sign B → Sign C → Sign D → Sign H →
    Hᵀ * H = (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) →
    (m : ℝ)^(m/2) * (q + 2 - 6/(q : ℝ)) ≤ |(fromBlocks A B C D).det| →
    (q : ℝ)^3 < 64 * distance D H ^ 2

end SignDistance

namespace HadamardExcess
open Matrix
set_option autoImplicit false

def Sign {I J : Type} (A : Matrix I J ℚ) := ∀ i j, A i j ^ 2 = 1
def Had {I J : Type} [Fintype J] [DecidableEq I] (A : Matrix I J ℚ) :=
  Sign A ∧ ∀ i j, ∑ k, A i k * A j k = if i = j then (Fintype.card J : ℚ) else 0

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def twist (A : Matrix I J ℚ) (f : I → ℚ) (g : J → ℚ) : Matrix I J ℚ :=
  of fun i j => f i * A i j * g j

def rowSum (H : Matrix I I ℚ) (i : I) := ∑ j, H i j

def flags (a b c i : I) : ℚ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)

/-- Twice the indicator of the all-positive pattern on the marked rows. -/
def mask (H : Matrix I I ℚ) (a b c j : I) :=
  (1 + H a j + H b j + H c j) / 2

def negBlock (H : Matrix I I ℚ) (a b c : I) :=
  twist H (fun _ => 1) (fun j => 1 - mask H a b c j)

/-- Negate the selected columns, then restore their three marked entries. -/
def core (H : Matrix I I ℚ) (a b c : I) : Matrix I I ℚ :=
  of fun i j => negBlock H a b c i j + flags a b c i * mask H a b c j

def border (A : Matrix I I ℚ) :=
  fromBlocks (1 : Matrix Unit Unit ℚ) (of fun _ _ => -1) (of fun _ _ => 1) A


structure Normalized (H : Matrix I I ℚ) (a b c : I) : Prop where
  had : Had H
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  triple : ∀ j, H a j * H b j * H c j = 1
  zeroA : rowSum H a = 0
  zeroB : rowSum H b = 0
  zeroC : rowSum H c = 0
  nonneg : ∀ i, 0 ≤ rowSum H i

def Attained (m : ℕ) (r : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (H : Matrix K K ℚ) (a b c : K),
    Fintype.card K = m ∧ Normalized H a b c ∧
    Sign (border (core H a b c)) ∧
    r = (|(border (core H a b c)).det| : ℚ) / (m : ℝ)^(m/2)

def Claim : Prop :=
  (∀ m : ℕ, ∀ r : ℝ, Attained m r → r ≤ Real.sqrt (m-3) + 2) ∧
  (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m > N, ∃ r, Attained m r ∧ Real.sqrt m + 2 - ε < r)

end HadamardExcess
