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

/-! ## Proofs -/

namespace SignMatrices
open Matrix
set_option autoImplicit false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def bit (x y : Bool) : ℚ := if x && y then -1 else 1
private theorem bits (x y : Bool) : bit x y ^ 2 = 1 := by cases x <;> cases y <;> norm_num [bit]

private def join (A : Matrix I J ℚ) (f : I → I) : Matrix (Bool × I) (Bool × J) ℚ :=
  of fun i j => bit i.1 j.1 * A (if j.1 then f i.2 else i.2) j.2

omit [Fintype I] [DecidableEq J] in
private theorem had_join {A : Matrix I J ℚ} (ha : Had A) (f : I → I)
    (hf : Function.Injective f) : Had (join A f) := by
  constructor
  · intro i j
    simp only [join, of_apply, mul_pow, bits, ha.1 _ _, mul_one]
  · rintro ⟨i,a⟩ ⟨j,b⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [join, of_apply, ite_true, Bool.false_eq_true, ite_false]
    simp_rw [mul_mul_mul_comm (bit i _) _ (bit j _) _, ← Finset.mul_sum, ha.2, hf.eq_iff]
    cases i <;> cases j <;> by_cases h : a = b <;> simp [h, bit] <;> ring

private def twist (A : Matrix I J ℚ) (f : I → ℚ) (g : J → ℚ) : Matrix I J ℚ :=
  of fun i j => f i * A i j * g j

omit [Fintype I] [DecidableEq J] in
private theorem had_twist {A : Matrix I J ℚ} (ha : Had A)
    {f : I → ℚ} {g : J → ℚ} (hf : ∀ i, f i ^ 2 = 1) (hg : ∀ j, g j ^ 2 = 1) :
    Had (twist A f g) := by
  constructor
  · intro i j
    simp only [twist, of_apply, mul_pow, hf, hg, ha.1 _ _, mul_one]
  · intro i j
    have t (k : J) : twist A f g i k * twist A f g j k =
        f i * f j * (A i k * A j k) := by
      simp only [twist, of_apply]
      linear_combination (f i * A i k * (f j * A j k)) * hg k
    simp_rw [t, ← Finset.mul_sum, ha.2]
    split
    · subst j; rw [← sq, hf, one_mul]
    · ring

private abbrev R (I : Type) := I × Bool × I

private def perm (a b c j : I) : Equiv.Perm (Bool × I) :=
  (Equiv.swap (true,j) (true,b)).trans (Equiv.swap (false,c) (true,a))

private def block (U : Matrix I I ℚ) (a b c : I) : Matrix (R I) (R I) ℚ :=
  of fun x y => U x.1 y.1 * join U id (perm a b c y.1 x.2) y.2

private theorem had_block {U : Matrix I I ℚ} (hu : Had U) (a b c : I) :
    Had (block U a b c) := by
  have hv := had_join hu id Function.injective_id
  constructor
  · intro x y
    simp only [block, of_apply, mul_pow, hu.1 _ _, hv.1 _ _, mul_one]
  · rintro ⟨i,u⟩ ⟨j,v⟩
    rw [Fintype.sum_prod_type]
    simp only [block, of_apply]
    simp_rw [mul_mul_mul_comm (U i _) _ (U j _) _, ← Finset.mul_sum, hv.2, Equiv.apply_eq_iff_eq]
    by_cases e : u = v
    · simp only [e, ite_true, ← Finset.sum_mul, hu.2, Fintype.card_prod, Nat.cast_mul]
      by_cases h : i = j <;> simp [h]
    · simp [e]

private def corr (U : Matrix I I ℚ) (a b c : I) : Matrix (R I) (R I) ℚ :=
  twist (block U a b c) (fun x => if x.2.1 then U x.1 x.2.2 else 1)
    (fun y => join U id (true,b) y.2 * U a y.1)

private theorem had_corr {U : Matrix I I ℚ} (hu : Had U) (a b c : I) :
    Had (corr U a b c) := by
  apply had_twist (had_block hu a b c)
  · intro x; split; exact hu.1 _ _; norm_num
  · intro y
    simp only [mul_pow, (had_join hu id Function.injective_id).1 _ _, hu.1 _ _, one_mul]

private theorem corr_sum {U : Matrix I I ℚ} (hu : Had U) {a b c : I} (hab : a ≠ b)
    (i : I) (u : Bool) (k : I) :
    ∑ y, corr U a b c (i,u,k) y = if u then 2 * (Fintype.card I : ℚ) * U a k else 0 := by
  have hv := had_join hu id Function.injective_id
  have h (j : I) : perm a b c j (u,k) = (true,b) ↔ (u,k) = (true,j) := by
    rw [← (perm a b c j).apply_eq_iff_eq (x := (u,k)) (y := (true,j))]
    simp [perm, Equiv.swap_apply_def, hab.symm]
  rw [Fintype.sum_prod_type]
  simp only [corr, twist, block, of_apply]
  have t (j : I) (v : Bool × I) :
      (if u then U i k else 1) * (U i j * join U id (perm a b c j (u,k)) v) *
        (join U id (true,b) v * U a j) =
      ((if u then U i k else 1) * U i j * U a j) *
        (join U id (perm a b c j (u,k)) v * join U id (true,b) v) := by ring
  simp_rw [t, ← Finset.mul_sum, hv.2, h]
  cases u
  · simp
  · simp [mul_ite, ← sq, hu.1 _ _]; ring

private abbrev S (I : Type) := Bool × R I

private def exchange (T : Finset (I × I)) (x : R I) : R I :=
  (x.1, if (x.1,x.2.2) ∈ T then x.2.1 else !x.2.1, x.2.2)

private def finalH (U : Matrix I I ℚ) (a b c : I) (T : Finset (I × I)) : Matrix (S I) (S I) ℚ :=
  twist (join (corr U a b c) (exchange T))
    (fun x => bit x.1 (!x.2.2.1) * (if (x.2.1,x.2.2.2) ∈ T ∧ x.2.2.1 = false then 1 else U a x.2.2.2)) (fun _ => 1)

private theorem final_had {U : Matrix I I ℚ} (hu : Had U) (a b c : I) (T : Finset (I × I)) :
    Had (finalH U a b c T) := by
  have hf : Function.Involutive (exchange T) := by
    rintro ⟨i,j,k⟩
    by_cases h : (i,k) ∈ T <;> simp [exchange,h]
  apply had_twist (had_join (had_corr hu a b c) _ hf.injective)
  · intro x; rw [mul_pow, bits, one_mul]; split; norm_num; exact hu.1 _ _
  · intro; norm_num

private def mark (a k : I) : S I := (false,a,false,k)

private theorem pair_sum {U : Matrix I I ℚ} (hu : Had U) {a b c : I} (hab : a ≠ b)
    (T : Finset (I × I)) (i k : I) (u d : Bool) :
    ∑ y, finalH U a b c T (d,i,u,k) y =
      if (i,k) ∈ T then
        (if u && !d then 4 * (Fintype.card I : ℚ) else 0)
      else 2 * (Fintype.card I : ℚ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [finalH, twist, join, of_apply, mul_one, ite_true, Bool.false_eq_true, ite_false,
    ← Finset.mul_sum, exchange]
  simp_rw [corr_sum hu hab]
  have e := hu.1 a k
  by_cases h : (i,k) ∈ T <;> cases u <;> cases d <;> simp [h, bit] <;>
    ring_nf <;> rw [e] <;> ring

private theorem triple {U : Matrix I I ℚ} (hu : Had U) {a b c : I}
    (hac : a ≠ c) (hbc : b ≠ c) {T : Finset (I × I)}
    (ha : (a,a) ∈ T) (hb : (a,b) ∈ T) (hc : (a,c) ∈ T) (y : S I) :
    finalH U a b c T (mark a a) y * finalH U a b c T (mark a b) y *
    finalH U a b c T (mark a c) y = 1 := by
  obtain ⟨d,j,l,k⟩ := y
  have t (i : I) (hi : (a,i) ∈ T) :
      finalH U a b c T (mark a i) (d,j,l,k) =
        (join U id (perm a b c j (false,i)) (l,k) * join U id (true,b) (l,k)) := by
    have e : exchange T (a,false,i) = (a,false,i) := by simp [exchange,hi]
    unfold finalH twist
    simp only [mark, of_apply, hi, and_self, ite_true, mul_one]
    rw [join, of_apply]
    simp only [e, ite_self, bit, Bool.false_and, Bool.false_eq_true, ite_false, one_mul, corr,
      twist, block, of_apply]
    linear_combination (norm := ring)
        ((join U id (perm a b c j (false,i)) (l,k) * join U id (true,b) (l,k))) * hu.1 a j
  rw [t a ha,t b hb,t c hc]
  have hp (x : I) : perm a b c j (false,x) = if x = c then (true,a) else (false,x) := by
    simp [perm, Equiv.swap_apply_def]
  simp only [hp, hac, hbc, ite_false, ite_true]
  have eq : (U a k)^2 * (U b k)^4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hu.1, hu.1]; norm_num
  cases l <;> simp [join, bit] <;> linear_combination (norm := ring)
    eq

private def rowSum (H : Matrix I I ℚ) (i : I) := ∑ j, H i j

private theorem total {U : Matrix I I ℚ} (hu : Had U) {a b c : I} (hab : a ≠ b)
    {T : Finset (I × I)} (hc : T.card = 3) :
    ∑ x, rowSum (finalH U a b c T) x =
      (2 * (Fintype.card I : ℚ))^3 - 6 * (2 * (Fintype.card I : ℚ)) := by
  let F := rowSum (finalH U a b c T)
  have hm (i k : I) : ∑ u : Bool, ∑ d : Bool, F (d,i,u,k) =
      8 * (Fintype.card I : ℚ) - if (i,k) ∈ T then 4 * (Fintype.card I : ℚ) else 0 := by
    simp only [F, rowSum, Fintype.sum_bool, pair_sum hu hab]
    by_cases e : (i,k) ∈ T <;> simp [e] <;> ring
  change (∑ x, F x) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  simp_rw [hm]
  rw [← Fintype.sum_prod_type (fun p : I × I =>
    8 * (Fintype.card I : ℚ) - if p ∈ T then 4 * (Fintype.card I : ℚ) else 0)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [hc]
  ring

private def flags (a b c i : I) : ℚ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)

private def mask (H : Matrix I I ℚ) (a b c j : I) :=
  (1 + H a j + H b j + H c j) / 2

private theorem classify {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (j : I) :
    mask H a b c j = 0 ∨
      mask H a b c j = 2 ∧ H a j = 1 ∧ H b j = 1 ∧ H c j = 1 := by
  have hj := ht j
  have s (i : I) : H i j = 1 ∨ H i j = -1 := by simpa using hh.1 i j
  rcases s a with x|x <;> rcases s b with y|y <;> rcases s c with z|z <;>
    first | solve | norm_num [x,y,z] at hj | norm_num [mask,x,y,z]

private def negBlock (H : Matrix I I ℚ) (a b c : I) :=
  twist H (fun _ => 1) (fun j => 1 - mask H a b c j)

private def core (H : Matrix I I ℚ) (a b c : I) : Matrix I I ℚ :=
  of fun i j => negBlock H a b c i j + flags a b c i * mask H a b c j

private theorem core_sign {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Sign (core H a b c) := by
  intro i j
  simp only [core, negBlock, twist, of_apply, one_mul]
  rcases classify hh ht j with h|⟨h,x,y,z⟩
  · simpa only [h, sub_zero, mul_one, mul_zero, add_zero] using hh.1 i j
  by_cases e : i = a
  · subst i; norm_num [flags,h,x,hab,hac]
  by_cases f : i = b
  · subst i; norm_num [flags,h,y,hab.symm,hbc]
  by_cases g : i = c
  · subst i; norm_num [flags,h,z,hac.symm,hbc.symm]
  simp only [flags, e,f,g,ite_false, h, zero_mul, add_zero]
  convert hh.1 i j using 1
  ring

private theorem strip {H : Matrix I I ℚ} (hh : Had H) (a b c i : I) :
    ∑ j, H i j * mask H a b c j =
      (rowSum H i + (Fintype.card I : ℚ) * flags a b c i) / 2 := by
  simp_rw [mask, ← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul, mul_add, mul_one, Finset.sum_add_distrib, hh.2]
  simp [rowSum,flags,mul_add,mul_ite]
  ring

private def sideA (a b c : I) : Matrix I (Fin 2) ℚ := of fun i t =>
  if t = 0 then 1 else flags a b c i

private def sideB (H : Matrix I I ℚ) (a b c : I) : Matrix (Fin 2) I ℚ := of fun t j =>
  if t = 0 then 1 else mask H a b c j

private theorem action {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (i : I) (t : Fin 2) :
    (sideB H a b c * (negBlock H a b c)ᵀ) t i =
      ((if t = 0 then rowSum H i else -rowSum H i) -
        (Fintype.card I : ℚ) * flags a b c i) / 2 := by
  rw [Matrix.mul_apply]
  simp only [sideB, negBlock, twist, of_apply, transpose_apply, one_mul]
  split
  · simp only [one_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [strip hh a b c i]
    unfold rowSum
    ring
  · have h (j : I) : mask H a b c j * (H i j * (1 - mask H a b c j)) =
        -(H i j * mask H a b c j) := by
      rcases classify hh ht j with h|⟨h,_⟩ <;> rw [h] <;> ring
    simp_rw [h, Finset.sum_neg_distrib]
    rw [strip hh a b c i]
    ring

private theorem act_zero {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (t : Fin 2) :
    (sideB H a b c * (negBlock H a b c)ᵀ * sideA a b c) t 0 =
      ((if t = 0 then ∑ i, rowSum H i else -(∑ i, rowSum H i)) -
        3 * (Fintype.card I : ℚ)) / 2 := by
  rw [Matrix.mul_apply]
  simp only [sideA, of_apply, ite_true, mul_one]
  simp_rw [action hh ht]
  have e : ∑ i, flags a b c i = 3 := by simp [flags, Finset.sum_add_distrib]; norm_num
  split <;> simp_all only [div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] <;> ring

private theorem act_one {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (t : Fin 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : rowSum H a = 0) (hb : rowSum H b = 0) (hc : rowSum H c = 0) :
    (sideB H a b c * (negBlock H a b c)ᵀ * sideA a b c) t 1 =
      -(3 * (Fintype.card I : ℚ)) / 2 := by
  rw [Matrix.mul_apply]
  have e (f : I → ℚ) : ∑ i, f i * flags a b c i = f a + f b + f c := by
    simp [flags, mul_add, mul_ite, Finset.sum_add_distrib]
  simp only [sideA, of_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [e]
  simp [action hh ht, flags, hab,hac,hbc,hab.symm,hac.symm,hbc.symm,ha,hb,hc]
  ring

private def border (A : Matrix I I ℚ) :=
  fromBlocks (1 : Matrix Unit Unit ℚ) (of fun _ _ => -1) (of fun _ _ => 1) A

omit [Fintype I] [DecidableEq I] in
private theorem border_sign {A : Matrix I I ℚ} (h : Sign A) : Sign (border A) := by
  rintro (i|i) (j|j) <;> simp only [border, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, h _ _] <;> simp

private theorem factor {H : Matrix I I ℚ} (hh : Had H) (m : ℚ)
    (hm : m = Fintype.card I) (hm0 : m ≠ 0) (A : Matrix I (Fin 2) ℚ)
    (B : Matrix (Fin 2) I ℚ) :
    (H + A * B).det = H.det * (1 + m⁻¹ • (B * Hᵀ * A)).det := by
  have e : H * Hᵀ = m • (1 : Matrix I I ℚ) := by
    ext i j
    simp [Matrix.mul_apply, hh.2, hm, Matrix.one_apply]
  have eq : H + A * B = H * (1 + (m⁻¹ • (Hᵀ * A)) * B) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul,
      ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, inv_smul_smul₀ hm0]
  rw [eq, det_mul, det_one_add_mul_comm, Matrix.mul_smul, Matrix.mul_assoc]

private theorem had_det {H : Matrix I I ℚ} (hh : Had H) (r : ℕ)
    (hr : Fintype.card I = r * 2) :
    |H.det| = (Fintype.card I : ℚ)^r := by
  have e : H * Hᵀ = (Fintype.card I : ℚ) • (1 : Matrix I I ℚ) := by
    ext i j
    simp [Matrix.mul_apply, hh.2, Matrix.one_apply]
  have t := congrArg Matrix.det e
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, ← sq, hr, pow_mul] at t
  rw [hr]
  have w := sq_eq_sq_iff_eq_or_eq_neg.mp t
  rcases w with h | h <;> rw [h] <;> simp

private theorem lift_det {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : rowSum H a = 0) (hb : rowSum H b = 0) (hc : rowSum H c = 0)
    (m : ℚ) (hm : m = Fintype.card I) (hm0 : m ≠ 0) :
    (border (core H a b c)).det =
      (negBlock H a b c).det * -(2 + (∑ i, rowSum H i) / m) := by
  have hk : Had (negBlock H a b c) := by
    apply had_twist hh
    · intro; norm_num
    · intro j; rcases classify hh ht j with h|⟨h,_⟩ <;> norm_num [h]
  unfold border
  rw [det_fromBlocks_one₁₁]
  have e : core H a b c - (of fun (_ : I) (_ : Unit) => (1 : ℚ)) *
      (of fun (_ : Unit) (_ : I) => (-1 : ℚ)) =
      negBlock H a b c + sideA a b c * sideB H a b c := by
    ext i j
    simp [core, Matrix.mul_apply, Fin.sum_univ_two, sideA, sideB]
    ring
  rw [e, factor hk m hm hm0, det_fin_two]
  congr 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    act_zero hh ht, act_one hh ht _ hab hac hbc ha hb hc, ← hm]
  norm_num
  field_simp
  ring

theorem result : Claim := by
  rintro s hs ⟨U, hu⟩
  let a : Fin s := ⟨0, by omega⟩
  let b : Fin s := ⟨1, by omega⟩
  let c : Fin s := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  let T : Finset (Fin s × Fin s) := {(a,a), (a,b), (a,c)}
  have ht : T.card = 3 := by simp [T,hab,hac,hbc]
  let H := finalH U a b c T
  have hH : Had H := final_had hu _ _ _ _
  have ht' : ∀ j, H (mark a a) j * H (mark a b) j * H (mark a c) j = 1 :=
    triple hu hac hbc (by simp [T]) (by simp [T]) (by simp [T])
  have h1 : mark a a ≠ mark a b := by simp [mark,hab]
  have h2 : mark a a ≠ mark a c := by simp [mark,hac]
  have h3 : mark a b ≠ mark a c := by simp [mark,hbc]
  have hzero (k : Fin s) (hk : (a,k) ∈ T) : rowSum H (mark a k) = 0 := by
    simp [rowSum, H, mark, pair_sum hu hab, hk]
  let X := border (core H (mark a a) (mark a b) (mark a c))
  have hx : Sign X := border_sign (core_sign hH ht' h1 h2 h3)
  have hm : Fintype.card (S (Fin s)) = (2*s)^2 := by simp [S,R]; ring
  have hq : (8 : ℚ) ≤ 2 * (s : ℚ) := by exact_mod_cast (show 8 ≤ 2*s by omega)
  have hp : (0 : ℚ) < 2 * (s : ℚ) := by linarith
  have hm' : (2 * (s : ℚ))^2 = Fintype.card (S (Fin s)) := by rw [hm]; push_cast; rfl
  have hr : Fintype.card (S (Fin s)) = ((2*s)^2/2)*2 := by
    rw [hm, mul_pow]; omega
  have hn : Had (negBlock H (mark a a) (mark a b) (mark a c)) := by
    apply had_twist hH
    · intro; norm_num
    · intro j; rcases classify hH ht' j with h|⟨h,_⟩ <;> norm_num [h]
  let e : Fin ((2*s)^2+1) ≃ Unit ⊕ S (Fin s) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit,hm,Nat.add_comm])
  refine ⟨X.submatrix e e, fun i j => hx (e i) (e j), ?_⟩
  rw [det_submatrix_equiv_self]
  unfold X
  rw [lift_det hH ht' h1 h2 h3 (hzero a (by simp [T])) (hzero b (by simp [T]))
    (hzero c (by simp [T])) _ hm' (pow_ne_zero _ hp.ne'), abs_mul, abs_neg, had_det hn _ hr]
  have he : ∑ i, rowSum H i = (2 * (s : ℚ))^3 - 6 * (2 * (s : ℚ)) := by
    simpa only [Fintype.card_fin] using total hu (c := c) hab ht
  rw [he, hm]
  push_cast
  have haux : (6 : ℚ) / (2 * s) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have eq : (2 : ℚ) + ((2 * (s : ℚ))^3 - 6 * (2 * (s : ℚ))) / (2 * (s : ℚ))^2 =
      2 * (s : ℚ) + 2 - 6 / (2 * s) := by
    have hs0 : (s : ℚ) ≠ 0 := by linarith
    field_simp
    ring
  rw [eq, abs_of_nonneg (by linarith : (0 : ℚ) ≤ 2 * (s : ℚ) + 2 - 6 / (2 * s))]

private theorem sylvester (k : ℕ) : ∃ U : Matrix (Fin (2^k)) (Fin (2^k)) ℚ, Had U := by
  induction k with
  | zero =>
    refine ⟨of fun _ _ => 1, ?_, ?_⟩
    · intro i j; simp
    · intro i j
      have : i = j := by omega
      simp [this]
  | succ k ih =>
    obtain ⟨U,h⟩ := ih
    let e : Fin (2^(k+1)) ≃ Bool × Fin (2^k) :=
      Fintype.equivOfCardEq (by simp [pow_succ'])
    have hd := had_join h id Function.injective_id
    refine ⟨(join U id).submatrix e e, fun i j => hd.1 (e i) (e j), ?_⟩
    intro i j
    rw [← Fintype.card_congr e.symm]
    simpa only [Matrix.submatrix_apply, Equiv.apply_eq_iff_eq] using
      (e.sum_comp (fun t => join U id (e i) t * join U id (e j) t)).trans (hd.2 (e i) (e j))

theorem powers : PowerClaim := by
  intro k hk
  have hk' : 4 ≤ 2^(k-1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k-1)
  have ht := result _ hk' (sylvester (k-1))
  have hq : 2 * 2^(k-1) = 2^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← hq]; exact ht

private theorem cs {H : Matrix I I ℚ} (hh : Had H)
    {B : Matrix Unit I ℚ} (hb : Sign B) {C : Matrix I Unit ℚ} (hc : Sign C)
    {q : ℚ} (hq : 0 < q) (hm : (Fintype.card I : ℚ) = q^2) :
    |(B * ((q^2)⁻¹ • Hᵀ) * C) () ()| ≤ q := by
  have e : H * Hᵀ = q^2 • (1 : Matrix I I ℚ) := by
    ext i j
    simp [Matrix.mul_apply, hh.2, hm, Matrix.one_apply]
  let V := Hᵀ * C
  have hv : ∑ i, V i () ^ 2 = q^2 * q^2 := by
    have h : Vᵀ * V = q^2 • (Cᵀ * C) := by
      unfold V
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc H, e,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    have ht := congrArg (fun M => M () ()) h
    simpa only [Matrix.mul_apply, transpose_apply, ← sq, Matrix.smul_apply, smul_eq_mul,
      hc _ _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hm] using ht
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B ()) (fun i => V i ())
  rw [hv] at h
  simp only [hb _ _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,hm] at h
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hq 2)), inv_mul_le_iff₀ (pow_pos hq 2)]
  change |∑ i, B () i * V i ()| ≤ q^2 * q
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact h.trans (by ring_nf; exact le_rfl)

theorem border_bound : BorderClaim := by
  intro q hq he m A B C H ha hb hc hh
  have hp : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm : (Fintype.card (Fin m) : ℚ) = (q : ℚ)^2 := by simp [m]
  have hi : H * (((q : ℚ)^2)⁻¹ • Hᵀ) = 1 := by
    rw [Matrix.mul_smul]
    have e : H * Hᵀ = (q : ℚ)^2 • (1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext i j
      simp [Matrix.mul_apply, hh.2, m, Matrix.one_apply]
    rw [e, inv_smul_smul₀ (pow_ne_zero 2 hp.ne')]
  let : Invertible H := invertibleOfRightInverse H _ hi
  have hr : Fintype.card (Fin m) = m/2 * 2 := by
    rw [Fintype.card_fin]
    obtain ⟨z,hz⟩ := he
    dsimp [m]
    rw [hz, ← two_mul, mul_pow]
    omega
  constructor
  · rw [det_fromBlocks₂₂, abs_mul, had_det hh _ hr, Fintype.card_fin, det_unique,
      Matrix.sub_apply, invOf_eq_right_inv hi]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : |A () ()| = 1 := by
      have h : A () () = 1 ∨ A () () = -1 := by simpa using ha () ()
      rcases h with h|h <;> simp [h]
    exact (abs_sub _ _).trans (by rw [h, add_comm]; exact add_le_add_left (cs hh hb hc hp hm) _)
  · apply mul_lt_mul_of_pos_left _ (by dsimp [m]; positivity)
    have h : (6 : ℚ) / q < 1 := (div_lt_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast (by omega : 6 < q))
    linarith

#print axioms result
#print axioms powers
#print axioms border_bound

end SignMatrices

namespace SignDistance
open Matrix
set_option autoImplicit false
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section

private theorem det_bound {D : Matrix I I ℝ} (hd : Sign D) (m : ℝ)
    (hm : (Fintype.card I : ℝ) = m) (hp : 0 < m) (r : ℕ) (hr : Fintype.card I = r * 2) :
    |D.det| ≤ m^r := by
  have h := Matrix.posSemidef_conjTranspose_mul_self D
  let f := h.1.eigenvalues
  have hf : ∀ i, 0 ≤ f i := h.eigenvalues_nonneg
  have sum : ∑ i, f i = m*m := by
    have ht := h.1.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    unfold f; rw [← ht]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← sq, hd _ _, hm]
  have prod : ∏ i, f i = D.det^2 := by
    have ht := h.1.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    unfold f; rw [← ht]
    simp [det_mul, sq]
  have es : ∑ i, (f i / m - 1) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum]
    simp [hm, hp.ne']
  have bound : ∏ i, f i ≤ ∏ i, m * Real.exp (f i / m - 1) := by
    refine Finset.prod_le_prod₀ (fun i _ => hf i) ?_
    intro i _
    rw [mul_comm m, ← div_le_iff₀ hp]
    linarith [Real.add_one_le_exp (f i / m - 1)]
  rw [prod, Finset.prod_mul_distrib, ← Real.exp_sum, es, Real.exp_zero, mul_one,
    Finset.prod_const, Finset.card_univ, hr, pow_mul] at bound
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

private def energy (x : I → ℝ) := ∑ i, x i ^ 2

omit [DecidableEq I] in
private theorem epos (x : I → ℝ) : 0 ≤ energy x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [DecidableEq I] in
private theorem dot (x : I → ℝ) : energy x = x ⬝ᵥ x := by simp [energy,dotProduct,sq]

private theorem isometry {H : Matrix I I ℝ} {q : ℝ}
    (h : Hᵀ * H = q^2 • (1 : Matrix I I ℝ)) (z : I → ℝ) :
    energy (H *ᵥ z) = q^2 * energy z := by
  rw [dot, dot, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h,
    smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]

omit [DecidableEq I] in
private theorem frobenius (E : Matrix I I ℝ) (z : I → ℝ) :
    energy (E *ᵥ z) ≤ (∑ i, energy (E i)) * energy z := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) z

omit [DecidableEq I] in
private theorem flip_size {A H : Matrix I I ℝ} (ha : Sign A) (hh : Sign H) :
    ∑ i, energy ((A-H) i) = 4 * distance A H := by
  unfold distance energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ : A i j = 1 ∨ A i j = -1 := by simpa using ha i j
  have h₂ : H i j = 1 ∨ H i j = -1 := by simpa using hh i j
  rcases h₁ with x|x <;> rcases h₂ with y|y <;> norm_num [x,y]

private theorem inv {A H : Matrix I I ℝ} {q : ℝ}
    (h : Hᵀ * H = q^2 • (1 : Matrix I I ℝ))
    (ht : ∑ i, energy ((A-H) i) < q^2) : IsUnit A := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  by_contra hn
  let z := x-y
  have hp : 0 < energy z := (epos z).lt_of_ne (by
    rw [dot, ne_comm, Ne, dotProduct_self_eq_zero]
    exact sub_ne_zero.mpr hn)
  have he : (A-H) *ᵥ z = -(H *ᵥ z) := by
    rw [sub_mulVec, show A *ᵥ z = 0 by unfold z; rw [mulVec_sub,hxy,sub_self], zero_sub]
  have hh := frobenius (A-H) z
  rw [he, show energy (-(H *ᵥ z)) = energy (H *ᵥ z) by simp [energy], isometry h] at hh
  exact (mul_lt_mul_of_pos_right ht hp).not_ge hh

omit [DecidableEq I] in
private theorem single_bound (v : I → ℝ) (i : I) : |v i| ≤ Real.sqrt (energy v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

omit [DecidableEq I] in
private theorem l1 {E : Matrix I I ℝ} (he : ∀ i j, E i j = 0 ∨ (E i j)^2 = 4)
    {v : I → ℝ} {b : ℝ} (hb : ∀ i, |v i| ≤ b) :
    ∑ i, |(E *ᵥ v) i| ≤ (∑ i, energy (E i)) * b / 2 := by
  rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold energy
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  rcases he i j with h|h
  · simp [h]
  have ht : |E i j| = 2 := by nlinarith [sq_abs (E i j),abs_nonneg (E i j)]
  rw [ht,h]
  linarith [hb j]

omit [DecidableEq I] in
private theorem l2 {E : Matrix I I ℝ} (he : ∀ i j, E i j = 0 ∨ (E i j)^2 = 4)
    {y : I → ℝ} (hy : ∀ i, |y i| = 1) (w : I → ℝ)
    {t : ℝ} (ht : ∑ i, energy (E i) = 4*t) :
    energy (E *ᵥ w) ≤ 8*t^2 + 8*t*energy (w-y) := by
  have b := l1 he (fun i => (hy i).le)
  rw [ht] at b
  have lo : energy (E *ᵥ y) ≤ (∑ i, |(E *ᵥ y) i|)^2 := by
    rw [sq,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |(E *ᵥ y) j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
  have b' := frobenius E (w-y)
  rw [ht] at b'
  have hh : energy (E *ᵥ w) ≤ 2 * energy (E *ᵥ y) + 2 * energy (E *ᵥ (w-y)) := by
    unfold energy
    rw [mulVec_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg ((E *ᵥ w) i - 2 * (E *ᵥ y) i)]
  nlinarith only [hh,b',lo,pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) b 2]

private theorem margin {q t : ℝ} (hq : 8 ≤ q) (ht : 64*t^2 ≤ q^3) :
    20*t ≤ q^2 := by
  have h : 0 ≤ q^3 := pow_nonneg (by linarith) _
  nlinarith only [ht,mul_le_mul_of_nonneg_right hq h, sq_nonneg q]

private theorem estimate {H E : Matrix I I ℝ} {q t : ℝ}
    (hq : 8 ≤ q) (hm : (Fintype.card I : ℝ) = q^2) (ht : 64*t^2 ≤ q^3)
    (hH : Hᵀ * H = q^2 • (1 : Matrix I I ℝ))
    (hE : ∀ i j, E i j = 0 ∨ (E i j)^2 = 4)
    (ht' : ∑ i, energy (E i) = 4*t)
    {x y w : I → ℝ} (hx : ∀ i, |x i| = 1) (hy : ∀ i, |y i| = 1)
    (hw : H *ᵥ w = q • x - E *ᵥ w) :
    y ⬝ᵥ w < q*(q+1/4) := by
  have hp : 0 < q := by linarith
  let d := energy (w-y)
  let u := Real.sqrt d
  have hd : 0 ≤ d := epos _
  have hu : u^2 = d := Real.sq_sqrt hd
  have h1 := l1 hE (v := w) (b := 1 + u) (by
    intro i
    have h := single_bound (w-y) i
    rw [Pi.sub_apply] at h
    calc
      |w i| = |y i + (w i - y i)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hy i).le h))
  rw [ht'] at h1
  have h2 := l2 hE hy w ht'
  have he (v : I → ℝ) (hv : ∀ i, |v i| = 1) : energy v = q^2 := by
    have h (i : I) : v i ^ 2 = 1 := by rw [← sq_abs, hv]; norm_num
    simp [energy,h,hm]
  have h3 : q^2 * energy w ≤ q^2 * energy x + 2*q*(∑ i, |(E *ᵥ w) i|) + energy (E *ᵥ w) := by
    rw [← isometry hH,hw]
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h := neg_le_abs (x i * (E *ᵥ w) i)
    rw [abs_mul, hx, one_mul] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hp.le]
  rw [he x hx] at h3
  have h4 : energy w = d - q^2 + 2 * (y ⬝ᵥ w) := by
    rw [← he y hy]
    dsimp [d]
    rw [dot, dot, dot, sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w y]
    ring
  rw [h4] at h3
  change energy (E *ᵥ w) ≤ 8*t^2 + 8*t*d at h2
  have hmarg := margin hq ht
  have hsq := sq_nonneg (4*t - q*u)
  have h5 : 4*t*q*u ≤ 8*t^2 + q^2*d/2 := by
    rw [← hu]; nlinarith only [hsq]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg q)
  linarith only [h3,h2,h5,mul_le_mul_of_nonneg_left h1 hp.le,ht,
    mul_le_mul_of_nonneg_left hmarg hp.le, mul_le_mul_of_nonneg_right hmarg hd,
    mul_nonneg (sq_nonneg q) hd, pow_pos hp 3]

private theorem abs_sign {x : ℝ} (h : x^2 = 1) : |x| = 1 := by
  have e : x = 1 ∨ x = -1 := by simpa using h
  rcases e with e|e <;> simp [e]

theorem result : Claim := by
  intro q hq he m A B C D H ha hb hc hd hh hH hdet
  by_contra! ht
  have hq' : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  have hm : (Fintype.card (Fin m) : ℝ) = (q : ℝ)^2 := by simp [m]
  have hm' : (m : ℝ) = (q : ℝ)^2 := by simp [m]
  rw [hm'] at hH
  have ht' := flip_size hd hh
  have hE (i j : Fin m) : (D-H) i j = 0 ∨ (D-H) i j ^ 2 = 4 := by
    have a : D i j = 1 ∨ D i j = -1 := by simpa using hd i j
    have b : H i j = 1 ∨ H i j = -1 := by simpa using hh i j
    rcases a with a|a <;> rcases b with b|b <;> norm_num [a,b]
  let _ : Invertible D := (inv hH (A := D) (by
    rw [ht']; linarith only [margin hq' ht, sq_pos_of_pos hp])).invertible
  let x := fun i => C i ()
  let y := B ()
  let w := (q : ℝ) • (⅟D *ᵥ x)
  have hw : H *ᵥ w = (q : ℝ) • x - (D-H) *ᵥ w := by
    rw [sub_mulVec, show D *ᵥ w = (q : ℝ) • x by
      unfold w
      rw [mulVec_smul,mulVec_mulVec,mul_invOf_self,one_mulVec], sub_sub_cancel]
  have hx : ∀ i, |x i| = 1 := fun i => abs_sign (hc i ())
  have hy : ∀ i, |y i| = 1 := fun i => abs_sign (hb () i)
  have hy' : ∀ i, |(-y) i| = 1 := by simp [hy]
  have hi := estimate hq' hm ht hH hE ht' hx hy hw
  have hj := estimate hq' hm ht hH hE ht' hx hy' hw
  rw [neg_dotProduct] at hj
  have hterm : |(B * ⅟D * C) () ()| < (q : ℝ) + 1/4 := by
    rw [Matrix.mul_assoc]
    change |y ⬝ᵥ (⅟D *ᵥ x)| < _
    change y ⬝ᵥ ((q : ℝ) • (⅟D *ᵥ x)) < _ at hi
    change -(y ⬝ᵥ ((q : ℝ) • (⅟D *ᵥ x))) < _ at hj
    rw [dotProduct_smul,smul_eq_mul] at hi hj
    exact abs_lt.mpr ⟨by apply lt_of_mul_lt_mul_left _ hp.le; linarith, lt_of_mul_lt_mul_left hi hp.le⟩
  have hrest : |A () () - (B * ⅟D * C) () ()| < (q : ℝ) + 2 - 6/q := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_sign (ha () ())]
    have : (6 : ℝ) / q ≤ 3/4 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have hr : Fintype.card (Fin m) = m/2*2 := by
    rw [Fintype.card_fin]
    obtain ⟨z,hz⟩ := he
    dsimp [m]
    rw [hz, ← two_mul, mul_pow]
    omega
  have hp' : (0 : ℝ) < m := by rw [hm']; positivity
  have hd' := det_bound hd m (by simp) hp' _ hr
  rw [det_fromBlocks₂₂, abs_mul, det_unique (A - B * ⅟D * C), Matrix.sub_apply] at hdet
  exact hdet.not_gt ((mul_le_mul_of_nonneg_right hd' (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hrest (pow_pos hp' _)))

#print axioms result
end
end SignDistance

namespace HadamardExcess
open Matrix
set_option autoImplicit false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def bit (x y : Bool) : ℚ := if x && y then -1 else 1
private theorem bits (x y : Bool) : bit x y ^ 2 = 1 := by cases x <;> cases y <;> norm_num [bit]

private def join (A : Matrix I J ℚ) (f : I → I) : Matrix (Bool × I) (Bool × J) ℚ :=
  of fun i j => bit i.1 j.1 * A (if j.1 then f i.2 else i.2) j.2

omit [Fintype I] [DecidableEq J] in
private theorem had_join {A : Matrix I J ℚ} (ha : Had A) (f : I → I)
    (hf : Function.Injective f) : Had (join A f) := by
  constructor
  · intro i j
    simp only [join, of_apply, mul_pow, bits, ha.1 _ _, mul_one]
  · rintro ⟨i,a⟩ ⟨j,b⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [join, of_apply, ite_true, Bool.false_eq_true, ite_false]
    simp_rw [mul_mul_mul_comm (bit i _) _ (bit j _) _, ← Finset.mul_sum, ha.2, hf.eq_iff]
    cases i <;> cases j <;> by_cases h : a = b <;> simp [h, bit] <;> ring

omit [Fintype I] [DecidableEq J] in
private theorem had_twist {A : Matrix I J ℚ} (ha : Had A)
    {f : I → ℚ} {g : J → ℚ} (hf : ∀ i, f i ^ 2 = 1) (hg : ∀ j, g j ^ 2 = 1) :
    Had (twist A f g) := by
  constructor
  · intro i j
    simp only [twist, of_apply, mul_pow, hf, hg, ha.1 _ _, mul_one]
  · intro i j
    have t (k : J) : twist A f g i k * twist A f g j k =
        f i * f j * (A i k * A j k) := by
      simp only [twist, of_apply]
      linear_combination (f i * A i k * (f j * A j k)) * hg k
    simp_rw [t, ← Finset.mul_sum, ha.2]
    split
    · subst j; rw [← sq, hf, one_mul]
    · ring

private abbrev R (I : Type) := I × Bool × I

private def perm (a b c j : I) : Equiv.Perm (Bool × I) :=
  (Equiv.swap (true,j) (true,b)).trans (Equiv.swap (false,c) (true,a))

private def block (U : Matrix I I ℚ) (a b c : I) : Matrix (R I) (R I) ℚ :=
  of fun x y => U x.1 y.1 * join U id (perm a b c y.1 x.2) y.2

private theorem had_block {U : Matrix I I ℚ} (hu : Had U) (a b c : I) :
    Had (block U a b c) := by
  have hv := had_join hu id Function.injective_id
  constructor
  · intro x y
    simp only [block, of_apply, mul_pow, hu.1 _ _, hv.1 _ _, mul_one]
  · rintro ⟨i,u⟩ ⟨j,v⟩
    rw [Fintype.sum_prod_type]
    simp only [block, of_apply]
    simp_rw [mul_mul_mul_comm (U i _) _ (U j _) _, ← Finset.mul_sum, hv.2, Equiv.apply_eq_iff_eq]
    by_cases e : u = v
    · simp only [e, ite_true, ← Finset.sum_mul, hu.2, Fintype.card_prod, Nat.cast_mul]
      by_cases h : i = j <;> simp [h]
    · simp [e]

private def corr (U : Matrix I I ℚ) (a b c : I) : Matrix (R I) (R I) ℚ :=
  twist (block U a b c) (fun x => if x.2.1 then U x.1 x.2.2 else 1)
    (fun y => join U id (true,b) y.2 * U a y.1)

private theorem had_corr {U : Matrix I I ℚ} (hu : Had U) (a b c : I) :
    Had (corr U a b c) := by
  apply had_twist (had_block hu a b c)
  · intro x; split; exact hu.1 _ _; norm_num
  · intro y
    simp only [mul_pow, (had_join hu id Function.injective_id).1 _ _, hu.1 _ _, one_mul]

private theorem corr_sum {U : Matrix I I ℚ} (hu : Had U) {a b c : I} (hab : a ≠ b)
    (i : I) (u : Bool) (k : I) :
    ∑ y, corr U a b c (i,u,k) y = if u then 2 * (Fintype.card I : ℚ) * U a k else 0 := by
  have hv := had_join hu id Function.injective_id
  have h (j : I) : perm a b c j (u,k) = (true,b) ↔ (u,k) = (true,j) := by
    rw [← (perm a b c j).apply_eq_iff_eq (x := (u,k)) (y := (true,j))]
    simp [perm, Equiv.swap_apply_def, hab.symm]
  rw [Fintype.sum_prod_type]
  simp only [corr, twist, block, of_apply]
  have t (j : I) (v : Bool × I) :
      (if u then U i k else 1) * (U i j * join U id (perm a b c j (u,k)) v) *
        (join U id (true,b) v * U a j) =
      ((if u then U i k else 1) * U i j * U a j) *
        (join U id (perm a b c j (u,k)) v * join U id (true,b) v) := by ring
  simp_rw [t, ← Finset.mul_sum, hv.2, h]
  cases u
  · simp
  · simp [mul_ite, ← sq, hu.1 _ _]; ring

private abbrev S (I : Type) := Bool × R I

private def exchange (T : Finset (I × I)) (x : R I) : R I :=
  (x.1, if (x.1,x.2.2) ∈ T then x.2.1 else !x.2.1, x.2.2)

private def finalH (U : Matrix I I ℚ) (a b c : I) (T : Finset (I × I)) : Matrix (S I) (S I) ℚ :=
  twist (join (corr U a b c) (exchange T))
    (fun x => bit x.1 (!x.2.2.1) * (if (x.2.1,x.2.2.2) ∈ T ∧ x.2.2.1 = false then 1 else U a x.2.2.2)) (fun _ => 1)

private theorem final_had {U : Matrix I I ℚ} (hu : Had U) (a b c : I) (T : Finset (I × I)) :
    Had (finalH U a b c T) := by
  have hf : Function.Involutive (exchange T) := by
    rintro ⟨i,j,k⟩
    by_cases h : (i,k) ∈ T <;> simp [exchange,h]
  apply had_twist (had_join (had_corr hu a b c) _ hf.injective)
  · intro x; rw [mul_pow, bits, one_mul]; split; norm_num; exact hu.1 _ _
  · intro; norm_num

private def mark (a k : I) : S I := (false,a,false,k)

private theorem pair_sum {U : Matrix I I ℚ} (hu : Had U) {a b c : I} (hab : a ≠ b)
    (T : Finset (I × I)) (i k : I) (u d : Bool) :
    ∑ y, finalH U a b c T (d,i,u,k) y =
      if (i,k) ∈ T then
        (if u && !d then 4 * (Fintype.card I : ℚ) else 0)
      else 2 * (Fintype.card I : ℚ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [finalH, twist, join, of_apply, mul_one, ite_true, Bool.false_eq_true, ite_false,
    ← Finset.mul_sum, exchange]
  simp_rw [corr_sum hu hab]
  have e := hu.1 a k
  by_cases h : (i,k) ∈ T <;> cases u <;> cases d <;> simp [h, bit] <;>
    ring_nf <;> rw [e] <;> ring

private theorem triple {U : Matrix I I ℚ} (hu : Had U) {a b c : I}
    (hac : a ≠ c) (hbc : b ≠ c) {T : Finset (I × I)}
    (ha : (a,a) ∈ T) (hb : (a,b) ∈ T) (hc : (a,c) ∈ T) (y : S I) :
    finalH U a b c T (mark a a) y * finalH U a b c T (mark a b) y *
    finalH U a b c T (mark a c) y = 1 := by
  obtain ⟨d,j,l,k⟩ := y
  have t (i : I) (hi : (a,i) ∈ T) :
      finalH U a b c T (mark a i) (d,j,l,k) =
        (join U id (perm a b c j (false,i)) (l,k) * join U id (true,b) (l,k)) := by
    have e : exchange T (a,false,i) = (a,false,i) := by simp [exchange,hi]
    unfold finalH twist
    simp only [mark, of_apply, hi, and_self, ite_true, mul_one]
    rw [join, of_apply]
    simp only [e, ite_self, bit, Bool.false_and, Bool.false_eq_true, ite_false, one_mul, corr,
      twist, block, of_apply]
    linear_combination (norm := ring)
        ((join U id (perm a b c j (false,i)) (l,k) * join U id (true,b) (l,k))) * hu.1 a j
  rw [t a ha,t b hb,t c hc]
  have hp (x : I) : perm a b c j (false,x) = if x = c then (true,a) else (false,x) := by
    simp [perm, Equiv.swap_apply_def]
  simp only [hp, hac, hbc, ite_false, ite_true]
  have eq : (U a k)^2 * (U b k)^4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hu.1, hu.1]; norm_num
  cases l <;> simp [join, bit] <;> linear_combination (norm := ring)
    eq

private theorem total {U : Matrix I I ℚ} (hu : Had U) {a b c : I} (hab : a ≠ b)
    {T : Finset (I × I)} (hc : T.card = 3) :
    ∑ x, rowSum (finalH U a b c T) x =
      (2 * (Fintype.card I : ℚ))^3 - 6 * (2 * (Fintype.card I : ℚ)) := by
  let F := rowSum (finalH U a b c T)
  have hm (i k : I) : ∑ u : Bool, ∑ d : Bool, F (d,i,u,k) =
      8 * (Fintype.card I : ℚ) - if (i,k) ∈ T then 4 * (Fintype.card I : ℚ) else 0 := by
    simp only [F, rowSum, Fintype.sum_bool, pair_sum hu hab]
    by_cases e : (i,k) ∈ T <;> simp [e] <;> ring
  change (∑ x, F x) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  simp_rw [hm]
  rw [← Fintype.sum_prod_type (fun p : I × I =>
    8 * (Fintype.card I : ℚ) - if p ∈ T then 4 * (Fintype.card I : ℚ) else 0)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [hc]
  ring

private theorem classify {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (j : I) :
    mask H a b c j = 0 ∨
      mask H a b c j = 2 ∧ H a j = 1 ∧ H b j = 1 ∧ H c j = 1 := by
  have hj := ht j
  have s (i : I) : H i j = 1 ∨ H i j = -1 := by simpa using hh.1 i j
  rcases s a with x|x <;> rcases s b with y|y <;> rcases s c with z|z <;>
    first | solve | norm_num [x,y,z] at hj | norm_num [mask,x,y,z]

private theorem core_sign {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Sign (core H a b c) := by
  intro i j
  simp only [core, negBlock, twist, of_apply, one_mul]
  rcases classify hh ht j with h|⟨h,x,y,z⟩
  · simpa only [h, sub_zero, mul_one, mul_zero, add_zero] using hh.1 i j
  by_cases e : i = a
  · subst i; norm_num [flags,h,x,hab,hac]
  by_cases f : i = b
  · subst i; norm_num [flags,h,y,hab.symm,hbc]
  by_cases g : i = c
  · subst i; norm_num [flags,h,z,hac.symm,hbc.symm]
  simp only [flags, e,f,g,ite_false, h, zero_mul, add_zero]
  convert hh.1 i j using 1
  ring

private theorem strip {H : Matrix I I ℚ} (hh : Had H) (a b c i : I) :
    ∑ j, H i j * mask H a b c j =
      (rowSum H i + (Fintype.card I : ℚ) * flags a b c i) / 2 := by
  simp_rw [mask, ← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul, mul_add, mul_one, Finset.sum_add_distrib, hh.2]
  simp [rowSum,flags,mul_add,mul_ite]
  ring

private def sideA (a b c : I) : Matrix I (Fin 2) ℚ := of fun i t =>
  if t = 0 then 1 else flags a b c i

private def sideB (H : Matrix I I ℚ) (a b c : I) : Matrix (Fin 2) I ℚ := of fun t j =>
  if t = 0 then 1 else mask H a b c j

private theorem action {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (i : I) (t : Fin 2) :
    (sideB H a b c * (negBlock H a b c)ᵀ) t i =
      ((if t = 0 then rowSum H i else -rowSum H i) -
        (Fintype.card I : ℚ) * flags a b c i) / 2 := by
  rw [Matrix.mul_apply]
  simp only [sideB, negBlock, twist, of_apply, transpose_apply, one_mul]
  split
  · simp only [one_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [strip hh a b c i]
    unfold rowSum
    ring
  · have h (j : I) : mask H a b c j * (H i j * (1 - mask H a b c j)) =
        -(H i j * mask H a b c j) := by
      rcases classify hh ht j with h|⟨h,_⟩ <;> rw [h] <;> ring
    simp_rw [h, Finset.sum_neg_distrib]
    rw [strip hh a b c i]
    ring

private theorem act_zero {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (t : Fin 2) :
    (sideB H a b c * (negBlock H a b c)ᵀ * sideA a b c) t 0 =
      ((if t = 0 then ∑ i, rowSum H i else -(∑ i, rowSum H i)) -
        3 * (Fintype.card I : ℚ)) / 2 := by
  rw [Matrix.mul_apply]
  simp only [sideA, of_apply, ite_true, mul_one]
  simp_rw [action hh ht]
  have e : ∑ i, flags a b c i = 3 := by simp [flags, Finset.sum_add_distrib]; norm_num
  split <;> simp_all only [div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] <;> ring

private theorem act_one {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1) (t : Fin 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : rowSum H a = 0) (hb : rowSum H b = 0) (hc : rowSum H c = 0) :
    (sideB H a b c * (negBlock H a b c)ᵀ * sideA a b c) t 1 =
      -(3 * (Fintype.card I : ℚ)) / 2 := by
  rw [Matrix.mul_apply]
  have e (f : I → ℚ) : ∑ i, f i * flags a b c i = f a + f b + f c := by
    simp [flags, mul_add, mul_ite, Finset.sum_add_distrib]
  simp only [sideA, of_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [e]
  simp [action hh ht, flags, hab,hac,hbc,hab.symm,hac.symm,hbc.symm,ha,hb,hc]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem border_sign {A : Matrix I I ℚ} (h : Sign A) : Sign (border A) := by
  rintro (i|i) (j|j) <;> simp only [border, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, h _ _] <;> simp

private theorem factor {H : Matrix I I ℚ} (hh : Had H) (m : ℚ)
    (hm : m = Fintype.card I) (hm0 : m ≠ 0) (A : Matrix I (Fin 2) ℚ)
    (B : Matrix (Fin 2) I ℚ) :
    (H + A * B).det = H.det * (1 + m⁻¹ • (B * Hᵀ * A)).det := by
  have e : H * Hᵀ = m • (1 : Matrix I I ℚ) := by
    ext i j
    simp [Matrix.mul_apply, hh.2, hm, Matrix.one_apply]
  have eq : H + A * B = H * (1 + (m⁻¹ • (Hᵀ * A)) * B) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul,
      ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, inv_smul_smul₀ hm0]
  rw [eq, det_mul, det_one_add_mul_comm, Matrix.mul_smul, Matrix.mul_assoc]

private theorem had_det {H : Matrix I I ℚ} (hh : Had H) (r : ℕ)
    (hr : Fintype.card I = r * 2) :
    |H.det| = (Fintype.card I : ℚ)^r := by
  have e : H * Hᵀ = (Fintype.card I : ℚ) • (1 : Matrix I I ℚ) := by
    ext i j
    simp [Matrix.mul_apply, hh.2, Matrix.one_apply]
  have t := congrArg Matrix.det e
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, ← sq, hr, pow_mul] at t
  rw [hr]
  have w := sq_eq_sq_iff_eq_or_eq_neg.mp t
  rcases w with h | h <;> rw [h] <;> simp

private theorem lift_det {H : Matrix I I ℚ} (hh : Had H) {a b c : I}
    (ht : ∀ j, H a j * H b j * H c j = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : rowSum H a = 0) (hb : rowSum H b = 0) (hc : rowSum H c = 0)
    (m : ℚ) (hm : m = Fintype.card I) (hm0 : m ≠ 0) :
    (border (core H a b c)).det =
      (negBlock H a b c).det * -(2 + (∑ i, rowSum H i) / m) := by
  have hk : Had (negBlock H a b c) := by
    apply had_twist hh
    · intro; norm_num
    · intro j; rcases classify hh ht j with h|⟨h,_⟩ <;> norm_num [h]
  unfold border
  rw [det_fromBlocks_one₁₁]
  have e : core H a b c - (of fun (_ : I) (_ : Unit) => (1 : ℚ)) *
      (of fun (_ : Unit) (_ : I) => (-1 : ℚ)) =
      negBlock H a b c + sideA a b c * sideB H a b c := by
    ext i j
    simp [core, Matrix.mul_apply, Fin.sum_univ_two, sideA, sideB]
    ring
  rw [e, factor hk m hm hm0, det_fin_two]
  congr 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    act_zero hh ht, act_one hh ht _ hab hac hbc ha hb hc, ← hm]
  norm_num
  field_simp
  ring

private theorem sylvester (k : ℕ) : ∃ U : Matrix (Fin (2^k)) (Fin (2^k)) ℚ, Had U := by
  induction k with
  | zero =>
    refine ⟨of fun _ _ => 1, ?_, ?_⟩
    · intro i j; simp
    · intro i j
      have : i = j := by omega
      simp [this]
  | succ k ih =>
    obtain ⟨U,h⟩ := ih
    let e : Fin (2^(k+1)) ≃ Bool × Fin (2^k) :=
      Fintype.equivOfCardEq (by simp [pow_succ'])
    have hd := had_join h id Function.injective_id
    refine ⟨(join U id).submatrix e e, fun i j => hd.1 (e i) (e j), ?_⟩
    intro i j
    rw [← Fintype.card_congr e.symm]
    simpa only [Matrix.submatrix_apply, Equiv.apply_eq_iff_eq] using
      (e.sum_comp (fun t => join U id (e i) t * join U id (e j) t)).trans (hd.2 (e i) (e j))


theorem sign {H : Matrix I I ℚ} {a b c : I} (h : Normalized H a b c) :
    Sign (border (core H a b c)) :=
  border_sign (core_sign h.had h.triple h.ab h.ac h.bc)

private theorem parity {H : Matrix I I ℚ} {a b c : I} (h : Normalized H a b c) :
    Fintype.card I = Fintype.card I / 2 * 2 := by
  let X := Finset.univ.filter fun j => H a j = 1
  have ht (j : I) : H a j + 1 = if H a j = 1 then 2 else 0 := by
    have he : H a j = 1 ∨ H a j = -1 := by simpa using h.had.1 a j
    rcases he with e|e <;> norm_num [e]
  have he : (Fintype.card I : ℚ) = X.card * 2 := by
    calc
      _ = ∑ j, (H a j + 1) := by
        rw [Finset.sum_add_distrib,show ∑ j, H a j = 0 from h.zeroA]; simp
      _ = _ := by simp_rw [ht]; rw [← Finset.sum_filter]; simp [X]
  have hn : Fintype.card I = X.card * 2 := by exact_mod_cast he
  omega

private theorem formula {H : Matrix I I ℚ} {a b c : I} (h : Normalized H a b c) :
    (|(border (core H a b c)).det| : ℚ) / (Fintype.card I : ℝ)^(Fintype.card I/2) =
      2 + ((∑ i, rowSum H i : ℚ) : ℝ) / (Fintype.card I : ℝ) := by
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  have hm : (Fintype.card I : ℚ) ≠ 0 := by positivity
  have hn : Had (negBlock H a b c) := by
    apply had_twist h.had
    · intro; norm_num
    · intro j; rcases classify h.had h.triple j with e|⟨e,_⟩ <;> norm_num [e]
  have hs : 0 ≤ ∑ i, rowSum H i := Finset.sum_nonneg fun i _ => h.nonneg i
  rw [lift_det h.had h.triple h.ab h.ac h.bc h.zeroA h.zeroB h.zeroC _ rfl hm,
    abs_mul,abs_neg,had_det hn _ (parity h),abs_of_nonneg (by positivity : (0 : ℚ) ≤
      2 + (∑ i, rowSum H i) / Fintype.card I)]
  push_cast
  field_simp

private theorem norm {H : Matrix I I ℚ} (h : Had H) (T : Finset I) :
    ∑ j, (∑ i ∈ T, H i j)^2 = T.card * (Fintype.card I : ℚ) := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  simp [h.2]

private theorem upper {H : Matrix I I ℚ} {a b c : I} (h : Normalized H a b c) :
    ((∑ i, rowSum H i : ℚ) : ℝ) / Fintype.card I ≤ Real.sqrt ((Fintype.card I : ℝ)-3) := by
  let T := Finset.univ \ ({a,b,c} : Finset I)
  have e : ∑ i, rowSum H i = ∑ j, ∑ i ∈ T, H i j := by
    rw [Finset.sum_comm (s := Finset.univ) (t := T)]
    refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
    intro i hi hn
    have hm : i ∈ ({a,b,c} : Finset I) := by
      by_contra he
      exact hn (Finset.mem_sdiff.mpr ⟨hi,he⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact h.zeroA
    · exact h.zeroB
    · exact h.zeroC
  have hc : T.card + 3 = Fintype.card I := by
    have hb : ({a,b,c} : Finset I).card = 3 := by simp [h.ab,h.ac,h.bc]
    rw [← hb,← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hr := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : I => (1 : ℚ)) (fun j => ∑ i ∈ T, H i j)
  rw [norm h.had T] at hr
  simp only [one_mul,← e,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hr
  have hs : (((∑ i, rowSum H i : ℚ) : ℝ))^2 ≤
      (Fintype.card I : ℝ)*(T.card * (Fintype.card I : ℝ)) := by exact_mod_cast hr
  have ht : (T.card : ℝ) + 3 = (Fintype.card I : ℝ) := by exact_mod_cast hc
  have hp : (0 : ℝ) < Fintype.card I := by linarith [Nat.cast_nonneg (α := ℝ) T.card]
  rw [← eq_sub_iff_add_eq.mpr ht,div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact hs.trans (by ring_nf; exact le_rfl)

private theorem exampleAt (s : ℕ) (hs : 4 ≤ s) (hu : ∃ U : Matrix (Fin s) (Fin s) ℚ, Had U) :
    Attained ((2*s)^2) (2*s + 2 - 6/(2*(s : ℝ))) := by
  obtain ⟨U,hu⟩ := hu
  let a : Fin s := ⟨0, by omega⟩
  let b : Fin s := ⟨1, by omega⟩
  let c : Fin s := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  let T : Finset (Fin s × Fin s) := {(a,a), (a,b), (a,c)}
  have ht : T.card = 3 := by simp [T,hab,hac,hbc]
  let H := finalH U a b c T
  have hH : Had H := final_had hu _ _ _ _
  have ht' : ∀ j, H (mark a a) j * H (mark a b) j * H (mark a c) j = 1 :=
    triple hu hac hbc (by simp [T]) (by simp [T]) (by simp [T])
  have h1 : mark a a ≠ mark a b := by simp [mark,hab]
  have h2 : mark a a ≠ mark a c := by simp [mark,hac]
  have h3 : mark a b ≠ mark a c := by simp [mark,hbc]
  have hzero (k : Fin s) (hk : (a,k) ∈ T) : rowSum H (mark a k) = 0 := by
    simp [rowSum, H, mark, pair_sum hu hab, hk]
  have hm : Fintype.card (S (Fin s)) = (2*s)^2 := by simp [S,R]; ring
  have hnorm : Normalized H (mark a a) (mark a b) (mark a c) := by
    refine ⟨hH,h1,h2,h3,ht',hzero a (by simp [T]),hzero b (by simp [T]),
      hzero c (by simp [T]),?_⟩
    rintro ⟨d,i,u,k⟩
    rw [rowSum,pair_sum hu hab]
    split
    · split <;> positivity
    · positivity
  refine ⟨S (Fin s),inferInstance,inferInstance,H,mark a a,mark a b,mark a c,hm,
    hnorm,sign hnorm,?_⟩
  have hf := formula hnorm
  have he : ∑ i, rowSum H i = (2 * (s : ℚ))^3 - 6 * (2 * (s : ℚ)) := by
    simpa only [Fintype.card_fin] using total hu (c := c) hab ht
  rw [hm,he] at hf
  rw [hf]
  push_cast
  have hpos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  field_simp
  ring

theorem result : Claim := by
  constructor
  · rintro m r ⟨K,inst,dec,H,a,b,c,rfl,h,_,rfl⟩
    rw [formula h,add_comm]
    exact add_le_add_left (upper h) _
  · intro ε hε N
    obtain ⟨k,hk⟩ := exists_nat_gt (6/ε)
    let l := k+N+4
    let s := 2^l
    have hl : l < s := Nat.lt_two_pow_self
    have hs : 4 ≤ s := by unfold l at hl; omega
    have hm : N < (2*s)^2 := by
      have hn : N < 2*s := by unfold l at hl; omega
      exact hn.trans_le (Nat.le_self_pow (by decide) _)
    refine ⟨_,hm,_,exampleAt s hs (sylvester l),?_⟩
    have hp : (0 : ℝ) < 2*s := by exact_mod_cast (by omega : 0 < 2*s)
    have hlt : (k : ℝ) < 2*s := by
      exact_mod_cast (show k < 2*s by unfold l at hl; omega)
    have hq : (6 : ℝ)/(2*s) < ε := by
      rw [div_lt_iff₀ hp,mul_comm]
      exact (div_lt_iff₀ hε).mp (hk.trans hlt)
    push_cast
    rw [Real.sqrt_sq hp.le]
    linarith

#print axioms result

end HadamardExcess
