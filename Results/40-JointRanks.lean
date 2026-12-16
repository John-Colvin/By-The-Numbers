/-
Ranks of the joint Syracuse transition modulo 8 and 9

On the 36 odd-input states, the first four powers of the joint transition
matrix have ranks 9, 3, 2 and 1. The exceptional rows have rank 3.

---

Index (i,j) by 9*((i-1)/2)+j for odd i modulo 8 and j modulo 9.
We use the uniform-lift kernel in E. Y. Chang, Exploring Collatz Dynamics
with Human-LLM Collaboration, v7, Definition C.72 and Conjecture C.78.
https://arxiv.org/pdf/2603.11066v7

For a fixed number k of halvings, the output residues must satisfy
2^k i' = 3i+1 modulo 8 and 2^k j' = 3j+1 modulo 9. Each compatible
odd output has weight 2^(-k). For k ≥ 3 the congruences repeat after
six steps, so the tail weights are multiplied by 64/63. The resulting
entries have common denominator 252. We verify the ranks of this
explicit kernel, not a finite-sample estimate.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace JointRanks
open Matrix
set_option autoImplicit false

def oddCoord (i : ℕ) := 2 * (i / 9) + 1

def weight (x y k : ℕ) : ℕ :=
  if (2^k * oddCoord y) % 8 = (3 * oddCoord x + 1) % 8 ∧
     (2^k * (y % 9)) % 9 = (3 * (x % 9) + 1) % 9 then
    if k < 3 then 252 / 2^k else 2^(8-k)
  else 0

def entry (x y : ℕ) : ℤ :=
  weight x y 1 + weight x y 2 + weight x y 3 + weight x y 4 +
  weight x y 5 + weight x y 6 + weight x y 7 + weight x y 8

def P : Matrix (Fin 36) (Fin 36) ℚ :=
  Matrix.of fun i j => (entry i j : ℚ) / 252

def Claim : Prop :=
  P.rank = 9 ∧ (P^2).rank = 3 ∧ (P^3).rank = 2 ∧ (P^4).rank = 1 ∧
  (P.submatrix (fun i : Fin 9 => (⟨18+i.val, by omega⟩ : Fin 36)) id).rank = 3 ∧
  (∀ j, P 18 j = P 21 j) ∧ (∀ i j, (P^4) i = (P^4) j)

end JointRanks

/-! ## Proofs -/

namespace JointRanks
open Matrix
set_option autoImplicit false

private abbrev Table := ℕ → ℕ → ℤ

private def mat (m n : ℕ) (A : Table) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => A i j

private def sum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => sum n f + f n

private theorem sum_eq (f : ℕ → ℤ) (n : ℕ) :
    (sum n f : ℚ) = ∑ i : Fin n, (f i : ℚ) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sum, Int.cast_add, ih]
    rfl

private def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => every n f && f n

private theorem checked {n : ℕ} {f : ℕ → Bool} (h : every n f = true) (i : Fin n) :
    f i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases hi : i.val = n
    · rw [hi]; exact h.2
    · exact ih h.1 ⟨i, by omega⟩

private def check (m r n : ℕ) (A B C : Table) (d : ℤ) : Bool :=
  every m fun i => every n fun j =>
    decide (sum r (fun k => A i k * B k j) = d * C i j)

private theorem product {m r n : ℕ} {A B C : Table} {d : ℤ} (h : check m r n A B C d = true) :
    mat m r A * mat r n B = (d : ℚ) • mat m n C := by
  ext i j
  have e := of_decide_eq_true (checked (checked h i) j)
  have eq := congrArg (fun z : ℤ => (z : ℚ)) e
  simp only [sum_eq, Int.cast_mul] at eq
  exact eq

private def eye (i j : ℕ) : ℤ := if i = j then 1 else 0

private theorem rank_cert {m n r : ℕ} (A X Y Z : Table) (d : ℤ)
    (hr : 0 < r) (rows : Fin r → Fin m) (cols : Fin r → Fin n) (hd : d ≠ 0)
    (upper : check m r n X Y A d = true)
    (lower : check r r r (fun i j => A (rows ⟨i % r, Nat.mod_lt _ hr⟩) (cols ⟨j % r, Nat.mod_lt _ hr⟩)) Z eye d = true)
     : (mat m n A).rank = r := by
  have hd' : (d : ℚ) ∈ nonZeroDivisors ℚ := mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hd)
  apply le_antisymm
  · rw [← rank_smul_of_mem_nonZeroDivisors _ hd', ← product upper]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have e : mat r r eye = 1 := by
      ext i j
      simp [mat, eye, Matrix.one_apply, Fin.ext_iff]
    have l := product lower
    rw [e] at l
    have he : mat r r (fun i j => A (rows ⟨i % r, Nat.mod_lt _ hr⟩) (cols ⟨j % r, Nat.mod_lt _ hr⟩)) =
        (mat m n A).submatrix rows cols := by
      ext i j
      simp [mat, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    rw [he] at l
    have t := (rank_mul_le_left ((mat m n A).submatrix rows cols) (mat r r Z)).trans
      (rank_submatrix_le _ _ _)
    rw [l, rank_smul_of_mem_nonZeroDivisors _ hd', rank_one, Fintype.card_fin] at t
    exact t

private def a1 : Table := fun i j =>
  match (([0, 1, 2, 0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5, 3, 4, 5, 6, 7, 8, 6, 7, 8, 6, 7, 8, 9, 10, 11, 9, 10, 11, 9, 10, 11] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0] : List ℤ)[j]?).getD 0
  | 1 => (([0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 2 => (([0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 3 => (([0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 4 => (([0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 5 => (([0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 6 => (([0, 4, 8, 0, 16, 2, 0, 1, 32, 0, 4, 8, 0, 16, 2, 0, 1, 32, 0, 4, 8, 0, 16, 2, 0, 1, 32, 0, 4, 8, 0, 16, 2, 0, 1, 32] : List ℤ)[j]?).getD 0
  | 7 => (([0, 1, 2, 0, 4, 32, 0, 16, 8, 0, 1, 2, 0, 4, 32, 0, 16, 8, 0, 1, 2, 0, 4, 32, 0, 16, 8, 0, 1, 2, 0, 4, 32, 0, 16, 8] : List ℤ)[j]?).getD 0
  | 8 => (([0, 16, 32, 0, 1, 8, 0, 4, 2, 0, 16, 32, 0, 1, 8, 0, 4, 2, 0, 16, 32, 0, 1, 8, 0, 4, 2, 0, 16, 32, 0, 1, 8, 0, 4, 2] : List ℤ)[j]?).getD 0
  | 9 => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 10 => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126] : List ℤ)[j]?).getD 0

private def a1X : Table := fun i j =>
  match (([0, 1, 2, 0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5, 3, 4, 5, 6, 7, 8, 6, 7, 8, 6, 7, 8, 9, 10, 11, 9, 10, 11, 9, 10, 11] : List ℕ)[i]?).getD 0 with
  | 0 => (([63, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 1 => (([0, 63, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 2 => (([0, 0, 63, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 3 => (([0, 0, 0, 126, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 4 => (([0, 0, 0, 0, 126, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 5 => (([0, 0, 0, 0, 0, 126, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 6 => (([1, 4, 16, 2, 8, 32, 8, 2, 32] : List ℤ)[j]?).getD 0
  | 7 => (([16, 1, 4, 32, 2, 8, 2, 32, 8] : List ℤ)[j]?).getD 0
  | 8 => (([4, 16, 1, 8, 32, 2, 32, 8, 2] : List ℤ)[j]?).getD 0
  | 9 => (([0, 0, 0, 0, 0, 0, 0, 126, 0] : List ℤ)[j]?).getD 0
  | 10 => (([0, 0, 0, 0, 0, 0, 126, 0, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 0, 0, 0, 0, 126] : List ℤ)[j]?).getD 0

private def a1Y : Table := fun i j =>
  match (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0] : List ℤ)[j]?).getD 0
  | 1 => (([0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 2 => (([0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 3 => (([0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 4 => (([0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 5 => (([0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 6 => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 7 => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126] : List ℤ)[j]?).getD 0

private def a1Z : Table := fun i j =>
  match (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ)[i]?).getD 0 with
  | 0 => (([2, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 1 => (([0, 2, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 2 => (([0, 0, 2, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 3 => (([0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 4 => (([0, 0, 0, 0, 1, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 5 => (([0, 0, 0, 0, 0, 1, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 6 => (([0, -1, 0, 0, -1, 0, 0, -1, 4] : List ℤ)[j]?).getD 0
  | 7 => (([-1, 0, 0, -1, 0, 0, -1, 4, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, -1, 0, 0, -1, 4, 0, -1] : List ℤ)[j]?).getD 0

private theorem rank_a1 : (mat 36 36 a1).rank = 9 := by
  exact rank_cert a1 a1X a1Y a1Z 126 (by decide)
    (fun i : Fin 9 => (([0, 1, 2, 9, 10, 11, 18, 19, 20] : List (Fin 36))[i.val]?).getD 0)
    (fun i : Fin 9 => (([7, 1, 4, 5, 2, 8, 11, 14, 17] : List (Fin 36))[i.val]?).getD 0)
    (by decide) (by decide +kernel) (by decide +kernel)

private def a2 : Table := fun i j =>
  match (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 4032, 8064, 0, 252, 2016, 0, 1008, 504, 0, 4032, 8064, 0, 252, 2016, 0, 1008, 504, 0, 4032, 8064, 0, 252, 2016, 0, 1008, 504, 0, 4032, 8064, 0, 252, 2016, 0, 1008, 504] : List ℤ)[j]?).getD 0
  | 1 => (([0, 2016, 4032, 0, 8064, 1008, 0, 504, 252, 0, 2016, 4032, 0, 8064, 1008, 0, 504, 252, 0, 2016, 4032, 0, 8064, 1008, 0, 504, 252, 0, 2016, 4032, 0, 8064, 1008, 0, 504, 252] : List ℤ)[j]?).getD 0
  | 2 => (([0, 2016, 4032, 0, 2772, 1008, 0, 504, 5544, 0, 2016, 4032, 0, 2772, 1008, 0, 504, 5544, 0, 2016, 4032, 0, 2772, 1008, 0, 504, 5544, 0, 2016, 4032, 0, 2772, 1008, 0, 504, 5544] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 0, 0, 0, 0, 15876, 0, 0, 0, 0, 0, 0, 0, 0, 15876, 0, 0, 0, 0, 0, 0, 0, 0, 15876, 0, 0, 0, 0, 0, 0, 0, 0, 15876] : List ℤ)[j]?).getD 0

private def a2X : Table := fun i j =>
  match (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)[i]?).getD 0 with
  | 0 => (([4032, 252, 504] : List ℤ)[j]?).getD 0
  | 1 => (([2016, 8064, 252] : List ℤ)[j]?).getD 0
  | 2 => (([2016, 2772, 5544] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 15876] : List ℤ)[j]?).getD 0

private def a2Y : Table := fun i j =>
  match (([0, 1, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 127008, 254016, 0, 0, 63504, 0, 31752, 0, 0, 127008, 254016, 0, 0, 63504, 0, 31752, 0, 0, 127008, 254016, 0, 0, 63504, 0, 31752, 0, 0, 127008, 254016, 0, 0, 63504, 0, 31752, 0] : List ℤ)[j]?).getD 0
  | 1 => (([0, 0, 0, 0, 127008, 0, 0, 0, 0, 0, 0, 0, 0, 127008, 0, 0, 0, 0, 0, 0, 0, 0, 127008, 0, 0, 0, 0, 0, 0, 0, 0, 127008, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 0, 0, 0, 0, 127008, 0, 0, 0, 0, 0, 0, 0, 0, 127008, 0, 0, 0, 0, 0, 0, 0, 0, 127008, 0, 0, 0, 0, 0, 0, 0, 0, 127008] : List ℤ)[j]?).getD 0

private def a2Z : Table := fun i j =>
  match (([0, 1, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([33, 0, -3] : List ℤ)[j]?).getD 0
  | 1 => (([-8, 16, 0] : List ℤ)[j]?).getD 0
  | _ => (([-8, -8, 24] : List ℤ)[j]?).getD 0

private theorem rank_a2 : (mat 36 36 a2).rank = 3 := by
  exact rank_cert a2 a2X a2Y a2Z 127008 (by decide)
    (fun i : Fin 3 => (([0, 9, 18] : List (Fin 36))[i.val]?).getD 0)
    (fun i : Fin 3 => (([1, 4, 8] : List (Fin 36))[i.val]?).getD 0)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem step2 : mat 36 36 a1 * mat 36 36 a1 = mat 36 36 a2 := by
  have e : check 36 36 36 a1 a1 a2 1 = true := by decide +kernel
  simpa using product e

private def a3 : Table := fun i j =>
  match (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 508032, 1016064, 0, 698544, 254016, 0, 127008, 1397088, 0, 508032, 1016064, 0, 698544, 254016, 0, 127008, 1397088, 0, 508032, 1016064, 0, 698544, 254016, 0, 127008, 1397088, 0, 508032, 1016064, 0, 698544, 254016, 0, 127008, 1397088] : List ℤ)[j]?).getD 0
  | 1 => (([0, 762048, 1524096, 0, 381024, 381024, 0, 190512, 762048, 0, 762048, 1524096, 0, 381024, 381024, 0, 190512, 762048, 0, 762048, 1524096, 0, 381024, 381024, 0, 190512, 762048, 0, 762048, 1524096, 0, 381024, 381024, 0, 190512, 762048] : List ℤ)[j]?).getD 0
  | _ => (([0, 254016, 508032, 0, 1016064, 127008, 0, 63504, 2032128, 0, 254016, 508032, 0, 1016064, 127008, 0, 63504, 2032128, 0, 254016, 508032, 0, 1016064, 127008, 0, 63504, 2032128, 0, 254016, 508032, 0, 1016064, 127008, 0, 63504, 2032128] : List ℤ)[j]?).getD 0

private def a3X : Table := fun i j =>
  match (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([508032, 698544] : List ℤ)[j]?).getD 0
  | 1 => (([762048, 381024] : List ℤ)[j]?).getD 0
  | _ => (([254016, 1016064] : List ℤ)[j]?).getD 0

private def a3Y : Table := fun i j =>
  match (([0, 1] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 5334336, 10668672, 0, 0, 2667168, 0, 1333584, 0, 0, 5334336, 10668672, 0, 0, 2667168, 0, 1333584, 0, 0, 5334336, 10668672, 0, 0, 2667168, 0, 1333584, 0, 0, 5334336, 10668672, 0, 0, 2667168, 0, 1333584, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 5334336, 0, 0, 0, 10668672, 0, 0, 0, 0, 5334336, 0, 0, 0, 10668672, 0, 0, 0, 0, 5334336, 0, 0, 0, 10668672, 0, 0, 0, 0, 5334336, 0, 0, 0, 10668672] : List ℤ)[j]?).getD 0

private def a3Z : Table := fun i j =>
  match (([0, 1] : List ℕ)[i]?).getD 0 with
  | 0 => (([-6, 11] : List ℤ)[j]?).getD 0
  | _ => (([12, -8] : List ℤ)[j]?).getD 0

private theorem rank_a3 : (mat 36 36 a3).rank = 2 := by
  exact rank_cert a3 a3X a3Y a3Z 5334336 (by decide)
    (fun i : Fin 2 => (([0, 9] : List (Fin 36))[i.val]?).getD 0)
    (fun i : Fin 2 => (([1, 4] : List (Fin 36))[i.val]?).getD 0)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem step3 : mat 36 36 a2 * mat 36 36 a1 = mat 36 36 a3 := by
  have e : check 36 36 36 a2 a1 a3 1 = true := by decide +kernel
  simpa using product e

private def a4 : Table := fun _ j =>
  (([0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176, 0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176, 0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176, 0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176] : List ℤ)[j]?).getD 0

private def a4X : Table := fun _ j =>
  (([128024064] : List ℤ)[j]?).getD 0

private def a4Y : Table := fun _ j =>
  (([0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176, 0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176, 0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176, 0, 128024064, 256048128, 0, 176033088, 64012032, 0, 32006016, 352066176] : List ℤ)[j]?).getD 0

private def a4Z : Table := fun _ j =>
  (([1] : List ℤ)[j]?).getD 0

private theorem rank_a4 : (mat 36 36 a4).rank = 1 := by
  exact rank_cert a4 a4X a4Y a4Z 128024064 (by decide)
    (fun i : Fin 1 => (([0] : List (Fin 36))[i.val]?).getD 0)
    (fun i : Fin 1 => (([1] : List (Fin 36))[i.val]?).getD 0)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem step4 : mat 36 36 a3 * mat 36 36 a1 = mat 36 36 a4 := by
  have e : check 36 36 36 a3 a1 a4 1 = true := by decide +kernel
  simpa using product e

private def exceptional : Table := fun i j => a1 (18+i) j

private def exceptionalX : Table := fun i j =>
  match (([0, 1, 2, 0, 1, 2, 0, 1, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([4, 2, 16] : List ℤ)[j]?).getD 0
  | 1 => (([1, 32, 4] : List ℤ)[j]?).getD 0
  | _ => (([16, 8, 1] : List ℤ)[j]?).getD 0

private def exceptionalY : Table := fun i j =>
  match (([0, 1, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, 126, 252, 0, 0, 0, 0, 0, 0, 0, 126, 252, 0, 0, 0, 0, 0, 0, 0, 126, 252, 0, 0, 0, 0, 0, 0, 0, 126, 252, 0, 0, 0, 0, 0, 0] : List ℤ)[j]?).getD 0
  | 1 => (([0, 0, 0, 0, 0, 126, 0, 63, 0, 0, 0, 0, 0, 0, 126, 0, 63, 0, 0, 0, 0, 0, 0, 126, 0, 63, 0, 0, 0, 0, 0, 0, 126, 0, 63, 0] : List ℤ)[j]?).getD 0
  | _ => (([0, 0, 0, 0, 126, 0, 0, 0, 252, 0, 0, 0, 0, 126, 0, 0, 0, 252, 0, 0, 0, 0, 126, 0, 0, 0, 252, 0, 0, 0, 0, 126, 0, 0, 0, 252] : List ℤ)[j]?).getD 0

private def exceptionalZ : Table := fun i j =>
  match (([0, 1, 2] : List ℕ)[i]?).getD 0 with
  | 0 => (([0, -2, 8] : List ℤ)[j]?).getD 0
  | 1 => (([-1, 4, 0] : List ℤ)[j]?).getD 0
  | _ => (([8, 0, -2] : List ℤ)[j]?).getD 0

private theorem rank_exceptional : (mat 9 36 exceptional).rank = 3 := by
  exact rank_cert exceptional exceptionalX exceptionalY exceptionalZ 126 (by decide)
    (fun i : Fin 3 => (([0, 1, 2] : List (Fin 9))[i.val]?).getD 0)
    (fun i : Fin 3 => (([1, 5, 4] : List (Fin 36))[i.val]?).getD 0)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem scaled : (252 : ℚ) • P = mat 36 36 a1 := by
  have h : every 36 (fun i => every 36 (fun j => decide (entry i j = a1 i j))) = true := by
    decide +kernel
  ext i j
  have he : entry i j = a1 i j := of_decide_eq_true (checked (checked h i) j)
  simp [P, mat, he, mul_div_cancel₀]

private theorem powerRank (n : ℕ) :
    (P ^ n).rank = (((252 : ℚ) • P) ^ n).rank := by
  rw [smul_pow, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero n (by norm_num : (252 : ℚ) ≠ 0)))]

theorem result : Claim := by
  have h2 : ((252 : ℚ) • P)^2 = mat 36 36 a2 := by rw [scaled, pow_two, step2]
  have h3 : ((252 : ℚ) • P)^3 = mat 36 36 a3 := by rw [pow_succ, h2, scaled, step3]
  have h4 : ((252 : ℚ) • P)^4 = mat 36 36 a4 := by rw [pow_succ, h3, scaled, step4]
  refine ⟨?_, (powerRank 2).trans (h2 ▸ rank_a2), (powerRank 3).trans (h3 ▸ rank_a3),
    (powerRank 4).trans (h4 ▸ rank_a4), ?_, ?_, ?_⟩
  · rw [← pow_one P, powerRank 1, pow_one, scaled, rank_a1]
  · let r : Fin 9 → Fin 36 := fun i => ⟨18+i.val, by omega⟩
    have he : (252 : ℚ) • P.submatrix r id = mat 9 36 exceptional :=
      congrArg (fun A : Matrix (Fin 36) (Fin 36) ℚ => A.submatrix r id) scaled
    change (P.submatrix r id).rank = 3
    rw [← rank_smul_of_mem_nonZeroDivisors (P.submatrix r id)
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (252 : ℚ) ≠ 0)), he, rank_exceptional]
  · intro j
    have h : every 36 (fun k => decide (entry 18 k = entry 21 k)) = true := by decide +kernel
    exact congrArg (fun z : ℤ => (z : ℚ) / 252) (of_decide_eq_true (checked h j))
  · intro i j
    funext k
    rw [smul_pow] at h4
    apply mul_left_cancel₀ (by norm_num : (252 : ℚ)^4 ≠ 0)
    change ((252 : ℚ)^4 • P^4) i k = ((252 : ℚ)^4 • P^4) j k
    rw [h4]
    rfl

#print axioms result
end JointRanks
