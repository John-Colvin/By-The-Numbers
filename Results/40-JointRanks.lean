-- STATEMENT ONLY · Release 40
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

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
