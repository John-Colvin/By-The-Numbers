/-
Parity of product and quotient counts in dicyclic groups

Among subsets A of any fixed size m in a dicyclic group of order 4n, the number with |AA| > |AA⁻¹| and the number with |AA| < |AA⁻¹| are both even.

The number of ties is odd exactly when every 1 in the binary expansion of m also occurs at the same position in 4n.

---

AA and AA⁻¹ are the sets of products xy and quotients xy⁻¹ with x,y in A.
Mathlib's QuaternionGroup n uses a generator a of order 2n and an element
x satisfying x² = aⁿ and xax⁻¹ = a⁻¹.

For n = 3 and m = 4 there are 126 product-dominant subsets, as in Table 1
of Mandal and Neetu. This count is divisible by neither 4 nor 12.

S. Mandal and Neetu, Exact and asymptotic counts of MSTD, MDTS, and
balanced sets in dicyclic groups, Table 1 and Section 6.
https://arxiv.org/abs/2602.09073v1

For the previously reported negative answer to Question 6.3 see
https://www.trureturing.org/research/mandal-neetu-dicyclic-question-63-refutation/

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Dicyclic
open Finset QuaternionGroup
variable {n : ℕ}

def products (A : Finset (QuaternionGroup n)) := image₂ (· * ·) A A
def quotients (A : Finset (QuaternionGroup n)) := image₂ (fun x y => x * y⁻¹) A A

def count (n m : ℕ) [NeZero n] (s : Ordering) :=
  ((univ : Finset (QuaternionGroup n)).powersetCard m |>.filter fun A =>
    compare (products A).card (quotients A).card = s).card

def Parity : Prop := ∀ (n m : ℕ) [NeZero n],
    2 ∣ count n m .gt ∧ 2 ∣ count n m .lt ∧
    (count n m .eq % 2 = 1 ↔ ∀ j, m.testBit j = true → (4*n).testBit j = true)

def Example : Prop := count 3 4 .gt = 126

end Dicyclic

/-! ## Proofs -/

namespace Dicyclic
open Finset QuaternionGroup
variable {n : ℕ}

private def shift : QuaternionGroup n → QuaternionGroup n
  | a i => a (n + i)
  | xa i => xa (n + i)

private def flip : QuaternionGroup n → QuaternionGroup n
  | a i => a (-i)
  | xa i => xa (-i)

private theorem twice : (n : ZMod (2*n)) + n = 0 := by
  rw [← two_mul]
  norm_cast
  simp

private theorem sh : Function.Involutive (shift (n := n)) := by
  rintro (i|i) <;> simp only [shift, ← add_assoc, twice, zero_add]

private theorem fl : Function.Involutive (flip (n := n)) := by
  rintro (i|i) <;> simp only [flip, neg_neg]

private theorem ar (i : ZMod (2*n)) : (a i)⁻¹ = a (-i) := rfl
private theorem ax (i : ZMod (2*n)) : (xa i)⁻¹ = xa ((n : ZMod (2*n))+i) := rfl

private theorem sh_mul (x y : QuaternionGroup n) : shift x * shift y = x * y := by
  cases x <;> cases y <;> simp only [shift, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa]
    <;> congr 1 <;> first | ring1 | linear_combination (twice (n := n))

private theorem fl_mul (x y : QuaternionGroup n) : flip x * flip y = flip (x * y) := by
  cases x <;> cases y <;> simp only [flip, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa]
    <;> congr 1 <;> first | ring1 | linear_combination (twice (n := n))

private theorem fl_inv (x : QuaternionGroup n) : (flip x)⁻¹ = flip x⁻¹ := by
  cases x <;> simp only [flip, ar, ax]; congr 1; linear_combination (twice (n := n))

private theorem sh_inv (x : QuaternionGroup n) : (shift x)⁻¹ = shift x⁻¹ := by
  cases x <;> simp only [shift, ar, ax]; congr 1; linear_combination -(twice (n := n))

private theorem lift_inv {f : QuaternionGroup n → QuaternionGroup n} (hf : Function.Involutive f) :
    Function.Involutive (fun A : Finset (QuaternionGroup n) => A.image f) := by
  intro A
  simp [image_image, Function.comp_def, hf _]

private theorem commute (A : Finset (QuaternionGroup n)) :
    (A.image flip).image shift = (A.image shift).image flip := by
  rw [image_image, image_image]
  refine image_congr ?_
  rintro (i|i) _ <;> simp only [Function.comp_apply, shift, flip] <;> congr 1 <;>
    linear_combination (twice (n := n))

private def mate (A : Finset (QuaternionGroup n)) :=
  if A.image shift = A then A.image flip else A.image shift

private theorem invol : Function.Involutive (mate (n := n)) := by
  intro A
  unfold mate
  split
  next h =>
    rw [ite_eq_left (by rw [commute,h])]
    exact lift_inv fl A
  next h =>
    rw [ite_eq_right (fun he => h (he.symm.trans (lift_inv sh A)))]
    exact lift_inv sh A

private theorem fixed {A : Finset (QuaternionGroup n)} (h : mate A = A) :
    products A = quotients A := by
  unfold mate at h
  split at h
  next hs =>
    have hi : ∀ x ∈ A, x⁻¹ ∈ A := by
      rintro (i|i) hx
      · exact (show flip (a i) ∈ A from by rw [← h]; exact mem_image_of_mem flip hx)
      · exact (show shift (xa i) ∈ A from by rw [← hs]; exact mem_image_of_mem shift hx)
    have he : A.image Inv.inv = A := by
      ext x
      exact ⟨fun hx => by obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact hi y hy,
        fun hx => mem_image.mpr ⟨_, hi x hx, inv_inv x⟩⟩
    unfold products quotients
    calc
      _ = image₂ (· * ·) A (A.image Inv.inv) := by rw [he]
      _ = _ := image₂_image_right _ _
  next hs => contradiction

private theorem preserved (A : Finset (QuaternionGroup n)) :
    (mate A).card = A.card ∧ (products (mate A)).card = (products A).card ∧
    (quotients (mate A)).card = (quotients A).card := by
  unfold mate products quotients
  split
  · simp only [card_image_of_injective _ fl.injective, image₂_image_left, image₂_image_right,
      fl_inv, fl_mul]
    exact ⟨trivial, by rw [← image_image₂, card_image_of_injective _ fl.injective],
      by rw [← image_image₂, card_image_of_injective _ fl.injective]⟩
  · simp only [card_image_of_injective _ sh.injective, image₂_image_left, image₂_image_right,
      sh_inv, sh_mul, and_self]

theorem strict_even (n m : ℕ) [NeZero n] {s : Ordering} (hs : s ≠ .eq) :
    2 ∣ count n m s := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold count
  rw [← nsmul_one, ← Finset.sum_const]
  apply Finset.sum_involution (fun A _ => mate A)
  · intros; exact (by decide : (1 : ZMod 2) + 1 = 0)
  · intro A hA _ h
    have hh := (mem_filter.mp hA).2
    simp [fixed h,Ne.symm hs] at hh
  · intro A hA
    obtain ⟨ha,hb,hc⟩ := preserved A
    simpa only [mem_filter,mem_powersetCard, subset_univ, ha,hb,hc] using hA
  · exact fun A _ => invol A

private theorem bits (a b : ℕ) :
    a.choose b % 2 = 1 ↔ ∀ j, b.testBit j = true → a.testBit j = true := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases h : b = 0
    · subst b; simp
    have hx : a.choose b % 2 = (Nat.choose (a%2) (b%2) * (a/2).choose (b/2)) % 2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hbits : (∀ j, b.testBit j = true → a.testBit j = true) ↔
        (b % 2 = 1 → a % 2 = 1) ∧ (a/2).choose (b/2) % 2 = 1 := by
      rw [ih (b/2) (by omega)]
      constructor
      · intro hh
        exact ⟨by simpa [Nat.testBit_zero] using hh 0,
          fun i => by simpa [Nat.testBit_succ] using hh (i+1)⟩
      · rintro ⟨h₀,h₁⟩ (_|i)
        · simpa [Nat.testBit_zero] using h₀
        · simpa [Nat.testBit_succ] using h₁ i
    rw [hbits,hx]
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb|hb <;>
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha|ha <;> simp [ha,hb]

theorem parity : Parity := by
  intro n m hn
  have h₁ := strict_even n m (s := .gt) (by decide)
  have h₂ := strict_even n m (s := .lt) (by decide)
  refine ⟨h₁,h₂,?_⟩
  have ht : count n m .gt + count n m .lt + count n m .eq = (4*n).choose m := by
    unfold count
    rw [card_filter,card_filter,card_filter, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _A ∈ (univ : Finset (QuaternionGroup n)).powersetCard m, 1 := by
        apply sum_congr rfl
        intro A _
        cases compare (products A).card (quotients A).card <;> decide
      _ = _ := by simp [card_powersetCard, QuaternionGroup.card]
  rw [← bits, ← ht]
  omega

#print axioms parity
theorem at_three : Example := by unfold Example; decide +kernel
#print axioms at_three

end Dicyclic
