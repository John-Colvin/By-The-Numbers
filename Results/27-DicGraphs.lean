/-
Simultaneous product omissions in dicyclic groups

In the dicyclic group of order 4n, choose k distinct rotation labels
other than 0 and n, including d opposite pairs. Avoiding all k products
amounts to avoiding f forbidden vertices and an undirected simple graph
with (3k − 2d)n − f/2 edges and maximum degree at most 2k.
Here f ≤ 2k, with f = 0 if all chosen labels are odd.

---

For related product counts see S. Mandal and Neetu, Exact and asymptotic
counts of MSTD, MDTS, and balanced sets in dicyclic groups,
https://arxiv.org/abs/2602.09073, §§1, 6.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace GraphDegrees
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
def Bounded (B : α → Finset α) (d : ℕ) :=
  (∀ x, x ∉ B x) ∧ (∀ x y, y ∈ B x ↔ x ∈ B y) ∧ (∀ x, #(B x) ≤ d)

def valid (B : α → Finset α) (m : ℕ) := ((univ : Finset α).powersetCard m).filter
  fun A => ∀ x ∈ A, ∀ y ∈ A, y ∉ B x

def total (B : α → Finset α) := ∑ x, #(B x)
def avoid (B : α → Finset α) (F : Finset α) (m : ℕ) :=
  (valid B m).filter fun A => Disjoint A F

end GraphDegrees

namespace DicGraphs
open Finset GraphDegrees QuaternionGroup
abbrev Z (n : ℕ) := ZMod (2*n)
variable {n : ℕ} [NeZero n]

def L (n : ℕ) [NeZero n] := ((univ : Finset (Z n)).erase 0).erase n
def pairs (S : Finset (Z n)) := #(S ∩ S.image Neg.neg) / 2
def products {G : Type} [Group G] [DecidableEq G] (A : Finset G) := image₂ (· * ·) A A
def F (S : Finset (Z n)) := (univ.filter fun i : Z n => i+i ∈ S).image a
def B (S : Finset (Z n)) (x : QuaternionGroup n) :=
  univ.filter fun y => y ≠ x ∧ (x*y ∈ S.image a ∨ y*x ∈ S.image a)

def Claim : Prop := ∀ {n : ℕ} [NeZero n] (S : Finset (Z n)), S ⊆ L n → ∀ m : ℕ,
  ((univ : Finset (QuaternionGroup n)).powersetCard m).filter
    (fun A => ∀ i ∈ S, a i ∉ products A) = avoid (B S) (F S) m ∧
  Bounded (B S) (2*S.card) ∧ total (B S) + (F S).card + 4*pairs S*n = 6*S.card*n ∧
  (F S).card ≤ 2*S.card ∧ ((∀ i ∈ S, Odd i.val) → F S = ∅)
end DicGraphs

/-! ## Proofs -/

namespace DicGraphs
open Finset GraphDegrees QuaternionGroup
variable {n : ℕ} [NeZero n] {S : Finset (Z n)}

private theorem double_zero (i : Z n) : i+i=0 ↔ i=0 ∨ i=↑n := by
  have hn := NeZero.pos n
  have h := i.val_lt
  constructor
  · intro e
    have a := congrArg ZMod.val e
    rw [ZMod.val_add,ZMod.val_zero] at a
    by_cases b : i.val+i.val < 2*n
    · rw [Nat.mod_eq_of_lt b] at a
      exact Or.inl ((ZMod.val_eq_zero i).mp (by omega))
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at a
      exact Or.inr (by rw [←ZMod.natCast_zmod_val i,show i.val=n by omega])
  · rintro (rfl|rfl)
    · simp
    · rw [←two_mul];norm_cast;simp

private lemma excl (h : S ⊆ L n) : (n : Z n) ∉ S :=
  fun hi => (mem_erase.mp (h hi)).1 rfl

private lemma self (h : S ⊆ L n) (x : QuaternionGroup n) :
    x ∈ F S ↔ x*x ∈ S.image a := by
  cases x with
  | a i => simp [F]
  | xa i => simp [F,excl h]

private lemma adj (S : Finset (Z n)) (x y : QuaternionGroup n) :
    y ∈ B S x ↔ y ≠ x ∧ (x*y ∈ S.image a ∨ y*x ∈ S.image a) := by
  simp only [B,mem_filter,mem_univ,true_and]

theorem avoid_eq (h : S ⊆ L n) (m : ℕ) :
    ((univ : Finset (QuaternionGroup n)).powersetCard m).filter
      (fun A => ∀ i ∈ S, a i ∉ products A) = avoid (B S) (F S) m := by
  ext A
  simp only [avoid,valid,mem_filter,and_assoc,disjoint_left,adj,self h]
  apply and_congr_right
  intro _
  constructor
  · intro H
    have e (x) (hx : x ∈ A) (y) (hy : y ∈ A) : x*y ∉ S.image a := by
      intro hh
      obtain ⟨i,hi,he⟩ := mem_image.mp hh
      exact H i hi (mem_image₂.mpr ⟨x,hx,y,hy,he.symm⟩)
    exact ⟨fun x hx y hy hxy => hxy.2.elim (e x hx y hy) (e y hy x hx),fun x hx => e x hx x hx⟩
  · rintro ⟨H,D⟩ i hi he
    obtain ⟨x,hx,y,hy,e⟩ := mem_image₂.mp he
    have hu : x*y ∈ S.image a := mem_image.mpr ⟨i,hi,e.symm⟩
    by_cases hxy : y = x
    · subst y; exact D hx hu
    exact H x hx y hy ⟨hxy,Or.inl hu⟩

private lemma roots (y : Z n) :
    #{x : Z n | x+x=y} = if Even y.val then 2 else 0 := by
  split
  next he =>
    obtain ⟨k,hk⟩ := he
    have e : y = ↑k+↑k := by rw [←Nat.cast_add,←hk,ZMod.natCast_zmod_val]
    have eq : (univ.filter fun i : Z n => i+i=y) = {↑k,(n:Z n)+↑k} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,←sub_eq_iff_eq_add (a:=i) (c:=(n:Z n)),
        ←sub_eq_zero (a:=i) (b:=(k:Z n))]
      rw [←double_zero,sub_add_sub_comm,sub_eq_zero,e]
    rw [eq,card_pair]
    intro heq
    have h : (n:Z n) = 0 := add_right_cancel (heq.symm.trans (zero_add _).symm)
    have hn := NeZero.pos n
    have e' := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at e'; omega
  next ho =>
    rw [card_eq_zero,filter_eq_empty_iff]
    intro x _ e
    have a := congrArg ZMod.val e
    have h := x.val_lt
    rw [ZMod.val_add] at a
    rw [Nat.even_iff] at ho
    by_cases b : x.val+x.val < 2*n
    · rw [Nat.mod_eq_of_lt b] at a; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at a; omega

theorem forbidden_card (S : Finset (Z n)) : #(F S) = 2 * #{i ∈ S | Even i.val} := by
  have e : (univ.filter fun x : Z n => x+x ∈ S) =
      S.biUnion (fun y => univ.filter fun x => x+x=y) := by
    ext; simp
  rw [F,card_image_of_injective _ (fun _ _ => a.inj),e,card_biUnion,card_filter,mul_sum]
  · apply sum_congr rfl
    intro i _
    rw [roots]; split <;> simp
  · intro i _ j _ hij
    simp only [Function.onFun,disjoint_left,mem_filter]
    exact fun _ hi hj => hij (hi.2.symm.trans hj.2)

omit [NeZero n] in
private lemma neg_mem (S : Finset (Z n)) (i : Z n) : i ∈ S.image Neg.neg ↔ -i ∈ S := by
  simp [mem_image,neg_eq_iff_eq_neg]

private lemma inc (h : S ⊆ L n) (i : Z n) (hi : i ∈ S) : i ≠ -i := by
  intro e
  have hh := (double_zero i).mp (eq_neg_iff_add_eq_zero.mp e)
  exact hh.elim (mem_erase.mp (mem_erase.mp (h hi)).2).1 (mem_erase.mp (h hi)).1

theorem paired_half (h : S ⊆ L n) :
    #((S ∩ S.image Neg.neg).filter fun i => i.val < (-i).val) = pairs S ∧
    2 * pairs S = #(S ∩ S.image Neg.neg) := by
  let T := S ∩ S.image Neg.neg
  let p := fun i : Z n => i.val < (-i).val
  have e : (T.filter p).image Neg.neg = T.filter fun i => ¬p i := by
    ext i
    rw [neg_mem]
    simp only [mem_filter,p,T,mem_inter,neg_mem,neg_neg]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩;exact ⟨⟨b,a⟩,not_lt_of_ge c.le⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨b,a⟩,lt_of_le_of_ne (le_of_not_gt c) (fun eq => inc h i a (ZMod.val_injective _ eq.symm))⟩
  have b := card_filter_add_card_filter_not (s:=T) p
  rw [←e,card_image_of_injective _ neg_injective] at b
  change (T.filter p).card = T.card/2 ∧ 2*(T.card/2) = T.card
  omega

theorem pairs_card (h : S ⊆ L n) : 2 * pairs S = #(S ∩ S.image Neg.neg) := (paired_half h).2

theorem union_card (h : S ⊆ L n) : #(S ∪ S.image Neg.neg) + 2 * pairs S = 2*S.card := by
  rw [pairs_card h,card_union_add_card_inter,card_image_of_injective _ neg_injective,two_mul]


private lemma rot (S : Finset (Z n)) (x : Z n) :
    #(B S (a x)) + (if x+x ∈ S then 1 else 0) = S.card := by
  let T := S.image fun i => a (i-x)
  have eq : B S (a x) = T.erase (a x) := by
    ext y
    cases y with
    | a j => simp [adj,T,sub_eq_iff_eq_add,add_comm x j]
    | xa j => simp [adj,T]
  have et : #T = S.card := card_image_of_injective _ fun _ _ e => sub_left_inj.mp (a.inj e)
  have he : a x ∈ T ↔ x+x ∈ S := by simp [T,sub_eq_iff_eq_add]
  simp only [eq,←he]
  split
  next h => rw [card_erase_add_one h,et]
  next h => rw [erase_eq_of_notMem h,et,add_zero]

private lemma outer (h : S ⊆ L n) (x : Z n) :
    #(B S (xa x)) = #(S ∪ S.image Neg.neg) := by
  have eq : B S (xa x) = (S ∪ S.image Neg.neg).image (fun i => xa (i+x-(n:Z n))) := by
    ext y
    cases y with
    | a j => simp [adj]
    | xa j =>
      have e (i : Z n) : i+x-(n:Z n) = j ↔ i = n+j-x := by
        rw [sub_eq_iff_eq_add,←eq_sub_iff_add_eq,add_comm j]
      have en : -((n:Z n)+j-x) = (n:Z n)+x-j := by
        have ne := (eq_neg_iff_add_eq_zero.mpr ((double_zero (n:Z n)).mpr (Or.inr rfl))).symm
        rw [neg_sub,sub_add_eq_sub_sub,sub_eq_add_neg x,ne]; abel
      simp only [adj,ne_eq,xa.injEq,xa_mul_xa,mem_image,a.injEq,e,exists_eq_right,
        mem_union,neg_eq_iff_eq_neg,en]
      refine and_iff_right_of_imp ?_
      rintro hh rfl; simp [excl h] at hh
  rw [eq,card_image_of_injective]
  exact fun _ _ e => add_right_cancel (sub_left_inj.mp (xa.inj e))

private def splitG (n : ℕ) : Z n ⊕ Z n ≃ QuaternionGroup n where
  toFun := Sum.elim a xa
  invFun
    | a x => .inl x
    | xa x => .inr x
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem total_eq (h : S ⊆ L n) : total (B S) + (F S).card + 4*pairs S*n = 6*S.card*n := by
  have hr := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun (x : Z n) _ => rot S x)
  rw [sum_add_distrib,←card_filter,sum_const,card_univ,ZMod.card,smul_eq_mul] at hr
  have hu := union_card h
  rw [total,← Equiv.sum_comp (splitG n),Fintype.sum_sum_type]
  change (∑ x, #(B S (a x))) + (∑ x, #(B S (xa x))) + _ + _ = _
  simp_rw [outer h]
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,F,card_image_of_injective _ (fun _ _ => a.inj)]
  calc
    _ = ((∑ x, #(B S (a x))) + #{i : Z n | i+i ∈ S}) +
        2*n*(#(S ∪ S.image Neg.neg) + 2*pairs S) := by ring
    _ = _ := by rw [hr,hu]; ring


theorem bounded (h : S ⊆ L n) : Bounded (B S) (2*S.card) := by
  refine ⟨fun x hx => (adj S x x |>.mp hx).1 rfl,?_,?_⟩
  · intro x y
    rw [adj,adj,ne_comm,or_comm]
  · rintro (x|x)
    · have := rot S x; omega
    · rw [outer h]
      have := union_card h; omega

theorem result : Claim := by
  intro n _ S h m
  refine ⟨avoid_eq h m,bounded h,total_eq h,?_,?_⟩
  · rw [forbidden_card]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  · intro H
    rw [←card_eq_zero,forbidden_card,filter_eq_empty_iff.mpr
      (show ∀ i ∈ S, ¬Even i.val from fun i hi => (Nat.not_even_iff_odd.mpr (H i hi)))]
    simp

#print axioms result
#print axioms forbidden_card
#print axioms pairs_card

end DicGraphs
