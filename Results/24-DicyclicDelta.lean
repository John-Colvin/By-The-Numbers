/-
The normalized product deficit in dicyclic groups

Choose an m-element subset A uniformly from the dicyclic group of order 4n.
If m grows and m²/n tends to zero, then (|AA| − |AA⁻¹|)/m² converges in probability to −1/8.

---

For each positive integer k and m ≥ 80k, the probability of an absolute
error greater than 1/(8k) is at most 36k²/m + (1 + 64k)m²/n.
The estimate counts every repeated entry in independent sampling as a failure.

For the product and quotient comparison, see S. Mandal and Neetu,
Exact and asymptotic counts of MSTD, MDTS, and balanced sets in
dicyclic groups, Section 6.
https://arxiv.org/abs/2602.09073v1

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DicyclicDelta
open Finset QuaternionGroup

variable {n : ℕ}

def op (d : Bool) (x y : QuaternionGroup n) := if d then x * y⁻¹ else x * y


def within (m k P Q : ℕ) :=
  k * (8*P + m^2) ≤ k * (8*Q) + m^2 ∧ k * (8*Q) ≤ k * (8*P + m^2) + m^2

instance (m k P Q : ℕ) : Decidable (within m k P Q) := by unfold within; infer_instance

def choices (m n k : ℕ) [NeZero n] :=
  ((univ : Finset (QuaternionGroup n)).powersetCard m).filter fun A =>
    within m k (image₂ (op false) A A).card (image₂ (op true) A A).card

def Claim : Prop := ∀ m n k : ℕ, ∀ [NeZero n], 0 < k → 80*k ≤ m →
    n * m * (4*n)^m ≤ n * m * (m.factorial * (choices m n k).card) +
      (36*k^2*n + (1 + 64*k)*m^3) * (4*n)^m

end DicyclicDelta

/-! ## Proofs -/

namespace DicyclicDelta
open Finset QuaternionGroup

variable {m : ℕ}

/-- Coset, central offset, and coefficients of a formal product or quotient. -/
def sym (s : (Fin m → Bool)) (d : Bool) (p : (Fin m × Fin m)) : (Bool × Bool × (Fin m → ℤ)) :=
  let i := p.1
  let j := p.2
  let x := s i
  let y := s j
  (x != y, (x != d) && y, fun k =>
    (if i = k then (if y then -1 else 1) else 0) +
    (if j = k then (if d && !y then -1 else 1) else 0))

variable {n : ℕ}
def el (b : Bool) (i : ZMod (2*n)) : QuaternionGroup n := if b then xa i else a i
def evalK (x : (Fin m → ZMod (2*n))) (k : (Bool × Bool × (Fin m → ℤ))) : QuaternionGroup n :=
  el k.1 ((if k.2.1 then (n : ZMod (2*n)) else 0) + ∑ i, (k.2.2 i : ZMod (2*n)) * x i)

theorem evalK_sym (s : (Fin m → Bool)) (x : (Fin m → ZMod (2*n))) (d : Bool) (i j : (Fin m)) :
    evalK x (sym s d (i,j)) = op d (el (s i) (x i)) (el (s j) (x j)) := by
  have h : (n : ZMod (2*n)) + n = 0 := by rw [← two_mul]; norm_cast; simp
  have hi (t : ZMod (2*n)) : (xa t)⁻¹ = xa ((n : ZMod (2*n)) + t) := rfl
  have hj (t : ZMod (2*n)) : (a t)⁻¹ = a (-t) := rfl
  unfold evalK sym op el
  cases d <;> cases ha : s i <;> cases hb : s j <;>
    simp [ha,hb,hi,hj,Int.cast_ite, add_mul, Finset.sum_add_distrib, ite_mul, -a_zero]
  all_goals first | ring1 | linear_combination -h

def bump (x : (Fin m → ZMod (2*n))) (i : (Fin m)) (t : ℕ) : (Fin m → ZMod (2*n)) :=
  fun j => x j + if i = j then (t : ZMod (2*n)) else 0

def lin (x : (Fin m → ZMod (2*n))) (k : (Bool × Bool × (Fin m → ℤ))) :=
  (if k.2.1 then (n : ZMod (2*n)) else 0) + ∑ i, (k.2.2 i : ZMod (2*n)) * x i

theorem lin_bump (x : (Fin m → ZMod (2*n))) (k : (Bool × Bool × (Fin m → ℤ))) (i : (Fin m)) (t : ℕ) :
    lin (bump x i t) k = lin x k + (k.2.2 i : ZMod (2*n)) * t := by
  simp [lin,bump,mul_add,mul_ite,Finset.sum_add_distrib,add_assoc]

theorem match_keys (x : (Fin m → ZMod (2*n))) (k l : (Bool × Bool × (Fin m → ℤ))) (he : evalK x k = evalK x l) :
    k.1 = l.1 ∧ lin x k = lin x l := by
  change el k.1 (lin x k) = el l.1 (lin x l) at he
  cases ha : k.1 <;> cases hb : l.1 <;> simp [ha,hb,el] at he ⊢ <;> exact he


private theorem coeff (s : (Fin m → Bool)) (d : Bool) (p : (Fin m × Fin m)) (i : (Fin m)) :
    -1 ≤ (sym s d p).2.2 i ∧ (sym s d p).2.2 i ≤ 2 ∧
    ((sym s d p).2.2 i = 2 → ∀ j, j ≠ i → (sym s d p).2.2 j = 0) := by
  simp only [sym]
  by_cases ha : p.1 = i
  · by_cases hb : p.2 = i
    · rw [ha,hb]
      cases h : s i <;> cases d <;> simp; grind
    · simp [ha,hb]; split <;> grind
  · simp [ha]; split_ifs <;> grind

private theorem extra (s : (Fin m → Bool)) (d : Bool) (p : (Fin m × Fin m)) (i : (Fin m))
    (h : (sym s d p).2.2 i = -1) : ∃ j, j ≠ i ∧ (sym s d p).2.2 j = 1 := by
  simp only [sym] at h ⊢
  by_cases ha : p.1 = i
  · by_cases hb : p.2 = i
    · rw [ha,hb] at h
      cases h' : s i <;> cases d <;> simp [h'] at h
    · refine ⟨p.2,hb,?_⟩
      simp [ha,hb,Ne.symm hb] at h ⊢
      grind
  · have hb : p.2 = i := by by_contra hh; simp [ha,hh] at h
    refine ⟨p.1,ha,?_⟩
    simp [ha,hb,Ne.symm ha] at h ⊢
    grind

variable [NeZero n]

def bad (n : ℕ) [NeZero n] (k l : (Bool × Bool × (Fin m → ℤ))) : Finset ((Fin m → ZMod (2*n))) :=
  univ.filter fun x => k ≠ l ∧ evalK x k = evalK x l

/-- Shifting one exponent in n ways gives disjoint copies of a collision event. -/
theorem bound (s : (Fin m → Bool)) (d : Bool) (p q : (Fin m × Fin m)) :
    (bad n (sym s d p) (sym s d q)).card * n ≤ Fintype.card ((Fin m → ZMod (2*n))) := by
  let k := sym s d p
  let l := sym s d q
  let B := bad n k l
  by_cases hn : B.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hkl, he⟩ := (mem_filter.mp hx).2
    obtain ⟨hab, hlin⟩ := match_keys x k l he
    have hne : ∃ i, k.2.2 i ≠ l.2.2 i := by
      by_contra! hh
      have hc := funext hh
      have hz : (n : ZMod (2*n)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (NeZero.pos n) (by have := NeZero.pos n; omega)
      apply hkl
      refine Prod.ext hab (Prod.ext ?_ hc)
      unfold lin at hlin
      rw [hc] at hlin
      have heq := add_right_cancel hlin
      cases ha : k.2.1 <;> cases hb : l.2.1 <;> simp_all only [ite_true, Bool.false_eq_true, ite_false, Ne.symm hz]
    have hsmall : ∃ i, k.2.2 i ≠ l.2.2 i ∧ (k.2.2 i - l.2.2 i).natAbs ≤ 2 := by
      obtain ⟨i,hi⟩ := hne
      have hk : -1 ≤ k.2.2 i ∧ k.2.2 i ≤ 2 ∧
          (k.2.2 i = 2 → ∀ j, j ≠ i → k.2.2 j = 0) := coeff s d p i
      have hl : -1 ≤ l.2.2 i ∧ l.2.2 i ≤ 2 ∧
          (l.2.2 i = 2 → ∀ j, j ≠ i → l.2.2 j = 0) := coeff s d q i
      by_cases h : (k.2.2 i - l.2.2 i).natAbs ≤ 2
      · exact ⟨i,hi,h⟩
      by_cases h' : k.2.2 i = 2
      · obtain ⟨j,hj,hjj⟩ := extra s d q i (show l.2.2 i = -1 by omega)
        exact ⟨j,by rw [hk.2.2 h' j hj, show l.2.2 j = 1 from hjj]; decide⟩
      · obtain ⟨j,hj,hjj⟩ := extra s d p i (show k.2.2 i = -1 by omega)
        exact ⟨j,by rw [hl.2.2 (by omega) j hj, show k.2.2 j = 1 from hjj]; decide⟩
    obtain ⟨i,hi,h₁⟩ := hsmall
    suffices (B ×ˢ (univ : Finset (Fin n))).card ≤ (univ : Finset ((Fin m → ZMod (2*n)))).card by
      simpa [B,k,l] using this
    apply card_le_card_of_injOn (fun z => bump z.1 i z.2.val) (by intros _ _; simp)
    rintro ⟨u,a⟩ hu ⟨v,b⟩ hv h
    have hu' := (match_keys u k l (mem_filter.mp (mem_product.mp hu).1).2.2).2
    have hv' := (match_keys v k l (mem_filter.mp (mem_product.mp hv).1).2.2).2
    change bump u i a.val = bump v i b.val at h
    have eq := congrArg (fun w => lin w k - lin w l) h
    simp only [lin_bump,hu',hv',add_sub_add_left_eq_sub] at eq
    have hzero : (((k.2.2 i - l.2.2 i) * ((a.val : ℤ) - b.val) : ℤ) : ZMod (2*n)) = 0 := by
      push_cast
      linear_combination eq
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    have hd' : (k.2.2 i - l.2.2 i) * ((a.val : ℤ) - b.val) = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      rw [Int.natAbs_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁) (by omega)
    have ab : a = b := Fin.ext (by
      have := (mul_eq_zero.mp hd').resolve_left (sub_ne_zero.mpr hi)
      omega)
    subst b
    exact Prod.ext (funext fun j => add_right_cancel (congrFun h j)) rfl
  · change B.card * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty,zero_mul]
    exact Nat.zero_le _

def tup (s : (Fin m → Bool)) (x : (Fin m → ZMod (2*n))) (i : (Fin m)) := el (s i) (x i)
def sample (s : (Fin m → Bool)) (x : (Fin m → ZMod (2*n))) := univ.image (tup s x)
def unpack : ((Fin m → Bool) × (Fin m → ZMod (2*n))) ≃ ((Fin m) → QuaternionGroup n) where
  toFun z := tup z.1 z.2
  invFun f := (fun i => match f i with | a _ => false | xa _ => true,
    fun i => match f i with | a t => t | xa t => t)
  left_inv := by
    rintro ⟨s,x⟩
    apply Prod.ext <;> funext i <;> simp only [tup,el] <;> cases s i <;> rfl
  right_inv := by
    intro f
    funext i
    simp only [tup,el]
    cases f i <;> rfl

/-- A subset of size m has exactly m! ordered lifts. -/
theorem fiber (A : Finset (QuaternionGroup n)) (ha : A.card = m) :
    (univ.filter fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => sample z.1 z.2 = A).card = m.factorial := by
  have ht : (univ.filter fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => sample z.1 z.2 = A).card =
      (univ.filter fun f : (Fin m) → QuaternionGroup n => univ.image f = A).card := by
    apply card_equiv unpack
    intro z
    rw [mem_filter,mem_filter, and_iff_right (mem_univ _),and_iff_right (mem_univ _)]
    exact Iff.rfl
  rw [ht]
  let e : (Fin m) ≃ A := (Fintype.equivFinOfCardEq (by simpa using ha : Fintype.card A = m)).symm
  let w (σ : Equiv.Perm (Fin m)) : (Fin m) → QuaternionGroup n := fun i => (e (σ i)).val
  have hf : (univ.filter fun f : (Fin m) → QuaternionGroup n => univ.image f = A) =
      univ.image w := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      let g : (Fin m) → A := fun i => ⟨f i, h ▸ mem_image_of_mem f (mem_univ i)⟩
      have hg : Function.Surjective g := by
        rintro ⟨y,hy⟩
        obtain ⟨i,_,hi⟩ := mem_image.mp (show y ∈ univ.image f by rw [h]; exact hy)
        exact ⟨i,Subtype.ext hi⟩
      have hp : Function.Surjective (e.symm ∘ g) := e.symm.surjective.comp hg
      exact ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp hp),by
        funext i
        simp [w,g]⟩
    · rintro ⟨σ,rfl⟩
      ext y
      simp only [mem_image, mem_univ, true_and]
      exact ⟨by rintro ⟨i,rfl⟩; exact (e (σ i)).property,
        fun hy => ⟨σ.symm (e.symm ⟨y,hy⟩),by simp [w]⟩⟩
  have hw : Function.Injective w := by
    intro a b h
    exact Equiv.ext (fun i => e.injective (Subtype.ext (congrFun h i)))
  rw [hf,card_image_of_injective _ hw,card_univ,Fintype.card_perm,Fintype.card_fin]

def actual (m n : ℕ) [NeZero n] (k : ℕ) :=
  univ.filter fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => sample z.1 z.2 ∈ choices m n k

theorem actual_card (k : ℕ) :
    (actual m n k).card = (choices m n k).card * m.factorial := by
  unfold actual
  rw [← sum_card_fiberwise_eq_card_filter univ (choices m n k) (fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => sample z.1 z.2)]
  calc
    _ = ∑ _ ∈ choices m n k, m.factorial := by
      refine sum_congr rfl (fun A ha => fiber A ?_)
      exact (mem_powersetCard.mp (mem_filter.mp ha).1).2
    _ = _ := by simp

abbrev P (m : ℕ) := Fin m × Fin m
def rot (s : Fin m → Bool) := univ.filter (fun i => s i = false)
/-- Diagonal expressions which evaluate to the same constant. -/
def rep (s : Fin m → Bool) (d : Bool) (p : P m) :=
  p.1 = p.2 ∧ (d = true ∨ s p.1 = true)
/-- One of the two orderings for distinct commuting rotations. -/
def rev (s : Fin m → Bool) (d : Bool) (p : P m) :=
  d = false ∧ s p.1 = false ∧ s p.2 = false ∧ p.1 < p.2

theorem rep_iff (s : Fin m → Bool) (d : Bool) (p : P m) :
    rep s d p ↔ (sym s d p).2.2 = 0 := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp only [rep,sym]
    cases d <;> cases h : s i <;> simp <;>
      first | (intro he; have := congrFun he i; simp at this) | (funext k; simp; split <;> simp)
  · simp only [rep,sym,h,false_and,false_iff]
    intro he
    have := congrFun he i
    simp [Ne.symm h] at this
    split at this <;> contradiction

theorem supp (s : Fin m → Bool) (d : Bool) (p : P m) (hp : ¬ rep s d p) (i : Fin m) :
    (sym s d p).2.2 i ≠ 0 ↔ p.1 = i ∨ p.2 = i := by
  unfold rep at hp
  simp only [sym]
  by_cases h : p.1 = p.2
  · rw [h] at hp ⊢
    simp at hp
    simp [hp.1,hp.2]
  · split_ifs <;> grind

theorem uniq (s : Fin m → Bool) (d : Bool) (p q : P m) (hp : ¬ rep s d p)
    (hp' : ¬ rev s d p) (hq' : ¬ rev s d q) (he : sym s d p = sym s d q) : p = q := by
  have hq : ¬ rep s d q := by rw [rep_iff, ← he, ← rep_iff]; exact hp
  have hs (i : Fin m) := (supp s d p hp i).symm.trans (by rw [he]; exact supp s d q hq i :
     (sym s d p).2.2 i ≠ 0 ↔ q.1 = i ∨ q.2 = i)
  rcases p with ⟨a,b⟩
  rcases q with ⟨i,j⟩
  have h₁ := hs a
  have h₂ := hs b
  have h₃ := hs i
  have h₄ := hs j
  simp only at h₁ h₂ h₃ h₄
  by_cases hb : a = b
  · grind
  by_cases ha : a = i
  · grind
  have hij : i = b ∧ j = a := by grind
  obtain ⟨rfl,rfl⟩ := hij
  have ht := congrArg (fun k : Bool × Bool × (Fin m → ℤ) => k.2.1) he
  have hc := congrFun (congrArg (fun k : Bool × Bool × (Fin m → ℤ) => k.2.2) he) i
  have hd := congrFun (congrArg (fun k : Bool × Bool × (Fin m → ℤ) => k.2.2) he) j
  cases d <;> cases h : s i <;> cases g : s j <;>
    simp [rev,sym,h,g,ha,Ne.symm ha] at ht hc hd hp' hq' ⊢ ; omega

theorem size_pred (s : Fin m → Bool) (d : Bool) :
    (univ.image (sym s d)).card +
    (if d then m else m - (rot s).card) +
    (if d then 0 else (rot s).card.choose 2) =
    m*m + (if d then min m 1 else min (m - (rot s).card) 1) := by
  classical
  let A := (univ : Finset (P m)).filter (rep s d)
  let B := (univ : Finset (P m)).filter (rev s d)
  let C := univ \ (A ∪ B)
  have hA : A.card = if d then m else m - (rot s).card := by
    let S := univ.filter fun i => d = true ∨ s i = true
    have he : A = S.diag := by ext p; simp [A,rep,S,and_comm]
    rw [he,diag_card]
    cases d
    · have hh := card_filter_add_card_filter_not (s := univ) (fun i => s i = false)
      simp at hh
      simp [rot,S]
      omega
    · simp [S]
  have hB : B.card = if d then 0 else (rot s).card.choose 2 := by
    cases d
    · have he : B = ((rot s) ×ˢ (rot s)).filter (fun p => p.1 < p.2) := by
        ext p; simp [B,rev,rot,and_assoc]
      rw [he,card_product_filter_lt]; rfl
    · simp [B,rev]
  have hdis : Disjoint A B := by
    simp only [disjoint_left,A,B,mem_filter,rep,rev]
    grind
  have hc : C.card + (A.card + B.card) = m*m := by
    rw [← card_union_of_disjoint hdis]
    simpa [C,P] using card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  have hinj : (C.image (sym s d)).card = C.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    simp [C,A,B] at hp hq
    exact uniq s d p q hp.1 hp.2 hq.2 he
  have hd : Disjoint (A.image (sym s d)) (C.image (sym s d)) := by
    rw [disjoint_left]
    intro _ hu hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,he⟩ := mem_image.mp hv
    have hq' : ¬ rep s d q := by simp [C,A,B] at hq; exact hq.1
    apply hq'
    rw [rep_iff,he,← rep_iff]
    exact (mem_filter.mp hp).2
  have hcov : univ.image (sym s d) = A.image (sym s d) ∪ C.image (sym s d) := by
    apply Subset.antisymm _ (union_subset (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _)))
    intro t ht
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ht
    by_cases ha : (i,j) ∈ A
    · exact mem_union_left _ (mem_image_of_mem _ ha)
    apply mem_union_right
    by_cases hb : (i,j) ∈ B
    · obtain ⟨hd,hi,hj,hl⟩ := (mem_filter.mp hb).2
      change s i = false at hi
      change s j = false at hj
      change i < j at hl
      refine mem_image.mpr ⟨(j,i),?_,?_⟩
      · simp [C,A,B,rep,rev,hd,hi,hj,hl.not_gt,hl.ne']
      · simp [sym,hd,hi,hj]
        funext k
        exact add_comm _ _
    · exact mem_image_of_mem _ (by simp [C,ha,hb])
  have hca : (A.image (sym s d)).card = min A.card 1 := by
    by_cases hn : A.Nonempty
    · obtain ⟨p,hp⟩ := hn
      have he : A.image (sym s d) = {sym s d p} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨mem_image_of_mem _ hp, ?_⟩
        intro t ht
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
        have h₁ := (mem_filter.mp hp).2
        have h₂ := (mem_filter.mp hq).2
        refine Prod.ext ?_ (Prod.ext ?_ ((rep_iff s d q).mp h₂ |>.trans ((rep_iff s d p).mp h₁).symm))
        · simp [sym,h₁.1,h₂.1]
        · unfold rep at h₁ h₂
          simp only [sym]
          grind
      rw [he,card_singleton,min_eq_right (card_pos.mpr ⟨p,hp⟩)]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  rw [hcov,card_union_of_disjoint hd,hca,hinj,← hA,← hB]
  cases d <;> simp at hA ⊢ <;> omega

abbrev L (m : ℕ) := Fin m → Bool
abbrev E (m n : ℕ) := Fin m → ZMod (2*n)

def spin (s : L m) (i : Fin m) : ℤ := if s i then -1 else 1

theorem spin_sum (s : L m) : ∑ i, spin s i = 2 * ((rot s).card : ℤ) - m := by
  have hh (i : Fin m) : spin s i = 2 * (if s i = false then (1:ℤ) else 0) - 1 := by
    cases h : s i <;> simp [spin,h]
  simp_rw [hh]
  rw [sum_sub_distrib,← mul_sum,sum_boole]
  simp [rot]

theorem orth (i j : Fin m) :
    (∑ s : L m, spin s i * spin s j) = if i = j then (2:ℤ)^m else 0 := by
  split
  next h =>
    subst j
    have h (s : L m) : spin s i * spin s i = 1 := by cases he : s i <;> simp [spin,he]
    simp [h,L]
  next h =>
    let flip (s : L m) : L m := fun k => if k = i then !(s k) else s k
    have he (s : L m) : spin (flip s) i = - spin s i := by cases hs : s i <;> simp [spin,flip,hs]
    have hj (s : L m) : spin (flip s) j = spin s j := by simp [spin,flip,Ne.symm h]
    apply sum_involution (fun s _ => flip s)
    · intro s _; rw [he,hj]; ring
    · intro s _ _ hf
      have := congrFun hf i
      simp [flip] at this
    · exact fun _ _ => mem_univ _
    · intro s _
      funext k
      simp [flip]; split <;> simp

def tail (m k : ℕ) := univ.filter (fun s : L m =>
  m < 6*k*(2*(rot s).card - m) ∨ m < 6*k*(m - 2*(rot s).card))

theorem tail_bound (k : ℕ) : (tail m k).card * m ≤ 36 * k^2 * 2^m := by
  have hh : ∑ s : L m, (∑ i, spin s i)^2 = (m : ℤ)*2^m := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    have he (i : Fin m) : ∑ s : L m, ∑ j, spin s i * spin s j = (2:ℤ)^m := by
      rw [sum_comm]; simp_rw [orth]; simp
    simp_rw [he]
    simp
  by_cases hm : m = 0
  · simp [hm]
  have hl : ∑ _s ∈ tail m k, (m : ℤ)^2 ≤ ∑ s : L m, 36 * (k:ℤ)^2 * (∑ i, spin s i)^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (tail m k)) (by intros; positivity))
    · apply sum_le_sum
      intro s hs
      rw [spin_sum]
      have ht := (mem_filter.mp hs).2
      have hl : (m:ℤ) < 6*(k:ℤ)*(2*((rot s).card:ℤ) - m) ∨
          (m:ℤ) < 6*(k:ℤ)*((m:ℤ) - 2*(rot s).card) := by
        rcases ht with ht|ht
        · left
          have h : m < 2*(rot s).card := by
            by_contra! hh; rw [Nat.sub_eq_zero_of_le hh,mul_zero] at ht; omega
          zify [h.le] at ht; exact ht
        · right
          have h : 2*(rot s).card < m := by
            by_contra! hh; rw [Nat.sub_eq_zero_of_le hh,mul_zero] at ht; omega
          zify [h.le] at ht; exact ht
      rcases hl with hl|hl <;>
        nlinarith only [pow_le_pow_left₀ (Int.natCast_nonneg _) hl.le 2]
  rw [← mul_sum,hh,sum_const,nsmul_eq_mul] at hl
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
  zify
  nlinarith

def loss (s : L m) (d : Bool) (x : E m n) :=
  ∑ p : P m, ∑ q : P m, if x ∈ bad n (sym s d p) (sym s d q) then 1 else 0

def repeatCost (s : L m) (x : E m n) :=
  ∑ p : P m, if x ∈ bad n (sym s true p) (sym s true (p.1,p.1)) then 1 else 0

theorem loss_sum (s : L m) (d : Bool) :
    (∑ x : E m n, loss s d x) * n ≤ (m*m)^2 * Fintype.card (E m n) := by
  have hu (p q : P m) :
      (∑ x : E m n, if x ∈ bad n (sym s d p) (sym s d q) then 1 else 0) * n ≤
        Fintype.card (E m n) := by
    rw [sum_boole]; simpa using bound (n := n) s d p q
  unfold loss
  rw [sum_comm,sum_mul]
  calc
    _ ≤ ∑ _p : P m, ∑ _q : P m, Fintype.card (E m n) := by
      apply sum_le_sum
      intro p _
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun q _ => hu p q
    _ = _ := by simp [P,sq,mul_assoc]

theorem repeat_sum (s : L m) :
    (∑ x : E m n, repeatCost s x) * n ≤ m*m * Fintype.card (E m n) := by
  unfold repeatCost
  rw [sum_comm,sum_mul]
  calc
    _ ≤ ∑ _p : P m, Fintype.card (E m n) := by
      apply sum_le_sum
      intro p _
      rw [sum_boole]; simpa using bound (n := n) s true p (p.1,p.1)
    _ = _ := by simp [P]

theorem no_repeat (s : L m) (x : E m n) (h : repeatCost s x = 0) :
    (sample s x).card = m := by
  have hinj : Function.Injective (tup s x) := by
    intro i j hij
    by_contra hne
    have h₀ : sym s true (i,j) ≠ sym s true (i,i) := by
      intro he
      have hc := congrFun (congrArg (fun k : Bool × Bool × (Fin m → ℤ) => k.2.2) he) j
      simp [sym,hne] at hc
      split at hc <;> contradiction
    have h₁ : x ∈ bad n (sym s true (i,j)) (sym s true (i,i)) := by
      refine mem_filter.mpr ⟨mem_univ _,h₀,?_⟩
      change el (s i) (x i) = el (s j) (x j) at hij
      rw [evalK_sym,evalK_sym,hij]
    unfold repeatCost at h
    have hc := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h (i,j) (mem_univ _)
    simp [h₁] at hc
  simp [sample,card_image_of_injective _ hinj]

theorem loss_bound (s : L m) (d : Bool) (x : E m n) :
    (univ.image (sym s d)).card ≤
      (image₂ (op d) (sample s x) (sample s x)).card + loss s d x := by
  let b (p : P m) := ∑ q : P m, if x ∈ bad n (sym s d p) (sym s d q) then 1 else 0
  let H := univ.filter (fun p => b p = 0)
  let F := univ.filter (fun p => ¬ b p = 0)
  have ht : (univ.image (sym s d)) = H.image (sym s d) ∪ F.image (sym s d) := by
    rw [← image_union]; congr 1; ext; simp [H,F]; exact em _
  rw [ht]
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · have hinj : Set.InjOn (evalK x) ↑(H.image (sym s d)) := by
      intro a ha c hc he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,_,rfl⟩ := mem_image.mp hc
      by_contra hh
      have h₁ : x ∈ bad n (sym s d p) (sym s d q) := mem_filter.mpr ⟨mem_univ _,hh,he⟩
      have hz := (mem_filter.mp hp).2
      unfold b at hz
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz q (mem_univ _)
      simp [h₁] at this
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro g hg
    obtain ⟨_,hy,rfl⟩ := mem_image.mp hg
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hy
    rw [evalK_sym]
    exact mem_image₂.mpr ⟨_,mem_image_of_mem (tup s x) (mem_univ i),_,
      mem_image_of_mem (tup s x) (mem_univ j),rfl⟩
  · apply le_trans card_image_le
    unfold F loss
    rw [card_filter]
    apply sum_le_sum
    intro p _
    change (if ¬ b p = 0 then 1 else 0) ≤ b p
    split <;> omega


omit [NeZero n] in
theorem upper (s : L m) (d : Bool) (x : E m n) :
    (image₂ (op d) (sample s x) (sample s x)).card ≤ (univ.image (sym s d)).card := by
  have he : image₂ (op d) (sample s x) (sample s x) =
      (univ.image (sym s d)).image (evalK x) := by
    ext g
    simp [sample,mem_image₂,mem_image,evalK_sym,tup]
  rw [he]; exact card_image_le

theorem formal (s : L m) :
    let p := (univ.image (sym s false)).card
    let q := (univ.image (sym s true)).card
    8*p + 4*(rot s).card^2 ≤ 8*q + 12*m + 8 ∧
    8*q ≤ 8*p + 4*(rot s).card^2 + 8 := by
  have ha := size_pred s false
  have hb := size_pred s true
  have hle : (rot s).card ≤ m := by simpa using card_le_univ (rot s)
  simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,Nat.choose_two_right] at ha hb
  have h₃ : (rot s).card * ((rot s).card - 1) + (rot s).card = (rot s).card^2 := by
    by_cases h : (rot s).card = 0
    · simp [h]
    rw [sq, Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  omega

theorem off (s : L m) (k : ℕ) (ht : s ∉ tail m k) :
    2*k*(4*(rot s).card^2) ≤ 2*k*m^2 + m^2 ∧
    2*k*m^2 ≤ 2*k*(4*(rot s).card^2) + m^2 := by
  simp only [tail,mem_filter,mem_univ,true_and,not_or,not_lt,Nat.mul_sub] at ht
  have hl : (rot s).card ≤ m := by simpa using card_le_univ (rot s)
  have h₁ := Nat.mul_le_mul_right (2*(rot s).card+m)
    (show 6*k*(2*(rot s).card) ≤ 6*k*m+m by omega)
  have h₂ := Nat.mul_le_mul_right (2*(rot s).card+m)
    (show 6*k*m ≤ 6*k*(2*(rot s).card)+m by omega)
  have h₃ := Nat.mul_le_mul_left m hl
  constructor <;> nlinarith only [h₁,h₂,h₃]

theorem cost (s : L m) (x : E m n) {k : ℕ} (hk : 0 < k) (hm : 80*k ≤ m) :
    m^2 ≤ (if (s,x) ∈ actual m n k then m^2 else 0) +
      (if s ∈ tail m k then m^2 else 0) + m^2 * repeatCost s x +
        32*k*(loss s false x + loss s true x) := by
  by_cases h : (s,x) ∈ actual m n k
  · rw [ite_eq_left h]; omega
  rw [ite_eq_right h]
  by_cases ht : s ∈ tail m k
  · rw [ite_eq_left ht]; omega
  rw [ite_eq_right ht]
  by_cases hr : repeatCost s x = 0
  · have hc := no_repeat s x hr
    by_contra! hh
    apply h
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩⟩
    have ha := Nat.mul_le_mul_left (4*k) (formal s).1
    have hb := Nat.mul_le_mul_left (4*k) (formal s).2
    have hp := Nat.mul_le_mul_left (32*k) (upper s false x)
    have hq := Nat.mul_le_mul_left (32*k) (upper s true x)
    have hu := Nat.mul_le_mul_left (32*k) (loss_bound s false x)
    have hv := Nat.mul_le_mul_left (32*k) (loss_bound s true x)
    have hl : 4*k*(12*m+8) ≤ m^2 := by
      nlinarith only [Nat.mul_le_mul_right m hm,Nat.mul_le_mul_left k (show 1 ≤ m by omega)]
    have he : 32*k*(loss s false x + loss s true x) < m^2 := by omega
    change within m k (image₂ (op false) (sample s x) (sample s x)).card
      (image₂ (op true) (sample s x) (sample s x)).card
    constructor
    · nlinarith only [ha,hp,hv,hl,he,(off s k ht).2,Nat.zero_le (k*loss s false x)]
    · nlinarith only [hb,hq,hu,hl,he,(off s k ht).1,Nat.zero_le (k*loss s true x),Nat.zero_le (k*m)]
  · have := Nat.le_mul_of_pos_right (m^2) (Nat.pos_of_ne_zero hr)
    omega

theorem result : Claim := by
  intro m n k hn hk hm
  let K := Fintype.card (E m n)
  have hh (s : L m) : K * m^2 * n ≤
      (∑ x : E m n, if (s,x) ∈ actual m n k then m^2 else 0) * n +
      (if s ∈ tail m k then m^2 * K * n else 0) + (1 + 64*k) * m^4 * K := by
    have h₁ := sum_le_sum (s := univ) (fun x _ => cost (n := n) s x hk hm)
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at h₁
    have h₂ := Nat.mul_le_mul_right n h₁
    have h₃ := Nat.mul_le_mul_left (m^2) (repeat_sum (n := n) s)
    have h₄ := Nat.mul_le_mul_left (32*k) (Nat.add_le_add (loss_sum (n := n) s false) (loss_sum (n := n) s true))
    unfold K
    split_ifs at * <;> nlinarith only [h₂,h₃,h₄]
  have h := sum_le_sum (s := univ) (fun s _ => hh s)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
      ← sum_mul,← Fintype.sum_prod_type',sum_const,card_univ,nsmul_eq_mul] at h
  have ha : (∑ z : L m × E m n, if z ∈ actual m n k then m^2 else 0) =
      (choices m n k).card * m.factorial * m^2 := by
    rw [← actual_card,← sum_filter]; simp
  have hb : (∑ s : L m, if s ∈ tail m k then m^2*K*n else 0) = (tail m k).card * (m^2*K*n) := by
    rw [← sum_filter]; simp
  rw [ha,hb] at h
  have hk : 2^m * K = (4*n)^m := by simp [K,ZMod.card,← mul_pow,← mul_assoc]
  have hl : Fintype.card (L m) = 2^m := by simp [L]
  rw [hl] at h
  rw [← hk]
  have h₅ := Nat.mul_le_mul_right (m*K*n) (tail_bound (m := m) k)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  nlinarith only [h,h₅]


#print axioms result

end DicyclicDelta
