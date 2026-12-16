/-
A change of sign at six in dicyclic groups

Fix m ≥ 2. Among m-element subsets A of a sufficiently large dicyclic group, which is more common, |AA| > |AA⁻¹| or |AA| < |AA⁻¹|?

The first wins for m ≤ 5, the second for every m ≥ 6.

---

Here AA and AA⁻¹ contain all products xy and quotients xy⁻¹ respectively,
with x,y in A. Write 4n for the group order. The bound n > 2 B suffices,
where B = 2^m m²(m²−1). For m = 6 this gives n ≥ 161281.

For each class of sets, including ties, with count S, the error in
approximating m! S / (2n)^m by the corresponding coefficient below is
at most B/n. In particular the limiting proportions at m = 6 are
21/64 for product dominance, 22/64 for quotient dominance and 21/64 for ties.

For m ≥ 32 the proportion of m-subsets with more quotients is at least
1 − 4/m − 65m²/n whenever such subsets exist. Thus it tends to one when
m grows and m²/n tends to zero. Growing gives the bound for ordered
samples with replacement, counting every repeat as a failure.

This disproves Conjecture 6.1 and proves Conjecture 6.2 of S. Mandal
and Neetu, Exact and asymptotic counts of MSTD, MDTS, and balanced sets
in dicyclic groups, Section 6.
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
namespace DicyclicSizes
open Finset QuaternionGroup

variable {n : ℕ}

def op (d : Bool) (x y : QuaternionGroup n) := if d then x * y⁻¹ else x * y

def form (A : Finset (QuaternionGroup n)) :=
  compare (image₂ (op false) A A).card (image₂ (op true) A A).card

def choices (m n : ℕ) [NeZero n] (o : Ordering) :=
  ((univ : Finset (QuaternionGroup n)).powersetCard m).filter (fun A => form A = o)

def budget (m : ℕ) := 2^m * (2 * (m*m).choose 2)

def Estimate (m n : ℕ) [NeZero n] (o : Ordering) (c : ℕ) : Prop :=
  let K := (2*n)^m
  let N := m.factorial * (choices m n o).card
  N * n ≤ (c * n + budget m) * K ∧ c * n * K ≤ N * n + budget m * K

def leading (m : ℕ) (o : Ordering) : ℕ :=
  let products := if m = 2 then 2 else m + m.choose 2
  let ties := if m = 2 then 2 else if m = 3 then 1 else 1 + m.choose 3
  match o with
  | .gt => products
  | .lt => 2^m - products - ties
  | .eq => ties

def Claim : Prop := ∀ m n : ℕ, ∀ [NeZero n], 2 ≤ m →
    (∀ o, Estimate m n o (leading m o)) ∧
    (2 * budget m < n →
      if m < 6 then (choices m n .lt).card < (choices m n .gt).card
      else (choices m n .gt).card < (choices m n .lt).card) ∧
    (2 * budget m < n → 2 * m.factorial < n → 2^m < (choices m n .gt).card)

def Growing : Prop := ∀ m n : ℕ, ∀ [NeZero n], 32 ≤ m →
    n * m * (4*n)^m ≤ n * m * (m.factorial * (choices m n .lt).card) +
      (4*n + 65*m^3) * (4*n)^m

end DicyclicSizes

/-! ## Proofs -/

namespace DicyclicSizes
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

def predicted (s : (Fin m → Bool)) :=
  compare (univ.image (sym s false)).card (univ.image (sym s true)).card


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

def tests (m : ℕ) := (univ : Finset (Bool × (Fin m × Fin m) × (Fin m × Fin m))).filter fun t =>
  toLex t.2.1 < toLex t.2.2

theorem size : (tests m).card = 2 * (m*m).choose 2 := by
  let P := (univ : Finset (Fin m ×ₗ Fin m))
  have he : (tests m).card = ((univ : Finset Bool) ×ˢ
      ((P ×ˢ P).filter (fun t => t.1 < t.2))).card := by
    refine card_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr toLex toLex)) ?_
    intro t
    simp [tests,P]
  rw [he,card_product,Finset.card_product_filter_lt]
  have hp : P.card = m*m := by
    change (univ : Finset (Lex (Fin m × Fin m))).card = _
    rw [card_univ,Fintype.card_congr ofLex]
    simp
  rw [hp]; simp

def errors (n : ℕ) [NeZero n] (s : (Fin m → Bool)) := (tests m).biUnion fun t =>
  bad n (sym s t.1 t.2.1) (sym s t.1 t.2.2)

theorem err_bound (s : (Fin m → Bool)) : (errors n s).card * n ≤ (2 * (m*m).choose 2) * Fintype.card ((Fin m → ZMod (2*n))) := by
  unfold errors
  apply le_trans (Nat.mul_le_mul_right n card_biUnion_le)
  rw [Finset.sum_mul]
  exact (sum_le_sum (fun t _ => bound s t.1 t.2.1 t.2.2)).trans (by simp [size])

theorem regular {s : (Fin m → Bool)} {x : (Fin m → ZMod (2*n))} (hx : x ∉ errors n s) (d : Bool) (p q : (Fin m × Fin m))
    (he : evalK x (sym s d p) = evalK x (sym s d q)) : sym s d p = sym s d q := by
  by_contra h
  apply hx
  by_cases h₁ : toLex p < toLex q
  · exact mem_biUnion.mpr ⟨(d,p,q),mem_filter.mpr ⟨mem_univ _, h₁⟩,
      mem_filter.mpr ⟨mem_univ _,h,he⟩⟩
  · have h₂ : toLex q < toLex p := by
      have hne : p ≠ q := fun h' => h (h' ▸ rfl)
      exact lt_of_le_of_ne (le_of_not_gt h₁) (fun hh => hne (toLex.injective hh.symm))
    exact mem_biUnion.mpr ⟨(d,q,p),mem_filter.mpr ⟨mem_univ _, h₂⟩,
      mem_filter.mpr ⟨mem_univ _,Ne.symm h,he.symm⟩⟩

def tup (s : (Fin m → Bool)) (x : (Fin m → ZMod (2*n))) (i : (Fin m)) := el (s i) (x i)
def sample (s : (Fin m → Bool)) (x : (Fin m → ZMod (2*n))) := univ.image (tup s x)
/-- Outside the collision set all entries are distinct and the formal comparison is exact. -/
theorem sampled {s : (Fin m → Bool)} {x : (Fin m → ZMod (2*n))} (hx : x ∉ errors n s) :
    (sample s x).card = m ∧ form (sample s x) = predicted s := by
  have hinj : Function.Injective (tup s x) := by
    intro i j hij
    by_contra h
    have he : sym s true (i,j) = sym s true (i,i) := by
      apply regular hx
      change el (s i) (x i) = el (s j) (x j) at hij
      rw [evalK_sym,evalK_sym,hij]
    have hc := congrFun (congrArg (fun k : (Bool × Bool × (Fin m → ℤ)) => k.2.2) he) j
    simp [sym,h] at hc
    split at hc <;> contradiction
  have hcard (d : Bool) : (image₂ (op d) (sample s x) (sample s x)).card =
      (univ.image (sym s d)).card := by
    have he : image₂ (op d) (sample s x) (sample s x) =
        (univ.image (sym s d)).image (evalK x) := by
      ext g
      simp [sample,mem_image₂,mem_image,evalK_sym,tup]
    rw [he]
    apply card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := mem_image.mp hb
    exact regular hx d p q hab
  exact ⟨by simp [sample,card_image_of_injective _ hinj],by rw [form,hcard,hcard,predicted]⟩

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

def actual (m n : ℕ) [NeZero n] (o : Ordering) :=
  univ.filter fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => sample z.1 z.2 ∈ choices m n o

theorem actual_card (o : Ordering) :
    (actual m n o).card = (choices m n o).card * m.factorial := by
  unfold actual
  rw [← sum_card_fiberwise_eq_card_filter univ (choices m n o) (fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => sample z.1 z.2)]
  calc
    _ = ∑ _ ∈ choices m n o, m.factorial := by
      refine sum_congr rfl (fun A ha => fiber A ?_)
      exact (mem_powersetCard.mp (mem_filter.mp ha).1).2
    _ = _ := by simp

def totalBad (m n : ℕ) [NeZero n] :=
  univ.filter fun z : (Fin m → Bool) × (Fin m → ZMod (2*n)) => z.2 ∈ errors n z.1

theorem total_bound : (totalBad m n).card * n ≤ budget m * Fintype.card ((Fin m → ZMod (2*n))) := by
  have h : (totalBad m n).card = ∑ s : (Fin m → Bool), (errors n s).card := by
    rw [card_eq_sum_card_fiberwise (s := totalBad m n) (t := univ) (f := Prod.fst)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun s _ => ?_)
    apply card_bij (fun z _ => z.2)
    · rintro ⟨t,x⟩ h
      simp [totalBad] at h
      exact h.2 ▸ h.1
    · rintro ⟨t,x⟩ h ⟨u,y⟩ g he
      simp [totalBad] at h g
      exact Prod.ext (h.2.trans g.2.symm) he
    · intro x hx; exact ⟨(s,x),by simp [totalBad,hx],rfl⟩
  rw [h,Finset.sum_mul]
  apply (sum_le_sum (fun s _ => err_bound (n := n) s)).trans
  simp [budget,← mul_assoc]

def reference (m n : ℕ) [NeZero n] (o : Ordering) :=
  (univ.filter fun s : Fin m → Bool => predicted s = o) ×ˢ (univ : Finset ((Fin m → ZMod (2*n))))

theorem sandwich (o : Ordering) :
    (actual m n o).card ≤ (reference m n o).card + (totalBad m n).card ∧
    (reference m n o).card ≤ (actual m n o).card + (totalBad m n).card := by
  have hh (z : (Fin m → Bool) × (Fin m → ZMod (2*n))) (hz : z ∉ totalBad m n) :
      z ∈ actual m n o ↔ z ∈ reference m n o := by
    simp [totalBad] at hz
    have h := sampled hz
    simp [actual,choices,reference,h.1,h.2]
  constructor
  · apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases h : z ∈ totalBad m n
    · exact mem_union_right _ h
    · exact mem_union_left _ ((hh z h).mp hz)
  · apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases h : z ∈ totalBad m n
    · exact mem_union_right _ h
    · exact mem_union_left _ ((hh z h).mpr hz)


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

theorem classify (hm : 4 ≤ m) (s : Fin m → Bool) :
    predicted s = if (rot s).card = 1 ∨ (rot s).card = 2 then .gt
      else if (rot s).card = 0 ∨ (rot s).card = 3 then .eq else .lt := by
  have hp := size_pred s false
  have hq := size_pred s true
  have hle : (rot s).card ≤ m := by simpa using card_le_univ (rot s)
  simp only [Bool.false_eq_true, ite_false,ite_true,add_zero, Nat.choose_two_right] at hp hq
  unfold predicted
  split
  next h =>
    apply compare_gt_iff_gt.mpr
    rcases h with h|h <;> rw [h] at hp <;> omega
  next h =>
    split
    next g =>
      apply compare_eq_iff_eq.mpr
      rcases g with h|h <;> rw [h] at hp <;> omega
    next g =>
      apply compare_lt_iff_lt.mpr
      have hu : 4 ≤ (rot s).card := by omega
      have hh := Nat.mul_le_mul_left (rot s).card (by omega : 3 ≤ (rot s).card - 1)
      omega

theorem labels (r : ℕ) :
    (univ.filter fun s : Fin m → Bool => (rot s).card = r).card = m.choose r := by
  rw [← show ((univ : Finset (Fin m)).powersetCard r).card = m.choose r by simp]
  apply card_bij (fun s _ => rot s)
  · intro s hs; simpa using hs
  · intro s _ t _ he
    funext i
    have h := Finset.ext_iff.mp he i
    simp [rot] at h
    cases ha : s i <;> cases hb : t i <;> simp_all
  · intro A h
    refine ⟨fun i => decide (i ∉ A), ?_, ?_⟩
    · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩; simpa [rot] using h
    · ext; simp [rot]


def num (m : ℕ) (o : Ordering) := (univ.filter fun s : Fin m → Bool => predicted s = o).card

theorem numbers (hm : 4 ≤ m) :
    num m .gt = m + m.choose 2 ∧ num m .eq = 1 + m.choose 3 := by
  have h₁ : (univ.filter fun s : Fin m → Bool => predicted s = .gt) =
      (univ.filter fun s : Fin m → Bool => (rot s).card = 1) ∪
      (univ.filter fun s : Fin m → Bool => (rot s).card = 2) := by
    ext s; simp only [mem_filter,mem_union,mem_univ,true_and,classify hm]; split_ifs <;> grind
  have h₂ : (univ.filter fun s : Fin m → Bool => predicted s = .eq) =
      (univ.filter fun s : Fin m → Bool => (rot s).card = 0) ∪
      (univ.filter fun s : Fin m → Bool => (rot s).card = 3) := by
    ext s; simp only [mem_filter,mem_union,mem_univ,true_and,classify hm]; split_ifs <;> grind
  unfold num
  rw [h₁,h₂,card_union_of_disjoint (by simp only [disjoint_left,mem_filter]; grind),
      card_union_of_disjoint (by simp only [disjoint_left,mem_filter]; grind),labels,labels,labels,labels]
  simp

theorem diff (hm : 6 ≤ m) : 2 * (m + m.choose 2) + (1 + m.choose 3) < 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h : 1 ≤ m.choose 3 := by simpa using Nat.choose_le_choose 3 (show 3 ≤ m by omega)
    rw [Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_one_right,pow_succ]
    norm_num
    omega

theorem counts_sum : num m .gt + num m .lt + num m .eq = 2^m := by
  unfold num
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m → Bool, 1 := by
      apply sum_congr rfl
      intro s _
      cases predicted s <;> decide
    _ = _ := by simp


theorem estimate (o : Ordering) : Estimate m n o (num m o) := by
  obtain ⟨a,b⟩ := sandwich (m := m) (n := n) o
  rw [actual_card,reference,card_product,card_univ] at a b
  have hbad := total_bound (m := m) (n := n)
  have hk : Fintype.card (Fin m → ZMod (2*n)) = (2*n)^m := by simp [ZMod.card]
  rw [hk] at a b hbad
  unfold Estimate num
  dsimp
  constructor <;> nlinarith only [Nat.mul_le_mul_right n a, Nat.mul_le_mul_right n b, hbad]

theorem gap {o p : Ordering} (hn : 2 * budget m < n) (hm : num m o < num m p) :
    (choices m n o).card < (choices m n p).card := by
  have h₁ := (estimate (m := m) (n := n) o).1
  have h₂ := (estimate (m := m) (n := n) p).2
  have h₃ := Nat.mul_le_mul_right n hm
  have h₄ : (num m o * n + budget m) + budget m < num m p * n := by
    rw [Nat.succ_mul] at h₃
    omega
  have h₅ := Nat.mul_lt_mul_of_pos_right h₄ (by have := NeZero.pos n; positivity : 0 < (2*n)^m)
  rw [add_mul] at h₅
  by_contra! hge
  have h₆ := Nat.mul_le_mul_right n (Nat.mul_le_mul_left m.factorial hge)
  omega

theorem pos (hm : 2 ≤ m) : 0 < num m .gt := by
  by_cases hu : m < 4
  · rcases (by omega : m = 2 ∨ m = 3) with rfl|rfl <;> decide +kernel
  · rw [(numbers (by omega : 4 ≤ m)).1]; omega

theorem sign (hm : 2 ≤ m) (hn : 2 * budget m < n) :
    if m < 6 then (choices m n .lt).card < (choices m n .gt).card
    else (choices m n .gt).card < (choices m n .lt).card := by
  have h := counts_sum (m := m)
  split
  next hu =>
    apply gap hn
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · rw [(numbers (by decide : 4 ≤ 4)).1, (numbers (by decide : 4 ≤ 4)).2] at h
      rw [(numbers (by decide : 4 ≤ 4)).1]
      norm_num [Nat.choose] at h ⊢; omega
    · rw [(numbers (by decide : 4 ≤ 5)).1, (numbers (by decide : 4 ≤ 5)).2] at h
      rw [(numbers (by decide : 4 ≤ 5)).1]
      norm_num [Nat.choose] at h ⊢; omega
  next hu =>
    apply gap hn
    obtain ⟨ha,hb⟩ := numbers (by omega : 4 ≤ m)
    have := diff (by omega : 6 ≤ m)
    omega

theorem leading_eq (hm : 2 ≤ m) (o : Ordering) : num m o = leading m o := by
  by_cases h : m < 4
  · rcases (by omega : m = 2 ∨ m = 3) with rfl|rfl <;> cases o <;> decide +kernel
  obtain ⟨ha,hb⟩ := numbers (by omega : 4 ≤ m)
  have ht := counts_sum (m := m)
  cases o <;> simp [leading,show m ≠ 2 by omega,show m ≠ 3 by omega] <;> omega

theorem conjecture_two (hm : 2 ≤ m) (hn : 2 * budget m < n) (hn' : 2 * m.factorial < n) :
    2^m < (choices m n .gt).card := by
  let K := (2*n)^m
  let N := m.factorial * (choices m n .gt).card
  have h₁ : num m .gt * n * K ≤ N * n + budget m * K := (estimate .gt).2
  have h₂ : n * K ≤ N * n + budget m * K :=
    (Nat.mul_le_mul_right K (Nat.le_mul_of_pos_left n (pos hm))).trans h₁
  have h₃ : 2 * m.factorial * 2^m < K := by
    have h := Nat.mul_lt_mul_of_pos_right hn' (by positivity : 0 < 2^m)
    rw [show K = 2^m * n^m by exact mul_pow _ _ _, mul_comm (2^m) (n^m)]
    exact h.trans_le (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : m ≠ 0) n))
  have h₄ := Nat.mul_lt_mul_of_pos_right hn (by have := NeZero.pos n; unfold K; positivity : 0 < K)
  by_contra! hh
  have h₅ : 2 * N < K := by
    rw [mul_assoc] at h₃
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)) h₃
  have h₆ := Nat.mul_lt_mul_of_pos_right h₅ (NeZero.pos n)
  rw [mul_assoc] at h₄
  rw [mul_assoc, mul_comm K] at h₆
  omega

theorem result : Claim := by
  intro m n hn hm
  exact ⟨fun o => by rw [← leading_eq hm]; exact estimate o, sign hm, conjecture_two hm⟩

theorem six (n : ℕ) [NeZero n] (hn : 161281 ≤ n) :
    (choices 6 n .gt).card < (choices 6 n .lt).card :=
  sign (m := 6) (by decide) (show 2 * budget 6 < n by exact lt_of_lt_of_le (by decide) hn)

#print axioms result
#print axioms six


/-! Quantitative estimate for growing subset sizes. -/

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

def tail (m : ℕ) := univ.filter (fun s : L m => 4 * (rot s).card < m)

theorem tail_bound : (tail m).card * m ≤ 4 * 2^m := by
  have hh : ∑ s : L m, (∑ i, spin s i)^2 = (m : ℤ)*2^m := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    have he (i : Fin m) : ∑ s : L m, ∑ j, spin s i * spin s j = (2:ℤ)^m := by
      rw [sum_comm]; simp_rw [orth]; simp
    simp_rw [he]
    simp
  by_cases hm : m = 0
  · simp [hm]
  have hl : ∑ _s ∈ tail m, (m : ℤ)^2 ≤ ∑ s : L m, 4 * (∑ i, spin s i)^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (tail m)) (by intros; positivity))
    · apply sum_le_sum
      intro s hs
      rw [spin_sum]
      have ht := (mem_filter.mp hs).2
      nlinarith [show 4*((rot s).card : ℤ) < m by exact_mod_cast ht]
  rw [← mul_sum,hh,sum_const,nsmul_eq_mul] at hl
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
  zify
  nlinarith

def loss (s : L m) (x : E m n) :=
  ∑ p : P m, ∑ q : P m, if x ∈ bad n (sym s true p) (sym s true q) then 1 else 0

def repeatCost (s : L m) (x : E m n) :=
  ∑ p : P m, if x ∈ bad n (sym s true p) (sym s true (p.1,p.1)) then 1 else 0

theorem loss_sum (s : L m) :
    (∑ x : E m n, loss s x) * n ≤ (m*m)^2 * Fintype.card (E m n) := by
  have hu (p q : P m) :
      (∑ x : E m n, if x ∈ bad n (sym s true p) (sym s true q) then 1 else 0) * n ≤
        Fintype.card (E m n) := by
    rw [sum_boole]; simpa using bound (n := n) s true p q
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

theorem loss_bound (s : L m) (x : E m n) :
    (univ.image (sym s true)).card ≤
      (image₂ (op true) (sample s x) (sample s x)).card + loss s x := by
  let b (p : P m) := ∑ q : P m, if x ∈ bad n (sym s true p) (sym s true q) then 1 else 0
  let H := univ.filter (fun p => b p = 0)
  let F := univ.filter (fun p => ¬ b p = 0)
  have ht : (univ.image (sym s true)) = H.image (sym s true) ∪ F.image (sym s true) := by
    rw [← image_union]; congr 1; ext; simp [H,F]; exact em _
  rw [ht]
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · have hinj : Set.InjOn (evalK x) ↑(H.image (sym s true)) := by
      intro a ha c hc he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,_,rfl⟩ := mem_image.mp hc
      by_contra hh
      have h₁ : x ∈ bad n (sym s true p) (sym s true q) := mem_filter.mpr ⟨mem_univ _,hh,he⟩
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

theorem cost (s : L m) (x : E m n) (hm : 32 ≤ m) :
    m^2 ≤ (if (s,x) ∈ actual m n .lt then m^2 else 0) +
      (if s ∈ tail m then m^2 else 0) + m^2 * repeatCost s x + 64 * loss s x := by
  by_cases h : (s,x) ∈ actual m n .lt
  · rw [ite_eq_left h]; omega
  rw [ite_eq_right h]
  by_cases ht : s ∈ tail m
  · rw [ite_eq_left ht]; omega
  rw [ite_eq_right ht]
  by_cases hr : repeatCost s x = 0
  · have hc := no_repeat s x hr
    have hq : (image₂ (op true) (sample s x) (sample s x)).card ≤
        (image₂ (op false) (sample s x) (sample s x)).card := by
      by_contra! hh
      exact h (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,compare_lt_iff_lt.mpr hh⟩⟩)
    have hp : (image₂ (op false) (sample s x) (sample s x)).card ≤
        (univ.image (sym s false)).card := by
      have he : image₂ (op false) (sample s x) (sample s x) =
          (univ.image (sym s false)).image (evalK x) := by
        ext g
        simp [sample,mem_image₂,mem_image,evalK_sym,tup]
      rw [he]; exact card_image_le
    have hv := loss_bound s x
    have ha := size_pred s false
    have hb := size_pred s true
    simp [tail] at ht
    have hle : (rot s).card ≤ m := by simpa using card_le_univ (rot s)
    simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,Nat.choose_two_right] at ha hb
    have h₁ : m^2 ≤ (4 * (rot s).card)^2 := Nat.pow_le_pow_left ht 2
    have h₂ : 7 * (rot s).card ≤ (rot s).card^2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h₃ : (rot s).card * ((rot s).card - 1) + (rot s).card = (rot s).card^2 := by
      rw [sq, Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    rw [mul_pow] at h₁
    norm_num at h₁
    have h₄ : min m 1 = 1 := by omega
    rw [h₄] at hb
    have h₅ : min (m - (rot s).card) 1 ≤ 1 := min_le_right _ _
    have h₆ : m - (rot s).card + (rot s).card = m := Nat.sub_add_cancel hle
    omega
  · have := Nat.le_mul_of_pos_right (m^2) (Nat.pos_of_ne_zero hr)
    omega

theorem grow (hm : 32 ≤ m) :
    n * m * (4*n)^m ≤ n * m * (m.factorial * (choices m n .lt).card) +
      (4*n + 65*m^3) * (4*n)^m := by
  let K := Fintype.card (E m n)
  have hh (s : L m) : K * m^2 * n ≤
      (∑ x : E m n, if (s,x) ∈ actual m n .lt then m^2 else 0) * n +
      (if s ∈ tail m then m^2 * K * n else 0) + 65 * m^4 * K := by
    have h₁ := sum_le_sum (s := univ) (fun x _ => cost (n := n) s x hm)
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at h₁
    have h₂ := Nat.mul_le_mul_right n h₁
    have h₃ := Nat.mul_le_mul_left (m^2) (repeat_sum (n := n) s)
    have h₄ := Nat.mul_le_mul_left 64 (loss_sum (n := n) s)
    unfold K
    split_ifs at * <;> nlinarith only [h₂,h₃,h₄]
  have h := sum_le_sum (s := univ) (fun s _ => hh s)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
      ← sum_mul,← Fintype.sum_prod_type',sum_const,card_univ,nsmul_eq_mul] at h
  have ha : (∑ z : L m × E m n, if z ∈ actual m n .lt then m^2 else 0) =
      (choices m n .lt).card * m.factorial * m^2 := by
    rw [← actual_card,← sum_filter]; simp
  have hb : (∑ s : L m, if s ∈ tail m then m^2*K*n else 0) = (tail m).card * (m^2*K*n) := by
    rw [← sum_filter]; simp
  rw [ha,hb] at h
  have hk : 2^m * K = (4*n)^m := by simp [K,ZMod.card,← mul_pow,← mul_assoc]
  have hl : Fintype.card (L m) = 2^m := by simp [L]
  rw [hl] at h
  rw [← hk]
  have h₅ := Nat.mul_le_mul_right (m*K*n) (tail_bound (m := m))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  nlinarith only [h,h₅]

theorem growing : Growing := by
  intro m n hn hm
  exact grow hm

#print axioms growing

end DicyclicSizes
