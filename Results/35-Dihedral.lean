/-
More products than quotients in generalized dihedral groups

Write 2n for the group order and assume some rotation has order greater than two. For all sufficiently large n and every 2 ≤ m < √(n/1028), more m-element subsets A satisfy |AA| > |AA⁻¹| than |AA| < |AA⁻¹|.

---

Here AA and AA⁻¹ contain all products xy and quotients xy⁻¹, respectively,
with x,y in A. We use additive coordinates for the abelian rotation group K
of order n. Reflections act on K by inversion.

For m ≥ 16, the fraction with more products is at least
1 − 2048/m − 257m²/n whenever m ≤ 2n. Growing proves this for ordered
samples drawn with replacement, counting every repeat as a failure.
In particular the fraction tends to one if m grows and m²/n tends to zero.

This proves a uniform sparse case of Conjectures 1.4 and 1.7 in
R. Ascoli et al., Sum and difference sets in generalized dihedral groups.
Compare Theorem 1.8, whose range depends on the number of rotations
of order at most two.
https://arxiv.org/abs/2210.00669

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Dihedral
open Finset
variable {K : Type} [AddCommGroup K]

def mul (a b : Bool × K) : Bool × K :=
  (a.1 ^^ b.1, if a.1 then a.2 - b.2 else a.2 + b.2)

def inv (a : Bool × K) : Bool × K := (a.1, if a.1 then a.2 else -a.2)

def op (d : Bool) (a b : Bool × K) := mul a (if d then inv b else b)

variable [DecidableEq K]

def form (A : Finset (Bool × K)) :=
  compare (image₂ (op false) A A).card (image₂ (op true) A A).card

def choices (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m : ℕ) (o : Ordering) :=
  ((univ : Finset (Bool × K)).powersetCard m).filter (fun A => form A = o)

def Claim : Prop := ∀ m : ℕ, 2 ≤ m → ∃ N : ℕ,
  ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
    (∃ x : K, x ≠ -x) → N ≤ Fintype.card K → (choices K m .lt).card < (choices K m .gt).card

def Sparse : Prop := ∃ N : ℕ, ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
    (∃ a : K, a ≠ -a) → N ≤ Fintype.card K →
    ∀ m : ℕ, 2 ≤ m → 1028 * m^2 < Fintype.card K →
    (choices K m .lt).card < (choices K m .gt).card

def Growing : Prop :=
  ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K], ∀ m : ℕ,
    16 ≤ m → (∃ a : K, a ≠ -a) →
    let n := Fintype.card K
    n * m * (2*n)^m ≤ n * m * (m.factorial * (choices K m .gt).card) +
      (2048*n + 257*m^3) * (2*n)^m

def Balanced : Prop :=
  ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K], ∀ A : Finset (Bool × K),
    Fintype.card K < A.card ∨ (∀ x : K, x = -x) → form A = .eq

end Dihedral

/-! ## Proofs -/

namespace Dihedral
open Finset
variable {K : Type} [AddCommGroup K] [DecidableEq K] {m : ℕ}

abbrev P (m : ℕ) := Fin m × Fin m
abbrev L (m : ℕ) := Fin m → Bool
abbrev E (K : Type) (m : ℕ) := Fin m → K

def tup (s : L m) (x : E K m) (i : Fin m) := (s i,x i)
def sample (s : L m) (x : E K m) := univ.image (tup s x)
def tab (s : L m) (x : E K m) (d : Bool) (p : P m) := op d (tup s x p.1) (tup s x p.2)
def cell (s : L m) (x : E K m) (d : Bool) (p : P m) : Finset (Bool × K) :=
  if p.1 = p.2 then ∅ else {tab s x d p,tab s x d p.swap}

def rot (s : L m) := univ.filter fun i => s i = false
def active (s : L m) (x : E K m) (i : Fin m) := s i = false ∧ x i ≠ -x i
instance (s : L m) (x : E K m) (i : Fin m) : Decidable (active s x i) := by unfold active; infer_instance
def live (s : L m) (x : E K m) := univ.filter (active s x)
def hit (s : L m) (x : E K m) (i : Fin m) := if active s x i then 1 else 0
def bit (s : L m) (i : Fin m) := if s i = false then 1 else 0

theorem doubleton {α : Type} [DecidableEq α] (a b : α) :
    ({a,b} : Finset α).card = if a = b then 1 else 2 := by
  split
  · subst b; simp
  · next h => simp [h]

theorem cells (s : L m) (x : E K m) (i j : Fin m) :
    (cell s x true (i,j)).card + hit s x i + hit s x j + hit s x i * hit s x j +
      (if i = j then hit s x i else 0) ≤
    (cell s x false (i,j)).card + 2 * hit s x i * bit s j + 2 * hit s x j * bit s i := by
  by_cases hi : i = j
  · subst j; cases hs : s i <;> by_cases hx : x i = -x i <;>
      simp [cell,hit,active,bit,hs] <;> split_ifs <;> grind
  have h₁ : x i - x j = x j - x i ∨ (x i ≠ -x i ∨ x j ≠ -x j) := by
    by_cases ha : x i = -x i
    · by_cases hb : x j = -x j
      · left; rw [sub_eq_add_neg,sub_eq_add_neg,← ha,← hb,add_comm]
      · exact .inr (.inr hb)
    · exact .inr (.inl ha)
  have h₂ : x i + x j = x j - x i ↔ x i = -x i := by rw [add_comm,sub_eq_add_neg,add_right_inj]
  have h₃ : x i - x j = x j + x i ↔ x j = -x j := by rw [add_comm,sub_eq_add_neg,add_right_inj,eq_comm]
  have h₄ : x i + x j = x j + x i := add_comm _ _
  cases hs : s i <;> cases ht : s j <;>
    simp [cell,hit,active,bit,hs,ht,hi,tab,tup,op,mul,inv,doubleton,sub_eq_add_neg] at * <;>
    split_ifs <;> grind

theorem sum_cells (s : L m) (x : E K m) :
    (∑ p, (cell s x true p).card) + 2 * (live s x).card * m + (live s x).card^2 +
      (live s x).card ≤ (∑ p, (cell s x false p).card) + 4 * (live s x).card * (rot s).card := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => cells s x i j))
  have hl : ∑ i, hit s x i = (live s x).card := by simp [live,hit]
  have hr : ∑ i, bit s i = (rot s).card := by simp [rot,bit]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul,hl,hr] at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  nlinarith only [h]

section
variable [Fintype K]

def collision (s : L m) (x : E K m) (p q : P m) :=
  p.1 ≠ p.2 ∧ q ≠ p ∧ q ≠ p.swap ∧ tab s x false p = tab s x false q
instance (s : L m) (x : E K m) (p q : P m) : Decidable (collision s x p q) :=
  by unfold collision; infer_instance
def bad (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (s : L m) (p q : P m) :=
  univ.filter fun x : E K m => collision s x p q

theorem bound (s : L m) (p q : P m) :
    (bad K s p q).card * Fintype.card K ≤ Fintype.card (E K m) := by
  by_cases h : (bad K s p q).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨h₁,h₂,h₃,_⟩ := (mem_filter.mp hx).2
    obtain ⟨i,hi,hj,hk⟩ : ∃ i, (i = p.1 ∨ i = p.2) ∧ i ≠ q.1 ∧ i ≠ q.2 := by
      by_contra! hn
      have := hn p.1 (.inl rfl)
      have := hn p.2 (.inr rfl)
      grind [Prod.ext]
    let f (z : E K m × K) (k : Fin m) := if k = i then z.2 else z.1 k
    rw [← card_univ,← card_product]
    apply le_trans (card_image_of_injOn (f := f) (s := bad K s p q ×ˢ univ) ?_).symm.le
    · apply card_le_univ
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb he
    have ha' := (mem_filter.mp (mem_product.mp ha).1).2.2.2.2
    have hb' := (mem_filter.mp (mem_product.mp hb).1).2.2.2.2
    have ho (k : Fin m) (h : k ≠ i) : a k = b k := by simpa [f,h] using congrFun he k
    have heq : tab s a false q = tab s b false q := by
      simp [tab,tup,ho _ (Ne.symm hj),ho _ (Ne.symm hk)]
    have hv := congrArg Prod.snd (ha'.trans (heq.trans hb'.symm))
    change (tab s a false p).2 = (tab s b false p).2 at hv
    refine Prod.ext (funext fun k => ?_) (by simpa [f] using congrFun he i)
    by_cases hh : k = i
    · subst k
      rcases hi with rfl|rfl
      · cases hs : s p.1 <;> simp [tab,op,tup,mul,hs,ho p.2 h₁.symm] at hv <;> exact hv
      · cases hs : s p.1 <;> simp [tab,op,tup,mul,hs,ho p.1 h₁] at hv <;> exact hv
    · exact ho k hh
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_mul]
    apply Nat.zero_le

def loss (s : L m) (x : E K m) := ∑ p : P m, ∑ q : P m, if collision s x p q then 1 else 0

theorem loss_sum (s : L m) :
    (∑ x : E K m, loss s x) * Fintype.card K ≤ m^4 * (Fintype.card K)^m := by
  unfold loss
  rw [sum_comm,sum_mul]
  have hh (p : P m) : (∑ x : E K m, ∑ q, if collision s x p q then 1 else 0) * Fintype.card K ≤
      m^2 * (Fintype.card K)^m := by
    rw [sum_comm,sum_mul]
    apply (sum_le_sum (s := univ) (fun q _ => show
      (∑ x : E K m, if collision s x p q then 1 else 0) * Fintype.card K ≤
        Fintype.card (E K m) by simpa [bad] using bound (K := K) s p q)).trans
    simp [P,E,sq]
  apply (sum_le_sum (s := univ) (fun p _ => hh p)).trans
  simp [P]; ring_nf; exact le_rfl

end
def verts (s : L m) (x : E K m) (d : Bool) := image₂ (op d) (sample s x) (sample s x)
def diag (s : L m) (x : E K m) (d : Bool) := univ.image (fun i => tab s x d (i,i))

def missed (s : L m) (x : E K m) (p : P m) :=
  ∑ q, if collision s x p q then 1 else 0

def good (s : L m) (x : E K m) (p : P m) :=
  if missed s x p + missed s x p.swap = 0 then cell s x false p else ∅

theorem safe {s : L m} {x : E K m} {p : P m} (hp : missed s x p = 0) (q : P m) :
    ¬ collision s x p q := by
  intro h
  unfold missed at hp
  have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp q (mem_univ _)
  simp [h] at this

theorem distinct {s : L m} {x : E K m} (hx : loss s x = 0) : (sample s x).card = m := by
  have hinj : Function.Injective (tup s x) := by
    intro i j hij
    by_contra h
    have hz : missed s x (i,j) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hx (i,j) (mem_univ _)
    apply safe hz (i,i)
    exact ⟨h,by simp [h],by simp [h],by simp [tab,hij]⟩
  simp [sample,card_image_of_injective _ hinj]

omit [AddCommGroup K] in
theorem incidences (A : Finset (Bool × K)) (C : P m → Finset (Bool × K))
    (hc : ∀ p, C p ⊆ A) :
    (∑ p, (C p).card) = ∑ g ∈ A, (univ.filter fun p => g ∈ C p).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (hc p)]

theorem mem_verts (s : L m) (x : E K m) (d : Bool) (p : P m) :
    tab s x d p ∈ verts s x d :=
  mem_image₂.mpr ⟨_,mem_image_of_mem _ (mem_univ p.1),_,mem_image_of_mem _ (mem_univ p.2),rfl⟩

theorem lower (s : L m) (x : E K m) :
    (∑ p, (cell s x false p).card) + 2 * (diag s x false).card ≤
      2 * (verts s x false).card + 4 * loss s x := by
  let A := verts s x false \ diag s x false
  have mem {g : Bool × K} {p : P m} (h : g ∈ good s x p) :
      p.1 ≠ p.2 ∧ (g = tab s x false p ∨ g = tab s x false p.swap) ∧
        ∀ q, tab s x false q = g → q = p ∨ q = p.swap := by
    unfold good cell at h
    split at h
    next hz =>
      split at h
      · simp at h
      next hn =>
        simp only [mem_insert,mem_singleton] at h
        refine ⟨hn,h,fun q hq => ?_⟩
        by_contra! hh
        rcases h with h|h
        · exact safe (show missed s x p = 0 by omega) q ⟨hn,hh.1,hh.2,h.symm.trans hq.symm⟩
        · exact safe (show missed s x p.swap = 0 by omega) q ⟨Ne.symm hn,hh.2,hh.1,h.symm.trans hq.symm⟩
    · simp at h
  have sub (p : P m) : good s x p ⊆ A := by
    intro g hg
    obtain ⟨hn,he,hq⟩ := mem hg
    apply mem_sdiff.mpr
    refine ⟨by rcases he with rfl|rfl <;> exact mem_verts _ _ _ _,?_⟩
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    have := hq (i,i) hi
    grind
  have hb : (∑ p, (good s x p).card) ≤ 2 * A.card := by
    rw [incidences A _ sub,show 2 * A.card = ∑ _g ∈ A, (2 : ℕ) by simp [mul_comm]]
    apply sum_le_sum
    intro g _
    let T := univ.filter (fun p => g ∈ good s x p)
    by_cases ht : T.Nonempty
    · obtain ⟨p,hp⟩ := ht
      have hs : T ⊆ {p,p.swap} := by
        intro q hq
        have he := (mem (mem_filter.mp hq).2).2.1
        have hx' := (mem (mem_filter.mp hp).2).2.2
        simp only [mem_insert,mem_singleton]
        rcases he with he|he
        · exact hx' _ he.symm
        · rcases hx' _ he.symm with e|e
          · exact Or.inr (congrArg Prod.swap e)
          · exact Or.inl (congrArg Prod.swap e)
      exact (card_le_card hs).trans (by rw [doubleton]; split <;> decide)
    · change T.card ≤ 2
      rw [not_nonempty_iff_eq_empty.mp ht]; simp
  have hc := sum_le_sum (s := univ) (fun p _ => show (cell s x false p).card ≤
      (good s x p).card + 2 * (missed s x p + missed s x p.swap) by
    unfold good
    split
    · omega
    · unfold cell; split
      · simp
      · rw [doubleton]; split <;> omega)
  have hh : (∑ p : P m, missed s x p.swap) = loss s x :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,hh] at hc
  have hz : (∑ p, missed s x p) = loss s x := rfl
  rw [hz] at hc
  have hd : diag s x false ⊆ verts s x false := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact mem_verts _ _ _ _
  have := card_sdiff_add_card_eq_card hd
  unfold A at hb
  omega

theorem upper (s : L m) (x : E K m) :
    2 * (verts s x true).card ≤ (∑ p, (cell s x true p).card) + 2 := by
  let A := verts s x true
  have sub (p : P m) : cell s x true p ⊆ A := by
    intro g hg
    unfold cell at hg
    split at hg
    · simp at hg
    · simp only [mem_insert,mem_singleton] at hg
      rcases hg with rfl|rfl <;> exact mem_verts _ _ _ _
  rw [incidences A _ sub]
  have h : (∑ _g ∈ A, 2 : ℕ) ≤ ∑ g ∈ A,
      ((univ.filter fun p => g ∈ cell s x true p).card + if g = (false,0) then 2 else 0) := by
    apply sum_le_sum
    intro g hg
    split
    · omega
    next hn =>
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have hij : i ≠ j := by
        rintro rfl
        apply hn
        cases hs : s i <;> simp [tup,op,mul,inv,hs]
      have hd : ({(i,j),(j,i)} : Finset (P m)).card = 2 := by simp [hij]
      rw [add_zero,← hd]
      apply card_le_card
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      rcases hp with rfl|rfl <;> simp [cell,hij,hij.symm,tab]
  rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,Nat.cast_id] at h
  change 2 * A.card ≤ _
  split at h <;> omega

theorem win {s : L m} {x : E K m} (hm : 2 ≤ m) (hf : 2 * (rot s).card ≤ m + 1)
    (hu : (live s x).Nonempty) (hc : loss s x = 0) : form (sample s x) = .gt := by
  have hd : 2 ≤ (diag s x false).card := by
    obtain ⟨i,hi⟩ := hu
    obtain ⟨hs,hx⟩ := (mem_filter.mp hi).2
    obtain ⟨j,hj⟩ : ∃ j, s j = true := by
      by_contra! hn
      have he : rot s = univ := by ext; simp [rot,hn]
      rw [he,card_univ,Fintype.card_fin] at hf; omega
    have he : tab s x false (i,i) ≠ tab s x false (j,j) := by
      simp [tab,tup,mul,op,hs,hj]
      exact fun hh => hx (eq_neg_of_add_eq_zero_left hh)
    rw [show 2 = ({tab s x false (i,i),tab s x false (j,j)} : Finset (Bool × K)).card by simp [he]]
    apply card_le_card
    exact insert_subset (mem_image_of_mem _ (mem_univ i))
      (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ j)))
  have hl := card_pos.mpr hu
  have hh := Nat.mul_le_mul_left (2 * (live s x).card) hf
  change compare (verts s x false).card (verts s x true).card = .gt
  apply compare_gt_iff_gt.mpr
  nlinarith only [lower s x,upper s x,sum_cells s x,hd,hh,hc,hl]

theorem tie {s : L m} {x : E K m} (hu : ¬ (live s x).Nonempty) : form (sample s x) = .eq := by
  have he : image₂ (op true) (sample s x) (sample s x) = image₂ (op false) (sample s x) (sample s x) := by
    apply image₂_congr
    intro a _ b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have hh : inv (tup s x j) = tup s x j := by
      cases hs : s j
      · have h : x j = -x j := by
          by_contra hn; exact hu ⟨j,mem_filter.mpr ⟨mem_univ _,hs,hn⟩⟩
        simp [inv,tup,hs]; exact h.symm
      · simp [inv,tup,hs]
    simp [op,hh]
  simp [form,he]


variable [Fintype K]

def unpack : (L m × E K m) ≃ (Fin m → Bool × K) where
  toFun z := tup z.1 z.2
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv := by intro z; rfl
  right_inv := by intro f; rfl

omit [AddCommGroup K] in
/-- A subset of size m has exactly m! ordered lifts. -/
theorem fiber (A : Finset ((Bool × K))) (ha : A.card = m) :
    (univ.filter fun z : L m × E K m => sample z.1 z.2 = A).card = m.factorial := by
  have ht : (univ.filter fun z : L m × E K m => sample z.1 z.2 = A).card =
      (univ.filter fun f : (Fin m) → (Bool × K) => univ.image f = A).card := by
    apply card_equiv unpack
    intro z
    rw [mem_filter,mem_filter, and_iff_right (mem_univ _),and_iff_right (mem_univ _)]
    exact Iff.rfl
  rw [ht]
  let e : (Fin m) ≃ A := (Fintype.equivFinOfCardEq (by simpa using ha : Fintype.card A = m)).symm
  let w (σ : Equiv.Perm (Fin m)) : (Fin m) → (Bool × K) := fun i => (e (σ i)).val
  have hf : (univ.filter fun f : (Fin m) → (Bool × K) => univ.image f = A) =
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

def actual (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m : ℕ) (o : Ordering) :=
  univ.filter fun z : L m × E K m => sample z.1 z.2 ∈ choices K m o

theorem actual_card (o : Ordering) :
    (actual K m o).card = (choices K m o).card * m.factorial := by
  unfold actual
  rw [← sum_card_fiberwise_eq_card_filter univ (choices K m o) (fun z : L m × E K m => sample z.1 z.2)]
  calc
    _ = ∑ _ ∈ choices K m o, m.factorial := by
      refine sum_congr rfl (fun A ha => fiber A ?_)
      exact (mem_powersetCard.mp (mem_filter.mp ha).1).2
    _ = _ := by simp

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



def fav (m : ℕ) := univ.filter fun s : L m => 2 * (rot s).card ≤ m + 1

theorem central : 2^m + m.choose (m/2) ≤ 2 * (fav m).card := by
  let g : L m ≃ L m := ⟨fun s i => !(s i), fun s i => !(s i),
    by intro; ext; simp, by intro; ext; simp⟩
  have h (s : L m) : (rot s).card + (rot (g s)).card = m := by
    simpa [rot,g] using card_filter_add_card_filter_not (s := univ) (fun i => s i = false)
  let mid := univ.filter fun s : L m => (rot s).card = m/2
  have hl := sum_le_sum (s := (univ : Finset (L m))) (fun s _ => show
      1 + (if s ∈ mid then 1 else 0) ≤
        (if s ∈ fav m then 1 else 0) + (if g s ∈ fav m then 1 else 0) by
    have := h s
    simp only [mid,fav,mem_filter,mem_univ,true_and]; split_ifs <;> omega)
  have he : (∑ s, if g s ∈ fav m then 1 else 0) = (∑ s, if s ∈ fav m then 1 else 0) :=
    Fintype.sum_equiv g _ _ (fun _ => rfl)
  rw [sum_add_distrib,sum_add_distrib,he] at hl
  have hh : mid.card = m.choose (m/2) := labels _
  simp [hh,L] at hl
  omega

theorem middle_bound (hm : 4 ≤ m) : 3^m < m.choose (m/2) * 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    let k := n / 2
    have h : 3 * n.choose k ≤ 2 * (n+1).choose ((n+1)/2) := by
      by_cases ha : (n+1)/2 = k
      · rw [ha]
        have h₁ := Nat.choose_mul_succ_eq n k
        have h₂ := Nat.mul_le_mul_left (n.choose k) (show 3 * (n+1-k) ≤ 2 * (n+1) by omega)
        apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-k by omega)
        nlinarith only [h₁,h₂]
      · rw [show (n+1)/2 = k+1 by omega]
        have h₁ := Nat.add_one_mul_choose_eq n k
        have h₂ := Nat.mul_le_mul_left (n.choose k) (show 3 * (k+1) ≤ 2 * (n+1) by omega)
        apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
        nlinarith only [h₁,h₂]
    rw [pow_succ,pow_succ]
    dsimp [k] at h
    nlinarith only [ih,Nat.mul_le_mul_right (2^n) h]

theorem label_gap (hm : 3 ≤ m) :
    (2^m * 2^m + 3^m) < 2 * (fav m).card * 2^m := by
  by_cases hh : m = 3
  · subst m; decide +kernel
  have h := Nat.mul_le_mul_right (2^m) (central (m := m))
  rw [add_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left (middle_bound (by omega)) _) h

def dead (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m : ℕ) :=
  univ.filter fun z : L m × E K m => ¬ (live z.1 z.2).Nonempty

theorem torsion (he : ∃ a : K, a ≠ -a) :
    2 * (univ.filter fun x : K => x = -x).card ≤ Fintype.card K := by
  let J := univ.filter fun x : K => x = -x
  change 2 * J.card ≤ Fintype.card K
  exact by
    obtain ⟨a,ha⟩ := he
    let f (x : K) := x + a
    have hd : Disjoint J (J.image f) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
      have h := (mem_filter.mp hx).2
      change y + a = -(y + a) at h
      rw [neg_add,← (mem_filter.mp hyy).2] at h
      exact ha (add_left_cancel h)
    have hinj : Function.Injective f := fun _ _ h => add_right_cancel h
    have hh := card_le_univ (J ∪ J.image f)
    rw [card_union_of_disjoint hd,card_image_of_injective _ hinj] at hh
    omega

theorem dead_bound (he : ∃ a : K, a ≠ -a) :
    (dead K m).card * 2^m ≤ 3^m * (Fintype.card K)^m := by
  let D := univ.filter fun p : Bool × K => p.1 = false → p.2 = -p.2
  let J := univ.filter fun x : K => x = -x
  have hj : 2 * J.card ≤ Fintype.card K := torsion he
  have hd : D.card * 2 ≤ 3 * Fintype.card K := by
    have heq : D = {false} ×ˢ J ∪ {true} ×ˢ (univ : Finset K) := by
      ext ⟨b,x⟩; cases b <;> simp [D,J]
    rw [heq]
    have h := card_union_le ({false} ×ˢ J) ({true} ×ˢ (univ : Finset K))
    rw [card_product,card_product,card_singleton,card_singleton,card_univ] at h
    omega
  have hh : (dead K m).card ≤ D.card^m := by
    have h (z : L m × E K m) (hz : z ∈ dead K m) (i : Fin m) : tup z.1 z.2 i ∈ D := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun hi => ?_⟩
      by_contra hh
      exact (mem_filter.mp hz).2 ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hh⟩⟩
    let f (z : ↥(dead K m)) (i : Fin m) : D := ⟨_,h z z.property i⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply unpack.injective
      funext i
      exact congrArg Subtype.val (congrFun he i)
    simpa using Fintype.card_le_of_injective _ hf
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left hd _

theorem point (hm : 2 ≤ m) (z : L m × E K m) :
    (if z ∈ actual K m .lt then 1 else 0) + (if z.1 ∈ fav m then 2 else 0) ≤
      (if z ∈ actual K m .gt then 1 else 0) + 1 + (if z ∈ dead K m then 1 else 0) +
        2 * loss z.1 z.2 := by
  by_cases hf : z.1 ∈ fav m
  · by_cases hc : loss z.1 z.2 = 0
    · by_cases hu : (live z.1 z.2).Nonempty
      · have hw := win hm (mem_filter.mp hf).2 hu hc
        simp [hf,actual,choices,hw,distinct hc,hc]
      · have ht := tie hu
        simp [hf,actual,choices,ht,dead,not_nonempty_iff_eq_empty.mp hu,hc]
    · split_ifs <;> omega
  · split_ifs <;> omega

theorem many (hm : 3 ≤ m) (he : ∃ a : K, a ≠ -a)
    (hn : 2 * 2^m * m^4 * 2^m < Fintype.card K) :
    (choices K m .lt).card < (choices K m .gt).card := by
  let n := Fintype.card K
  have hp : 0 < n := Fintype.card_pos
  have h := sum_le_sum (s := univ) (fun z => fun _ => point (K := K) (by omega : 2 ≤ m) z)
  have hf : (∑ z : L m × E K m, if z.1 ∈ fav m then 2 else 0) = 2 * (fav m).card * n^m := by
    rw [Fintype.sum_prod_type]
    rw [sum_comm]
    have hsum : (∑ s : L m, if s ∈ fav m then 2 else 0) = (fav m).card * 2 := by rw [← sum_filter]; simp
    simp_rw [hsum]
    simp [E,n]; ring
  have hh : (∑ z : L m × E K m, loss z.1 z.2) * n ≤ 2^m * (m^4 * n^m) := by
    rw [Fintype.sum_prod_type,sum_mul]
    apply (sum_le_sum (s := univ) (fun s _ => loss_sum (K := K) s)).trans
    simp [L,n]
  simp only [sum_add_distrib,hf,← mul_sum,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,actual_card] at h
  have hcard : Fintype.card (L m × E K m) = 2^m * n^m := by simp [L,E,n]
  rw [hcard] at h
  by_contra! hl
  have hc := Nat.mul_le_mul_right m.factorial hl
  have h₁ := Nat.mul_le_mul_right (n^m*n) (Nat.succ_le_of_lt (label_gap hm))
  have h₂ := Nat.mul_le_mul_right n (dead_bound (m := m) he)
  have h₃ := Nat.mul_lt_mul_of_pos_right hn (pow_pos hp m)
  have h₄ := Nat.mul_le_mul_right (2^m*n) h
  have h₅ := Nat.mul_le_mul_right (2^m*n) hc
  have h₆ := Nat.mul_le_mul_right (2*2^m) hh
  unfold n at *
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]

omit [Fintype K] in
theorem table (a b : Bool × K) (d : Bool) : image₂ (op d) {a,b} {a,b} =
    {op d a a,op d a b,op d b a,op d b b} := by
  ext g
  simp
  grind

omit [Fintype K] in
theorem two_nonneg (a b : Bool × K) (h : a ≠ b) : form {a,b} ≠ .lt := by
  have hc : op false a a ≠ op false a b ∧ op false a b ≠ op false b b ∧
      op false a a ≠ op false b a := by
    obtain ⟨s,x⟩ := a
    obtain ⟨t,y⟩ := b
    cases s <;> cases t <;> simp [op,mul] at * <;> grind
  have hs (a : Bool × K) : op true a a = (false,0) := by
    obtain ⟨s,x⟩ := a
    cases s <;> simp [op,mul,inv]
  have ht : op false a a = op false b b → op false a b = op false b a →
      op true a b = op true b a := by
    obtain ⟨s,x⟩ := a
    obtain ⟨t,y⟩ := b
    cases s <;> cases t <;> simp [op,mul,inv,sub_eq_add_neg] <;> intros <;> grind
  rw [form,ne_eq,compare_lt_iff_lt,not_lt,table,table,hs,hs]
  have hq : ({(false,0),op true a b,op true b a,(false,0)} : Finset (Bool × K)).card ≤ 3 := by
    rw [insert_comm,insert_comm (false,0),insert_eq_of_mem (mem_singleton_self _)]
    exact (card_insert_le _ _).trans (by rw [doubleton]; split <;> decide)
  by_cases ha : op false a a = op false b b
  · by_cases hb : op false a b = op false b a
    · rw [ht ha hb,insert_idem,insert_comm (false,0),insert_eq_of_mem (mem_singleton_self _)]
      have h' : 2 ≤ ({op false a a,op false a b,op false b a,op false b b} : Finset (Bool × K)).card := by
        rw [show 2 = ({op false a a,op false a b} : Finset (Bool × K)).card by simp [hc.1]]
        exact card_le_card (by grind)
      exact le_trans (by rw [doubleton]; split <;> decide) h'
    · apply hq.trans
      rw [show 3 = ({op false a a,op false a b,op false b a} : Finset (Bool × K)).card by
        simp [hc.1,hc.2.2,hb]]
      exact card_le_card (by grind)
  · apply hq.trans
    rw [show 3 = ({op false a a,op false a b,op false b b} : Finset (Bool × K)).card by
      simp [hc.1,hc.2.1,ha]]
    exact card_le_card (by grind)

theorem two (he : ∃ a : K, a ≠ -a) : (choices K 2 .lt).card < (choices K 2 .gt).card := by
  have hn : choices K 2 .lt = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A h
    obtain ⟨ha,hh⟩ := mem_filter.mp h
    obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ha).2
    exact two_nonneg a b hne hh
  rw [hn,card_empty,card_pos]
  obtain ⟨a,ha⟩ := he
  refine ⟨{(false,a),(true,0)},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp⟩,?_⟩⟩
  have hh : a+a ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  rw [form,table,table]
  simp [op,mul,inv,ha,hh]
  decide

theorem result : Claim := by
  intro m hm
  refine ⟨2 * 2^m * m^4 * 2^m + 1,fun K _ _ _ he hn => ?_⟩
  by_cases h : m = 2
  · subst m; exact two he
  · exact many (by omega) he hn

#print axioms result


section Deviations
variable {α : Type} [Fintype α]

def exchange (i : Fin m) : (Fin m → α) × α ≃ (Fin m → α) × α :=
  let f := fun z : (Fin m → α) × α => (Function.update z.1 i z.2,z.1 i)
  ⟨f,f,by intro z; simp [f],by intro z; simp [f]⟩

theorem independent (w : α → ℤ) (hw : ∑ a, w a = 0) (i j : Fin m) (h : i ≠ j)
    [Nonempty α] : ∑ z : Fin m → α, w (z i) * w (z j) = 0 := by
  let f (z : (Fin m → α) × α) := w (z.1 i) * w (z.1 j)
  have hh : (∑ z, f z) = ∑ z : (Fin m → α) × α, w z.2 * w (z.1 j) :=
    Fintype.sum_equiv (exchange i) _ _ (by intro z; simp [f,exchange,h.symm])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp [f,← sum_mul,hw,← mul_sum] at hh
  exact hh

theorem variance (w : α → ℤ) (hw : ∑ a, w a = 0) (B : ℤ) (hb : ∀ a, w a ^ 2 ≤ B)
    [Nonempty α] : (∑ z : Fin m → α, (∑ i, w (z i))^2) ≤
      (m : ℤ) * ((Fintype.card α : ℤ)^m * B) := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  have hh (i : Fin m) : (∑ z : Fin m → α, ∑ j, w (z i) * w (z j)) ≤
      (Fintype.card α : ℤ)^m * B := by
    rw [sum_comm,sum_eq_single i]
    · apply (sum_le_sum (s := univ) (fun z _ => show w (z i) * w (z i) ≤ B by
        rw [← sq]; exact hb _)).trans
      simp
    · intro j _ h
      exact independent w hw _ _ h.symm
    · simp
  apply (sum_le_sum (s := univ) (fun i _ => hh i)).trans
  simp

def small (m : ℕ) (w : α → ℤ) :=
  univ.filter fun z : Fin m → α => 2 * (∑ i, w (z i)) < (m : ℤ)

theorem small_bound [Nonempty α] (hm : 0 < m) (w : α → ℤ) (hw : (Fintype.card α : ℤ) ≤ ∑ a, w a)
    (hb : ∀ a, -8 ≤ w a ∧ w a ≤ 8) :
    (small m w).card * m ≤ 1024 * (Fintype.card α)^m := by
  let N : ℤ := Fintype.card α
  let M := ∑ a, w a
  let v := fun a => N * w a - M
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hv : ∑ a, v a = 0 := by simp [v,sum_sub_distrib,← mul_sum,N,M]
  have hM : M ≤ N*8 := (sum_le_sum (s := univ) (fun a _ => (hb a).2)).trans (by simp [N])
  change N ≤ M at hw
  have hc (a : α) : v a ^ 2 ≤ (16*N)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (hb a).1 hn.le
    have h₂ := mul_le_mul_of_nonneg_left (hb a).2 hn.le
    have h₃ : 0 ≤ 16*N - v a := by unfold v; linarith
    have h₄ : 0 ≤ 16*N + v a := by unfold v; linarith
    nlinarith only [mul_nonneg h₃ h₄]
  have hh := variance (m := m) v hv _ hc
  have hl : (∑ _z ∈ small m w, ((m : ℤ)*N)^2) ≤ ∑ z : Fin m → α, 4 * (∑ i, v (z i))^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (small m w))
      (fun _ _ _ => mul_nonneg (by decide) (sq_nonneg _)))
    apply sum_le_sum
    intro z hz
    have h₁ := mul_le_mul_of_nonneg_left (mem_filter.mp hz).2.le hn.le
    have h₂ := mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg m)
    simp only [v,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    rw [show (4 : ℤ) = 2^2 by decide,← mul_pow]
    rw [← neg_sq (2 * _)]
    apply pow_le_pow_left₀ (mul_nonneg (Int.natCast_nonneg _) hn.le) _ 2
    linarith
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hp : 0 < (m : ℤ) * N^2 := mul_pos (by exact_mod_cast hm) (sq_pos_of_pos hn)
  have ht : ((small m w).card : ℤ) * m ≤ 1024 * (Fintype.card α : ℤ)^m := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hl,hh]
  exact_mod_cast ht

end Deviations

def weight (b : Bool) (p : Bool × K) : ℤ :=
  (if p.1 = false ∧ p.2 ≠ -p.2 then 4 else 0) +
    if b then (if p.1 then 8 else -8) else 0

theorem weight_mean (he : ∃ a : K, a ≠ -a) (b : Bool) :
    (Fintype.card (Bool × K) : ℤ) ≤ ∑ a : Bool × K, weight b a := by
  have hh : (∑ a : Bool × K, weight b a) = ∑ x : K, if x ≠ -x then (4:ℤ) else 0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases b <;> simp [weight]
  have hj := torsion he
  have h := card_filter_add_card_filter_not (s := univ) (fun x : K => x = -x)
  rw [card_univ] at h
  rw [hh]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool]
  simp only [ne_eq]
  omega

theorem tail (hm : 0 < m) (he : ∃ a : K, a ≠ -a) (b : Bool) :
    (small m (weight (K := K) b)).card * m ≤ 1024 * (2 * Fintype.card K)^m := by
  rw [← Fintype.card_bool,← Fintype.card_prod]
  apply small_bound hm _ (weight_mean he b)
  rintro ⟨s,x⟩
  cases b <;> cases s <;> simp [weight] <;> split_ifs <;> decide

omit [Fintype K] in
theorem weight_sum (s : L m) (x : E K m) (b : Bool) :
    (∑ i, weight b (tup s x i)) =
      4 * ((live s x).card : ℤ) + (if b then 8*(m : ℤ) - 16*(rot s).card else 0) := by
  have hh (i : Fin m) : weight b (tup s x i) =
      4 * (hit s x i : ℤ) + if b then 8 - 16 * (bit s i : ℤ) else 0 := by
    cases b <;> cases hs : s i <;> simp [weight,hit,active,bit,tup,hs]
  have hl : ∑ i, hit s x i = (live s x).card := by simp [live,hit]
  have hr : ∑ i, bit s i = (rot s).card := by simp [rot,bit]
  cases b <;> simp [hh,sum_add_distrib,← mul_sum,← Nat.cast_sum,hl,hr,sum_sub_distrib]
  exact mul_comm _ _

def repeats (s : L m) (x : E K m) :=
  ∑ p : P m, if collision s x p (p.1,p.1) then 1 else 0

theorem repeat_sum (s : L m) :
    (∑ x : E K m, repeats s x) * Fintype.card K ≤ m^2 * (Fintype.card K)^m := by
  unfold repeats
  rw [sum_comm,sum_mul]
  apply (sum_le_sum (s := univ) (fun p : P m => fun _ => show
      (∑ x : E K m, if collision s x p (p.1,p.1) then 1 else 0) * Fintype.card K ≤
        Fintype.card (E K m) by simpa [bad] using bound (K := K) s p (p.1,p.1))).trans
  simp [sq,P]

omit [Fintype K] in
theorem distinct' {s : L m} {x : E K m} (hx : repeats s x = 0) : (sample s x).card = m := by
  have hinj : Function.Injective (tup s x) := by
    intro i j hij
    by_contra h
    have hh : collision s x (i,j) (i,i) := ⟨h,by simp [h],by simp [h],by simp [tab,hij]⟩
    unfold repeats at hx
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hx (i,j) (mem_univ _)
    simp [hh] at this
  simp [sample,card_image_of_injective _ hinj]

theorem cost (hm : 16 ≤ m) (z : L m × E K m) :
    m^2 ≤ (if z ∈ actual K m .gt then m^2 else 0) +
      (if unpack z ∈ small m (weight false) then m^2 else 0) +
      (if unpack z ∈ small m (weight true) then m^2 else 0) +
      m^2 * repeats z.1 z.2 + 256 * loss z.1 z.2 := by
  by_cases ha : z ∈ actual K m .gt
  · rw [ite_eq_left ha]; omega
  by_cases hb : unpack z ∈ small m (weight false)
  · rw [ite_eq_left hb]; omega
  by_cases hc : unpack z ∈ small m (weight true)
  · rw [ite_eq_left hc]; omega
  rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right hc]
  by_cases hd : repeats z.1 z.2 = 0
  · have hq : (verts z.1 z.2 false).card ≤ (verts z.1 z.2 true).card := by
      by_contra! hh
      exact ha (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,distinct' hd⟩,compare_gt_iff_gt.mpr hh⟩⟩)
    simp [small,unpack,weight_sum] at hb hc
    have hu : 2 ≤ (live z.1 z.2).card := by omega
    have h₁ := Nat.mul_le_mul_right m (show m ≤ 8 * (live z.1 z.2).card by omega)
    have h₂ := Nat.mul_le_mul_left (8*(live z.1 z.2).card) (show
        m + 32*(rot z.1).card ≤ 8*(live z.1 z.2).card + 16*m by omega)
    nlinarith only [lower z.1 z.2,upper z.1 z.2,sum_cells z.1 z.2,hq,h₁,h₂,hu,
      Nat.zero_le (diag z.1 z.2 false).card,Nat.zero_le (m^2 * repeats z.1 z.2)]
  · have := Nat.le_mul_of_pos_right (m^2) (Nat.pos_of_ne_zero hd)
    omega

theorem growing_bound (hm : 16 ≤ m) (he : ∃ a : K, a ≠ -a) :
    let n := Fintype.card K
    n * m * (2*n)^m ≤ n * m * (m.factorial * (choices K m .gt).card) +
      (2048*n + 257*m^3) * (2*n)^m := by
  let n := Fintype.card K
  have h := sum_le_sum (s := univ) (fun z _ => cost (K := K) hm z)
  have hcard : Fintype.card (L m × E K m) = (2*n)^m := by simp [L,E,n,mul_pow]
  have h₀ : (∑ z : L m × E K m, if z ∈ actual K m .gt then m^2 else 0) =
      (choices K m .gt).card * m.factorial * m^2 := by
    rw [← sum_filter,← actual_card]; simp
  have ht (b : Bool) : (∑ z : L m × E K m, if unpack z ∈ small m (weight b) then m^2 else 0) =
      (small m (weight (K := K) b)).card * m^2 := by
    rw [Fintype.sum_equiv unpack _ (fun x => if x ∈ small m (weight b) then m^2 else 0)
      (fun _ => rfl),← sum_filter]
    simp
  have hh : (∑ z : L m × E K m, loss z.1 z.2) * n ≤ m^4 * (2*n)^m := by
    rw [Fintype.sum_prod_type,sum_mul]
    apply (sum_le_sum (s := univ) (fun s _ => loss_sum (K := K) s)).trans
    simp [L,n,mul_pow]; ring_nf; exact le_rfl
  have hr : (∑ z : L m × E K m, repeats z.1 z.2) * n ≤ m^2 * (2*n)^m := by
    rw [Fintype.sum_prod_type,sum_mul]
    apply (sum_le_sum (s := univ) (fun s _ => repeat_sum (K := K) s)).trans
    simp [L,n,mul_pow]; ring_nf; exact le_rfl
  simp only [sum_add_distrib,h₀,ht,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,hcard] at h
  have h₁ := Nat.mul_le_mul_right n h
  have h₂ := Nat.mul_le_mul_right (m*n) (tail (by omega : 0 < m) he false)
  have h₃ := Nat.mul_le_mul_right (m*n) (tail (by omega : 0 < m) he true)
  have h₄ := Nat.mul_le_mul_right (m^2) hr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  unfold n at *
  nlinarith only [h₁,h₂,h₃,h₄,hh]

theorem growing : Growing := by
  intro K _ _ _ m hm he
  exact growing_bound hm he

#print axioms growing

theorem above_half (hm : 8192 ≤ m) (he : ∃ a : K, a ≠ -a)
    (hn : 1028 * m^2 < Fintype.card K) :
    (choices K m .lt).card < (choices K m .gt).card := by
  let n := Fintype.card K
  have ht : (actual K m .lt).card + (actual K m .gt).card ≤ (2*n)^m := by
    have hd : Disjoint (actual K m .lt) (actual K m .gt) := by
      rw [disjoint_left]
      intro z hz hw
      have h₁ := (mem_filter.mp (mem_filter.mp hz).2).2
      have h₂ := (mem_filter.mp (mem_filter.mp hw).2).2
      exact absurd (h₁.symm.trans h₂) (by decide)
    rw [← card_union_of_disjoint hd]
    exact (card_le_univ _).trans (by simp [L,E,mul_pow,n])
  rw [actual_card,actual_card] at ht
  by_contra! h
  have hd := Nat.mul_le_mul_right m.factorial h
  have h₁ := Nat.mul_le_mul_left n hm
  have h₂ := Nat.mul_lt_mul_of_pos_right hn (show 0 < m by omega)
  have hh : 2 * (2048*n + 257*m^3) < n*m := by
    change 1028*m^2*m < n*m at h₂
    nlinarith only [h₁,h₂]
  have hp : 0 < (2*n)^m := pow_pos (Nat.mul_pos (by decide) Fintype.card_pos) _
  have h₃ := Nat.mul_lt_mul_of_pos_right hh hp
  have h₄ := Nat.mul_le_mul_left (n*m) ht
  have h₅ := Nat.mul_le_mul_left (n*m) hd
  have hg := growing_bound (by omega : 16 ≤ m) he
  dsimp only at hg
  unfold n at *
  nlinarith only [hg,h₃,h₄,h₅]

theorem sparse : Sparse := by
  let B := fun k : ℕ => 2 * 2^k * k^4 * 2^k
  refine ⟨(range 8192).sup B + 1, ?_⟩
  intro K _ _ _ he hn m hm hs
  by_cases hh : 8192 ≤ m
  · exact above_half hh he hs
  by_cases h : m = 2
  · subst m; exact two he
  · exact many (by omega) he (lt_of_le_of_lt
      (le_sup (f := B) (mem_range.mpr (lt_of_not_ge hh))) hn)

#print axioms sparse

theorem full (A : Finset (Bool × K)) (ha : Fintype.card K < A.card) (d : Bool) :
    image₂ (op d) A A = univ := by
  apply eq_univ_of_forall
  intro g
  let f := fun a => inv (mul (inv a) g)
  let h := fun a => if d then f a else mul (inv a) g
  have hh (a : Bool × K) : op d a (h a) = g := by
    obtain ⟨s,x⟩ := a
    obtain ⟨t,y⟩ := g
    cases d <;> cases s <;> cases t <;> simp [op,mul,h,f,inv]
  have hi : Function.Injective h := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    obtain ⟨t,z⟩ := g
    cases d <;> cases t <;> cases a <;> cases b <;> simp [h,f,mul,inv] at * <;> grind
  by_contra hn
  have hd : Disjoint A (A.image h) := by
    rw [disjoint_left]
    intro b hb hh'
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hh'
    exact hn (mem_image₂.mpr ⟨a,ha',_,hb,hh a⟩)
  have ht := card_le_univ (A ∪ A.image h)
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi,Fintype.card_prod,Fintype.card_bool] at ht
  omega

theorem balanced : Balanced := by
  intro K _ _ _ A ha
  rcases ha with ha|ha
  · simp [form,full A ha]
  · have h : op true (K := K) = op false := by
      funext a b
      have hh : inv b = b := by
        obtain ⟨s,x⟩ := b
        cases s <;> simp [inv]; exact (ha _).symm
      simp [op,hh]
    simp [form,h]

#print axioms balanced

end Dihedral
