/-
The product–quotient gap for sparse subsets of generalized dihedral groups

Let K be an abelian group of order n, with j elements killed by doubling.
Take a uniform m-element subset A of its generalized dihedral group. If
m tends to infinity with m²/n tending to zero, then
(|AA| − |AA⁻¹|)/m² differs from (1−j/n)/8 by a quantity tending to zero
in probability.

---

For m ≥ 32k and positive integer k, the chance of an error greater than
1/(8k) is at most 500k²/m + (1+128k)m²/n. The bound counts samples with
replacement as failures whenever a point is repeated.

For the multiplication table see equation (3) of
R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DihedralDelta
open Finset
variable {K : Type} [AddCommGroup K]

def mul (a b : Bool × K) : Bool × K :=
  (a.1 ^^ b.1, if a.1 then a.2 - b.2 else a.2 + b.2)

def inv (a : Bool × K) : Bool × K := (a.1, if a.1 then a.2 else -a.2)

def op (d : Bool) (a b : Bool × K) := mul a (if d then inv b else b)

variable [DecidableEq K]
variable [Fintype K]

def torsion (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  (univ.filter fun x : K => x = -x).card

def within (m n j k a b : ℕ) : Prop :=
  (k : ℤ) * |8*n*((a : ℤ)-b) - ((n : ℤ)-j)*m^2| ≤ (n : ℤ)*m^2

instance (m n j k a b : ℕ) : Decidable (within m n j k a b) := by
  unfold within
  infer_instance

def choices (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m k : ℕ) :=
  ((univ : Finset (Bool × K)).powersetCard m).filter fun A =>
    within m (Fintype.card K) (torsion K) k (image₂ (op false) A A).card (image₂ (op true) A A).card

def Claim : Prop := ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m k : ℕ),
  0 < k → 32*k ≤ m →
  let n := Fintype.card K
  n*m*(2*n)^m ≤ n*m*(m.factorial * (choices K m k).card) +
    (500*k^2*n + (1+128*k)*m^3)*(2*n)^m

end DihedralDelta

/-! ## Proofs -/

namespace DihedralDelta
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

theorem doubleton {α : Type} [DecidableEq α] (a b : α) :
    ({a,b} : Finset α).card = if a = b then 1 else 2 := by
  split
  · subst b; simp
  · next h => simp [h]

section
variable [Fintype K]

def collision (s : L m) (x : E K m) (d : Bool) (p q : P m) :=
  p.1 ≠ p.2 ∧ q ≠ p ∧ q ≠ p.swap ∧ tab s x d p = tab s x d q
instance (s : L m) (x : E K m) (d : Bool) (p q : P m) : Decidable (collision s x d p q) :=
  by unfold collision; infer_instance
def bad (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (s : L m) (d : Bool) (p q : P m) :=
  univ.filter fun x : E K m => collision s x d p q

theorem bound (s : L m) (d : Bool) (p q : P m) :
    (bad K s d p q).card * Fintype.card K ≤ Fintype.card (E K m) := by
  by_cases h : (bad K s d p q).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨h₁,h₂,h₃,_⟩ := (mem_filter.mp hx).2
    obtain ⟨i,hi,hj,hk⟩ : ∃ i, (i = p.1 ∨ i = p.2) ∧ i ≠ q.1 ∧ i ≠ q.2 := by
      by_contra! hn
      have := hn p.1 (.inl rfl)
      have := hn p.2 (.inr rfl)
      grind [Prod.ext]
    let f (z : E K m × K) (k : Fin m) := if k = i then z.2 else z.1 k
    rw [← card_univ,← card_product]
    apply le_trans (card_image_of_injOn (f := f) (s := bad K s d p q ×ˢ univ) ?_).symm.le
    · apply card_le_univ
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb he
    have ha' := (mem_filter.mp (mem_product.mp ha).1).2.2.2.2
    have hb' := (mem_filter.mp (mem_product.mp hb).1).2.2.2.2
    have ho (k : Fin m) (h : k ≠ i) : a k = b k := by simpa [f,h] using congrFun he k
    have heq : tab s a d q = tab s b d q := by
      simp [tab,tup,ho _ (Ne.symm hj),ho _ (Ne.symm hk)]
    have hv := congrArg Prod.snd (ha'.trans (heq.trans hb'.symm))
    change (tab s a d p).2 = (tab s b d p).2 at hv
    refine Prod.ext (funext fun k => ?_) (by simpa [f] using congrFun he i)
    by_cases hh : k = i
    · subst k
      rcases hi with rfl|rfl
      · cases d <;> cases hs : s p.1 <;> cases ht : s p.2 <;> simp [tab,op,tup,mul,inv,hs,ht,ho p.2 h₁.symm] at hv <;> exact hv
      · cases d <;> cases hs : s p.1 <;> cases ht : s p.2 <;> simp [tab,op,tup,mul,inv,hs,ht,ho p.1 h₁] at hv <;> exact hv
    · exact ho k hh
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_mul]
    apply Nat.zero_le

def loss (s : L m) (d : Bool) (x : E K m) := ∑ p : P m, ∑ q : P m, if collision s x d p q then 1 else 0

theorem loss_sum (s : L m) (d : Bool) :
    (∑ x : E K m, loss s d x) * Fintype.card K ≤ m^4 * (Fintype.card K)^m := by
  unfold loss
  rw [sum_comm,sum_mul]
  have hh (p : P m) : (∑ x : E K m, ∑ q, if collision s x d p q then 1 else 0) * Fintype.card K ≤
      m^2 * (Fintype.card K)^m := by
    rw [sum_comm,sum_mul]
    apply (sum_le_sum (s := univ) (fun q _ => show
      (∑ x : E K m, if collision s x d p q then 1 else 0) * Fintype.card K ≤
        Fintype.card (E K m) by simpa [bad] using bound (K := K) s d p q)).trans
    simp [P,E,sq]
  apply (sum_le_sum (s := univ) (fun p _ => hh p)).trans
  simp [P]; ring_nf; exact le_rfl

end
def verts (s : L m) (x : E K m) (d : Bool) := image₂ (op d) (sample s x) (sample s x)
def diag (s : L m) (x : E K m) (d : Bool) := univ.image (fun i => tab s x d (i,i))

def missed (s : L m) (x : E K m) (d : Bool) (p : P m) :=
  ∑ q, if collision s x d p q then 1 else 0

def good (s : L m) (x : E K m) (d : Bool) (p : P m) :=
  if missed s x d p + missed s x d p.swap = 0 then cell s x d p else ∅

theorem safe {d : Bool} {s : L m} {x : E K m} {p : P m} (hp : missed s x d p = 0) (q : P m) :
    ¬ collision s x d p q := by
  intro h
  unfold missed at hp
  have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp q (mem_univ _)
  simp [h] at this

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

theorem lower (s : L m) (d : Bool) (x : E K m) :
    (∑ p, (cell s x d p).card) + 2 * (diag s x d).card ≤
      2 * (verts s x d).card + 4 * loss s d x := by
  let A := verts s x d \ diag s x d
  have mem {g : Bool × K} {p : P m} (h : g ∈ good s x d p) :
      p.1 ≠ p.2 ∧ (g = tab s x d p ∨ g = tab s x d p.swap) ∧
        ∀ q, tab s x d q = g → q = p ∨ q = p.swap := by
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
        · exact safe (show missed s x d p = 0 by omega) q ⟨hn,hh.1,hh.2,h.symm.trans hq.symm⟩
        · exact safe (show missed s x d p.swap = 0 by omega) q ⟨Ne.symm hn,hh.2,hh.1,h.symm.trans hq.symm⟩
    · simp at h
  have sub (p : P m) : good s x d p ⊆ A := by
    intro g hg
    obtain ⟨hn,he,hq⟩ := mem hg
    apply mem_sdiff.mpr
    refine ⟨by rcases he with rfl|rfl <;> exact mem_verts _ _ _ _,?_⟩
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    have := hq (i,i) hi
    grind
  have hb : (∑ p, (good s x d p).card) ≤ 2 * A.card := by
    rw [incidences A _ sub,show 2 * A.card = ∑ _g ∈ A, (2 : ℕ) by simp [mul_comm]]
    apply sum_le_sum
    intro g _
    let T := univ.filter (fun p => g ∈ good s x d p)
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
  have hc := sum_le_sum (s := univ) (fun p _ => show (cell s x d p).card ≤
      (good s x d p).card + 2 * (missed s x d p + missed s x d p.swap) by
    unfold good
    split
    · omega
    · unfold cell; split
      · simp
      · rw [doubleton]; split <;> omega)
  have hh : (∑ p : P m, missed s x d p.swap) = loss s d x :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,hh] at hc
  have hz : (∑ p, missed s x d p) = loss s d x := rfl
  rw [hz] at hc
  have hd : diag s x d ⊆ verts s x d := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact mem_verts _ _ _ _
  have := card_sdiff_add_card_eq_card hd
  unfold A at hb
  omega

theorem upper (s : L m) (d : Bool) (x : E K m) :
    2 * (verts s x d).card ≤ (∑ p, (cell s x d p).card) + 2*m := by
  let A := verts s x d
  have sub (p : P m) : cell s x d p ⊆ A := by
    intro g hg
    unfold cell at hg
    split at hg
    · simp at hg
    · simp only [mem_insert,mem_singleton] at hg
      rcases hg with rfl|rfl <;> exact mem_verts _ _ _ _
  rw [incidences A _ sub]
  have h : (∑ _g ∈ A, 2 : ℕ) ≤ ∑ g ∈ A,
      ((univ.filter fun p => g ∈ cell s x d p).card + if g ∈ diag s x d then 2 else 0) := by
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
        exact mem_image_of_mem _ (mem_univ i)
      have hd : ({(i,j),(j,i)} : Finset (P m)).card = 2 := by simp [hij]
      rw [add_zero,← hd]
      apply card_le_card
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      rcases hp with rfl|rfl <;> simp [cell,hij,hij.symm,tab]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have hs : (A.filter fun g => g ∈ diag s x d).card ≤ m :=
    (card_le_card (show (A.filter fun g => g ∈ diag s x d) ⊆ diag s x d from
      fun _ h => (mem_filter.mp h).2)).trans (card_image_le.trans (by simp))
  change 2 * A.card ≤ _
  simp only [Nat.cast_id] at h
  omega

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

def actual (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (m : ℕ) (k : ℕ) :=
  univ.filter fun z : L m × E K m => sample z.1 z.2 ∈ choices K m k

theorem actual_card (k : ℕ) :
    (actual K m k).card = (choices K m k).card * m.factorial := by
  unfold actual
  rw [← sum_card_fiberwise_eq_card_filter univ (choices K m k) (fun z : L m × E K m => sample z.1 z.2)]
  calc
    _ = ∑ _ ∈ choices K m k, m.factorial := by
      refine sum_congr rfl (fun A ha => fiber A ?_)
      exact (mem_powersetCard.mp (mem_filter.mp ha).1).2
    _ = _ := by simp

def repeats (s : L m) (x : E K m) :=
  ∑ p : P m, if collision s x false p (p.1,p.1) then 1 else 0

theorem repeat_sum (s : L m) :
    (∑ x : E K m, repeats s x) * Fintype.card K ≤ m^2 * (Fintype.card K)^m := by
  unfold repeats
  rw [sum_comm,sum_mul]
  apply (sum_le_sum (s := univ) (fun p : P m => fun _ => show
      (∑ x : E K m, if collision s x false p (p.1,p.1) then 1 else 0) * Fintype.card K ≤
        Fintype.card (E K m) by simpa [bad] using bound (K := K) s false p (p.1,p.1))).trans
  simp [sq,P]

omit [Fintype K] in
theorem distinct' {s : L m} {x : E K m} (hx : repeats s x = 0) : (sample s x).card = m := by
  have hinj : Function.Injective (tup s x) := by
    intro i j hij
    by_contra h
    have hh : collision s x false (i,j) (i,i) := ⟨h,by simp [h],by simp [h],by simp [tab,hij]⟩
    unfold repeats at hx
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hx (i,j) (mem_univ _)
    simp [hh] at this
  simp [sample,card_image_of_injective _ hinj]


section Variance
variable {α : Type} [Fintype α] [Nonempty α]

def exchange (i : Fin m) : (Fin m → α) × α ≃ (Fin m → α) × α :=
  let f := fun z : (Fin m → α) × α => (Function.update z.1 i z.2,z.1 i)
  ⟨f,f,by intro z; simp [f],by intro z; simp [f]⟩

theorem integrate (i : Fin m) (f : (Fin m → α) → α → ℤ)
    (hi : ∀ z a b, f (Function.update z i a) b = f z b)
    (hz : ∑ z, ∑ a, f z a = 0) : ∑ z, f z (z i) = 0 := by
  have e : (∑ z : (Fin m → α) × α, f z.1 (z.1 i)) = ∑ z : (Fin m → α) × α, f z.1 z.2 :=
    Fintype.sum_equiv (exchange i) _ _ (by intro z; simp [exchange,hi])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,hz] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

theorem independent (w : α → α → ℤ) (hw : ∑ a, ∑ b, w a b = 0)
    (i j k l : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∑ z : Fin m → α, w (z i) (z j) * w (z k) (z l) = 0 := by
  apply integrate i (fun z a => w a (z j) * w (z k) (z l))
  · intro z a b; simp [hij.symm,hik.symm,hil.symm]
  apply integrate j (fun z b => ∑ a, w a b * w (z k) (z l))
  · intro z a b; simp [hjk.symm,hjl.symm]
  apply sum_eq_zero
  intro z _
  rw [sum_comm]
  simp only [← sum_mul,hw,zero_mul]

def hit (i j : Fin m) : ℤ := if i = j then 1 else 0

theorem variance (w : α → α → ℤ) (hw : ∑ a, ∑ b, w a b = 0)
    (B : ℤ) (hb : ∀ a b, (w a b)^2 ≤ B) (hn : 0 ≤ B) :
    (∑ z : Fin m → α, (∑ i, ∑ j, w (z i) (z j))^2) ≤
      5*(m : ℤ)^3 * ((Fintype.card α : ℤ)^m * B) := by
  let V := (Fintype.card α : ℤ)^m * B
  have hV : 0 ≤ V := by unfold V; positivity
  have each (i j k l : Fin m) :
      (∑ z : Fin m → α, w (z i) (z j) * w (z k) (z l)) ≤
        (hit i j + hit i k + hit i l + hit j k + hit j l)*V := by
    by_cases h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · rw [independent w hw i j k l h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
      simp [hit,h]
    have he : 1 ≤ hit i j + hit i k + hit i l + hit j k + hit j l := by
      unfold hit; split_ifs <;> omega
    refine le_trans ?_ (le_mul_of_one_le_left hV he)
    have hh := sum_le_sum (s:=univ) (fun z : Fin m → α => fun _ =>
      show w (z i) (z j) * w (z k) (z l) ≤ B from by
        nlinarith only [hb (z i) (z j), hb (z k) (z l),
          sq_nonneg (w (z i) (z j)-w (z k) (z l))])
    simpa [V] using hh
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun i _ => ?_))
    (show (∑ i : Fin m, ∑ j, ∑ k, ∑ l, (hit i j + hit i k + hit i l + hit j k + hit j l)*V) ≤
      5*(m : ℤ)^3 * V from ?_)
  · rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    rw [sum_comm]
    exact sum_le_sum fun l _ => each i j k l
  · simp only [← sum_mul,hit,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        sum_ite_eq,mem_univ,ite_true,← mul_sum]
    ring_nf
    exact le_rfl

end Variance

def step (x : K) : ℤ := if x = -x then 0 else 1

def delta (a b : Bool × K) : ℤ :=
  if a.1 then (if b.1 then 0 else step b.2)
  else (if b.1 then step a.2 else -step (a.2-b.2))

def weight (a b : Bool × K) : ℤ :=
  4*(Fintype.card K : ℤ)*delta a b - ((Fintype.card K : ℤ)-torsion K)

theorem step_sum : (∑ x : K, step x) = (Fintype.card K : ℤ)-torsion K := by
  have he (x : K) : step x = 1 - if x = -x then 1 else 0 := by
    unfold step; split <;> simp
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter]
  simp [torsion]

theorem mean : (∑ a : Bool × K, ∑ b, weight a b) = 0 := by
  have shift (y : K) : ∑ x : K, step (x-y) = (Fintype.card K : ℤ)-torsion K := by
    rw [← step_sum]
    exact (Equiv.subRight y).sum_comp step
  have mass : ∑ a : Bool × K, ∑ b, delta a b =
      Fintype.card K * ((Fintype.card K : ℤ)-torsion K) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,delta,ite_true,Bool.false_eq_true,
      ite_false,sum_add_distrib,sum_neg_distrib,sum_const,card_univ,nsmul_eq_mul,step_sum]
    have hd : (∑ x : K, ∑ y, step (x-y)) =
        Fintype.card K * ((Fintype.card K : ℤ)-torsion K) := by
      rw [sum_comm]; simp_rw [shift]; simp; ring
    rw [hd,← mul_sum,step_sum]
    ring
  simp only [weight,sum_sub_distrib,← mul_sum,mass,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem weight_bound (a b : Bool × K) : (weight a b)^2 ≤ 25 * (Fintype.card K : ℤ)^2 := by
  have hj : (torsion K : ℤ) ≤ Fintype.card K := by exact_mod_cast (card_le_univ _)
  have h : -1 ≤ delta a b ∧ delta a b ≤ 1 := by unfold delta step; split_ifs <;> omega
  have e : -(5*(Fintype.card K : ℤ)) ≤ weight a b ∧ weight a b ≤ 5*(Fintype.card K : ℤ) := by
    unfold weight
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℤ) (torsion K)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr e.2) (sub_nonneg.mpr e.1)]

omit [Fintype K] in
theorem cell_eq (s : L m) (x : E K m) (i j : Fin m) :
    delta (tup s x i) (tup s x j) =
      ((cell s x false (i,j)).card : ℤ) - (cell s x true (i,j)).card := by
  by_cases hi : i = j
  · subst j; cases hs : s i <;> simp [cell,delta,step,tup,hs]
  have h₂ : x i + x j = x j - x i ↔ x i = -x i := by rw [add_comm,sub_eq_add_neg,add_right_inj]
  have h₃ : x i - x j = x j + x i ↔ x j = -x j := by rw [add_comm,sub_eq_add_neg,add_right_inj,eq_comm]
  have h₄ : x i + x j = x j + x i := add_comm _ _
  cases hs : s i <;> cases ht : s j <;>
    simp [cell,delta,step,tup,tab,op,mul,inv,hi,hs,ht,doubleton,sub_eq_add_neg] at * <;>
    split_ifs <;> grind

def score (s : L m) (x : E K m) :=
  ∑ i, ∑ j, weight (tup s x i) (tup s x j)

theorem score_eq (s : L m) (x : E K m) :
    score s x =
      4*(Fintype.card K : ℤ)*((∑ p, (cell s x false p).card : ℕ) - (∑ p, (cell s x true p).card : ℕ) : ℤ)
        - ((Fintype.card K : ℤ)-torsion K)*m^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [score,weight,cell_eq,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sum]
  ring

def tail (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (m k : ℕ) :=
  univ.filter fun z : L m × E K m =>
    (Fintype.card K : ℤ)*m^2 < 2*(k : ℤ)*|score z.1 z.2|

theorem tail_bound (k : ℕ) (hm : 0 < m) :
    (tail K m k).card * m ≤ 500*k^2*(2*Fintype.card K)^m := by
  have hv := variance (m:=m) (weight (K:=K)) mean _ weight_bound (by positivity)
  let n := Fintype.card K
  have hp : 0 < n := Fintype.card_pos
  have hs : (∑ z : L m × E K m, score z.1 z.2 ^ 2) ≤
      5*(m : ℤ)^3 * ((2*(n : ℤ))^m * (25*(n : ℤ)^2)) := by
    rw [← unpack.sum_comp (fun z => (∑ i, ∑ j, weight (z i) (z j))^2)] at hv
    simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hv
    exact hv
  have he : (tail K m k).card * ((n : ℤ)*m^2)^2 ≤
      (2*(k : ℤ))^2 * (∑ z : L m × E K m, score z.1 z.2 ^ 2) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s:=tail K m k) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
    intro z hz
    have hh := (mem_filter.mp hz).2
    have := pow_le_pow_left₀ (by positivity) hh.le 2
    rw [mul_pow (2*(k : ℤ)),sq_abs] at this
    exact this
  have hh := he.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have ht : (tail K m k).card * m * (n^2*m^3) ≤ 500*k^2*(2*n)^m * (n^2*m^3) := by
    zify
    calc
      _ = (tail K m k).card * ((n : ℤ)*m^2)^2 := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right ht (by positivity)

private theorem approx {n j k a b p q u v : ℕ}
    (hs : 2*(k : ℤ)*|4*(n : ℤ)*((p : ℤ)-q) - ((n : ℤ)-j)*m^2| ≤ (n : ℤ)*m^2)
    (hm : 32*k ≤ m) (hl : 64*k*(u+v) ≤ m^2)
    (hp : 2*a ≤ p+2*m) (hq : 2*b ≤ q+2*m)
    (hu : p ≤ 2*a+4*u) (hv : q ≤ 2*b+4*v) :
    within m n j k a b := by
  let z := 4*(n : ℤ)*((p : ℤ)-q) - ((n : ℤ)-j)*m^2
  have hz₁ := (mul_le_mul_of_nonneg_left (le_abs_self z) (by positivity : 0 ≤ 2*(k : ℤ))).trans hs
  have hz₂ := (mul_le_mul_of_nonneg_left (neg_le_abs z) (by positivity : 0 ≤ 2*(k : ℤ))).trans hs
  unfold z at hz₁ hz₂
  have hm' := Nat.mul_le_mul_left (n*m) hm
  have hl' := Nat.mul_le_mul_left n hl
  have hu' := Nat.mul_le_mul_left (n*k) (Nat.add_le_add hp hv)
  have hv' := Nat.mul_le_mul_left (n*k) (Nat.add_le_add hq hu)
  have hlu := Nat.mul_le_mul_left (n*k) (Nat.le_add_right u v)
  have hlv := Nat.mul_le_mul_left (n*k) (Nat.le_add_left v u)
  zify at hm' hl' hu' hv' hlu hlv
  unfold within
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) k),← abs_mul,abs_le]
  constructor <;> linarith only [hm',hl',hu',hv',hlu,hlv,hz₁,hz₂]

theorem cost (s : L m) (x : E K m) {k : ℕ} (hm : 32*k ≤ m) :
    m^2 ≤ (if (s,x) ∈ actual K m k then m^2 else 0) +
      (if (s,x) ∈ tail K m k then m^2 else 0) + m^2 * repeats s x +
        64*k*(loss s false x + loss s true x) := by
  by_cases h : (s,x) ∈ actual K m k
  · rw [ite_eq_left h]; omega
  rw [ite_eq_right h]
  by_cases ht : (s,x) ∈ tail K m k
  · rw [ite_eq_left ht]; omega
  rw [ite_eq_right ht]
  by_cases hr : repeats s x = 0
  · have hc := distinct' hr
    by_contra! hh
    apply h
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩⟩
    have hs : 2*(k : ℤ)*|score s x| ≤ (Fintype.card K : ℤ)*m^2 :=
      le_of_not_gt (fun he => ht (mem_filter.mpr ⟨mem_univ _,he⟩))
    rw [score_eq] at hs
    have hl : 64*k*(loss s false x + loss s true x) ≤ m^2 := by omega
    exact approx hs hm hl (upper s false x) (upper s true x)
      (le_trans (Nat.le_add_right _ _) (lower s false x))
      (le_trans (Nat.le_add_right _ _) (lower s true x))
  · have := Nat.le_mul_of_pos_right (m^2) (Nat.pos_of_ne_zero hr)
    omega

theorem result : Claim := by
  intro K _ _ _ m k hk hm n
  have hh (s : L m) : n^m * m^2 * n ≤
      (∑ x : E K m, if (s,x) ∈ actual K m k then m^2 else 0) * n +
      (∑ x : E K m, if (s,x) ∈ tail K m k then m^2 else 0) * n +
      (1 + 128*k) * m^4 * n^m := by
    have h₁ := sum_le_sum (s := univ) (fun x : E K m => fun _ => cost s x hm)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,
      E,Fintype.card_fun,Fintype.card_fin] at h₁
    have h₂ := Nat.mul_le_mul_right n h₁
    have h₃ := Nat.mul_le_mul_left (m^2) (repeat_sum (K := K) s)
    have h₄ := Nat.mul_le_mul_left (64*k) (Nat.add_le_add (loss_sum (K := K) s false) (loss_sum (K := K) s true))
    unfold n at *
    nlinarith only [h₂,h₃,h₄]
  have h := sum_le_sum (s := univ) (fun s _ => hh s)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at h
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type'] at h
  have ha : (∑ z : L m × E K m, if z ∈ actual K m k then m^2 else 0) =
      (choices K m k).card * m.factorial * m^2 := by
    rw [← actual_card,← sum_filter]; simp
  have hb : (∑ z : L m × E K m, if z ∈ tail K m k then m^2 else 0) =
      (tail K m k).card * m^2 := by
    rw [← sum_filter]; simp
  rw [ha,hb,show Fintype.card (L m) = 2^m by simp [L]] at h
  have ht := Nat.mul_le_mul_right (m*n) (tail_bound (K:=K) k (by omega : 0 < m))
  rw [mul_pow] at ht ⊢
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  unfold n at *
  nlinarith only [h,ht]

#print axioms result

end DihedralDelta
