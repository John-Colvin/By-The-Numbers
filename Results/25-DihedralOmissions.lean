/-
Missing products and quotients in dihedral and dicyclic groups

Take a uniform m-subset of the dicyclic group of order 4n, with 1 ≤ m ≤ 2n. The probability it omits the identity as a product is exactly (1 − m/(2n)) times the probability it omits the involution as a quotient.

---

This is a comparison of two specified omissions. It does not on its own
compare the numbers of product-dominant and quotient-dominant sets.

For generalized dihedral groups of order 2n, exactly 2^m binom(n,m)
m-subsets omit a specified element of order two as a quotient. The same
formula holds for omitted central rotation products of order two without
square roots.

For the omission graph interpretation see Y. Amit et al., Product and
Quotient Set Dominance in Finite Groups, §3.
https://arxiv.org/abs/2610.12912

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Omissions
open Finset QuaternionGroup

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

def Dicyclic : Prop := ∀ n m : ℕ, ∀ [NeZero n],
  let z := (a n : QuaternionGroup n)
  let q := (misses (fun x y => x*y⁻¹) z m).card
  let p := (misses (· * ·) (1 : QuaternionGroup n) m).card
  q = 2^m * (2*n).choose m ∧ p = 2^m * (2*n-1).choose m ∧
    2*n*p + m*q = 2*n*q ∧ (1 ≤ m → m ≤ 2*n → p < q)

variable {K : Type} [AddCommGroup K]

def mul (a b : Bool × K) : Bool × K :=
  (a.1 ^^ b.1, if a.1 then a.2 - b.2 else a.2 + b.2)

def inv (a : Bool × K) : Bool × K := (a.1, if a.1 then a.2 else -a.2)

def Dihedral : Prop := ∀ (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K],
  ∀ (g : Bool × K) (m : ℕ),
  let q := 2^m * (Fintype.card K).choose m
  (g ≠ (false,0) → mul g g = (false,0) →
    (misses (fun x y => mul x (inv y)) g m).card = q) ∧
  (g.1 = false → mul g g = (false,0) → (∀ x, mul x x ≠ g) →
    (misses mul g m).card = q)

end Omissions

/-! ## Proofs -/

namespace Omissions
open Finset QuaternionGroup

variable {α : Type} [DecidableEq α] [Fintype α]

def moved (f : α → α) := univ.filter fun x => f x ≠ x

def valid (f : α → α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => ∀ x ∈ A, f x ∉ A

theorem mem_valid (f : α → α) (m : ℕ) (A : Finset α) :
    A ∈ valid f m ↔ A.card = m ∧ ∀ x ∈ A, f x ∉ A := by
  simp [valid]

def avail (f : α → α) (A : Finset α) := moved f \ (A ∪ A.image f)

theorem avail_size {f : α → α} (hf : Function.Involutive f) {m : ℕ}
    {A : Finset α} (ha : A ∈ valid f m) :
    (avail f A).card = (moved f).card - 2*m := by
  obtain ⟨ha,hb⟩ := (mem_valid f m A).mp ha
  have hd : Disjoint A (A.image f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hz,rfl⟩ := mem_image.mp hy
    exact hb y hz hx
  have hs : A ∪ A.image f ⊆ moved f := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
    rcases mem_union.mp hx with h₁|h₂
    · exact hb x h₁ (h.symm ▸ h₁)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
      rw [hf y] at h
      exact hb y hy (h ▸ hy)
  rw [avail,card_sdiff_of_subset hs,card_union_of_disjoint hd,
    card_image_of_injective _ hf.injective,ha,two_mul]

theorem extend {f : α → α} (hf : Function.Involutive f) {m : ℕ}
    {A : Finset α} {x : α} (ha : A ∈ valid f m) (hx : x ∈ avail f A) :
    insert x A ∈ valid f (m+1) ∧ x ∉ A := by
  obtain ⟨ha,hb⟩ := (mem_valid f m A).mp ha
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  have h₃ := (mem_filter.mp h₁).2
  have hn : x ∉ A := fun h => h₂ (mem_union_left _ h)
  refine ⟨(mem_valid _ _ _).mpr ⟨by simp [hn,ha],?_⟩,hn⟩
  intro y hy hz
  rcases mem_insert.mp hy with rfl|hy
  · rcases mem_insert.mp hz with hh|hh
    · exact h₃ hh
    · exact h₂ (mem_union_right _ (mem_image.mpr ⟨f y,hh,hf y⟩))
  · rcases mem_insert.mp hz with hh|hh
    · exact h₂ (mem_union_right _ (mem_image.mpr ⟨y,hy,hh⟩))
    · exact hb y hy hh

theorem recur {f : α → α} (hf : Function.Involutive f) (m : ℕ) :
    (valid f m).card * ((moved f).card - 2*m) = (valid f (m+1)).card * (m+1) := by
  let S := (valid f m).sigma (avail f)
  let T := (valid f (m+1)).sigma (fun A => A)
  have he : S.card = T.card := by
    apply card_bij (fun z _ => ⟨insert z.2 z.1,z.2⟩)
    · rintro ⟨A,x⟩ hz
      obtain ⟨ha,hx⟩ := mem_sigma.mp hz
      exact mem_sigma.mpr ⟨(extend hf ha hx).1,mem_insert_self _ _⟩
    · rintro ⟨A,x⟩ hz ⟨B,y⟩ hw heq
      obtain ⟨ha,hx⟩ := mem_sigma.mp hz
      obtain ⟨hb,hy⟩ := mem_sigma.mp hw
      have h₁ : x ∉ A := (extend hf ha hx).2
      have h₂ : y ∉ B := (extend hf hb hy).2
      have h₃ : insert x A = insert y B := congrArg Sigma.fst heq
      have h₄ : x = y := congrArg (fun t : Σ _ : Finset α, α => t.2) heq
      subst y
      have := congrArg (fun A => A.erase x) h₃
      simp [h₁,h₂] at this
      subst B; rfl
    · rintro ⟨A,x⟩ hz
      obtain ⟨ha,hx⟩ := mem_sigma.mp hz
      obtain ⟨ha,hb⟩ := (mem_valid f _ A).mp ha
      refine ⟨⟨A.erase x,x⟩,mem_sigma.mpr ⟨(mem_valid _ _ _).mpr ⟨?_,?_⟩,?_⟩,?_⟩
      · rw [card_erase_of_mem hx,ha]; rfl
      · intro y hy hz
        exact hb y (mem_of_mem_erase hy) (mem_of_mem_erase hz)
      · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h => hb x hx (h.symm ▸ hx)⟩,?_⟩
        intro hh
        rcases mem_union.mp hh with hh|hh
        · exact notMem_erase _ _ hh
        · obtain ⟨y,hy,he⟩ := mem_image.mp hh
          exact hb y (mem_of_mem_erase hy) (he.symm ▸ hx)
      · simp [hx]
  unfold S T at he
  rw [card_sigma,card_sigma] at he
  have hl := sum_congr (s₁ := valid f m) rfl (fun _ ha => avail_size hf ha)
  have hr := sum_congr (s₁ := valid f (m+1)) rfl (fun A ha => ((mem_valid f _ A).mp ha).1)
  rw [hl,hr] at he
  simpa using he

theorem count {f : α → α} (hf : Function.Involutive f) {N : ℕ} (hN : (moved f).card = 2*N)
    (m : ℕ) : (valid f m).card = 2^m * N.choose m := by
  induction m with
  | zero => simp [valid,filter_singleton]
  | succ m ih =>
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m+1)
    rw [← recur hf,hN,ih,← Nat.mul_sub,mul_assoc (2^(m+1)),Nat.choose_succ_right_eq,pow_succ]
    ring

theorem matching (op : α → α → α) (g : α) (f : α → α)
    (h : ∀ y x, op y x = g ↔ y = f x) (hf : Function.Involutive f) {N : ℕ}
    (hN : (moved f).card = 2*N) (m : ℕ) :
    (misses op g m).card = 2^m * N.choose m := by
  rw [← count hf hN]
  congr 1
  ext A
  simp only [misses,valid,mem_filter,mem_image₂,h]
  grind

variable {n : ℕ} [NeZero n]

theorem nz : (n : ZMod (2*n)) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega),ZMod.val_zero] at this
  exact NeZero.ne n this

theorem two_roots (i : ZMod (2*n)) : -i = i ↔ i = 0 ∨ i = n := by
  constructor
  · intro h
    have he : (2 : ZMod (2*n)) * i = 0 := by
      rw [two_mul i]; exact (congrArg (· + i) h.symm).trans (neg_add_cancel i)
    have hd : 2*n ∣ 2*i.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      simpa using he
    have h₁ : n ∣ i.val := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have h₂ := i.val_lt
    have h₃ : i.val = 0 ∨ i.val = n := by
      obtain ⟨k,hk⟩ := h₁
      by_cases h : k < 2
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl|rfl <;> simp [hk]
      · have := Nat.mul_le_mul_left n (le_of_not_gt h)
        omega
    rw [← ZMod.natCast_zmod_val i]
    rcases h₃ with h|h <;> simp [h]
  · rintro (rfl|rfl)
    · simp
    · symm
      apply eq_neg_of_add_eq_zero_left
      rw [← two_mul]
      norm_cast
      simp

theorem dicyclic : Dicyclic := by
  intro n m hn
  let z : QuaternionGroup n := a n
  have hz : z ≠ 1 := by simp [z,one_def,-a_zero,nz]
  have hs : z*z = 1 := by
    have h := (two_roots (n := n) (n : ZMod (2*n))).mpr (.inr rfl)
    rw [show z = a n by rfl,a_mul_a,one_def]
    exact congrArg a ((congrArg (· + (n : ZMod (2*n))) h.symm).trans (neg_add_cancel _))
  have hq : (misses (fun x y => x*y⁻¹) z m).card = 2^m * (2*n).choose m := by
    apply matching _ _ (fun x => z*x)
    · intro y x; simp [mul_inv_eq_iff_eq_mul]
    · intro x; simp [← mul_assoc,hs]
    · have he : moved (fun x => z*x) = univ := by
        ext x; simp [moved,hz]
      rw [he,card_univ,QuaternionGroup.card]; ring
  have hp : (misses (· * ·) (1 : QuaternionGroup n) m).card = 2^m * (2*n-1).choose m := by
    apply matching _ _ (fun x => x⁻¹)
    · intro y x; simp [mul_eq_one_iff_eq_inv]
    · exact inv_inv
    · have he : moved (fun x : QuaternionGroup n => x⁻¹) = univ \ {1,z} := by
        ext x
        cases x with
        | a i =>
          have hi : (a i)⁻¹ = a (-i) := rfl
          simp [moved,z,hi,one_def,-a_zero,two_roots]
        | xa i =>
          have hi : (xa i)⁻¹ = xa ((n : ZMod (2*n)) + i) := rfl
          simp [moved,z,hi,one_def,-a_zero,nz]
      rw [he,card_sdiff_of_subset (subset_univ _),card_univ,QuaternionGroup.card,
        card_pair hz.symm]
      omega
  refine ⟨hq,hp,?_,?_⟩
  · rw [hp,hq]
    have hh := Nat.choose_mul_succ_eq (2*n-1) m
    have hh' : 2*n-1+1 = 2*n := by have := NeZero.pos n; omega
    rw [hh'] at hh
    by_cases hm : m ≤ 2*n
    · have h := congrArg (fun a => a * 2^m) hh
      have h' := congrArg (fun a => a * (2*n).choose m * 2^m) (Nat.sub_add_cancel hm)
      nlinarith only [h,h']
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*n - 1 < m),Nat.choose_eq_zero_of_lt (by omega : 2*n < m)]
      simp
  · intro hm hn'
    rw [hp,hq]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
    have hh := Nat.choose_succ_succ' (2*n-1) j
    rw [show 2*n-1+1 = 2*n by omega] at hh
    rw [hh]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

#print axioms dicyclic

variable {K : Type} [AddCommGroup K]

theorem solve (x y g : Bool × K) : mul y x = g ↔ y = mul g (inv x) := by
  have h (u v : Bool × K) : mul (mul u v) (inv v) = u := by
    obtain ⟨s,a⟩ := u
    obtain ⟨t,b⟩ := v
    cases s <;> cases t <;> simp [mul,inv]
  have hi : inv (inv x) = x := by obtain ⟨s,a⟩ := x; cases s <;> simp [inv]
  constructor
  · rintro rfl; exact (h y x).symm
  · rintro rfl; simpa [hi] using h g (inv x)

theorem dihedral : Dihedral := by
  intro K _ _ _ g m
  constructor
  · intro hg hs
    apply matching _ _ (fun x => mul g x)
    · intro y x
      have hi : inv (inv x) = x := by obtain ⟨s,a⟩ := x; cases s <;> simp [inv]
      rw [solve,hi]
    · rintro ⟨s,x⟩
      obtain ⟨t,y⟩ := g
      cases t <;> cases s <;> simp [mul,← add_assoc] at hs ⊢ <;> simp [hs]
    · have he : moved (fun x => mul g x) = univ := by
        ext x
        simp only [moved,mem_filter,mem_univ,true_and,iff_true]
        intro h
        apply hg
        have hh := (solve x g x).mp h
        obtain ⟨s,a⟩ := x
        cases s <;> simpa [mul,inv] using hh
      rw [he,card_univ,Fintype.card_prod,Fintype.card_bool]
  · intro hg hs hr
    apply matching _ _ (fun x => mul g (inv x))
    · intro y x; exact solve _ _ _
    · rintro ⟨s,x⟩
      obtain ⟨t,y⟩ := g
      change t = false at hg
      subst t
      cases s <;> simp [mul,inv,← add_assoc] at hs ⊢; simp [hs]
    · have he : moved (fun x => mul g (inv x)) = univ := by
        ext x
        simp only [moved,mem_filter,mem_univ,true_and,iff_true]
        intro h
        exact hr x ((solve x x g).mpr h.symm)
      rw [he,card_univ,Fintype.card_prod,Fintype.card_bool]

#print axioms dihedral

end Omissions
