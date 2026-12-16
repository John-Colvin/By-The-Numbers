/-
Product dominance across the logarithmic threshold in generalized dihedral groups

Let K be abelian of order n with an element of order greater than two.
For 1024 n ≤ m² and 1000 m³ ≤ n², more m-element subsets of its
generalized dihedral group have more products than quotients than
the reverse.

---

In particular this comparison holds throughout the critical window
m²/(4n) = log n + O(1) at sufficiently large orders. The proof uses
first and second moments of the number of omitted matching labels.

R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669, Conjectures 1.4 and 1.7.
Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, §3.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace CriticalGroups
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

def retained (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  (univ : Finset G).filter fun g =>
    if d then g ≠ 1 ∧ g*g = 1 else (∀ x : G, g*x = x*g)

def wins (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ) (d : Bool) :=
  ((univ : Finset G).powersetCard n).filter fun A =>
    (image₂ (op d) A A).card < (image₂ (op (!d)) A A).card

structure D (K : Type) where
  flip : Bool
  axis : K
deriving DecidableEq

section
variable {K : Type} [AddCommGroup K]
instance : One (D K) where
  one := ⟨false,0⟩
instance : Mul (D K) where
  mul a b := ⟨a.flip ^^ b.flip, if a.flip then a.axis - b.axis else a.axis + b.axis⟩
instance : Inv (D K) where
  inv a := ⟨a.flip, if a.flip then a.axis else -a.axis⟩
theorem dmul (a b : D K) :
    a*b = ⟨a.flip ^^ b.flip, if a.flip then a.axis - b.axis else a.axis + b.axis⟩ := rfl
theorem dinv (a : D K) : a⁻¹ = ⟨a.flip, if a.flip then a.axis else -a.axis⟩ := rfl
theorem done : (1 : D K) = ⟨false,0⟩ := rfl
instance : Group (D K) where
  one_mul := by rintro ⟨s,x⟩; simp [dmul,done]
  mul_one := by rintro ⟨s,x⟩; cases s <;> simp [dmul,done]
  inv_mul_cancel := by rintro ⟨s,x⟩; cases s <;> simp [dmul,done,dinv]
  mul_assoc := by
    rintro ⟨s,x⟩ ⟨t,y⟩ ⟨u,z⟩
    cases s <;> cases t <;> cases u <;> simp [dmul,sub_eq_add_neg,add_assoc] <;> exact add_comm _ _
end

def equivD (K : Type) : (Bool × K) ≃ D K where
  toFun p := ⟨p.1,p.2⟩
  invFun d := (d.flip,d.axis)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

instance {K : Type} [Fintype K] : Fintype (D K) := Fintype.ofEquiv _ (equivD K)

def Claim : Prop := ∀ (K : Type) [Fintype K] [DecidableEq K] [AddCommGroup K],
    (∃ x : K, x ≠ -x) → ∀ m : ℕ, 1024 * Fintype.card K ≤ m^2 →
    1000*m^3 ≤ (Fintype.card K)^2 →
    (wins (D K) m false).card < (wins (D K) m true).card

end CriticalGroups

/-! ## Proofs -/

namespace CriticalGroups
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
def q (n m : ℕ) := 2^m * n.choose m
def scale (n k : ℕ) := (8*n)^k
def rem (n k : ℕ) := (8*n-k)^k

def labels (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  if d then retained G true else (retained G false).filter fun g => ∀ x : G, x*x ≠ g

def events (A : Finset G) (d : Bool) := (labels G d).filter fun g => g ∉ image₂ (op d) A A

def X (A : Finset G) : ℤ := ((events A true).card : ℤ) - (events A false).card

def W (A : Finset G) : ℕ :=
  (univ.filter fun g => g ∉ labels G false ∧ g ∉ image₂ (op false) A A).card

def partner (d : Bool) (g x : G) := if d then g*x else g*x⁻¹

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

namespace Save
variable {f g : α → α} {n m : ℕ}

def sets (f g : α → α) (m : ℕ) := valid f m ∩ valid g m
def spare (f g : α → α) (A : Finset α) := A.filter fun x => g x ∉ A.image f
def front (f g : α → α) (A : Finset α) := (A ∪ A.image f) ∪ (spare f g A).image g

theorem front_card (hf : Function.Injective f) (hg : Function.Injective g)
    {A : Finset α} (ha : A ∈ sets f g m) :
    (front f g A).card = 2*m + (spare f g A).card := by
  obtain ⟨ha,hb⟩ := mem_inter.mp ha
  obtain ⟨hc,hd⟩ := (mem_valid _ _ _).mp ha
  have he := ((mem_valid _ _ _).mp hb).2
  have h₁ : Disjoint A (A.image f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact hd _ hy' hx
  have h₂ : Disjoint (A ∪ A.image f) ((spare f g A).image g) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨hy',hh⟩ := mem_filter.mp hy'
    exact (mem_union.mp hx).elim (he y hy') hh
  rw [front,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    card_image_of_injective _ hf,card_image_of_injective _ hg,hc,two_mul]

theorem extend_upper (hn : Fintype.card α = 2*n) (hf : Function.Injective f)
    (hg : Function.Injective g) (m : ℕ) :
    (sets f g (m+1)).card * (m+1) + (∑ A ∈ sets f g m, (spare f g A).card) ≤
      (sets f g m).card * (2*(n-m)) := by
  let S := (sets f g (m+1)).sigma (fun A => A)
  let T := (sets f g m).sigma (fun A => univ \ front f g A)
  have hs : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun z => ⟨z.1.erase z.2,z.2⟩)
    · rintro ⟨A,x⟩ hz
      obtain ⟨ha,hx⟩ := mem_sigma.mp hz
      obtain ⟨ha,hb⟩ := mem_inter.mp ha
      obtain ⟨hc,hd⟩ := (mem_valid _ _ _).mp ha
      have he := ((mem_valid _ _ _).mp hb).2
      have h₀ : (A.erase x).card = m := by rw [card_erase_of_mem hx,hc]; rfl
      apply mem_sigma.mpr
      refine ⟨mem_inter.mpr ⟨(mem_valid _ _ _).mpr ⟨h₀,?_⟩,(mem_valid _ _ _).mpr ⟨h₀,?_⟩⟩,
        mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
      · exact fun y hy h => hd y (mem_of_mem_erase hy) (mem_of_mem_erase h)
      · exact fun y hy h => he y (mem_of_mem_erase hy) (mem_of_mem_erase h)
      · intro h
        rcases mem_union.mp h with h|h
        · rcases mem_union.mp h with h|h
          · exact notMem_erase _ _ h
          · obtain ⟨y,hy,hh⟩ := mem_image.mp h
            exact hd y (mem_of_mem_erase hy) (hh.symm ▸ hx)
        · obtain ⟨y,hy,hh⟩ := mem_image.mp h
          exact he y (mem_of_mem_erase (mem_filter.mp hy).1) (hh.symm ▸ hx)
    · rintro ⟨A,x⟩ hz ⟨B,y⟩ hw heq
      have hx : x ∈ A := (mem_sigma.mp hz).2
      have hy : y ∈ B := (mem_sigma.mp hw).2
      have h₁ : A.erase x = B.erase y := congrArg Sigma.fst heq
      have h₂ : x = y := congrArg (fun t : Σ _ : Finset α, α => t.2) heq
      subst y
      have := congrArg (insert x) h₁
      simp [hx,hy] at this
      subst B; rfl
  unfold S T at hs
  rw [card_sigma,card_sigma] at hs
  have hh := sum_congr (s₁ := sets f g (m+1)) rfl (fun A ha =>
    ((mem_valid f _ A).mp (mem_inter.mp ha).1).1)
  rw [hh,sum_const,nsmul_eq_mul,Nat.cast_id] at hs
  apply (Nat.add_le_add_right hs _).trans
  rw [← sum_add_distrib,show (sets f g m).card * (2*(n-m)) = ∑ _A ∈ sets f g m, 2*(n-m) by simp]
  apply sum_le_sum
  intro A ha
  have ht := card_sdiff_add_card_eq_card (subset_univ (front f g A))
  rw [front_card hf hg ha,card_univ,hn] at ht
  omega

def eligible (f g : α → α) := univ.filter fun x => f x ≠ x ∧ g x ≠ x ∧ f x ≠ g x
def source (f g : α → α) (A : Finset α) :=
  (eligible f g).filter fun x => x ∉ A ∧ x ∉ A.image f ∧ x ∉ A.image g ∧
    f x ∉ A ∧ g x ∉ A ∧ g x ∉ A.image f

theorem source_bound (hf : Function.Injective f) (hg : Function.Injective g)
    (A : Finset α) : (eligible f g).card ≤ (source f g A).card + 6*A.card := by
  have ht (u : α → α) (hu : Function.Injective u) (L : Finset α) :
      (univ.filter fun x => u x ∈ L).card ≤ L.card := by
    rw [← card_image_of_injective _ hu]
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have hs : eligible f g ⊆ source f g A ∪ A ∪ A.image f ∪ A.image g ∪
      (univ.filter fun x => f x ∈ A) ∪ (univ.filter fun x => g x ∈ A) ∪
      (univ.filter fun x => g x ∈ A.image f) := by
    intro x hx
    simp only [source,mem_union,mem_filter,hx,mem_univ]
    tauto
  apply (card_le_card hs).trans
  have h := ht g hg (A.image f)
  rw [card_image_of_injective _ hf] at h
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_union_le _ _) h
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) (ht g hg A)) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) (ht f hf A)) _) _
    _ ≤ _ := by
      have h₁ := card_union_le (source f g A ∪ A) (A.image f)
      have h₂ := card_union_le (source f g A) A
      rw [card_image_of_injective _ hf] at h₁
      rw [card_image_of_injective _ hg]
      omega

omit [Fintype α] in
theorem add_point {A : Finset α} {x : α} (f : α → α) (hv : ∀ y ∈ A, f y ∉ A)
    (h₁ : f x ≠ x) (h₂ : x ∉ A.image f) (h₃ : f x ∉ A) :
    ∀ y ∈ insert x A, f y ∉ insert x A := by
  intro y hy ht
  rcases mem_insert.mp hy with rfl|hy
  · exact (mem_insert.mp ht).elim h₁ h₃
  · rcases mem_insert.mp ht with h|h
    · exact h₂ (mem_image.mpr ⟨y,hy,h⟩)
    · exact hv _ hy h

theorem transfer (f g : α → α) (m : ℕ) :
    (∑ A ∈ sets f g m, (source f g A).card) ≤
      ∑ A ∈ sets f g (m+1), (spare f g A).card := by
  rw [← card_sigma,← card_sigma]
  apply card_le_card_of_injOn (fun z => ⟨insert z.2 z.1,z.2⟩)
  · rintro ⟨A,x⟩ hz
    obtain ⟨ha,hx⟩ := mem_sigma.mp hz
    obtain ⟨ha,hb⟩ := mem_inter.mp ha
    obtain ⟨hc,hd⟩ := (mem_valid _ _ _).mp ha
    have he := ((mem_valid _ _ _).mp hb).2
    obtain ⟨hh,h₀,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hx
    obtain ⟨hf,hg,hu⟩ := (mem_filter.mp hh).2
    have ht : (insert x A).card = m+1 := by simp [h₀,hc]
    exact mem_sigma.mpr ⟨mem_inter.mpr
      ⟨(mem_valid _ _ _).mpr ⟨ht,add_point _ hd hf h₁ h₃⟩,
        (mem_valid _ _ _).mpr ⟨ht,add_point _ he hg h₂ h₄⟩⟩,
      mem_filter.mpr ⟨mem_insert_self _ _,by rw [image_insert]; simp only [mem_insert]; tauto⟩⟩
  · rintro ⟨A,x⟩ hz ⟨B,y⟩ hw heq
    have h₁ : x ∉ A := (mem_filter.mp (mem_sigma.mp hz).2).2.1
    have h₂ : y ∉ B := (mem_filter.mp (mem_sigma.mp hw).2).2.1
    have h₃ : insert x A = insert y B := congrArg Sigma.fst heq
    have h₄ : x = y := congrArg (fun t : Σ _ : Finset α, α => t.2) heq
    subst y
    have := congrArg (fun A => A.erase x) h₃
    simp [h₁,h₂] at this
    subst B; rfl

theorem extra (hn : Fintype.card α = 2*n) (hf : Function.Injective f)
    (hg : Function.Injective g) (he : n ≤ (eligible f g).card) (hm : 12*m ≤ n) :
    (sets f g m).card * m ≤ 4 * ∑ A ∈ sets f g m, (spare f g A).card := by
  cases m with
  | zero => simp
  | succ m =>
    have hl : (sets f g m).card * n ≤ 2 * ∑ A ∈ sets f g m, (source f g A).card := by
      rw [mul_sum,show (sets f g m).card * n = ∑ _A ∈ sets f g m, n by simp]
      apply sum_le_sum
      intro A ha
      have h := source_bound hf hg A
      rw [((mem_valid f _ A).mp (mem_inter.mp ha).1).1] at h
      omega
    have hu := extend_upper hn hf hg m
    have h := transfer f g m
    have hw := Nat.mul_le_mul_left (sets f g m).card (show 2*(n-m) ≤ 2*n by omega)
    nlinarith only [hl,hu,h,hw,Nat.zero_le (∑ A ∈ sets f g m, (spare f g A).card)]

theorem q_rec (n m : ℕ) : q n (m+1) * (m+1) = q n m * (2*(n-m)) := by
  rw [q,q,mul_assoc,Nat.choose_succ_right_eq,pow_succ]
  ring

theorem basic (hn : Fintype.card α = 2*n) (hf : Function.Injective f)
    (hg : Function.Injective g) (m : ℕ) : (sets f g m).card ≤ q n m := by
  induction m with
  | zero => simp [sets,valid,filter_singleton,q]
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+1)
    rw [q_rec]
    have h := extend_upper hn hf hg m
    exact (le_of_add_le_left h).trans (Nat.mul_le_mul_right _ ih)

theorem step (hn : Fintype.card α = 2*n) (hf : Function.Injective f)
    (hg : Function.Injective g) (he : n ≤ (eligible f g).card)
    {k : ℕ} (hk : k ≤ m) (hm : 12*m ≤ n) :
    (sets f g (m+1)).card * (m+1) * (8*n) ≤
      (sets f g m).card * (2*(n-m)) * (8*n-k) := by
  have h₁ := extend_upper hn hf hg m
  have h₂ := extra hn hf hg he hm
  have h₃ := Nat.mul_le_mul_left (sets f g m).card hk
  have h₄ := Nat.mul_le_mul_left (2*(n-m)) (h₃.trans h₂)
  have h₅ := Nat.mul_le_mul_right (8*n) h₁
  have h₆ := Nat.mul_le_mul_right (4 * ∑ A ∈ sets f g m, (spare f g A).card)
    (show 2*(n-m) ≤ 2*n by omega)
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  nlinarith only [h₄,h₅,h₆]

theorem power (hn : Fintype.card α = 2*n) (hf : Function.Injective f)
    (hg : Function.Injective g) (he : n ≤ (eligible f g).card)
    {k j : ℕ} (hm : 12*(k+j) ≤ n) :
    (sets f g (k+j)).card * (8*n)^j ≤ q n (k+j) * (8*n-k)^j := by
  induction j with
  | zero => simpa using basic hn hf hg k
  | succ j ih =>
    rw [← Nat.add_assoc]
    have h := step hn hf hg he (Nat.le_add_right k j) (by omega)
    have h₁ := Nat.mul_le_mul_right ((8*n)^j) h
    have h₂ := Nat.mul_le_mul_right (2*(n-(k+j))*(8*n-k)) (ih (by omega))
    have h₃ := congrArg (· * (8*n-k)^(j+1)) (q_rec n (k+j))
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+j+1)
    simp only [pow_succ] at h₃ ⊢
    nlinarith only [h₁,h₂,h₃]

theorem saving (hn : Fintype.card α = 2*n) (hf : Function.Injective f)
    (hg : Function.Injective g) (he : n ≤ (eligible f g).card)
    {k : ℕ} (hk : 24*k ≤ n) (hm : 2*k ≤ m) :
    (sets f g m).card * scale n k ≤ q n m * rem n k := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [two_mul]
    exact power hn hf hg he (by omega)
  | succ m _ ih =>
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+1)
    have h := Nat.mul_le_mul_right (scale n k) (le_of_add_le_left (extend_upper hn hf hg m))
    have h₂ := Nat.mul_le_mul_right (2*(n-m)) ih
    rw [mul_right_comm (q n (m+1)),q_rec]
    nlinarith only [h,h₂]

end Save

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}

omit [Fintype G] [DecidableEq G] in
theorem solve (d : Bool) (g y x : G) : op d y x = g ↔ y = partner d g x := by
  unfold op partner
  cases d <;> simp [mul_inv_eq_iff_eq_mul,eq_mul_inv_iff_mul_eq]

omit [Fintype G] [DecidableEq G] in
theorem partner_inj (d : Bool) (g : G) : Function.Injective (partner d g) := by
  intro a b h
  cases d <;> simpa [partner] using h

def back (d : Bool) (g x : G) := if d then g⁻¹*x else x⁻¹*g

omit [Fintype G] [DecidableEq G] in
theorem left (d : Bool) (g x : G) : back d g (partner d g x) = x := by
  cases d <;> simp [partner,back,mul_assoc]

omit [Fintype G] [DecidableEq G] in
theorem right (d : Bool) (g x : G) : partner d g (back d g x) = x := by
  cases d <;> simp [partner,back]

theorem valid_eq (d : Bool) (g : G) (m : ℕ) :
    misses (op d) g m = valid (partner d g) m := by
  ext A
  simp only [misses,valid,mem_filter,mem_image₂,solve]
  grind

theorem save_eq (d : Bool) (g : G) (m : ℕ) :
    misses (op d) g m = Save.sets (partner d g) (back d g) m := by
  rw [valid_eq,Save.sets]
  symm
  apply inter_eq_left.mpr
  intro A h
  obtain ⟨ha,hb⟩ := (mem_valid _ _ _).mp h
  refine (mem_valid _ _ _).mpr ⟨ha,fun x hx ht => hb _ ht ?_⟩
  rw [right]
  exact hx

theorem retained_properties (d : Bool) (g : G) (hg : g ∈ retained G d) :
    Function.Involutive (partner d g) := by
  cases d
  · simp [retained] at hg
    intro x
    simp [partner,← mul_assoc]; rw [hg]; simp
  · simp [retained] at hg
    intro x; simp [partner,← mul_assoc,hg.2]

variable {m k : ℕ}

theorem residual (hn : Fintype.card G = 2*n) (hpos : 0 < m) (hk : 24*k ≤ n) (hm : 2*k ≤ m)
    (d : Bool) {g : G} (hg : g ∉ retained G d) :
    (misses (op d) g m).card * scale n k ≤ q n m * rem n k := by
  by_cases hi : d = true ∧ g = 1
  · obtain ⟨rfl,rfl⟩ := hi
    have he : misses (op true) (1 : G) m = ∅ := by
      rw [valid_eq]
      apply eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨h,h'⟩ := (mem_valid _ _ _).mp ha
      obtain ⟨x,hx⟩ := card_pos.mp (h.symm ▸ hpos : 0 < A.card)
      exact h' x hx (by simpa [partner] using hx)
    simp [he]
  let f := partner d g
  let B := univ.filter fun x => f (f x) ≠ x
  rw [save_eq]
  apply Save.saving hn (partner_inj d g) (Function.LeftInverse.injective (right d g)) _ hk hm
  have he : B ⊆ Save.eligible f (back d g) := by
    intro x hx
    have hu : f (f x) ≠ x := (mem_filter.mp hx).2
    have ht : f (back d g x) = x := right d g x
    apply mem_filter.mpr
    exact ⟨mem_univ _,by grind⟩
  apply le_trans _ (card_le_card he)
  cases d
  · have he : B = univ.filter fun x => g*x ≠ x*g := by
      ext x
      simp [B,f,partner,← mul_assoc,mul_inv_eq_iff_eq_mul]
    have hx : ∃ a : G, g*a ≠ a*g := by
      by_contra! h
      exact hg (by simp [retained,h])
    obtain ⟨a,ha⟩ := hx
    let C := univ.filter fun x => g*x = x*g
    have hs : C.image (a * ·) ⊆ B := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [he,mem_filter]
      refine ⟨mem_univ _,fun h => ha (mul_right_cancel (b := y) ?_)⟩
      rw [mul_assoc,h,mul_assoc,mul_assoc,(mem_filter.mp hy).2]
    have hh := card_le_card hs
    rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel h)] at hh
    have hsum := card_filter_add_card_filter_not (s := univ) (fun x : G => g*x = x*g)
    rw [card_univ,hn] at hsum
    rw [he] at hh ⊢
    unfold C at hh
    simp only [ne_eq] at hh ⊢
    omega
  · have hne : g ≠ 1 := by exact fun h => hi ⟨rfl,h⟩
    have hh : g*g ≠ 1 := by intro h; exact hg (by simp [retained,h,hne])
    have he : B = univ := by ext; simp [B,f,partner,← mul_assoc,hh]
    rw [he,card_univ,hn]; omega
theorem bernoulli (a b j : ℕ) : a^j * (a+j*b) ≤ a * (a+b)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    have h := Nat.mul_le_mul_right (a+b) ih
    nlinarith only [h,Nat.zero_le (a^j * j * b^2)]

theorem dyadic {p : ℕ} (hn : 0 < n) (hk : 24*k ≤ n) (hp : 8*n*p ≤ k^2) :
    2^p * rem n k ≤ scale n k := by
  by_cases hz : k = 0
  · subst k
    have h : p = 0 := by
      by_contra! h
      have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) hn) (Nat.pos_of_ne_zero h)
      simp at hp; omega
    simp [h,rem,scale]
  let b := 8*n / k
  let a := 8*n-k
  have ha : 0 < a := by omega
  have hb : a ≤ b*k := by
    have h := Nat.mod_lt (8*n) (Nat.pos_of_ne_zero hz)
    have h' := Nat.div_add_mod (8*n) k
    rw [mul_comm k] at h'
    unfold b a; omega
  have h₁ : 2*a^b ≤ (8*n)^b := by
    have h := bernoulli a k b
    rw [show a+k = 8*n by omega] at h
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [h,Nat.mul_le_mul_left (a^b) hb]
  have h₂ : b*p ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
    have h := Nat.mul_le_mul_right p (Nat.div_mul_le_self (8*n) k)
    unfold b
    nlinarith only [h,hp]
  have h₃ := Nat.pow_le_pow_left h₁ p
  rw [mul_pow,← pow_mul,← pow_mul] at h₃
  have h₄ := Nat.mul_le_mul h₃ (Nat.pow_le_pow_left (show a ≤ 8*n by omega) (k-b*p))
  rw [mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le h₂] at h₄
  exact h₄

theorem matching (d : Bool) {g : G} (hg : g ∈ labels G d) :
    Function.Involutive (partner d g) ∧ ∀ x, partner d g x ≠ x := by
  cases d
  · have hh := mem_filter.mp (show g ∈ (retained G false).filter fun y => ∀ x, x*x ≠ y from hg)
    refine ⟨retained_properties _ _ hh.1,?_⟩
    intro x h
    exact hh.2 x ((solve false g x x).mpr h.symm)
  · have hh : g ∈ retained G true := hg
    refine ⟨retained_properties _ _ hh,?_⟩
    simp [retained] at hh
    simp [partner,hh.1]

omit [Fintype G] [DecidableEq G] in
theorem different (d : Bool) {g h : G} (hne : g ≠ h) (x : G) :
    partner d g x ≠ partner d h x := by
  cases d <;> simp [partner,hne]

theorem misses_card (hn : Fintype.card G = 2*n) (m : ℕ) (d : Bool) {g : G}
    (hg : g ∈ labels G d) : (misses (op d) g m).card = q n m := by
  obtain ⟨hi,hf⟩ := matching _ hg
  have he : moved (partner d g) = univ := by ext; simp [moved,hf]
  rw [valid_eq,count hi (N := n) (by rw [he,card_univ,hn])]; rfl

theorem events_sum (hn : Fintype.card G = 2*n) (m : ℕ) (d : Bool) :
    (∑ A ∈ (univ : Finset G).powersetCard m, (events A d).card) = (labels G d).card * q n m := by
  simp only [events,card_filter]
  rw [sum_comm]
  have h (g : G) (hg : g ∈ labels G d) :
      (∑ A ∈ (univ : Finset G).powersetCard m, if g ∉ image₂ (op d) A A then 1 else 0) =
      q n m := by
    rw [← misses_card hn m d hg,← sum_filter]
    simp [misses]
  exact (sum_congr rfl h).trans (by simp)

theorem event_mem (d : Bool) {g : G} (hg : g ∈ labels G d) {A : Finset G}
    (ha : A ∈ (univ : Finset G).powersetCard m) :
    g ∈ events A d ↔ A ∈ valid (partner d g) m := by
  rw [← valid_eq]
  simp only [events,misses,mem_filter,ha,hg,true_and]

theorem delta_ge (A : Finset G) :
    X A - (W A : ℤ) ≤ (image₂ (op false) A A).card - ((image₂ (op true) A A).card : ℤ) := by
  let lost := fun d => univ.filter fun g => g ∉ image₂ (op d) A A
  have h (d : Bool) : (image₂ (op d) A A).card + (lost d).card = Fintype.card G := by
    simpa only [lost,filter_mem_eq_inter,univ_inter,card_univ] using card_filter_add_card_filter_not (s := univ) (fun x => x ∈ image₂ (op d) A A)
  have h₁ : (events A true).card ≤ (lost true).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have h₂ : (events A false).card + W A = (lost false).card := by
    let F := univ.filter fun g => g ∉ labels G false ∧ g ∉ image₂ (op false) A A
    have hd : Disjoint (events A false) F := by
      rw [disjoint_left]; intro g hg hf
      exact (mem_filter.mp hf).2.1 (mem_filter.mp hg).1
    have he : events A false ∪ F = lost false := by
      ext g; simp [events,F,lost]; tauto
    rw [← he,card_union_of_disjoint hd]; rfl
  unfold X
  have := h true
  have := h false
  omega

theorem card_D (K : Type) [Fintype K] : Fintype.card (D K) = 2 * Fintype.card K := by
  rw [← Fintype.card_congr (equivD K),Fintype.card_prod,Fintype.card_bool]

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

def J (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  univ.filter fun x : K => x = -x

def rooted (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  (J K).filter fun x => ∃ y : K, y+y = x

theorem torsion (he : ∃ a : K, a ≠ -a) : 2 * (J K).card ≤ Fintype.card K := by
  obtain ⟨a,ha⟩ := he
  let f (x : K) := x + a
  have hd : Disjoint (J K) ((J K).image f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
    have h := (mem_filter.mp hx).2
    change y + a = -(y + a) at h
    rw [neg_add,← (mem_filter.mp hyy).2] at h
    exact ha (add_left_cancel h)
  have hinj : Function.Injective f := fun _ _ h => add_right_cancel h
  have hh := card_le_univ (J K ∪ (J K).image f)
  rw [card_union_of_disjoint hd,card_image_of_injective _ hinj] at hh
  omega

theorem rooted_size : (rooted K).card ≤ (Fintype.card K).sqrt := by
  classical
  let T := rooted K
  have h (x : ↥T) : ∃ y, y+y = x.val := (mem_filter.mp x.property).2
  choose f hf using h
  let e (p : ↥T × ↥T) := f p.1 + p.2.val
  have hs (p : ↥T × ↥T) : e p + e p = p.1.val := by
    have ht := (mem_filter.mp (mem_filter.mp p.2.property).1).2
    have hh : p.2.val + p.2.val = 0 := (congrArg (· + p.2.val) ht).trans (neg_add_cancel _)
    unfold e
    rw [add_add_add_comm,hh,add_zero,hf]
  have hi : Function.Injective e := by
    intro a b he
    have hx : a.1 = b.1 := Subtype.ext (by rw [← hs a,he,hs])
    refine Prod.ext hx (Subtype.ext ?_)
    unfold e at he
    rw [hx] at he
    exact add_left_cancel he
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_coe] at hh
  exact Nat.le_sqrt.mpr hh

theorem center_axis (he : ∃ x : K, x ≠ -x) {g : D K} (hg : g ∈ retained (D K) false) :
    ∃ x ∈ J K, g = D.mk false x := by
  simp [retained] at hg
  obtain ⟨x,hx⟩ := he
  obtain ⟨s,y⟩ := g
  cases s
  · have h := hg (D.mk true 0)
    change D.mk true (y+0) = D.mk true (0-y) at h
    simp at h
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · have h := hg (D.mk false x)
    change D.mk true (y-x) = D.mk true (x+y) at h
    simp [sub_eq_add_neg,add_comm x y] at h
    exact (hx h.symm).elim

theorem label_counts (he : ∃ x : K, x ≠ -x) :
    3 * (labels (D K) false).card ≤ (labels (D K) true).card ∧
    Fintype.card K + (labels (D K) false).card ≤ (labels (D K) true).card := by
  let R := fun x : K => D.mk false x
  let F := fun x : K => D.mk true x
  let J' := (J K).erase 0
  have hs : (labels (D K) false) ⊆ J'.image R := by
    intro g hg
    obtain ⟨hg,hx⟩ := mem_filter.mp (show g ∈ (retained (D K) false).filter fun y => ∀ x, x*x ≠ y from hg)
    obtain ⟨x,hj,rfl⟩ := center_axis he hg
    have hn : x ≠ 0 := by rintro rfl; exact hx 1 (one_mul 1)
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,hj⟩,rfl⟩
  have ht : J'.image R ∪ univ.image F ⊆ labels (D K) true := by
    intro g hg
    change g ∈ retained (D K) true
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      obtain ⟨hn,hj⟩ := mem_erase.mp hx
      have h := (mem_filter.mp hj).2
      have hh : x+x = 0 := (congrArg (· + x) h).trans (neg_add_cancel _)
      simp [retained,R,dmul,done,hn,hh]
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hg
      simp [retained,F,dmul,done]
  have hd : Disjoint (J'.image R) (univ.image F) := by
    rw [disjoint_left]
    intro g hg hh
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    simp [R,F] at hh
  have h₁ := (card_le_card hs).trans card_image_le
  have h₂ := card_le_card ht
  rw [card_union_of_disjoint hd,card_image_of_injective _ (by intro x y h; exact congrArg D.axis h),
    card_image_of_injective _ (by intro x y h; exact congrArg D.axis h),card_univ] at h₂
  have hj : J'.card ≤ (J K).card := card_le_card (erase_subset _ _)
  have h := torsion he
  omega

def exceptions (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  retained G false \ labels G false

theorem exception_size (he : ∃ x : K, x ≠ -x) :
    (exceptions (D K)).card ≤ (Fintype.card K).sqrt := by
  have hs : exceptions (D K) ⊆ (rooted K).image (D.mk false) := by
    intro g hg
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hg
    obtain ⟨x,hx,rfl⟩ := center_axis he ha
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    by_contra! hh
    apply hb
    simp only [labels,Bool.false_eq_true,ite_false,mem_filter,ha,true_and]
    rintro ⟨s,y⟩
    cases s
    · simp [dmul,hh]
    · have hn := hh 0
      simp [dmul] at hn ⊢
      exact hn
  exact (card_le_card hs).trans (card_image_le.trans rooted_size)

theorem miss_le (hn : Fintype.card G = 2*n) (m : ℕ) (d : Bool) (g : G) :
    (misses (op d) g m).card ≤ q n m := by
  rw [save_eq]
  exact Save.basic hn (partner_inj d g) (Function.LeftInverse.injective (right d g)) m

theorem W_total (hn : Fintype.card G = 2*n) (hpos : 0 < m) (hk : 24*k ≤ n) (hm : 2*k ≤ m) :
    (∑ A ∈ (univ : Finset G).powersetCard m, W A) * scale n k ≤
      (2*n * rem n k + (exceptions G).card * scale n k) * q n m := by
  let S := (univ : Finset G).powersetCard m
  have h (g : G) :
      (∑ A ∈ S, if g ∉ labels G false ∧ g ∉ image₂ (op false) A A then 1 else 0) * scale n k ≤
      q n m * rem n k + (if g ∈ exceptions G then q n m * scale n k else 0) := by
    by_cases hg : g ∈ labels G false
    · simp [hg]
    simp only [hg,not_false_eq_true,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    by_cases hc : g ∈ retained G false
    · rw [ite_eq_left (show g ∈ exceptions G from mem_sdiff.mpr ⟨hc,hg⟩)]
      exact (Nat.mul_le_mul_right _ (miss_le hn m false g)).trans (Nat.le_add_left _ _)
    · exact (residual hn hpos hk hm false hc).trans (Nat.le_add_right _ _)
  simp only [W,card_filter]
  rw [sum_comm,sum_mul]
  apply (sum_le_sum (s := univ) (fun g _ => h g)).trans
  rw [sum_add_distrib,← sum_filter]
  simp [hn]
  ring_nf
  exact le_rfl

theorem W_sum (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (hpos : 0 < m) (hk : 24*k ≤ n) (hm : 2*k ≤ m) :
    (∑ A ∈ (univ : Finset (D K)).powersetCard m, W A) * scale n k ≤
      (2*n * rem n k + n.sqrt * scale n k) * q n m := by
  subst n
  exact (W_total (card_D K) hpos hk hm).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (exception_size he)) _))

end CriticalGroups

noncomputable section
namespace RegularAvoidance
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

def Regular (B : α → Finset α) (d : ℕ) :=
  (∀ x, x ∉ B x) ∧ (∀ x y, y ∈ B x ↔ x ∈ B y) ∧ (∀ x, #(B x)=d)

def Bounded (B : α → Finset α) (d : ℕ) :=
  (∀ x, x ∉ B x) ∧ (∀ x y, y ∈ B x ↔ x ∈ B y) ∧ (∀ x, #(B x) ≤ d)

def valid (B : α → Finset α) (m : ℕ) := ((univ : Finset α).powersetCard m).filter
  fun A => ∀ x ∈ A, ∀ y ∈ A, y ∉ B x

def prob (B : α → Finset α) (m : ℕ) : ℝ :=
  (valid B m).card / ((Fintype.card α).choose m : ℝ)

def lead (N d m : ℕ) : ℝ := -(d:ℝ)*m*((m:ℝ)-1)/(2*N)
def err (N d m : ℕ) : ℝ := 4*((d:ℝ)+1)^2*m^3/N^2

def Claim : Prop := ∀ {V : Type} [DecidableEq V] [Fintype V] (B : V → Finset V) (d m : ℕ),
  let N := Fintype.card V
  0 < N → 2*(d+1)*m ≤ N →
    (Bounded B d → Real.exp (lead N d m - err N d m) ≤ prob B m) ∧
    (Regular B d → prob B m ≤ Real.exp (lead N d m + err N d m))

end RegularAvoidance

namespace RegularAvoidance
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {B : α → Finset α} {d : ℕ}

omit [DecidableEq α] [Fintype α] in
private theorem bounded (h : Regular B d) : Bounded B d :=
  ⟨h.1,h.2.1,fun x => (h.2.2 x).le⟩

private def hood (B : α → Finset α) (A : Finset α) := A.biUnion B
private def free (B : α → Finset α) (A : Finset α) := univ \ (A ∪ hood B A)
private def overlap (B : α → Finset α) (A : Finset α) (x : α) := #(B x ∩ hood B A)

omit [Fintype α] in
private theorem union_bound (h : Bounded B d) (A : Finset α) : #(hood B A) ≤ #A*d := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun x _ => h.2.2 x)).trans_eq (by simp)

omit [Fintype α] in
private theorem excess (h : Regular B d) (A : Finset α) :
    #A*d ≤ #(hood B A) + ∑ x ∈ A, overlap B (A.erase x) x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have t : ∑ y ∈ A, overlap B (A.erase y) y ≤ ∑ y ∈ A, overlap B ((insert x A).erase y) y := by
      apply sum_le_sum
      intro y hy
      apply card_le_card
      apply inter_subset_inter (Subset.refl _)
      intro z hz
      obtain ⟨w,hw,hz⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨w,erase_subset_erase _ (subset_insert x A) hw,hz⟩
    have e := card_union_add_card_inter (B x) (hood B A)
    rw [h.2.2] at e
    rw [card_insert_of_notMem hx,Nat.add_mul,one_mul,sum_insert hx,erase_insert hx,
      show hood B (insert x A) = B x ∪ hood B A by simp [hood],overlap]
    omega

private theorem over_bound (h : Regular B d) (A : Finset α) :
    ∑ x, overlap B A x ≤ #A*d*d := by
  have e (x : α) : overlap B A x = ∑ y ∈ hood B A, if y ∈ B x then 1 else 0 := by
    rw [overlap,inter_comm,←sum_filter,filter_mem_eq_inter,sum_const];simp
  simp_rw [e]
  rw [sum_comm]
  have b (y : α) : ∑ x, (if y ∈ B x then 1 else 0) = d := by
    simp_rw [show ∀ x, y ∈ B x ↔ x ∈ B y from fun x => h.2.1 x y]
    simp [h.2.2]
  simp_rw [b]
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (union_bound (bounded h) A)

private theorem mem {A : Finset α} {m : ℕ} : A ∈ valid B m ↔
    #A=m ∧ ∀ x ∈ A, ∀ y ∈ A, y ∉ B x := by simp [valid]

private theorem size {m : ℕ} {A : Finset α} (ha : A ∈ valid B m) :
    #(free B A) + #(hood B A) + m = Fintype.card α := by
  obtain ⟨a,b⟩ := mem.mp ha
  have d : Disjoint A (hood B A) := by
    apply disjoint_left.mpr
    intro x hx c
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp c
    exact b y hy x hx he
  have l := card_le_univ (A ∪ hood B A)
  rw [free,card_sdiff_of_subset (subset_univ _),card_univ]
  rw [card_union_of_disjoint d] at *
  omega

private theorem extend (h : Bounded B d) {m : ℕ} {A : Finset α} {x : α}
    (ha : A ∈ valid B m) (hx : x ∈ free B A) :
    insert x A ∈ valid B (m+1) ∧ x ∉ A := by
  obtain ⟨a,b⟩ := mem.mp ha
  have c := (mem_sdiff.mp hx).2
  have ne : x ∉ A := fun h => c (mem_union_left _ h)
  refine ⟨mem.mpr ⟨by simp [a,ne],?_⟩,ne⟩
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|hy1 <;> rcases mem_insert.mp hz with rfl|hz
  · exact h.1 _
  · exact fun e => c (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,(h.2.1 _ _).mp e⟩))
  · exact fun e => c (mem_union_right _ (mem_biUnion.mpr ⟨y,hy1,e⟩))
  · exact b _ hy1 _ hz

private theorem shrink {m : ℕ} {A : Finset α} {x : α}
    (ha : A ∈ valid B (m+1)) (hx : x ∈ A) :
    A.erase x ∈ valid B m ∧ x ∈ free B (A.erase x) := by
  obtain ⟨a,b⟩ := mem.mp ha
  refine ⟨mem.mpr ⟨by rw [card_erase_of_mem hx,a];omega,?_⟩,?_⟩
  · exact fun y hy z hz => b _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz)
  · refine mem_sdiff.mpr ⟨mem_univ _,fun e => ?_⟩
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp ((mem_union.mp e).resolve_left (notMem_erase _ _))
    exact b _ (mem_of_mem_erase hy) _ hx h

private theorem exchange (h : Bounded B d) (m : ℕ) (w : Finset α → α → ℕ) :
    (∑ A ∈ valid B m, ∑ x ∈ free B A, w A x) =
    ∑ A ∈ valid B (m+1), ∑ x ∈ A, w (A.erase x) x := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨(extend h a b).1,mem_insert_self _ _⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr (shrink a b)
  · rintro ⟨A,x⟩ hp
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    simp [erase_insert (extend h a b).2]
  · rintro ⟨A,x⟩ hp
    have hx : x ∈ A := (mem_sigma.mp hp).2
    simp [hx]
  · rintro ⟨A,x⟩ hp
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    simp [erase_insert (extend h a b).2]

private def cost (B : α → Finset α) (m : ℕ) :=
  ∑ A ∈ valid B m, ∑ x ∈ A, overlap B (A.erase x) x

private theorem free_sum (h : Bounded B d) (m : ℕ) :
    ∑ A ∈ valid B m, #(free B A) = #(valid B (m+1))*(m+1) := by
  have e := exchange h m (fun _ _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [sum_congr (s₁:=valid B (m+1)) rfl (fun A ha => (mem.mp ha).1),sum_const,smul_eq_mul] at e
  exact e

private theorem recur_low (h : Bounded B d) (m : ℕ) :
    #(valid B m)*Fintype.card α ≤ #(valid B (m+1))*(m+1) + #(valid B m)*((d+1)*m) := by
  rw [←free_sum h,←smul_eq_mul (a:=#(valid B m)),←sum_const,←smul_eq_mul (a:=#(valid B m)),←sum_const,
    ←sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have t := size ha
  have a := union_bound h A
  rw [(mem.mp ha).1,mul_comm] at a
  rw [Nat.add_mul,one_mul];omega

private theorem recur_high (h : Regular B d) (m : ℕ) :
    #(valid B (m+1))*(m+1) + #(valid B m)*((d+1)*m) ≤ #(valid B m)*Fintype.card α + cost B m := by
  unfold cost
  rw [←free_sum (bounded h),←smul_eq_mul (a:=#(valid B m)),←sum_const,←smul_eq_mul (a:=#(valid B m)),←sum_const,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have t := size ha
  have a := excess h A
  rw [(mem.mp ha).1,mul_comm] at a
  rw [Nat.add_mul,one_mul];omega

private theorem cost_bound (h : Regular B d) (m : ℕ)
    (hm : 2*(d+1)*m ≤ Fintype.card α) :
    cost B m * Fintype.card α ≤ #(valid B m) * (2*d^2*m^2) := by
  cases m with
  | zero =>
    have e : cost B 0 = 0 := by
      apply sum_eq_zero
      intro A ha
      rw [card_eq_zero.mp (mem.mp ha).1,sum_empty]
    simp [e]
  | succ m =>
    have ce : cost B (m+1) ≤ #(valid B m)*(m*d*d) := by
      unfold cost
      rw [←exchange (bounded h) m (overlap B)]
      apply (sum_le_sum (fun A ha => (sum_le_sum_of_subset (subset_univ _)).trans (over_bound h A))).trans
      rw [sum_congr (s₁:=valid B m) rfl (fun A ha => show #A*d*d = m*d*d by rw [(mem.mp ha).1]),
        sum_const,smul_eq_mul]
    have re := recur_low (bounded h) m
    have le : #(valid B m)*Fintype.card α ≤ 2*(#(valid B (m+1))*(m+1)) := by
      have hh := Nat.mul_le_mul_left #(valid B m)
        (show 2*((d+1)*m) ≤ Fintype.card α by rw [←mul_assoc];rw [Nat.mul_succ] at hm;omega)
      rw [mul_left_comm] at hh;omega
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ ce
      _ = #(valid B m)*Fintype.card α*(m*d*d) := by ring
      _ ≤ _ := Nat.mul_le_mul le (Nat.mul_le_mul_right d (Nat.mul_le_mul_right d (Nat.le_succ m)))
      _ = _ := by simp only [Nat.succ_eq_add_one];ring

private theorem low_real {N k d : ℝ} (hn : 0 < N) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hm : 2*(d+1)*k ≤ N) :
    Real.exp (-d*k/N - 4*(d+1)^2*k^2/N^2) * (N-k) ≤ N - (d+1)*k := by
  have a : 0 < N-(d+1)*k := by linarith
  have b : 0 < N-k := by nlinarith
  have e : d*k/(N-(d+1)*k) ≤ d*k/N + 4*(d+1)^2*k^2/N^2 := by
    have w : d*k*((d+1)*k) ≤ 2*(d+1)^2*k^2 := by
      nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ (d+1)*(d+2) by positivity)]
    rw [div_le_iff₀ a]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm ((show 0 ≤ 2*(d+1)^2*k^2 by positivity)),
      mul_le_mul_of_nonneg_left w hn.le]
  have e' := (Real.add_one_le_exp (d*k/(N-(d+1)*k))).trans (Real.exp_le_exp.mpr e)
  rw [show -d*k/N - 4*(d+1)^2*k^2/N^2 = -(d*k/N + 4*(d+1)^2*k^2/N^2) by ring,
    Real.exp_neg,inv_mul_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right e' a.le)
  rw [add_mul,div_mul_cancel₀ _ a.ne'];linarith

private theorem high_real {N k d : ℝ} (hn : 0 < N) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hm : 2*(d+1)*k ≤ N) :
    N-(d+1)*k + 2*d^2*k^2/N ≤ Real.exp (-d*k/N + 4*(d+1)^2*k^2/N^2) * (N-k) := by
  have a : 2*k ≤ N := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith : 0 ≤ N-k))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 2*(d+1)^2*k^2 by positivity),
    show 0 ≤ N*k^2*(5*d+2) by positivity]

private theorem ratio (B : α → Finset α) (k : ℕ) (hk : k < Fintype.card α) :
    prob B (k+1) * (((Fintype.card α).choose k : ℝ)*(Fintype.card α-k)) =
      (#(valid B (k+1)) : ℝ)*(k+1) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (Fintype.card α) k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_add,Nat.cast_one] at e
  rw [←e,prob,←mul_assoc,div_mul_cancel₀]
  exact_mod_cast (Nat.choose_pos hk).ne'

private theorem step_lo (h : Bounded B d) (k : ℕ) (hn : 0 < Fintype.card α)
    (hm : 2*(d+1)*(k+1) ≤ Fintype.card α) :
    let N : ℝ := Fintype.card α
    prob B k * Real.exp (-(d:ℝ)*k/N - 4*((d:ℝ)+1)^2*k^2/N^2) ≤ prob B (k+1) := by
  intro N
  have hk : k < Fintype.card α := by nlinarith
  have cn : (0:ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hk.le
  have cn' : 0 < N-k := sub_pos.mpr (by unfold N;exact_mod_cast hk)
  have m : (2:ℝ)*(d+1)*k ≤ N := by
    unfold N;exact_mod_cast (show 2*(d+1)*k ≤ Fintype.card α by rw [Nat.mul_succ] at hm;omega)
  have a := low_real (by unfold N;exact_mod_cast hn : (0:ℝ)<N) (Nat.cast_nonneg k) (Nat.cast_nonneg d) m
  apply le_of_mul_le_mul_right _ (mul_pos cn cn')
  rw [ratio B k hk,prob, mul_mul_mul_comm,div_mul_cancel₀ _ cn.ne']
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans
  rw [mul_sub,sub_le_iff_le_add]
  unfold N;exact_mod_cast recur_low h k

private theorem step_hi (h : Regular B d) (k : ℕ) (hn : 0 < Fintype.card α)
    (hm : 2*(d+1)*(k+1) ≤ Fintype.card α) :
    let N : ℝ := Fintype.card α
    prob B (k+1) ≤ prob B k * Real.exp (-(d:ℝ)*k/N + 4*((d:ℝ)+1)^2*k^2/N^2) := by
  intro N
  have hk : k < Fintype.card α := by nlinarith
  have cn : (0:ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hk.le
  have cn' : 0 < N-k := sub_pos.mpr (by unfold N;exact_mod_cast hk)
  have hk' : 2*(d+1)*k ≤ Fintype.card α := by rw [Nat.mul_succ] at hm;omega
  have m : (2:ℝ)*(d+1)*k ≤ N := by unfold N;exact_mod_cast hk'
  have hn' : 0 < N := by unfold N;exact_mod_cast hn
  have a := high_real hn' (Nat.cast_nonneg k) (Nat.cast_nonneg d) m
  apply le_of_mul_le_mul_right _ (mul_pos cn cn')
  rw [ratio B k hk,prob,mul_mul_mul_comm,div_mul_cancel₀ _ cn.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
  rw [mul_add (↑(#(valid B k)) : ℝ),mul_sub,←mul_div_assoc]
  refine le_trans ?_ (add_le_add_right (show (cost B k : ℝ) ≤ _ from ?_) _)
  · rw [sub_add_eq_add_sub,le_sub_iff_add_le]
    unfold N;exact_mod_cast recur_high h k
  · rw [le_div_iff₀ hn']
    unfold N;exact_mod_cast cost_bound h k hk'

private theorem zero (B : α → Finset α) : prob B 0 = 1 := by
  have e : valid B 0 = {∅} := by
    ext A;rw [mem,card_eq_zero,mem_singleton]
    constructor
    · exact And.left
    · intro h; simp [h]
  simp [prob,e]

private theorem inc (N d k : ℕ) :
    lead N d (k+1) = lead N d k + (-(d:ℝ)*k/N) ∧
    err N d k + 4*((d:ℝ)+1)^2*k^2/N^2 ≤ err N d (k+1) := by
  unfold lead err
  push_cast
  constructor
  · ring
  · rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]

theorem lower (h : Bounded B d) (m : ℕ) (hn : 0 < Fintype.card α)
    (hm : 2*(d+1)*m ≤ Fintype.card α) :
    Real.exp (lead (Fintype.card α) d m - err (Fintype.card α) d m) ≤ prob B m := by
  induction m with
  | zero => simp [zero,lead,err]
  | succ m ih =>
    apply le_trans _ (step_lo h m hn hm)
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by rw [Nat.mul_succ] at hm;omega)) (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.exp_le_exp]
    rw [(inc _ _ m).1];linarith [(inc (Fintype.card α) d m).2]

theorem bounds (h : Regular B d) (m : ℕ) (hn : 0 < Fintype.card α)
    (hm : 2*(d+1)*m ≤ Fintype.card α) :
    Real.exp (lead (Fintype.card α) d m - err (Fintype.card α) d m) ≤ prob B m ∧
    prob B m ≤ Real.exp (lead (Fintype.card α) d m + err (Fintype.card α) d m) := by
  refine ⟨lower (bounded h) m hn hm,?_⟩
  induction m with
  | zero => simp [zero,lead,err]
  | succ m ih =>
    apply (step_hi h m hn hm).trans
    apply (mul_le_mul_of_nonneg_right (ih (by rw [Nat.mul_succ] at hm;omega)) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    rw [(inc _ _ m).1];linarith [(inc (Fintype.card α) d m).2]

theorem claim : Claim := by
  intro V _ _ B d m N hn hm
  exact ⟨fun h => lower h m hn hm,fun h => (bounds h m hn hm).2⟩

end RegularAvoidance
end

namespace SignCriterion
noncomputable section
open Finset
variable {Ω ι : Type}

def avg (S : Finset Ω) (f : Ω → ℝ) := (∑ x ∈ S, f x) / S.card

def balance (u : ℤ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0

theorem poly {x y w : ℤ} (hw : 0 ≤ w) (hy : x-w ≤ y) :
    5*(x:ℝ) - x^2 - 12*(w:ℝ) ≤ 6*balance y := by
  have bound : 5*x - x^2 ≤ 6 := by
    rcases (show x ≤ 2 ∨ 3 ≤ x by omega) with a|a
    · nlinarith [mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 3-x by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x-3 by omega)]
  unfold balance
  split
  · exact_mod_cast (show 5*x-x^2-12*w ≤ 6*1 by omega)
  · split
    · have h : 5*x-x^2-12*w ≤ 6*(-1) := by
        by_cases h : w=0
        · have : x ≤ -1 := by omega
          nlinarith [mul_nonneg (show 0 ≤ -1-x by omega) (show 0 ≤ 6-x by omega)]
        · omega
      exact_mod_cast h
    · have h : 5*x-x^2-12*w ≤ 6*0 := by nlinarith [sq_nonneg x]
      exact_mod_cast h

theorem quad {x y w : ℤ} (hw : 0 ≤ w) (hy : x-w ≤ y) {a : ℝ} (ha : 0 < a) :
    4*a*x - (x:ℝ)^2 - 2*a^2 - 4*a*w ≤ 2*a^2*balance y := by
  have z : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  unfold balance
  split
  · nlinarith [sq_nonneg ((x:ℝ)-2*a)]
  · have e : (x:ℝ) ≤ w := by exact_mod_cast (show x ≤ w by omega)
    split <;> nlinarith [sq_nonneg (x:ℝ)]

theorem sign {S : Finset Ω} (hs : S.Nonempty) (x w y : Ω → ℤ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hy : ∀ i ∈ S, x i-w i ≤ y i)
    {a : ℝ} (pos : 0 < a) (first : avg S (fun i => x i) = a)
    (second : avg S (fun i => (x i : ℝ)^2) ≤ 2*a + 11/10*a^2)
    (noise : avg S (fun i => w i) ≤ a/100) :
    0 < ∑ i ∈ S, balance (y i) := by
  have h : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  unfold avg at first second noise
  rw [div_eq_iff h.ne'] at first
  rw [div_le_iff₀ h] at second noise
  by_cases small : a ≤ 5/2
  · have t := sum_le_sum (s:=S) fun i hi => poly (hw i hi) (hy i hi)
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at t
    have b := mul_le_mul_of_nonneg_right small (mul_nonneg pos.le h.le)
    linarith [mul_pos pos h]
  · have t := sum_le_sum (s:=S) fun i hi => quad (hw i hi) (hy i hi) pos
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_const,nsmul_eq_mul] at t
    apply pos_of_mul_pos_right _ (show 0 ≤ 2*a^2 by positivity)
    have b := mul_lt_mul_of_pos_right (lt_of_not_ge small) (mul_pos pos h)
    rw [first, ← mul_sum] at t
    linarith [mul_le_mul_of_nonneg_left noise pos.le,mul_pos pos h]

def total (L : Finset ι) (f : ι → Ω → ℝ) (x : Ω) := ∑ i ∈ L, f i x

theorem divide (T : Finset ι) (f : ι → ℝ) (d : ℝ) : (∑ i ∈ T, f i) / d = ∑ i ∈ T, f i / d := by
  simp only [div_eq_mul_inv,sum_mul]

theorem first {S : Finset Ω} {L : Finset ι} {f : ι → Ω → ℝ} {p : ℝ}
    (h : ∀ i ∈ L, avg S (f i) = p) : avg S (total L f) = L.card*p := by
  unfold avg total
  rw [sum_comm,divide]
  exact (sum_congr rfl h).trans (by rw [sum_const,nsmul_eq_mul])

theorem second {S : Finset Ω} {L : Finset ι} {f : ι → Ω → ℝ} {p : ℝ}
    (h : ∀ i ∈ L, avg S (fun x => (f i x)^2) = p)
    (h₂ : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → avg S (fun x => f i x * f j x) ≤ (41/40)*p^2) :
    avg S (fun x => (total L f x)^2) ≤ L.card*p + L.card^2*((41/40)*p^2) := by
  classical
  unfold avg total
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,divide]
  have t (i : ι) (hi : i ∈ L) :
      (∑ x ∈ S, ∑ j ∈ L, f i x * f j x) / S.card ≤ p + L.card*((41/40)*p^2) := by
    rw [sum_comm,divide]
    calc
      _ ≤ ∑ j ∈ L, ((if j = i then p else 0) + 41/40*p^2) := by
        apply sum_le_sum
        intro j hj
        by_cases ne : j=i
        · subst j
          rw [ite_eq_left rfl,show (∑ x ∈ S, f i x*f i x)/(S.card:ℝ) = p by
            simpa [avg,sq] using h i hi]
          exact le_add_of_nonneg_right (by positivity)
        · rw [ite_eq_right ne,zero_add]
          exact h₂ i hi j hj (Ne.symm ne)
      _ = _ := by simp [sum_add_distrib,hi]
  apply (sum_le_sum t).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem cross {S : Finset Ω} {L R : Finset ι} {f g : ι → Ω → ℝ} {p : ℝ}
    (h : ∀ i ∈ L, ∀ j ∈ R, 39/40*p^2 ≤ avg S (fun x => f i x*g j x)) :
    L.card*R.card*(39/40*p^2) ≤ avg S (fun x => total L f x * total R g x) := by
  unfold avg total
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm,divide]
  calc
    _ = ∑ _i ∈ L, ∑ _j ∈ R, 39/40*p^2 := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm,divide]
      exact sum_le_sum (h i hi)

theorem criterion {S : Finset Ω} (hs : S.Nonempty)
    (L R : Finset ι) (f g : ι → Ω → ℝ) (x w y : Ω → ℤ) {p : ℝ}
    (hp : 0 < p) (hl : 3 * R.card ≤ L.card) (ht : R.card < L.card)
    (hf : ∀ i ∈ L, avg S (f i) = p) (hg : ∀ i ∈ R, avg S (g i) = p)
    (ff : ∀ i ∈ L, avg S (fun a => (f i a)^2) = p)
    (gg : ∀ i ∈ R, avg S (fun a => (g i a)^2) = p)
    (hh : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → avg S (fun a => f i a * f j a) ≤ 41/40*p^2)
    (kk : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → avg S (fun a => g i a * g j a) ≤ 41/40*p^2)
    (mix : ∀ i ∈ L, ∀ j ∈ R, 39/40*p^2 ≤ avg S (fun a => f i a*g j a))
    (diff : ∀ a, (x a : ℝ) = total L f a - total R g a)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hy : ∀ i ∈ S, x i-w i ≤ y i)
    (noise : avg S (fun i => w i) ≤ ((L.card:ℝ)-R.card)*p/100) :
    0 < ∑ i ∈ S, balance (y i) := by
  have e : (R.card:ℝ) < L.card := by exact_mod_cast ht
  have u : 3*(R.card:ℝ) ≤ L.card := by exact_mod_cast hl
  have a := mul_pos (sub_pos.mpr e) hp
  apply sign hs x w y hw hy a _ _ noise
  · simp only [avg,diff,sum_sub_distrib,sub_div]
    rw [sub_mul]
    exact congrArg₂ (· - ·) (first hf) (first hg)
  · have ex : avg S (fun i => (x i:ℝ)^2) =
        avg S (fun i => (total L f i)^2) + avg S (fun i => (total R g i)^2)
          - 2*avg S (fun i => total L f i * total R g i) := by
      have aux (i) : (x i:ℝ)^2 = (total L f i)^2 + (total R g i)^2 -
          2*(total L f i * total R g i) := by rw [diff]; ring
      simp only [avg,aux,sum_sub_distrib,sum_add_distrib,← mul_sum,add_div,sub_div,mul_div_assoc]
    rw [ex]
    have u₁ : ((L.card:ℝ)+R.card)*p ≤ 2*((L.card:ℝ)-R.card)*p :=
      mul_le_mul_of_nonneg_right (by linarith) hp.le
    have u₂ : ((L.card:ℝ)+R.card)^2*p^2 ≤
        4*((L.card:ℝ)-R.card)^2*p^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (show (0:ℝ) ≤ 3*L.card-R.card by linarith [Nat.cast_nonneg (α:=ℝ) R.card])]
    linarith only [u₁,u₂,second ff hh,second gg kk,cross mix]
end
end SignCriterion

noncomputable section
namespace CriticalGroups
open Finset SignCriterion
open scoped Classical
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}

def level (G : Type) [Fintype G] (m : ℕ) := (univ : Finset G).powersetCard m
def freq (n m : ℕ) := (q n m : ℝ) / (Nat.choose (2*n) m : ℝ)
def ind (d : Bool) (g : G) (A : Finset G) : ℝ :=
  if g ∉ image₂ (op d) A A then 1 else 0

omit [Group G] [DecidableEq G] in
theorem card_level (hn : Fintype.card G = 2*n) (m : ℕ) :
    (level G m).card = (2*n).choose m := by simp [level,hn]

theorem mean_ind (hn : Fintype.card G = 2*n) (m : ℕ) (d : Bool) {g : G}
    (hg : g ∈ labels G d) : avg (level G m) (ind d g) = freq n m := by
  unfold avg ind freq
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_level hn]
  rw [← misses_card hn m d hg]
  rfl

def both (d e : Bool) (g h : G) (x : G) : Finset G := {partner d g x,partner e h x}

theorem prob_both (m : ℕ) (d e : Bool) (g h : G) :
    avg (level G m) (fun A => ind d g A * ind e h A) =
      RegularAvoidance.prob (both d e g h) m := by
  have b : (level G m).filter (fun A => g ∉ image₂ (op d) A A ∧ h ∉ image₂ (op e) A A) =
      RegularAvoidance.valid (both d e g h) m := by
    have r : (level G m).filter (fun A => g ∉ image₂ (op d) A A ∧ h ∉ image₂ (op e) A A)
        = misses (op d) g m ∩ misses (op e) h m := by ext; simp [level,misses]; tauto
    rw [r,valid_eq,valid_eq]
    ext A
    simp only [valid,RegularAvoidance.valid,mem_filter,mem_inter,both,mem_insert,mem_singleton]
    grind
  have t (A : Finset G) : ind d g A * ind e h A =
      if g ∉ image₂ (op d) A A ∧ h ∉ image₂ (op e) A A then (1:ℝ) else 0 := by
    unfold ind
    split_ifs <;> simp_all
  unfold avg RegularAvoidance.prob
  simp only [t]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,b]
  simp [level]

theorem bd {d e : Bool} {g h : G} (a : g ∈ labels G d) (b : h ∈ labels G e) :
    RegularAvoidance.Bounded (both d e g h) 2 := by
  obtain ⟨af,an⟩ := matching _ a
  obtain ⟨bf,bn⟩ := matching _ b
  refine ⟨fun x => by simp [both,Ne.symm (an x),Ne.symm (bn x)],?_,fun _ => card_le_two⟩
  intro x y
  simp only [both,mem_insert,mem_singleton]
  exact or_congr ⟨fun e => by rw [e,af x],fun e => by rw [e,af y]⟩
    ⟨fun e => by rw [e,bf x],fun e => by rw [e,bf y]⟩

theorem reg (d : Bool) {g h : G} (a : g ∈ labels G d) (b : h ∈ labels G d) (ne : g ≠ h) :
    RegularAvoidance.Regular (both d d g h) 2 :=
  ⟨(bd a b).1,(bd a b).2.1,fun x => by simp [both,different d ne x]⟩

theorem reg_one (d : Bool) {g : G} (a : g ∈ labels G d) :
    RegularAvoidance.Regular (both d d g g) 1 :=
  ⟨(bd a a).1,(bd a a).2.1,fun x => by simp [both]⟩

theorem sandwich (hn : Fintype.card G = 2*n) (hm : 6*m ≤ Fintype.card G)
    {d : Bool} {g : G} (a : g ∈ labels G d) :
    let l := RegularAvoidance.lead (Fintype.card G) 1 m
    let r := RegularAvoidance.err (Fintype.card G) 1 m
    Real.exp (l-r) ≤ freq n m ∧ freq n m ≤ Real.exp (l+r) := by
  have eq : RegularAvoidance.prob (both d d g g) m = freq n m := by
    rw [← prob_both,← mean_ind hn m d a]
    congr 1
    ext A
    simp [ind]
  rw [← eq]
  exact RegularAvoidance.bounds (reg_one d a) m Fintype.card_pos (by omega)

open RegularAvoidance in
theorem small_error (hn : 0 < n) (hu : 1000*m^3 ≤ n^2) :
    err (2*n) 2 m + 2*err (2*n) 1 m ≤ 1/50 := by
  have h : 1000*(m:ℝ)^3 ≤ (n:ℝ)^2 := by exact_mod_cast hu
  unfold err
  push_cast
  have : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 3]

open RegularAvoidance in
theorem exp_bounds {u r s p : ℝ} (hs : s + 2*r ≤ 1/50)
    (hp : Real.exp (u-r) ≤ p ∧ p ≤ Real.exp (u+r)) :
    39/40*p^2 ≤ Real.exp (2*u-s) ∧ Real.exp (2*u+s) ≤ 41/40*p^2 := by
  have pos := (Real.exp_pos _).trans_le hp.1
  have twice (x : ℝ) : Real.exp (2*x) = Real.exp x ^ 2 := by rw [two_mul,Real.exp_add,sq]
  constructor
  · have a := Real.add_one_le_exp (-s-2*r)
    have b := mul_le_mul_of_nonneg_right (show (39:ℝ)/40 ≤ Real.exp (-s-2*r) by linarith)
      (sq_nonneg (Real.exp (u+r)))
    rw [← twice,← Real.exp_add,show -s-2*r+2*(u+r)=2*u-s by ring] at b
    apply le_trans _ b
    rw [twice]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le hp.2 2) (by norm_num)
  · have a := Real.add_one_le_exp (-s-2*r)
    have b := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 41/40*Real.exp (-s-2*r) by linarith)
      (Real.exp_pos (2*u+s)).le
    rw [one_mul,mul_assoc,← Real.exp_add,show -s-2*r+(2*u+s)=2*(u-r) by ring,twice] at b
    exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hp.1 2) (by norm_num))

theorem second_low (hn : Fintype.card G = 2*n) (hm : 6*m ≤ Fintype.card G)
    (hu : 1000*m^3 ≤ n^2) {g h : G} (a : g ∈ labels G true) (b : h ∈ labels G false) :
    39/40*freq n m^2 ≤ avg (level G m) (fun A => ind true g A * ind false h A) := by
  have np := Fintype.card_pos (α:=G)
  have e := small_error (by omega : 0<n) hu
  rw [← hn] at e
  rw [prob_both]
  apply le_trans _ (RegularAvoidance.lower (bd a b) m np hm)
  rw [show RegularAvoidance.lead (Fintype.card G) 2 m = 2*RegularAvoidance.lead (Fintype.card G) 1 m
    by unfold RegularAvoidance.lead; push_cast; ring]
  exact (exp_bounds e (sandwich hn hm a)).1

theorem second_high (hn : Fintype.card G = 2*n) (hm : 6*m ≤ Fintype.card G)
    (hu : 1000*m^3 ≤ n^2) (d : Bool) {g h : G} (a : g ∈ labels G d) (b : h ∈ labels G d)
    (ne : g ≠ h) :
    avg (level G m) (fun A => ind d g A * ind d h A) ≤ 41/40*freq n m^2 := by
  have np := Fintype.card_pos (α:=G)
  have e := small_error (by omega : 0<n) hu
  rw [← hn] at e
  rw [prob_both]
  apply (RegularAvoidance.bounds (reg d a b ne) m np hm).2.trans
  rw [show RegularAvoidance.lead (Fintype.card G) 2 m = 2*RegularAvoidance.lead (Fintype.card G) 1 m
    by unfold RegularAvoidance.lead; push_cast; ring]
  exact (exp_bounds e (sandwich hn hm a)).2

theorem arithmetic (hn : 0 < n) (hl : 1024*n ≤ m^2) (hu : 1000*m^3 ≤ n^2) :
    0 < m ∧ 12*m ≤ n ∧ 100*n.sqrt ≤ n/2 ∧ 8*n*10 ≤ (m/2)^2 := by
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h] at hl; norm_num at hl; omega)
  have large : 1024000*m ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    nlinarith [Nat.mul_le_mul_left m hl]
  have root := Nat.sqrt_le n
  have sr : 200*n.sqrt ≤ n := by
    by_cases t : n.sqrt ≤ 200
    · omega
    · nlinarith
  refine ⟨mp,by omega,by omega,?_⟩
  have : 2 ≤ m := by nlinarith
  have : m ≤ 3*(m/2) := by omega
  nlinarith [Nat.pow_le_pow_left this 2]

theorem noise_bound (hn : 0 < n) (hl : 1024*n ≤ m^2) (hu : 1000*m^3 ≤ n^2) :
    let k := m/2
    100*(2*n * rem n k + n.sqrt * scale n k) ≤ n*scale n k := by
  obtain ⟨_,_,sr,hp⟩ := arithmetic hn hl hu
  intro k
  have he := dyadic hn (show 24*k ≤ n by unfold k;omega) hp
  change 1024 * rem n k ≤ scale n k at he
  have start : 200*n.sqrt ≤ n := by omega
  nlinarith [Nat.mul_le_mul_left n he,Nat.mul_le_mul_right (scale n k) start]

variable {K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]

theorem noise (hn : Fintype.card K = n) (ex : ∃ x : K, x ≠ -x)
    (hl : 1024*n ≤ m^2) (hu : 1000*m^3 ≤ n^2) :
    avg (level (D K) m) (fun A => ((W A : ℤ):ℝ)) ≤
    (((labels (D K) true).card:ℝ)-(labels (D K) false).card)*freq n m / 100 := by
  have hn' := (card_D K).trans (congrArg (2*·) hn)
  have np : 0 < n := hn ▸ Fintype.card_pos
  obtain ⟨mp,ms,_⟩ := arithmetic np hl hu
  let k := m/2
  have pos : 0 < scale n k := Nat.pow_pos (by omega)
  have h := W_sum hn ex mp (show 24*k ≤ n by unfold k;omega) (by unfold k;omega)
  have le : 100*(∑ A ∈ level (D K) m, W A) ≤ n*q n m := by
    apply Nat.le_of_mul_le_mul_right _ pos
    unfold level
    have c := Nat.mul_le_mul_right (q n m) (noise_bound np hl hu)
    change 100*(2*n * rem n k + n.sqrt * scale n k) * _ ≤ n*scale n k * _ at c
    linarith [Nat.mul_le_mul_left 100 h]
  have cast : 100 * (∑ A ∈ level (D K) m, (W A:ℝ)) ≤ (n:ℝ)*q n m := by exact_mod_cast le
  have l := (label_counts ex).2
  rw [hn] at l
  have rr : (n:ℝ)+(labels (D K) false).card ≤ (labels (D K) true).card := by exact_mod_cast l
  unfold avg freq
  simp only [Int.cast_natCast,card_level hn']
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<100),div_mul_eq_mul_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right rr (Nat.cast_nonneg (α:=ℝ) (q n m))]

def gap (A : Finset G) := ((image₂ (op false) A A).card : ℤ) - (image₂ (op true) A A).card

theorem score (m : ℕ) :
    ∑ A ∈ level G m, balance (gap A) = ((wins G m true).card:ℝ) - (wins G m false).card := by
  have t (A : Finset G) : balance (gap A) =
      (if (image₂ (op true) A A).card < (image₂ (op false) A A).card then (1:ℝ) else 0) -
      (if (image₂ (op false) A A).card < (image₂ (op true) A A).card then (1:ℝ) else 0) := by
    unfold balance gap
    split_ifs <;> first | norm_num; done | exfalso; omega
  simp only [t]
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_one]
  rfl

theorem result : Claim := by
  intro K _ _ _ ex m hl hu
  let n := Fintype.card K
  have np : 0 < n := Fintype.card_pos
  obtain ⟨_,ms,_⟩ := arithmetic np hl hu
  have hn := card_D K
  have hm : 6*m ≤ Fintype.card (D K) := by rw [hn]; unfold n at ms; omega
  have hs : (level (D K) m).Nonempty := card_pos.mp (by
    rw [card_level hn]
    exact Nat.choose_pos (by unfold n at ms; omega))
  have hp : 0 < freq n m := by
    have e : 0 < q n m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos (by omega))
    have f : 0 < (2*n).choose m := Nat.choose_pos (by omega)
    unfold freq
    positivity
  obtain ⟨h₁,h₂⟩ := label_counts ex
  have lt : (labels (D K) false).card < (labels (D K) true).card := by unfold n at np;omega
  have sqr (d : Bool) (i : D K) (hi : i ∈ labels (D K) d) :
      avg (level (D K) m) (fun A => ind d i A ^ 2) = freq n m := by
    rw [← mean_ind hn m d hi]
    congr 1
    ext A
    simp [ind]
  have diff (A : Finset (D K)) : (X A:ℝ) =
      total (labels (D K) true) (ind true) A - total (labels (D K) false) (ind false) A := by
    simp only [X, Int.cast_sub,Int.cast_natCast,events,total,ind]
    rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  suffices h : 0 < ∑ A ∈ level (D K) m, balance (gap A) by
    rw [score,sub_pos] at h
    exact_mod_cast h
  exact criterion hs _ _ _ _ X (fun A => W A) gap hp h₁ lt
    (fun _ => mean_ind hn m true) (fun _ => mean_ind hn m false)
    (sqr true) (sqr false)
    (fun _ a _ b => second_high hn hm hu true a b)
    (fun _ a _ b => second_high hn hm hu false a b)
    (fun _ a _ b => second_low hn hm hu a b) diff (fun _ _ => by simp)
    (fun A _ => delta_ge A) (noise rfl ex hl hu)

#print axioms result
end CriticalGroups
end
