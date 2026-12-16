/-
Product wins before the balance threshold in generalized dihedral groups

Let K be an abelian group of order n with an element of order greater
than two. Choose an m-element subset A of its generalized dihedral group
uniformly at random.

If m tends to infinity and m²/(4n) − log n tends to minus infinity,
the probability that |AA| exceeds |AA⁻¹| tends to one.

---

The group K may vary arbitrarily. Products and quotients use all ordered
pairs in A, including equal entries. The logarithm is natural.

R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669, §5.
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
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace DihedralBefore
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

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

open Filter Topology

def probability (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (m : ℕ) : ℝ :=
  ((wins (D K) m true).card : ℝ) / (2*Fintype.card K).choose m

def Claim : Prop := ∀ (K : ℕ → Type) [∀ i, AddCommGroup (K i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (m : ℕ → ℕ), (∀ i, ∃ x : K i, x ≠ -x) →
    Tendsto m atTop atTop →
    Tendsto (fun i => (m i:ℝ)^2 / (4*Fintype.card (K i)) - Real.log (Fintype.card (K i)))
      atTop atBot →
    Tendsto (fun i => probability (K i) (m i)) atTop (𝓝 1)

end DihedralBefore

/-! ## Proofs -/

open DihedralBefore (D equivD dmul dinv done op wins)
namespace CriticalGroups
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def retained (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  (univ : Finset G).filter fun g =>
    if d then g ≠ 1 ∧ g*g = 1 else (∀ x : G, g*x = x*g)

end CriticalGroups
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

end RegularAvoidance
end

namespace SignCriterion
noncomputable section
open Finset
variable {Ω ι : Type}

def avg (S : Finset Ω) (f : Ω → ℝ) := (∑ x ∈ S, f x) / S.card

def total (L : Finset ι) (f : ι → Ω → ℝ) (x : Ω) := ∑ i ∈ L, f i x

theorem divide (T : Finset ι) (f : ι → ℝ) (d : ℝ) : (∑ i ∈ T, f i) / d = ∑ i ∈ T, f i / d := by
  simp only [div_eq_mul_inv,sum_mul]

theorem first {S : Finset Ω} {L : Finset ι} {f : ι → Ω → ℝ} {p : ℝ}
    (h : ∀ i ∈ L, avg S (f i) = p) : avg S (total L f) = L.card*p := by
  unfold avg total
  rw [sum_comm,divide]
  exact (sum_congr rfl h).trans (by rw [sum_const,nsmul_eq_mul])

theorem second {r : ℝ} (hr : 0 ≤ r) {S : Finset Ω} {L : Finset ι} {f : ι → Ω → ℝ} {p : ℝ}
    (h : ∀ i ∈ L, avg S (fun x => (f i x)^2) = p)
    (h₂ : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → avg S (fun x => f i x * f j x) ≤ r*p^2) :
    avg S (fun x => (total L f x)^2) ≤ L.card*p + L.card^2*(r*p^2) := by
  classical
  unfold avg total
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,divide]
  have t (i : ι) (hi : i ∈ L) :
      (∑ x ∈ S, ∑ j ∈ L, f i x * f j x) / S.card ≤ p + L.card*(r*p^2) := by
    rw [sum_comm,divide]
    calc
      _ ≤ ∑ j ∈ L, ((if j = i then p else 0) + r*p^2) := by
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

end CriticalGroups
end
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

end Dihedral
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

end Dihedral
namespace CriticalVariance
open Finset

def level (G : Type) [Fintype G] (m : ℕ) := (univ : Finset G).powersetCard m

def delta {G : Type} [Group G] [DecidableEq G] (A : Finset G) : ℤ :=
  ((image₂ (· * ·) A A).card : ℤ) - (image₂ (fun x y => x*y⁻¹) A A).card

variable {G : Type} [DecidableEq G] {m : ℕ}

def Lip (f : Finset G → ℤ) (m : ℕ) (L : ℤ) : Prop :=
  ∀ A : Finset G, A.card + 1 = m → ∀ x y : G, x ∉ A → y ∉ A →
    f (insert x A) ≤ f (insert y A) + L

theorem row (op : G → G → G) (A : Finset G) (x y : G) :
    (image₂ op (insert x A) (insert x A)).card ≤
      (image₂ op (insert y A) (insert y A)).card + 2*(A.card+1) := by
  have ht : image₂ op A A ⊆ image₂ op (insert y A) (insert y A) :=
    image₂_subset (subset_insert _ _) (subset_insert _ _)
  have h (S T : Finset G) (f : G → G) : (S.image f ∪ T).card ≤ S.card + T.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  rw [image₂_insert_left,image₂_insert_right]
  exact (h _ _ _).trans (by
    have h₁ := h A (image₂ op A A) (fun a => op a x)
    have h₂ := card_le_card ht
    have h₃ := card_insert_le x A
    omega)

theorem delta_lip [Group G] (m : ℕ) : Lip (delta (G := G)) m (4*m) := by
  intro A ha x y _ _
  have h := row (· * ·) A x y
  have h' := row (fun a b => a*b⁻¹) A y x
  unfold delta
  omega

variable [Fintype G]

def down (f : Finset G → ℤ) (A : Finset G) := ∑ x ∈ Aᶜ, f (insert x A)

theorem down_lip {f : Finset G → ℤ} {L : ℤ} (hl : 0 ≤ L) (hf : Lip f (m+1) L) :
    Lip (down f) m (((Fintype.card G - m : ℕ) : ℤ) * L) := by
  intro A ha x y hx hy
  by_cases h : x = y
  · subst y
    exact le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hl)
  let C := (insert x (insert y A))ᶜ
  have he : (insert x A)ᶜ = insert y C := by
    ext a; simp [C]; grind
  have he' : (insert y A)ᶜ = insert x C := by
    ext a; simp [C]; grind
  have hu : C.card ≤ Fintype.card G - m := by
    unfold C
    rw [card_compl,card_insert_of_notMem (by simp [h,hx]),card_insert_of_notMem hy]
    omega
  unfold down
  rw [he,he',sum_insert (by simp [C] : y ∉ C),sum_insert (by simp [C] : x ∉ C),insert_comm y x]
  have ht := sum_le_sum (s := C) (fun z hz => show
      f (insert z (insert x A)) ≤ f (insert z (insert y A)) + L by
    have hh := mem_compl.mp hz
    simp at hh
    rw [insert_comm z x,insert_comm z y]
    apply hf
    · rw [card_insert_of_notMem hh.2.2,ha]
    · simp [Ne.symm hh.1,hx]
    · simp [Ne.symm hh.2.1,hy])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  have hv := mul_le_mul_of_nonneg_right (show (C.card : ℤ) ≤ (Fintype.card G - m : ℕ) by
    exact_mod_cast hu) hl
  linarith

theorem down_sum (m : ℕ) (f : Finset G → ℤ) :
    (∑ A ∈ level G m, down f A) = (↑m+1 : ℤ) * (∑ A ∈ level G (m+1), f A) := by
  unfold down
  have ht : (∑ A ∈ level G (m+1), ∑ _x ∈ A, f A) =
      (↑m+1 : ℤ) * (∑ A ∈ level G (m+1), f A) := by
    rw [mul_sum]
    refine sum_congr rfl (fun A ha => ?_)
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ha).2]
    simp
  rw [← ht,sum_sigma',sum_sigma']
  apply sum_bij (fun z _ => ⟨insert z.2 z.1,z.2⟩)
  · rintro ⟨A,x⟩ hz
    obtain ⟨ha,hx⟩ := mem_sigma.mp hz
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem (mem_compl.mp hx),(mem_powersetCard.mp ha).2]
  · rintro ⟨A,x⟩ hz ⟨B,y⟩ hw heq
    have h₁ : x ∉ A := mem_compl.mp (mem_sigma.mp hz).2
    have h₂ : y ∉ B := mem_compl.mp (mem_sigma.mp hw).2
    have h₃ : insert x A = insert y B := congrArg Sigma.fst heq
    have h₄ : x = y := congrArg (fun t : Σ _ : Finset G, G => t.2) heq
    subst y
    have := congrArg (fun A => A.erase x) h₃
    simp [h₁,h₂] at this
    subst B; rfl
  · rintro ⟨A,x⟩ hz
    obtain ⟨ha,hx⟩ := mem_sigma.mp hz
    refine ⟨⟨A.erase x,x⟩,mem_sigma.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_compl.mpr (notMem_erase _ _)⟩,?_⟩
    · rw [card_erase_of_mem hx,(mem_powersetCard.mp ha).2]; rfl
    · simp [hx]
  · intros; rfl

theorem down_card (m : ℕ) :
    ((level G m).card : ℤ) * (Fintype.card G - m : ℕ) =
      (↑m+1 : ℤ) * (level G (m+1)).card := by
  have h := down_sum m (fun _ : Finset G => (1:ℤ))
  have he (A : Finset G) (ha : A ∈ level G m) :
      down (fun _ : Finset G => (1:ℤ)) A = ((Fintype.card G - m : ℕ) : ℤ) := by
    simp [down,card_compl,(mem_powersetCard.mp ha).2]
  rw [sum_congr rfl he] at h
  simpa using h

omit [DecidableEq G] [Fintype G] in
theorem one_step (S : Finset G) (u : G → ℤ) (L : ℤ)
    (hu : ∀ x ∈ S, ∀ y ∈ S, u x ≤ u y + L) :
    2 * (S.card : ℤ) * (∑ x ∈ S, (u x)^2) ≤
      2 * (∑ x ∈ S, u x)^2 + S.card^2 * L^2 := by
  have h := sum_le_sum (s := S) (fun x hx =>
    sum_le_sum (s := S) (fun y hy => show
      (u x)^2 + (u y)^2 ≤ 2 * u x * u y + L^2 by
        have h₁ := hu x hx y hy
        have h₂ := hu y hy x hx
        nlinarith only [mul_nonneg (show 0 ≤ L - (u x - u y) by omega)
          (show 0 ≤ L + (u x - u y) by omega)]))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul] at h
  nlinarith only [h]

theorem one_level (f : Finset G → ℤ) {L : ℤ} (hf : Lip f (m+1) L) :
    let k : ℤ := (Fintype.card G - m : ℕ)
    2*k*(↑m+1) * (∑ A ∈ level G (m+1), (f A)^2) ≤
      2 * (∑ A ∈ level G m, (down f A)^2) + (level G m).card * k^2 * L^2 := by
  intro k
  have hh (A : Finset G) (ha : A ∈ level G m) :
      2*k * down (fun B => (f B)^2) A ≤ 2*(down f A)^2 + k^2 * L^2 := by
    have hc := (mem_powersetCard.mp ha).2
    have he : k = (Aᶜ.card : ℤ) := by rw [card_compl,hc]
    rw [he]
    exact one_step _ (fun x => f (insert x A)) L (fun x hx y hy =>
      hf A (by omega) x y (mem_compl.mp hx) (mem_compl.mp hy))
  have h := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,down_sum,← mul_sum,sum_const,nsmul_eq_mul] at h
  nlinarith only [h]

theorem variance_lip (m : ℕ) (f : Finset G → ℤ) (L : ℤ) (hl : 0 ≤ L) (hf : Lip f m L) :
    let N : ℤ := (level G m).card
    2*N*(∑ A ∈ level G m, (f A)^2) ≤
      2*(∑ A ∈ level G m, f A)^2 + m*L^2*N^2 := by
  induction m generalizing f L with
  | zero => simp [level]
  | succ m ih =>
    let k : ℤ := (Fintype.card G - m : ℕ)
    let r := (m:ℤ) + 1
    let P : ℤ := (level G m).card
    let N : ℤ := (level G (m+1)).card
    let S := ∑ A ∈ level G (m+1), f A
    let T := ∑ A ∈ level G (m+1), (f A)^2
    have hr : 0 < r := by unfold r; omega
    have h₁ := ih (down f) (k*L) (mul_nonneg (Int.natCast_nonneg _) hl) (down_lip hl hf)
    rw [down_sum] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (one_level f hf) (Int.natCast_nonneg (level G m).card)
    have hc : P*k = r*N := down_card _
    dsimp only
    rw [Nat.cast_succ]
    change 2*N*T ≤ 2*S^2 + r*L^2*N^2
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    calc
      _ = 2*(P*k)*r*T := by rw [hc]; ring
      _ ≤ 2*(r*S)^2 + r*L^2*(P*k)^2 := by
        change 2*P*(∑ A ∈ level G m, (down f A)^2) ≤ 2*(r*S)^2 + m*(k*L)^2*P^2 at h₁
        change P * (2*k*r*T) ≤ P * (2*(∑ A ∈ level G m, (down f A)^2) + P*k^2*L^2) at h₂
        unfold r at *
        nlinarith only [h₁,h₂]
      _ = _ := by rw [hc]; ring

theorem variance [Group G] (m : ℕ) :
    let N : ℤ := (level G m).card
    N*(∑ A ∈ level G m, (delta A)^2) ≤
      (∑ A ∈ level G m, delta A)^2 + 8*(m:ℤ)^3*N^2 := by
  have h := variance_lip m (delta (G := G)) (4*m) (by omega) (delta_lip _)
  dsimp only at *
  nlinarith only [h]

end CriticalVariance
namespace DihedralBefore
open Finset
variable {K : Type} [AddCommGroup K] [DecidableEq K] [Fintype K]

omit [Fintype K] in
theorem mapped (A : Finset (Bool × K)) (d : Bool) :
    image₂ (op d) (A.map (equivD K).toEmbedding) (A.map (equivD K).toEmbedding) =
      (image₂ (Dihedral.op d) A A).map (equivD K).toEmbedding := by
  ext z
  simp only [mem_image₂,mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,by cases d <;> rfl⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,by cases d <;> rfl⟩

theorem convert_count (m : ℕ) (d : Bool) :
    (Dihedral.choices K m (if d then .gt else .lt)).card = (wins (D K) m d).card := by
  apply card_equiv (Equiv.finsetCongr (equivD K))
  intro A
  change _ ↔ A.map (equivD K).toEmbedding ∈ _
  cases d <;> simp [Dihedral.choices,Dihedral.form,wins,mapped,compare_gt_iff_gt,compare_lt_iff_lt]

end DihedralBefore
namespace MidRange
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def delta (A : Finset G) : ℝ :=
  ((image₂ (op false) A A).card : ℝ) - (image₂ (op true) A A).card

def mean (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) : ℝ :=
  (∑ A ∈ (univ : Finset G).powersetCard m, delta A) / (Fintype.card G).choose m

def shape (n m : ℕ) : ℝ := Real.exp (-((m:ℝ)*(m-1))/(8*n))

def Claim : Prop := ∀ (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K],
  (∃ x : K, x ≠ -x) → ∀ m : ℕ,
  let n := Fintype.card K
  2 ≤ m → 3*m ≤ n →
  let A := shape n m
  (n:ℝ)*A^2*(1-A)^2 ≤ mean (D K) m + 1 + 40*(m:ℝ)^3/n

end MidRange

namespace RegularAvoidance
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {B : α → Finset α} {d : ℕ}

omit [Fintype α] in
private theorem excessMid (B : α → Finset α) (A : Finset α) :
    (∑ x ∈ A, #(B x)) ≤ #(hood B A) + ∑ x ∈ A, overlap B (A.erase x) x := by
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
    rw [sum_insert hx,sum_insert hx,erase_insert hx,
      show hood B (insert x A) = B x ∪ hood B A by simp [hood],overlap]
    omega

private theorem over_mid (h : Bounded B d) (A : Finset α) :
    ∑ x, overlap B A x ≤ #A*d*d := by
  have e (x : α) : overlap B A x = ∑ y ∈ hood B A, if y ∈ B x then 1 else 0 := by
    rw [overlap,inter_comm,←sum_filter,filter_mem_eq_inter,sum_const];simp
  simp_rw [e]
  rw [sum_comm]
  have b (y : α) : ∑ x, (if y ∈ B x then 1 else 0) ≤ d := by
    simp_rw [show ∀ x, y ∈ B x ↔ x ∈ B y from fun x => h.2.1 x y]
    simpa using h.2.2 y
  refine (sum_le_sum (fun y _ => b y)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (union_bound h A)

private theorem cost_mid (h : Bounded B d) (m : ℕ)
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
      rw [←exchange h m (overlap B)]
      apply (sum_le_sum (fun A ha => (sum_le_sum_of_subset (subset_univ _)).trans (over_mid h A))).trans
      rw [sum_congr (s₁:=valid B m) rfl (fun A ha => show #A*d*d = m*d*d by rw [(mem.mp ha).1]),
        sum_const,smul_eq_mul]
    have re := recur_low h m
    have le : #(valid B m)*Fintype.card α ≤ 2*(#(valid B (m+1))*(m+1)) := by
      have hh := Nat.mul_le_mul_left #(valid B m)
        (show 2*((d+1)*m) ≤ Fintype.card α by rw [←mul_assoc];rw [Nat.mul_succ] at hm;omega)
      rw [mul_left_comm] at hh;omega
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ ce
      _ = #(valid B m)*Fintype.card α*(m*d*d) := by ring
      _ ≤ _ := Nat.mul_le_mul le (Nat.mul_le_mul_right d (Nat.mul_le_mul_right d (Nat.le_succ m)))
      _ = _ := by simp only [Nat.succ_eq_add_one];ring

private def degrees (B : α → Finset α) (m : ℕ) :=
  ∑ A ∈ valid B m, ∑ x ∈ A, #(B x)

private theorem degree_bound (h : Bounded B 2) (m r c : ℕ)
    (he : c*Fintype.card α ≤ 2*(∑ x, #(B x)) + r) :
    #(valid B m)*m*(c*Fintype.card α) ≤
      2*degrees B m*Fintype.card α + #(valid B m)*m*(r+12*m) := by
  cases m with
  | zero => simp
  | succ m =>
    let N := Fintype.card α
    let t := c*N - (r+12*(m+1))
    have hf : #(valid B (m+1))*(m+1) ≤ #(valid B m)*N := by
      rw [←free_sum h]
      exact (sum_le_sum fun A _ => card_le_univ (free B A)).trans_eq (by simp [N])
    have hv : #(valid B m)*t ≤ 2*degrees B (m+1) := by
      have hd : degrees B (m+1) = ∑ A ∈ valid B m, ∑ x ∈ free B A, #(B x) :=
        (exchange h m (fun _ x => #(B x))).symm
      rw [hd,mul_sum,← smul_eq_mul (a:=#(valid B m)),← sum_const]
      apply sum_le_sum
      intro A ha
      have hs := size ha
      have hz := union_bound h A
      rw [(mem.mp ha).1] at hz
      have hc : (∑ x ∈ univ \ free B A, #(B x)) ≤ (N-#(free B A))*2 := by
        apply (sum_le_sum (fun x _ => h.2.2 x)).trans
        rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ]
      have hu := sum_sdiff (f:=fun x => #(B x)) (subset_univ (free B A))
      unfold t N at *
      omega
    have hs := Nat.mul_le_mul_right t hf
    rw [mul_right_comm _ N t] at hs
    have hv' := hs.trans (Nat.mul_le_mul_right N hv)
    have ht : c*N ≤ t+(r+12*(m+1)) := by unfold t; omega
    exact (Nat.mul_le_mul_left _ ht).trans (by rw [mul_add]; exact Nat.add_le_add_right hv' _)

private theorem high (h : Bounded B 2) (m r c : ℕ)
    (he : c*Fintype.card α ≤ 2*(∑ x, #(B x)) + r)
    (hm : 6*m ≤ Fintype.card α) :
    let N := Fintype.card α
    2*N*(#(valid B (m+1))*(m+1)) + #(valid B m)*((c+2)*m*N) ≤
      2*N*#(valid B m)*N + #(valid B m)*m*(r+28*m) := by
  intro N
  have t : #(valid B (m+1))*(m+1) + #(valid B m)*m + degrees B m ≤
      #(valid B m)*N + cost B m := by
    unfold degrees cost
    rw [←free_sum h,← smul_eq_mul (a:=#(valid B m)),←sum_const,
        ← smul_eq_mul (a:=#(valid B m)),←sum_const,
        ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have := size ha
    have := excessMid B A
    unfold N
    omega
  have hh := degree_bound h m r c he
  have hc := cost_mid h m hm
  have ht := Nat.mul_le_mul_left (2*N) t
  unfold N at *
  nlinarith only [hh,hc,ht]

private theorem step_real {N k r c u v : ℝ} (hn : 0 < N) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : 2*k ≤ N)
    (h : 2*N*(u*(N-k)) + v*((c+2)*k*N) ≤ 2*N*v*N + v*k*(r+28*k)) :
    u ≤ v * Real.exp (-c*k/(2*N)) + (r*k+28*k^2)/N^2 := by
  have h1 : 0 < N-k := by linarith
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hv) _)
  apply le_of_mul_le_mul_left _ (show 0 < 2*N*(N-k) by positivity)
  rw [mul_add]
  have h2 : 2*N*(N-k)*(v*(-c*k/(2*N)+1)) = 2*N*v*N-v*((c+2)*k*N) + v*c*k^2 := by
    field_simp
    ring
  have h3 : v*k*(r+28*k) ≤ 2*N*(N-k)*((r*k+28*k^2)/N^2) := by
    calc
      _ ≤ 1*k*(r+28*k) := by gcongr
      _ = N^2*((r*k+28*k^2)/N^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hm hn.le])
        (by positivity)
  rw [h2]
  linarith only [h,h3,show 0 ≤ v*c*k^2 by positivity]

private theorem step (h : Bounded B 2) (k r c : ℕ)
    (he : c*Fintype.card α ≤ 2*(∑ x, #(B x)) + r)
    (hm : 6*(k+1) ≤ Fintype.card α) :
    let N : ℝ := Fintype.card α
    prob B (k+1) ≤ prob B k * Real.exp (-(c:ℝ)*k/(2*N)) + (r*(k:ℝ)+28*(k:ℝ)^2)/N^2 := by
  intro N
  have hk : k < Fintype.card α := by omega
  have hn : 0 < N := by unfold N; exact_mod_cast (by omega : 0 < Fintype.card α)
  have hpos : (0:ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hprob : prob B k ≤ 1 := by
    rw [prob,div_le_iff₀ hpos,one_mul]
    exact_mod_cast (card_le_card (show valid B k ⊆ _ from filter_subset _ _)).trans_eq
      (by rw [card_powersetCard,card_univ])
  apply step_real hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by unfold prob; positivity) hprob (by unfold N; exact_mod_cast (by omega : 2*k ≤ Fintype.card α))
  apply le_of_mul_le_mul_right _ hpos
  let C : ℝ := (Fintype.card α).choose k
  have hp : prob B k*C = (#(valid B k):ℝ) := div_mul_cancel₀ _ hpos.ne'
  have hh := ratio B k hk
  change prob B (k+1) * (C*(N-k)) = _ at hh
  change (2*N*(prob B (k+1)*(N-k)) + prob B k * _) * C ≤ (_+_) * C
  have e := high h k r c he (by omega)
  have e' : 2*N*((#(valid B (k+1)):ℝ)*(k+1)) + (#(valid B k):ℝ)*(((c:ℝ)+2)*k*N) ≤
      2*N*(#(valid B k):ℝ)*N + (#(valid B k):ℝ)*k*(r+28*(k:ℝ)) := by
    unfold N
    exact_mod_cast e
  rw [← hh,← hp] at e'
  linarith only [e']

theorem upper (h : Bounded B 2) (m r c : ℕ)
    (he : c*Fintype.card α ≤ 2*(∑ x, #(B x)) + r)
    (hm : 6*m ≤ Fintype.card α) :
    let N : ℝ := Fintype.card α
    prob B m ≤ Real.exp (-(c:ℝ)*m*(m-1)/(4*N)) + (r*(m:ℝ)^2+28*(m:ℝ)^3)/N^2 := by
  intro N
  induction m with
  | zero => simp [zero]
  | succ k ih =>
    have he' : Real.exp (-(c:ℝ)*k/(2*N)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
        (by unfold N; positivity))
    refine (step h k r c he hm).trans ?_
    refine le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le) _) ?_
    dsimp only [N] at *
    rw [add_mul,← Real.exp_add,add_assoc]
    apply add_le_add
    · apply le_of_eq
      congr 1
      push_cast
      ring
    · refine le_trans (add_le_add_left (mul_le_of_le_one_right (by positivity) he') _) ?_
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) r]

end RegularAvoidance

namespace MidRange
open Finset RegularAvoidance
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
def retained (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  (univ : Finset G).filter fun g =>
    if d then g ≠ 1 ∧ g*g = 1 else (∀ x : G, g*x = x*g)

def partner (d : Bool) (g x : G) := if d then g*x else g*x⁻¹

omit [Fintype G] [DecidableEq G] in
theorem solve (d : Bool) (g y x : G) : op d y x = g ↔ y = partner d g x := by
  unfold op partner
  cases d <;> simp [mul_inv_eq_iff_eq_mul,eq_mul_inv_iff_mul_eq]

def back (d : Bool) (g x : G) := if d then g⁻¹*x else x⁻¹*g

omit [Fintype G] [DecidableEq G] in
theorem left (d : Bool) (g x : G) : back d g (partner d g x) = x := by
  cases d <;> simp [partner,back,mul_assoc]

omit [Fintype G] [DecidableEq G] in
theorem right (d : Bool) (g x : G) : partner d g (back d g x) = x := by
  cases d <;> simp [partner,back]

private theorem centralizer (z : G) (h : ¬∀ x, x*z=z*x) :
    2 * #{x | x*z=z*x} ≤ Fintype.card G := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  let S := univ.filter fun x => x*z=z*x
  have d : Disjoint S (S.image (a * ·)) := by
    apply disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    apply ha
    apply mul_right_cancel (b:=x)
    rw [mul_assoc,(mem_filter.mp hx).2.symm,←mul_assoc,(mem_filter.mp hy).2,mul_assoc]
  have e := card_le_univ (S ∪ S.image (a * ·))
  rw [card_union_of_disjoint d,card_image_of_injective _ (mul_right_injective a)] at e
  rw [two_mul]
  exact e

def adj (d : Bool) (g x : G) := ({partner d g x,back d g x} : Finset G).erase x

omit [Fintype G] in
theorem bounded (d : Bool) (g : G) : Bounded (adj d g) 2 := by
  refine ⟨fun x => notMem_erase _ _,?_,fun x => (card_le_card (erase_subset _ _)).trans card_le_two⟩
  intro x y
  simp only [adj,mem_erase,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hne,rfl|rfl⟩
    · exact ⟨hne.symm,.inr (left _ _ _).symm⟩
    · exact ⟨hne.symm,.inl (right _ _ _).symm⟩
  · rintro ⟨hne,rfl|rfl⟩
    · exact ⟨hne.symm,.inr (left _ _ _).symm⟩
    · exact ⟨hne.symm,.inl (right _ _ _).symm⟩

theorem subgraph (d : Bool) (g : G) (m : ℕ) :
    misses (op d) g m ⊆ RegularAvoidance.valid (adj d g) m := by
  intro A ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,?_⟩
  intro x hx y hy hh
  apply hb
  rcases mem_insert.mp (mem_of_mem_erase hh) with h|h
  · exact mem_image₂.mpr ⟨_,hy,_,hx,(solve _ _ _ _).mpr h⟩
  · rw [mem_singleton] at h
    exact mem_image₂.mpr ⟨_,hx,_,hy,(solve _ _ _ _).mpr (by rw [h,right])⟩

theorem quotient_graph {g : G} (hg : g ≠ 1) (m : ℕ) :
    RegularAvoidance.valid (adj true g) m ⊆ misses (op true) g m := by
  intro A ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,fun hh => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := mem_image₂.mp hh
  have e := (solve _ _ _ _).mp he
  have ne : x ≠ y := by
    rintro rfl
    exact hg (mul_right_cancel (e.symm.trans (one_mul x).symm))
  exact hb y hy x hx (mem_erase.mpr ⟨ne,mem_insert.mpr (.inl e)⟩)

private theorem matching_bound {g : G} (hg : g ∈ retained G true) : Bounded (adj true g) 1 := by
  obtain ⟨_,he⟩ := (mem_filter.mp hg).2
  refine ⟨(bounded true g).1,(bounded true g).2.1,?_⟩
  intro x
  apply (card_le_card (erase_subset _ _)).trans
  simp [partner,back,inv_eq_iff_mul_eq_one.mpr he]

def roots (g : G) := (univ.filter fun x => x*x = g).card

theorem degree (g : G) :
    (if g ∈ retained G false then 2 else 3) * Fintype.card G ≤
      2*(∑ x, #(adj false g x)) + 2*roots g := by
  have e (x : G) : 2 ≤ #(adj false g x) +
      (if x*g=g*x then 1 else 0) + (if x*x=g then 1 else 0) := by
    have he : partner false g x = back false g x ↔ x*g = g*x := by
      change g*x⁻¹ = x⁻¹*g ↔ _
      rw [mul_inv_eq_iff_eq_mul,mul_assoc,eq_inv_mul_iff_mul_eq]
    have hx : partner false g x = x ↔ x*x=g := by
      change g*x⁻¹ = x ↔ _
      rw [mul_inv_eq_iff_eq_mul,eq_comm]
    have hy : back false g x = x ↔ x*x=g := by
      change x⁻¹*g = x ↔ _
      rw [inv_mul_eq_iff_eq_mul,eq_comm]
    by_cases hh : x*x=g
    · have hcomm : x*g=g*x := by rw [← hh,mul_assoc]
      simp [hh,hcomm]
    · rw [adj,erase_eq_of_notMem (by simp [Ne.symm (mt hx.mp hh),Ne.symm (mt hy.mp hh)])]
      by_cases hc : x*g=g*x
      · simp [hh,hc,he.mpr hc]
      · rw [card_pair (mt he.mp hc)]
        simp [hh,hc]
  have hh := sum_le_sum (s:=univ) (fun x _ => e x)
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_filter,mul_one] at hh
  unfold roots
  split
  · have := card_le_univ (univ.filter (fun x => x*g=g*x))
    omega
  · rename_i hn
    have hc := centralizer g (fun hh => hn (mem_filter.mpr ⟨mem_univ _,fun x => (hh x).symm⟩))
    omega

def p (d : Bool) (m : ℕ) (g : G) : ℝ :=
  ((misses (op d) g m).card : ℝ) / (Fintype.card G).choose m

private theorem quotient_lo {g : G} {m d : ℕ} (hg : g ≠ 1) (h : Bounded (adj true g) d)
    (hd : d ≤ 2) (hm : 6*m ≤ Fintype.card G) (hp : 2 ≤ m) :
    let N : ℝ := Fintype.card G
    Real.exp (-(d:ℝ)*m*(m-1)/(2*N)) ≤ p true m g + 36*(m:ℝ)^3/N^2 := by
  intro N
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have hl := lower h m hn (by nlinarith)
  have he : prob (adj true g) m ≤ p true m g := by
    unfold p prob
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (quotient_graph hg m)
  let t := lead (Fintype.card G) d m
  let b := err (Fintype.card G) d m
  have ht : Real.exp t ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : (0:ℝ) ≤ m-1 := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hp
      linarith
    unfold t lead
    rw [neg_mul,neg_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hb : 0 ≤ b := by unfold b err; positivity
  have hb' : b ≤ 36*(m:ℝ)^3/N^2 := by
    have e : 4*((d:ℝ)+1)^2 ≤ 36 := by
      have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
      nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity))
      (by positivity)
  have hk : Real.exp t * (-b+1) ≤ p true m g := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos t).le)
    rw [← Real.exp_add,← sub_eq_add_neg]
    exact hl.trans he
  change Real.exp t ≤ _
  linarith only [hk,hb',mul_le_mul_of_nonneg_right ht hb]

theorem product_hi (g : G) (m : ℕ) (hm : 6*m ≤ Fintype.card G) :
    let N : ℝ := Fintype.card G
    let c : ℕ := if g ∈ retained G false then 2 else 3
    p false m g ≤ Real.exp (-(c:ℝ)*m*(m-1)/(4*N)) +
      (2*(roots g:ℝ)*(m:ℝ)^2+28*(m:ℝ)^3)/N^2 := by
  intro N c
  have he : p false m g ≤ prob (adj false g) m := by
    unfold p prob
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (subgraph false g m)
  apply he.trans
  simpa only [N,Nat.cast_mul,Nat.cast_ofNat] using
    upper (bounded false g) m _ _ (degree g) hm

private theorem missing_sum (d : Bool) (m : ℕ) :
    ∑ g : G, p d m g =
      (∑ A ∈ (univ : Finset G).powersetCard m,
        ((Fintype.card G:ℝ) - (image₂ (op d) A A).card)) / (Fintype.card G).choose m := by
  unfold p misses
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  simp_rw [card_filter,Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  let T := image₂ (op d) A A
  have he : (univ.filter fun g => g ∉ T) = univ \ T := by ext; simp
  rw [← Nat.cast_sum,← card_filter,he,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (card_le_univ _)]

theorem mean_eq (m : ℕ) : mean G m = (∑ g : G, p true m g) - ∑ g : G, p false m g := by
  rw [missing_sum,missing_sum,← sub_div,← sum_sub_distrib,mean]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold delta; ring

private def base (G : Type) [Fintype G] (m : ℕ) :=
  Real.exp (-((m:ℝ)*(m-1))/(4*Fintype.card G))

omit [DecidableEq G] [Group G] in
private theorem base_le {m : ℕ} (hp : 2 ≤ m) : base G m ≤ 1 := by
  rw [base,Real.exp_le_one_iff]
  have he : (2:ℝ) ≤ m := by exact_mod_cast hp
  have h1 : (0:ℝ) ≤ m-1 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private theorem qsum (m : ℕ) (hp : 2 ≤ m) (hm : 6*m ≤ Fintype.card G) :
    let N : ℝ := Fintype.card G
    let A := base G m
    N*A^4 + (retained G true).card * (A^2-A^4) ≤
      (∑ g : G, p true m g) + N*(36*m^3/N^2) + A^4 := by
  intro N A
  have point (g : G) :
      A^4 + (if g ∈ retained G true then A^2-A^4 else 0) ≤
        p true m g + 36*m^3/N^2 + (if g = 1 then A^4 else 0) := by
    by_cases hg : g = 1
    · subst g
      simp only [show (1 : G) ∉ retained G true by simp [retained],ite_false,ite_true,add_zero]
      exact le_add_of_nonneg_left (by unfold p N; positivity)
    simp only [hg,ite_false,add_zero]
    split
    · rename_i he
      rw [add_sub_cancel,show A^2 = Real.exp (-(1:ℝ)*m*(m-1)/(2*N)) by
        unfold A base N; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      simpa only [Nat.cast_one] using quotient_lo hg (matching_bound he) (by decide) hm hp
    · rw [add_zero,show A^4 = Real.exp (-(2:ℝ)*m*(m-1)/(2*N)) by
        unfold A base N; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      exact quotient_lo hg (bounded _ _) (by decide) hm hp
  have e := sum_le_sum (s:=univ) fun g _ => point g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,sum_const,sum_const,sum_ite_eq',ite_eq_left (mem_univ _),card_univ,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at e
  exact e

private theorem psum (m : ℕ) (hm : 6*m ≤ Fintype.card G) :
    let N : ℝ := Fintype.card G
    let A := base G m
    (∑ g : G, p false m g) ≤ N*A^3 + (retained G false).card * (A^2-A^3) +
      (2*N*m^2+N*(28*m^3))/N^2 := by
  intro N A
  have point (g : G) : p false m g ≤
      A^3 + (if g ∈ retained G false then A^2-A^3 else 0) +
        (2*(roots g:ℝ)*m^2+28*m^3)/N^2 := by
    apply (product_hi g m hm).trans
    apply le_of_eq
    congr 1
    split
    · rw [add_sub_cancel]
      unfold A base
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    · rw [add_zero]
      unfold A base
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
  have hr : (∑ g : G, (roots g:ℝ)) = N := by
    rw [← Nat.cast_sum]
    have he := sum_card_fiberwise_eq_card_filter univ (univ : Finset G) (fun x => x*x)
    simpa [roots,N] using congrArg (Nat.cast : ℕ → ℝ) he
  have e := sum_le_sum (s:=univ) fun g _ => point g
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter] at e
  simp_rw [div_eq_mul_inv] at e
  rw [← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,hr,
    sum_const,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at e
  simpa only [div_eq_mul_inv] using e
theorem card_D (K : Type) [Fintype K] : Fintype.card (D K) = 2 * Fintype.card K := by
  rw [← Fintype.card_congr (equivD K),Fintype.card_prod,Fintype.card_bool]

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

def J (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  univ.filter fun x : K => x = -x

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

private theorem count_gap (he : ∃ x : K, x ≠ -x) :
    Fintype.card K + (retained (D K) false).card ≤ (retained (D K) true).card + 1 := by
  let R := fun x : K => D.mk false x
  let F := fun x : K => D.mk true x
  let J' := (J K).erase 0
  have hs : retained (D K) false ⊆ (J K).image R := by
    intro g hg
    obtain ⟨x,hj,rfl⟩ := center_axis he hg
    exact mem_image.mpr ⟨x,hj,rfl⟩
  have ht : J'.image R ∪ univ.image F ⊆ retained (D K) true := by
    intro g hg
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
  have hj : J'.card = (J K).card - 1 := card_erase_of_mem (by simp [J])
  omega

private theorem shape_bound {n c t a : ℝ} (hc : 0 ≤ c) (hct : n+c ≤ t+1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    n*a^2*(1-a)^2 ≤
      2*n*a^4+t*(a^2-a^4) - (2*n*a^3+c*(a^2-a^3)) + (1-a^4) := by
  have hs : 0 ≤ a^2-a^4 := by
    have : a^2 ≤ 1 := pow_le_one₀ ha ha'
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
  have hu : a^2-a^4 ≤ 1-a^4 := by
    linarith only [pow_le_one₀ ha ha' (n:=2),show 0 ≤ a^4 by positivity]
  have hz : 0 ≤ a^3-a^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ a^3 by positivity) (sub_nonneg.mpr ha')]
  linarith only [mul_le_mul_of_nonneg_right hct hs,hu,mul_nonneg hc hz]

private theorem errors {n m : ℝ} (hn : 0 < n) (hm : 2 ≤ m) :
    2*n*(36*m^3/(2*n)^2)+(2*(2*n)*m^2+2*n*(28*m^3))/(2*n)^2 ≤ 40*m^3/n := by
  field_simp
  linarith only [hm]

theorem result : Claim := by
  intro K _ _ _ he m n hp hm A
  have h6 : 6*m ≤ Fintype.card (D K) := by rw [card_D]; unfold n at hm; omega
  have hq := qsum (G:=D K) m hp h6
  have hs := psum (G:=D K) m h6
  dsimp only at hq hs
  have hA : base (D K) m = A := by
    unfold A base shape n
    rw [card_D]
    push_cast
    congr 1
    ring
  rw [hA,card_D,Nat.cast_mul,Nat.cast_ofNat] at hs hq
  have ht := shape_bound (n:=(n:ℝ)) (c:=((retained (D K) false).card:ℝ))
    (t:=((retained (D K) true).card:ℝ)) (Nat.cast_nonneg _)
    (by exact_mod_cast count_gap he) (show 0 ≤ A from (Real.exp_pos _).le) (hA ▸ base_le hp)
  have herr := errors (n:=(n:ℝ)) (m:=(m:ℝ)) (by unfold n; positivity) (by exact_mod_cast hp)
  rw [mean_eq]
  unfold n at *
  linarith only [ht,herr,hq,hs]

end MidRange

namespace DihedralBefore
open Finset CriticalGroups SignCriterion Real Filter Topology
variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] {n m C : ℕ}

private theorem sparse (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (hm : 16 ≤ m) (hm' : m ≤ n) (hc : C ≤ m) (h : C*m^2 ≤ n) :
    (C:ℝ) ≤ C*probability K m + 2305 := by
  have np : 0 < n := hn ▸ Fintype.card_pos
  have h₁ := Dihedral.growing_bound hm he
  dsimp only at h₁
  rw [hn,← show (if true then Ordering.gt else .lt) = .gt from rfl,convert_count] at h₁
  have h₂ : C*(2048*n+257*m^3) ≤ 2305*(n*m) := by
    linarith only [Nat.mul_le_mul_right n hc,Nat.mul_le_mul_right m h]
  have h₃ : C*(2*n)^m ≤ C*(m.factorial*(wins (D K) m true).card)+2305*(2*n)^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n*m by positivity)
    linarith only [Nat.mul_le_mul_left C h₁,Nat.mul_le_mul_right ((2*n)^m) h₂]
  have h₄ := Nat.descFactorial_le_pow (2*n) m
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h₄
  have h₅ : C*(2*n).choose m ≤ C*(wins (D K) m true).card + 2305*(2*n).choose m := by
    by_cases e : C ≤ 2305
    · exact (Nat.mul_le_mul_right _ e).trans (Nat.le_add_left _ _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
    linarith only [h₃,Nat.mul_le_mul_left (C-2305) h₄,
      congrArg (fun a => a * (2*n)^m) (Nat.sub_add_cancel (by omega : 2305 ≤ C)),
      congrArg (fun a => a * (m.factorial*(2*n).choose m)) (Nat.sub_add_cancel (by omega : 2305 ≤ C))]
  have hp : 0 < (2*n).choose m := Nat.choose_pos (by omega)
  rw [probability,hn,← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have h₆ : (C:ℝ)*(2*n).choose m ≤ C*((wins (D K) m true).card:ℝ) +
      2305*((2*n).choose m:ℝ) := by exact_mod_cast h₅
  linarith only [h₆]

variable {Ω : Type}

private theorem avg_mono (S : Finset Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

private theorem avg_const (S : Finset Ω) (hs : S.Nonempty) (x : ℝ) :
    avg S (fun _ => x) = x := by
  have := card_pos.mpr hs
  rw [avg,sum_const,nsmul_eq_mul]
  field_simp

private theorem avg_add (S : Finset Ω) (f g : Ω → ℝ) :
    avg S (fun i => f i + g i) = avg S f + avg S g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

private theorem avg_mul (S : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    avg S (fun i => c * f i) = c * avg S f := by
  rw [avg,avg,←mul_sum,mul_div_assoc]

private def won (A : Finset (D K)) : ℝ :=
  if (image₂ (op true) A A).card < (image₂ (op false) A A).card then 1 else 0

private theorem prob_eq (m : ℕ) : avg (level (D K) m) won = probability K m := by
  rw [avg,card_level (card_D K),probability]
  simp only [won,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

private theorem centered (S : Finset Ω) (hs : S.Nonempty) (f : Ω → ℝ) {μ : ℝ}
    (h : avg S f = μ) : avg S (fun i => (f i - μ)^2) = avg S (fun i => f i ^ 2) - μ^2 := by
  have e : (fun i => (f i - μ)^2) = (fun i => f i ^ 2 + (-2*μ) * f i + μ^2) := by
    ext i; ring
  rw [e,avg_add,avg_add,avg_mul,avg_const _ hs,h]
  ring

private theorem delta_var (hm : m ≤ Fintype.card (D K)) :
    avg (level (D K) m) (fun A => (MidRange.delta A - MidRange.mean (D K) m)^2)
      ≤ 8*(m:ℝ)^3 := by
  let S := level (D K) m
  have hs : 0 < S.card := by simpa [S,level] using Nat.choose_pos hm
  have h : avg S MidRange.delta = MidRange.mean (D K) m := by
    simp [avg,S,level,MidRange.mean]
  rw [centered _ (card_pos.mp hs) _ h,←h]
  have hv := CriticalVariance.variance (G:=D K) m
  dsimp only at hv
  have hr : (S.card:ℝ)*(∑ A ∈ S, MidRange.delta A ^ 2) ≤
      (∑ A ∈ S, MidRange.delta A)^2 + 8*(m:ℝ)^3*S.card^2 := by
    have hcast := (Int.cast_le (R:=ℝ)).mpr hv
    unfold CriticalVariance.delta at hcast
    push_cast at hcast
    exact hcast
  change (∑ A ∈ S, MidRange.delta A ^ 2) / (S.card:ℝ) -
    ((∑ A ∈ S, MidRange.delta A) / (S.card:ℝ))^2 ≤ _
  field_simp
  linarith only [hr]

private theorem mid_prob (hm : m ≤ Fintype.card (D K))
    (hp : 0 < MidRange.mean (D K) m)
    (hv : (C:ℝ)*(8*(m:ℝ)^3) ≤ (MidRange.mean (D K) m)^2) :
    (C:ℝ) ≤ C*probability K m + 2305 := by
  let S := level (D K) m
  let μ := MidRange.mean (D K) m
  have hs : S.Nonempty := card_pos.mp (by simpa [S,level] using Nat.choose_pos hm)
  have h (A : Finset (D K)) : μ^2 ≤ μ^2*won A + (MidRange.delta A - μ)^2 := by
    unfold won
    split
    · rw [mul_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rename_i h
      have hd : MidRange.delta A ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)
      change 0 < μ at hp
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hd hp.le]
  have h₁ := avg_mono S h
  rw [avg_const _ hs,avg_add,avg_mul] at h₁
  unfold S at h₁
  rw [prob_eq] at h₁
  have h₂ := (h₁.trans (add_le_add_right (delta_var hm) _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold μ at *
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) C),hv,sq_nonneg (MidRange.mean (D K) m)]

private def margin (C : ℕ) := exp (-(72*(C:ℝ)))^2 * (1-exp (-(1/(16*(C:ℝ)))))^2 / 2

private theorem margin_pos (hc : 0 < C) : 0 < margin C := by
  have h : 0 < 1-exp (-(1/(16*(C:ℝ)))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  unfold margin
  positivity

private theorem mid_bound (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (hm : 2 ≤ m) (hm' : 3*m ≤ n) (hc : 0 < C) (h : n ≤ C*m^2) (hu : m^2 ≤ 576*n*C)
    (he₁ : 1/(n:ℝ) + 40*((m:ℝ)^3/(n:ℝ)^2) ≤ margin C)
    (he₂ : (C:ℝ)*8*((m:ℝ)^3/(n:ℝ)^2) ≤ (margin C)^2) :
    (C:ℝ) ≤ C*probability K m + 2305 := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : (1:ℝ)/(16*C) ≤ (m:ℝ)*(m-1)/(8*n) := by
    have hh : (n:ℝ) ≤ C*(m:ℝ)^2 := by exact_mod_cast h
    have hm₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)^2-2*m by nlinarith) (Nat.cast_nonneg (α:=ℝ) C)]
  have h₂ : (m:ℝ)*(m-1)/(8*n) ≤ 72*C := by
    have hh : (m:ℝ)^2 ≤ 576*n*(C:ℝ) := by exact_mod_cast hu
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₃ : 2 * margin C ≤ MidRange.shape n m ^ 2 * (1-MidRange.shape n m)^2 := by
    have h₀ : 0 < 1-exp (-(1/(16*(C:ℝ)))) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
    unfold margin MidRange.shape
    rw [neg_div, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg h₂)) _)
      (pow_le_pow_left₀ h₀.le (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h₁)) _) _)
      (sq_nonneg _) (sq_nonneg _)
  have hl := MidRange.result K he m hm (hn.symm ▸ hm')
  dsimp only at hl
  rw [hn] at hl
  have hg : margin C * n ≤ MidRange.mean (D K) m := by
    have ha : 1 + 40*(m:ℝ)^3/n ≤ margin C * n := by
      field_simp at he₁ ⊢
      linarith only [he₁]
    linarith only [hl,ha,mul_le_mul_of_nonneg_right h₃ np.le]
  have hp := mul_pos (margin_pos hc) np
  apply mid_prob (by rw [card_D,hn]; omega) (hp.trans_le hg)
  apply le_trans _ (pow_le_pow_left₀ hp.le hg 2)
  field_simp at he₂ ⊢
  linarith only [he₂]

private theorem noise (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x) (C : ℕ)
    (hs : (2*C)^2 ≤ n) (hpos : 2 ≤ m) (hm : 12*m ≤ n)
    (ht : 576*n*C ≤ m^2) : (C:ℝ) * avg (level (D K) m) (fun A => (W A:ℝ)) ≤ (n:ℝ)*freq n m := by
  have hn' := (card_D K).trans (congrArg (2*·) hn)
  have np : 0 < n := hn ▸ Fintype.card_pos
  let k := m/2
  have hk : 24*k ≤ n := by unfold k; omega
  have hkm : 2*k ≤ m := by unfold k; omega
  have hz : 8*n*(8*C) ≤ k^2 := by
    have hm' : m ≤ 3*k := by unfold k; omega
    nlinarith only [ht,Nat.pow_le_pow_left hm' 2]
  have hr : 8*C * rem n k ≤ scale n k :=
    (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=8*C)).le).trans (dyadic np hk hz)
  have hsq : 2*C*n.sqrt ≤ n := by
    by_cases e : n.sqrt ≤ 2*C
    · nlinarith only [hs,Nat.mul_le_mul_left (2*C) e]
    · nlinarith only [Nat.sqrt_le n,Nat.mul_le_mul_right n.sqrt (le_of_not_ge e)]
  have htotal := W_sum hn he (by omega : 0 < m) hk hkm
  have hc : C * (2*n*rem n k + n.sqrt*scale n k) ≤ n * scale n k := by
    linarith only [Nat.mul_le_mul_left n hr,Nat.mul_le_mul_right (scale n k) hsq,
      Nat.zero_le (C*n*rem n k)]
  have sp : 0 < scale n k := Nat.pow_pos (by omega)
  have h : C * (∑ A ∈ level (D K) m, W A) ≤ n*q n m := by
    apply Nat.le_of_mul_le_mul_right _ sp
    unfold level
    linarith only [Nat.mul_le_mul_left C htotal,Nat.mul_le_mul_right (q n m) hc]
  rw [avg,card_level hn',freq,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

private def inflate (n m : ℕ) : ℝ := exp (17*((m:ℝ)^3/(n:ℝ)^2))

private theorem pair_est {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hn : Fintype.card G = 2*n) (hm : 6*m ≤ Fintype.card G)
    (d : Bool) {g h : G} (a : g ∈ labels G d) (b : h ∈ labels G d) (ne : g ≠ h) :
    avg (level G m) (fun A => ind d g A * ind d h A) ≤ inflate n m * freq n m^2 := by
  rw [prob_both]
  apply (RegularAvoidance.bounds (reg d a b ne) m Fintype.card_pos hm).2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (sandwich hn hm a).1 2) (show 0 ≤ inflate n m from (exp_pos _).le))
  rw [inflate,←exp_nat_mul,←exp_add,exp_le_exp,hn]
  unfold RegularAvoidance.err RegularAvoidance.lead
  push_cast
  exact le_of_eq (by ring)

private def meanLabel (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (n m : ℕ) (d : Bool) := ((labels (D K) d).card:ℝ) * freq n m

private def deviation (n m : ℕ) (d : Bool) (A : Finset (D K)) :=
  total (labels (D K) d) (ind d) A - meanLabel K n m d

private theorem label_var (hn : Fintype.card K = n) (hm : 12*m ≤ n)
    (hu : (C:ℝ)*(inflate n m - 1) ≤ 1) (hb : (C:ℝ) ≤ n*freq n m) (d : Bool) :
    (C:ℝ) * avg (level (D K) m) (fun A => deviation n m d A ^ 2) ≤ 6*((n:ℝ)*freq n m)^2 := by
  have hG := (card_D K).trans (congrArg (2*·) hn)
  have h₁ : 6*m ≤ Fintype.card (D K) := by omega
  have hs : (level (D K) m).Nonempty :=
    card_pos.mp (by rw [card_level hG]; exact Nat.choose_pos (by omega))
  have hh (i : D K) (hi : i ∈ labels (D K) d) :
      avg (level (D K) m) (fun A => ind d i A ^ 2) = freq n m := by
    rw [←mean_ind hG m d hi]
    congr 1
    ext A
    simp [ind]
  have h₂ := second (show 0 ≤ inflate n m from (exp_pos _).le) hh
    (fun _ a _ b => pair_est hG h₁ d a b)
  have h₃ := first (L := labels (D K) d) (fun _ => mean_ind hG m d)
  unfold deviation meanLabel
  rw [centered _ hs _ h₃]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub h₂ le_rfl) (Nat.cast_nonneg _))
  let x := ((labels (D K) d).card:ℝ)*freq n m
  let b := (n:ℝ)*freq n m
  have hp : 0 ≤ freq n m := by unfold freq; positivity
  have hx : x ≤ 2*b := by
    have hl : ((labels (D K) d).card:ℝ) ≤ 2*n := by
      exact_mod_cast (card_le_univ (labels (D K) d)).trans_eq hG
    unfold x b
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hl hp
  have x0 : 0 ≤ x := by unfold x; positivity
  have h₄ := mul_le_mul hb hx x0 (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
  have h₆ := pow_le_pow_left₀ x0 hx 2
  unfold x b at *
  linarith only [h₄,h₅,h₆]

private theorem point (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (A : Finset (D K)) (m : ℕ) :
    let b := (n:ℝ)*freq n m
    b^2 ≤ b^2*won A + 2*b*(W A:ℝ) +
      2*(deviation n m true A ^ 2 + deviation n m false A ^ 2) := by
  intro b
  have hb : 0 ≤ b := by unfold b freq; positivity
  unfold won
  split
  · rw [mul_one]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h
    have ht := (label_counts he).2
    rw [hn] at ht
    have hl : (n:ℝ)+(labels (D K) false).card ≤ (labels (D K) true).card := by exact_mod_cast ht
    have hs : b + meanLabel K n m false ≤ meanLabel K n m true := by
      unfold meanLabel b
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right hl (by unfold freq; positivity)
    have h₁ : X A ≤ (W A:ℤ) := by have := delta_ge A; omega
    have h₂ : total (labels (D K) true) (ind true) A -
        total (labels (D K) false) (ind false) A ≤ (W A:ℝ) := by
      simp only [total,ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      unfold X events at h₁
      exact_mod_cast h₁
    have h₃ : b + deviation n m true A - deviation n m false A ≤ (W A:ℝ) := by
      unfold deviation
      linarith only [hs,h₂]
    linarith only [mul_le_mul_of_nonneg_left h₃ hb,
      sq_nonneg (b + deviation n m true A - deviation n m false A),
      sq_nonneg (deviation n m true A + deviation n m false A)]

private theorem late (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (hs : (2*C)^2 ≤ n) (hpos : 2 ≤ m) (hm : 12*m ≤ n)
    (ht : 576*n*C ≤ m^2) (hc : 0 < C)
    (hu : (C:ℝ)*(inflate n m - 1) ≤ 1) (hb : (C:ℝ) ≤ n*freq n m) :
    (C:ℝ) ≤ C*probability K m + 2305 := by
  let b := (n:ℝ)*freq n m
  have bp : 0 < b := lt_of_lt_of_le (by positivity : (0:ℝ)<C) hb
  have hG := (card_D K).trans (congrArg (2*·) hn)
  have hs' : (level (D K) m).Nonempty :=
    card_pos.mp (by rw [card_level hG]; exact Nat.choose_pos (by omega))
  have h := avg_mono (level (D K) m) (fun A => point hn he A m)
  rw [avg_const _ hs',avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_add,prob_eq] at h
  have hw := noise hn he C hs hpos hm ht
  have hv := label_var hn hm hu hb
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos bp)
  have hw' := mul_le_mul_of_nonneg_left hw bp.le
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) C)
  unfold b at *
  linarith only [hw',hv true,hv false,h',sq_nonneg ((n:ℝ)*freq n m)]

private theorem frequency (hn : Fintype.card K = n) (hm : 12*m ≤ n) :
    exp (-((m:ℝ)^2 / (4*n)) - 4*((m:ℝ)^3/(n:ℝ)^2)) ≤ freq n m := by
  have hG := (card_D K).trans (congrArg (2*·) hn)
  have g : D.mk true (0:K) ∈ labels (D K) true := by simp [labels,retained,dmul,done]
  have h := (sandwich hG (show 6*m ≤ Fintype.card (D K) by omega) g).1
  apply le_trans _ h
  rw [exp_le_exp,RegularAvoidance.lead,RegularAvoidance.err,hG]
  push_cast
  have hn' : 0 < n := hn ▸ Fintype.card_pos
  field_simp
  linarith [show 0 ≤ (n:ℝ)*m by positivity]

section Limits
variable {n m : ℕ → ℕ}
variable (hn : Tendsto (fun a => (n a:ℝ)) atTop atTop)
    (ht : Tendsto (fun a => (m a:ℝ)^2 / (4*n a) - log (n a:ℝ)) atTop atBot)
include hn ht

private theorem cubic :
    Tendsto (fun a => (m a:ℝ)^3 / (n a:ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun a => (4:ℝ)^3*(log (n a:ℝ))^3 / (n a:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp hn).const_mul ((4:ℝ)^3)
    simpa [Function.comp_def,mul_div_assoc] using h
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [ht.eventually (eventually_le_atBot 0),hn.eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a ha hn' hh
  have he := (div_le_iff₀ (by positivity : (0:ℝ)<4*n a)).mp (sub_nonpos.mp ha)
  have hl : ((m a:ℝ)^3/(n a:ℝ)^2)^2 ≤ (4:ℝ)^3*(log (n a:ℝ))^3 / (n a:ℝ) := by
    field_simp
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) he 3]
  exact lt_of_not_ge (fun h => (hl.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

private theorem capacity : ∀ᶠ a in atTop, 12*m a ≤ n a := by
  have h := (cubic hn ht).const_mul ((12:ℝ)^3)
  rw [mul_zero] at h
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    h.eventually (gt_mem_nhds zero_lt_one)] with a hn' ha
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,←mul_pow] at ha
  have h₁ : (12*(m a:ℝ))^3 < (n a:ℝ)^3 :=
    lt_of_lt_of_le ha (by nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n a : ℝ))])
  have h₂ : 12*(m a:ℝ) < (n a:ℝ) :=
    lt_of_not_ge (fun hh => h₁.not_ge (pow_le_pow_left₀ (by positivity) hh 3))
  exact_mod_cast h₂.le

private theorem lower :
    Tendsto (fun a => (n a:ℝ) * exp (-((m a:ℝ)^2/(4*n a)) -
      4*((m a:ℝ)^3/(n a:ℝ)^2))) atTop atTop := by
  have h := (tendsto_neg_atBot_atTop.comp ht).atTop_add ((cubic hn ht).const_mul (-4))
  apply (tendsto_exp_atTop.comp h).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with a ha
  simp only [Function.comp_apply]
  rw [neg_sub,sub_eq_add_neg,add_assoc,exp_add,exp_log ha]
  congr 2
  ring

end Limits

private theorem upper (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (m : ℕ) :
    probability K m ≤ 1 := by
  have h : (wins (D K) m true).card ≤ (2*Fintype.card K).choose m := by
    rw [←card_level (card_D K)]
    exact card_filter_le _ _
  unfold probability
  by_cases hz : (2*Fintype.card K).choose m = 0
  · simp [hz]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem result : Claim := by
  intro K _ _ _ m he hm ht
  let n := fun i => Fintype.card (K i)
  have hn : Tendsto (fun i => (n i:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp ht))
    filter_upwards with i
    have hp : (0:ℝ) < n i := by unfold n; positivity
    change exp (-((m i:ℝ)^2 / (4*n i) - log (n i:ℝ))) ≤ n i
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log hp)
    rw [neg_sub]
    exact sub_le_self _ (by positivity)
  have hcub := cubic hn ht
  have hcap := capacity hn ht
  have hlow := lower hn ht
  apply tendsto_order.mpr
  refine ⟨?_,fun b hb => Eventually.of_forall (fun i => (upper (K i) (m i)).trans_lt hb)⟩
  intro b hb
  obtain ⟨C,hC⟩ := exists_nat_gt (2305/(1-b))
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at hC
  have hc : 0 < C := by
    by_contra! h
    norm_num [show C=0 by omega] at hC
  have hp := margin_pos hc
  have he₁ : Tendsto (fun i => 1/(n i:ℝ) + 40*((m i:ℝ)^3/(n i:ℝ)^2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop hn).add (hcub.const_mul 40)
  have he₂ := hcub.const_mul ((C:ℝ)*8)
  rw [mul_zero] at he₂
  have hu : Tendsto (fun i => (C:ℝ)*(inflate (n i) (m i)-1)) atTop (𝓝 0) := by
    have h := (((continuous_exp.tendsto _).comp (hcub.const_mul 17)).sub_const 1).const_mul (C:ℝ)
    rw [mul_zero,exp_zero,sub_self,mul_zero] at h
    exact h
  filter_upwards [hm.eventually (eventually_ge_atTop 16),hm.eventually (eventually_ge_atTop C),
    hcap,hn.eventually (eventually_ge_atTop (((2*C)^2:ℕ):ℝ)),
    he₁.eventually (gt_mem_nhds hp),he₂.eventually (gt_mem_nhds (sq_pos_of_pos hp)),
    hu.eventually (gt_mem_nhds zero_lt_one),hlow.eventually (eventually_ge_atTop (C:ℝ))]
      with i hpos hcm hcap' hs h₁ h₂ hu' hl
  have h : (C:ℝ) ≤ C*probability (K i) (m i) + 2305 := by
    by_cases h : C*(m i)^2 ≤ n i
    · exact sparse (n:=n i) rfl (he i) hpos (by omega) hcm h
    by_cases h' : 576*n i*C ≤ (m i)^2
    · have hfreq := frequency (K:=K i) (n:=n i) rfl hcap'
      exact late (n:=n i) rfl (he i) (by exact_mod_cast hs) (by omega) hcap' h' hc hu'.le
        (hl.trans (mul_le_mul_of_nonneg_left hfreq (Nat.cast_nonneg _)))
    exact mid_bound (n:=n i) rfl (he i) (by omega) (by omega) hc (by omega) (by omega) h₁.le h₂.le
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) C)
  linarith only [h,hC]

#print axioms result
end DihedralBefore
