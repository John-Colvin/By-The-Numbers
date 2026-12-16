/-
Strict sign probabilities above the balance threshold in generalized dihedral groups

For K a finite abelian group with an element of order greater than two,
write n = |K| and j = |K[2]|. Choose a uniform m-element subset A of
its generalized dihedral group, m ≤ n. Put q = 2^m binom(n,m)/binom(2n,m).
If n → ∞ and m²/(4n) − log n → ∞ then nq → 0, and

  Pr(|AA| > |AA⁻¹|) = (1 + j/n + o(1)) nq,
  Pr(|AA| < |AA⁻¹|) = (j/n + o(1)) nq.

---

The terms o(1) are additive in the coefficients. No limit for j/n is required.
The proof bounds simultaneous omissions relative to one missing matching,
then uses monotonicity of this ratio to cover the entire range up to m = n.

For the fixed-size problem see R. Ascoli et al., Sum and difference sets
in generalized dihedral groups, §§1, 5, https://arxiv.org/abs/2210.00669.
For omission graphs see Y. Amit et al., Product and quotient set dominance
in finite groups, §3, https://arxiv.org/abs/2610.12912.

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
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace CriticalGroups
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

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

def J (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  univ.filter fun x : K => x = -x

def level (G : Type) [Fintype G] (m : ℕ) := (univ : Finset G).powersetCard m

/-- Number of m-sets which avoid a fixed perfect matching on 2n vertices. -/
def q (n m : ℕ) := 2^m * n.choose m

/-- True selects more products, false selects more quotients. -/
def wins (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) (d : Bool) :=
  (level G m).filter fun A =>
    (image₂ (op d) A A).card < (image₂ (op (!d)) A A).card

/-- n times the probability of avoiding one perfect matching. -/
noncomputable def scaleP (n m : ℕ) : ℝ :=
  (n:ℝ) * (q n m:ℝ) / (2*n).choose m

noncomputable def probSign (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) (d : Bool) :=
  ((wins G m d).card:ℝ) / (level G m).card

end CriticalGroups

namespace DihedralAfter
open CriticalGroups Filter Topology

def Claim : Prop := ∀ (K : ℕ → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (K i)] (m : ℕ → ℕ),
    (∀ i, ∃ x : K i, x ≠ -x) →
    (∀ i, m i ≤ Fintype.card (K i)) →
    Tendsto (fun i => Fintype.card (K i)) atTop atTop →
    Tendsto (fun i => (m i:ℝ)^2/(4*Fintype.card (K i)) -
      Real.log (Fintype.card (K i) : ℝ)) atTop atTop →
    Tendsto (fun i => scaleP (Fintype.card (K i)) (m i)) atTop (𝓝 0) ∧
    ∀ d : Bool, Tendsto (fun i =>
      probSign (D (K i)) (m i) d / scaleP (Fintype.card (K i)) (m i) -
      ((if d then (1:ℝ) else 0) + ((J (K i)).card:ℝ)/Fintype.card (K i))) atTop (𝓝 0)
end DihedralAfter

/-! ## Proofs -/

noncomputable section
namespace MomentLimit
def t (n m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)/(4*n)
end MomentLimit
end

namespace CriticalGroups.Noise
open Finset Filter Topology
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def actual (A : Finset G) (d : Bool) :=
  Fintype.card G - (image₂ (op d) A A).card
end CriticalGroups.Noise

namespace CriticalGroups
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

def retained (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  (univ : Finset G).filter fun g =>
    if d then g ≠ 1 ∧ g*g = 1 else (∀ x : G, g*x = x*g)

def scale (n k : ℕ) := (8*n)^k
def rem (n k : ℕ) := (8*n-k)^k

def labels (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  if d then retained G true else (retained G false).filter fun g => ∀ x : G, x*x ≠ g

def events (A : Finset G) (d : Bool) := (labels G d).filter fun g => g ∉ image₂ (op d) A A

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

theorem card_D (K : Type) [Fintype K] : Fintype.card (D K) = 2 * Fintype.card K := by
  rw [← Fintype.card_congr (equivD K),Fintype.card_prod,Fintype.card_bool]

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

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
namespace GraphDegrees
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
def Bounded (B : α → Finset α) (d : ℕ) :=
  (∀ x, x ∉ B x) ∧ (∀ x y, y ∈ B x ↔ x ∈ B y) ∧ (∀ x, #(B x) ≤ d)

def valid (B : α → Finset α) (m : ℕ) := ((univ : Finset α).powersetCard m).filter
  fun A => ∀ x ∈ A, ∀ y ∈ A, y ∉ B x

def prob (B : α → Finset α) (m : ℕ) : ℝ :=
  (valid B m).card / ((Fintype.card α).choose m : ℝ)

def total (B : α → Finset α) := ∑ x, #(B x)

def lead (B : α → Finset α) (m : ℕ) : ℝ :=
  -(total B:ℝ)*m*(m-1)/(2*(Fintype.card α:ℝ)^2)

def err (N d m : ℕ) : ℝ := 6*((d:ℝ)+1)^2*m^3/N^2

variable {B : α → Finset α} {d : ℕ}

private def hood (B : α → Finset α) (A : Finset α) := A.biUnion B
private def free (B : α → Finset α) (A : Finset α) := univ \ (A ∪ hood B A)
private def overlap (B : α → Finset α) (A : Finset α) (x : α) := #(B x ∩ hood B A)

omit [Fintype α] in
private theorem union_bound (h : Bounded B d) (A : Finset α) : #(hood B A) ≤ #A*d := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun x _ => h.2.2 x)).trans_eq (by simp)

omit [Fintype α] in
private theorem excess (B : α → Finset α) (A : Finset α) :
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

private theorem over_bound (h : Bounded B d) (A : Finset α) :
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

private theorem cost_bound (h : Bounded B d) (m : ℕ)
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
      apply (sum_le_sum (fun A ha => (sum_le_sum_of_subset (subset_univ _)).trans (over_bound h A))).trans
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

private theorem ratio (B : α → Finset α) (k : ℕ) (hk : k < Fintype.card α) :
    prob B (k+1) * (((Fintype.card α).choose k : ℝ)*(Fintype.card α-k)) =
      (#(valid B (k+1)) : ℝ)*(k+1) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (Fintype.card α) k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_add,Nat.cast_one] at e
  rw [←e,prob,←mul_assoc,div_mul_cancel₀]
  exact_mod_cast (Nat.choose_pos hk).ne'

private theorem zero (B : α → Finset α) : prob B 0 = 1 := by
  have e : valid B 0 = {∅} := by
    ext A;rw [mem,card_eq_zero,mem_singleton]
    constructor
    · exact And.left
    · intro h; simp [h]
  simp [prob,e]

private def load (B : α → Finset α) (m : ℕ) (w : α → ℕ) :=
  ∑ A ∈ valid B m, ∑ x ∈ A, w x

private theorem load_low (h : Bounded B d) (m : ℕ) (w : α → ℕ) (hw : ∀ x, w x ≤ d) :
    #(valid B m)*m*(∑ x, w x) ≤
      load B m w * Fintype.card α + #(valid B m)*m*((d+1)*m*d) := by
  cases m with
  | zero => simp
  | succ m =>
    let N := Fintype.card α
    let t := (∑ x, w x) - (d+1)*(m+1)*d
    have hf : #(valid B (m+1))*(m+1) ≤ #(valid B m)*N := by
      rw [←free_sum h]
      exact (sum_le_sum fun A _ => card_le_univ (free B A)).trans_eq (by simp [N])
    have hv : #(valid B m)*t ≤ load B (m+1) w := by
      have hd : load B (m+1) w = ∑ A ∈ valid B m, ∑ x ∈ free B A, w x :=
        (exchange h m (fun _ x => w x)).symm
      rw [hd,← smul_eq_mul (a:=#(valid B m)),← sum_const]
      apply sum_le_sum
      intro A ha
      have hs := size ha
      have hz := union_bound h A
      rw [(mem.mp ha).1] at hz
      have hc : (∑ x ∈ univ \ free B A, w x) ≤ (d+1)*(m+1)*d := by
        apply (sum_le_sum (fun x _ => hw x)).trans
        rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ]
        apply Nat.mul_le_mul_right
        rw [Nat.sub_le_iff_le_add]
        nlinarith
      have hu := sum_sdiff (f:=w) (subset_univ (free B A))
      unfold t
      omega
    have hs := Nat.mul_le_mul_right t hf
    rw [mul_right_comm _ N t] at hs
    have hv' := hs.trans (Nat.mul_le_mul_right N hv)
    have ht : (∑ x, w x) ≤ t+(d+1)*(m+1)*d := by unfold t; omega
    exact (Nat.mul_le_mul_left _ ht).trans (by rw [mul_add]; exact Nat.add_le_add_right hv' _)

private theorem load_high (h : Bounded B d) (m : ℕ) :
    load B m (fun x => #(B x)) * Fintype.card α ≤
    #(valid B m)*m*(total B) + #(valid B m)*m*((d+1)*m*d) := by
  let w (x : α) := d-#(B x)
  have h₁ : (∑ x, w x) + total B = Fintype.card α*d := by
    rw [total,← sum_add_distrib]
    simp [w,Nat.sub_add_cancel (h.2.2 _)]
  have h₂ : load B m w + load B m (fun x => #(B x)) = #(valid B m)*m*d := by
    rw [load,load,← sum_add_distrib,mul_assoc,← smul_eq_mul,← sum_const]
    refine sum_congr rfl (fun A ha => ?_)
    rw [← sum_add_distrib]
    simp [w,Nat.sub_add_cancel (h.2.2 _),(mem.mp ha).1]
  have hv := load_low h m w (fun _ => Nat.sub_le _ _)
  nlinarith only [hv,congrArg (· * Fintype.card α) h₂,
    congrArg (#(valid B m)*m * ·) h₁]

omit [Fintype α] in
private theorem hood_le (B : α → Finset α) (A : Finset α) :
    #(hood B A) ≤ ∑ x ∈ A, #(B x) := card_biUnion_le

private theorem high (h : Bounded B d) (m : ℕ) (hm : 2*(d+1)*m ≤ Fintype.card α) :
    let N := Fintype.card α
    N*(#(valid B (m+1))*(m+1)) + #(valid B m)*((total B+N)*m) ≤
      N*#(valid B m)*N + #(valid B m)*(3*(d+1)^2*m^2) := by
  intro N
  have t : #(valid B (m+1))*(m+1) + #(valid B m)*m + load B m (fun x => #(B x)) ≤
      #(valid B m)*N + cost B m := by
    unfold load cost
    rw [←free_sum h,← smul_eq_mul (a:=#(valid B m)),←sum_const,
        ← smul_eq_mul (a:=#(valid B m)),←sum_const,
        ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have := size ha
    have := excess B A
    unfold N
    dsimp only
    omega
  have hh := load_low h m (fun x => #(B x)) h.2.2
  have hc := cost_bound h m hm
  have ht := Nat.mul_le_mul_left N t
  unfold N total at *
  nlinarith only [hh,hc,ht,Nat.zero_le (#(valid B m)*d*m^2),Nat.zero_le (#(valid B m)*m^2)]

private theorem low (h : Bounded B d) (m : ℕ) :
    let N := Fintype.card α
    N*#(valid B m)*N ≤ N*(#(valid B (m+1))*(m+1)) +
      #(valid B m)*((total B+N)*m) + #(valid B m)*((d+1)^2*m^2) := by
  intro N
  have t : #(valid B m)*N ≤
      #(valid B (m+1))*(m+1) + #(valid B m)*m + load B m (fun x => #(B x)) := by
    unfold load
    rw [←free_sum h,← smul_eq_mul (a:=#(valid B m)),←sum_const,
        ← smul_eq_mul (a:=#(valid B m)),←sum_const,
        ←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have := size ha
    have := hood_le B A
    unfold N
    dsimp only
    omega
  have hh := load_high h m
  have ht := Nat.mul_le_mul_left N t
  unfold N at *
  nlinarith only [hh,ht,Nat.zero_le (#(valid B m)*d*m^2),Nat.zero_le (#(valid B m)*m^2)]

private theorem analytic {N k x y U V : ℝ} (hn : 0 < N) (hk : 0 ≤ k)
    (hx : k ≤ x) (hy : 0 ≤ y) (ht : y ≤ N*x) (hm : 2*x ≤ N)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h₀ : V*N ≤ U + V*x)
    (h₁ : N*V*N ≤ N*U + V*(y+N*k) + V*x^2)
    (h₂ : N*U + V*(y+N*k) ≤ N*V*N + V*(3*x^2)) :
    V*(N-k)*Real.exp (-y/N^2 - 6*x^2/N^2) ≤ U ∧
      U ≤ V*(N-k)*Real.exp (-y/N^2 + 6*x^2/N^2) := by
  have hh : 0 ≤ N-k := by linarith
  have xx : 0 ≤ x := by linarith
  constructor
  · rw [show -y/N^2 - 6*x^2/N^2 = -(y/N^2+6*x^2/N^2) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hu)
    field_simp
    have h₃ := mul_le_mul_of_nonneg_right hm (show 0 ≤ V*x^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₁ hn.le,
      mul_le_mul_of_nonneg_right h₀ (show 0 ≤ y+6*x^2 by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ V*x by positivity),
      h₃,show 0 ≤ V*N*x^2 by positivity]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hv hh))
    field_simp
    have hs : 2*k ≤ N := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₂ hn.le,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ V*x^2 by positivity),
      show 0 ≤ V*y*k by positivity]

private theorem step (h : Bounded B d) (k : ℕ) (hm : 2*(d+1)*(k+1) ≤ Fintype.card α) :
    let N : ℝ := Fintype.card α
    let a := -(total B:ℝ)*k/N^2
    let b := 6*((d:ℝ)+1)^2*k^2/N^2
    prob B k * Real.exp (a-b) ≤ prob B (k+1) ∧
      prob B (k+1) ≤ prob B k * Real.exp (a+b) := by
  intro N a b
  have hk : k < Fintype.card α := by nlinarith
  have hmk : 2*(d+1)*k ≤ Fintype.card α := by rw [Nat.mul_succ] at hm; omega
  have cn : (0:ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hk.le
  have cn' : 0 < N-k := sub_pos.mpr (by unfold N;exact_mod_cast hk)
  let V : ℝ := #(valid B k)
  let U : ℝ := (#(valid B (k+1)):ℝ)*(k+1)
  let x := ((d:ℝ)+1)*k
  let y := (total B:ℝ)*k
  have ht : total B ≤ Fintype.card α*d := by
    exact (sum_le_sum (s:=univ) fun x _ => h.2.2 x).trans_eq (by simp)
  have h₀ : V*N ≤ U + V*x := by
    unfold V N U x
    exact_mod_cast recur_low h k
  have h₁ : N*V*N ≤ N*U + V*(y+N*k) + V*x^2 := by
    unfold V U N x y
    rw [← add_mul,mul_pow]
    exact_mod_cast low h k
  have h₂ : N*U + V*(y+N*k) ≤ N*V*N + V*(3*x^2) := by
    unfold V U N x y
    rw [← add_mul,mul_pow,← mul_assoc 3]
    exact_mod_cast high h k hmk
  have hh := analytic (k:=(k:ℝ)) (N:=N) (x:=x) (y:=y)
    (by unfold N; exact_mod_cast (by omega : 0 < Fintype.card α))
    (Nat.cast_nonneg _) (by unfold x; nlinarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) k])
    (by unfold y; positivity) (by
      unfold y N x
      exact_mod_cast (show total B*k ≤ Fintype.card α*((d+1)*k) by
        nlinarith [Nat.mul_le_mul_right k ht]))
    (by unfold x N; rw [← mul_assoc]; exact_mod_cast hmk) (by unfold U; positivity) (by unfold V; positivity) h₀ h₁ h₂
  have ha : -y/N^2 = a := by unfold y a; ring
  have hb : 6*x^2/N^2 = b := by unfold x b; ring
  rw [ha,hb] at hh
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos cn cn')
    rw [ratio B k hk,prob,mul_mul_mul_comm,div_mul_cancel₀ _ cn.ne',mul_comm (Real.exp _),← mul_assoc]
    exact hh.1
  · apply le_of_mul_le_mul_right _ (mul_pos cn cn')
    rw [ratio B k hk,prob,mul_mul_mul_comm,div_mul_cancel₀ _ cn.ne',mul_comm (Real.exp _),← mul_assoc]
    exact hh.2

omit [DecidableEq α] in
private theorem inc (B : α → Finset α) (d k : ℕ) :
    let N := Fintype.card α
    lead B (k+1) = lead B k + (-(total B:ℝ)*k/(N:ℝ)^2) ∧
    err N d k + 6*((d:ℝ)+1)^2*k^2/(N:ℝ)^2 ≤ err N d (k+1) := by
  intro N
  unfold lead err
  push_cast
  constructor
  · unfold N; ring
  · rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]

theorem bounds (h : Bounded B d) (m : ℕ) (hm : 2*(d+1)*m ≤ Fintype.card α) :
    Real.exp (lead B m - err (Fintype.card α) d m) ≤ prob B m ∧
    prob B m ≤ Real.exp (lead B m + err (Fintype.card α) d m) := by
  induction m with
  | zero => simp [zero,lead,err]
  | succ m ih =>
    obtain ⟨lo,hi⟩ := ih (by rw [Nat.mul_succ] at hm;omega)
    obtain ⟨sl,sh⟩ := step h m hm
    obtain ⟨el,eh⟩ := inc B d m
    constructor
    · apply le_trans _ sl
      apply le_trans _ (mul_le_mul_of_nonneg_right lo (Real.exp_pos _).le)
      rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [el,eh]
    · apply sh.trans
      apply (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans
      rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [el,eh]

end GraphDegrees

namespace CriticalGroups
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
def both (d e : Bool) (g h : G) (x : G) : Finset G := {partner d g x,partner e h x}

theorem bd {d e : Bool} {g h : G} (a : g ∈ labels G d) (b : h ∈ labels G e) :
    GraphDegrees.Bounded (both d e g h) 2 := by
  obtain ⟨af,an⟩ := matching _ a
  obtain ⟨bf,bn⟩ := matching _ b
  refine ⟨fun x => by simp [both,Ne.symm (an x),Ne.symm (bn x)],?_,fun _ => card_le_two⟩
  intro x y
  simp only [both,mem_insert,mem_singleton]
  exact or_congr ⟨fun e => by rw [e,af x],fun e => by rw [e,af y]⟩
    ⟨fun e => by rw [e,bf x],fun e => by rw [e,bf y]⟩

variable {K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]

private theorem true_set (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] :
    labels (D K) true =
      ((J K).erase 0).image (D.mk false) ∪ univ.image (D.mk true) := by
  ext g
  obtain ⟨s,y⟩ := g
  cases s <;> simp [labels,retained,dmul,done,J,eq_neg_iff_add_eq_zero]

private theorem false_set (he : ∃ a : K, a ≠ -a) :
    labels (D K) false = (J K \ rooted K).image (D.mk false) := by
  ext g
  change (g ∈ (retained (D K) false).filter fun y => ∀ x, x*x ≠ y) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hg,hx⟩
    obtain ⟨x,hj,rfl⟩ := center_axis he hg
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hj,?_⟩,rfl⟩
    intro e
    obtain ⟨y,eq⟩ := (mem_filter.mp e).2
    exact hx (D.mk false y) (by simp [dmul,eq])
  · intro hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hx
    have h := (mem_filter.mp hj).2
    have no (y : K) : y+y ≠ x := fun e => hn (mem_filter.mpr ⟨hj,y,e⟩)
    constructor
    · simp only [retained,mem_filter,mem_univ,Bool.false_eq_true,ite_false,true_and]
      rintro ⟨s,y⟩
      cases s
      · simp [dmul,add_comm]
      · simp only [dmul,Bool.false_xor,Bool.xor_false,Bool.false_eq_true,ite_false,ite_true,sub_eq_add_neg]
        rw [←h,add_comm x]
    · rintro ⟨s,y⟩
      cases s
      · simp [dmul,no]
      · simpa [dmul] using no 0

theorem exact_labels (he : ∃ a : K, a ≠ -a) :
    #(labels (D K) true) = Fintype.card K + #(J K) - 1 ∧
    #(labels (D K) false) = #(J K) - #(rooted K) := by
  have d : Disjoint (((J K).erase 0).image (D.mk false)) (univ.image (D.mk true)) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    simp at hw
  have inj (s : Bool) : Function.Injective (D.mk s : K → D K) :=
    fun _ _ h => congrArg D.axis h
  have hj : 0 ∈ J K := by simp [J]
  have h := card_pos.mpr (show (J K).Nonempty from ⟨_,hj⟩)
  rw [true_set, false_set he,card_union_of_disjoint d,
    card_image_of_injective _ (inj false),card_image_of_injective _ (inj true),
    card_image_of_injective _ (inj false),card_univ,card_erase_of_mem hj,
    card_sdiff_of_subset (show rooted K ⊆ J K from filter_subset _ _)]
  omega

omit [Fintype K] [DecidableEq K] in
private theorem overlap_eq (g h x : D K)
    (e : partner true g x = partner false h x) : g*(x*x) = h := by
  change g*x = h*x⁻¹ at e
  rw [←mul_assoc,e,inv_mul_cancel_right]

theorem overlap_pairs (he : ∃ a : K, a ≠ -a) :
    #(((labels (D K) true) ×ˢ (labels (D K) false)).filter
      fun p => ∃ x, partner true p.1 x = partner false p.2 x) ≤ Fintype.card K := by
  let P := ((labels (D K) true) ×ˢ (labels (D K) false)).filter
    fun p => ∃ x, partner true p.1 x = partner false p.2 x
  have hp (p : ↥P) : ∃ y : K, p.val.1 * D.mk false (y+y) = p.val.2 := by
    obtain ⟨⟨s,x⟩,h⟩ := (mem_filter.mp p.property).2
    have a := overlap_eq _ _ _ h
    cases s
    · exact ⟨x,a⟩
    · exact ⟨0,by simpa [dmul] using a⟩
  choose f hf using hp
  have hc (p : ↥P) : p.val.2 = D.mk false p.val.2.axis ∧ p.val.2.axis+p.val.2.axis=0 := by
    have h := (mem_product.mp (mem_filter.mp p.property).1).2
    rw [false_set he] at h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    rw [←e]
    exact ⟨rfl,eq_neg_iff_add_eq_zero.mp (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
  let pick := Function.invFun (fun x : K => x+x)
  have inv (x : K) : pick (x+x) + pick (x+x) = x+x :=
    Function.invFun_eq (f:=fun t : K => t+t) ⟨x,rfl⟩
  let enc (p : ↥P) := pick (f p + f p) + p.val.2.axis
  have dec (p : ↥P) : enc p + enc p = f p + f p := by
    unfold enc
    rw [add_add_add_comm,(hc p).2,add_zero,inv]
  have inj : Function.Injective enc := by
    intro p r eq
    have t : f p + f p = f r + f r := by rw [←dec,eq,dec]
    have a : p.val.2.axis = r.val.2.axis := by
      unfold enc at eq
      rw [t] at eq;exact add_left_cancel eq
    have b : p.val.2 = r.val.2 := by rw [(hc p).1,(hc r).1,a]
    exact Subtype.ext (Prod.ext (mul_right_cancel ((hf p).trans
      (b.trans (by rw [t,hf])))) b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc inj

theorem overlap_size (he : ∃ a : K, a ≠ -a) (g h : D K)
    (_hg : g ∈ labels (D K) true) (_hh : h ∈ labels (D K) false) :
    2 * #{x | partner true g x = partner false h x} ≤ 3 * Fintype.card K := by
  let R := univ.filter fun x : K =>
    partner true g (D.mk false x) = partner false h (D.mk false x)
  have l : #R ≤ #(J K) := by
    rcases R.eq_empty_or_nonempty with a|⟨u,hu⟩
    · simp [a]
    apply card_le_card_of_injOn (fun x => x-u)
    · intro x hx
      have e := mul_left_cancel ((overlap_eq g h _ (mem_filter.mp hx).2).trans
        (overlap_eq g h _ (mem_filter.mp hu).2).symm)
      have t : x+x=u+u := congrArg D.axis e
      exact mem_filter.mpr ⟨mem_univ _,eq_neg_iff_add_eq_zero.mpr
        (by rw [sub_add_sub_comm,t,sub_self])⟩
    · exact fun _ _ _ _ e => sub_left_inj.mp e
  have sub : (univ.filter fun x => partner true g x = partner false h x) ⊆
      R.image (D.mk false) ∪ univ.image (D.mk true) := by
    rintro ⟨s,y⟩ h
    cases s
    · exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
  have a := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans l) (card_image_le.trans card_univ.le)))
  have b := torsion he
  omega

theorem rare_degree (he : ∃ x : K, x ≠ -x) {g h : D K}
    (hg : g ∈ labels (D K) true) (hh : h ∈ labels (D K) false) :
    5 * Fintype.card K ≤ 2 * GraphDegrees.total (both true false g h) := by
  have ha := overlap_size he g h hg hh
  have ht (x : D K) : (both true false g h x).card +
      (if partner true g x = partner false h x then 1 else 0) = 2 := by
    unfold both
    split
    next h => simp [h]
    next h => simp [h]
  have hs := sum_congr (s₁ := univ) rfl (fun x _ => ht x)
  simp only [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,card_univ,card_D,Nat.cast_id] at hs
  unfold GraphDegrees.total
  omega

end CriticalGroups

namespace CriticalGroups.Noise
open Finset Filter Topology
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def extra (A : Finset G) (d : Bool) :=
  (univ.filter fun g => g ∉ labels G d ∧ g ∉ image₂ (op d) A A).card

def failures (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :=
  (level G m).filter fun A => ∃ d, (events A d).card ≠ actual A d

theorem split (A : Finset G) (d : Bool) : actual A d = (events A d).card + extra A d := by
  let L := labels G d
  let M := image₂ (op d) A A
  have h : (univ \ M).filter (· ∈ L) = events A d := by
    ext; simp [events,L,M,and_comm]
  have h' : ((univ \ M).filter (· ∉ L)).card = extra A d := by
    unfold extra
    congr 1
    ext; simp [L,M,and_comm]
  have he := card_filter_add_card_filter_not (s:=univ \ M) (fun x => x ∈ L)
  rw [h,h',card_sdiff_of_subset (subset_univ _),card_univ] at he
  exact he.symm

theorem fail_le (m : ℕ) : #(failures G m) ≤
    (∑ A ∈ level G m, extra A true) + ∑ A ∈ level G m, W A := by
  rw [failures,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro A _
  split
  · rename_i h
    obtain ⟨d,hd⟩ := h
    rw [split] at hd
    change 1 ≤ extra A true + extra A false
    cases d <;> omega
  · exact Nat.zero_le _

variable {n m k : ℕ}

private theorem extra_sum (hn : Fintype.card G = 2*n) (hpos : 0 < m)
    (hk : 24*k ≤ n) (hm : 2*k ≤ m) :
    (∑ A ∈ level G m, extra A true) * scale n k ≤ (2*n * rem n k) * q n m := by
  have h (g : G) :
      (∑ A ∈ level G m, if g ∉ labels G true ∧ g ∉ image₂ (op true) A A then 1 else 0) *
        scale n k ≤ q n m * rem n k := by
    by_cases hg : g ∈ labels G true
    · simp [hg]
    simp only [hg,not_false_eq_true,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    exact residual hn hpos hk hm true hg
  simp only [extra,card_filter]
  rw [sum_comm,sum_mul]
  apply (sum_le_sum (s := univ) (fun g _ => h g)).trans
  simp [hn]
  ring_nf
  exact le_rfl

variable {K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]

theorem finite (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x) (C : ℕ)
    (hs : (2*C)^2 ≤ n) (r : ℕ) (hr : r ≤ m) (hpos : 2 ≤ r) (hm : 12*r ≤ n)
    (ht : 576*n*C ≤ r^2) : C * #(failures (D K) m) ≤ n*q n m := by
  have hn' := (card_D K).trans (congrArg (2*·) hn)
  have np : 0 < n := hn ▸ Fintype.card_pos
  let k := r/2
  have hk : 24*k ≤ n := by unfold k; omega
  have hkm : 2*k ≤ m := by unfold k; omega
  have hz : 8*n*(8*C) ≤ k^2 := by
    have hm' : r ≤ 3*k := by unfold k; omega
    nlinarith only [ht,Nat.pow_le_pow_left hm' 2]
  have hr : 8*C * rem n k ≤ scale n k :=
    (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=8*C)).le).trans (dyadic np hk hz)
  have hsq : 2*C*n.sqrt ≤ n := by
    by_cases e : n.sqrt ≤ 2*C
    · nlinarith only [hs,Nat.mul_le_mul_left (2*C) e]
    · nlinarith only [Nat.sqrt_le n,Nat.mul_le_mul_right n.sqrt (le_of_not_ge e)]
  have htotal : #(failures (D K) m) * scale n k ≤
      (4*n*rem n k + n.sqrt*scale n k)*q n m := by
    apply (Nat.mul_le_mul_right _ (fail_le m)).trans
    rw [add_mul]
    have a := extra_sum hn' (by omega : 0 < m) hk hkm
    have b := W_sum hn he (by omega : 0 < m) hk hkm
    exact (Nat.add_le_add a b).trans_eq (by ring)
  have hc : C * (4*n*rem n k + n.sqrt*scale n k) ≤ n * scale n k := by
    linarith only [Nat.mul_le_mul_left n hr,Nat.mul_le_mul_right (scale n k) hsq]
  have sp : 0 < scale n k := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ sp
  linarith only [Nat.mul_le_mul_left C htotal,Nat.mul_le_mul_right (q n m) hc]

end CriticalGroups.Noise

namespace CriticalGroups
open Finset MomentLimit
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {n r m : ℕ}

def joint (d e : Bool) (g h : G) (m : ℕ) := Save.sets (partner d g) (partner e h) m

/-- Relative to a matching, the number of sets avoiding two permutations is nonincreasing in the sample size. -/
theorem propagate (hn : Fintype.card G = 2*n) (d e : Bool) (g h : G) (hr : r ≤ m)
    (C : ℝ) (hb : (#(joint d e g h r):ℝ) ≤ q n r * C) :
    (#(joint d e g h m):ℝ) ≤ q n m * C := by
  induction m,hr using Nat.le_induction with
  | base => exact hb
  | succ m _ ih =>
    have H := Save.extend_upper hn (partner_inj d g) (partner_inj e h) m
    have h₁ : (#(joint d e g h (m+1)):ℝ)*(↑(m+1:ℕ):ℝ) ≤
        (#(joint d e g h m):ℝ)*↑(2*(n-m):ℕ) := by
      exact_mod_cast (le_of_add_le_left H)
    have h₂ : (q n (m+1):ℝ)*(↑(m+1:ℕ):ℝ) = (q n m:ℝ)*↑(2*(n-m):ℕ) := by
      exact_mod_cast Save.q_rec n m
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(m+1:ℕ))
    rw [mul_right_comm (↑(q n (m+1)):ℝ),h₂,mul_right_comm]
    exact h₁.trans (mul_le_mul_of_nonneg_right ih (by positivity))

theorem joint_eq (d e : Bool) (g h : G) (m : ℕ) :
    joint d e g h m = GraphDegrees.valid (both d e g h) m := by
  ext A
  simp only [joint,Save.sets,valid,GraphDegrees.valid,mem_filter,mem_inter,both,mem_insert,mem_singleton]
  grind


def loss (n r : ℕ) := GraphDegrees.err (2*n) 2 r
def common (n r : ℕ) := Real.exp (-t n r + 2*loss n r)
def unusual (n r : ℕ) := Real.exp (-(1/4:ℝ)*t n r + 2*loss n r)

private theorem at_one (hn : Fintype.card G = 2*n) (hr : 12*r ≤ n) {d : Bool} {g : G}
    (hg : g ∈ labels G d) :
    Real.exp (-t n r - loss n r) ≤ (q n r:ℝ)/(2*n).choose r ∧
    (q n r:ℝ)/(2*n).choose r ≤ Real.exp (-t n r + loss n r) := by
  have h := GraphDegrees.bounds (bd hg hg) r (by omega)
  have hc : GraphDegrees.total (both d d g g) = 2*n := by
    simp [GraphDegrees.total,both,hn]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := Fintype.card_pos (α:=G);omega)
  have hl : GraphDegrees.lead (both d d g g) r = -t n r := by
    rw [GraphDegrees.lead,hc,hn,t]
    push_cast
    field_simp; ring
  have he : GraphDegrees.valid (both d d g g) r = misses (op d) g r := by
    rw [←joint_eq,valid_eq,joint,Save.sets,inter_self]
  have h' := h
  rw [GraphDegrees.prob,he,misses_card hn r d hg,hl,hn] at h'
  exact h'

private theorem at_pair (hn : Fintype.card G = 2*n) (hr : 12*r ≤ n) (hm : r ≤ m)
    {d e : Bool} {g h : G} (hg : g ∈ labels G d) (hh : h ∈ labels G e) (b : ℝ)
    (ht : 2*(1+b)*n ≤ (GraphDegrees.total (both d e g h):ℝ)) :
    (#(joint d e g h m):ℝ) ≤ (q n m:ℝ)*Real.exp (-b*t n r + 2*loss n r) := by
  have H := (GraphDegrees.bounds (bd hg hh) r (by omega)).2
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := Fintype.card_pos (α:=G);omega)
  have hl : GraphDegrees.lead (both d e g h) r ≤ -(1+b)*t n r := by
    have hs : 0 ≤ (r:ℝ)*((r:ℝ)-1) := by
      cases r
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    rw [GraphDegrees.lead,hn,t]
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ht hs]
  apply propagate hn d e g h hm
  have hD : 0 < ((2*n).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ 2*n)
  rw [GraphDegrees.prob,←joint_eq,hn] at H
  apply (div_le_div_iff_of_pos_right hD).mp
  rw [mul_div_right_comm]
  refine H.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (at_one hn hr hg).1 (Real.exp_pos _).le))
  rw [←Real.exp_add,Real.exp_le_exp]
  unfold loss
  linarith

private theorem ordinary (hn : Fintype.card G = 2*n) (hr : 12*r ≤ n) (hm : r ≤ m)
    {d e : Bool} {g h : G} (hg : g ∈ labels G d) (hh : h ∈ labels G e)
    (hne : ∀ x, partner d g x ≠ partner e h x) :
    (#(joint d e g h m):ℝ) ≤ (q n m:ℝ)*common n r := by
  have ht : GraphDegrees.total (both d e g h) = 2*n*2 := by
    simp [GraphDegrees.total,both,hne,hn]
  simpa [common] using at_pair hn hr hm hg hh 1 (by rw [ht]; push_cast; linarith)

private theorem q_upper (hr : r ≤ m) (h : m ≤ n) (C : ℝ) (hc : 0 ≤ C)
    (hb : (q n r:ℝ) ≤ ((2*n).choose r:ℝ)*C) :
    (q n m:ℝ) ≤ ((2*n).choose m:ℝ)*C := by
  induction m,hr using Nat.le_induction with
  | base => exact hb
  | succ m _ ih =>
    have a : (q n (m+1):ℝ)*(↑(m+1:ℕ):ℝ) = (q n m:ℝ)*↑(2*(n-m):ℕ) := by
      exact_mod_cast Save.q_rec n m
    have b : ((2*n).choose (m+1):ℝ)*(↑(m+1:ℕ):ℝ) =
        ((2*n).choose m:ℝ)*↑(2*n-m:ℕ) := by exact_mod_cast Nat.choose_succ_right_eq (2*n) m
    have c : (↑(2*(n-m):ℕ):ℝ) ≤ ↑(2*n-m:ℕ) := by exact_mod_cast (show 2*(n-m) ≤ 2*n-m by omega)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(m+1:ℕ))
    rw [a,mul_right_comm _ C,b,mul_right_comm _ _ C]
    exact mul_le_mul (ih (by omega)) c (by positivity) (by positivity)


private theorem incidence (d e : Bool) (m : ℕ) (P : Finset (G × G))
    (hp : P ⊆ labels G d ×ˢ labels G e) :
    (∑ A ∈ level G m, #(P.filter fun p => p.1 ∈ events A d ∧ p.2 ∈ events A e)) =
      ∑ p ∈ P, #(joint d e p.1 p.2 m) := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p h
  obtain ⟨hg,hh⟩ := mem_product.mp (hp h)
  rw [←card_filter]
  congr 1
  ext A
  rw [mem_filter]
  by_cases ha : A ∈ level G m
  · rw [event_mem d hg ha,event_mem e hh ha,joint,Save.sets,mem_inter,and_iff_right ha]
  · simp only [ha,false_and,joint,Save.sets,mem_inter,valid,mem_filter]
    exact iff_of_false id (fun h => ha h.1.1)

private theorem same_type (hn : Fintype.card G = 2*n) (hr : 12*r ≤ n) (hm : r ≤ m)
    (d : Bool) :
    ((∑ A ∈ level G m, ((events A d).card * (events A d).card - (events A d).card) : ℕ):ℝ) ≤
      (2*(n:ℝ))^2 * (q n m * common n r) := by
  let P := (labels G d).offDiag
  have hp : P ⊆ labels G d ×ˢ labels G d := fun _ h => by
    obtain ⟨a,b,_⟩ := mem_offDiag.mp h
    exact mem_product.mpr ⟨a,b⟩
  have e (A : Finset G) :
      (P.filter fun p => p.1 ∈ events A d ∧ p.2 ∈ events A d) = (events A d).offDiag := by
    ext p
    simp only [P,mem_filter,mem_offDiag,events]
    tauto
  have he := incidence d d m P hp
  simp only [e,offDiag_card] at he
  rw [he,Nat.cast_sum]
  refine (sum_le_sum fun p h => ordinary hn hr hm (mem_offDiag.mp h).1
    (mem_offDiag.mp h).2.1 (different d (mem_offDiag.mp h).2.2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hb : P.card ≤ (2*n)^2 := by
    rw [←hn,sq,←Fintype.card_prod]
    exact card_le_univ _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by unfold common; positivity)

variable {K : Type} [Fintype K] [DecidableEq K] [AddCommGroup K]

private theorem mixed (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (hr : 12*r ≤ n) (hm : r ≤ m) :
    ((∑ A ∈ level (D K) m, (events A true).card * (events A false).card : ℕ):ℝ) ≤
      (2*(n:ℝ))^2 * (q n m * common n r) + n * (q n m * unusual n r) := by
  subst n
  let n := Fintype.card K
  let P := labels (D K) true ×ˢ labels (D K) false
  let clash (p : D K × D K) := ∃ x, partner true p.1 x = partner false p.2 x
  have e (A : Finset (D K)) :
      (P.filter fun p => p.1 ∈ events A true ∧ p.2 ∈ events A false) =
        events A true ×ˢ events A false := by
    ext p
    simp only [P,mem_filter,mem_product,events]
    tauto
  have a := incidence true false m P (Subset.refl P)
  simp only [e,card_product] at a
  rw [a,Nat.cast_sum]
  have b (p) (hp : p ∈ P) :
      (#(joint true false p.1 p.2 m):ℝ) ≤
        (q n m:ℝ)*common n r + if clash p then (q n m:ℝ)*unusual n r else 0 := by
    obtain ⟨hg,hh⟩ := mem_product.mp hp
    split
    · refine le_trans ?_ (le_add_of_nonneg_left (by unfold common; positivity))
      exact at_pair (card_D K) hr hm hg hh (1/4) (by
        have h : 5*(n:ℝ) ≤ 2*(GraphDegrees.total (both true false p.1 p.2):ℝ) := by
          exact_mod_cast rare_degree he hg hh
        linarith)
    next h =>
      rw [add_zero]
      exact ordinary (card_D K) hr hm hg hh (fun x hx => h ⟨x,hx⟩)
  refine (sum_le_sum b).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hb : P.card ≤ (2*n)^2 := by
    rw [show 2*n = Fintype.card (D K) from (card_D K).symm,sq,←Fintype.card_prod]
    exact card_le_univ _
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by unfold common; positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast overlap_pairs he) (by unfold unusual; positivity))


open Noise

private theorem arithmetic (x y v w : ℕ)
    (u : ℕ) (hu : u = if w < v then 1 else 0)
    (b : ℕ) (hb : b = 0 → x = v ∧ y = w) :
    u ≤ x + b ∧ x ≤ u + b + (x*x-x) + x*y := by
  have hy : x > 0 → y > 0 → x ≤ x*y := fun _ h =>
    (mul_one x).symm.le.trans (Nat.mul_le_mul_left _ h)
  have hx : 2 ≤ x → x ≤ x*x-x := by
    intro h
    have := Nat.mul_le_mul_left x h
    omega
  split at hu <;> by_cases h : b=0 <;> try specialize hb h
  all_goals
    by_cases e : 2 ≤ x
    · have := hx e;omega
    by_cases f : 0 < x ∧ 0 < y
    · have := hy f.1 f.2;omega
    omega

private theorem sign_count (hn : Fintype.card G = 2*n) (m : ℕ) (d : Bool) :
    #(wins G m d) ≤ #(labels G d)*q n m + #(failures G m) ∧
    #(labels G d)*q n m ≤ #(wins G m d) + #(failures G m) +
      (∑ A ∈ level G m, ((events A d).card * (events A d).card - (events A d).card)) +
      ∑ A ∈ level G m, (events A true).card * (events A false).card := by
  let u (A : Finset G) := if (image₂ (op d) A A).card < (image₂ (op (!d)) A A).card then 1 else 0
  let b (A : Finset G) := if ∃ e, (events A e).card ≠ actual A e then 1 else 0
  have a (A : Finset G) :
      u A ≤ #(events A d) + b A ∧ #(events A d) ≤ u A + b A +
        (#(events A d)* #(events A d)-#(events A d)) +
          #(events A true)* #(events A false) := by
    have h₁ := card_le_univ (image₂ (op d) A A)
    have h₂ := card_le_univ (image₂ (op (!d)) A A)
    have hu : u A = if actual A (!d) < actual A d then 1 else 0 := by
      unfold actual u
      split_ifs <;> omega
    have hb : b A = 0 → #(events A d) = actual A d ∧ #(events A (!d)) = actual A (!d) := by
      unfold b
      split
      · simp
      next h => push Not at h; exact fun _ => ⟨h d,h (!d)⟩
    have H := arithmetic _ _ _ _ _ hu _ hb
    cases d <;> simpa [mul_comm] using H
  have h : ∑ A ∈ level G m, (events A d).card = #(labels G d)*q n m := events_sum hn m d
  rw [←h,wins,failures,card_filter,card_filter]
  simp only [←sum_add_distrib]
  exact ⟨sum_le_sum fun A _ => (a A).1,sum_le_sum fun A _ => (a A).2⟩


private theorem label_error (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    {C : ℕ} (hc : 0 < C) (hs : (2*C)^2 ≤ n) (d : Bool) :
    let a := (if d then (1:ℝ) else 0) + ((J K).card:ℝ)/n
    ((labels (D K) d).card:ℝ) ≤ n*a ∧ n*a ≤ ((labels (D K) d).card:ℝ) + (n:ℝ)/C := by
  subst n
  let n := Fintype.card K
  have h₀ : 0 < n := Fintype.card_pos
  have h₁ : (0:ℝ) < n := by exact_mod_cast h₀
  have hb : C*n.sqrt ≤ n := by
    by_cases e : n.sqrt ≤ 2*C
    · change (2*C)^2 ≤ n at hs
      nlinarith only [hs,Nat.mul_le_mul_left C e,Nat.zero_le (C^2)]
    · nlinarith only [Nat.sqrt_le n,Nat.mul_le_mul_right n.sqrt (le_of_not_ge e),Nat.zero_le (C*n.sqrt)]
  have a : (n.sqrt:ℝ) ≤ (n:ℝ)/C := by
    rw [le_div_iff₀ (by positivity),mul_comm];exact_mod_cast hb
  have b : (1:ℝ) ≤ (n.sqrt:ℝ) := by
    exact_mod_cast (Nat.le_sqrt.mpr (by omega : 1*1 ≤ n))
  dsimp only
  change (#(labels (D K) d):ℝ) ≤ (n:ℝ)*_ ∧ (n:ℝ)*_ ≤ _ + (n:ℝ)/_
  rw [mul_add,mul_div_cancel₀ _ h₁.ne']
  cases d with
  | false =>
    have e := (exact_labels he).2
    rw [e,Nat.cast_sub (card_le_card (show rooted _ ⊆ J K from filter_subset _ _))]
    have f : ((rooted K).card:ℝ) ≤ n.sqrt := by exact_mod_cast rooted_size (K:=K)
    simp only [Bool.false_eq_true,ite_false,mul_zero,zero_add]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (rooted K).card]
  | true =>
    rw [(exact_labels he).1,Nat.cast_sub (by have := Fintype.card_pos (α:=K);omega)]
    simp only [Nat.cast_add,Nat.cast_one,ite_true,mul_one]
    unfold n at *
    constructor <;> linarith

private theorem scale_upper (hn : Fintype.card K = n) (hr : 12*r ≤ n)
    (hm : r ≤ m) (h : m ≤ n) : scaleP n m ≤ (n:ℝ)*common n r := by
  have hg : D.mk true (0:K) ∈ labels (D K) true := by simp [labels,retained,dmul,done]
  have hK := (card_D K).trans (congrArg (2*·) hn)
  have he := (at_one hK hr hg).2
  have hd : 0 < ((2*n).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ 2*n)
  have hd' : 0 < ((2*n).choose m:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2*n)
  rw [scaleP,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hd',mul_comm]
  apply q_upper hm h _ (by unfold common; positivity)
  rw [mul_comm,←div_le_iff₀ hd]
  have hl : 0 ≤ loss n r := by unfold loss GraphDegrees.err; positivity
  exact he.trans (Real.exp_le_exp.mpr (by linarith))

theorem finite_sign (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x)
    (C : ℕ) (hc : 0 < C) (hs : (2*C)^2 ≤ n) (hr : r ≤ m) (h : m ≤ n)
    (hpos : 2 ≤ r) (hm : 12*r ≤ n) (ht : 576*n*C ≤ r^2) (d : Bool) :
    |probSign (D K) m d / scaleP n m -
      ((if d then (1:ℝ) else 0) + ((J K).card:ℝ)/n)| ≤
    2/(C:ℝ) + 8*((n:ℝ)*common n r) + unusual n r := by
  let a := (if d then (1:ℝ) else 0) + ((J K).card:ℝ)/n
  let x := (#(wins (D K) m d):ℝ)
  let y := (#(labels (D K) d):ℝ)
  let z := (#(failures (D K) m):ℝ)
  let s := ((∑ A ∈ level (D K) m, ((events A d).card * (events A d).card -
    (events A d).card) : ℕ):ℝ)
  let b := ((∑ A ∈ level (D K) m, (events A true).card * (events A false).card : ℕ):ℝ)
  have np : 0 < n := by omega
  have qp : (0:ℝ) < q n m := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.choose_pos h)
  have dp : (0:ℝ) < (2*n).choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2*n)
  have hK := (card_D K).trans (congrArg (2*·) hn)
  have e : probSign (D K) m d / scaleP n m = x / ((n:ℝ)*q n m) := by
    rw [probSign,level,card_powersetCard,card_univ,hK,scaleP,div_div_div_cancel_right₀ dp.ne']
  have hu : x ≤ y * q n m + z := by unfold x y z; exact_mod_cast (sign_count hK m d).1
  have hl : y * q n m ≤ x + z + s + b := by unfold x y z s b; exact_mod_cast (sign_count hK m d).2
  have hf : z ≤ (n:ℝ)*q n m/C := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    unfold z
    exact_mod_cast Noise.finite hn he C hs r hr hpos hm ht
  have hy : y ≤ (n:ℝ)*a ∧ (n:ℝ)*a ≤ y + (n:ℝ)/C := label_error hn he hc hs d
  have hu' := mul_le_mul_of_nonneg_right hy.1 qp.le
  have hl' := mul_le_mul_of_nonneg_right hy.2 qp.le
  have h₁ : s ≤ (2*(n:ℝ))^2 * (q n m * common n r) := same_type hK hm hr d
  have h₂ : b ≤ (2*(n:ℝ))^2 * (q n m * common n r) + n * (q n m * unusual n r) := mixed hn he hm hr
  have hs' : 0 ≤ s := Nat.cast_nonneg _
  have hb' : 0 ≤ b := Nat.cast_nonneg _
  have hz' : 0 ≤ z := Nat.cast_nonneg _
  change |probSign (D K) m d / scaleP n m - a| ≤ _
  rw [e,abs_le,le_sub_iff_add_le,le_div_iff₀ (by positivity),sub_le_iff_le_add,
    div_le_iff₀ (by positivity)]
  simp only [div_eq_mul_inv] at hf hl' ⊢
  constructor <;> linarith only [hu,hl,hf,hu',hl',h₁,h₂,hs',hb',hz']

end CriticalGroups

namespace MomentLimit
open Filter Topology CriticalGroups
variable {n m : ℕ → ℕ}

/-- Stop the graph estimate before the cubic error becomes significant. -/
def cap (n m : ℕ) := min m ⌊Real.sqrt (8*(n:ℝ)*Real.log (n:ℝ))⌋₊

theorem nreal (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => (n a : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hn

theorem logtop (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => Real.log (n a : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (nreal hn)

private theorem size (hn : Tendsto n atTop atTop) :
    ∀ᶠ a in atTop, (cap (n a) (m a):ℝ)^2 ≤ 17*(n a:ℝ)*Real.log (n a:ℝ) := by
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1)] with a ha
  have hl := Real.log_nonneg ha
  have e : (cap (n a) (m a):ℝ) ≤ Real.sqrt (8*(n a:ℝ)*Real.log (n a:ℝ)) := by
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) e 2
  rw [Real.sq_sqrt (by positivity)] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n a)) hl]

private theorem cubic (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => (cap (n a) (m a) : ℝ)^3/(n a : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun a => (17:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (nreal hn)).const_mul ((17:ℝ)^3)
    simpa [Function.comp_def,mul_div_assoc] using h
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [size (m:=m) hn,(nreal hn).eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a ha hn' hh
  have hl : ((cap (n a) (m a) : ℝ)^3/(n a : ℝ)^2)^2 ≤ (17:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ) := by
    field_simp
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) ha 3]
  exact lt_of_not_ge (fun h => (hl.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

private theorem capacity (hn : Tendsto n atTop atTop)
    (d : ℕ) : ∀ᶠ a in atTop, 2*(d+1)*cap (n a) (m a) ≤ 2*n a := by
  have h := (cubic (m:=m) hn).const_mul (((d+1 : ℕ) : ℝ)^3)
  rw [mul_zero] at h
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1),
    h.eventually (gt_mem_nhds zero_lt_one)] with a hn' ha
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at ha
  have h₁ : (((d+1 : ℕ) : ℝ) * cap (n a) (m a))^3 < (n a : ℝ)^3 :=
    lt_of_lt_of_le ha (by nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n a : ℝ))])
  have h₂ : ((d+1 : ℕ) : ℝ) * cap (n a) (m a) < (n a : ℝ) :=
    lt_of_not_ge (fun hh => h₁.not_ge (pow_le_pow_left₀ (by positivity) hh 3))
  have h₃ : (d+1)*cap (n a) (m a) < n a := by exact_mod_cast h₂
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₃.le


private theorem above (hn : Tendsto n atTop atTop) (hm : ∀ i, m i ≤ n i)
    (ht : Tendsto (fun i => (m i:ℝ)^2/(4*n i) - Real.log (n i:ℝ)) atTop atTop) :
    Tendsto (fun i => t (n i) (cap (n i) (m i)) - Real.log (n i:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b+1)),
    (logtop hn).eventually (eventually_ge_atTop (b+1)),
    (nreal hn).eventually (eventually_ge_atTop 1)] with i he hl h₀
  let r := ⌊Real.sqrt (8*(n i:ℝ)*Real.log (n i:ℝ))⌋₊
  have hp : 0 < 4*(n i:ℝ) := by linarith
  have hm' : (m i:ℝ) ≤ n i := by exact_mod_cast hm i
  rw [le_sub_iff_add_le,t,le_div_iff₀ hp]
  by_cases hc : m i ≤ r
  · rw [show cap (n i) (m i) = m i from min_eq_left hc]
    rw [le_sub_iff_add_le,le_div_iff₀ hp] at he
    nlinarith
  · rw [show cap (n i) (m i) = r from min_eq_right (le_of_not_ge hc)]
    have h₁ : (r:ℝ) ≤ m i := by exact_mod_cast (le_of_not_ge hc)
    have h₂ : Real.sqrt (8*(n i:ℝ)*Real.log (n i:ℝ)) < (r:ℝ)+1 := Nat.lt_floor_add_one _
    have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂.le 2
    rw [Real.sq_sqrt (by have := Real.log_nonneg h₀; positivity)] at h₃
    nlinarith only [h₀,h₁,h₃,hm',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (n i))]

private theorem loss_zero (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => loss (n i) (cap (n i) (m i))) atTop (𝓝 0) := by
  have h := (cubic (m:=m) hn).const_mul (27/2:ℝ)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with i hi
  unfold loss GraphDegrees.err
  push_cast
  field_simp
  ring

private theorem decay (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun i => t (n i) (m i) - Real.log (n i:ℝ)) atTop atTop)
    (hl : Tendsto (fun i => loss (n i) (m i)) atTop (𝓝 0)) :
    Tendsto (fun i => (n i:ℝ)*common (n i) (m i)) atTop (𝓝 0) ∧
    Tendsto (fun i => unusual (n i) (m i)) atTop (𝓝 0) := by
  constructor
  · have ha : Tendsto (fun i => Real.log (n i:ℝ) + (-t (n i) (m i) + 2*loss (n i) (m i)))
        atTop atBot := by
      apply tendsto_atBot.2
      intro b
      filter_upwards [ht.eventually (eventually_ge_atTop (2-b)),hl.eventually (gt_mem_nhds zero_lt_one)]
        with i h h'
      linarith
    apply (Real.tendsto_exp_atBot.comp ha).congr'
    filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with i hi
    rw [Function.comp_apply,Real.exp_add,Real.exp_log hi]
    rfl
  · apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (8-4*b)),hl.eventually (gt_mem_nhds zero_lt_one),
      (logtop hn).eventually (eventually_ge_atTop 0)] with i h h' h''
    linarith

end MomentLimit
#print axioms CriticalGroups.finite_sign

namespace DihedralAfter
open CriticalGroups MomentLimit Filter Topology

theorem result : Claim := by
  intro K _ _ _ m he hm hn ht
  let n (i : ℕ) := Fintype.card (K i)
  let r (i : ℕ) := cap (n i) (m i)
  have hr (i) : r i ≤ m i := min_le_left _ _
  have ha := above hn hm ht
  have hb : ∀ᶠ i in atTop, 12*r i ≤ n i := by
    filter_upwards [capacity (m:=m) hn 11] with i hi
    change 2*(11+1)*r i ≤ 2*n i at hi
    omega
  obtain ⟨h₁,h₂⟩ := decay hn ha (loss_zero hn)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    · exact Eventually.of_forall fun i => by unfold scaleP; positivity
    filter_upwards [hb] with i hi
    exact scale_upper (K:=K i) rfl hi (hr i) (hm i)
  intro d
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := exists_nat_gt (2/ε)
  have hc : (0:ℝ) < C := lt_trans (by positivity) hC
  have hc' : 0 < C := by exact_mod_cast hc
  have hsmall : (2:ℝ)/C < ε := by
    rw [div_lt_iff₀ hc,mul_comm]
    exact (div_lt_iff₀ hε).mp hC
  have hlim := ((h₁.const_mul 8).const_add (2/(C:ℝ))).add h₂
  rw [mul_zero,add_zero,add_zero] at hlim
  filter_upwards [hb,hn.eventually (eventually_ge_atTop ((2*C)^2)),
    ha.eventually (eventually_ge_atTop (144*(C:ℝ))),
    (logtop hn).eventually (eventually_ge_atTop 0),hlim.eventually (gt_mem_nhds hsmall)]
    with i hi hs htop hlog hε'
  have hn' : 0 < n i := Fintype.card_pos
  have hn'' : (0:ℝ) < n i := by exact_mod_cast hn'
  have hg : 144*(C:ℝ) ≤ t (n i) (r i) := le_trans htop (sub_le_self _ hlog)
  rw [t,le_div_iff₀ (by positivity)] at hg
  have hl : 576*n i*C ≤ (r i)^2 := by
    exact_mod_cast (show 576*(n i:ℝ)*C ≤ (r i:ℝ)^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) (r i)])
  have hpos : 2 ≤ r i := by
    have hp : 576*1*1 ≤ 576*n i*C :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') hc'
    by_contra! hh
    have := Nat.pow_le_pow_left (show r i ≤ 1 by omega) 2
    omega
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (finite_sign rfl (he i) C hc' hs (hr i) (hm i) hpos hi hl d) hε'

#print axioms result
end DihedralAfter
