/-
Independent Poisson limits for missing quotients and products in generalized dihedral groups

Let K be an abelian group of order n with an element of order greater than
two. Choose a uniform m-element subset A of its generalized dihedral group.
Suppose n → ∞, |K[2]|/n → α and m(m−1)/(4n) − log n → c.

The numbers of missing quotients and missing products converge jointly
to independent Poisson variables of means (1+α) exp(−c) and α exp(−c),
respectively.

---

K[2] consists of the rotations x with 2x = 0. Quotients are xy⁻¹ and
products are xy for all ordered pairs in A. The theorem gives every
joint point probability. Subtracting the missing product count from
the missing quotient count gives |AA| − |AA⁻¹|.

For the fixed-size problem see R. Ascoli et al., Sum and difference sets
in generalized dihedral groups, §§1, 5, https://arxiv.org/abs/2210.00669.
For omission graphs see Y. Amit et al., Product and quotient set dominance
in finite groups, §3, https://arxiv.org/abs/2610.12912.
For multivariate factorial moments see L. Federico, Phase transitions
and connectivity in random graphs (2020), Lemma 2.2.1.
https://pure.tue.nl/ws/portalfiles/portal/147808971/20200309_Federico.pdf#page=36

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
import Mathlib.Data.Nat.Choose.Bounds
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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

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

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

def J (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :=
  univ.filter fun x : K => x = -x

def level (G : Type) [Fintype G] (m : ℕ) := (univ : Finset G).powersetCard m
end CriticalGroups
noncomputable section
namespace MomentLimit
def t (n m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)/(4*n)
end MomentLimit
namespace PoissonMoments
noncomputable def poisson (l : ℝ) (i : ℕ) := Real.exp (-l) * l^i / i.factorial
end PoissonMoments
end
noncomputable section
namespace CriticalGroups.Noise
open Finset Filter Topology
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def actual (A : Finset G) (d : Bool) :=
  Fintype.card G - (image₂ (op d) A A).card

def point (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (m a b : ℕ) (f : Finset G → Bool → ℕ) : ℝ :=
  (((level G m).filter fun A => f A true = a ∧ f A false = b).card : ℝ) / (level G m).card

end CriticalGroups.Noise
end

namespace DihedralPoisson
open Filter Topology CriticalGroups

def Claim : Prop := ∀ (K : ℕ → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (K i)] (m : ℕ → ℕ) (α c : ℝ),
    (∀ i, ∃ x : K i, x ≠ -x) →
    Tendsto (fun i => Fintype.card (K i)) atTop atTop →
    Tendsto (fun i => ((J (K i)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 α) →
    Tendsto (fun i => MomentLimit.t (Fintype.card (K i)) (m i) -
      Real.log (Fintype.card (K i) : ℝ)) atTop (𝓝 c) →
    ∀ a b : ℕ, Tendsto (fun i => Noise.point (D (K i)) (m i) a b Noise.actual) atTop
      (𝓝 (PoissonMoments.poisson ((1+α)*Real.exp (-c)) a *
        PoissonMoments.poisson (α*Real.exp (-c)) b))
end DihedralPoisson

/-! ## Proofs -/
namespace CriticalGroups
open Finset
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

def retained (G : Type) [Group G] [Fintype G] [DecidableEq G] (d : Bool) :=
  (univ : Finset G).filter fun g =>
    if d then g ≠ 1 ∧ g*g = 1 else (∀ x : G, g*x = x*g)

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

theorem divide (T : Finset ι) (f : ι → ℝ) (d : ℝ) : (∑ i ∈ T, f i) / d = ∑ i ∈ T, f i / d := by
  simp only [div_eq_mul_inv,sum_mul]

end
end SignCriterion

noncomputable section
namespace CriticalGroups
open Finset SignCriterion
open scoped Classical
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}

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

theorem bounds_labels (he : ∃ a : K, a ≠ -a) :
    #(J K) - (Fintype.card K).sqrt ≤ #(labels (D K) false) ∧
    #(labels (D K) false) ≤ #(J K) := by
  rw [(exact_labels he).2]
  have h := rooted_size (K:=K)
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

open Filter
open scoped Topology

theorem label_limits (K : ℕ → Type) [∀ a, AddCommGroup (K a)] [∀ a, Fintype (K a)]
    [∀ a, DecidableEq (K a)] {α : ℝ} (he : ∀ a, ∃ x : K a, x ≠ -x)
    (hn : Tendsto (fun a => Fintype.card (K a)) atTop atTop)
    (hj : Tendsto (fun a => ((J (K a)).card:ℝ)/Fintype.card (K a)) atTop (𝓝 α)) :
    Tendsto (fun a => ((labels (D (K a)) true).card:ℝ)/Fintype.card (K a)) atTop (𝓝 (1+α)) ∧
    Tendsto (fun a => ((labels (D (K a)) false).card:ℝ)/Fintype.card (K a)) atTop (𝓝 α) := by
  let n (a : ℕ) := Fintype.card (K a)
  have hp (a : ℕ) : 0 < n a := Fintype.card_pos
  have hr (a : ℕ) : (0:ℝ) < n a := by exact_mod_cast hp a
  have ni : Tendsto (fun a => (1:ℝ)/n a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  constructor
  · have t := (hj.const_add 1).sub ni
    rw [sub_zero] at t
    apply t.congr'
    apply Eventually.of_forall
    intro a
    dsimp only
    rw [(exact_labels (he a)).1,Nat.cast_sub (by have := hp a;unfold n at this;omega),
      Nat.cast_add,Nat.cast_one,sub_div,add_div,div_self (hr a).ne']
  · have r : Tendsto (fun a => ((rooted (K a)).card:ℝ)/n a) atTop (𝓝 0) := by
      have t := ni.sqrt
      rw [Real.sqrt_zero] at t
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      · exact Eventually.of_forall (fun a => by positivity)
      apply Eventually.of_forall
      intro a
      have l : ((rooted (K a)).card:ℝ)^2 ≤ n a := by
        exact_mod_cast (show (rooted (K a)).card^2 ≤ n a from by
          rw [sq];exact Nat.le_sqrt.mp rooted_size)
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,sq (↑(n a):ℝ),←div_div]
      exact div_le_div_of_nonneg_right ((div_le_one (hr a)).mpr l) (hr a).le
    have t := hj.sub r
    rw [sub_zero] at t
    apply t.congr'
    apply Eventually.of_forall
    intro a
    dsimp only
    rw [(exact_labels (he a)).2,Nat.cast_sub (card_le_card (show rooted _ ⊆ J (K a) from filter_subset _ _)),sub_div]

end CriticalGroups
end
namespace CriticalGroups
open Finset RegularAvoidance
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def bags (G : Type) [Group G] [Fintype G] [DecidableEq G] (i j : ℕ) :=
  (labels G true).powersetCard i ×ˢ (labels G false).powersetCard j

def edges (p : Finset G × Finset G) (x : G) :=
  (p.1.image fun g => partner true g x) ∪ (p.2.image fun g => partner false g x)

def clash (A : Finset G) := ∃ g ∈ events A true, ∃ h ∈ events A false,
  ∃ x, partner true g x = partner false h x

instance (A : Finset G) : Decidable (clash A) := by unfold clash; infer_instance

def exceptional (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :=
  (level G m).filter clash

def separated (p : Finset G × Finset G) :=
  ∀ g ∈ p.1, ∀ h ∈ p.2, ∀ x, partner true g x ≠ partner false h x

instance (p : Finset G × Finset G) : Decidable (separated p) := by unfold separated; infer_instance

variable {i j m : ℕ} {p : Finset G × Finset G}
theorem edge_bounds (hp : p ∈ bags G i j) :
    Bounded (edges p) (i+j) ∧ (separated p → Regular (edges p) (i+j)) := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := (show (p.1 ⊆ labels G true ∧ #p.1 = i) ∧
      (p.2 ⊆ labels G false ∧ #p.2 = j) by simpa [bags] using hp)
  have h₁ (x : G) : x ∉ edges p x := by
    simp only [edges,mem_union,mem_image]
    rintro (⟨g,hg,e⟩|⟨g,hg,e⟩)
    · exact (matching _ (ha hg)).2 x e
    · exact (matching _ (hc hg)).2 x e
  have h₂ (x y : G) (h : y ∈ edges p x) : x ∈ edges p y := by
    simp only [edges,mem_union,mem_image] at *
    rcases h with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
    · exact .inl ⟨g,hg,(matching _ (ha hg)).1 x⟩
    · exact .inr ⟨g,hg,(matching _ (hc hg)).1 x⟩
  have symm := fun x y => Iff.intro (h₂ x y) (h₂ y x)
  refine ⟨⟨h₁,symm,fun x => (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hb.le) (card_image_le.trans hd.le))⟩,
    fun h => ⟨h₁,symm,fun x => ?_⟩⟩
  have inj (d : Bool) : Function.Injective (fun g : G => partner d g x) :=
    fun _ _ e => by_contra fun hne => different d hne x e
  unfold edges
  rw [card_union_of_disjoint,card_image_of_injective _ (inj true),card_image_of_injective _ (inj false),hb,hd]
  rw [disjoint_left]
  simp only [mem_image]
  rintro _ ⟨g,hg,rfl⟩ ⟨z,hz,e⟩
  exact h g hg z hz x e.symm

theorem occurrence (hp : p ∈ bags G i j) (A : Finset G) (ha : A ∈ level G m) :
    A ∈ RegularAvoidance.valid (edges p) m ↔
      p ∈ (events A true).powersetCard i ×ˢ (events A false).powersetCard j := by
  simp only [bags,mem_product,mem_powersetCard] at hp
  simp only [RegularAvoidance.valid,mem_filter,show A ∈ univ.powersetCard m from ha,
    true_and,edges,mem_union,mem_image,mem_product,mem_powersetCard,events,subset_iff,
    mem_image₂,solve]
  grind

def countPair (i j : ℕ) (A : Finset G) :=
  (events A true).card.choose i * (events A false).card.choose j

theorem double_count (A : Finset G) (ha : A ∈ level G m) (i j : ℕ) :
    ((bags G i j).filter (fun p => A ∈ RegularAvoidance.valid (edges p) m)).card =
      countPair i j A := by
  have h : (bags G i j).filter (fun p => A ∈ RegularAvoidance.valid (edges p) m) =
      (events A true).powersetCard i ×ˢ (events A false).powersetCard j := by
    ext p
    rw [mem_filter,and_congr_right (fun hp => occurrence hp A ha),and_iff_right_iff_imp]
    simp only [bags,mem_product,mem_powersetCard,events]
    exact fun ⟨⟨ha,hi⟩,⟨hb,hj⟩⟩ => ⟨⟨ha.trans (filter_subset _ _),hi⟩,hb.trans (filter_subset _ _),hj⟩
  rw [h,card_product,card_powersetCard,card_powersetCard]; rfl

def probMoment (G : Type) [Group G] [Fintype G] [DecidableEq G] (m i j : ℕ) : ℝ :=
  (∑ A ∈ level G m, (countPair i j A:ℝ)) / (level G m).card

theorem sum_prob (T : Finset (Finset G × Finset G)) (m : ℕ) :
    ∑ p ∈ T, prob (edges p) m =
      (∑ A ∈ level G m, (#{p ∈ T | A ∈ RegularAvoidance.valid (edges p) m}:ℝ)) / (level G m).card := by
  have eq (p : Finset G × Finset G) :
      ((RegularAvoidance.valid (edges p) m).card:ℝ) =
       ∑ A ∈ level G m, if A ∈ RegularAvoidance.valid (edges p) m then (1:ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show RegularAvoidance.valid (edges p) m ⊆ level G m from filter_subset _ _)]
    simp
  unfold prob
  rw [←SignCriterion.divide]
  simp_rw [eq]
  rw [sum_comm]
  simp [level]

def model (G : Type) [Group G] [Fintype G] [DecidableEq G] (m i j : ℕ) (s : ℝ) :=
  (((labels G true).card.choose i:ℝ) * ((labels G false).card.choose j:ℝ)) *
    Real.exp (lead (Fintype.card G) (i+j) m + s * err (Fintype.card G) (i+j) m)

theorem sandwich_bags (hm : 2*(i+j+1)*m ≤ Fintype.card G) :
    model G m i j (-1) ≤ probMoment G m i j ∧
    probMoment G m i j ≤ model G m i j 1 +
      (∑ A ∈ exceptional G m, (countPair i j A:ℝ)) / (level G m).card := by
  have val (s : ℝ) : model G m i j s = ∑ _p ∈ bags G i j,
      Real.exp (lead (Fintype.card G) (i+j) m + s * err (Fintype.card G) (i+j) m) := by
    simp [model,bags]
  constructor
  · rw [val]
    apply le_trans (sum_le_sum fun p hp => show _ ≤ prob (edges p) m from
      by simpa [sub_eq_add_neg] using lower (edge_bounds hp).1 m Fintype.card_pos hm)
    rw [sum_prob]
    exact le_of_eq (congrArg (· / _) (sum_congr rfl fun A ha => by rw [double_count A ha]))
  let T := (bags G i j).filter separated
  have upper : ∑ p ∈ T, prob (edges p) m ≤ model G m i j 1 := by
    rw [val]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset separated _) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    simpa using (bounds ((edge_bounds a).2 b) m Fintype.card_pos hm).2
  apply le_trans _ (add_le_add_left upper _)
  rw [sum_prob,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold exceptional
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro A ha
  split
  · simp
  · rename_i hn
    have sub : (bags G i j).filter (fun p => A ∈ RegularAvoidance.valid (edges p) m) ⊆
        T.filter (fun p => A ∈ RegularAvoidance.valid (edges p) m) := by
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      have hh := (occurrence a A ha).mp b
      simp only [mem_product,mem_powersetCard] at hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,fun g hg z hz x e =>
        hn ⟨g,hh.1.1 hg,z,hh.2.1 hz,x,e⟩⟩,b⟩
    rw [add_zero,←double_count A ha]
    exact_mod_cast card_le_card sub

def C (k : ℕ) := (2*k)^k + 2^k*k.factorial

theorem control (x k : ℕ) : x^k ≤ C k * (1 + x.choose k) := by
  unfold C
  by_cases h : x ≤ 2*k
  · exact (Nat.pow_le_pow_left h k).trans ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  have t := Nat.pow_le_pow_left (show x ≤ 2*(x+1-k) by omega) k
  rw [mul_pow] at t
  have u := Nat.pow_sub_le_descFactorial x k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at u
  apply (t.trans (Nat.mul_le_mul_left _ u)).trans
  rw [←mul_assoc]
  gcongr <;> omega

theorem pointwise (x y i j : ℕ) :
    (x.choose i * y.choose j)^2 ≤ C (2*(i+j)) *
      (1 + x.choose (2*(i+j)) + y.choose (2*(i+j))) := by
  let z := max x y
  have h : x.choose i * y.choose j ≤ z^(i+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (le_max_left _ _) _))
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (le_max_right _ _) _))
  apply (Nat.pow_le_pow_left h 2).trans
  rw [←pow_mul,mul_comm (i+j)]
  apply (control z _).trans
  rcases le_total x y with h|h
  · simp only [z,max_eq_right h]; apply Nat.mul_le_mul_left; omega
  · simp only [z,max_eq_left h]; apply Nat.mul_le_mul_left; omega

theorem exceptional_bound (G : Type) [Group G] [Fintype G] [DecidableEq G] (m i j : ℕ) :
    let k := 2*(i+j)
    ((∑ A ∈ exceptional G m, (countPair i j A:ℝ)) / (level G m).card)^2 ≤
    ((exceptional G m).card / ((level G m).card:ℝ)) *
      (C k * (1 + probMoment G m k 0 + probMoment G m 0 k)) := by
  intro k
  let S := exceptional G m
  let T := level G m
  let f := fun A : Finset G => (countPair i j A:ℝ)
  have h := sum_le_sum (s := S) (fun x _ =>
    sum_le_sum (s := S) (fun y _ => show
      2 * f x * f y ≤ (f x)^2 + (f y)^2 by nlinarith [sq_nonneg (f x - f y)]))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul] at h
  have c : (∑ x ∈ S, f x)^2 ≤ (S.card : ℝ) * (∑ x ∈ S, (f x)^2) := by nlinarith only [h]
  have u : (∑ x ∈ S, (f x)^2) ≤
      (C k:ℝ) * ((T.card:ℝ) + (∑ x ∈ T, (countPair k 0 x:ℝ)) + ∑ x ∈ T, (countPair 0 k x:ℝ)) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (show S ⊆ T from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    have t : (T.card:ℝ) = ∑ _x ∈ T, (1:ℝ) := by simp
    rw [t,←sum_add_distrib,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro x _
    simp only [f,countPair,Nat.choose_zero_right,mul_one,one_mul]
    exact_mod_cast pointwise (events x true).card (events x false).card i j
  change ((∑ x ∈ S, f x) / (T.card:ℝ))^2 ≤ _
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right (c.trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))) (sq_nonneg _))
  unfold probMoment S T
  by_cases h0 : (level G m).card = 0
  · simp [h0]
  field_simp; exact le_rfl
end
end CriticalGroups

namespace CriticalGroups
open Finset RegularAvoidance
theorem marginal {G : Type} [Group G] [Fintype G] [DecidableEq G] {m i j : ℕ}
    (hm : 2*(i+j+1)*m ≤ Fintype.card G) (hz : i = 0 ∨ j = 0) :
    probMoment G m i j ≤ model G m i j 1 := by
  have val : model G m i j 1 = ∑ _p ∈ bags G i j,
      Real.exp (lead (Fintype.card G) (i+j) m + err (Fintype.card G) (i+j) m) := by
    simp [model,bags]
  rw [val]
  apply le_trans (b:=∑ p ∈ bags G i j, prob (edges p) m)
  · rw [sum_prob]
    exact le_of_eq (congrArg (· / _) (sum_congr rfl fun A ha => by rw [double_count A ha]))
  apply sum_le_sum
  intro p hp
  apply (bounds ((edge_bounds hp).2 _) m Fintype.card_pos hm).2
  simp only [bags,mem_product,mem_powersetCard] at hp
  rcases hz with rfl|rfl
  · simp [separated,card_eq_zero.mp hp.1.2]
  · simp [separated,card_eq_zero.mp hp.2.2]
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

def avoid (B : α → Finset α) (F : Finset α) (m : ℕ) :=
  (valid B m).filter fun A => Disjoint A F

def Claim : Prop := ∀ {V : Type} [DecidableEq V] [Fintype V] (B : V → Finset V) (d m : ℕ),
  let N := Fintype.card V
  Bounded B d → 0 < N → 2*(d+1)*m ≤ N →
  Real.exp (lead B m - err N d m) ≤ prob B m ∧
  prob B m ≤ Real.exp (lead B m + err N d m) ∧
  ∀ F : Finset V,
    N * (#(valid B m) - #(avoid B F m)) ≤ 2*m*F.card*#(valid B m) ∧
    (4*m*F.card ≤ N →
      Real.exp (lead B m - err N d m - 4*m*(F.card:ℝ)/N) ≤
        (#(avoid B F m):ℝ) / N.choose m)

end GraphDegrees

namespace GraphDegrees
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {B : α → Finset α} {d : ℕ}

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

theorem forbidden (h : Bounded B d) (F : Finset α) (m : ℕ)
    (hm : 2*(d+1)*m ≤ Fintype.card α) :
    Fintype.card α * (#(valid B m) - #(avoid B F m)) ≤ 2*m*F.card*#(valid B m) := by
  rw [←card_sdiff_of_subset (show avoid B F m ⊆ valid B m from filter_subset _ _)]
  cases m with
  | zero =>
    have e : valid B 0 \ avoid B F 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨hv,hn⟩ := mem_sdiff.mp ha
      exact hn (mem_filter.mpr ⟨hv,by rw [card_eq_zero.mp (mem.mp hv).1]; simp⟩)
    simp [e]
  | succ m =>
    let w (x : α) : ℕ := if x ∈ F then 1 else 0
    have loss : #(valid B (m+1) \ avoid B F (m+1)) ≤ load B (m+1) w := by
      let S := valid B (m+1) \ avoid B F (m+1)
      have t : (∑ _ ∈ S, (1:ℕ)) = S.card := by simp
      change S.card ≤ _
      rw [← t]
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (show S ⊆ valid B (m+1) from sdiff_subset))
      intro A ha
      obtain ⟨hv,hn⟩ := mem_sdiff.mp ha
      have hh : ¬ Disjoint A F := fun he => hn (mem_filter.mpr ⟨hv,he⟩)
      obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hh
      exact le_trans (show 1 ≤ w x by simp [w,hy]) (single_le_sum (f:=w) (by intros; omega) hx)
    have e : load B (m+1) w = ∑ A ∈ valid B m, ∑ x ∈ free B A, w x :=
      (exchange h m (fun _ x => w x)).symm
    have l : load B (m+1) w ≤ #(valid B m)*F.card := by
      rw [e,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro A _
      unfold w
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      exact card_le_card (fun _ hh => (mem_filter.mp hh).2)
    have re := recur_low h m
    have le : #(valid B m)*Fintype.card α ≤ 2*(#(valid B (m+1))*(m+1)) := by
      have hh := Nat.mul_le_mul_left #(valid B m)
        (show 2*((d+1)*m) ≤ Fintype.card α by rw [← mul_assoc]; rw [Nat.mul_succ] at hm; omega)
      rw [mul_left_comm] at hh;omega
    nlinarith only [Nat.mul_le_mul_left (Fintype.card α) (loss.trans l),Nat.mul_le_mul_right F.card le]

private theorem small_exp {u : ℝ} (hu : 0 ≤ u) (hs : 2*u ≤ 1) :
    Real.exp (-(2*u)) ≤ 1-u := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) (show 0 ≤ 1-u by linarith),
    mul_le_mul_of_nonneg_left hs hu]

theorem result : Claim := by
  intro V _ _ B d m N h hn hm
  obtain ⟨lo,hi⟩ := bounds h m hm
  refine ⟨lo,hi,fun F => ⟨forbidden h F m hm,fun hs => ?_⟩⟩
  let u : ℝ := 2*m*F.card/N
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hu : 2*u ≤ 1 := by
    have hh : 4*(m:ℝ)*F.card ≤ N := by exact_mod_cast hs
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ hn']
    linarith
  have hv : #(valid B m) ≤ #(avoid B F m) + u*(#(valid B m):ℝ) := by
    have he : N * #(valid B m) ≤ N * #(avoid B F m) + 2*m*F.card*#(valid B m) := by
      have hh := forbidden h F m hm
      rw [Nat.mul_sub] at hh
      unfold N
      omega
    have hh : (N:ℝ) * #(valid B m) ≤ N * (#(avoid B F m):ℝ) + 2*m*F.card*(#(valid B m):ℝ) := by
      exact_mod_cast he
    unfold u
    field_simp
    linarith
  rw [show 4*(m:ℝ)*(F.card:ℝ)/N = 2*u by unfold u; ring,sub_eq_add_neg (lead B m - _),Real.exp_add]
  refine le_trans (mul_le_mul lo (small_exp (by unfold u; positivity) hu)
    (Real.exp_pos _).le (by unfold prob; positivity)) ?_
  rw [prob,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

end GraphDegrees

end
noncomputable section
namespace MomentLimit
open Filter Topology

variable {n m L R : ℕ → ℕ} {c l r : ℝ}

theorem nreal (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => (n a : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hn

theorem logtop (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => Real.log (n a : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (nreal hn)

theorem ttop (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => t (n a) (m a)) atTop atTop := by
  simpa only [sub_add_cancel] using ht.add_atTop (logtop hn)

theorem main (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => (n a : ℝ) * Real.exp (- t (n a) (m a))) atTop (𝓝 (Real.exp (-c))) := by
  apply ((Real.continuous_exp.tendsto _).comp ht.neg).congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
  rw [Function.comp_apply,neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log ha]

theorem size (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ a in atTop, (m a : ℝ)^2 ≤ 17*(n a : ℝ)*Real.log (n a : ℝ) := by
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1),
    (logtop hn).eventually (eventually_ge_atTop 1),
    (logtop hn).eventually (eventually_ge_atTop (c+1)),ht.eventually (gt_mem_nhds (by
      linarith : c < c+1))] with a hn' hl hc h
  have h₁ : t (n a) (m a) ≤ 2*Real.log (n a : ℝ) := by linarith
  unfold t at h₁
  rw [div_le_iff₀ (by linarith : 0 < 4*(n a : ℝ))] at h₁
  nlinarith [sq_nonneg ((m a : ℝ)-1),mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ n a by linarith)]

theorem cubic (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => (m a : ℝ)^3/(n a : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun a => (17:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (nreal hn)).const_mul ((17:ℝ)^3)
    simpa [Function.comp_def,mul_div_assoc] using h
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [size hn ht,(nreal hn).eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a ha hn' hh
  have hl : ((m a : ℝ)^3/(n a : ℝ)^2)^2 ≤ (17:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ) := by
    field_simp
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) ha 3]
  exact lt_of_not_ge (fun h => (hl.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

theorem capacity (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c))
    (d : ℕ) : ∀ᶠ a in atTop, 2*(d+1)*m a ≤ 2*n a := by
  have h := (cubic hn ht).const_mul (((d+1 : ℕ) : ℝ)^3)
  rw [mul_zero] at h
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1),
    h.eventually (gt_mem_nhds zero_lt_one)] with a hn' ha
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at ha
  have h₁ : (((d+1 : ℕ) : ℝ) * m a)^3 < (n a : ℝ)^3 :=
    lt_of_lt_of_le ha (by nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n a : ℝ))])
  have h₂ : ((d+1 : ℕ) : ℝ) * m a < (n a : ℝ) :=
    lt_of_not_ge (fun hh => h₁.not_ge (pow_le_pow_left₀ (by positivity) hh 3))
  have h₃ : (d+1)*m a < n a := by exact_mod_cast h₂
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₃.le

theorem negligible (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => (n a : ℝ) * Real.exp (-(5/4:ℝ)*t (n a) (m a) +
      54*(m a : ℝ)^3/(n a : ℝ)^2)) atTop (𝓝 0) := by
  have h := ((ttop hn ht).const_mul_atTop_of_neg (show (-1/4 : ℝ) < 0 by norm_num)).atBot_add
    ((cubic hn ht).const_mul 54)
  have hs := (main hn ht).mul (Real.tendsto_exp_atBot.comp h)
  rw [mul_zero] at hs
  apply hs.congr'
  filter_upwards with a
  simp only [Function.comp_apply,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem choose_ratio (hn : Tendsto n atTop atTop)
    (hL : Tendsto (fun a => (L a : ℝ)/(n a : ℝ)) atTop (𝓝 l)) (i : ℕ) :
    Tendsto (fun a => ((L a).choose i : ℝ)/(n a : ℝ)^i) atTop (𝓝 (l^i / i.factorial)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : Tendsto (fun a => (i:ℝ) / (n a:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (nreal hn)
    have h := (ih.mul (hL.sub hh)).div_const (i+1 : ℝ)
    rw [sub_zero] at h
    have he : l^i / (i.factorial : ℝ) * l / ((i:ℝ)+1) = l^(i+1) / ((i+1).factorial : ℝ) := by
      rw [pow_succ,Nat.factorial_succ]
      push_cast; field_simp
    rw [he] at h
    apply h.congr'
    filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
    have ht : ((L a).choose (i+1) : ℝ) * (i+1 : ℝ) =
        ((L a).choose i : ℝ) * ((L a : ℝ) - i) := by
      by_cases h₁ : i ≤ L a
      · exact_mod_cast (Nat.choose_succ_right_eq (L a) i)
      · rw [Nat.choose_eq_zero_of_lt (by omega : L a < i),
            Nat.choose_eq_zero_of_lt (by omega : L a < i+1)]
        simp
    rw [← sub_div,pow_succ]
    field_simp
    nlinarith only [ht]

theorem err_zero (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun a => RegularAvoidance.err (2*n a) d (m a)) atTop (𝓝 0) := by
  have h := (cubic hn ht).const_mul (((d:ℝ)+1)^2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
  unfold RegularAvoidance.err
  push_cast
  field_simp; ring

theorem moment (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - Real.log (n a : ℝ)) atTop (𝓝 c))
    (hL : Tendsto (fun a => (L a : ℝ)/(n a : ℝ)) atTop (𝓝 l))
    (hR : Tendsto (fun a => (R a : ℝ)/(n a : ℝ)) atTop (𝓝 r))
    (i j : ℕ) (s : ℝ) :
    Tendsto (fun a => ((L a).choose i : ℝ) * ((R a).choose j : ℝ) *
      Real.exp (-((i+j:ℕ) : ℝ)*t (n a) (m a) +
        s*RegularAvoidance.err (2*n a) (i+j) (m a))) atTop
      (𝓝 ((l * Real.exp (-c))^i / i.factorial * ((r * Real.exp (-c))^j / j.factorial))) := by
  have h₁ := (choose_ratio hn hL i).mul (choose_ratio hn hR j)
  have h₂ := (main hn ht).pow (i+j)
  have h₃ := (Real.continuous_exp.tendsto _).comp ((err_zero hn ht (i+j)).const_mul s)
  have h := (h₁.mul h₂).mul h₃
  rw [mul_zero,Real.exp_zero,mul_one] at h
  have hh : l^i / (i.factorial : ℝ) * (r^j / (j.factorial : ℝ)) * Real.exp (-c)^(i+j) =
      (l*Real.exp (-c))^i / (i.factorial : ℝ) * ((r*Real.exp (-c))^j / (j.factorial : ℝ)) := by
    rw [pow_add,mul_pow,mul_pow]; ring
  rw [hh] at h
  apply h.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
  rw [Function.comp_apply,Real.exp_add,neg_mul,← mul_neg,Real.exp_nat_mul,mul_pow,
    pow_add (n a : ℝ)]
  field_simp

end MomentLimit

end
namespace PoissonMoments
open Finset Filter Topology

variable {Ω : ℕ → Type} (S : (n : ℕ) → Finset (Ω n)) (w : ∀ n, Ω n → ℝ)
  (X Y : ∀ n, Ω n → ℕ)

def moment (n i j : ℕ) : ℝ :=
  ∑ t ∈ S n, w n t * ((X n t).choose i : ℝ) * ((Y n t).choose j : ℝ)

def mass (n a b : ℕ) : ℝ :=
  ∑ t ∈ S n, if X n t = a ∧ Y n t = b then w n t else 0

def trunc (M : ℕ → ℕ → ℝ) (a b r : ℕ) : ℝ :=
  ∑ k ∈ range (r+1), (-1:ℝ)^k * ∑ u ∈ antidiagonal k,
    ((a+u.1).choose a : ℝ) * ((b+u.2).choose b : ℝ) * M (a+u.1) (b+u.2)

def FiniteBounds : Prop := ∀ n : ℕ, (∀ t ∈ S n, 0 ≤ w n t) → ∀ a b r : ℕ,
  trunc (moment S w X Y n) a b (2*r+1) ≤ mass S w X Y n a b ∧
  mass S w X Y n a b ≤ trunc (moment S w X Y n) a b (2*r)

def Claim (l u : ℝ) : Prop :=
  (∀ n, ∀ t ∈ S n, 0 ≤ w n t) →
  (∀ i j : ℕ, Tendsto (fun n => moment S w X Y n i j) atTop
    (𝓝 ((l^i / i.factorial) * (u^j / j.factorial)))) →
  ∀ a b : ℕ, Tendsto (fun n => mass S w X Y n a b) atTop (𝓝 (poisson l a * poisson u b))

end PoissonMoments

namespace PoissonMoments
open Finset Filter Topology

theorem shifted (x a k : ℕ) :
    ((a+k).choose a : ℝ) * (x.choose (a+k) : ℝ) = (x.choose a : ℝ) * ((x-a).choose k : ℝ) := by
  rw [mul_comm]
  exact_mod_cast (show x.choose (a+k) * (a+k).choose a = x.choose a * (x-a).choose k by
    rw [Nat.choose_mul (Nat.le_add_right a k),Nat.add_sub_cancel_left])

theorem trunc_binom (x y a b r : ℕ) :
    trunc (fun i j => (x.choose i : ℝ) * (y.choose j : ℝ)) a b r =
      (x.choose a : ℝ)*(y.choose b : ℝ) *
        (∑ k ∈ range (r+1), (-1:ℝ)^k * ((x-a+(y-b)).choose k : ℝ)) := by
  unfold trunc
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.add_choose_eq,Nat.cast_sum,mul_left_comm ((x.choose a:ℝ)*_)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_mul]
  linear_combination
    (((b+p.2).choose b:ℝ) * (y.choose (b+p.2):ℝ)) * (shifted x a p.1) +
    ((x.choose a:ℝ) * ((x-a).choose p.1:ℝ)) * (shifted y b p.2)

theorem alt (n r : ℕ) :
    (∑ k ∈ range (r+1), (-1:ℝ)^k * ((n+1).choose k : ℝ)) =
      (-1:ℝ)^r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))

theorem one (x y a b r : ℕ) :
    let M := fun i j => (x.choose i : ℝ) * (y.choose j : ℝ)
    trunc M a b (2*r+1) ≤ (if x = a ∧ y = b then (1:ℝ) else 0) ∧
    (if x = a ∧ y = b then (1:ℝ) else 0) ≤ trunc M a b (2*r) := by
  dsimp only
  rw [trunc_binom,trunc_binom]
  by_cases hx : x < a
  · simp [Nat.choose_eq_zero_of_lt hx,hx.ne]
  by_cases hy : y < b
  · simp [Nat.choose_eq_zero_of_lt hy,hy.ne]
  by_cases h : x = a ∧ y = b
  · obtain ⟨rfl,rfl⟩ := h
    have hh (r : ℕ) : (∑ k ∈ range (r+1), (-1:ℝ)^k * (Nat.choose 0 k : ℝ)) = 1 := by
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      · simp
    simp [hh]
  obtain ⟨n,hn⟩ : ∃ n, x-a+(y-b) = n+1 := ⟨x-a+(y-b)-1,by omega⟩
  rw [hn,alt,alt,ite_eq_right h,pow_succ,pow_mul]
  simp only [neg_sq,one_pow,one_mul,neg_mul]
  constructor
  · apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp)
  · positivity

variable {Ω : ℕ → Type} (S : (n : ℕ) → Finset (Ω n)) (w : ∀ n, Ω n → ℝ)
  (X Y : ∀ n, Ω n → ℕ)

theorem exchange (n a b r : ℕ) :
    trunc (moment S w X Y n) a b r =
      ∑ t ∈ S n, w n t * trunc (fun i j => ((X n t).choose i : ℝ) * ((Y n t).choose j : ℝ)) a b r := by
  unfold trunc moment
  simp_rw [mul_sum]
  rw [sum_comm (s := S n)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s := S n)]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro t _
  ring

theorem bonferroni : FiniteBounds S w X Y := by
  intro n hw a b r
  rw [exchange,exchange,mass]
  constructor
  · apply sum_le_sum
    intro t ht
    simpa only [mul_ite,mul_one,mul_zero] using
      mul_le_mul_of_nonneg_left (one (X n t) (Y n t) a b r).1 (hw t ht)
  · apply sum_le_sum
    intro t ht
    simpa only [mul_ite,mul_one,mul_zero] using
      mul_le_mul_of_nonneg_left (one (X n t) (Y n t) a b r).2 (hw t ht)

noncomputable def modelMoment (l u : ℝ) (i j : ℕ) :=
  l^i / i.factorial * (u^j / j.factorial)

theorem model_term (l u : ℝ) (a b k : ℕ) :
    (∑ p ∈ antidiagonal k,
      ((a+p.1).choose a : ℝ) * ((b+p.2).choose b : ℝ) *
        modelMoment l u (a+p.1) (b+p.2)) =
    modelMoment l u a b * ((l+u)^k / k.factorial) := by
  rw [(Commute.all l u).add_pow',div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨i,j⟩ := p
  have he : i+j = k := mem_antidiagonal.mp hp
  subst k
  simp only [modelMoment,Nat.cast_add_choose,nsmul_eq_mul,pow_add]
  field_simp

theorem model_trunc (l u : ℝ) (a b r : ℕ) :
    trunc (modelMoment l u) a b r =
    modelMoment l u a b * ∑ k ∈ range (r+1), (-(l+u))^k / k.factorial := by
  unfold trunc
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [model_term,neg_eq_neg_one_mul (l+u),mul_pow]
  ring

theorem model_limit (l u : ℝ) (a b : ℕ) :
    Tendsto (trunc (modelMoment l u) a b) atTop (𝓝 (poisson l a * poisson u b)) := by
  have h : HasSum (fun k : ℕ => (-(l+u))^k / (k.factorial : ℝ)) (Real.exp (-(l+u))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs := (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    (modelMoment l u a b)
  have he : modelMoment l u a b * Real.exp (-(l+u)) = poisson l a * poisson u b := by
    rw [neg_add,Real.exp_add,poisson,poisson,modelMoment]
    ring
  rw [he] at hs
  simpa only [Function.comp_def,← model_trunc] using hs

theorem trunc_limit (l u : ℝ)
    (h : ∀ i j : ℕ, Tendsto (fun n => moment S w X Y n i j) atTop
      (𝓝 (modelMoment l u i j))) (a b r : ℕ) :
    Tendsto (fun n => trunc (moment S w X Y n) a b r) atTop
      (𝓝 (trunc (modelMoment l u) a b r)) := by
  unfold trunc
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro p _
  exact (h _ _).const_mul _

theorem result (l u : ℝ) : Claim S w X Y l u := by
  intro hw h a b
  have hs := model_limit l u a b
  have ht := trunc_limit S w X Y l u h a b
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hs).1 c hc)
    have h' := (tendsto_order.1 (ht (2*N+1))).1 c (hN _ (by omega))
    exact h'.mono fun n hn => lt_of_lt_of_le hn (bonferroni S w X Y n (hw n) a b N).1
  · intro c hc
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 c hc)
    have h' := (tendsto_order.1 (ht (2*N))).2 c (hN _ (by omega))
    exact h'.mono fun n hn => lt_of_le_of_lt (bonferroni S w X Y n (hw n) a b N).2 hn

end PoissonMoments

namespace CriticalGroups
open Finset
variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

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

theorem rare_prob (he : ∃ x : K, x ≠ -x) (m : ℕ) (hm : 6*m ≤ 2*Fintype.card K)
    {g h : D K} (hg : g ∈ labels (D K) true) (hh : h ∈ labels (D K) false) :
    let n := Fintype.card K
    GraphDegrees.prob (both true false g h) m ≤
      Real.exp (-(5/4:ℝ)*MomentLimit.t n m + 54*(m:ℝ)^3/(n:ℝ)^2) := by
  intro n
  let B := both true false g h
  have hu := (GraphDegrees.result B 2 m (bd hg hh) Fintype.card_pos
    (by rw [card_D]; exact hm)).2.1
  apply hu.trans
  rw [Real.exp_le_exp,GraphDegrees.lead,GraphDegrees.err,card_D]
  change -(GraphDegrees.total B:ℝ)*m*((m:ℝ)-1)/(2*((2*n:ℕ):ℝ)^2) +
    6*((2:ℕ)+1:ℝ)^2*m^3/((2*n:ℕ):ℝ)^2 ≤ _
  have ht : 5*(n:ℝ) ≤ 2*(GraphDegrees.total B:ℝ) := by
    exact_mod_cast rare_degree he hg hh
  have hp : (0:ℝ) < n := by exact_mod_cast (Fintype.card_pos (α := K))
  have h₁ : (0:ℝ) ≤ (m:ℝ)*((m:ℝ)-1) := by
    cases m
    · simp
    · push_cast; norm_num; positivity
  unfold MomentLimit.t
  push_cast
  apply add_le_add
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ht h₁]
  · field_simp
    nlinarith [show 0 ≤ (m:ℝ)^3 by positivity]

theorem rare (he : ∃ x : K, x ≠ -x) (m : ℕ) (hm : 6*m ≤ 2*Fintype.card K) :
    let n := Fintype.card K
    ((exceptional (D K) m).card:ℝ)/(level (D K) m).card ≤
      (n:ℝ)*Real.exp (-(5/4:ℝ)*MomentLimit.t n m + 54*(m:ℝ)^3/(n:ℝ)^2) := by
  intro n
  let P := ((labels (D K) true) ×ˢ (labels (D K) false)).filter
    fun p => ∃ x, partner true p.1 x = partner false p.2 x
  let T (p : D K × D K) := GraphDegrees.valid (both true false p.1 p.2) m
  have hs : exceptional (D K) m ⊆ P.biUnion T := by
    intro A ha
    obtain ⟨ha,g,hg,h,hh,hx⟩ := mem_filter.mp ha
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    obtain ⟨hh,hh'⟩ := mem_filter.mp hh
    apply mem_biUnion.mpr
    refine ⟨(g,h),mem_filter.mpr ⟨mem_product.mpr ⟨hg,hh⟩,hx⟩,mem_filter.mpr ⟨ha,?_⟩⟩
    intro x hax y hay hy
    rcases mem_insert.mp hy with e|e
    · exact hg' (mem_image₂.mpr ⟨y,hay,x,hax,(solve true g y x).mpr e⟩)
    · exact hh' (mem_image₂.mpr ⟨y,hay,x,hax,(solve false h y x).mpr (mem_singleton.mp e)⟩)
  have hc : ((exceptional (D K) m).card:ℝ) ≤ ∑ p ∈ P, ((T p).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  apply (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans
  rw [div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  let U := Real.exp (-(5/4:ℝ)*MomentLimit.t n m + 54*(m:ℝ)^3/(n:ℝ)^2)
  have ht (p) (hp : p ∈ P) : ((T p).card : ℝ) / (level (D K) m).card ≤ U := by
    obtain ⟨hg,hh⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [level,card_powersetCard,card_univ]
    exact rare_prob he m hm hg hh
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap_pairs he) (Real.exp_pos _).le

end CriticalGroups

namespace CriticalGroups
open Filter Topology Finset
noncomputable section

variable (K : ℕ → Type) [∀ a, AddCommGroup (K a)] [∀ a, Fintype (K a)]
  [∀ a, DecidableEq (K a)] {α c : ℝ} (m : ℕ → ℕ)
  (he : ∀ a, ∃ x : K a, x ≠ -x)
  (hn : Tendsto (fun a => Fintype.card (K a)) atTop atTop)
  (hj : Tendsto (fun a => ((J (K a)).card:ℝ)/Fintype.card (K a)) atTop (𝓝 α))
  (ht : Tendsto (fun a => MomentLimit.t (Fintype.card (K a)) (m a) -
    Real.log (Fintype.card (K a) : ℝ)) atTop (𝓝 c))
include he hn hj ht

theorem model_limit (i j : ℕ) (s : ℝ) :
    Tendsto (fun a => model (D (K a)) (m a) i j s) atTop
      (𝓝 (((1+α)*Real.exp (-c))^i / i.factorial * ((α*Real.exp (-c))^j / j.factorial))) := by
  obtain ⟨hl,hr⟩ := label_limits K he hn hj
  apply (MomentLimit.moment hn ht hl hr i j s).congr'
  filter_upwards with a
  unfold model RegularAvoidance.lead MomentLimit.t
  rw [card_D]
  push_cast
  congr 3
  ring

theorem limits (i j : ℕ) :
    Tendsto (fun a => probMoment (D (K a)) (m a) i j) atTop
      (𝓝 (((1+α)*Real.exp (-c))^i / i.factorial * ((α*Real.exp (-c))^j / j.factorial))) := by
  let k := 2*(i+j)
  let V a := D (K a)
  have small : Tendsto (fun a => ((exceptional (D (K a)) (m a)).card:ℝ) /
      (level (D (K a)) (m a)).card) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (MomentLimit.negligible hn ht) (Eventually.of_forall fun a => by positivity) ?_
    filter_upwards [MomentLimit.capacity hn ht 2] with a ha
    exact rare (he a) (m a) ha
  have shrink := small.mul (((tendsto_const_nhds (x:=(1:ℝ))).add
    (model_limit K m he hn hj ht k 0 1) |>.add (model_limit K m he hn hj ht 0 k 1)).const_mul (C k:ℝ))
  rw [zero_mul] at shrink
  have e : Tendsto (fun a => (∑ A ∈ exceptional (D (K a)) (m a), (countPair i j A:ℝ)) /
      (level (D (K a)) (m a)).card) atTop (𝓝 0) := by
    have r := shrink.sqrt
    rw [Real.sqrt_zero] at r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
      (Eventually.of_forall fun a => by positivity) ?_
    filter_upwards [MomentLimit.capacity hn ht k] with a ha
    apply Real.le_sqrt_of_sq_le
    apply (exceptional_bound (D (K a)) (m a) i j).trans
    have h : 2*(k+1)*m a ≤ Fintype.card (D (K a)) := by rwa [card_D]
    have h₁ := marginal (G:=D (K a)) (i:=k) (j:=0) (m:=m a) (by simpa using h) (.inr rfl)
    have h₂ := marginal (G:=D (K a)) (i:=0) (j:=k) (m:=m a) (by simpa using h) (.inl rfl)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl h₁) h₂) (Nat.cast_nonneg _)) (by positivity)
  have hi := (model_limit K m he hn hj ht i j 1).add e
  rw [add_zero] at hi
  have cap : ∀ᶠ a in atTop, 2*(i+j+1)*m a ≤ Fintype.card (D (K a)) := by
    simpa only [card_D] using MomentLimit.capacity hn ht (i+j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (model_limit K m he hn hj ht i j (-1)) hi
    (cap.mono fun _ h => (sandwich_bags h).1) (cap.mono fun _ h => (sandwich_bags h).2)

theorem point_law (a b : ℕ) :
    Tendsto (fun z => (((level (D (K z)) (m z)).filter fun A =>
      (events A true).card = a ∧ (events A false).card = b).card:ℝ) /
      (level (D (K z)) (m z)).card) atTop
      (𝓝 (PoissonMoments.poisson ((1+α)*Real.exp (-c)) a *
      PoissonMoments.poisson (α*Real.exp (-c)) b)) := by
  let S z := level (D (K z)) (m z)
  let w := fun z (_ : Finset (D (K z))) => 1 / ((S z).card:ℝ)
  have t := PoissonMoments.result S w (fun _ A => (events A true).card)
    (fun _ A => (events A false).card) ((1+α)*Real.exp (-c)) (α*Real.exp (-c))
    (fun z _ _ => by unfold w; positivity)
  have h : ∀ i j, Tendsto (fun z => PoissonMoments.moment S w (fun _ A => (events A true).card)
      (fun _ A => (events A false).card) z i j) atTop
      (𝓝 (((1+α)*Real.exp (-c))^i / i.factorial * ((α*Real.exp (-c))^j / j.factorial))) := by
    intro i j
    apply (limits K m he hn hj ht i j).congr'
    filter_upwards with z
    unfold probMoment PoissonMoments.moment
    rw [SignCriterion.divide]
    apply sum_congr rfl
    intro A _
    simp only [countPair,w,S,Nat.cast_mul]
    ring
  apply (t h a b).congr'
  filter_upwards with z
  unfold PoissonMoments.mass
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  unfold w S
  ring
end
end CriticalGroups
noncomputable section
namespace CriticalGroups.Noise
open Finset Filter Topology
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def extra (A : Finset G) (d : Bool) :=
  (univ.filter fun g => g ∉ labels G d ∧ g ∉ image₂ (op d) A A).card

def failures (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :=
  (level G m).filter fun A => ∃ d, (events A d).card ≠ actual A d

def error (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) : ℝ :=
  ((failures G m).card : ℝ) / (level G m).card

theorem point_bound (m a b : ℕ) :
    |point G m a b actual - point G m a b (fun A d => (events A d).card)| ≤ error G m := by
  let X := (level G m).filter fun A => actual A true = a ∧ actual A false = b
  let Y := (level G m).filter fun A => (events A true).card = a ∧ (events A false).card = b
  have h₁ : X ⊆ Y ∪ failures G m := by
    intro A h
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp h
    by_cases he : ∃ d, (events A d).card ≠ actual A d
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,he⟩)
    push Not at he
    exact mem_union_left _ (mem_filter.mpr ⟨ha,(he true).trans hb,(he false).trans hc⟩)
  have h₂ : Y ⊆ X ∪ failures G m := by
    intro A h
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp h
    by_cases he : ∃ d, (events A d).card ≠ actual A d
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,he⟩)
    push Not at he
    exact mem_union_left _ (mem_filter.mpr ⟨ha,(he true).symm.trans hb,(he false).symm.trans hc⟩)
  unfold point error
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (level G m).card)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change |(X.card:ℝ) - Y.card| ≤ _
  have hX : (X.card:ℝ) ≤ (Y.card:ℝ) + (failures G m).card := by
    exact_mod_cast (card_le_card h₁).trans (card_union_le _ _)
  have hY : (Y.card:ℝ) ≤ (X.card:ℝ) + (failures G m).card := by
    exact_mod_cast (card_le_card h₂).trans (card_union_le _ _)
  rw [abs_le]; constructor <;> linarith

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
    (hs : (2*C)^2 ≤ n) (hpos : 2 ≤ m) (hm : 12*m ≤ n)
    (ht : 576*n*C ≤ m^2) : C * #(failures (D K) m) ≤ n*q n m := by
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

theorem ratio (hn : Fintype.card K = n) (he : ∃ x : K, x ≠ -x) (C : ℕ)
    (hs : (2*C)^2 ≤ n) (hpos : 2 ≤ m) (hm : 12*m ≤ n)
    (ht : 576*n*C ≤ m^2) : (C:ℝ) * error (D K) m ≤ (n:ℝ)*freq n m := by
  have hn' := (card_D K).trans (congrArg (2*·) hn)
  rw [error,freq,card_level hn',← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast finite hn he C hs hpos hm ht

def time (n m : ℕ) : ℝ := (m:ℝ)*(m-1)/(4*n)

theorem frequency (hn : Fintype.card K = n) (hm : 12*m ≤ n) :
    freq n m ≤ Real.exp (-(time n m)+4*(m:ℝ)^3/(n:ℝ)^2) := by
  have hn' := (card_D K).trans (congrArg (2*·) hn)
  have g : D.mk true (0:K) ∈ labels (D K) true := by simp [labels,retained,dmul,done]
  have h := (sandwich hn' (show 6*m ≤ Fintype.card (D K) by omega) g).2
  unfold RegularAvoidance.lead RegularAvoidance.err at h
  rw [hn'] at h
  refine h.trans_eq ?_
  congr 1
  unfold time
  push_cast
  ring

theorem negligible (K : ℕ → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (K i)] (m : ℕ → ℕ) (b : ℝ)
    (he : ∀ i, ∃ x : K i, x ≠ -x)
    (hn : Tendsto (fun i => Fintype.card (K i)) atTop atTop)
    (ht : Tendsto (fun i => time (Fintype.card (K i)) (m i)) atTop atTop)
    (hb : Tendsto (fun i => (Fintype.card (K i):ℝ) *
      Real.exp (-time (Fintype.card (K i)) (m i))) atTop (𝓝 b))
    (hc : Tendsto (fun i => (m i:ℝ)^3 / (Fintype.card (K i):ℝ)^2) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop, 12*m i ≤ Fintype.card (K i)) :
    Tendsto (fun i => error (D (K i)) (m i)) atTop (𝓝 0) := by
  let n := fun i => Fintype.card (K i)
  have hlim := hb.mul (hc.const_mul 4).rexp
  rw [mul_zero,Real.exp_zero,mul_one] at hlim
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun i =>
    lt_of_lt_of_le ha (by unfold error; positivity)),?_⟩
  intro ε hε
  obtain ⟨C,hC⟩ := exists_nat_gt ((b+1)/ε)
  rw [div_lt_iff₀ hε] at hC
  filter_upwards [hn.eventually (eventually_ge_atTop ((2*C)^2)),
    ht.eventually (eventually_ge_atTop (144*(C:ℝ)+1)),hm,
    hlim.eventually (gt_mem_nhds (show b < b+1 by linarith))] with i hs ht' hm' hl
  have hp : (0:ℝ) < n i := by unfold n; positivity
  change 144*(C:ℝ)+1 ≤ time (n i) (m i) at ht'
  unfold time at ht'
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*n i)] at ht'
  have mp : 2 ≤ m i := by
    by_contra! h
    have ha : (m i:ℝ) ≤ 1 := by exact_mod_cast (by omega : m i ≤ 1)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (m i),mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) hp.le]
  have ht'' : 576*n i*C ≤ (m i)^2 := by
    have hh : 576*(n i:ℝ)*C ≤ (m i:ℝ)^2 := by linarith only [ht',hp,Nat.cast_nonneg (α:=ℝ) (m i)]
    exact_mod_cast hh
  have hf := frequency (K:=K i) rfl hm'
  have he' := ratio (K:=K i) rfl (he i) C hs mp hm' ht''
  have hsmall := he'.trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
  rw [Real.exp_add,← mul_assoc,mul_div_assoc] at hsmall
  have hfin : (C:ℝ)*error (D (K i)) (m i) < C*ε :=
    hsmall.trans_lt (lt_trans hl hC)
  exact lt_of_mul_lt_mul_left hfin (Nat.cast_nonneg C)

theorem point_limit {K : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (K i)] {m : ℕ → ℕ} {a b : ℕ} {p : ℝ}
    (he : Tendsto (fun i => error (D (K i)) (m i)) atTop (𝓝 0))
    (hp : Tendsto (fun i => point (D (K i)) (m i) a b
      (fun A d => (events A d).card)) atTop (𝓝 p)) :
    Tendsto (fun i => point (D (K i)) (m i) a b actual) atTop (𝓝 p) := by
  have h₁ := hp.sub he
  have h₂ := hp.add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro i
    have hh := (abs_le.mp (point_bound (G:=D (K i)) (m i) a b)).1
    linarith
  · intro i
    have hh := (abs_le.mp (point_bound (G:=D (K i)) (m i) a b)).2
    linarith

end CriticalGroups.Noise
end

namespace DihedralPoisson
open Filter Topology CriticalGroups

theorem result : Claim := by
  intro K _ _ _ m α c he hn hj ht a b
  have hm : ∀ᶠ i in atTop, 12*m i ≤ Fintype.card (K i) := by
    filter_upwards [MomentLimit.capacity hn ht 11] with i hi
    omega
  apply Noise.point_limit (Noise.negligible K m _ he hn (MomentLimit.ttop hn ht)
    (MomentLimit.main hn ht) (MomentLimit.cubic hn ht) hm)
  exact point_law K m he hn hj ht a b

#print axioms result
end DihedralPoisson
