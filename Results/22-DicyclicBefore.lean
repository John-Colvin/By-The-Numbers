/-
Quotient dominance before the dicyclic balance threshold

Choose an m-element subset A uniformly at random from the dicyclic group
of order 4n. If n and m tend to infinity and m²/(8n) − (2/3) log n tends
to negative infinity, then the probability that |AA⁻¹| > |AA| tends to one.

---

For fixed-size counts see S. Mandal and Neetu, Exact and asymptotic counts
of MSTD, MDTS, and balanced sets in dicyclic groups, §6.
https://arxiv.org/abs/2602.09073
For omission graphs see Y. Amit et al., Product and quotient set dominance
in finite groups, §3, https://arxiv.org/abs/2610.12912.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
namespace DicBefore
open Finset Filter Topology QuaternionGroup

def probability (n m : ℕ) [NeZero n] : ℝ :=
  let S := (univ : Finset (QuaternionGroup n)).powersetCard m
  ((S.filter fun A => (image₂ (· * ·) A A).card <
    (image₂ (fun x y => x*y⁻¹) A A).card).card : ℝ) / S.card

def Claim : Prop := ∀ (n m : ℕ → ℕ) [∀ a, NeZero (n a)],
  Tendsto n atTop atTop → Tendsto m atTop atTop →
  Tendsto (fun a => (m a : ℝ)^2 / (8*n a) - (2/3)*Real.log (n a : ℝ)) atTop atBot →
  Tendsto (fun a => probability (n a) (m a)) atTop (𝓝 1)

end DicBefore
/-! ## Proofs -/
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


theorem card_L (n : ℕ) [NeZero n] : #(L n) = 2*n-2 := by
  have hn := NeZero.pos n
  have h : (n : Z n) ≠ 0 := by
    intro e
    have b := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at b
    omega
  rw [L,card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega

theorem pairs_le (h : S ⊆ L n) : 2 * pairs S ≤ S.card := by
  rw [pairs_card h]
  exact card_le_card inter_subset_left

/-- Delete the lower label in every opposite pair, marking its surviving partner. -/
theorem tuples_choose (n : ℕ) [NeZero n] (k d : ℕ) :
    #(((L n).powersetCard k).filter fun S => pairs S = d) ≤
      (2*n-2).choose (k-d) * (k-d).choose d := by
  let low := fun S : Finset (Z n) => (S ∩ S.image Neg.neg).filter fun i => i.val < (-i).val
  have sub (S : Finset (Z n)) : low S ⊆ S :=
    fun _ hi => (mem_inter.mp (mem_filter.mp hi).1).1
  let encode := fun S : Finset (Z n) =>
    (⟨S \ low S,(low S).image Neg.neg⟩ : Σ _ : Finset (Z n), Finset (Z n))
  let decode := fun p : Σ _ : Finset (Z n), Finset (Z n) => p.1 ∪ p.2.image Neg.neg
  have recov (S : Finset (Z n)) : decode (encode S) = S := by
    have e : ((low S).image Neg.neg).image Neg.neg = low S := by
      ext i
      rw [neg_mem,neg_mem,neg_neg]
    change S \ low S ∪ ((low S).image Neg.neg).image Neg.neg = S
    rw [e,sdiff_union_of_subset (sub S)]
  let U := (L n).powersetCard (k-d)
  apply le_trans (b := #(U.sigma fun A => A.powersetCard d))
  · apply card_le_card_of_injOn encode
    · intro S hS
      obtain ⟨hs,hp⟩ := mem_filter.mp hS
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
      have hl : #(low S) = d := (paired_half hs).1.trans hp
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans hs,?_⟩,
        mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · change #(S \ low S) = k-d
        rw [card_sdiff_of_subset (sub S),hl,hk]
      · intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        obtain ⟨ha,hb⟩ := mem_filter.mp hj
        refine mem_sdiff.mpr ⟨(neg_mem S j).mp (mem_inter.mp ha).2,fun h' => ?_⟩
        have hc := (mem_filter.mp h').2
        rw [neg_neg] at hc
        exact hc.not_ge hb.le
      · change #((low S).image Neg.neg) = d
        rw [card_image_of_injective _ neg_injective,hl]
    · intro A _ B _ h
      exact (recov A).symm.trans ((congrArg decode h).trans (recov B))
  · rw [card_sigma]
    have e : (∑ A ∈ U, #(A.powersetCard d)) = ∑ _A ∈ U, (k-d).choose d := by
      apply sum_congr rfl
      intro A ha
      rw [card_powersetCard,(mem_powersetCard.mp ha).2]
    rw [e,sum_const,smul_eq_mul]
    simp [U,card_powersetCard,card_L]

theorem tuples (n : ℕ) [NeZero n] (k d : ℕ) :
    #(((L n).powersetCard k).filter fun S => pairs S = d) ≤
      (2*n)^(k-d) * 2^k :=
  (tuples_choose n k d).trans (Nat.mul_le_mul
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
end DicGraphs
namespace DicLimit
open Filter Topology

def t (n m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)/(8*n)

def err (n m k : ℕ) : ℝ := 100*((k:ℝ)+1)^2*((m:ℝ)^3/n^2 + (m:ℝ)/n)

variable {n m L : ℕ → ℕ} {c l : ℝ}

theorem nreal (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => (n a : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hn

theorem logtop (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => Real.log (n a : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (nreal hn)

end DicLimit

namespace DicGraphs
open Finset GraphDegrees QuaternionGroup
variable {n : ℕ} [NeZero n] {S : Finset (Z n)}

def probS (S : Finset (Z n)) (m : ℕ) : ℝ :=
  (((univ : Finset (QuaternionGroup n)).powersetCard m).filter
    (fun A => ∀ i ∈ S, a i ∉ products A)).card /
      (((univ : Finset (QuaternionGroup n)).powersetCard m).card:ℝ)

private lemma allowance (k m f : ℕ) (hf : f ≤ 2*k) (hm : m ≤ n) :
    GraphDegrees.err (4*n) (2*k) m + 4*(m:ℝ)*f/(4*n) +
      f*(m:ℝ)*((m:ℝ)-1)/(32*(n:ℝ)^2) ≤ DicLimit.err n m k := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hf' : (f:ℝ) ≤ 2*k := by exact_mod_cast hf
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  unfold GraphDegrees.err DicLimit.err
  push_cast
  rw [←sub_nonneg]
  field_simp
  ring_nf
  linarith only [show (0:ℝ) ≤ (n:ℝ)*m by positivity,
    show (0:ℝ) ≤ (n:ℝ)*m*k by positivity, show (0:ℝ) ≤ (n:ℝ)*m*k^2 by positivity,
    show (0:ℝ) ≤ (m:ℝ)*f by positivity, show (0:ℝ) ≤ (m:ℝ)^3 by positivity,
    show (0:ℝ) ≤ (m:ℝ)^3*k by positivity, show (0:ℝ) ≤ (m:ℝ)^3*k^2 by positivity,
    mul_le_mul_of_nonneg_right hf' (show (0:ℝ) ≤ (m:ℝ)*n by positivity),
    mul_le_mul_of_nonneg_right hf' (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ (k:ℝ)*m by positivity)]

omit [NeZero n] in
private lemma tt (m : ℕ) : 0 ≤ DicLimit.t n m := by
  unfold DicLimit.t
  cases m with
  | zero => simp
  | succ m => push_cast; rw [add_sub_cancel_right]; positivity

private lemma lead_eq (h : S ⊆ L n) (m : ℕ) :
    lead (B S) m = -((3/2:ℝ)*S.card-pairs S)*DicLimit.t n m +
      (F S).card*(m:ℝ)*((m:ℝ)-1)/(32*(n:ℝ)^2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have e : (total (B S):ℝ) + (F S).card + 4*pairs S*n = 6*(S.card:ℝ)*n := by
    exact_mod_cast total_eq h
  rw [lead, QuaternionGroup.card,DicLimit.t]
  push_cast
  rw [show (total (B S):ℝ) = 6*(S.card:ℝ)*n-(F S).card-4*pairs S*n by linarith]
  field_simp; ring


theorem sharp_estimates (h : S ⊆ L n) (m : ℕ) (hm : 2*(2*S.card+1)*m ≤ 2*n) :
    let k := S.card
    Real.exp (-((3/2:ℝ)*k-pairs S)*DicLimit.t n m - DicLimit.err n m k) ≤ probS S m ∧
    probS S m ≤ Real.exp (-((3/2:ℝ)*k-pairs S)*DicLimit.t n m + DicLimit.err n m k) := by
  dsimp only
  have hn := NeZero.pos n
  have hsize : 2*S.card*m + m ≤ n := by
    rw [mul_assoc,add_mul,one_mul] at hm
    omega
  obtain ⟨he,hb,_,hf,_⟩ := result S h m
  have hs : 4*m*(F S).card ≤ 4*n := by
    calc
      _ ≤ 4*m*(2*S.card) := Nat.mul_le_mul_left _ hf
      _ = 4*(2*S.card*m) := by ring
      _ ≤ _ := by omega
  obtain ⟨_,hu,hl⟩ := GraphDegrees.result (B S) (2*S.card) m hb
    (by rw [QuaternionGroup.card]; omega) (by rw [QuaternionGroup.card]; omega)
  specialize hl (F S)
  rw [QuaternionGroup.card] at hl hu
  have g := hl.2 hs
  have he' := allowance S.card m (F S).card hf (by omega : m ≤ n)
  have hc : 0 ≤ (F S).card*(m:ℝ)*((m:ℝ)-1)/(32*(n:ℝ)^2) := by
    cases m with
    | zero => simp
    | succ m => push_cast; rw [add_sub_cancel_right]; positivity
  have hd : 0 ≤ 4*(m:ℝ)*(F S).card/(4*n) := by positivity
  rw [lead_eq h] at g hu
  push_cast at g hu
  unfold probS
  rw [he,card_powersetCard,card_univ,QuaternionGroup.card]
  constructor
  · refine le_trans (Real.exp_le_exp.mpr ?_) g
    linarith only [he',hc]
  · have hsub : #(avoid (B S) (F S) m) ≤ #(valid (B S) m) := card_filter_le _ _
    rw [prob,QuaternionGroup.card] at hu
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity))
      (le_trans hu (Real.exp_le_exp.mpr ?_))
    linarith only [he',hd]

theorem estimates (h : S ⊆ L n) (m : ℕ) (hm : 2*(2*S.card+1)*m ≤ 2*n) :
    let k := S.card
    Real.exp (-(3/2:ℝ)*k*DicLimit.t n m + (-1)*DicLimit.err n m k) ≤ probS S m ∧
    probS S m ≤ Real.exp (-((3/2:ℝ)*k-pairs S)*DicLimit.t n m + DicLimit.err n m k) := by
  obtain ⟨hl,hu⟩ := sharp_estimates h m hm
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) hl,hu⟩
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (pairs S)) (tt (n:=n) m)]

end DicGraphs
namespace DicMoments
open Finset Filter Topology QuaternionGroup DicGraphs DicLimit
variable {n : ℕ} [NeZero n]

theorem sum_comm_div {α : Type} (T : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ i ∈ T, f i / d) = (∑ i ∈ T, f i) / d := by simp only [div_eq_mul_inv,sum_mul]

def sample (n m : ℕ) [NeZero n] := (univ : Finset (QuaternionGroup n)).powersetCard m

def omitted (A : Finset (QuaternionGroup n)) := (L n).filter fun i => a i ∉ products A

def moment (n m k : ℕ) [NeZero n] :=
  (∑ A ∈ sample n m, ((omitted A).card.choose k:ℝ)) / (sample n m).card

theorem total (m k : ℕ) :
    moment n m k = ∑ S ∈ (L n).powersetCard k, probS S m := by
  have p (S : Finset (Z n)) (hs : S ∈ (L n).powersetCard k) :
      probS S m = (∑ A ∈ sample n m, if S ∈ (omitted A).powersetCard k then (1:ℝ) else 0) /
        (sample n m).card := by
    have e : ((sample n m).filter fun A => ∀ i ∈ S, a i ∉ products A) =
        (sample n m).filter fun A => S ∈ (omitted A).powersetCard k := by
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
      ext A
      simp only [mem_filter,mem_powersetCard,hk,and_true,omitted,subset_iff]
      grind
    unfold probS
    rw [←sum_filter,←e,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [sum_congr rfl p, sum_comm_div, sum_comm]
  unfold moment
  congr 1
  apply sum_congr rfl
  intro A _
  have h : (omitted A).powersetCard k ⊆ (L n).powersetCard k :=
    fun S hs => mem_powersetCard.mpr ⟨(mem_powersetCard.mp hs).1.trans (filter_subset _ _),
      (mem_powersetCard.mp hs).2⟩
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp

end DicMoments
namespace DicNoise
open Finset QuaternionGroup DicGraphs
variable {n : ℕ} [NeZero n]

def level (n m : ℕ) [NeZero n] := (univ : Finset (QuaternionGroup n)).powersetCard m
def quotients (A : Finset (QuaternionGroup n)) := image₂ (fun x y => x*y⁻¹) A A
def W (A : Finset (QuaternionGroup n)) := ((L n).filter fun i => a i ∉ products A).card
def negDelta (A : Finset (QuaternionGroup n)) : ℤ :=
  ((quotients A).card:ℤ) - (products A).card

def avg (n m : ℕ) [NeZero n] (f : Finset (QuaternionGroup n) → ℕ) : ℝ :=
  ((∑ A ∈ level n m, f A : ℕ) : ℝ) / (level n m).card
end DicNoise
namespace DicNoise.Aux
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A


variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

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

def adj (d : Bool) (g x : G) := ({partner d g x,back d g x} : Finset G).erase x

omit [Fintype G] in
theorem bounded (d : Bool) (g : G) : GraphDegrees.Bounded (adj d g) 2 := by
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
    misses (op d) g m ⊆ GraphDegrees.valid (adj d g) m := by
  intro A ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,?_⟩
  intro x hx y hy hh
  apply hb
  rcases mem_insert.mp (mem_of_mem_erase hh) with h|h
  · exact mem_image₂.mpr ⟨_,hy,_,hx,(solve _ _ _ _).mpr h⟩
  · rw [mem_singleton] at h
    exact mem_image₂.mpr ⟨_,hx,_,hy,(solve _ _ _ _).mpr (by rw [h,right])⟩

end DicNoise.Aux

namespace DicNoise
open Finset QuaternionGroup DicGraphs
variable {n : ℕ} [NeZero n]
private theorem half_ne : (n : Z n) ≠ 0 := by
  have hn := NeZero.pos n
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at e; omega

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

private theorem root_one (g : QuaternionGroup n) :
    g*g=1 ↔ g=1 ∨ g=a n := by
  cases g with
  | a i => simpa only [a_mul_a,one_def,a.injEq] using double_zero i
  | xa i =>
    rw [←sq,xa_sq,one_def]
    simp only [a.injEq,half_ne,reduceCtorEq,or_self]

theorem level_size (n m : ℕ) [NeZero n] : (level n m).card = (4*n).choose m := by
  rw [level,card_powersetCard,card_univ,QuaternionGroup.card]

def p (d : Bool) (g : QuaternionGroup n) (m : ℕ) : ℝ :=
  ((Aux.misses (Aux.op d) g m).card : ℝ) / (level n m).card

private theorem upper (d : Bool) (g : QuaternionGroup n) {m : ℕ} (hm : 6*m ≤ 4*n)
    (hm0 : 0 < m) (k : ℕ) (h : k*(4*n) ≤ GraphDegrees.total (Aux.adj d g)+4) :
    p d g m ≤ Real.exp (-(k:ℝ)*DicLimit.t n m + DicLimit.err n m 2) := by
  have hB := (GraphDegrees.bounds (Aux.bounded d g) m (by rw [QuaternionGroup.card]; exact hm)).2
  refine le_trans ?_ (hB.trans (Real.exp_le_exp.mpr ?_))
  · unfold p GraphDegrees.prob
    rw [level_size,QuaternionGroup.card]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (Aux.subgraph d g m)))
      (by positivity)
  unfold GraphDegrees.lead GraphDegrees.err DicLimit.t DicLimit.err
  rw [QuaternionGroup.card]
  push_cast
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have h' : (k:ℝ)*(4*n) ≤ (GraphDegrees.total (Aux.adj d g):ℝ)+4 := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_right h' (show 0 ≤ (m:ℝ)-1 from
    by linarith)
  field_simp
  nlinarith only [hh,hn,hm1,sq_nonneg ((m:ℝ)-1),sq_nonneg (m:ℝ)]

omit [NeZero n] in
private theorem degree (d : Bool) (g x : QuaternionGroup n) (h : Aux.partner d g x ≠ x) :
    1 ≤ (Aux.adj d g x).card ∧
    (Aux.partner d g x ≠ Aux.back d g x → (Aux.adj d g x).card = 2) := by
  have hb : Aux.back d g x ≠ x := by
    intro e
    exact h (by simpa only [e] using Aux.right d g x)
  unfold Aux.adj
  rw [erase_eq_of_notMem (by simp [Ne.symm h,Ne.symm hb])]
  exact ⟨card_pos.mpr ⟨_,mem_insert_self ..⟩,fun t => card_pair t⟩

private theorem diff_degree (g : QuaternionGroup n) (h : g ≠ 1) (hz : g ≠ a n) :
    2*(4*n) ≤ GraphDegrees.total (Aux.adj true g)+4 := by
  have he : g ≠ g⁻¹ := fun e => by
    have t : g*g = 1 := by exact inv_eq_iff_mul_eq_one.mp e.symm
    exact ((root_one g).mp t).elim h hz
  have hd (x : QuaternionGroup n) : (Aux.adj true g x).card = 2 :=
    (degree true g x (by simp [Aux.partner,h])).2 (by simp [Aux.partner,Aux.back,he])
  simp [GraphDegrees.total,hd,QuaternionGroup.card]
  omega

private theorem identity_zero (n m : ℕ) [NeZero n] (hm : 0 < m) :
    p true (1 : QuaternionGroup n) m = 0 := by
  have he : Aux.misses (Aux.op true) (1 : QuaternionGroup n) m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    obtain ⟨x,hx⟩ := card_pos.mp ((mem_powersetCard.mp ha).2.symm ▸ hm : 0 < A.card)
    exact hb (mem_image₂.mpr ⟨x,hx,x,hx,by simp [Aux.op]⟩)
  simp [p,he]

private theorem miss_sum (m : ℕ) (d : Bool) (S : Finset (QuaternionGroup n)) :
    avg n m (fun A => (S.filter fun g => g ∉ image₂ (Aux.op d) A A).card) =
      ∑ g ∈ S, p d g m := by
  unfold avg p Aux.misses level
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul]
  simp_rw [card_filter,Nat.cast_sum]
  rw [sum_comm]

end DicNoise
namespace DicBefore
open Finset DicGraphs DicNoise DicMoments
open DicLimit (t err)
variable {n : ℕ} [NeZero n] {m : ℕ}
omit [NeZero n] in
theorem err_mono {k : ℕ} (hk : k ≤ 3) : err n m k ≤ err n m 3 := by
  unfold err
  gcongr

theorem second (hm : 5*m ≤ n) :
    moment n m 2 ≤ 2*(n:ℝ)^2*Real.exp (-3*t n m + err n m 3) +
    8*n*Real.exp (-2*t n m + err n m 3) := by
  let P := (L n).powersetCard 2
  let g (r : ℝ) := Real.exp (-r*t n m + err n m 3)
  have pt (S) (hs : S ∈ P) :
      probS S m ≤ g 3 + if pairs S = 1 then g 2 else 0 := by
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
    have hp := pairs_le hs
    apply (estimates hs m (by rw [hk]; omega)).2.trans
    rw [hk]
    have h := err_mono (n:=n) (m:=m) (by decide : 2 ≤ 3)
    by_cases h₁ : pairs S = 1
    · rw [ite_eq_left h₁,h₁]
      apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
      unfold g
      apply Real.exp_le_exp.mpr; push_cast; linarith
    · have hz : pairs S = 0 := by omega
      simp only [hz,zero_ne_one,↓reduceIte,add_zero]
      unfold g
      apply Real.exp_le_exp.mpr; push_cast; linarith
  rw [DicMoments.total]
  apply (sum_le_sum pt).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold P
    rw [card_powersetCard,card_L]
    have h : (2*n-2).choose 2 ≤ 2*n^2 := by
      rw [Nat.choose_two_right]
      have h := Nat.mul_le_mul (show 2*n-2 ≤ 2*n by omega) (show 2*n-2-1 ≤ 2*n by omega)
      rw [show 2*n*(2*n) = 4*n^2 by ring] at h; omega
    exact_mod_cast h
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h := tuples n 2 1
    norm_num at h
    exact_mod_cast (show (P.filter fun S => pairs S = 1).card ≤ 8*n by unfold P; omega)

open QuaternionGroup

def ave (n m : ℕ) [NeZero n] (f : Finset (QuaternionGroup n) → ℝ) :=
  (∑ A ∈ level n m, f A) / (level n m).card

def Q (A : Finset (QuaternionGroup n)) := (univ \ quotients A).card

def O (A : Finset (QuaternionGroup n)) :=
  ((univ : Finset (Z n)).filter fun i => xa i ∉ products A).card

private lemma size_pos (hm : m ≤ 4*n) : (0:ℝ) < (level n m).card := by
  rw [level_size]
  exact_mod_cast Nat.choose_pos hm

theorem first (hm : 5*m ≤ n) :
    (2*(n:ℝ)-2)*Real.exp (-(3/2:ℝ)*t n m - err n m 3) ≤ ave n m (fun A => W A) := by
  have h : ave n m (fun A => W A) = moment n m 1 := by
    simp [ave,W,moment,sample,level,omitted]
  have hv : (↑(L n).card : ℝ) = 2*n-2 := by
    rw [card_L,Nat.cast_sub (by have := NeZero.pos n; omega)]
    push_cast; rfl
  rw [h,DicMoments.total,←hv]
  rw [show ((L n).card : ℝ) = ((L n).powersetCard 1).card by simp,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro S hs
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
  apply le_trans _ (estimates hs m (by rw [hk]; omega)).1
  apply Real.exp_le_exp.mpr
  rw [hk]
  push_cast
  linarith [err_mono (n:=n) (m:=m) (by decide : 1 ≤ 3)]

private lemma q_upper (hm0 : 0 < m) (hm : 5*m ≤ n) :
    ave n m (fun A => Q A) ≤ 4*n*Real.exp (-2*t n m + err n m 3)+1 := by
  let z : QuaternionGroup n := a n
  let E := Real.exp (-2*t n m + err n m 3)
  have hp (g : QuaternionGroup n) : p true g m ≤ E + if g = z then 1 else 0 := by
    by_cases h : g = z
    · rw [ite_eq_left h]
      apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [p,div_le_iff₀ (size_pos (by omega)),one_mul]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    rw [ite_eq_right h,add_zero]
    by_cases he : g = 1
    · rw [he,identity_zero n m hm0]
      exact (Real.exp_pos _).le
    apply (upper true g (by omega) hm0 2 (diff_degree g he h)).trans
    exact Real.exp_le_exp.mpr (by push_cast; linarith [err_mono (n:=n) (m:=m) (by decide : 2 ≤ 3)])
  have he : ave n m (fun A => Q A) = ∑ g : QuaternionGroup n, p true g m := by
    rw [←miss_sum]
    have eq (A : Finset (QuaternionGroup n)) :
        (univ.filter fun g => g ∉ image₂ (Aux.op true) A A) = univ \ quotients A := by
      ext; simp [quotients,Aux.op]
    simp only [avg,ave,Q,eq,Nat.cast_sum]
  rw [he]
  apply (sum_le_sum (s := univ) (fun g _ => hp g)).trans
  simp [sum_add_distrib,E,QuaternionGroup.card]


private lemma outer_prob (i : Z n) (hm0 : 0 < m) (hm : 5*m ≤ n) :
    Real.exp (-2*t n m-err n m 3) ≤ p false (xa i) m := by
  let g := xa i
  let B := Aux.adj false g
  have hv : GraphDegrees.valid B m ⊆ Aux.misses (Aux.op false) g m := by
    intro A hA
    obtain ⟨hA,hb⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hA,fun h => ?_⟩
    obtain ⟨y,hy,x,hx,hxy⟩ := mem_image₂.mp h
    apply hb x hx y hy
    refine mem_erase.mpr ⟨?_,mem_insert.mpr (.inl ((Aux.solve false g y x).mp hxy))⟩
    intro e
    subst y
    change x*x = xa i at hxy
    cases x with
    | a j => simp at hxy
    | xa j => rw [←sq,xa_sq] at hxy; contradiction
  have hB := Aux.bounded false g
  have ht : GraphDegrees.total B ≤ 8*n := by
    have hh := sum_le_sum (s := univ) (fun x _ => hB.2.2 x)
    simp only [sum_const,card_univ,QuaternionGroup.card,smul_eq_mul] at hh
    exact hh.trans (by omega)
  have hb := (GraphDegrees.bounds hB m (by rw [QuaternionGroup.card]; omega)).1
  refine le_trans (le_trans (Real.exp_le_exp.mpr ?_) hb) ?_
  · unfold GraphDegrees.lead GraphDegrees.err t err
    rw [QuaternionGroup.card]
    push_cast
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
    have h' : (GraphDegrees.total B:ℝ) ≤ 8*n := by exact_mod_cast ht
    have hh := mul_le_mul_of_nonneg_right h' (show 0 ≤ (m:ℝ)-1 by linarith)
    field_simp
    unfold B at hh
    nlinarith only [hh,hn,sq_nonneg (m:ℝ)]
  · unfold GraphDegrees.prob p
    rw [level_size,QuaternionGroup.card]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hv)) (by positivity)

private lemma outer_mean (hm0 : 0 < m) (hm : 5*m ≤ n) :
    2*n*Real.exp (-2*t n m-err n m 3) ≤ ave n m (fun A => O A) := by
  let S := (univ : Finset (Z n)).image xa
  have he : ave n m (fun A => O A) = ∑ g ∈ S, p false g m := by
    rw [←miss_sum]
    have eq (A : Finset (QuaternionGroup n)) :
        (S.filter fun g => g ∉ image₂ (Aux.op false) A A).card = O A := by
      rw [show S = (univ : Finset (Z n)).image xa by rfl,filter_image,
        card_image_of_injective _ (fun _ _ => xa.inj)]
      rfl
    simp only [avg,ave,eq,Nat.cast_sum]
  rw [he]
  apply le_trans (b := ∑ _g ∈ S, Real.exp (-2*t n m-err n m 3))
  · simp [S,card_image_of_injective _ (show Function.Injective (xa (n:=n)) from fun _ _ => xa.inj),
      ZMod.card]
  apply sum_le_sum
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact outer_prob i hm0 hm

theorem point (A : Finset (QuaternionGroup n)) :
    (CriticalVariance.delta A : ℝ) ≤ (Q A:ℝ) - W A - O A := by
  let R := ((L n).filter fun i => a i ∉ products A).image a
  let T := ((univ : Finset (Z n)).filter fun i => xa i ∉ products A).image xa
  have hd : Disjoint R T := by
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    obtain ⟨j,_,e⟩ := mem_image.mp hg'
    contradiction
  have hs : R ∪ T ⊆ univ \ products A := by
    intro g hg
    refine mem_sdiff.mpr ⟨mem_univ g,?_⟩
    rcases mem_union.mp hg with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_sdiff_of_subset (subset_univ _),card_univ] at hc
  unfold R T at hc
  rw [card_image_of_injective _ (fun _ _ => a.inj),card_image_of_injective _ (fun _ _ => xa.inj)] at hc
  have ha := card_le_univ (products A)
  have hb := card_le_univ (quotients A)
  unfold Q O W
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [show CriticalVariance.delta A = ((products A).card:ℤ) - (quotients A).card by rfl]
  exact_mod_cast (show ((products A).card:ℤ) - (quotients A).card ≤
    ((Fintype.card (QuaternionGroup n) - (quotients A).card : ℕ):ℤ) - W A - O A by
    unfold W O; omega)

open CriticalVariance (delta)

def bad (n m : ℕ) [NeZero n] := ((level n m).filter fun A => 0 ≤ delta A).card

def failure (n m : ℕ) [NeZero n] : ℝ := (bad n m : ℝ)/(level n m).card

private theorem complement (hm : m ≤ 4*n) : probability n m = 1 - failure n m := by
  let S := level n m
  have h := card_filter_add_card_filter_not (s := S) (fun A => 0 ≤ delta A)
  have he (A : Finset (QuaternionGroup n)) :
      (¬0 ≤ delta A) ↔ (image₂ (· * ·) A A).card < (image₂ (fun x y => x*y⁻¹) A A).card := by
    unfold delta; omega
  simp_rw [he] at h
  have hp := size_pos hm
  unfold probability failure bad level
  unfold S level at h
  unfold level at hp
  dsimp only
  rw [eq_sub_iff_add_eq,add_comm,←add_div,←Nat.cast_add,h,div_self hp.ne']

private lemma mean_raw (hm0 : 0 < m) (hm : 5*m ≤ n) :
    ave n m (fun A => delta A) ≤
      3 - (n:ℝ)*Real.exp (-2*t n m + err n m 3)*(t n m - 8*err n m 3) := by
  have hu : ave n m (fun A => delta A) ≤ ave n m (fun A => Q A) -
      ave n m (fun A => W A) - ave n m (fun A => O A) := by
    unfold ave
    rw [←sub_div,←sub_div,←sum_sub_distrib,←sum_sub_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun A _ => point A) (by positivity)
  apply hu.trans
  apply le_trans (sub_le_sub (sub_le_sub (q_upper hm0 hm) (first hm)) (outer_mean hm0 hm))
  set x := t n m
  set e := err n m 3
  have hx : 0 ≤ x := DicGraphs.tt _
  have he : 0 ≤ e := by unfold e err; positivity
  have h1 : Real.exp (-(3/2:ℝ)*x - e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/2-2*e))
    (show 0 ≤ (n:ℝ)*Real.exp (-2*x+e) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*e))
    (show 0 ≤ (n:ℝ)*Real.exp (-2*x+e) by positivity)
  rw [mul_assoc _ _ (Real.exp _),←Real.exp_add,
    show -2*x+e+(x/2-2*e) = -(3/2:ℝ)*x-e by ring] at h2
  rw [mul_assoc _ _ (Real.exp _),←Real.exp_add,show -2*x+e+ -2*e = -2*x-e by ring] at h3
  linarith only [h1,h2,h3]

private lemma variance (hm : m ≤ 4*n) (hd : ave n m (fun A => delta A) ≤ 0) :
    failure n m * (ave n m (fun A => delta A))^2 ≤ 8*(m:ℝ)^3 := by
  let S := level n m
  let N := (S.card:ℝ)
  let f (A : Finset (QuaternionGroup n)) := (delta A:ℝ)
  let D := ∑ A ∈ S, f A
  have hn : 0 < N := size_pos hm
  have hd' : D ≤ 0 := by
    change D/N ≤ 0 at hd
    simpa using (div_le_iff₀ hn).mp hd
  have hv : N * (∑ A ∈ S, f A ^ 2) ≤ D^2 + 8*(m:ℝ)^3*N^2 := by
    have h := CriticalVariance.variance (G := QuaternionGroup n) m
    dsimp only at h
    unfold N D f
    exact_mod_cast h
  have hi (A : Finset (QuaternionGroup n)) :
      (if 0 ≤ delta A then D^2 else 0) ≤ (N*f A-D)^2 := by
    split
    · rename_i h
      have hf : 0 ≤ f A := by unfold f; exact_mod_cast h
      nlinarith [mul_nonneg (mul_nonneg hn.le hf) (neg_nonneg.mpr hd'),sq_nonneg (N*f A)]
    exact sq_nonneg _
  have hu := sum_le_sum (s := S) (fun A _ => hi A)
  simp only [←sum_filter,sum_const,nsmul_eq_mul,sub_sq,mul_pow,sum_add_distrib,
    sum_sub_distrib,←mul_sum,←sum_mul] at hu
  change ((bad n m : ℝ)*D^2 ≤ N^2 * (∑ A ∈ S, f A ^ 2) - 2*(N*D)*D + N*D^2) at hu
  change (bad n m : ℝ)/N*(D/N)^2 ≤ _
  field_simp
  nlinarith only [hu,mul_le_mul_of_nonneg_left hv hn.le]

def scale (T : ℝ) := Real.exp (-2*T)/64

theorem bounded (T : ℝ) (hm2 : 2 ≤ m) (hm : 5*m ≤ n) (ht : t n m ≤ T)
    (he : 16*err n m 3 ≤ t n m) (hs : 3 ≤ scale T*(m:ℝ)^2) :
    failure n m ≤ 8/((scale T)^2*m) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h₀ : 0 < scale T := by unfold scale; positivity
  have h₁ : (m:ℝ)^2/16 ≤ (n:ℝ)*t n m := by
    unfold t
    field_simp
    nlinarith
  have h₂ : 2 * scale T*(m:ℝ)^2 ≤
      (n:ℝ)*Real.exp (-2*t n m + err n m 3)*(t n m - 8*err n m 3) := by
    have h₃ : Real.exp (-2*T) ≤ Real.exp (-2*t n m + err n m 3) :=
      Real.exp_le_exp.mpr (by linarith [show 0 ≤ err n m 3 by unfold err; positivity])
    have h₄ : (m:ℝ)^2/32 ≤ (n:ℝ)*(t n m - 8*err n m 3) := by
      nlinarith [mul_le_mul_of_nonneg_left he hn.le]
    unfold scale
    linarith only [mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le]
  have hd : ave n m (fun A => delta A) ≤ -(scale T*(m:ℝ)^2) := by
    linarith only [mean_raw (n:=n) (m:=m) (by omega) hm,h₂,hs]
  have hv := variance (n:=n) (m:=m) (by omega) (hd.trans (by exact neg_nonpos.mpr (by positivity)))
  have h₅ : (scale T*(m:ℝ)^2)^2 ≤ (ave n m (fun A => delta A))^2 := by
    rw [←neg_sq (ave n m (fun A => delta A))]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hd]) 2
  have h₆ := (mul_le_mul_of_nonneg_left h₅ (show 0 ≤ failure n m by unfold failure; positivity)).trans hv
  have hm0 : (0:ℝ) < m := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (m:ℝ)^3 by positivity)
  linarith only [h₆]

def R (n m : ℕ) : ℝ := 2*n*Real.exp (-(3/2:ℝ)*t n m)

private theorem moment_bound (hm : m ≤ 4*n) {r : ℝ} (hr : 1 ≤ r) :
    failure n m * r^2 ≤ 2*moment n m 2 - (2*r-1)*ave n m (fun A => W A) +
      r^2 + 2*r*ave n m (fun A => Q A) := by
  have pt (A : Finset (QuaternionGroup n)) :
      (if 0 ≤ delta A then r^2 else 0) ≤ 2*((W A).choose 2:ℝ) -
        (2*r-1)*W A + r^2 + 2*r*Q A := by
    rw [Nat.cast_choose_two]
    split
    · rename_i h
      have h₁ : (0:ℝ) ≤ delta A := by exact_mod_cast h
      have h₂ : (W A:ℝ) ≤ Q A := by linarith [point A,show (0:ℝ) ≤ O A by positivity]
      nlinarith only [sq_nonneg (W A:ℝ),mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r by linarith)]
    nlinarith only [sq_nonneg ((W A:ℝ)-r),mul_nonneg (show 0 ≤ r by linarith)
      (show 0 ≤ (Q A:ℝ) by positivity)]
  have h := sum_le_sum (s := level n m) (fun A _ => pt A)
  simp only [←sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,←mul_sum] at h
  change failure n m * r^2 ≤ 2*ave n m (fun A => (W A).choose 2) - _ + _ + _
  unfold failure bad ave
  have hp := size_pos hm
  field_simp
  linarith only [h]

theorem large (hm0 : 0 < m) (hm : 5*m ≤ n) (hr : 1 ≤ R n m) :
    failure n m ≤ Real.exp (err n m 3) - 1 + 2*err n m 3 +
      (8*Real.exp (err n m 3)+7)/R n m + 4*Real.exp (-(t n m)/2+err n m 3) := by
  let r := R n m
  let e := err n m 3
  let x := t n m
  have hx : 0 ≤ x := DicGraphs.tt _
  have he : 0 ≤ e := by unfold e err; positivity
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have h1 : r*(1-e)-2 ≤ ave n m (fun A => W A) := by
    apply le_trans _ (first hm)
    have ht := Real.exp_le_one_iff.mpr (show -(3/2:ℝ)*x-e ≤ 0 by linarith)
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-e))
      (show 0 ≤ 2*(n:ℝ)*Real.exp (-(3/2:ℝ)*x) by positivity)
    rw [mul_assoc _ _ (Real.exp (-e)),←Real.exp_add,←sub_eq_add_neg] at hh
    unfold r R
    dsimp only [x,e] at *
    linarith only [hh,ht]
  have h2 : 2*moment n m 2 ≤ r^2*Real.exp e + 8*r*Real.exp e := by
    have h : 2*moment n m 2 ≤ 2*(2*(n:ℝ)^2*Real.exp (-3*x+e) +
        8*n*Real.exp (-(3/2:ℝ)*x+e)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (second hm).trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by unfold x e; unfold x at hx; linarith)
    apply h.trans
    rw [show r = 2*n*Real.exp (-(3/2:ℝ)*x) by rfl,
      show -3*x+e = (-(3/2:ℝ)*x + -(3/2:ℝ)*x)+e by ring]
    simp only [Real.exp_add]
    exact le_of_eq (by ring)
  have hq : ave n m (fun A => Q A) ≤ 2*r*Real.exp (-x/2+e)+1 := by
    apply (q_upper hm0 hm).trans
    rw [show r = 2*n*Real.exp (-(3/2:ℝ)*x) by rfl,
      show -2*t n m + err n m 3 = -(3/2:ℝ)*x + (-x/2+e) by unfold x e; ring,
      Real.exp_add]
    exact le_of_eq (by ring)
  have h := moment_bound (n:=n) (m:=m) (by omega) hr
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*r-1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*r by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr')
  rw [add_mul,add_mul,div_mul_eq_mul_div,show (8*Real.exp (err n m 3)+7)*r^2/R n m =
    (8*Real.exp e+7)*r by change _ / r = _; field_simp; rfl]
  change failure n m*r^2 ≤ _ at h
  change _ ≤ (Real.exp e-1+2*e)*r^2 + (8*Real.exp e+7)*r + 4*Real.exp (-x/2+e)*r^2
  linarith only [h,h2,h3,h4,mul_nonneg hr'.le he]

open Filter Topology
open DicLimit (nreal logtop)

section
variable {N M : ℕ → ℕ}
    (hn : Tendsto N atTop atTop)
    (ht : Tendsto (fun a => t (N a) (M a) - (2/3)*Real.log (N a : ℝ)) atTop atBot)
include hn ht

private theorem rising : Tendsto (fun a => R (N a) (M a)) atTop atTop := by
  have h := (Real.tendsto_exp_atTop.comp (ht.const_mul_atBot_of_neg
    (by norm_num : (-3/2:ℝ)<0))).const_mul_atTop (by norm_num : (0:ℝ)<2)
  apply h.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
  rw [Function.comp_apply,show (-3/2:ℝ)*(t (N a) (M a) - 2/3*Real.log (N a : ℝ)) =
    Real.log (N a : ℝ) + -(3/2:ℝ)*t (N a) (M a) by ring,Real.exp_add,Real.exp_log ha,R,
    mul_assoc]

private theorem size :
    ∀ᶠ a in atTop, (M a : ℝ)^2 ≤ 65*(N a : ℝ)*Real.log (N a : ℝ) := by
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1),
    (logtop hn).eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_le_atBot 0)] with a hn' hl h
  have h₁ : t (N a) (M a) ≤ 4*Real.log (N a : ℝ) := by linarith
  unfold t at h₁
  rw [div_le_iff₀ (by linarith : 0 < 8*(N a : ℝ))] at h₁
  nlinarith [sq_nonneg ((M a : ℝ)-1),mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ N a by linarith)]

private theorem cubic :
    Tendsto (fun a => (M a : ℝ)^3/(N a : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun a => (65:ℝ)^3*(Real.log (N a : ℝ))^3 / (N a : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (nreal hn)).const_mul ((65:ℝ)^3)
    simpa [Function.comp_def,mul_div_assoc] using h
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [size hn ht,(nreal hn).eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a ha hn' hh
  have hl : ((M a : ℝ)^3/(N a : ℝ)^2)^2 ≤ (65:ℝ)^3*(Real.log (N a : ℝ))^3 / (N a : ℝ) := by
    field_simp
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) ha 3]
  exact lt_of_not_ge (fun h => (hl.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

private theorem linear :
    Tendsto (fun a => (M a : ℝ)/(N a : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [(cubic hn ht).eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a hh
  have he : ((M a : ℝ)/(N a : ℝ))^2 ≤ (M a : ℝ)^3 / (N a : ℝ)^2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases hz : M a = 0
    · simp [hz]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < M a) (by decide : 2 ≤ 3)
  exact lt_of_not_ge (fun h => (he.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

private theorem err_zero (d : ℕ) :
    Tendsto (fun a => err (N a) (M a) d) atTop (𝓝 0) := by
  have h := ((cubic hn ht).add (linear hn ht)).const_mul (100*((d:ℝ)+1)^2)
  rw [add_zero,mul_zero] at h
  exact h


private theorem relative (hm : Tendsto M atTop atTop) :
    ∀ᶠ a in atTop, 2 ≤ M a ∧ 5*M a ≤ N a ∧ 16*err (N a) (M a) 3 ≤ t (N a) (M a) := by
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_ge_atTop 1000000),
    (linear hn ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000000))]
    with a ha hb hc
  have hb' : (1000000:ℝ) ≤ M a := by exact_mod_cast hb
  have hc' : 1000000*(M a:ℝ) ≤ N a := by linarith [(div_lt_iff₀ ha).mp hc]
  refine ⟨by omega,by exact_mod_cast (show 5*(M a:ℝ) ≤ N a by linarith),?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) (M a))
  have h₂ := mul_le_mul_of_nonneg_right hb' ha.le
  have hb₀ : (0:ℝ) < M a := by linarith
  unfold err t
  push_cast
  field_simp
  nlinarith only [h₁,h₂,ha]

private theorem correction :
    Tendsto (fun a => Real.exp (err (N a) (M a) 3) - 1 + 2*err (N a) (M a) 3 +
      (8*Real.exp (err (N a) (M a) 3)+7)/R (N a) (M a)) atTop (𝓝 0) := by
  have he := err_zero hn ht 3
  have h := he.rexp
  have h' := ((h.sub_const 1).add (he.const_mul 2)).add
    (((h.const_mul 8).add_const 7).div_atTop (rising hn ht))
  simpa only [Real.exp_zero,sub_self,mul_zero,add_zero] using h'
end

theorem precritical {N M : ℕ → ℕ} [∀ a, NeZero (N a)]
    (hn : Tendsto N atTop atTop) (hm : Tendsto M atTop atTop)
    (ht : Tendsto (fun a => t (N a) (M a) - (2/3)*Real.log (N a : ℝ)) atTop atBot) :
    Tendsto (fun a => probability (N a) (M a)) atTop (𝓝 1) := by
  have hf : Tendsto (fun a => failure (N a) (M a)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb
      (by unfold failure; positivity),?_⟩
    intro b hb
    let T := 2 - 2*Real.log (b/16)
    have hp : 0 < scale T := by unfold scale; positivity
    have hs := (nreal hm).const_mul_atTop hp
    have hu : Tendsto (fun a => 8/((scale T)^2*(M a:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((nreal hm).const_mul_atTop (sq_pos_of_pos hp))
    filter_upwards [relative hn ht hm,hs.eventually (eventually_ge_atTop 3),
      hu.eventually (gt_mem_nhds hb),
      (rising hn ht).eventually (eventually_ge_atTop 1),
      (err_zero hn ht 3).eventually (gt_mem_nhds zero_lt_one),
      (correction hn ht).eventually (gt_mem_nhds (half_pos hb))]
      with a ha hs' hu' hr he hc
    obtain ⟨hm2,hm5,hrel⟩ := ha
    by_cases h : t (N a) (M a) ≤ T
    · refine lt_of_le_of_lt (bounded T hm2 hm5 h hrel ?_) hu'
      have hm' : (2:ℝ) ≤ M a := by exact_mod_cast hm2
      exact hs'.trans (mul_le_mul_of_nonneg_left (by nlinarith) hp.le)
    · have hv : Real.exp (-(t (N a) (M a))/2+err (N a) (M a) 3) ≤ b/16 := by
        rw [←Real.le_log_iff_exp_le (by positivity : 0 < b/16)]
        unfold T at h
        linarith
      apply lt_of_le_of_lt (large (by omega) hm5 hr)
      linarith only [hb,hv,hc]
  have h := hf.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [relative hn ht hm] with a ha
  exact (complement (n:=N a) (m:=M a) (by omega)).symm

theorem result : Claim := by
  intro N M hN hn hm ht
  apply precritical hn hm
  refine tendsto_atBot_mono' atTop ?_ ht
  apply Eventually.of_forall
  intro a
  dsimp only [t]
  gcongr
  nlinarith [Nat.cast_nonneg (α:=ℝ) (M a)]

#print axioms result
end DicBefore
