/-
A positive mean product–quotient gap at the square-root scale

For generalized dihedral groups of order 2n, let Δ = |AA|−|AA⁻¹|
for a uniform subset A of size m. The mean of Δ/n stays uniformly
positive when 1/1028 ≤ m²/n ≤ 10⁶ and n is sufficiently large,
provided the abelian rotation group has exponent greater than two.

---

For 2 ≤ m ≤ n/3, let a = exp(−m(m−1)/(8n)). Then the mean of Δ is at
least n a²(1−a)² − 1 − 40m³/n. In the stated range of m²/n, a sufficient
condition for a mean of at least ρn/2 is ρm ≥ 10¹⁴, where
ρ = exp(−250000)/20000².

The proof bounds single-label avoidance using the total degree of a graph
and an estimate on the loss from intersections of neighborhoods.
R. Ascoli et al., Sum and difference sets in generalized dihedral groups,
https://arxiv.org/abs/2210.00669, §§4–5.
Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, §3.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
namespace CriticalGroups
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A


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

def ρ : ℝ := Real.exp (-250000) / 20000^2

def Uniform : Prop := ∀ (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K],
  (∃ x : K, x ≠ -x) → ∀ m : ℕ,
  let n := Fintype.card K
  n ≤ 1028*m^2 → m^2 ≤ 1000000*n → 100000000000000 ≤ ρ*m →
  ρ*n ≤ 2*mean (D K) m

end CriticalGroups

/-! ## Proofs -/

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
end RegularAvoidance


namespace RegularAvoidance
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
    have := excess B A
    unfold N
    omega
  have hh := degree_bound h m r c he
  have hc := cost_bound h m hm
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

namespace CriticalGroups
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


theorem rho_pos : 0 < ρ := by unfold ρ; positivity

theorem rho_le : ρ ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (show (-250000:ℝ) ≤ 0 by norm_num)
  unfold ρ
  linarith

private theorem shape_pos {n m : ℝ} (hn : 0 < n) (hm : 2 ≤ m)
    (lo : n ≤ 1028*m^2) (hi : m^2 ≤ 1000000*n) :
    let a := Real.exp (-(m*(m-1))/(8*n))
    ρ ≤ a^2*(1-a)^2 := by
  let t := m*(m-1)/(8*n)
  have h₁ : (1:ℝ)/16448 ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h₂ : t ≤ 125000 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  intro a
  have he : a = Real.exp (-t) := by unfold a t; rw [neg_div]
  have hx : Real.exp (-250000) ≤ a^2 := by
    rw [he,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith
  have hy : 1/20000 ≤ 1-a := by
    have h3 : 1 + 1/16448 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    rw [he,Real.exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (Real.exp_pos t)]
    linarith
  calc
    ρ = Real.exp (-250000) * ((1:ℝ)/20000)^2 := by unfold ρ; ring
    _ ≤ _ := mul_le_mul hx (pow_le_pow_left₀ (by norm_num) hy _) (by positivity) (sq_nonneg _)

theorem uniform : Uniform := by
  intro K _ _ _ he m n lo hi ht
  have hp : (0:ℝ) < n := by unfold n; positivity
  have hm : (100000000000000:ℝ) ≤ m := ht.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) rho_le)
  have hm' : 100000000000000 ≤ m := by exact_mod_cast hm
  have hn : 3*m ≤ n := by nlinarith
  have hh := result K he m (by omega) hn
  dsimp only at hh
  rw [mul_div_assoc] at hh
  have hhi : (m:ℝ)^2 ≤ 1000000*n := by exact_mod_cast hi
  have hlo : (n:ℝ) ≤ 1028*(m:ℝ)^2 := by exact_mod_cast lo
  have hl : ρ ≤ (shape n m)^2 * (1-shape n m)^2 :=
    shape_pos hp (by linarith) hlo hhi
  have herr : (m:ℝ)^3/n ≤ 1000000*m := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg m)]
  have he' : 100000000*(m:ℝ) ≤ ρ*n := by
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hhi rho_pos.le]
  have hu := mul_le_mul_of_nonneg_left hl hp.le
  unfold n at *
  linarith only [hh,hu,herr,he',hm]

#print axioms result
#print axioms uniform

end CriticalGroups
