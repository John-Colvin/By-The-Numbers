/-
The mean quotient threshold in generalized dihedral groups

Let G be generalized dihedral over an abelian group of odd order n.
Choose a uniform m-element subset A of G. The first m for which
the mean size of AA⁻¹ reaches n is asymptotic to 2√(n log φ),
where φ is the golden ratio.

---

If m²/(4n) tends to t > 0, the mean size of AA⁻¹ divided by n
tends to 2 − exp(−t) − exp(−2t).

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
namespace DihedralMean
open Finset Filter
open scoped Topology

structure D (K : Type) where
  flip : Bool
  value : K
  deriving DecidableEq

variable {K : Type} [AddCommGroup K]

def rotation (x : K) : D K := ⟨false,x⟩
def reflection (x : K) : D K := ⟨true,x⟩

def mul (a b : D K) : D K :=
  ⟨a.flip ^^ b.flip, if a.flip then a.value - b.value else a.value + b.value⟩

def inv (a : D K) : D K := ⟨a.flip, if a.flip then a.value else -a.value⟩

instance : Group (D K) where
  one := rotation 0
  mul := mul
  inv := inv
  one_mul a := by change mul (rotation 0) a = a; cases a; simp [mul,rotation]
  mul_one a := by change mul a (rotation 0) = a; cases a; simp [mul,rotation]
  inv_mul_cancel a := by
    change mul (inv a) a = rotation 0
    obtain ⟨i,x⟩ := a
    cases i <;> simp [mul,rotation,inv]
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    obtain ⟨k,z⟩ := c
    cases i <;> cases j <;> cases k <;> simp [mul] <;> abel

def coords (K : Type) : D K ≃ Bool × K :=
  ⟨fun x => (x.flip,x.value),fun y => ⟨y.1,y.2⟩,fun _ => rfl,fun _ => rfl⟩

instance [Fintype K] : Fintype (D K) := Fintype.ofEquiv _ (coords K).symm

variable [Fintype K] [DecidableEq K]

def quotients (A : Finset (D K)) := image₂ (fun x y => x*y⁻¹) A A

def mean (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (m : ℕ) : ℝ :=
  (∑ A ∈ (univ : Finset (D K)).powersetCard m, ((quotients A).card : ℝ)) /
    ((Fintype.card (D K)).choose m)

def Claim : Prop := ∀ (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Fintype (K j)]
    [∀ j, DecidableEq (K j)] (m : ℕ → ℕ) (t : ℝ),
  let n := fun j => Fintype.card (K j)
  (∀ j, Odd (n j)) → Tendsto n atTop atTop → 0 < t →
  Tendsto (fun j => (m j:ℝ)^2 / (4*n j)) atTop (𝓝 t) →
  Tendsto (fun j => mean (K j) (m j) / n j) atTop (𝓝 (2-Real.exp (-t)-Real.exp (-2*t)))

def first (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] : ℕ :=
  sInf {m : ℕ | (Fintype.card K : ℝ) ≤ mean K m}

def phi : ℝ := (1 + Real.sqrt 5)/2

def Crossing : Prop := ∀ (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Fintype (K j)]
    [∀ j, DecidableEq (K j)],
  let n := fun j => Fintype.card (K j)
  (∀ j, Odd (n j)) → Tendsto n atTop atTop →
  Tendsto (fun j => (first (K j) : ℝ) / Real.sqrt (n j)) atTop
    (𝓝 (2 * Real.sqrt (Real.log phi)))

end DihedralMean
end

/-! ## Proofs -/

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

#print axioms lower
#print axioms bounds

end RegularAvoidance
end

noncomputable section
namespace DihedralMean
open Finset Filter RegularAvoidance
open scoped Topology
variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

private theorem cardD (K : Type) [Fintype K] :
    Fintype.card (D K) = 2*Fintype.card K := by
  rw [Fintype.card_congr (coords K),Fintype.card_prod,Fintype.card_bool]

private def B (g x : D K) := ({g*x,g⁻¹*x} : Finset (D K))

omit [Fintype K] in
private theorem reg (g : D K) (hg : g ≠ 1) :
    Regular (B g) (if g = g⁻¹ then 1 else 2) := by
  constructor
  · intro x; simp [B,hg]
  constructor
  · intro x y
    simp only [B,mem_insert,mem_singleton,inv_mul_eq_iff_eq_mul.symm]
    exact ⟨by rintro (rfl|rfl) <;> simp,by rintro (rfl|rfl) <;> simp⟩
  · intro x
    unfold B
    split
    next e => simp [←e]
    next e => exact card_pair (fun h => e (mul_right_cancel h))

private theorem event (g : D K) (m : ℕ) :
    valid (B g) m = ((univ : Finset (D K)).powersetCard m).filter fun A => g ∉ quotients A := by
  ext A
  simp only [valid,mem_filter,and_congr_right_iff]
  intro _
  constructor
  · intro h ha
    obtain ⟨x,hx,y,hy,e⟩ := mem_image₂.mp ha
    apply h y hy x hx
    exact mem_insert.mpr (Or.inl (by rw [←e,inv_mul_cancel_right]))
  · intro h x hx y hy he
    rcases mem_insert.mp he with rfl|he
    · exact h (mem_image₂.mpr ⟨_,hy,_,hx,mul_inv_cancel_right g x⟩)
    · have e := mem_singleton.mp he
      have ex : x=g*y := by rw [e,mul_inv_cancel_left]
      exact h (mem_image₂.mpr ⟨_,hx,_,hy,by rw [ex,mul_inv_cancel_right]⟩)

private theorem expected (m : ℕ) (hm : m ≤ Fintype.card (D K)) :
    mean K m + (∑ g : D K, prob (B g) m) = Fintype.card (D K) := by
  let S := (univ : Finset (D K)).powersetCard m
  let N := Fintype.card (D K)
  have eq (g : D K) : ((valid (B g) m).card : ℝ) = ∑ A ∈ S, if g ∉ quotients A then 1 else 0 := by
    rw [event,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold mean prob
  simp_rw [eq]
  simp only [div_eq_mul_inv,←sum_mul,←add_mul]
  rw [←div_eq_mul_inv,sum_comm,←sum_add_distrib]
  have e (A : Finset (D K)) :
      ((quotients A).card : ℝ) + (∑ g, if g ∉ quotients A then (1:ℝ) else 0) = N := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,←Nat.cast_add]
    have h := card_filter_add_card_filter_not (s:=univ) (fun g => g ∈ quotients A)
    rw [filter_mem_eq_inter,univ_inter,card_univ] at h
    exact congrArg (Nat.cast : ℕ → ℝ) h
  simp_rw [e]
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast (Nat.choose_pos hm).ne'


private theorem rot_reg (ho : Odd (Fintype.card K)) {x : K} (hx : x ≠ 0) :
    Regular (B (rotation x)) 2 := by
  have ne : rotation x ≠ 1 := by change rotation x ≠ rotation 0; simp [rotation,hx]
  have h : rotation x ≠ (rotation x)⁻¹ := by
    intro e
    have ex : x = -x := congrArg D.value e
    have dv : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp ex)
    have a := Nat.dvd_gcd dv addOrderOf_dvd_card
    rw [ho.coprime_two_left.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_nsmul] at a
    exact hx a
  simpa [h] using reg (rotation x) ne

omit [Fintype K] in
private theorem ref_reg (x : K) : Regular (B (reflection x)) 1 := by
  have ne : reflection x ≠ 1 := by change reflection x ≠ rotation 0; simp [rotation,reflection]
  have h : reflection x = (reflection x)⁻¹ := rfl
  simpa [show (reflection x)⁻¹ = reflection x from h.symm] using reg (reflection x) ne

private theorem zero_omission (m : ℕ) (hm : 0 < m) :
    prob (B (rotation (0:K))) m = 0 := by
  have e : valid (B (rotation (0:K))) m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨hc,h⟩ := mem_filter.mp ha
    have hA := (mem_powersetCard.mp hc).2
    obtain ⟨x,hx⟩ := card_pos.mp (hA.symm ▸ hm)
    apply h x hx x hx
    change x ∈ B (1 : D K) x
    simp [B]
  simp [prob,e]

private def approx (n m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (lead (2*n) 1 m + s*err (2*n) 1 m) +
  (1-1/(n:ℝ))*Real.exp (lead (2*n) 2 m + s*err (2*n) 2 m)

private theorem estimate (ho : Odd (Fintype.card K)) (m : ℕ) (hm : 0 < m)
    (h : 3*m ≤ Fintype.card K) :
    let n := Fintype.card K
    approx n m (-1) ≤ 2-mean K m/n ∧ 2-mean K m/n ≤ approx n m 1 := by
  intro n
  let low (d : ℕ) := Real.exp (lead (2*n) d m - err (2*n) d m)
  let high (d : ℕ) := Real.exp (lead (2*n) d m + err (2*n) d m)
  have a (x : K) : low 1 ≤ prob (B (reflection x)) m ∧ prob (B (reflection x)) m ≤ high 1 := by
    have e := bounds (ref_reg x) m (by rw [cardD];omega) (by rw [cardD];omega)
    rw [cardD] at e
    exact e
  have b (x : K) (hx : x ∈ univ.erase (0:K)) :
      low 2 ≤ prob (B (rotation x)) m ∧ prob (B (rotation x)) m ≤ high 2 := by
    have e := bounds (rot_reg ho (mem_erase.mp hx).1) m (by rw [cardD];omega) (by rw [cardD];omega)
    rw [cardD] at e
    exact e
  let tot := ∑ g : D K, prob (B g) m
  have eq : tot = (∑ x : K, prob (B (reflection x)) m) +
      ∑ x ∈ univ.erase (0:K), prob (B (rotation x)) m := by
    have t := Equiv.sum_comp (coords K).symm (fun g => prob (B g) m)
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at t
    have u := sum_erase_add (univ : Finset K) (fun x => prob (B (rotation x)) m) (mem_univ 0)
    rw [zero_omission _ hm,add_zero] at u
    rw [u]
    exact t.symm
  have l : (n:ℝ)*low 1 + (n-1:ℝ)*low 2 ≤ tot := by
    rw [eq]
    have t := add_le_add (sum_le_sum (s:=univ) (fun x _ => (a x).1)) (sum_le_sum (fun x hx => (b x hx).1))
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos (α:=K)),Nat.cast_one] at t
    exact t
  have u : tot ≤ (n:ℝ)*high 1 + (n-1:ℝ)*high 2 := by
    rw [eq]
    have t := add_le_add (sum_le_sum (s:=univ) (fun x _ => (a x).2)) (sum_le_sum (fun x hx => (b x hx).2))
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos (α:=K)),Nat.cast_one] at t
    exact t
  have he : mean K m + tot = 2*(n:ℝ) := by
    simpa [n,cardD] using expected (K:=K) m (by rw [cardD];omega)
  have hn : (0:ℝ)<n := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [show 2-mean K m/n = tot/n by field_simp;linarith]
  unfold approx
  simp only [neg_one_mul,←sub_eq_add_neg,one_mul]
  constructor
  · rw [le_div_iff₀ hn];apply le_trans _ l
    unfold low;field_simp;exact le_of_eq (by ring)
  · rw [div_le_iff₀ hn];apply u.trans
    unfold high;field_simp;exact le_of_eq (by ring)

private theorem aux_limits {n m : ℕ → ℕ} {t : ℝ} (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun j => (m j:ℝ)^2 / (4*n j)) atTop (𝓝 t)) :
    Tendsto (fun j => (m j:ℝ) / n j) atTop (𝓝 0) ∧
    ∀ s : ℝ, Tendsto (fun j => approx (n j) (m j) s) atTop
      (𝓝 (Real.exp (-t) + Real.exp (-2*t))) := by
  have ni : Tendsto (fun j => (1:ℝ) / n j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have mn : Tendsto (fun j => (m j:ℝ) / n j) atTop (𝓝 0) := by
    have h := ((ht.const_mul 4).mul ni).sqrt
    rw [mul_zero,Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    have h0 : (n j : ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
    rw [show 4*((m j:ℝ)^2/(4*n j))*(1/n j) = ((m j:ℝ)/n j)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  refine ⟨mn,fun s => ?_⟩
  have he (d : ℕ) : Tendsto (fun j => Real.exp
      (lead (2*n j) d (m j) + s*err (2*n j) d (m j))) atTop (𝓝 (Real.exp (-(d:ℝ)*t))) := by
    have h := (((ht.const_mul (-(d:ℝ))).add (mn.const_mul ((d:ℝ)/4))).add
      ((ht.mul mn).const_mul (4*s*((d:ℝ)+1)^2))).rexp
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    have h0 : (n j : ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
    unfold lead err
    congr 1
    push_cast
    field_simp
    ring
  simpa [approx] using (he 1).add ((ni.const_sub 1).mul (he 2))

theorem claim : Claim := by
  intro K _ _ _ m t n ho hn ht h
  obtain ⟨a,b⟩ := aux_limits hn h
  have e : ∀ᶠ j in atTop, approx (n j) (m j) (-1) ≤ 2-mean (K j) (m j)/n j ∧
      2-mean (K j) (m j)/n j ≤ approx (n j) (m j) 1 := by
    filter_upwards [h.eventually (lt_mem_nhds ht),a.eventually (gt_mem_nhds
      (show (0:ℝ)<1/3 by norm_num))] with j u v
    apply estimate (ho j)
    · by_contra! e
      simp [show m j = 0 by omega] at u
    · have h0 : 0 < (n j:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K j))
      have b := (div_lt_div_iff₀ h0 (by norm_num : (0:ℝ)<3)).mp v
      change 3*m j ≤ n j
      exact_mod_cast (show 3*(m j:ℝ) ≤ n j by linarith)
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le' (b (-1)) (b 1)
    (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)
  simpa only [sub_sub_cancel,←sub_sub] using t.const_sub 2

#print axioms claim

private theorem average_le {α : Type} [DecidableEq α] [Fintype α]
    (f : Finset α → ℕ) (hf : Monotone f) (k : ℕ) (hk : k < Fintype.card α) :
    (∑ A ∈ (univ : Finset α).powersetCard k, (f A : ℝ)) / ((Fintype.card α).choose k) ≤
    (∑ A ∈ (univ : Finset α).powersetCard (k+1), (f A : ℝ)) / ((Fintype.card α).choose (k+1)) := by
  let B : α → Finset α := fun _ => ∅
  let N := Fintype.card α
  let W := fun j => (univ : Finset α).powersetCard j
  have v (j : ℕ) : valid B j = W j := by ext;simp [valid,B,W]
  have h : Bounded B 0 := by simp [Bounded,B]
  have e := RegularAvoidance.exchange h k (fun A _ => f A)
  have q (A) (ha : A ∈ W k) : ∑ _ ∈ RegularAvoidance.free B A, f A = f A * (N-k) := by
    have a := (mem_powersetCard.mp ha).2
    rw [sum_const,smul_eq_mul,mul_comm]
    simp [RegularAvoidance.free,RegularAvoidance.hood,B,a,N,card_sdiff_of_subset (subset_univ A)]
  rw [v,v,sum_congr rfl q,←sum_mul] at e
  have a : (∑ A ∈ W k, f A)*(N-k) ≤ (∑ A ∈ W (k+1), f A)*(k+1) := by
    rw [e,sum_mul]
    apply sum_le_sum
    intro A ha
    apply (sum_le_sum (fun x _ => hf (erase_subset x A))).trans
    rw [sum_const,smul_eq_mul,(mem_powersetCard.mp ha).2,mul_comm]
  have l : (∑ A ∈ W k, f A)*N.choose (k+1) ≤ (∑ A ∈ W (k+1), f A)*N.choose k := by
    apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc,Nat.choose_succ_right_eq,←mul_assoc,mul_right_comm,
      mul_right_comm (∑ A ∈ W (k+1), f A)]
    exact Nat.mul_le_mul_right _ a
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk.le) (by exact_mod_cast Nat.choose_pos hk)]
  exact_mod_cast l

private theorem mean_mono {k m : ℕ} (hle : k ≤ m) (hm : m ≤ Fintype.card (D K)) :
    mean K k ≤ mean K m := by
  induction m,hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    apply (ih (by omega)).trans
    apply average_le _ _ m hm
    intro A A' ha
    apply card_le_card
    intro y hy
    obtain ⟨u,hu,v,hv,e⟩ := mem_image₂.mp hy
    exact mem_image₂.mpr ⟨u,ha hu,v,ha hv,e⟩

theorem attained (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] :
    (Fintype.card K : ℝ) ≤ mean K (first K) := by
  apply Nat.sInf_mem (s:={m : ℕ | (Fintype.card K : ℝ) ≤ mean K m})
  refine ⟨Fintype.card (D K),?_⟩
  have full : quotients (univ : Finset (D K)) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_image₂.mpr ⟨x,mem_univ _,1,mem_univ _,by simp⟩
  have a : (univ : Finset (D K)).powersetCard (Fintype.card (D K)) = {univ} := by
    ext A
    simp only [mem_powersetCard,subset_univ,true_and,mem_singleton]
    exact ⟨fun h => eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,h]),by rintro rfl; simp⟩
  change (Fintype.card K : ℝ) ≤ mean K _
  rw [mean,a,sum_singleton,full,card_univ,Nat.choose_self,cardD]
  push_cast;linarith


private def F (c : ℝ) := 2 - Real.exp (-(c^2/4)) - Real.exp (-2*(c^2/4))

private theorem increasing {a b : ℝ} (ha : 0 < a) (hab : a < b) : F a < F b := by
  have h : a^2 < b^2 := by nlinarith
  have e := Real.exp_lt_exp.mpr (show -(b^2/4) < -(a^2/4) by linarith)
  have d := Real.exp_lt_exp.mpr (show -2*(b^2/4) < -2*(a^2/4) by linarith)
  unfold F; linarith

private theorem golden :
    0 < 2*Real.sqrt (Real.log phi) ∧ F (2*Real.sqrt (Real.log phi)) = 1 := by
  have r := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have p : 1 < phi := by unfold phi; nlinarith [Real.sqrt_nonneg 5]
  have p' : 0 < phi := by linarith
  have q : phi^2 = phi+1 := by unfold phi;nlinarith
  have t := Real.log_pos p
  refine ⟨by positivity,?_⟩
  unfold F
  rw [show (2 * Real.sqrt (Real.log phi))^2 / 4 = Real.log phi by
    rw [mul_pow,Real.sq_sqrt t.le];ring]
  rw [show -2 * Real.log phi = -Real.log phi + -Real.log phi by ring,
    Real.exp_add,Real.exp_neg,Real.exp_log p']
  field_simp
  nlinarith

private def sample (c : ℝ) (n : ℕ) := ⌊c*Real.sqrt n⌋₊

private theorem probe (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Fintype (K j)]
    [∀ j, DecidableEq (K j)] (ho : ∀ j, Odd (Fintype.card (K j)))
    (hn : Tendsto (fun j => Fintype.card (K j)) atTop atTop) {c : ℝ} (hc : 0 < c) :
    let n := fun j => Fintype.card (K j)
    let m := fun j => sample c (n j)
    Tendsto (fun j => (m j : ℝ) / Real.sqrt (n j)) atTop (𝓝 c) ∧
    Tendsto (fun j => mean (K j) (m j) / n j) atTop (𝓝 (F c)) ∧
    ∀ᶠ j in atTop, m j ≤ Fintype.card (D (K j)) := by
  intro n m
  have a := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have b := (tendsto_nat_floor_div_atTop.comp (a.const_mul_atTop hc)).mul_const c
  rw [one_mul] at b
  have e : Tendsto (fun j => (m j : ℝ) / Real.sqrt (n j)) atTop (𝓝 c) := by
    apply b.congr'
    apply Eventually.of_forall
    intro j
    change (m j : ℝ) / (c*Real.sqrt (n j)) * c = _
    rw [div_mul_eq_div_div_swap,div_mul_cancel₀ _ hc.ne']
  have u : Tendsto (fun j => (m j : ℝ)^2 / (4*n j)) atTop (𝓝 (c^2/4)) := by
    apply ((e.pow 2).div_const 4).congr'
    apply Eventually.of_forall
    intro j
    dsimp only
    rw [div_pow,Real.sq_sqrt (by positivity)]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  refine ⟨e,claim K m _ ho hn (by positivity) u,?_⟩
  have z := (aux_limits hn u).1
  filter_upwards [z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2))] with j hj
  rw [cardD]
  have hp : 0 < (n j:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K j))
  exact_mod_cast ((div_lt_iff₀ hp).mp hj).le

theorem crossing : Crossing := by
  intro K _ _ _ n ho hn
  obtain ⟨hc,he⟩ := golden
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hc)
    obtain ⟨g,t,r⟩ := probe K ho hn ((max_lt_iff.mp hb).2)
    have l := (increasing (max_lt_iff.mp hb).2 hb').trans_eq he
    filter_upwards [g.eventually (lt_mem_nhds (max_lt_iff.mp hb).1), t.eventually (gt_mem_nhds l), r]
      with j h u v
    have hp : 0 < (n j:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K j))
    have hm : sample b (n j) < first (K j) := by
      by_contra! hy
      have e := (attained (K j)).trans (mean_mono hy v)
      exact ((div_lt_iff₀ hp).mp u).not_ge (by rw [one_mul];exact e)
    exact h.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm.le) (by positivity))
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    obtain ⟨g,t,_⟩ := probe K ho hn (hc.trans hb)
    have l := he.symm.trans_lt (increasing hc hb)
    filter_upwards [g.eventually (gt_mem_nhds hb'),t.eventually (lt_mem_nhds l)] with j h u
    have hp : 0 < (n j:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K j))
    have hm : first (K j) ≤ sample b (n j) := by
      apply Nat.sInf_le
      change (n j : ℝ) ≤ mean (K j) (sample b (n j))
      simpa only [one_mul] using ((lt_div_iff₀ hp).mp u).le
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) h

#print axioms attained
#print axioms crossing
end DihedralMean
end
