/-
Two thresholds for product and quotient sets in dicyclic groups

Take a uniform m-element subset A of the dicyclic group of order 4n.
Write t = m(m−1)/(8n) and D = |AA⁻¹| − |AA|.

As n tends to infinity, if t − (2/3) log n → c, then D converges in
law to a Poisson variable of mean 2 exp(−3c/2).

The majority among unbalanced sets changes later. If
t − 3 log n + log log n → c, then eventually more sets have D < 0
when c > log(2/3), and more have D > 0 when c < log(2/3).

---

For the second limit, the difference Pr(D < 0) − Pr(D > 0), multiplied
by exp(3t/2)/n, tends to √(6 exp c) − 2. This gives no sign at equality.
More generally, if t − (2/3) log n → ∞ and m³/n² → 0, then
Pr(D < 0) − Pr(D > 0) = m q/(2n) − (2+o(1)) n exp(−3t/2),
where q = 2^m binom(2n,m) / binom(4n,m).

Products and quotients use all ordered pairs from A, including equal entries.

For fixed-size counts see S. Mandal and Neetu, Exact and asymptotic
counts of MSTD, MDTS, and balanced sets in dicyclic groups, §6,
https://arxiv.org/abs/2602.09073. For omission graphs see Y. Amit et al.,
Product and quotient set dominance in finite groups, §3,
https://arxiv.org/abs/2610.12912.
For factorial moments see L. Federico, Phase transitions and connectivity
in random graphs (2020), Lemma 2.2.1.
https://pure.tue.nl/ws/portalfiles/portal/147808971/20200309_Federico.pdf#page=36

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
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
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace DicGraphs
open Finset
def products {G : Type} [Group G] [DecidableEq G] (A : Finset G) := image₂ (· * ·) A A
end DicGraphs
namespace DicLimit
def t (n m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)-1)/(8*n)
end DicLimit
namespace PoissonMoments
noncomputable def poisson (l : ℝ) (i : ℕ) := Real.exp (-l) * l^i / i.factorial
end PoissonMoments
namespace DicNoise
open Finset QuaternionGroup DicGraphs
variable {n : ℕ} [NeZero n]

def q (n m : ℕ) : ℝ := ((2^m * (2*n).choose m : ℕ) : ℝ) / (4*n).choose m
def level (n m : ℕ) [NeZero n] := (univ : Finset (QuaternionGroup n)).powersetCard m
def quotients (A : Finset (QuaternionGroup n)) := image₂ (fun x y => x*y⁻¹) A A
def negDelta (A : Finset (QuaternionGroup n)) : ℤ :=
  ((quotients A).card:ℤ) - (products A).card

def mass (n m : ℕ) [NeZero n] (f : Finset (QuaternionGroup n) → ℤ) (j : ℤ) : ℝ :=
  (((level n m).filter fun A => f A = j).card : ℝ) / (level n m).card

end DicNoise
namespace DicSign
open DicNoise
def value (x : ℤ) : ℝ := if x < 0 then 1 else if 0 < x then -1 else 0
def meanSign (n m : ℕ) [NeZero n] :=
  (∑ A ∈ level n m, value (negDelta A)) / (level n m).card

end DicSign

namespace DicyclicPoisson
open Filter Topology Real DicLimit DicNoise DicSign
def Claim : Prop := ∀ (N M : ℕ → ℕ) [∀ i, NeZero (N i)] (c : ℝ),
  Tendsto N atTop atTop →
  (Tendsto (fun i => t (N i) (M i) - (2/3)*log (N i : ℝ)) atTop (𝓝 c) →
    ∀ j : ℤ, Tendsto (fun i => mass (N i) (M i) negDelta j) atTop
      (𝓝 (if j < 0 then 0 else PoissonMoments.poisson (2*exp (-3*c/2)) j.toNat))) ∧
  (Tendsto (fun i => t (N i) (M i) - 3*log (N i : ℝ) + log (log (N i : ℝ))) atTop (𝓝 c) →
    Tendsto (fun i => meanSign (N i) (M i) * (exp ((3/2)*t (N i) (M i)) / N i))
      atTop (𝓝 (√(6*exp c) - 2)) ∧
    (log (2/3) < c → ∀ᶠ i in atTop, 0 < meanSign (N i) (M i)) ∧
    (c < log (2/3) → ∀ᶠ i in atTop, meanSign (N i) (M i) < 0))
  ∧ (Tendsto (fun i => t (N i) (M i) - (2/3)*log (N i : ℝ)) atTop atTop →
    Tendsto (fun i => (M i:ℝ)^3/(N i:ℝ)^2) atTop (𝓝 0) →
    Tendsto (fun i => (meanSign (N i) (M i) - (M i:ℝ)/(2*N i)*q (N i) (M i)) *
      (exp ((3/2)*t (N i) (M i)) / N i)) atTop (𝓝 (-2)))
end DicyclicPoisson

/-! ## Proofs -/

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

def err (n m k : ℕ) : ℝ := 100*((k:ℝ)+1)^2*((m:ℝ)^3/n^2 + (m:ℝ)/n)

variable {n m L : ℕ → ℕ} {c l : ℝ}

theorem nreal (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => (n a : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hn

theorem logtop (hn : Tendsto n atTop atTop) :
    Tendsto (fun a => Real.log (n a : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (nreal hn)

theorem ttop (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => t (n a) (m a)) atTop atTop := by
  simpa only [sub_add_cancel] using ht.add_atTop ((logtop hn).const_mul_atTop (by norm_num : (0:ℝ)<2/3))

theorem main (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => (n a : ℝ) * Real.exp (-(3/2:ℝ)*t (n a) (m a))) atTop
      (𝓝 (Real.exp (-3*c/2))) := by
  have hh := ht.const_mul (-3/2 : ℝ)
  rw [show (-3/2:ℝ)*c = -3*c/2 by ring] at hh
  apply ((Real.continuous_exp.tendsto _).comp hh).congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
  rw [Function.comp_apply,show (-3/2:ℝ)*(t (n a) (m a) - 2/3*Real.log (n a : ℝ)) =
    Real.log (n a : ℝ) + -(3/2:ℝ)*t (n a) (m a) by ring,Real.exp_add,Real.exp_log ha]

theorem size (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ a in atTop, (m a : ℝ)^2 ≤ 33*(n a : ℝ)*Real.log (n a : ℝ) := by
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1),
    (logtop hn).eventually (eventually_ge_atTop 1),
    (logtop hn).eventually (eventually_ge_atTop (c+1)),ht.eventually (gt_mem_nhds (by
      linarith : c < c+1))] with a hn' hl hc h
  have h₁ : t (n a) (m a) ≤ 2*Real.log (n a : ℝ) := by linarith
  unfold t at h₁
  rw [div_le_iff₀ (by linarith : 0 < 8*(n a : ℝ))] at h₁
  nlinarith [sq_nonneg ((m a : ℝ)-1),mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ n a by linarith)]

theorem cubic (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => (m a : ℝ)^3/(n a : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun a => (33:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (nreal hn)).const_mul ((33:ℝ)^3)
    simpa [Function.comp_def,mul_div_assoc] using h
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [size hn ht,(nreal hn).eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a ha hn' hh
  have hl : ((m a : ℝ)^3/(n a : ℝ)^2)^2 ≤ (33:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ) := by
    field_simp
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) ha 3]
  exact lt_of_not_ge (fun h => (hl.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

theorem capacity (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c))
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

theorem linear (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun a => (m a : ℝ)/(n a : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [(cubic hn ht).eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a hh
  have he : ((m a : ℝ)/(n a : ℝ))^2 ≤ (m a : ℝ)^3 / (n a : ℝ)^2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases hz : m a = 0
    · simp [hz]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < m a) (by decide : 2 ≤ 3)
  exact lt_of_not_ge (fun h => (he.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

theorem err_zero (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun a => err (n a) (m a) d) atTop (𝓝 0) := by
  have h := ((cubic hn ht).add (linear hn ht)).const_mul (100*((d:ℝ)+1)^2)
  rw [add_zero,mul_zero] at h
  exact h

theorem negligible_power (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c))
    (d p : ℕ) {b : ℝ} (hb : (3/2:ℝ)*p < b) (s : ℝ) :
    Tendsto (fun a => (n a : ℝ)^p * Real.exp (-b*t (n a) (m a) +
      s*err (n a) (m a) d)) atTop (𝓝 0) := by
  have h := ((ttop hn ht).const_mul_atTop_of_neg (sub_neg.mpr hb)).atBot_add
    ((err_zero hn ht d).const_mul s)
  have hs := ((main hn ht).pow p).mul (Real.tendsto_exp_atBot.comp h)
  rw [mul_zero] at hs
  apply hs.congr'
  filter_upwards with a
  rw [Function.comp_apply,mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem negligible (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c))
    (d : ℕ) :
    Tendsto (fun a => (n a : ℝ) * Real.exp (-2*t (n a) (m a) + err (n a) (m a) d))
      atTop (𝓝 0) := by
  simpa using negligible_power hn ht d 1 (b := 2) (by norm_num) 1

theorem moment (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*Real.log (n a : ℝ)) atTop (𝓝 c))
    (hL : Tendsto (fun a => (L a : ℝ)/(n a : ℝ)) atTop (𝓝 l))
    (k : ℕ) (s : ℝ) :
    Tendsto (fun a => ((L a).choose k : ℝ) *
      Real.exp (-(3/2:ℝ)*k*t (n a) (m a) + s*err (n a) (m a) k)) atTop
      (𝓝 ((l * Real.exp (-3*c/2))^k / k.factorial)) := by
  have h₁ := (choose_ratio hn hL k).mul ((main hn ht).pow k)
  have h₂ := (Real.continuous_exp.tendsto _).comp ((err_zero hn ht k).const_mul s)
  have h := h₁.mul h₂
  rw [mul_zero,Real.exp_zero,mul_one] at h
  rw [mul_pow]
  rw [div_mul_eq_mul_div] at h
  apply h.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a ha
  rw [Function.comp_apply,Real.exp_add,show -(3/2:ℝ)*k*t (n a) (m a) =
    k * (-(3/2:ℝ)*t (n a) (m a)) by ring,Real.exp_nat_mul,mul_pow]
  field_simp

end DicLimit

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

noncomputable section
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

def excess (n m k d : ℕ) := ((2*n:ℕ):ℝ)^(k-d) * 2^k *
  Real.exp (-((3/2:ℝ)*k-d)*t n m + err n m k)

def mainTerm (n m k : ℕ) [NeZero n] (s : ℝ) :=
  ((L n).card.choose k:ℝ) * Real.exp (-(3/2:ℝ)*k*t n m + s*err n m k)

theorem bracket (m k : ℕ) (hm : 2*(2*k+1)*m ≤ 2*n) :
    mainTerm n m k (-1) ≤ moment n m k ∧
    moment n m k ≤ mainTerm n m k 1 + ∑ d ∈ Icc 1 k, excess n m k d := by
  let P := (L n).powersetCard k
  let f (d : ℕ) := Real.exp (-((3/2:ℝ)*k-d)*t n m + err n m k)
  rw [total]
  constructor
  · unfold mainTerm
    rw [← card_powersetCard,← nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro S hs
    obtain ⟨h,rfl⟩ := mem_powersetCard.mp hs
    exact (estimates h m hm).1
  have pt (S) (hs : S ∈ P) : probS S m ≤
      f 0 + ∑ d ∈ Icc 1 k, if pairs S = d then f d else 0 := by
    obtain ⟨h,hk⟩ := mem_powersetCard.mp hs
    have h₂ : 2*pairs S ≤ S.card := by rw [pairs_card h]; exact card_le_card inter_subset_left
    have he : probS S m ≤ f (pairs S) := by
      subst k; exact (estimates h m hm).2
    apply he.trans
    by_cases hz : pairs S = 0
    · simp [hz]
    · rw [sum_ite_eq,ite_eq_left (mem_Icc.mpr (by omega : 1 ≤ pairs S ∧ pairs S ≤ k))]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  apply (sum_le_sum pt).trans
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul]
  apply add_le_add
  · simp [P,mainTerm,f,neg_mul]
  · apply sum_le_sum
    intro d _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact_mod_cast tuples n k d

variable {N M : ℕ → ℕ} [∀ a, NeZero (N a)] {c : ℝ}
    (hn : Tendsto N atTop atTop)
    (ht : Tendsto (fun a => t (N a) (M a) - (2/3)*Real.log (N a : ℝ)) atTop (𝓝 c))
include hn ht

omit [∀ a, NeZero (N a)] in
theorem errsum (k : ℕ) :
    Tendsto (fun a => ∑ d ∈ Icc 1 k, excess (N a) (M a) k d) atTop (𝓝 0) := by
  have lim (d : ℕ) (hd : d ∈ Icc 1 k) :
      Tendsto (fun a => excess (N a) (M a) k d) atTop (𝓝 0) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have h : (3/2:ℝ)*(↑(k-d):ℝ) < 3/2*k-d := by
      rw [Nat.cast_sub h₂]; linarith [show (1:ℝ) ≤ d by exact_mod_cast h₁]
    have e := (negligible_power hn ht k (k-d) h 1).const_mul ((2:ℝ)^(k-d)*2^k)
    rw [mul_zero] at e
    apply e.congr'
    filter_upwards with a
    unfold excess
    push_cast
    rw [one_mul,mul_pow]
    ring
  simpa using tendsto_finsetSum (Icc 1 k) lim

theorem convergence (k : ℕ) :
    Tendsto (fun a => moment (N a) (M a) k) atTop
      (𝓝 ((2 * Real.exp (-3*c/2))^k / k.factorial)) := by
  have hL : Tendsto (fun a => ((L (N a)).card:ℝ)/(N a:ℝ)) atTop (𝓝 2) := by
    have z := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop (DicLimit.nreal hn)
    have h := (tendsto_const_nhds (x:=(2:ℝ))).sub z
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with a
    have hp := NeZero.pos (N a)
    rw [card_L,Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have u := (DicLimit.moment hn ht hL k 1).add (errsum hn ht k)
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (DicLimit.moment hn ht hL k (-1)) u
  · exact (capacity hn ht (2*k)).mono fun _ h => (bracket _ _ h).1
  · exact (capacity hn ht (2*k)).mono fun _ h => (bracket _ _ h).2

theorem point (r : ℕ) :
    Tendsto (fun i => ((#{A ∈ sample (N i) (M i) | (omitted A).card = r}:ℝ) /
      (sample (N i) (M i)).card)) atTop (𝓝 (PoissonMoments.poisson (2*Real.exp (-3*c/2)) r)) := by
  let S i := sample (N i) (M i)
  let w := fun i (_ : Finset (QuaternionGroup (N i))) => 1 / ((S i).card:ℝ)
  let X := fun i (A : Finset (QuaternionGroup (N i))) => (omitted A).card
  let Y := fun i (_ : Finset (QuaternionGroup (N i))) => 0
  have h : ∀ i j : ℕ, Tendsto (fun z => PoissonMoments.moment S w X Y z i j) atTop
      (𝓝 (((2:ℝ)*Real.exp (-3*c/2))^i / i.factorial * ((0:ℝ)^j / j.factorial))) := by
    intro i j
    cases j with
    | succ j => simp [PoissonMoments.moment,Y]
    | zero =>
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
      apply (convergence hn ht i).congr'
      filter_upwards with z
      unfold moment PoissonMoments.moment
      rw [←sum_comm_div]
      apply sum_congr rfl
      intro A _
      simp [X,Y,w,S,div_eq_mul_inv,mul_comm]
  have e := PoissonMoments.result S w X Y (2*Real.exp (-3*c/2)) 0
    (fun z _ _ => by unfold w; positivity) h r 0
  rw [show PoissonMoments.poisson 0 0 = 1 by simp [PoissonMoments.poisson],mul_one] at e
  apply e.congr'
  filter_upwards with z
  simp only [PoissonMoments.mass,X,Y,and_true]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  unfold S
  ring
end DicMoments
end
namespace DicNoise
open Finset QuaternionGroup DicGraphs
variable {n : ℕ} [NeZero n]

def W (A : Finset (QuaternionGroup n)) := ((L n).filter fun i => a i ∉ products A).card
def U (A : Finset (QuaternionGroup n)) : ℕ := if a n ∉ quotients A then 1 else 0
def V (A : Finset (QuaternionGroup n)) : ℕ := if 1 ∉ products A then 1 else 0
def other (A : Finset (QuaternionGroup n)) :=
  (univ.filter fun g => g ≠ a n ∧ g ∉ quotients A).card +
  (univ.filter fun g => g ≠ 1 ∧ g ∉ (L n).image a ∧ g ∉ products A).card

def avg (n m : ℕ) [NeZero n] (f : Finset (QuaternionGroup n) → ℕ) : ℝ :=
  ((∑ A ∈ level n m, f A : ℕ) : ℝ) / (level n m).card

def noise (n m : ℕ) : ℝ :=
  8*n*Real.exp (-2*DicLimit.t n m + DicLimit.err n m 2) + ((2:ℝ)^m)⁻¹

def Claim : Prop := ∀ (n m : ℕ) [NeZero n], 0 < m → 6*m ≤ 4*n →
  avg n m U = q n m ∧
  avg n m V = (1 - (m:ℝ)/(2*n))*q n m ∧
  q n m ≤ Real.exp (-DicLimit.t n m + DicLimit.err n m 2) ∧
  avg n m other ≤ noise n m ∧
  ∀ j : ℤ, |mass n m negDelta j - mass n m (fun A => W A) j| ≤ noise n m + 2*q n m

end DicNoise

namespace DicMoments
open DicLimit DicNoise Finset Filter Topology
variable {N M : ℕ → ℕ} [∀ i, NeZero (N i)] {c : ℝ}
    (hn : Tendsto N atTop atTop)
    (ht : Tendsto (fun a => t (N a) (M a) - (2/3)*Real.log (N a : ℝ)) atTop (𝓝 c))
include hn ht

theorem growth : Tendsto M atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [(ttop hn ht).eventually (eventually_ge_atTop ((r:ℝ)^2+1))] with a h
  by_contra! hh
  unfold t at h
  have np : 1 ≤ (N a:ℝ) := by exact_mod_cast (NeZero.pos (N a))
  have hp : 0 ≤ (M a:ℝ) := by positivity
  rw [le_div_iff₀ (by linarith : 0 < 8*(N a:ℝ))] at h
  have hs : (M a:ℝ)^2 ≤ (r:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hh.le 2
  nlinarith [mul_le_mul_of_nonneg_left np (sq_nonneg (r:ℝ))]

theorem poisson (hN : DicNoise.Claim) (j : ℤ) :
    Tendsto (fun i => mass (N i) (M i) negDelta j) atTop
      (𝓝 (if j < 0 then 0 else PoissonMoments.poisson (2*Real.exp (-3*c/2)) j.toNat)) := by
  have hp : Tendsto (fun i => mass (N i) (M i) (fun A => W A) j) atTop
      (𝓝 (if j < 0 then 0 else PoissonMoments.poisson (2*Real.exp (-3*c/2)) j.toNat)) := by
    split
    · rename_i h
      have e (n m : ℕ) [NeZero n] : mass n m (fun A => W A) j = 0 := by
        have h' (A : Finset (QuaternionGroup n)) : (W A:ℤ) ≠ j := by omega
        simp [mass,h']
      simp [e]
    · rename_i h
      have e (n : ℕ) [NeZero n] (A : Finset (QuaternionGroup n)) :
          (W A:ℤ) = j ↔ (omitted A).card = j.toNat := by
        change (W A:ℤ) = j ↔ W A = j.toNat
        omega
      simp only [mass,e]
      exact point hn ht j.toNat
  have hi := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp (growth hn ht)
  have hw : Tendsto (fun i => noise (N i) (M i)) atTop (𝓝 0) := by
    have z := ((DicLimit.negligible hn ht 2).const_mul 8).add hi.inv_tendsto_atTop
    simpa only [noise,Pi.inv_apply,Function.comp_def,←mul_assoc,mul_zero,add_zero] using z
  have hb : Tendsto (fun i => Real.exp (-t (N i) (M i)+err (N i) (M i) 2)) atTop (𝓝 0) :=
    by simpa using negligible_power hn ht 2 0 (b:=1) (by norm_num) 1
  have z := hw.add (hb.const_mul 2)
  rw [mul_zero,add_zero] at z
  have l := hp.sub z
  have u := hp.add z
  rw [sub_zero] at l
  rw [add_zero] at u
  have he : ∀ᶠ i in atTop, |mass (N i) (M i) negDelta j - mass (N i) (M i) (fun A => W A) j| ≤
      noise (N i) (M i) + 2*Real.exp (-t (N i) (M i)+err (N i) (M i) 2) := by
    filter_upwards [capacity hn ht 2,(growth hn ht).eventually (eventually_ge_atTop 1)] with i h g
    obtain ⟨_,_,hq,_,hp⟩ := hN (N i) (M i) g (by omega)
    exact (hp j).trans (by gcongr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [he] with i h
    linarith [(abs_le.mp h).1]
  · filter_upwards [he] with i h
    linarith [(abs_le.mp h).2]
end DicMoments

namespace DicSign
open Finset DicGraphs DicNoise DicMoments
open DicLimit (t err)
variable {n : ℕ} [NeZero n] {m : ℕ}

theorem linearize (x : ℤ) (u v w o : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    (hx : o = 0 → x = (w:ℤ) + v - u) :
    |value x - ((u:ℝ) - v - w)| ≤ 2*(o + ((w*(u+v):ℕ):ℝ) + 2*(w.choose 2:ℝ)) := by
  have lo : (-1:ℝ) ≤ value x := by unfold value; split_ifs <;> norm_num
  have hi : value x ≤ 1 := by unfold value; split_ifs <;> norm_num
  have a : (u:ℝ) ≤ 1 := by exact_mod_cast hu
  have b : (v:ℝ) ≤ 1 := by exact_mod_cast hv
  have r : (0:ℝ) ≤ u := by positivity
  have s : (0:ℝ) ≤ v := by positivity
  have h₀ : 0 ≤ (o:ℝ) := by positivity
  have t : 0 ≤ (w:ℝ) := by positivity
  push_cast
  by_cases hw : 2 ≤ w
  · rw [Nat.cast_choose_two]
    have hc : 2 ≤ (w:ℝ) := by exact_mod_cast hw
    have e := mul_nonneg t (add_nonneg r s)
    rw [abs_le]
    constructor <;> nlinarith
  by_cases ho : o = 0
  · have h := hx ho
    subst x o
    interval_cases w <;> interval_cases u <;> interval_cases v <;> norm_num [value,Nat.choose]
  have hp : 1 ≤ (o:ℝ) := by exact_mod_cast (show 1 ≤ o by omega)
  have hw' : w ≤ 1 := by omega
  interval_cases w <;> interval_cases u <;> interval_cases v <;>
    norm_num [Nat.choose,abs_le] <;> constructor <;> linarith

theorem combined (hclean : ∀ A : Finset (QuaternionGroup n), other A = 0 →
      negDelta A = (W A : ℤ) + V A - U A) (m : ℕ) :
    |meanSign n m - (avg n m U - avg n m V - avg n m W)| ≤
      2*(avg n m other + avg n m (fun A => W A * (U A + V A)) + 2*moment n m 2) := by
  have hs := sum_le_sum (s:=level n m) (fun A _ =>
    linearize (negDelta A) (U A) (V A) (W A) (other A) (by unfold U; split <;> decide)
      (by unfold V; split <;> decide) (hclean A))
  have ht := (abs_sum_le_sum_abs _ _).trans hs
  simp only [sum_sub_distrib,←mul_sum,sum_add_distrib] at ht
  unfold meanSign avg moment sample omitted W level
  push_cast
  rw [←sub_div,←sub_div,←sub_div,abs_div,←mul_div_assoc,
    ←add_div,←add_div,←mul_div_assoc]
  simp only [Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [W,level,Nat.cast_mul,Nat.cast_add] using ht

omit [NeZero n] in
theorem err_mono {k : ℕ} (hk : k ≤ 3) : err n m k ≤ err n m 3 := by
  unfold err
  gcongr

theorem first (hm : 5*m ≤ n) :
    |avg n m W - (2*(n:ℝ)-2)*Real.exp (-(3/2:ℝ)*t n m)| ≤
      2*(n:ℝ)*Real.exp (-(3/2:ℝ)*t n m)*(Real.exp (err n m 3)-1) := by
  let T := -(3/2:ℝ)*t n m
  let E := err n m 3
  have h : avg n m W = moment n m 1 := by
    simp [avg,W,moment,sample,level,omitted]
  have hv : (↑(L n).card : ℝ) = 2*n-2 := by
    rw [card_L,Nat.cast_sub (by have := NeZero.pos n; omega)]
    push_cast; rfl
  have ha : moment n m 1 ≤ (2*(n:ℝ)-2)*Real.exp (T+E) := by
    rw [DicMoments.total]
    have hb : (2*(n:ℝ)-2)*Real.exp (T+E) =
        ∑ _S ∈ (L n).powersetCard 1, Real.exp (T+E) := by simp [hv]
    rw [hb]
    apply sum_le_sum
    intro S hs
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
    have hp : pairs S = 0 := by have := pairs_le hs; omega
    apply (estimates hs m (by rw [hk]; omega)).2.trans
    dsimp only [T,E]
    rw [hk,hp]
    simpa using Real.exp_le_exp.mpr (add_le_add_right (err_mono (n:=n) (m:=m) (by decide : 1 ≤ 3))
      (-(3/2:ℝ)*t n m))
  have hl : (2*(n:ℝ)-2)*Real.exp (T-E) ≤ moment n m 1 := by
    apply le_trans _ (bracket m 1 (by omega : 2*(2*1+1)*m ≤ 2*n)).1
    unfold mainTerm
    rw [Nat.choose_one_right,hv]
    apply mul_le_mul_of_nonneg_left _ (by rw [←hv]; positivity)
    apply Real.exp_le_exp.mpr
    unfold T E
    linarith [err_mono (n:=n) (m:=m) (by decide : 1 ≤ 3)]
  have e : 1 ≤ Real.exp E := Real.one_le_exp_iff.mpr (by unfold E err; positivity)
  have inv : 2 ≤ Real.exp E + Real.exp (-E) := by
    linarith [Real.add_one_le_exp E,Real.add_one_le_exp (-E)]
  rw [h,abs_le]
  rw [Real.exp_add] at ha
  rw [sub_eq_add_neg T E,Real.exp_add] at hl
  have hh := mul_le_mul_of_nonneg_left inv (show 0 ≤ (2*(n:ℝ)-2)*Real.exp T by rw [←hv]; positivity)
  have hpos := mul_nonneg (Real.exp_pos T).le (sub_nonneg.mpr e)
  change -(2*(n:ℝ)*Real.exp T*(Real.exp E-1)) ≤ _ ∧ _ ≤ 2*(n:ℝ)*Real.exp T*(Real.exp E-1)
  dsimp only [T,E] at *
  constructor <;> linarith only [hh,hpos,ha,hl]

theorem second (hm : 5*m ≤ n) :
    moment n m 2 ≤ 4*(n:ℝ)^2*Real.exp (-3*t n m + err n m 3) +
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
    have h := (Nat.choose_le_pow (2*n-2) 2).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    rw [mul_pow] at h
    exact_mod_cast h
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h := tuples n 2 1
    norm_num at h
    exact_mod_cast (show (P.filter fun S => pairs S = 1).card ≤ 8*n by unfold P; omega)
end DicSign
namespace DicNoise.Aux
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
def misses (op : α → α → α) (g : α) (m : ℕ) :=
  ((univ : Finset α).powersetCard m).filter fun A => g ∉ image₂ op A A

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def op (d : Bool) (x y : G) := x * (if d then y⁻¹ else y)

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

private theorem z_ne : (a n : QuaternionGroup n) ≠ 1 := by
  rw [one_def,ne_eq,a.injEq]
  exact half_ne

theorem level_size (n m : ℕ) [NeZero n] : (level n m).card = (4*n).choose m := by
  rw [level,card_powersetCard,card_univ,QuaternionGroup.card]

def p (d : Bool) (g : QuaternionGroup n) (m : ℕ) : ℝ :=
  ((Aux.misses (Aux.op d) g m).card : ℝ) / (level n m).card

theorem u_p (n m : ℕ) [NeZero n] : avg n m U = p true (a n : QuaternionGroup n) m := by
  simp only [avg,U,←sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

theorem exact_u (n m : ℕ) [NeZero n] : avg n m U = q n m := by
  let z : QuaternionGroup n := a n
  have hz : z*z=1 := (root_one z).mpr (.inr rfl)
  have hf : Function.Involutive (Aux.partner true z) := fun x => by
    change z*(z*x)=x
    rw [←mul_assoc,hz,one_mul]
  have hN : (Aux.moved (Aux.partner true z)).card = 2*(2*n) := by
    have he : Aux.moved (Aux.partner true z) = univ := by
      ext x
      simp [Aux.moved,Aux.partner,z,z_ne]
    rw [he,card_univ,QuaternionGroup.card]
    omega
  rw [u_p,p,Aux.valid_eq,Aux.count hf hN,level_size,q]

theorem exact_v (n m : ℕ) [NeZero n] (hm : m ≤ 2*n) :
    avg n m V = (1 - (m:ℝ)/(2*n))*q n m := by
  let f := Aux.partner false (1 : QuaternionGroup n)
  have hf : Function.Involutive f := by intro x; simp [f,Aux.partner]
  have hN : (Aux.moved f).card = 2*(2*n-1) := by
    have he : Aux.moved f = univ \ {1,a n} := by
      ext x
      simp [Aux.moved,f,Aux.partner,inv_eq_iff_mul_eq_one,root_one]
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ,QuaternionGroup.card,
      card_pair (Ne.symm z_ne)]
    omega
  have he : avg n m V = p false (1 : QuaternionGroup n) m := by
    simp only [avg,V,←sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [he,p,Aux.valid_eq,Aux.count hf hN,level_size,q]
  have hx := Nat.choose_mul_succ_eq (2*n-1) m
  rw [Nat.sub_add_cancel (by have := NeZero.pos n; omega)] at hx
  have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) hx
  push_cast [Nat.cast_sub hm] at hr ⊢
  rw [←mul_div_assoc]
  congr 1
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp
  linear_combination hr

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

theorem q_upper (n m : ℕ) [NeZero n] (hm0 : 0 < m) (hm : 6*m ≤ 4*n) :
    q n m ≤ Real.exp (-DicLimit.t n m + DicLimit.err n m 2) := by
  rw [←exact_u,u_p]
  suffices h : 1*(4*n) ≤ GraphDegrees.total (Aux.adj true (a n : QuaternionGroup n))+4 by
    simpa using upper true (a n : QuaternionGroup n) hm hm0 1 h
  have h : ∑ _x : QuaternionGroup n, 1 ≤ GraphDegrees.total
      (Aux.adj true (a n : QuaternionGroup n)) := by
    exact sum_le_sum fun x _ => (degree true (a n) x (by simp [Aux.partner,z_ne])).1
  simp [QuaternionGroup.card] at h
  omega

private theorem diff_degree (g : QuaternionGroup n) (h : g ≠ 1) (hz : g ≠ a n) :
    2*(4*n) ≤ GraphDegrees.total (Aux.adj true g)+4 := by
  have he : g ≠ g⁻¹ := fun e => by
    have t : g*g = 1 := by exact inv_eq_iff_mul_eq_one.mp e.symm
    exact ((root_one g).mp t).elim h hz
  have hd (x : QuaternionGroup n) : (Aux.adj true g x).card = 2 :=
    (degree true g x (by simp [Aux.partner,h])).2 (by simp [Aux.partner,Aux.back,he])
  simp [GraphDegrees.total,hd,QuaternionGroup.card]
  omega

private theorem central (i : Z n) :
    (univ.filter fun x : QuaternionGroup n => x * xa i = xa i * x).card ≤ 4 := by
  let C : Finset (QuaternionGroup n) := {a 0,a n,xa i,xa (i+(n:Z n))}
  have hc : C.card ≤ 4 := by
    unfold C
    exact (card_insert_le ..).trans (Nat.succ_le_succ card_le_three)
  apply le_trans (card_le_card ?_) hc
  intro x hx
  have he := (mem_filter.mp hx).2
  cases x with
  | a j =>
    rw [a_mul_xa,xa_mul_a,xa.injEq,sub_eq_add_neg] at he
    have hj := (double_zero j).mp ((eq_neg_iff_add_eq_zero).mp (add_left_cancel he).symm)
    rcases hj with rfl|rfl <;> simp [C]
  | xa j =>
    rw [xa_mul_xa,xa_mul_xa,a.injEq] at he
    have hj : (j-i)+(j-i) = 0 := by
      calc
        _ = ((n : Z n)+j-i) - (n+i-j) := by abel
        _ = 0 := sub_eq_zero.mpr he.symm
    rcases (double_zero _).mp hj with h|h
    · rw [sub_eq_zero.mp h]; simp [C]
    · rw [sub_eq_iff_eq_add.mp h,add_comm]; simp [C]

private theorem prod_degree (i : Z n) :
    2*(4*n) ≤ GraphDegrees.total (Aux.adj false (xa i))+4 := by
  have hd (x : QuaternionGroup n) :
      2 ≤ (Aux.adj false (xa i) x).card + (if x*xa i = xa i*x then 1 else 0) := by
    have hn : Aux.partner false (xa i) x ≠ x := by
      change xa i * x⁻¹ ≠ x
      rw [ne_eq,mul_inv_eq_iff_eq_mul]
      cases x with
      | a j => simp
      | xa j => rw [←sq,xa_sq]; simp
    obtain ⟨ha,hb⟩ := degree _ _ _ hn
    split
    · omega
    · rename_i h
      rw [hb (by
        change xa i * x⁻¹ ≠ x⁻¹ * xa i
        rw [ne_eq,mul_inv_eq_iff_eq_mul,mul_assoc,eq_inv_mul_iff_mul_eq]
        exact h)]
  have h := sum_le_sum (s := univ) (fun x _ => hd x)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const] at h
  simp only [card_univ,QuaternionGroup.card,smul_eq_mul,mul_one] at h
  unfold GraphDegrees.total
  have hc := central i
  omega

theorem q_lower (n m : ℕ) [NeZero n] (hm : 8*m ≤ 4*n) :
    Real.exp (-DicLimit.t n m - DicLimit.err n m 3) ≤ q n m := by
  let z : QuaternionGroup n := a n
  have he : z⁻¹=z := inv_eq_iff_mul_eq_one.mpr ((root_one z).mpr (.inr rfl))
  have hn (x : QuaternionGroup n) : z*x ≠ x := by simp [z,z_ne]
  have ht : GraphDegrees.total (Aux.adj true z) = 4*n := by
    have hx (x : QuaternionGroup n) : (Aux.adj true z x).card = 1 := by
      simp [Aux.adj,Aux.partner,Aux.back,he,Ne.symm (hn x)]
    simp [GraphDegrees.total,hx,QuaternionGroup.card]
  have hv : GraphDegrees.valid (Aux.adj true z) m ⊆ Aux.misses (Aux.op true) z m := by
    intro A hA
    obtain ⟨hA,hb⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hA,fun h => ?_⟩
    obtain ⟨y,hy,x,hx,hxy⟩ := mem_image₂.mp h
    apply hb x hx y hy
    rw [(Aux.solve true z y x).mp hxy]
    exact mem_erase.mpr ⟨hn x,mem_insert_self ..⟩
  have hB := (GraphDegrees.bounds (Aux.bounded true z) m
    (by rw [QuaternionGroup.card]; omega)).1
  rw [←exact_u,u_p]
  refine le_trans (le_trans (Real.exp_le_exp.mpr ?_) hB) ?_
  · unfold GraphDegrees.lead GraphDegrees.err DicLimit.t DicLimit.err
    rw [ht,QuaternionGroup.card]
    push_cast
    have h : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    field_simp
    nlinarith [show (0:ℝ) ≤ (m:ℝ)^3 by positivity, show (0:ℝ) ≤ (m:ℝ)*n by positivity]
  · unfold GraphDegrees.prob p
    rw [level_size,QuaternionGroup.card]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hv)) (by positivity)

private theorem central_bound (n m : ℕ) [NeZero n] (hm : m ≤ 4*n) :
    p false (a n : QuaternionGroup n) m ≤ ((2:ℝ)^m)⁻¹ := by
  let z : QuaternionGroup n := a n
  have hs : Aux.misses (Aux.op false) z m ⊆
      ((univ : Finset (Z n)).image a).powersetCard m := by
    intro A hA
    obtain ⟨ha,hb⟩ := mem_filter.mp hA
    refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp ha).2⟩
    intro x hx
    cases x with
    | a j => exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    | xa j =>
      apply (hb ?_).elim
      refine mem_image₂.mpr ⟨_,hx,_,hx,?_⟩
      change xa j * xa j = a n
      rw [←sq,xa_sq]
  have hu : 2^m * (2*n).choose m ≤ (4*n).choose m := by
    have h : (∑ A ∈ level n m, U A) ≤ (level n m).card := by
      exact (sum_le_sum (s := level n m) (f := U) (g := fun _ => 1)
        (by intro A _; unfold U; split <;> omega)).trans (by simp)
    have he := exact_u n m
    rw [avg,q,level_size] at he
    rw [level_size] at h
    have hpos : (0:ℝ) < (4*n).choose m := by exact_mod_cast Nat.choose_pos hm
    have he' := (div_left_inj₀ hpos.ne').mp he
    apply Nat.cast_injective (R := ℝ) at he'
    exact he'.symm.le.trans h
  have hc := card_le_card hs
  rw [card_powersetCard,card_image_of_injective _ (fun _ _ he => a.inj he),card_univ,
    ZMod.card] at hc
  unfold p
  rw [level_size,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hm),inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left (2^m) hc).trans hu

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

theorem other_bound (n m : ℕ) [NeZero n] (hm0 : 0 < m) (hm : 6*m ≤ 4*n) :
    avg n m other ≤ noise n m := by
  let z : QuaternionGroup n := a n
  let E := Real.exp (-2*DicLimit.t n m + DicLimit.err n m 2)
  let S := univ.filter fun g : QuaternionGroup n => g ≠ z
  let T := univ.filter fun g : QuaternionGroup n => g ≠ 1 ∧ g ∉ (L n).image a
  have he : avg n m other = (∑ g ∈ S, p true g m) + ∑ g ∈ T, p false g m := by
    rw [←miss_sum,←miss_sum]
    simp only [avg,other,S,T,filter_filter,and_assoc,sum_add_distrib,Nat.cast_add,add_div]
    rfl
  have hs : (∑ g ∈ S, p true g m) ≤ ∑ _g : QuaternionGroup n, E := by
    apply le_trans (b := ∑ _g ∈ S, E)
    · apply sum_le_sum
      intro g hg
      by_cases h : g=1
      · rw [h,identity_zero n m hm0]
        exact (Real.exp_pos _).le
      simpa [E] using upper true g hm hm0 2 (diff_degree g h (mem_filter.mp hg).2)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  have ht : (∑ g ∈ T, p false g m) ≤
      ∑ g : QuaternionGroup n, (E + if g = z then ((2:ℝ)^m)⁻¹ else 0) := by
    apply le_trans (b := ∑ g ∈ T, (E + if g = z then ((2:ℝ)^m)⁻¹ else 0))
    · apply sum_le_sum
      intro g hg
      by_cases h : g=z
      · rw [ite_eq_left h,h]
        exact (central_bound n m (by omega)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [ite_eq_right h,add_zero]
      obtain ⟨ha,hb⟩ := (mem_filter.mp hg).2
      cases g with
      | xa i => simpa [E] using upper false (xa i) hm hm0 2 (prod_degree i)
      | a i =>
        apply (hb ?_).elim
        exact mem_image.mpr ⟨i,by
          simp only [L,mem_erase,mem_univ,and_true]
          exact ⟨fun e => h (by rw [e]),fun e => ha (by rw [e,one_def])⟩,rfl⟩
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro g _ _
    exact add_nonneg (Real.exp_pos _).le (by split <;> positivity)
  rw [he]
  apply le_trans (add_le_add hs ht)
  rw [sum_add_distrib]
  simp [QuaternionGroup.card,noise,E]
  linarith

theorem clean (A : Finset (QuaternionGroup n)) (h : other A = 0) :
    negDelta A = (W A : ℤ) + V A - U A := by
  simp only [other,Nat.add_eq_zero_iff,card_eq_zero] at h
  have hq (g) (hg : g ∉ quotients A) : g = a n := by
    by_contra hn
    have hh : g ∈ univ.filter (fun g => g ≠ a n ∧ g ∉ quotients A) := mem_filter.mpr
      ⟨mem_univ g,hn,hg⟩
    rw [h.1] at hh
    exact notMem_empty _ hh
  have hp (g) (hg : g ∉ products A) : g = 1 ∨ g ∈ (L n).image a := by
    by_contra! hn
    have hh : g ∈ univ.filter (fun g => g ≠ 1 ∧ g ∉ (L n).image a ∧ g ∉ products A) := mem_filter.mpr
      ⟨mem_univ g,hn.1,hn.2,hg⟩
    rw [h.2] at hh
    exact notMem_empty _ hh
  have qc : (univ \ quotients A).card = U A := by
    have he : univ \ quotients A = ({a n} : Finset (QuaternionGroup n)).filter
        (fun g => g ∉ quotients A) := by
      ext g
      simp only [mem_sdiff,mem_univ,true_and,mem_filter,mem_singleton]
      exact ⟨fun hg => ⟨hq g hg,hg⟩,And.right⟩
    rw [he]
    simp [U,filter_singleton]
    split <;> simp
  have pc : (univ \ products A).card = W A + V A := by
    let B := (L n).filter fun i => a i ∉ products A
    let C := ({1} : Finset (QuaternionGroup n)).filter fun g => g ∉ products A
    have he : univ \ products A = B.image a ∪ C := by
      ext g
      simp only [mem_sdiff,mem_univ,true_and,B,C,mem_union,mem_filter,mem_image,mem_singleton]
      constructor
      · intro hg
        rcases hp g hg with h1 | hi
        · exact .inr ⟨h1,hg⟩
        obtain ⟨i,hL,rfl⟩ := mem_image.mp hi
        exact .inl ⟨i,⟨hL,hg⟩,rfl⟩
      · rintro (⟨i,⟨_,hi⟩,rfl⟩|⟨_,hi⟩) <;> exact hi
    have hd : Disjoint (B.image a) C := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      have he := mem_singleton.mp (mem_filter.mp hg').1
      rw [one_def,a.injEq] at he
      exact (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hi).1)).1 he
    rw [he,card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ e => a.inj e)]
    simp [B,C,W,V,filter_singleton]
    split <;> simp
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at qc pc
  have hq' := card_le_univ (quotients A)
  have hp' := card_le_univ (products A)
  unfold negDelta
  omega

private theorem point (A : Finset (QuaternionGroup n)) (j : ℤ) :
    |(if negDelta A = j then (1:ℝ) else 0) - (if (W A:ℤ) = j then 1 else 0)| ≤
      (other A:ℝ) + U A + V A := by
  by_cases h : other A + U A + V A = 0
  · have he := clean A (by omega)
    rw [show negDelta A = (W A:ℤ) by omega,sub_self,abs_zero]
    positivity
  have h1 : (1:ℝ) ≤ (other A:ℝ) + U A + V A := by
    exact_mod_cast (show 1 ≤ other A + U A + V A by omega)
  apply le_trans _ h1
  split <;> split <;> norm_num

theorem comparison (n m : ℕ) [NeZero n] (j : ℤ) :
    |mass n m negDelta j - mass n m (fun A => W A) j| ≤
      avg n m other + avg n m U + avg n m V := by
  unfold mass avg
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (level n m).card),←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ←sum_sub_distrib,←sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => point A j)

theorem result : Claim := by
  intro n m hn hm0 hm
  have h1 := exact_u n m
  have h2 := exact_v n m (by omega)
  have h3 := other_bound n m hm0 hm
  refine ⟨h1,h2,q_upper n m hm0 hm,h3,fun j => (comparison n m j).trans ?_⟩
  rw [h1,h2]
  have he : 0 ≤ (m:ℝ)/(2*n) * q n m := by unfold q; positivity
  linarith

end DicNoise

namespace DicCross
open Finset GraphDegrees QuaternionGroup DicGraphs DicNoise
variable {n : ℕ} [NeZero n]

def both (n m : ℕ) [NeZero n] (i : Z n) (d : Bool) : ℝ :=
  (((level n m).filter fun A => a i ∉ products A ∧
    (if d then a n ∉ quotients A else 1 ∉ products A)).card : ℝ) / (level n m).card

private def mate (d : Bool) (x : QuaternionGroup n) := if d then a n * x else x⁻¹

private def graph (i : Z n) (d : Bool) (x : QuaternionGroup n) :=
  (insert (mate d x) (B {i} x)).erase x

omit [NeZero n] in
private lemma twice : (n : Z n) + n = 0 := by rw [←two_mul]; norm_cast; simp

private lemma half : (n : Z n) ≠ 0 := by
  have hn := NeZero.pos n
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at e; omega

omit [NeZero n] in
private lemma invol (d : Bool) (x : QuaternionGroup n) : mate d (mate d x) = x := by
  cases d with
  | false => simp [mate]
  | true => simp only [mate,ite_true,←mul_assoc,a_mul_a,twice,a_zero,one_mul]

private lemma regular (i : Z n) (d : Bool) (hi : i ∈ L n) :
    Bounded (graph i d) 3 := by
  have hb := DicGraphs.bounded (singleton_subset_iff.mpr hi)
  refine ⟨fun x => notMem_erase _ _,?_,?_⟩
  · intro x y
    have e : y = mate d x ↔ x = mate d y := by
      constructor <;> rintro rfl <;> rw [invol]
    simp only [graph,mem_erase,mem_insert,e,hb.2.1 x y,ne_comm (a:=y) (b:=x)]
  · intro x
    have hx := hb.2.2 x
    rw [card_singleton] at hx
    refine le_trans card_erase_le ?_
    exact le_trans (card_insert_le _ _) (by omega)

private lemma fresh (i : Z n) (d : Bool) (hi : i ∈ L n) (x : QuaternionGroup n)
    (hx : x ∉ F {if d then i-n else 0}) : mate d x ≠ x ∧ mate d x ∉ B {i} x := by
  have h0 : i ≠ 0 := (mem_erase.mp (mem_erase.mp hi).2).1
  have h1 : a i ≠ (1:QuaternionGroup n) := by rw [one_def]; exact fun e => h0 (a.inj e)
  cases d with
  | false =>
    simp only [mate,B,mem_filter,mem_univ,ite_false,Bool.false_eq_true,
      inv_mul_cancel,mul_inv_cancel,image_singleton,mem_singleton,Ne.symm h1,or_self,
      and_false,not_false_eq_true,and_true]
    intro he
    have hh : x*x=1 := by simpa only [he] using inv_mul_cancel x
    cases x with
    | a j =>
      rw [a_mul_a,one_def,a.injEq] at hh
      exact hx (by simp [F,hh])
    | xa j =>
      rw [xa_mul_xa,one_def,a.injEq,add_sub_cancel_right] at hh
      exact half hh
  | true =>
    simp only [mate,ite_true] at *
    refine ⟨fun e => half (a.inj ((mul_right_cancel (e.trans (one_mul x).symm)) :
      a n = (1:QuaternionGroup n))),?_⟩
    simp only [B,mem_filter,image_singleton,mem_singleton,mem_univ,true_and]
    rintro ⟨_,h⟩
    cases x with
    | a j =>
      simp only [a_mul_a,a.injEq] at h
      have e : j+j = i-n := by
        rcases h with rfl|rfl <;> abel
      exact hx (by simp [F,e])
    | xa j =>
      simp only [a_mul_xa,xa_mul_xa,a.injEq] at h
      apply h0
      rcases h with rfl|rfl
      · abel
      · rw [show (n:Z n)+j-(j-n) = (n:Z n)+n by abel,twice]

private lemma many (i : Z n) (d : Bool) (hi : i ∈ L n) :
    10*n ≤ total (graph i d) + 4 := by
  let T := F {if d then i-n else 0}
  have hs := singleton_subset_iff.mpr hi
  have hb := DicGraphs.bounded hs
  have he (x : QuaternionGroup n) :
      #(B {i} x) + 1 ≤ #(graph i d x) + if x ∈ T then 1 else 0 := by
    split
    next =>
      apply Nat.add_le_add_right
      apply card_le_card
      intro y hy
      exact mem_erase.mpr ⟨fun h => hb.1 x (h ▸ hy),mem_insert_of_mem hy⟩
    next hx =>
      obtain ⟨hne,hmem⟩ := fresh i d hi x hx
      rw [graph,erase_eq_of_notMem (by simp [Ne.symm hne,hb.1 x]),card_insert_of_notMem hmem,add_zero]
  have hh := sum_le_sum (s:=univ) (fun x _ => he x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,QuaternionGroup.card,
      smul_eq_mul,mul_one,←card_filter,filter_mem_eq_inter,univ_inter] at hh
  change total (B {i}) + 4*n ≤ total (graph i d) + T.card at hh
  have hT : T.card ≤ 2 := by
    rw [show T = _ from rfl,forbidden_card]
    exact le_trans (Nat.mul_le_mul_left _ (card_filter_le _ _)) (by simp)
  have hp := pairs_card hs
  have hl := card_le_card (inter_subset_left (s₁:=({i} : Finset (Z n))) (s₂:=({i} : Finset (Z n)).image Neg.neg))
  rw [card_singleton] at hl
  have hz : pairs {i} = 0 := by omega
  have ht := total_eq hs
  have hf := (DicGraphs.result _ hs 0).2.2.2.1
  rw [hz,card_singleton,mul_zero,zero_mul] at ht
  rw [card_singleton] at hf
  omega

private lemma sub (n m : ℕ) [NeZero n] (i : Z n) (d : Bool) :
    both n m i d ≤ prob (graph i d) m := by
  unfold both prob level
  rw [card_powersetCard,card_univ]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro A ha
  obtain ⟨hle,hA,hd⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hle,?_⟩
  intro x hx y hy hyx
  rcases mem_insert.mp (mem_erase.mp hyx).2 with rfl|hb
  · cases d with
    | false =>
      apply hd
      exact mem_image₂.mpr ⟨x,hx,_,hy,mul_inv_cancel x⟩
    | true =>
      apply hd
      exact mem_image₂.mpr ⟨_,hy,x,hx,mul_inv_cancel_right _ _⟩
  · simp only [B,mem_filter,image_singleton,mem_singleton] at hb
    rcases hb.2.2 with e|e
    · exact hA (mem_image₂.mpr ⟨x,hx,y,hy,e⟩)
    · exact hA (mem_image₂.mpr ⟨y,hy,x,hx,e⟩)

private lemma analytic (T m : ℕ) (hT : 10*n ≤ T + 4) (hm : 8*m ≤ 4*n) :
    -(T:ℝ)*m*(m-1)/(2*((4*n:ℕ):ℝ)^2) + GraphDegrees.err (4*n) 3 m ≤
      -(5/2:ℝ)*DicLimit.t n m + DicLimit.err n m 3 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht : 10*(n:ℝ) ≤ (T:ℝ)+4 := by exact_mod_cast hT
  have hs : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hp : 0 ≤ (m:ℝ)*(m-1) := by
    cases m with
    | zero => simp
    | succ m => push_cast; rw [add_sub_cancel_right]; positivity
  unfold GraphDegrees.err DicLimit.t DicLimit.err
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht hp,
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m),
    show (0:ℝ) ≤ (m:ℝ)*n by positivity, Nat.cast_nonneg (α:=ℝ) m,
    show (0:ℝ) ≤ (m:ℝ)^3 by positivity]

theorem both_le (n m : ℕ) [NeZero n] (i : Z n) (d : Bool)
    (hi : i ∈ L n) (hm : 8*m ≤ 4*n) :
    both n m i d ≤ Real.exp (-(5/2:ℝ)*DicLimit.t n m + DicLimit.err n m 3) := by
  have hn := NeZero.pos n
  have hu := (GraphDegrees.result _ _ m (regular i d hi)
    (by rw [QuaternionGroup.card];omega) (by rw [QuaternionGroup.card];omega)).2.1
  refine (sub n m i d).trans (hu.trans (Real.exp_le_exp.mpr ?_))
  rw [lead,QuaternionGroup.card]
  exact analytic _ m (many i d hi) hm

private lemma joint (n m : ℕ) [NeZero n] (d : Bool) :
    avg n m (fun A => W A * (if d then U A else V A)) =
      ∑ i ∈ L n, both n m i d := by
  unfold avg both
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,←Nat.cast_sum]
  congr 2
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [W,card_filter,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : a i ∈ products A <;> cases d <;> simp [U,V,h]

theorem cross (n m : ℕ) [NeZero n] (hm : 8*m ≤ 4*n) :
    avg n m (fun A => W A * (U A + V A)) ≤
      4*(n:ℝ)*Real.exp (-(5/2:ℝ)*DicLimit.t n m + DicLimit.err n m 3) := by
  have h (d : Bool) : avg n m (fun A => W A * (if d then U A else V A)) ≤
      2*(n:ℝ)*Real.exp (-(5/2:ℝ)*DicLimit.t n m + DicLimit.err n m 3) := by
    rw [joint]
    refine (sum_le_sum fun i hi => both_le n m i d hi hm).trans ?_
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hb : #(L n) ≤ 2*n := by
      rw [←ZMod.card (2*n)]
      exact card_le_univ _
    exact_mod_cast hb
  have e := add_le_add (h true) (h false)
  simp only [avg,ite_true,Bool.false_eq_true,ite_false,←add_div,←Nat.cast_add,←sum_add_distrib,
    ←mul_add] at e
  unfold avg
  refine e.trans ?_
  exact le_of_eq (by ring)

end DicCross

namespace DicSign
open DicLimit DicNoise Filter Topology Real
variable {n m : ℕ} [NeZero n]

theorem finite (hp : 0 < m) (hm : 5*m ≤ n) :
    |meanSign n m - (m:ℝ)/(2*n)*q n m + (2*(n:ℝ)-2)*exp (-(3/2)*t n m)| ≤
      2*(n:ℝ)*exp (-(3/2)*t n m)*(exp (err n m 3)-1) +
      100*((n:ℝ)^2*exp (-3*t n m+err n m 3) +
        (n:ℝ)*exp (-2*t n m+err n m 3) + ((2:ℝ)^m)⁻¹) := by
  obtain ⟨hu,hv,_,ho,_⟩ := DicNoise.result n m hp (by omega)
  have h := combined (n:=n) clean m
  rw [hu,hv] at h
  have hc := DicCross.cross n m (by omega)
  have h₁ := abs_le.mp (first hm)
  have h₂ := second hm
  have ht : 0 ≤ t n m := by
    unfold t
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by exact sub_nonneg.mpr (by exact_mod_cast hp))) (by positivity)
  have b : avg n m other ≤ 8*n*exp (-2*t n m + err n m 3) + ((2:ℝ)^m)⁻¹ := by
    apply ho.trans
    unfold noise
    gcongr
    exact err_mono (by decide)
  have d : avg n m (fun A => W A * (U A + V A)) ≤ 4*(n:ℝ)*exp (-2*t n m + err n m 3) := by
    apply hc.trans
    gcongr
    linarith
  have hz : 0 ≤ (n:ℝ)^2*exp (-3*t n m+err n m 3) := by positivity
  have hy : 0 ≤ (n:ℝ)*exp (-2*t n m+err n m 3) := by positivity
  have hx : 0 ≤ ((2:ℝ)^m)⁻¹ := by positivity
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,h₁.1,h₁.2,h₂,b,d,hz,hy,hx]

end DicSign

namespace DicExpansion
open Filter Topology Real DicLimit DicNoise
variable {n m : ℕ → ℕ}
variable (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - (2/3)*log (n a : ℝ)) atTop atTop)
    (hc : Tendsto (fun a => (m a:ℝ)^3/(n a:ℝ)^2) atTop (𝓝 0))

include hc in
theorem linear : Tendsto (fun a => (m a:ℝ)/(n a:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [hc.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a hh
  have he : ((m a : ℝ)/(n a : ℝ))^2 ≤ (m a : ℝ)^3 / (n a : ℝ)^2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases hz : m a = 0
    · simp [hz]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < m a) (by decide : 2 ≤ 3)
  exact lt_of_not_ge (fun h => (he.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

include hn ht in
theorem grows : Tendsto (fun a => t (n a) (m a)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [(logtop hn).eventually (eventually_ge_atTop 0)] with a h
  linarith
include hn hc in
private theorem small :
    Tendsto (fun a => exp ((3/2)*t (n a) (m a)) / n a * ((2:ℝ)^m a)⁻¹)
      atTop (𝓝 0) := by
  have h : Tendsto (fun a => (1:ℝ) / n a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (nreal hn)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun _ => by positivity)
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0),
    (linear hc).eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ)<2)))] with a hn' hm
  have he : (3/2)*t (n a) (m a) ≤ m a * log 2 := by
    have he := (div_lt_iff₀ hn').mp hm
    unfold t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left he.le (show (0:ℝ) ≤ m a by positivity)]
  have hr := exp_le_exp.mpr he
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at hr
  field_simp
  rw [div_mul_eq_mul_div] at hr
  exact hr

include hn ht hc in
theorem rem :
    Tendsto (fun a => (2*(n a:ℝ)*exp (-(3/2)*t (n a) (m a))*(exp (err (n a) (m a) 3)-1) +
      100*((n a:ℝ)^2*exp (-3*t (n a) (m a)+err (n a) (m a) 3) +
        (n a:ℝ)*exp (-2*t (n a) (m a)+err (n a) (m a) 3) + ((2:ℝ)^m a)⁻¹)) *
        (exp ((3/2)*t (n a) (m a)) / n a)) atTop (𝓝 0) := by
  have htop := grows hn ht
  have he : Tendsto (fun a => err (n a) (m a) 3) atTop (𝓝 0) := by
    simpa [err] using (hc.add (linear hc)).const_mul (100*((3:ℝ)+1)^2)
  have ha := (((continuous_exp.tendsto _).comp he).sub_const 1).const_mul 2
  have hb := (htop.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ) < 0)).atBot_add he
  have hz : Tendsto (fun a => log (n a:ℝ) + (-(3/2)*t (n a) (m a)+err (n a) (m a) 3))
      atTop atBot := by
    apply ((ht.const_mul_atTop_of_neg (by norm_num : (-3/2:ℝ) < 0)).atBot_add he).congr'
    filter_upwards with a
    ring
  have h := ha.add ((((tendsto_exp_atBot.comp hz).add (tendsto_exp_atBot.comp hb)).add
    (small hn hc)).const_mul 100)
  simp only [exp_zero,sub_self,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a hn'
  simp only [Function.comp_apply]
  have h₁ (x y : ℝ) : exp (-(3/2)*x+y) = exp (-3*x+y)*exp (3/2*x) := by
    rw [←exp_add]; congr 1; ring
  have h₂ (x y : ℝ) : exp (-1/2*x+y) = exp (-2*x+y)*exp (3/2*x) := by
    rw [←exp_add]; congr 1; ring
  rw [exp_add (log _),exp_log hn',h₁,h₂,neg_mul (3/2:ℝ),exp_neg]
  field_simp

include hn ht hc in
theorem expansion [∀ i, NeZero (n i)] :
    Tendsto (fun i => (DicSign.meanSign (n i) (m i) - (m i:ℝ)/(2*n i)*q (n i) (m i)) *
      (exp ((3/2)*t (n i) (m i)) / n i)) atTop (𝓝 (-2)) := by
  have cap : ∀ᶠ i in atTop, 0 < m i ∧ 5*m i ≤ n i := by
    filter_upwards [(grows hn ht).eventually (eventually_gt_atTop 0),
      (linear hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/5))] with i h g
    have np := NeZero.pos (n i)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at g
    have b : m i*5 < 1*n i := by exact_mod_cast g
    have hp : m i ≠ 0 := by intro hz; simp [t,hz] at h
    omega
  have h₂ : Tendsto (fun i => (2*(n i:ℝ)-2)*exp (-(3/2)*t (n i) (m i)) *
      (exp ((3/2)*t (n i) (m i)) / n i)) atTop (𝓝 2) := by
    have hz : Tendsto (fun a => (2:ℝ)/n a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (nreal hn)
    have hh := hz.const_sub 2
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a hn'
    rw [neg_mul,exp_neg]
    field_simp
  have hl := h₂.neg.sub (rem hn ht hc)
  have hu := h₂.neg.add (rem hn ht hc)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [cap] with i h
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp (DicSign.finite h.1 h.2)).1
      (show 0 ≤ exp ((3/2)*t (n i) (m i)) / n i by positivity)
    linarith only [hb]
  · filter_upwards [cap] with i h
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp (DicSign.finite h.1 h.2)).2
      (show 0 ≤ exp ((3/2)*t (n i) (m i)) / n i by positivity)
    linarith only [hb]
end DicExpansion
namespace DicScalar
open Filter Topology DicLimit Real

variable {n m : ℕ → ℕ} {c : ℝ} {q D : ℕ → ℝ}
variable (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun a => t (n a) (m a) - 3*log (n a : ℝ) +
      log (log (n a : ℝ))) atTop (𝓝 c))

include hn ht

private theorem ratio :
    Tendsto (fun a => t (n a) (m a) / log (n a : ℝ)) atTop (𝓝 3) := by
  have h : Tendsto (fun a => log (log (n a : ℝ)) / log (n a : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (logtop hn)
  have e := ((ht.div_atTop (logtop hn)).sub h).add_const 3
  rw [sub_zero,zero_add] at e
  apply e.congr'
  filter_upwards [(logtop hn).eventually (eventually_gt_atTop 0)] with a ha
  field_simp
  ring

private theorem window :
    ∀ᶠ a in atTop, log (n a : ℝ) ≤ t (n a) (m a) ∧
      t (n a) (m a) ≤ 4*log (n a : ℝ) := by
  filter_upwards [(logtop hn).eventually (eventually_gt_atTop 0),
    (ratio hn ht).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 3)),
    (ratio hn ht).eventually (gt_mem_nhds (by norm_num : (3:ℝ) < 4))] with a ha h₁ h₂
  rw [lt_div_iff₀ ha,one_mul] at h₁
  exact ⟨h₁.le,((div_lt_iff₀ ha).mp h₂).le⟩

private theorem size :
    ∀ᶠ a in atTop, (m a : ℝ)^2 ≤ 65*(n a : ℝ)*log (n a : ℝ) := by
  filter_upwards [(nreal hn).eventually (eventually_ge_atTop 1),
    (logtop hn).eventually (eventually_ge_atTop 1),window hn ht] with a hn' hl h
  have h₁ := h.2
  unfold t at h₁
  rw [div_le_iff₀ (by linarith : 0 < 8*(n a : ℝ))] at h₁
  nlinarith [sq_nonneg ((m a : ℝ)-1),mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ n a by linarith)]

private theorem cubic :
    Tendsto (fun a => (m a : ℝ)^3/(n a : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun a => (65:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (nreal hn)).const_mul ((65:ℝ)^3)
    simpa [Function.comp_def,mul_div_assoc] using h
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [size hn ht,(nreal hn).eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a ha hn' hh
  have hl : ((m a : ℝ)^3/(n a : ℝ)^2)^2 ≤ (65:ℝ)^3*(Real.log (n a : ℝ))^3 / (n a : ℝ) := by
    field_simp
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) ha 3]
  exact lt_of_not_ge (fun h => (hl.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

private theorem linear :
    Tendsto (fun a => (m a : ℝ)/(n a : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun a => lt_of_lt_of_le hb (by positivity),?_⟩
  intro b hb
  filter_upwards [(cubic hn ht).eventually (gt_mem_nhds (sq_pos_of_pos hb))] with a hh
  have he : ((m a : ℝ)/(n a : ℝ))^2 ≤ (m a : ℝ)^3 / (n a : ℝ)^2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases hz : m a = 0
    · simp [hz]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < m a) (by decide : 2 ≤ 3)
  exact lt_of_not_ge (fun h => (he.trans_lt hh).not_ge (pow_le_pow_left₀ hb.le h 2))

private theorem err_zero (d : ℕ) :
    Tendsto (fun a => err (n a) (m a) d) atTop (𝓝 0) := by
  have h := ((cubic hn ht).add (linear hn ht)).const_mul (100*((d:ℝ)+1)^2)
  rw [add_zero,mul_zero] at h
  exact h

theorem capacity : ∀ᶠ a in atTop, 0 < m a ∧ 5*m a ≤ n a := by
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0),
    (logtop hn).eventually (eventually_gt_atTop 0),window hn ht,
    (linear hn ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/5))] with a ha hl h hm
  have hp := hl.trans_le h.1
  have hr : 5*(m a : ℝ) ≤ n a := by linarith [(div_lt_iff₀ ha).mp hm]
  refine ⟨Nat.pos_of_ne_zero ?_,by exact_mod_cast hr⟩
  intro e
  simp [t,e] at hp

private theorem lead :
    Tendsto (fun a => (m a:ℝ)/(2*n a) * exp (t (n a) (m a)/2) / n a)
      atTop (𝓝 (√(6*exp c))) := by
  have hz := ((linear hn ht).div_atTop (logtop hn)).div_const 4
  have h := (((ratio hn ht).const_mul 2).add hz).mul ((continuous_exp.tendsto _).comp ht)
  rw [zero_div,add_zero,show (2:ℝ)*3=6 by norm_num] at h
  apply h.sqrt.congr'
  filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0),
    (logtop hn).eventually (eventually_gt_atTop 0),capacity hn ht] with a hn' hl ⟨hm,_⟩
  apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
  rw [Function.comp_apply,exp_add,exp_log hl,exp_sub,
    show 3*log (n a : ℝ) = (3:ℕ)*log (n a : ℝ) by norm_num,
    exp_nat_mul,exp_log hn']
  generalize he : t (n a) (m a) = T
  have h : T = (m a : ℝ)*((m a:ℝ)-1)/(8*n a) := he.symm
  rw [show exp T = exp (T/2)*exp (T/2) by rw [←exp_add];ring_nf]
  field_simp
  rw [h]
  field_simp
  ring

private theorem above :
    Tendsto (fun a => t (n a) (m a) - (2/3)*log (n a : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ ((logtop hn).const_mul_atTop (by norm_num : (0:ℝ) < 1/3))
  filter_upwards [window hn ht] with a h
  linarith [h.1]

variable (hq : ∀ᶠ a in atTop, exp (-t (n a) (m a)-err (n a) (m a) 3) ≤ q a ∧
    q a ≤ exp (-t (n a) (m a)+err (n a) (m a) 3))
    (hD : ∀ᶠ a in atTop, |D a - (m a:ℝ)/(2*n a)*q a +
      (2*(n a:ℝ)-2)*exp (-(3/2)*t (n a) (m a))| ≤
      2*(n a:ℝ)*exp (-(3/2)*t (n a) (m a))*(exp (err (n a) (m a) 3)-1) +
      100*((n a:ℝ)^2*exp (-3*t (n a) (m a)+err (n a) (m a) 3) +
        (n a:ℝ)*exp (-2*t (n a) (m a)+err (n a) (m a) 3) + ((2:ℝ)^m a)⁻¹))

include hq in
private theorem leading :
    Tendsto (fun a => (m a:ℝ)/(2*n a)*q a * (exp ((3/2)*t (n a) (m a)) / n a))
      atTop (𝓝 (√(6*exp c))) := by
  have he := err_zero hn ht 3
  have h : Tendsto (fun a => q a * exp (t (n a) (m a))) atTop (𝓝 1) := by
    have hm := (continuous_exp.tendsto _).comp he.neg
    have hp := (continuous_exp.tendsto _).comp he
    rw [neg_zero,exp_zero] at hm
    rw [exp_zero] at hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp
    · filter_upwards [hq] with a ha
      have hh := mul_le_mul_of_nonneg_right ha.1 (exp_pos (t (n a) (m a))).le
      rw [←exp_add,sub_add_eq_add_sub,neg_add_cancel,zero_sub] at hh
      exact hh
    · filter_upwards [hq] with a ha
      have hh := mul_le_mul_of_nonneg_right ha.2 (exp_pos (t (n a) (m a))).le
      rw [←exp_add,add_right_comm,neg_add_cancel,zero_add] at hh
      exact hh
  have hh := (lead hn ht).mul h
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards with a
  rw [show (3/2)*t (n a) (m a) = t (n a) (m a)/2 + t (n a) (m a) by ring,exp_add]
  ring

include hq hD

theorem limit :
    Tendsto (fun a => D a * (exp ((3/2)*t (n a) (m a)) / n a))
      atTop (𝓝 (√(6*exp c) - 2)) := by
  have h₂ : Tendsto (fun a => (2*(n a:ℝ)-2)*exp (-(3/2)*t (n a) (m a)) *
      (exp ((3/2)*t (n a) (m a)) / n a)) atTop (𝓝 2) := by
    have hz : Tendsto (fun a => (2:ℝ)/n a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (nreal hn)
    have hh := hz.const_sub 2
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [(nreal hn).eventually (eventually_gt_atTop 0)] with a hn'
    rw [neg_mul,exp_neg]
    field_simp
  have h₁ := (leading hn ht hq).sub h₂
  have hl := h₁.sub (DicExpansion.rem hn (above hn ht) (cubic hn ht))
  have hu := h₁.add (DicExpansion.rem hn (above hn ht) (cubic hn ht))
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hD] with a ha
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp ha).1
      (show 0 ≤ exp ((3/2)*t (n a) (m a)) / n a by positivity)
    linarith only [hb]
  · filter_upwards [hD] with a ha
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp ha).2
      (show 0 ≤ exp ((3/2)*t (n a) (m a)) / n a by positivity)
    linarith only [hb]

theorem result :
    (log (2/3) < c → ∀ᶠ a in atTop, 0 < D a) ∧
    (c < log (2/3) → ∀ᶠ a in atTop, D a < 0) := by
  have h := limit hn ht hq hD
  have e := sq_sqrt (show 0 ≤ 6*exp c by positivity)
  constructor
  · intro hc
    have h₁ := exp_lt_exp.mpr hc
    rw [exp_log (by norm_num : (0:ℝ)<2/3)] at h₁
    have h₂ : 0 < √(6*exp c)-2 := by nlinarith [sqrt_nonneg (6*exp c)]
    filter_upwards [h.eventually (lt_mem_nhds h₂)] with a ha
    exact pos_of_mul_pos_left ha (by positivity)
  · intro hc
    have h₁ := exp_lt_exp.mpr hc
    rw [exp_log (by norm_num : (0:ℝ)<2/3)] at h₁
    have h₂ : √(6*exp c)-2 < 0 := by nlinarith
    filter_upwards [h.eventually (gt_mem_nhds h₂)] with a ha
    exact neg_of_mul_neg_left ha (by positivity)

end DicScalar

namespace DicSign
open DicLimit DicNoise Filter Topology Real
theorem crossover {N M : ℕ → ℕ} [∀ i, NeZero (N i)] {c : ℝ}
    (hn : Tendsto N atTop atTop)
    (ht : Tendsto (fun i => t (N i) (M i) - 3*log (N i : ℝ) +
      log (log (N i : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun i => meanSign (N i) (M i) * (exp ((3/2)*t (N i) (M i)) / N i))
      atTop (𝓝 (√(6*exp c) - 2)) ∧
    (log (2/3) < c → ∀ᶠ i in atTop, 0 < meanSign (N i) (M i)) ∧
    (c < log (2/3) → ∀ᶠ i in atTop, meanSign (N i) (M i) < 0) := by
  have he := DicScalar.capacity hn ht
  have hq : ∀ᶠ i in atTop, exp (-t (N i) (M i)-err (N i) (M i) 3) ≤ q (N i) (M i) ∧
      q (N i) (M i) ≤ exp (-t (N i) (M i)+err (N i) (M i) 3) := by
    filter_upwards [he] with i hi
    refine ⟨q_lower _ _ (by omega), (q_upper _ _ hi.1 (by omega)).trans ?_⟩
    gcongr
    exact err_mono (by decide)
  exact ⟨DicScalar.limit hn ht hq (he.mono fun i h => finite h.1 h.2),
    DicScalar.result hn ht hq (he.mono fun i h => finite h.1 h.2)⟩

end DicSign

namespace DicyclicPoisson
theorem result : Claim := by
  intro N M _ c hn
  exact ⟨fun ht => DicMoments.poisson hn ht DicNoise.result, fun ht => DicSign.crossover hn ht,
    fun ht hc => DicExpansion.expansion hn ht hc⟩

#print axioms result
end DicyclicPoisson
