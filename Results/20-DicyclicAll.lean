/-
Product and quotient dominance in dicyclic groups

Among the subsets A of a dicyclic group for which AA and AA⁻¹ have
different sizes, the proportion with more products than quotients
tends to 3/4 as the group order tends to infinity.

---

For order 4n the two counts are asymptotic to 9^n and 9^n/3.
The square of the sum of the size differences, divided by the product
of the sum of their squares and the number of unbalanced subsets,
tends to 1/4.
The integer bounds below have exponentially small relative errors.
We use QuaternionGroup n for the dicyclic group of order 4n.

Y. Amit et al., Product and quotient set dominance in finite groups,
https://arxiv.org/abs/2610.12912, Theorem 1.3 and §§3–4, 8.
Y. Zhao, Counting MSTD sets in finite abelian groups,
https://arxiv.org/abs/0911.2288.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Dominance
open Finset
variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def products (A : Finset G) := image₂ (· * ·) A A
def quotients (A : Finset G) := image₂ (fun x y => x*y⁻¹) A A
def wins (P Q : Finset G → Finset G) :=
  (univ : Finset (Finset G)).filter fun A => (Q A).card < (P A).card
def allowance (N : ℕ) := 3^(N/2+1) * 63^(N/48) / 64^(N/48)
def Close (N a b : ℕ) := a ≤ b + N * allowance N ∧ b ≤ a + 2*N*N*allowance N

end Dominance

namespace DicyclicAll
open Dominance

def S (n : ℕ) [NeZero n] := (wins (products (G:=QuaternionGroup n)) quotients).card
def D (n : ℕ) [NeZero n] := (wins (quotients (G:=QuaternionGroup n)) products).card

def Claim : Prop := ∀ (n : ℕ) [NeZero n], 2 ≤ n →
  Close (4*n) (S n) (9^n) ∧
  Close (4*n) (D n) (3^(2*n-1) + if Even n then 3^(n-1) else 3^n)

open Filter
open scoped Topology

noncomputable def moment (n k : ℕ) [NeZero n] : ℝ :=
  ∑ A : Finset (QuaternionGroup n), ((products A).card - ((quotients A).card : ℝ))^k

/-- The order is 4n with n = j+2. The moments are sums over all subsets. -/
def Limits : Prop :=
  Tendsto (fun j : ℕ => (S (j+2) : ℝ)/9^(j+2)) atTop (𝓝 1) ∧
  Tendsto (fun j : ℕ => (D (j+2) : ℝ)/9^(j+2)) atTop (𝓝 (1/3)) ∧
  Tendsto (fun j : ℕ => (S (j+2) : ℝ)/(S (j+2)+D (j+2))) atTop (𝓝 (3/4)) ∧
  Tendsto (fun j : ℕ => moment (j+2) 1 ^ 2 /
    (moment (j+2) 2 * (S (j+2)+D (j+2)))) atTop (𝓝 (1/4))

end DicyclicAll

/-! ## Proofs -/

namespace Dominance
open Finset
variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def involutions (G : Type) [Fintype G] [DecidableEq G] [Group G] :=
  univ.filter fun x : G => x ≠ 1 ∧ x*x = 1
def centers (G : Type) [Fintype G] [DecidableEq G] [Group G] :=
  univ.filter fun z : G => ∀ x, x*z = z*x
def roots (z : G) := (univ.filter fun x => x*x = z).card
def Claim : Prop := ∀ {H : Type} [Fintype H] [DecidableEq H] [Group H],
  (∃ a : H, a*a ≠ 1) →
  let N := Fintype.card H
  Close N (wins (products (G:=H)) quotients).card ((involutions H).card * 3^(N/2)) ∧
  Close N (wins (quotients (G:=H)) products).card (∑ z ∈ centers H, 3^((N-roots z)/2))

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

end Dominance

namespace GroupOmissions
open Finset
variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def missing (g : G) := (univ : Finset (Finset G)).filter fun A =>
  g ∉ image₂ (fun x y => x * y⁻¹) A A

def both (g z : G) := (missing g).filter fun A => z ∉ image₂ (· * ·) A A

def Claim : Prop := ∀ {H : Type} [Fintype H] [DecidableEq H] [Group H],
  (∃ h : H, h*h ≠ 1) → ∀ g z : H, g ≠ 1 → g*g = 1 →
  let k := (Fintype.card H) / 48
  (both g z).card * 64^k ≤ (missing g).card * 63^k

end GroupOmissions

namespace GroupOmissions
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

def independent (f : Equiv.Perm α) (A : Finset α) := ∀ x ∈ A, f x ∉ A

open scoped Classical in
noncomputable def avoid (f g : Equiv.Perm α) (T : Finset α) : Finset (Finset α) :=
  univ.filter fun A => independent f A ∧ ∀ x ∈ T, x ∈ A → g x ∉ A

theorem mem_avoid {f g : Equiv.Perm α} {T A : Finset α} :
    A ∈ avoid f g T ↔ independent f A ∧ ∀ x ∈ T, x ∈ A → g x ∉ A := by
  simp [avoid]

def eligible (f g : Equiv.Perm α) (x : α) :=
  f x ≠ x ∧ f (g x) ≠ g x ∧ f x ≠ g x ∧ f (g x) ≠ x

def zone (f g : Equiv.Perm α) (x : α) : Finset α :=
  {x, g x, f x, f (g x), f.symm x, f.symm (g x)}

def fill (f g : Equiv.Perm α) (x : α) (A : Finset α) : Finset α :=
  insert x (insert (g x) (A \ zone f g x))

theorem enough (f g : Equiv.Perm α) (T : Finset α) (x : α)
    (he : eligible f g x) (hx : x ∈ T) :
    let R := T \ (zone f g x ∪ (zone f g x).image g.symm)
    (avoid f g T).card * 64 ≤ (avoid f g R).card * 63 := by
  intro R
  let B := avoid f g R
  let C := avoid f g T
  let Z := zone f g x
  have sub : C ⊆ B := by
    intro A h
    obtain ⟨h1,h2⟩ := mem_avoid.mp h
    exact mem_avoid.mpr ⟨h1, fun y hy => h2 y (mem_sdiff.mp hy).1⟩
  have good (A : Finset α) (h : A ∈ B) : fill f g x A ∈ B \ C := by
    obtain ⟨ha,hb⟩ := mem_avoid.mp h
    apply mem_sdiff.mpr
    constructor
    · apply mem_avoid.mpr
      constructor
      · intro y hy hfy
        simp only [fill, mem_insert, mem_sdiff] at hy hfy
        rcases hy with rfl | rfl | ⟨hy,hn⟩
        · rcases hfy with h|h|h
          · exact he.1 h
          · exact he.2.2.1 h
          · exact h.2 (by simp [zone])
        · rcases hfy with h|h|h
          · exact he.2.2.2 h
          · exact he.2.1 h
          · exact h.2 (by simp [zone])
        · rcases hfy with h|h|h
          · exact hn (by simp [zone, ← h])
          · exact hn (by simp [zone, ← h])
          · exact ha y hy h.1
      · intro y hy h1 h2
        have no := (mem_sdiff.mp hy).2
        have ny : y ∉ Z := fun h => no (mem_union_left _ h)
        have ng : g y ∉ Z := fun h => no (mem_union_right _ (mem_image.mpr ⟨_,h,g.symm_apply_apply y⟩))
        apply hb y hy
        · simp only [fill, mem_insert, mem_sdiff] at h1
          rcases h1 with h|h|h
          · exact False.elim (ny (by simp [Z, zone,h]))
          · exact False.elim (ny (by simp [Z, zone,h]))
          · exact h.1
        · simp only [fill, mem_insert, mem_sdiff] at h2
          rcases h2 with h|h|h
          · exact False.elim (ng (by simp [Z, zone,h]))
          · exact False.elim (ng (by simp [Z, zone,h]))
          · exact h.1
    · intro hc
      exact (mem_avoid.mp hc).2 x hx (by simp [fill]) (by simp [fill])
  have size : Z.card ≤ 6 := by
    unfold Z zone
    exact card_le_six
  have hc : B.card ≤ ((B \ C) ×ˢ Z.powerset).card := by
    apply card_le_card_of_injOn (fun A => (fill f g x A, A ∩ Z))
    · intro A h
      exact mem_product.mpr ⟨good A h,mem_powerset.mpr inter_subset_right⟩
    · intro A _ D _ heq
      have e := congrArg Prod.fst heq
      have u := congrArg Prod.snd heq
      change fill f g x A = fill f g x D at e
      change A ∩ Z = D ∩ Z at u
      ext y
      by_cases hy : y ∈ Z
      · simpa [hy] using (show y ∈ A ∩ Z ↔ y ∈ D ∩ Z by rw [u])
      · have h1 : y ≠ x := fun h => hy (by simp [h,Z,zone])
        have h2 : y ≠ g x := fun h => hy (by simp [h,Z,zone])
        change y ∉ zone f g x at hy
        simpa [fill,h1,h2,hy] using (show y ∈ fill f g x A ↔ y ∈ fill f g x D by rw [e])
  rw [card_product,card_powerset] at hc
  have hh := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) size))
  rw [card_sdiff_of_subset sub] at hh
  change C.card * 64 ≤ B.card * 63
  have := card_le_card sub
  omega

theorem savings (f g : Equiv.Perm α) (k : ℕ) (T : Finset α)
    (elig : ∀ x ∈ T, eligible f g x) (hsize : 12*k ≤ T.card+11) :
    (avoid f g T).card * 64^k ≤ (avoid f g ∅).card * 63^k := by
  induction k generalizing T with
  | zero =>
    simp only [pow_zero, mul_one]
    apply card_le_card
    intro A h
    exact mem_avoid.mpr ⟨(mem_avoid.mp h).1, by simp⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    let Z := zone f g x
    let S := Z ∪ Z.image g.symm
    have hz : Z.card ≤ 6 := card_le_six
    have hs : S.card ≤ 12 := (card_union_le _ _).trans
      (Nat.add_le_add hz (card_image_le.trans hz))
    have hr : 12*k ≤ (T \ S).card+11 := by
      have := le_card_sdiff S T
      omega
    have h := ih (T \ S) (fun y hy => elig y (mem_sdiff.mp hy).1) hr
    calc
      _ = (avoid f g T).card * 64 * 64^k := by ring
      _ ≤ (avoid f g (T \ S)).card * 63 * 64^k :=
        Nat.mul_le_mul_right _ (enough f g T x (elig x hx) hx)
      _ = (avoid f g (T \ S)).card * 64^k * 63 := by ring
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ h

variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def overlap (a : G) (U : Finset G) := U ∩ U.image (Equiv.mulLeft a).symm

theorem big (a : G) (U : Finset G) :
    2*U.card ≤ Fintype.card G + (overlap a U).card := by
  have h := card_union_add_card_inter U (U.image (Equiv.mulLeft a).symm)
  rw [card_image_of_injective _ (Equiv.mulLeft a).symm.injective] at h
  unfold overlap
  have := card_le_univ (U ∪ U.image (Equiv.mulLeft a).symm)
  omega

omit [Fintype G] in
theorem unpack {a x : G} {U : Finset G} (h : x ∈ overlap a U) :
    x ∈ U ∧ a*x ∈ U := by
  obtain ⟨hx,hy⟩ := mem_inter.mp h
  obtain ⟨y,hmem,rfl⟩ := mem_image.mp hy
  exact ⟨hx,by simpa using hmem⟩

theorem small (a g z : G) (ha : a*a ≠ 1) :
    let U := univ.filter fun x => g*x = x⁻¹*z
    4*U.card ≤ 3*Fintype.card G := by
  intro U
  by_contra h
  let H := overlap a U
  have hh : Fintype.card G < 2*H.card := by
    have := big a U
    unfold H
    omega
  have sq (x : G) (hx : x ∈ U) : (x*g)*(x*g) = z*g := by
    have e := (mem_filter.mp hx).2
    calc
      _ = x*(g*x)*g := by group
      _ = z*g := by rw [e]; group
  have turn (x : G) (hx : x ∈ H) : x*g*a = a⁻¹*(x*g) := by
    obtain ⟨hu,hv⟩ := unpack hx
    have e := (sq (a*x) hv).trans (sq x hu).symm
    rw [mul_assoc a x g, mul_assoc] at e
    apply mul_right_cancel (b := x*g)
    rw [mul_assoc (x*g) a, mul_assoc a⁻¹, ← e, inv_mul_cancel_left]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  have hb := big (x*g) H
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (overlap (x*g) H).card by omega)
  obtain ⟨h1,h2⟩ := unpack hy
  have e := turn _ h2
  rw [mul_assoc (x*g) y g, mul_assoc, turn y h1, ← mul_assoc (x*g) a⁻¹, ← mul_assoc a⁻¹ (x*g), ← turn x hx] at e
  have eq : a⁻¹ = a := mul_left_cancel (mul_right_cancel e)
  apply ha
  exact inv_eq_iff_mul_eq_one.mp eq

theorem result : Claim := by
  intro H _ _ _ hex g z hg hg2 k
  obtain ⟨a,ha⟩ := hex
  let U := univ.filter fun x => g*x = x⁻¹*z
  let T := univ \ U
  let f := Equiv.mulLeft g
  let w := (Equiv.inv H).trans (Equiv.mulRight z)
  have sz : 12*k ≤ T.card+11 := by
    have h : 4*U.card ≤ 3*Fintype.card H := small a g z ha
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    unfold k
    omega
  have ne (x : H) : f x ≠ x := fun e => hg (mul_right_cancel (e.trans (one_mul x).symm))
  have el (x : H) (hx : x ∈ T) : eligible f w x := by
    have neq : f x ≠ w x := fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ne _,ne _,neq,fun e => neq ?_⟩
    apply f.injective
    rw [e]
    change g*(g*x) = x
    rw [← mul_assoc,hg2,one_mul]
  have sub : both g z ⊆ avoid f w T := by
    intro A h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    apply mem_avoid.mpr
    constructor
    · intro x hx hf
      apply (mem_filter.mp hm).2
      exact mem_image₂.mpr ⟨_,hf,_,hx,mul_inv_cancel_right g x⟩
    · intro x _ hx hw
      exact hp (mem_image₂.mpr ⟨_,hx,_,hw,mul_inv_cancel_left x z⟩)
  have sup : avoid f w ∅ ⊆ missing g := by
    intro A h
    refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
    obtain ⟨x,hx,y,hy,heq⟩ := mem_image₂.mp he
    apply (mem_avoid.mp h).1 y hy
    change g*y ∈ A
    rwa [← heq,inv_mul_cancel_right]
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    ((savings f w k T el sz).trans (Nat.mul_le_mul_right _ (card_le_card sup)))

end GroupOmissions

namespace Dominance
open Finset GroupOmissions
variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def miss (P : Finset G → Finset G) (z : G) :=
  (univ : Finset (Finset G)).filter fun A => z ∉ P A

omit [Group G] in
theorem combine (P Q : Finset G → Finset G) (T : Finset G)
    (rare : ∀ z ∉ T, (miss Q z).card ≤ allowance (Fintype.card G))
    (same : ∀ z ∈ T, ∀ y, z ≠ y → (miss Q z ∩ miss Q y).card ≤ allowance (Fintype.card G))
    (cross : ∀ z ∈ T, ∀ y, (miss Q z ∩ miss P y).card ≤ allowance (Fintype.card G)) :
    Close (Fintype.card G) (wins P Q).card (∑ z ∈ T, (miss Q z).card) := by
  let N := Fintype.card G
  let E := allowance N
  have cost (S : Finset G) (F : G → Finset (Finset G)) (h : ∀ z ∈ S, (F z).card ≤ E) :
      (S.biUnion F).card ≤ N*E := by
    apply card_biUnion_le.trans
    exact (sum_le_sum h).trans (by rw [sum_const]; exact Nat.mul_le_mul_right _ (card_le_univ _))
  constructor
  · have sub : wins P Q ⊆ (T.biUnion (miss Q)) ∪ ((univ \ T).biUnion (miss Q)) := by
      intro A h
      have lt := ((mem_filter.mp h).2).trans_le (card_le_univ _)
      obtain ⟨z,hz⟩ : ∃ z, z ∉ Q A := by
        by_contra! he
        have eq : Q A = univ := eq_univ_of_forall he
        rw [eq,card_univ] at lt
        exact lt_irrefl _ lt
      have hm : A ∈ miss Q z := mem_filter.mpr ⟨mem_univ _,hz⟩
      by_cases ht : z ∈ T
      · exact mem_union_left _ (mem_biUnion.mpr ⟨z,ht,hm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨mem_univ _,ht⟩,hm⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le
      (cost _ _ fun z hz => rare z (mem_sdiff.mp hz).2)))
  · let B := fun z => (univ.erase z).biUnion (fun y => miss Q z ∩ miss Q y) ∪
        univ.biUnion (fun y => miss Q z ∩ miss P y)
    let F := fun z => miss Q z \ B z
    have dis : (T : Set G).PairwiseDisjoint F := by
      intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro A hi hj
      obtain ⟨hm,hb⟩ := mem_sdiff.mp hi
      exact hb (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,
        mem_inter.mpr ⟨hm,(mem_sdiff.mp hj).1⟩⟩))
    have sub : T.biUnion F ⊆ wins P Q := by
      intro A h
      obtain ⟨z,_,ha⟩ := mem_biUnion.mp h
      obtain ⟨hm,hb⟩ := mem_sdiff.mp ha
      have hp : P A = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        exact hb (mem_union_right _ (mem_biUnion.mpr ⟨y,mem_univ _,
          mem_inter.mpr ⟨hm,mem_filter.mpr ⟨mem_univ _,hy⟩⟩⟩))
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [hp]
      exact card_lt_card ⟨subset_univ _,fun he => (mem_filter.mp hm).2 (he (mem_univ z))⟩
    have bound := card_le_card sub
    rw [card_biUnion dis] at bound
    have each (z : G) (hz : z ∈ T) : (miss Q z).card ≤ (F z).card + (N*E+N*E) := by
      have b : (B z).card ≤ N*E+N*E := (card_union_le _ _).trans (Nat.add_le_add
        (cost _ _ (fun y hy => same z hz y (Ne.symm (mem_erase.mp hy).1)))
        (cost _ _ (fun y _ => cross z hz y)))
      have := le_card_sdiff (B z) (miss Q z)
      unfold F
      omega
    apply (sum_le_sum each).trans
    rw [sum_add_distrib,sum_const]
    apply Nat.add_le_add bound
    exact (Nat.mul_le_mul_right _ (card_le_univ T)).trans (by unfold E N; ring_nf; omega)

theorem sparse {N v : ℕ} (hv : v^8 ≤ 63^N) : v ≤ allowance N := by
  let k := N/48
  have hk : 8*k ≤ N := by unfold k;omega
  apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide : 0<64))).mpr
  change v * 64^k ≤ 3^(N/2+1)*63^k
  suffices e : (v * 64^k)^8 ≤ (3^(N/2+1)*63^k)^8 from le_of_not_gt (fun lt => (Nat.pow_lt_pow_left lt (by decide : 8 ≠ 0)).not_ge e)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  calc
    _ ≤ 63^N * 64^(k*8) := Nat.mul_le_mul_right _ hv
    _ = 63^(N-k*8) * 64^(k*8) * 63^(k*8) := by
      rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega)]
    _ ≤ 81^(N-k*8) * 81^(k*8) * 63^(k*8) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_left (by decide) _))
    _ ≤ _ := by
      rw [← pow_add,Nat.sub_add_cancel (by omega),show 81 = 3^4 by decide,← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem many {N r : ℕ} (hr : N ≤ 8*r) : 3^((N-r)/2) ≤ allowance N := by
  let k := N/48
  have hk : (N-r)/2+k ≤ N/2+1 := by unfold k;omega
  apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide : 0<64))).mpr
  calc
    _ ≤ 3^((N-r)/2) * (3*63)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)

theorem saving {N a b : ℕ} (ha : a*64^(N/48) ≤ b*63^(N/48)) (hb : b ≤ 3^(N/2)) :
    a ≤ allowance N := by
  apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide : 0<64))).mpr
  exact ha.trans (Nat.mul_le_mul_right _ (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))))

omit [Group G] in
theorem pair (f g : Equiv.Perm G) (hf : ∀ x, f (f x) = x) (dif : ∀ x, f x ≠ g x)
    (size : (avoid f g ∅).card ≤ 3^(Fintype.card G / 2))
    (few : 8*(univ.filter fun x => f x = x).card ≤ Fintype.card G) :
    (avoid f g univ).card ≤ allowance (Fintype.card G) := by
  let L := univ.filter fun x => f x = x
  let T := univ \ (L ∪ L.image g.symm)
  have sub : avoid f g univ ⊆ avoid f g T := by
    intro A h
    obtain ⟨a,b⟩ := mem_avoid.mp h
    exact mem_avoid.mpr ⟨a,fun x _ => b x (mem_univ _)⟩
  have e (x : G) (hx : x ∈ T) : eligible f g x := by
    have no := (mem_sdiff.mp hx).2
    refine ⟨fun h => no (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)),?_,dif x,?_⟩
    · exact fun h => no (mem_union_right _ (mem_image.mpr
        ⟨g x,mem_filter.mpr ⟨mem_univ _,h⟩,g.symm_apply_apply _⟩))
    · intro h
      exact dif x ((congrArg f h).symm.trans (hf _))
  have sz : 12*(Fintype.card G / 48) ≤ T.card + 11 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have le := (card_union_le L (L.image g.symm)).trans (Nat.add_le_add_left card_image_le _)
    change 8*L.card ≤ _ at few
    omega
  exact (card_le_card sub).trans (saving (savings _ _ _ _ e sz) size)

def trans (z : G) := (Equiv.inv G).trans (Equiv.mulRight z)

theorem translate (z : G) (A : Finset G) :
    A ∈ miss products z ↔ independent (trans z) A := by
  simp only [miss,mem_filter,mem_univ,true_and,products,mem_image₂]
  constructor
  · intro h x hx hw
    exact h ⟨x,hx,_,hw,mul_inv_cancel_left x z⟩
  · rintro h ⟨x,hx,y,hy,rfl⟩
    apply h x hx
    change x⁻¹*(x*y) ∈ A
    rwa [inv_mul_cancel_left]

theorem shift (g : G) (A : Finset G) :
    A ∈ miss quotients g ↔ independent (Equiv.mulLeft g) A := by
  simp only [miss,mem_filter,mem_univ,true_and,quotients,mem_image₂]
  constructor
  · intro h x hx hw
    exact h ⟨_,hw,x,hx,mul_inv_cancel_right g x⟩
  · rintro h ⟨x,hx,y,hy,rfl⟩
    apply h y hy
    change x*y⁻¹*y ∈ A
    rwa [inv_mul_cancel_right]

omit [Group G] in
theorem double (P : Finset G → Finset G) (F : G → Equiv.Perm G)
    (e : ∀ z A, A ∈ miss P z ↔ independent (F z) A)
    (i j : G) (hi : ∀ x, F i (F i x) = x) (ne : ∀ x, F i x ≠ F j x)
    (hs : (miss P i).card ≤ 3^(Fintype.card G / 2))
    (few : 8*(univ.filter fun x => F i x = x).card ≤ Fintype.card G) :
    (miss P i ∩ miss P j).card ≤ allowance (Fintype.card G) := by
  have a : avoid (F i) (F j) ∅ = miss P i := by ext A; simp [mem_avoid,e]
  have b : miss P i ∩ miss P j = avoid (F i) (F j) univ := by
    ext A; simp [mem_avoid,e,independent]
  rw [b]
  exact pair _ _ hi ne (a.symm ▸ hs) few

theorem mixed (ex : ∃ a : G, a*a ≠ 1) (i : G) (hi : i ∈ involutions G) (j : G)
    (hs : (miss quotients i).card = 3^(Fintype.card G / 2)) :
    (miss quotients i ∩ miss products j).card ≤ allowance (Fintype.card G) := by
  obtain ⟨ne,h2⟩ := (mem_filter.mp hi).2
  have a : miss quotients i ∩ miss products j = both i j := by
    ext A; simp [miss,both,missing,products,quotients]
  rw [a]
  exact saving (GroupOmissions.result ex i j ne h2) hs.le

theorem twoQ (i j : G) (hi : i ∈ involutions G) (ne : i ≠ j)
    (hs : (miss quotients i).card = 3^(Fintype.card G / 2)) :
    (miss quotients i ∩ miss quotients j).card ≤ allowance (Fintype.card G) := by
  obtain ⟨ni,h2⟩ := (mem_filter.mp hi).2
  apply double quotients Equiv.mulLeft shift i j _ _ hs.le
  · have e : (univ.filter fun x => Equiv.mulLeft i x = x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact ni (mul_right_cancel (((mem_filter.mp hx).2 : i*x=x).trans (one_mul _).symm))
    rw [e];simp
  · intro x
    change i*(i*x) = x
    rw [← mul_assoc,h2,one_mul]
  · exact fun x h => ne (mul_right_cancel h)

theorem twoP (i j : G) (hi : i ∈ centers G) (ne : i ≠ j)
    (hs : (miss products i).card = 3^((Fintype.card G-roots i)/2)) :
    (miss products i ∩ miss products j).card ≤ allowance (Fintype.card G) := by
  by_cases hr : Fintype.card G ≤ 8*roots i
  · exact (card_le_card inter_subset_left).trans (hs.le.trans (many hr))
  apply double products trans translate i j _ _
    (hs.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · have e : (univ.filter fun x => trans i x = x) = (univ.filter fun x => x*x = i) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      change x⁻¹*i = x ↔ _
      rw [inv_mul_eq_iff_eq_mul,eq_comm]
    rw [e]
    exact le_of_not_ge hr
  · intro x
    change (x⁻¹*i)⁻¹*i=x
    rw [mul_inv_rev,inv_inv,mul_assoc,(mem_filter.mp hi).2 x,inv_mul_cancel_left]
  · exact fun x h => ne (mul_left_cancel h)

theorem main (ex : ∃ a : G, a*a ≠ 1)
    (iq : ∀ i ∈ involutions G, (miss quotients i).card = 3^(Fintype.card G / 2))
    (ip : ∀ i ∈ centers G, (miss products i).card = 3^((Fintype.card G-roots i)/2))
    (rq : ∀ i ∉ involutions G, (miss quotients i).card^8 ≤ 63^Fintype.card G)
    (rp : ∀ i ∉ centers G, (miss products i).card^8 ≤ 63^Fintype.card G) :
    let N := Fintype.card G
    Close N (wins (products (G:=G)) quotients).card ((involutions G).card * 3^(N/2)) ∧
    Close N (wins (quotients (G:=G)) products).card (∑ z ∈ centers G, 3^((N-roots z)/2)) := by
  intro N
  have cr (i : G) (hi : i ∈ involutions G) (j : G) := mixed ex i hi j (iq i hi)
  have s := combine products quotients (involutions G) (fun i hi => sparse (rq i hi))
    (fun i hi j ne => twoQ i j hi ne (iq i hi)) cr
  have d := combine quotients products (centers G) (fun i hi => sparse (rp i hi))
    (fun i hi j ne => twoP i j hi ne (ip i hi)) (by
      intro i _ j
      rw [inter_comm]
      by_cases hj : j ∈ involutions G
      · exact cr j hj i
      · exact (card_le_card inter_subset_left).trans (sparse (rq j hj)))
  rw [sum_congr rfl iq,sum_const] at s
  rw [sum_congr rfl ip] at d
  exact ⟨s,d⟩

end Dominance

namespace GroupCycles
open Finset Function
variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

def missing (g : G) := (univ : Finset (Finset G)).filter fun A =>
  g ∉ image₂ (fun x y => x * y⁻¹) A A

def missingProd (z : G) := (univ : Finset (Finset G)).filter fun A =>
  z ∉ image₂ (· * ·) A A

def roots (z : G) := #{x | x*x = z}

end GroupCycles

namespace GroupCycles
open Finset Function
variable {α : Type} [DecidableEq α] [Fintype α]

private def independent (f : Equiv.Perm α) (A : Finset α) := ∀ x ∈ A, f x ∉ A

private def fam (f : Equiv.Perm α) (V : Finset α) :=
  V.powerset.filter fun A => ∀ x ∈ A, f x ∉ A

private theorem mem {f : Equiv.Perm α} {V A : Finset α} :
    A ∈ fam f V ↔ A ⊆ V ∧ independent f A := by simp [fam,independent]

private def trim (f : Equiv.Perm α) (x : α) (V : Finset α) :=
  V.filter fun y => y ≠ f x ∧ f y ≠ x

private theorem split (f : Equiv.Perm α) (x : α) (V : Finset α)
    (hx : x ∉ V) (hne : f x ≠ x) :
    #(fam f (insert x V)) = #(fam f V) + #(fam f (trim f x V)) := by
  let T := fam f (insert x V)
  have he : T.filter (fun A => x ∉ A) = fam f V := by
    ext A
    simp only [mem_filter,T,mem]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨fun y hy => (mem_insert.mp (a hy)).resolve_left (fun e => c (e ▸ hy)),b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a.trans (subset_insert _ _),b⟩,fun h => hx (a h)⟩
  have hi : #(fam f (trim f x V)) = #(T.filter (fun A => x ∈ A)) := by
    apply card_bij (fun A _ => insert x A)
    · intro A h
      obtain ⟨a,b⟩ := mem.mp h
      refine mem_filter.mpr ⟨mem.mpr ⟨insert_subset_insert x (a.trans (filter_subset _ _)),?_⟩,mem_insert_self _ _⟩
      intro y hy hf
      rcases mem_insert.mp hy with rfl|hy
      · exact (mem_insert.mp hf).elim hne (fun h => (mem_filter.mp (a h)).2.1 rfl)
      · exact (mem_insert.mp hf).elim (mem_filter.mp (a hy)).2.2 (b y hy)
    · intro A h B k e
      have avoid {U} (u : U ∈ fam f (trim f x V)) : x ∉ U :=
        fun v => hx (mem_filter.mp ((mem.mp u).1 v)).1
      simpa [avoid h,avoid k] using congrArg (fun U => U.erase x) e
    · intro A h
      obtain ⟨k,hxA⟩ := mem_filter.mp h
      obtain ⟨a,b⟩ := mem.mp k
      refine ⟨A.erase x,mem.mpr ⟨?_,?_⟩,insert_erase hxA⟩
      · intro y hy
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨(mem_insert.mp (a hy)).resolve_left ne,fun e => b x hxA (e ▸ hy),
          fun e => b y hy (e.symm ▸ hxA)⟩
      · exact fun y hy hfy => b y (mem_of_mem_erase hy) (mem_of_mem_erase hfy)
  rw [←he,hi,add_comm,card_filter_add_card_filter_not]

private def arc (f : Equiv.Perm α) (x : α) (k : ℕ) :=
  (range k).image (fun j => f^[j] x)

omit [Fintype α] in
private theorem arc_succ (f : Equiv.Perm α) (x : α) (k : ℕ) :
    arc f x (k+1) = insert x (arc f (f x) k) := by
  ext y
  simp only [arc,mem_insert,mem_image,mem_range]
  constructor
  · rintro ⟨_|j,h,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j,by omega,by rw [iterate_succ_apply]⟩
  · rintro (rfl|⟨j,h,rfl⟩)
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨j+1,by omega,iterate_succ_apply f j x⟩

omit [DecidableEq α] in
private theorem per (f : Equiv.Perm α) (x : α) : x ∈ periodicPts f := by
  refine mk_mem_periodicPts (orderOf_pos f) ?_
  change (f ^ orderOf f) x = x
  rw [pow_orderOf_eq_one];rfl

omit [DecidableEq α] in
private theorem period_next (f : Equiv.Perm α) (x : α) :
    minimalPeriod f (f x) = minimalPeriod f x :=
  minimalPeriod_apply_iterate (per f x) 1

omit [Fintype α] in
private theorem out (f : Equiv.Perm α) (x : α) (k : ℕ) (hk : k < minimalPeriod f x) :
    x ∉ arc f (f x) k := by
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  have a := mem_range.mp hj
  exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero j) (by omega : j+1 < minimalPeriod f x)
    ((iterate_succ_apply f j x).trans e)

omit [DecidableEq α] [Fintype α] in
private theorem nfix (f : Equiv.Perm α) (x : α) (h : 1 < minimalPeriod f x) : f x ≠ x :=
  fun e => not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by decide : 1 ≠ 0) h e

private theorem trim_aux (f : Equiv.Perm α) (x : α) (k : ℕ)
    (hk : k+2 < minimalPeriod f x) :
    trim f x (insert (f x) (arc f (f (f x)) k)) = arc f (f (f x)) k := by
  ext y
  simp only [trim,mem_filter,mem_insert]
  constructor
  · rintro ⟨a,b,_⟩; exact a.resolve_left b
  · intro a
    refine ⟨Or.inr a,fun e => out f (f x) k (by rw [period_next];omega) (e ▸ a),?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    have := mem_range.mp hj
    intro e
    apply not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero (j+2)) (by omega : j+3 < minimalPeriod f x)
    change f^[j+3] x = x
    rw [iterate_succ_apply',iterate_succ_apply,iterate_succ_apply]
    exact e

private theorem fam0 (f : Equiv.Perm α) : #(fam f ∅) = 1 := by
  rw [show fam f ∅ = {∅} by ext A; simp [mem]; exact fun h => h ▸ (show independent f ∅ from by simp [independent])]
  simp

private def P : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k+2 => P (k+1) + P k

private theorem path_count (f : Equiv.Perm α) (x : α) (k : ℕ) (h : k < minimalPeriod f x) :
    #(fam f (arc f x k)) = P k := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => simpa [arc,P] using fam0 f
  | one =>
    rw [arc_succ,show arc f (f x) 0 = ∅ by simp [arc],split _ _ _ (by simp) (nfix f x h)]
    simp [trim,fam0,P]
  | more k ih ih' =>
    rw [arc_succ,split _ _ _ (out f x _ (by omega)) (nfix f x (by omega)),
      ih' (f x) (by rw [period_next];omega),arc_succ,trim_aux _ _ _ h,
      ih (f (f x)) (by rw [period_next,period_next];omega),P]

private theorem lp (k : ℕ) : Dominance.lucas (k+3) = P (k+2) + P k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih ih' =>
    rw [Dominance.lucas,ih',ih]
    conv_rhs => lhs; rw [P]
    conv_rhs => rhs; rw [P]
    ac_rfl

private theorem cycle_count (f : Equiv.Perm α) (x : α) :
    #(fam f (arc f x (minimalPeriod f x))) = Dominance.lucas (minimalPeriod f x) := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (per f x)
  generalize hk : minimalPeriod f x = k at *
  match k with
  | 0 => omega
  | 1 =>
    have e : f x = x := minimalPeriod_eq_one_iff_isFixedPt.mp hk
    rw [show fam f (arc f x 1) = fam f ∅ by
      ext A
      simp only [mem,arc,range_one,image_singleton,iterate_zero_apply]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨?_,b⟩
        intro y hy
        have ey : y = x := mem_singleton.mp (a hy)
        subst y
        exact (b x hy (e.symm ▸ hy)).elim
      · exact fun ⟨a,b⟩ => ⟨a.trans (empty_subset _),b⟩,fam0];rfl
  | 2 =>
    rw [arc_succ,split _ _ _ (out f x _ (by omega)) (nfix f x (by omega)),
      path_count _ _ _ (by rw [period_next];omega),arc_succ]
    simp [trim,filter_insert,show arc f (f (f x)) 0 = ∅ by simp [arc],fam0,P,Dominance.lucas]
  | k+3 =>
    have ht : trim f x (arc f (f x) (k+2)) = arc f (f (f x)) k := by
      have e : f (f^[k+1] (f x)) = x := by
        rw [←iterate_succ_apply f (k+1) x,←iterate_succ_apply' f (k+2) x]
        change f^[k+3] x = x
        rw [←hk,iterate_minimalPeriod]
      rw [show arc f (f x) (k+2) = insert (f^[k+1] (f x)) (arc f (f x) (k+1)) by
          rw [arc,range_add_one,image_insert];rfl,arc_succ]
      simpa only [trim,filter_insert,e,ne_eq,not_true_eq_false,and_false,ite_false] using trim_aux f x k (by omega)
    rw [arc_succ,split _ _ _ (out f x _ (by omega)) (nfix f x (by omega)),ht,
      path_count f (f x) _ (by rw [period_next];omega),
      path_count f (f (f x)) _ (by rw [period_next,period_next];omega),lp]

private def closed (f : Equiv.Perm α) (S : Finset α) := ∀ x, f x ∈ S ↔ x ∈ S

private theorem disjoint_count (f : Equiv.Perm α) (S V : Finset α)
    (hs : closed f S) (hsub : S ⊆ V) :
    #(fam f V) = #(fam f S) * #(fam f (V \ S)) := by
  rw [←card_product]
  apply card_bij (fun A _ => (A ∩ S, A \ S))
  · intro A h
    obtain ⟨a,b⟩ := mem.mp h
    refine mem_product.mpr ⟨mem.mpr ⟨inter_subset_right,?_⟩,mem.mpr ⟨sdiff_subset_sdiff a (Subset.refl _),?_⟩⟩
    · exact fun x hx hfx => b x (mem_inter.mp hx).1 (mem_inter.mp hfx).1
    · exact fun x hx hfx => b x (mem_sdiff.mp hx).1 (mem_sdiff.mp hfx).1
  · intro A _ B _ e
    simpa using congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) e
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := mem.mp ha
    obtain ⟨c,d⟩ := mem.mp hb
    have n {y} (hy : y ∈ B) := (mem_sdiff.mp (c hy)).2
    refine ⟨A ∪ B,mem.mpr ⟨union_subset (a.trans hsub) (c.trans sdiff_subset),?_⟩,?_⟩
    · intro x hx hfx
      rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hfx with v|v
      · exact b _ u v
      · exact n v ((hs _).mpr (a u))
      · exact n u ((hs _).mp (a v))
      · exact d _ u v
    · apply Prod.ext
      · ext y; simp only [mem_inter,mem_union]
        exact ⟨fun ⟨u,v⟩ => u.resolve_right (fun w => n w v),fun u => ⟨Or.inl u,a u⟩⟩
      · ext y; simp only [mem_sdiff,mem_union]
        exact ⟨fun ⟨u,v⟩ => u.resolve_left (fun w => v (a w)),fun u => ⟨Or.inr u,n u⟩⟩

private theorem closed_arc (f : Equiv.Perm α) (x : α) :
    closed f (arc f x (minimalPeriod f x)) := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (per f x)
  have a (j : ℕ) : f^[j] x ∈ arc f x (minimalPeriod f x) :=
    mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt j hp),iterate_mod_minimalPeriod_eq⟩
  intro y
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have k : f^[j+minimalPeriod f x-1] x = y := by
      apply f.injective
      rw [←iterate_succ_apply' f,show (j+minimalPeriod f x-1).succ = j+minimalPeriod f x by omega,
        iterate_add_minimalPeriod_eq,e]
    exact k ▸ a _
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [←iterate_succ_apply' f];exact a _

private theorem decompose (f : Equiv.Perm α) (Q : Finset α → ℕ → Prop)
    (base : Q ∅ 1)
    (step : ∀ (x : α) (S T : Finset α) (n : ℕ), Disjoint S T →
      #S = minimalPeriod f x → (∀ y ∈ S, minimalPeriod f y = minimalPeriod f x) →
      Q T n → Q (S ∪ T) (Dominance.lucas (minimalPeriod f x) * n)) : Q univ #(fam f univ) := by
  suffices ∀ V, closed f V → Q V #(fam f V) from this _ (by intro y;simp)
  intro V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro hv
    rcases V.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,fam0];exact base
    let S := arc f x (minimalPeriod f x)
    have sub : S ⊆ V := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      clear hy hj
      induction j with
      | zero => exact hx
      | succ j ih => rw [iterate_succ_apply',hv];exact ih
    have hs : #S = minimalPeriod f x := by
      unfold S arc
      rw [card_image_of_injOn,card_range]
      exact fun _ ha _ hb => iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)
    have hlt : V \ S ⊂ V := by
      refine ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 ?_⟩
      exact mem_image.mpr ⟨0,mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts (per f x)),rfl⟩
    have a := ih _ hlt (by intro y;simp only [mem_sdiff,hv y,(show closed f S from closed_arc f x) y])
    have b (y) (hy : y ∈ S) : minimalPeriod f y = minimalPeriod f x := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy;exact minimalPeriod_apply_iterate (per f x) j
    have e := step x S _ _ disjoint_sdiff_self_right hs b a
    rw [union_sdiff_of_subset sub] at e
    rw [disjoint_count _ S _ (closed_arc f x) sub,show #(fam f S) = Dominance.lucas _ from cycle_count f x]
    exact e

private theorem uniform (f : Equiv.Perm α) (k : ℕ) (hk : 0 < k)
    (h : ∀ x, minimalPeriod f x = k) : #(fam f univ) = Dominance.lucas k ^ (Fintype.card α / k) := by
  have e := decompose f (fun V n => ∃ j, #V = k*j ∧ n = Dominance.lucas k ^ j)
    ⟨0,by simp⟩ (by
      rintro x S T n d hs _ ⟨j,ht,rfl⟩
      exact ⟨j+1,by rw [card_union_of_disjoint d,hs,h,ht,Nat.mul_succ,add_comm],by rw [h,pow_succ']⟩)
  obtain ⟨j,hj,hc⟩ := e
  rw [card_univ] at hj
  rw [hj,Nat.mul_div_cancel_left _ hk,hc]

variable {G : Type} [Fintype G] [DecidableEq G] [Group G]

theorem quotient_count (g : G) :
    (missing g).card = Dominance.lucas (orderOf g) ^ (Fintype.card G / orderOf g) := by
  let f := Equiv.mulLeft g
  have e : missing g = fam f univ := by
    ext A
    rw [mem]
    simp only [missing,mem_filter,mem_univ,true_and,subset_univ]
    constructor
    · exact fun h x hx hfx => h (mem_image₂.mpr ⟨_,hfx,_,hx,mul_inv_cancel_right g x⟩)
    · intro h ha
      obtain ⟨x,hx,y,hy,he⟩ := mem_image₂.mp ha
      apply h y hy
      change g*y ∈ A
      rwa [←he,inv_mul_cancel_right]
  rw [e]
  apply uniform _ _ (orderOf_pos _)
  intro x
  rw [orderOf,minimalPeriod_eq_minimalPeriod_iff]
  intro n
  rw [isPeriodicPt_mul_iff_pow_eq_one]
  change (g * ·)^[n] x = x ↔ _
  rw [mul_left_iterate]
  simp

private def prodPerm (z : G) := (Equiv.inv G).trans (Equiv.mulRight z)

private theorem prod_eq (z : G) : missingProd z = fam (prodPerm z) univ := by
  ext A
  rw [mem]
  simp only [missingProd,mem_filter,mem_univ,true_and,subset_univ]
  constructor
  · exact fun h x hx hfx => h (mem_image₂.mpr ⟨_,hx,_,hfx,mul_inv_cancel_left x z⟩)
  · intro h ha
    obtain ⟨x,hx,y,hy,he⟩ := mem_image₂.mp ha
    apply h x hx
    change x⁻¹*z ∈ A
    rwa [←he,inv_mul_cancel_left]

omit [Fintype G] [DecidableEq G] in
private theorem prod_period (z x : G) :
    minimalPeriod (prodPerm z) x ∣ 2 ↔ x*z = z*x := by
  rw [←isPeriodicPt_iff_minimalPeriod_dvd]
  change (x⁻¹*z)⁻¹*z = x ↔ _
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]

omit [Fintype G] [DecidableEq G] in
private theorem prod_fixed (z x : G) :
    minimalPeriod (prodPerm z) x = 1 ↔ x*x = z := by
  rw [minimalPeriod_eq_one_iff_isFixedPt]
  change x⁻¹*z = x ↔ _
  rw [inv_mul_eq_iff_eq_mul,eq_comm]

theorem involution_count (g : G) (hg : g ≠ 1) (h2 : g*g = 1) :
    (missing g).card = 3^(Fintype.card G/2) := by
  rw [quotient_count,orderOf_eq_prime (show g^2 = 1 by rw [pow_two,h2]) hg]
  rfl

private theorem central_aux (z : G) (h : ∀ x, x*z = z*x) :
    ∃ j, Fintype.card G = roots z + 2*j ∧ (missingProd z).card = 3^j := by
  rw [prod_eq,←card_univ]
  apply decompose (prodPerm z)
    (fun V n => ∃ j, #V = #{x ∈ V | x*x = z} + 2*j ∧ n = 3^j)
  · exact ⟨0,by simp⟩
  rintro x S T n hd hs hu ⟨j,ht,rfl⟩
  rw [card_union_of_disjoint hd,filter_union,card_union_of_disjoint (disjoint_filter_filter hd)]
  rcases (Nat.dvd_prime Nat.prime_two).mp ((prod_period z x).mpr (h x)) with a|a
  · have e : (S.filter fun y => y*y=z) = S :=
      filter_true_of_mem fun y hy => (prod_fixed z y).mp ((hu y hy).trans a)
    rw [a,e]
    exact ⟨j,by omega,by simp [Dominance.lucas]⟩
  · have e : (S.filter fun y => y*y=z) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy
      rw [←prod_fixed,hu y hy,a];decide
    rw [a,e,card_empty]
    exact ⟨j+1,by omega,by rw [pow_succ'];rfl⟩

theorem central_count (z : G) (h : ∀ x, x*z = z*x) :
    (missingProd z).card = 3^((Fintype.card G - roots z)/2) := by
  obtain ⟨j,hj,e⟩ := central_aux z h
  rw [show (Fintype.card G - roots z)/2=j by omega,e]

private theorem lucas_step (j : ℕ) : Dominance.lucas (j+8) ≤ 7 * Dominance.lucas (j+4) := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih ih' =>
    rw [Dominance.lucas]
    conv_rhs => rhs; rw [Dominance.lucas]
    rw [mul_add]
    exact Nat.add_le_add ih' ih

theorem lucas_bound (j : ℕ) (h : 3 ≤ j) : Dominance.lucas j ^ 4 ≤ 7^j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases a : j < 8
    · have e : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
      rcases e with rfl|rfl|rfl|rfl|rfl <;> decide
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 8 ≤ j)
      apply (Nat.pow_le_pow_left (lucas_step k) 4).trans
      rw [mul_pow,show k+8=4+(k+4) by omega,pow_add]
      exact Nat.mul_le_mul_left _ (ih _ (by omega) (by omega))

theorem long_quotient (g : G) (h : 3 ≤ orderOf g) :
    (missing g).card ^ 4 ≤ 7^(Fintype.card G) := by
  rw [quotient_count,←pow_mul,mul_comm _ 4,pow_mul]
  apply (Nat.pow_le_pow_left (lucas_bound _ h) _).trans
  rw [←pow_mul,Nat.mul_div_cancel' orderOf_dvd_card]

theorem product_bound (z : G) :
    let c := #{x | x*z = z*x}
    (missingProd z).card ^ 4 ≤ 9^c * 7^(Fintype.card G - c) := by
  rw [prod_eq,←card_univ]
  apply decompose (prodPerm z)
    (fun V n => let c := #{x ∈ V | x*z = z*x}; n^4 ≤ 9^c * 7^(#V - c))
  · simp
  intro x S T n hd hs hu ih
  dsimp only at *
  rw [card_union_of_disjoint hd,filter_union,card_union_of_disjoint (disjoint_filter_filter hd),mul_pow]
  by_cases a : x*z = z*x
  · have e : (S.filter fun y => y*z=z*y) = S := by
      apply filter_true_of_mem
      intro y hy
      rw [←prod_period,hu y hy,prod_period]; exact a
    rw [e,Nat.add_sub_add_left,pow_add,mul_assoc,hs]
    apply Nat.mul_le_mul _ ih
    rcases (Nat.dvd_prime Nat.prime_two).mp ((prod_period z x).mpr a) with k|k <;>
      rw [k] <;> decide
  · have e : (S.filter fun y => y*z=z*y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy
      rw [←prod_period,hu y hy,prod_period];exact a
    have hp : 3 ≤ minimalPeriod (prodPerm z) x := by
      have h := minimalPeriod_pos_of_mem_periodicPts (per (prodPerm z) x)
      rw [←prod_period,Nat.dvd_prime Nat.prime_two] at a
      omega
    rw [e,card_empty,zero_add,Nat.add_sub_assoc (card_filter_le _ _),pow_add,mul_left_comm (9^_),hs]
    exact Nat.mul_le_mul (lucas_bound _ hp) ih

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

theorem noncentral (z : G) (h : ¬∀ x, x*z=z*x) :
    (missingProd z).card ^ 8 ≤ 63^(Fintype.card G) := by
  let c := #{x | x*z=z*x}
  let N := Fintype.card G
  have hc : 2*c ≤ N := centralizer z h
  have hb : (missingProd z).card ^ 4 ≤ 9^c * 7^(N-c) := product_bound z
  rw [show 8=4*2 by decide,pow_mul]
  apply (Nat.pow_le_pow_left hb 2).trans
  rw [mul_pow,←pow_mul,←pow_mul,show (N-c)*2=N-2*c+N by omega,pow_add,←mul_assoc,
    show 63 = 9*7 by decide,mul_pow]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 9^(c*2)*9^(N-2*c) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 9^N := by rw [←pow_add,show c*2+(N-2*c)=N by omega]

end GroupCycles

namespace Dominance
open Finset

theorem smallQ {G : Type} [Fintype G] [DecidableEq G] [Group G] (i : G)
    (hi : i ∉ involutions G) : (miss quotients i).card^8 ≤ 63^Fintype.card G := by
  by_cases he : i = 1
  · subst i
    change (GroupCycles.missing (1 : G)).card^8 ≤ _
    rw [GroupCycles.quotient_count,orderOf_one,show lucas 1 = 1 from rfl,one_pow,one_pow]
    exact Nat.one_le_pow _ _ (by decide)
  have hn : orderOf i ≠ 2 := by
    intro h
    have e := pow_orderOf_eq_one i
    rw [h,sq] at e
    exact hi (mem_filter.mpr ⟨mem_univ _,he,e⟩)
  have h1 : orderOf i ≠ 1 := fun h => he (orderOf_eq_one_iff.mp h)
  have hp := orderOf_pos i
  have a := GroupCycles.long_quotient i (by omega)
  rw [show 8 = 4*2 by decide,pow_mul]
  apply (Nat.pow_le_pow_left a 2).trans
  rw [← pow_mul,mul_comm _ 2,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem result : Claim := by
  intro H _ _ _ ex
  apply main ex _ _ smallQ
  · intro z hz
    exact GroupCycles.noncentral z (fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩))
  · intro g hg
    obtain ⟨ne,h2⟩ := (mem_filter.mp hg).2
    exact GroupCycles.involution_count g ne h2
  · intro z hz
    exact GroupCycles.central_count z (mem_filter.mp hz).2

end Dominance

namespace DicyclicAll
open Dominance Finset QuaternionGroup
variable {n : ℕ} [NeZero n]
abbrev Z (n : ℕ) := ZMod (2*n)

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

private theorem invs (n : ℕ) [NeZero n] : involutions (QuaternionGroup n) = {a n} := by
  ext g
  simp only [involutions,mem_filter,mem_univ,true_and,root_one,mem_singleton]
  have e : (a n : QuaternionGroup n) ≠ 1 := by rw [one_def];exact fun h => half_ne (a.inj h)
  exact ⟨fun h => h.2.resolve_left h.1,fun h => ⟨h.symm ▸ e,Or.inr h⟩⟩

private theorem center (hn : 2 ≤ n) : centers (QuaternionGroup n) = {1,a n} := by
  ext g
  simp only [centers,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,←root_one]
  cases g with
  | a i =>
    rw [a_mul_a,one_def,a.injEq]
    constructor
    · intro h
      have e := h (xa 0)
      simp only [a_mul_xa,xa_mul_a,xa.injEq,zero_add,zero_sub] at e
      exact eq_neg_iff_add_eq_zero.mp e
    · intro h x
      cases x with
      | a j => rw [a_mul_a,a_mul_a,add_comm]
      | xa j =>
        rw [xa_mul_a,a_mul_xa,sub_eq_add_neg,←eq_neg_iff_add_eq_zero.mpr h]
  | xa i =>
    rw [←sq,xa_sq,one_def,a.injEq]
    refine ⟨fun h => ?_,fun h => (half_ne h).elim⟩
    have e := h (a 1)
    rw [a_mul_xa,xa_mul_a,xa.injEq,sub_eq_add_neg,add_right_inj] at e
    have b := eq_neg_iff_add_eq_zero.mp e.symm
    rw [one_add_one_eq_two] at b
    have c := congrArg ZMod.val b
    rw [ZMod.val_zero] at c
    change (↑(2 : ℕ) : Z n).val = 0 at c
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at c;omega

private theorem rotRoots (n : ℕ) [NeZero n] :
    #{i : Z n | i+i = (n:Z n)} = if Even n then 2 else 0 := by
  split
  next he =>
    obtain ⟨k,hk⟩ := he
    have e : (n : Z n) = ↑k+↑k := by
      rw [←Nat.cast_add]; exact congrArg (fun i : ℕ => (i:Z n)) hk
    have eq : (univ.filter fun i : Z n => i+i=(n:Z n)) = {↑k,(n:Z n)+↑k} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,←sub_eq_iff_eq_add (a:=i) (c:=(n:Z n)),
        ←sub_eq_zero (a:=i) (b:=(k:Z n))]
      rw [←double_zero,sub_add_sub_comm,sub_eq_zero,e]
    rw [eq,card_pair]
    intro heq
    exact half_ne (add_right_cancel (heq.symm.trans (zero_add _).symm))
  next ho =>
    rw [card_eq_zero,filter_eq_empty_iff]
    intro i _ e
    have a := congrArg ZMod.val e
    have hn := NeZero.pos n
    have h := i.val_lt
    rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : n<2*n)] at a
    rw [Nat.even_iff] at ho
    by_cases b : i.val+i.val < 2*n
    · rw [Nat.mod_eq_of_lt b] at a;omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at a;omega

private theorem many (n : ℕ) [NeZero n] :
    roots (a n : QuaternionGroup n) = 2*n + if Even n then 2 else 0 := by
  let U := (univ : Finset (Z n)).image xa
  let V := (univ.filter fun i : Z n => i+i=(n:Z n)).image a
  have d : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    cases h
  have eq : (univ.filter fun g : QuaternionGroup n => g*g=a n) = U ∪ V := by
    ext g
    cases g <;> simp [U,V]
  unfold roots
  rw [eq,card_union_of_disjoint d]
  unfold U V
  rw [card_image_of_injective _ (fun _ _ => xa.inj),card_image_of_injective _ (fun _ _ => a.inj),
    rotRoots,card_univ,ZMod.card]

private theorem few (n : ℕ) [NeZero n] : roots (1 : QuaternionGroup n) = 2 := by
  have e : (1 : QuaternionGroup n) ≠ a n := by rw [one_def]; exact fun h => half_ne (a.inj h.symm)
  have eq : (univ.filter fun g : QuaternionGroup n => g*g=1) = {1,a n} := by
    ext g; simp only [mem_filter,mem_univ,true_and,root_one,mem_insert,mem_singleton]
  unfold roots
  rw [eq,card_pair e]

theorem claim : Claim := by
  intro n _ hn
  have ex : ∃ g : QuaternionGroup n, g*g ≠ 1 := by
    refine ⟨xa 0,?_⟩
    rw [←sq,xa_sq,one_def];exact fun h => half_ne (a.inj h)
  have h := Dominance.result ex
  dsimp only at h
  rw [QuaternionGroup.card,invs,card_singleton,one_mul,center hn] at h
  have e : (1 : QuaternionGroup n) ∉ ({a n} : Finset _) := by
    rw [mem_singleton,one_def];exact fun h => half_ne (a.inj h.symm)
  rw [sum_insert e,sum_singleton,few,many,show 4*n/2=2*n by omega,
    show (4*n-2)/2=2*n-1 by omega, pow_mul,show (3:ℕ)^2=9 by decide] at h
  have b : 3^((4*n-(2*n+if Even n then 2 else 0))/2) = if Even n then 3^(n-1) else 3^n := by
    split <;> congr 1 <;> omega
  rw [b] at h
  exact h


open Filter
open scoped Topology

private def side {G : Type} [Fintype G] [DecidableEq G] (P Q : Finset G → Finset G)
    (k : ℕ) := ∑ A : Finset G, ((P A).card - (Q A).card)^k

private theorem side_bounds {G : Type} [Fintype G] [DecidableEq G] (P Q : Finset G → Finset G)
    (z : G) (rare : ∀ x, x ≠ z → (miss Q x).card ≤ allowance (Fintype.card G))
    (k : ℕ) (hk : k=1 ∨ k=2) :
    let N := Fintype.card G
    (wins P Q).card ≤ side P Q k ∧ side P Q k ≤ (wins P Q).card + N^3 * allowance N := by
  intro N
  let T := (univ.erase z).biUnion (miss Q)
  have tb : T.card ≤ N * allowance N := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun x hx => rare x (mem_erase.mp hx).1)).trans
    rw [sum_const]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  have h (A : Finset G) (hA : A ∉ T) : (P A).card - (Q A).card ≤ 1 := by
    have sub : univ.erase z ⊆ Q A := by
      intro x hx
      by_contra e
      exact hA (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    have a := card_le_card sub
    rw [card_erase_of_mem (mem_univ z),card_univ] at a
    have b := card_le_univ (P A)
    omega
  have a (A : Finset G) :
      (if (Q A).card < (P A).card then 1 else 0) ≤ ((P A).card - (Q A).card)^k := by
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.zero_le _
  have b (A : Finset G) :
      ((P A).card - (Q A).card)^k ≤ (if (Q A).card < (P A).card then 1 else 0) +
        (if A ∈ T then N^2 else 0) := by
    by_cases e : A ∈ T
    · simp only [e,ite_true]
      refine (le_add_self).trans' ?_
      have l : (P A).card - (Q A).card ≤ N := (Nat.sub_le _ _).trans (card_le_univ _)
      rcases hk with rfl|rfl
      · rw [pow_one];exact l.trans (Nat.le_self_pow (by decide) _)
      · exact Nat.pow_le_pow_left l _
    · have t := h A e
      simp only [e,ite_false,add_zero]
      split
      · exact (Nat.pow_le_pow_left t k).trans_eq (one_pow _)
      · rw [Nat.sub_eq_zero_of_le (by omega),zero_pow (by omega)]
  unfold side wins
  rw [card_filter]
  refine ⟨sum_le_sum (fun A _ => a A), (sum_le_sum (fun A _ => b A)).trans ?_⟩
  rw [sum_add_distrib]
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right _ tb).trans_eq (by ring)

private def err (n : ℕ) := 2*(4*n)^3 * allowance (4*n)

private theorem err_zero : Tendsto (fun n : ℕ => (err n : ℝ)/9^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (show (0:ℝ) ≤ 63/64 by norm_num) (by norm_num)).comp
    (Nat.tendsto_div_const_atTop (n:=12) (by decide))
  have he := h.const_mul (6*96^3)
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall (fun _ => by positivity)
  filter_upwards [eventually_ge_atTop 12] with n hn
  let k := n/12
  have b : 4*n ≤ 96*k := by unfold k;omega
  have a : (allowance (4*n) : ℝ) ≤ 9^n*3*((63/64)^k) := by
    unfold allowance
    rw [show 4*n/48=k by unfold k;omega,show 4*n/2=2*n by omega,pow_succ,pow_mul,
      show (3:ℕ)^2=9 by decide]
    apply Nat.cast_div_le.trans
    push_cast
    rw [div_pow,←mul_div_assoc]
  change _ ≤ (6:ℝ)*96^3 * ((k:ℝ)^3 * (63/64)^k)
  unfold err
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (↑(2*(96*k)^3 : ℕ) : ℝ)*(9^n*3*((63/64)^k)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))) a
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by push_cast;ring

private theorem transfer {f g : ℕ → ℕ} {c : ℝ}
    (hg : Tendsto (fun j => (g j : ℝ)/9^(j+2)) atTop (𝓝 c))
    (h : ∀ j, f j ≤ g j + err (j+2) ∧ g j ≤ f j + err (j+2)) :
    Tendsto (fun j => (f j : ℝ)/9^(j+2)) atTop (𝓝 c) := by
  have e := err_zero.comp (tendsto_add_atTop_nat 2)
  have a := hg.sub e
  have b := hg.add e
  rw [sub_zero] at a
  rw [add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · apply Eventually.of_forall
    intro j
    simp only [Function.comp_apply,←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (h j).2)
  · apply Eventually.of_forall
    intro j
    simp only [Function.comp_apply,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (h j).1

private theorem close_err {n a b : ℕ} (h : Close (4*n) a b) :
    a ≤ b + err n ∧ b ≤ a + err n := by
  have e : 4*n ≤ (4*n)^3 := Nat.le_self_pow (by decide) _
  have f : (4*n)^2 ≤ (4*n)^3 := by
    by_cases he : n=0
    · simp [he]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have k : 2*(4*n)*(4*n) ≤ 2*(4*n)^3 := by rw [mul_assoc,←sq]; exact Nat.mul_le_mul_left 2 f
  exact ⟨h.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _),
    h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) _)⟩

private theorem mainD :
    Tendsto (fun j : ℕ => ((↑(3^(2*(j+2)-1) + if Even (j+2) then 3^((j+2)-1) else 3^(j+2) : ℕ) : ℝ)
      /9^(j+2))) atTop (𝓝 (1/3)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/3 by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 2)
  have e := h.const_add (1/3)
  rw [add_zero] at e
  have eq (j : ℕ) : ((↑(3^(2*(j+2)-1) : ℕ) : ℝ)/9^(j+2)) = 1/3 := by
    push_cast
    rw [div_eq_div_iff (by positivity) (by norm_num),←pow_succ,
      show 2*(j+2)-1+1=2*(j+2) by omega,pow_mul]
    norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
  · apply Eventually.of_forall
    intro j
    rw [Nat.cast_add,add_div,eq]
    exact le_add_of_nonneg_right (by positivity)
  · apply Eventually.of_forall
    intro j
    rw [Nat.cast_add,add_div,eq]
    apply add_le_add_right
    have b : (if Even (j+2) then 3^((j+2)-1) else 3^(j+2) : ℕ) ≤ 3^(j+2) := by
      split <;> exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)).trans
    push_cast
    simp only [Function.comp_apply,←div_pow,show (3:ℝ)/9=1/3 by norm_num,le_refl]

private theorem limitS : Tendsto (fun j : ℕ => (S (j+2) : ℝ)/9^(j+2)) atTop (𝓝 1) := by
  apply transfer (g:=fun j => 9^(j+2))
  · simp
  · exact fun j => close_err (claim (j+2) (by omega)).1

private theorem limitD : Tendsto (fun j : ℕ => (D (j+2) : ℝ)/9^(j+2)) atTop (𝓝 (1/3)) :=
  transfer mainD (fun j => close_err (claim (j+2) (by omega)).2)

private theorem limitSide (P Q : ∀ j : ℕ, Finset (QuaternionGroup (j+2)) →
    Finset (QuaternionGroup (j+2))) {c : ℝ}
    (g : Tendsto (fun j => ((wins (P j) (Q j)).card : ℝ)/9^(j+2)) atTop (𝓝 c))
    (h : ∀ j, ∃ z, ∀ x, x ≠ z → (miss (Q j) x).card ≤ allowance (Fintype.card (QuaternionGroup (j+2))))
    (k : ℕ) (hk : k=1 ∨ k=2) :
    Tendsto (fun j => (side (P j) (Q j) k : ℝ)/9^(j+2)) atTop (𝓝 c) := by
  apply transfer g
  intro j
  obtain ⟨z,hz⟩ := h j
  have e := side_bounds (P j) (Q j) z hz k hk
  dsimp only at e
  rw [QuaternionGroup.card] at e
  unfold err
  rw [mul_assoc 2]
  omega

private theorem positive (k : ℕ) (hk : k=1 ∨ k=2) :
    Tendsto (fun j : ℕ => (side (products (G:=QuaternionGroup (j+2))) quotients k : ℝ)/9^(j+2))
      atTop (𝓝 1) := by
  apply limitSide (fun _ => products) (fun _ => quotients) limitS _ k hk
  intro j
  refine ⟨a (↑(j+2 : ℕ)),fun x hx => sparse (smallQ x ?_)⟩
  rw [invs,mem_singleton]
  exact hx

private theorem negative (k : ℕ) (hk : k=1 ∨ k=2) :
    Tendsto (fun j : ℕ => (side (quotients (G:=QuaternionGroup (j+2))) products k : ℝ)/9^(j+2))
      atTop (𝓝 (1/3)) := by
  apply limitSide (fun _ => quotients) (fun _ => products) limitD _ k hk
  intro j
  refine ⟨1,fun x hx => ?_⟩
  change (GroupCycles.missingProd x).card ≤ _
  by_cases h : ∀ y, y*x=x*y
  · have e : x ∈ centers (QuaternionGroup (j+2)) := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [center (by omega),mem_insert,mem_singleton] at e
    rw [GroupCycles.central_count x h]
    apply Dominance.many
    change Fintype.card (QuaternionGroup (j+2)) ≤ 8 * roots x
    rw [e.resolve_left hx,many,QuaternionGroup.card];omega
  · exact sparse (GroupCycles.noncentral x h)

private theorem moment_eq (n : ℕ) [NeZero n] :
    let u := side (products (G:=QuaternionGroup n)) quotients
    let v := side (quotients (G:=QuaternionGroup n)) products
    moment n 1 = (u 1 : ℝ) - (v 1 : ℝ) ∧ moment n 2 = (u 2 : ℝ) + (v 2 : ℝ) := by
  dsimp only [moment,side]
  simp only [Nat.cast_sum,←sum_sub_distrib,←sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro A _
  · rcases le_total (products A).card (quotients A).card with e|e
    · rw [Nat.sub_eq_zero_of_le e];simp [Nat.cast_sub e]
    · rw [Nat.sub_eq_zero_of_le e];simp [Nat.cast_sub e]
  · rcases le_total (products A).card (quotients A).card with e|e
    · rw [Nat.sub_eq_zero_of_le e];simp [Nat.cast_sub e];ring
    · rw [Nat.sub_eq_zero_of_le e];simp [Nat.cast_sub e]

private theorem m1 : Tendsto (fun j : ℕ => moment (j+2) 1 /9^(j+2)) atTop (𝓝 (2/3)) := by
  have h := (positive 1 (Or.inl rfl)).sub (negative 1 (Or.inl rfl))
  rw [show (1:ℝ)-1/3=2/3 by norm_num] at h
  simp_rw [fun j => (moment_eq (j+2)).1,sub_div]
  exact h

private theorem m2 : Tendsto (fun j : ℕ => moment (j+2) 2 /9^(j+2)) atTop (𝓝 (4/3)) := by
  have h := (positive 2 (Or.inr rfl)).add (negative 2 (Or.inr rfl))
  rw [show (1:ℝ)+1/3=4/3 by norm_num] at h
  simp_rw [fun j => (moment_eq (j+2)).2,add_div]
  exact h

theorem limits : Limits := by
  have total := limitS.add limitD
  rw [show (1:ℝ)+1/3=4/3 by norm_num] at total
  refine ⟨limitS,limitD,?_,?_⟩
  · have h := limitS.div total (by norm_num)
    rw [show (1:ℝ)/(4/3)=3/4 by norm_num] at h
    apply h.congr'
    apply Eventually.of_forall
    intro j
    simp only [Pi.div_apply,←add_div]
    rw [div_div_div_cancel_right₀ (by positivity)]
  · have h := (m1.pow 2).div (m2.mul total) (by norm_num)
    rw [show (2/3:ℝ)^2/(4/3*(4/3))=1/4 by norm_num] at h
    apply h.congr'
    apply Eventually.of_forall
    intro j
    simp only [Pi.div_apply,←add_div,div_pow,div_mul_div_comm,←sq]
    rw [div_div_div_cancel_right₀ (by positivity)]

#print axioms claim
#print axioms limits
end DicyclicAll
