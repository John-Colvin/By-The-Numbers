/-
How many affine symmetries can a set with more sums than differences have?

Every positive odd number is possible. No even number is.

Work modulo a prime p. A set A is sum-dominant if it produces more
distinct pairwise sums than differences. Its affine symmetries are
the maps x ↦ ax + b with a ≠ 0 that take A onto itself.

For every fixed odd k ≥ 1, every sufficiently large prime p ≡ 1 (mod k)
admits exponentially many sum-dominant sets with exactly k affine
symmetries.

---

Both sums and differences allow repeated elements. We count the identity
as a symmetry. AffineSymmetry.classification gives the equivalence over
all primes. AffineSymmetry.abundance gives at least 2^⌊p/C⌋ such sets
for some positive integer C depending only on k.

PrescribedStabilizers.result gives more information. Let H be a
multiplicative subgroup of Fₚ with −1 outside H, k = |H| and U = H ∪ (−H).
Among H-invariant sum-dominant sets, almost all have precisely the
multiplications by H as their affine symmetries, have every element as a
sum, and miss exactly one multiplicative coset of U as differences.

Let I count H-invariant sets whose differences avoid U. The number of
H-invariant sum-dominant sets is at most V = (p−1)I/(2k). At least
(1−ε)V have all three properties, where ε = 2p(1−1/W)ⁿ, W = 2^(4k+2),
and n is any nonnegative integer satisfying 4k(2k+1)n + 6k² ≤ p.
Also I ≥ (W/(W−1))ⁿ. For fixed k and the largest admissible n, the
error decays exponentially in p.

Yorick Herrmann observed that the total number M(p) of sum-dominant
subsets was divisible by p(p−1) at the small primes he examined. He also
gave a sum-dominant set modulo 43 fixed by multiplication by 6.
A symmetric example alone does not settle divisibility of the total.
PrimeSymmetry.result shows that the pattern fails at three primes.

  M(43) ≡ M(67) ≡ 2 (mod 3),    M(71) ≡ 2 (mod 5).

The prescribed symmetry result allows unions of orbits. Herrmann's
conjecture about individual multiplicative subgroups is a separate question.

Y. Herrmann, A Classification of Small MSTD Sets in Arbitrary Fields,
§4, https://arxiv.org/abs/2608.22189v2.
The independent-set interpretation of missing differences comes from
Y. Zhao, Counting MSTD Sets in Finite Abelian Groups,
https://arxiv.org/abs/0911.2288.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
namespace PrescribedStabilizers
open Finset
open scoped Pointwise
set_option autoImplicit false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
open scoped Classical

structure OddSubgroup (H : Finset F) : Prop where
  one : (1 : F) ∈ H
  nz : ∀ a ∈ H, a ≠ 0
  mul : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H
  inv : ∀ a ∈ H, a⁻¹ ∈ H
  odd : (-1 : F) ∉ H

def U (H : Finset F) := H ∪ -H

def Stable (H A : Finset F) := ∀ h ∈ H, ∀ x ∈ A, h*x ∈ A

def Free (H A : Finset F) := ∀ x ∈ A, ∀ y ∈ A, x-y ∉ U H

def Exact (H A : Finset F) :=
  A+A = univ ∧ ∀ z, z ∉ U H → z ∈ A-A

def Rigid (H A : Finset F) :=
  ∀ a b : F, a ≠ 0 → ((∀ x ∈ A, a*x+b ∈ A) ↔ a ∈ H ∧ b = 0)

noncomputable def allowed (H : Finset F) : Finset (Finset F) :=
  univ.filter fun A => Stable H A ∧ Free H A

def cost (k : ℕ) := 2*k + 2*k*(2*k)

def bits (k : ℕ) := 2 + 2*(2*k)

noncomputable def complete (H : Finset F) := (allowed H).filter (Exact H)

def scale (d : F) (A : Finset F) := A.image (d * ·)

noncomputable def winners (H : Finset F) : Finset (Finset F) :=
  univ.filter fun A => Stable H A ∧ (A-A).card < (A+A).card

noncomputable def typical (H : Finset F) :=
  (winners H).filter fun A => A+A = univ ∧ Rigid H A ∧
    ∃ d : F, d ≠ 0 ∧ ∀ z, z ∉ A-A ↔ z ∈ scale d (U H)

def Claim : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)}, OddSubgroup H → ∀ n : ℕ,
    2*cost H.card*n + 6*H.card^2 ≤ p →
    let I := (allowed H).card
    let V := (p-1)*I
    let W : ℕ := 2^bits H.card
    W^n ≤ I*(W-1)^n ∧
    (I - (complete H).card)*W^n ≤ 2*p*(I*(W-1)^n) ∧
    (typical H).card ≤ (winners H).card ∧
    (winners H).card * (2*H.card) ≤ V ∧
    (V - (typical H).card * (2*H.card))*W^n ≤ 2*p*(V*(W-1)^n)

end PrescribedStabilizers

namespace PrimeSymmetry
open scoped Fin.CommRing Pointwise
open Finset
set_option autoImplicit false

def M (p : ℕ) [NeZero p] : ℕ :=
  Fintype.card {A : Finset (Fin p) // (A - A).card < (A + A).card}

structure Claim : Prop where
  at43 : M 43 % 3 = 2
  at67 : M 67 % 3 = 2
  at71 : M 71 % 5 = 2

end PrimeSymmetry

namespace AffineSymmetry
open Finset
open scoped Pointwise
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]

/-- All invertible affine maps taking A onto itself, represented by (a,b). -/
def symmetries (A : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun t => t.1 ≠ 0 ∧ A.image (fun x => t.1*x + t.2) = A

/-- Count sum-dominant subsets with exactly k affine symmetries. -/
def count (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ :=
  (univ.filter fun A : Finset (ZMod p) =>
    (A-A).card < (A+A).card ∧ (symmetries A).card = k).card

def Classification : Prop :=
  ∀ k : ℕ, Odd k ↔ ∃ p : ℕ, ∃ _ : Fact p.Prime, 0 < count p k

def Abundance : Prop :=
  ∀ k : ℕ, Odd k → ∃ C N : ℕ, 0 < C ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → k ∣ p-1 → 2^(p/C) ≤ count p k

end AffineSymmetry

/-! ## Proofs -/

namespace PrescribedStabilizers
open Finset
open scoped Pointwise Classical
set_option autoImplicit false
variable {F : Type} [Field F] [DecidableEq F]
variable {H A : Finset F}

private theorem u_mem {a : F} : a ∈ U H ↔ a ∈ H ∨ -a ∈ H := by
  simp [U]

private theorem u_neg {a : F} (ha : a ∈ U H) : -a ∈ U H := by
  simpa [u_mem,or_comm] using ha

private theorem u_mul (h : OddSubgroup H) {a b : F} (ha : a ∈ H) (hb : b ∈ U H) :
    a*b ∈ U H := by
  rcases u_mem.mp hb with hb|hb
  · exact u_mem.mpr (.inl (h.mul _ ha _ hb))
  · exact u_mem.mpr (.inr (by rw [← mul_neg]; exact h.mul _ ha _ hb))

private theorem u_size (h : OddSubgroup H) : (U H).card = 2*H.card := by
  have hd : Disjoint H (-H) := by
    rw [disjoint_left]
    intro x hx hn
    have := h.mul _ (h.inv x hx) _ (show -x ∈ H by simpa using hn)
    rw [mul_neg,inv_mul_cancel₀ (h.nz x hx)] at this
    exact h.odd this
  rw [U,card_union_of_disjoint hd,card_neg,two_mul]

private theorem minus (hf : Free H A) {d : F} (hd : d ∈ U H) : d ∉ A-A := by
  intro hh
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hh
  exact hf x hx y hy hd

private theorem translation {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h : A.Nonempty) (ha : A ≠ univ) {b : ZMod p} (hb : ∀ x ∈ A, x+b ∈ A) : b = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := h
  have all (n : ℕ) : x+n*b ∈ A := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [add_mul,add_assoc] using hb _ ih
  apply ha
  ext y
  have hi := all ((y-x)/b).val
  rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hn,add_sub_cancel] at hi
  simp [hi]

theorem stabilizer {p : ℕ} [Fact p.Prime] {H A : Finset (ZMod p)}
    (h : OddSubgroup H) (ht : Stable H A) (hf : Free H A) (he : Exact H A) : Rigid H A := by
  have one : (1 : ZMod p) ∈ U H := u_mem.mpr (.inl h.one)
  have miss := minus hf one
  intro a b ha
  constructor
  · intro hA
    have hai : a⁻¹ ∈ U H := by
      by_contra hn
      obtain ⟨x,hx,y,hy,heq⟩ := mem_sub.mp (he.2 _ hn)
      apply miss
      exact mem_sub.mpr ⟨_,hA x hx,_,hA y hy,by
        rw [add_sub_add_right_eq_sub,← mul_sub,heq,mul_inv_cancel₀ ha]⟩
    rcases u_mem.mp hai with hp|hn
    · have hm : a ∈ H := by simpa using h.inv _ hp
      refine ⟨hm,translation (A := A) ?_ ?_ ?_⟩
      · obtain ⟨x,hx,_⟩ := mem_add.mp (show (0 : ZMod p) ∈ A+A by rw [he.1]; simp)
        exact ⟨x,hx⟩
      · rintro rfl
        exact miss (mem_sub.mpr ⟨1,mem_univ _,0,mem_univ _,sub_zero _⟩)
      · intro x hx
        simpa [← mul_assoc,ha] using hA _ (ht _ hp _ hx)
    · obtain ⟨x,hx,y,hy,heq⟩ := mem_add.mp (show b+1 ∈ A+A by rw [he.1]; simp)
      have hr : -y+b ∈ A := by simpa [← mul_assoc,ha] using hA _ (ht _ hn _ hy)
      exact (miss (mem_sub.mpr ⟨_,hx,_,hr,by rw [sub_add_eq_sub_sub,sub_neg_eq_add,heq,add_sub_cancel_left]⟩)).elim
  · rintro ⟨hh,rfl⟩ x hx
    simpa using ht _ hh _ hx

private def pair (H : Finset F) (g : Equiv.Perm F) (x : F) := H * ({x,g x} : Finset F)

private def zone (H : Finset F) (g : Equiv.Perm F) (x : F) :=
  pair H g x ∪ (pair H g x + U H)

private def fill (H : Finset F) (g : Equiv.Perm F) (x : F) (A : Finset F) :=
  pair H g x ∪ (A \ zone H g x)

private theorem zone_size (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) :
    (zone H g x).card ≤ cost H.card := by
  have hp : (pair H g x).card ≤ 2*H.card := by
    rw [mul_comm]
    exact card_mul_le.trans (Nat.mul_le_mul_left _ card_le_two)
  unfold zone cost
  exact (card_union_le _ _).trans (Nat.add_le_add hp
    (card_add_le.trans (Nat.mul_le_mul hp (u_size h).le)))

private theorem pair_both (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) :
    x ∈ pair H g x ∧ g x ∈ pair H g x :=
  ⟨mem_mul.mpr ⟨_,h.one,x,by simp,one_mul _⟩,mem_mul.mpr ⟨_,h.one,g x,by simp,one_mul _⟩⟩

private theorem pair_stable (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) :
    Stable H (pair H g x) := by
  intro a ha y hy
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hy
  exact mem_mul.mpr ⟨_,h.mul _ ha _ hb,_,hc,mul_assoc _ _ _⟩

private theorem zone_stable (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) :
    Stable H (zone H g x) := by
  intro a ha y hy
  rcases mem_union.mp hy with hy|hy
  · exact mem_union_left _ (pair_stable h g x a ha y hy)
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp hy
  exact mem_union_right _ (mem_add.mpr ⟨_,pair_stable h g x a ha b hb,_,u_mul h ha hc,(mul_add _ _ _).symm⟩)

private theorem fill_stable (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) (ha : Stable H A) :
    Stable H (fill H g x A) := by
  intro a ah y hy
  rcases mem_union.mp hy with hy|hy
  · exact mem_union_left _ (pair_stable h g x _ ah _ hy)
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  refine mem_union_right _ (mem_sdiff.mpr ⟨ha _ ah _ hy,fun he => hn ?_⟩)
  simpa [← mul_assoc,h.nz _ ah] using zone_stable h g x _ (h.inv _ ah) _ he

private theorem fill_free (g : Equiv.Perm F) (x : F) (ha : Free H A)
    (hp : Free H (pair H g x)) : Free H (fill H g x A) := by
  intro y hy z hz hh
  simp only [fill,mem_union,mem_sdiff] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact hp _ hy _ hz hh
  · exact hz.2 (mem_union_right _ (mem_add.mpr ⟨_,hy,_,u_neg hh,by ring⟩))
  · exact hy.2 (mem_union_right _ (mem_add.mpr ⟨_,hz,_,hh,by ring⟩))
  · exact ha _ hy.1 _ hz.1 hh

private def samples (H : Finset F) (g : Equiv.Perm F) (x : F) :=
  ({x,g x} : Finset F) ∪ (({x,g x} : Finset F) + U H)

private theorem sample_size (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) :
    (samples H g x).card ≤ bits H.card := by
  unfold samples bits
  exact (card_union_le _ _).trans (Nat.add_le_add card_le_two
    (card_add_le.trans (Nat.mul_le_mul card_le_two (u_size h).le)))

private theorem cover (h : OddSubgroup H) (g : Equiv.Perm F) (x : F) :
    zone H g x ⊆ H * samples H g x := by
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hy
    exact mem_mul.mpr ⟨a,ha,b,mem_union_left _ hb,rfl⟩
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_add.mp hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  refine mem_mul.mpr ⟨a,ha,b+a⁻¹*t,mem_union_right _
    (mem_add.mpr ⟨_,hb,_,u_mul h (h.inv _ ha) ht,rfl⟩),?_⟩
  rw [mul_add,← mul_assoc a a⁻¹,mul_inv_cancel₀ (h.nz a ha),one_mul]

omit [DecidableEq F] in
private theorem stable_mem (h : OddSubgroup H) (ht : Stable H A) {a b : F} (ha : a ∈ H) :
    a*b ∈ A ↔ b ∈ A := by
  refine ⟨fun hm => ?_,ht _ ha _⟩
  simpa [← mul_assoc,h.nz _ ha] using ht _ (h.inv _ ha) _ hm

variable [Fintype F]

private noncomputable def avoid (H : Finset F) (g : Equiv.Perm F) (T : Finset F) :=
  univ.filter fun A => Stable H A ∧ Free H A ∧ ∀ x ∈ T, x ∈ A → g x ∉ A


private theorem mem_avoid {g : Equiv.Perm F} {T : Finset F} :
    A ∈ avoid H g T ↔ Stable H A ∧ Free H A ∧ ∀ x ∈ T, x ∈ A → g x ∉ A := by
  simp [avoid]

private theorem mem_allowed : A ∈ allowed H ↔ Stable H A ∧ Free H A := by
  simp [allowed]

private theorem enough (h : OddSubgroup H) (g : Equiv.Perm F) (T : Finset F) (x : F)
    (he : Free H (pair H g x)) (hx : x ∈ T) :
    let R := T \ (zone H g x ∪ (zone H g x).image g.symm)
    (avoid H g T).card * 2^bits H.card ≤ (avoid H g R).card * (2^bits H.card-1) := by
  intro R
  let B := avoid H g R
  let C := avoid H g T
  let Z := zone H g x
  have sub : C ⊆ B := by
    intro A hA
    obtain ⟨h1,h2,h3⟩ := mem_avoid.mp hA
    exact mem_avoid.mpr ⟨h1,h2,fun y hy => h3 y (mem_sdiff.mp hy).1⟩
  have old (A : Finset F) (y : F) (hn : y ∉ Z) : y ∈ fill H g x A ↔ y ∈ A := by
    have hp : y ∉ pair H g x := fun hp => hn (mem_union_left _ hp)
    change y ∉ zone H g x at hn
    simp [fill,hp,hn]
  have good (A : Finset F) (hA : A ∈ B) : fill H g x A ∈ B \ C := by
    obtain ⟨hs,hf,hb⟩ := mem_avoid.mp hA
    apply mem_sdiff.mpr
    constructor
    · refine mem_avoid.mpr ⟨fill_stable h g x hs,fill_free g x hf he,?_⟩
      intro y hy
      have no := (mem_sdiff.mp hy).2
      have ny : y ∉ Z := fun hv => no (mem_union_left _ hv)
      have ng : g y ∉ Z := fun hv => no (mem_union_right _ (mem_image.mpr ⟨_,hv,g.symm_apply_apply y⟩))
      rw [old A y ny,old A (g y) ng]
      exact hb y hy
    · intro hc
      exact (mem_avoid.mp hc).2.2 x hx (mem_union_left _ (pair_both h g x).1)
        (mem_union_left _ (pair_both h g x).2)
  let P := samples H g x
  have hc : B.card ≤ ((B \ C) ×ˢ P.powerset).card := by
    apply card_le_card_of_injOn (fun A => (fill H g x A, A ∩ P))
    · intro A hA
      exact mem_product.mpr ⟨good A hA,mem_powerset.mpr inter_subset_right⟩
    · intro A hA D hD heq
      have e := congrArg Prod.fst heq
      have u := congrArg Prod.snd heq
      change fill H g x A = fill H g x D at e
      change A ∩ P = D ∩ P at u
      ext y
      by_cases hy : y ∈ Z
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp (cover h g x hy)
        rw [stable_mem h (mem_avoid.mp hA).1 ha,stable_mem h (mem_avoid.mp hD).1 ha]
        change b ∈ P at hb
        simpa [hb] using (show b ∈ A ∩ P ↔ b ∈ D ∩ P by rw [u])
      · rw [← old A y hy,← old D y hy,e]
  rw [card_product,card_powerset] at hc
  have hh := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (sample_size h g x)))
  rw [card_sdiff_of_subset sub,Nat.sub_mul] at hh
  change C.card * 2^bits H.card ≤ B.card * (2^bits H.card-1)
  rw [Nat.mul_sub,mul_one]
  have := Nat.mul_le_mul_right (2^bits H.card) (card_le_card sub)
  omega

private theorem savings (h : OddSubgroup H) (g : Equiv.Perm F) (n : ℕ) (T : Finset F)
    (elig : ∀ x ∈ T, Free H (pair H g x)) (hs : 2*cost H.card*n ≤ T.card) :
    (avoid H g T).card * (2^bits H.card)^n ≤ (allowed H).card * (2^bits H.card-1)^n := by
  induction n generalizing T with
  | zero =>
    simp only [pow_zero,mul_one]
    apply card_le_card
    intro A hA
    obtain ⟨h1,h2,_⟩ := mem_avoid.mp hA
    exact mem_allowed.mpr ⟨h1,h2⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hs
    have hk : 0 < H.card := card_pos.mpr ⟨1,h.one⟩
    have hc : 0 < cost H.card := by unfold cost; omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    let Z := zone H g x
    let S := Z ∪ Z.image g.symm
    have hz : Z.card ≤ cost H.card := zone_size h g x
    have hS : S.card ≤ 2*cost H.card := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hz (card_image_le.trans hz))
    have hr : 2*cost H.card*n ≤ (T \ S).card := by
      have := le_card_sdiff S T
      omega
    have hh := ih (T \ S) (fun y hy => elig y (mem_sdiff.mp hy).1) hr
    let W : ℕ := 2^bits H.card
    calc
      _ = (avoid H g T).card * W * W^n := by rw [pow_succ',mul_assoc]
      _ ≤ (avoid H g (T \ S)).card * (W-1) * W^n :=
        Nat.mul_le_mul_right _ (enough h g T x (elig x hx) hx)
      _ = (avoid H g (T \ S)).card * W^n * (W-1) := by rw [mul_right_comm]
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ hh

private def bad (H : Finset F) (g : Equiv.Perm F) :=
  univ.filter fun x => ∃ a ∈ H, x-a*g x ∈ U H

private theorem bad_bound (h : OddSubgroup H) (g : Equiv.Perm F)
    (hg : ∀ a ∈ H, ∀ t ∈ U H, ∀ x y : F, x-a*g x = t → y-a*g y = t → x = y) :
    (bad H g).card ≤ H.card * (2*H.card) := by
  let S := H ×ˢ U H
  have ex : ∀ x ∈ bad H g, ∃ w ∈ S, x-w.1*g x = w.2 := by
    intro x hx
    obtain ⟨a,ha,ht⟩ := (mem_filter.mp hx).2
    exact ⟨(a,_),mem_product.mpr ⟨ha,ht⟩,rfl⟩
  choose! w hw hw' using ex
  have hc : (bad H g).card ≤ S.card := by
    apply card_le_card_of_injOn w hw
    intro x hx y hy e
    obtain ⟨ha,ht⟩ := mem_product.mp (hw y hy)
    exact hg _ ha _ ht _ _ (e ▸ hw' x hx) (hw' y hy)
  simpa [S,card_product,u_size h] using hc

omit [Fintype F] in
private theorem safe (h : OddSubgroup H) {x y : F} (hx : ∀ a ∈ H, x-a*y ∉ U H)
    {b c : F} (hb : b ∈ H) (hc : c ∈ H) : b*x-c*y ∉ U H := by
  intro he
  have hi := u_mul h (h.inv _ hb) he
  rw [mul_sub,← mul_assoc,inv_mul_cancel₀ (h.nz _ hb),one_mul,← mul_assoc] at hi
  exact hx _ (h.mul _ (h.inv _ hb) _ hc) hi

private theorem safe_pair (h : OddSubgroup H) (g : Equiv.Perm F) (x : F)
    (hx : x ∉ bad H 1) (hy : g x ∉ bad H 1) (hz : x ∉ bad H g) :
    Free H (pair H g x) := by
  have rel {x : F} {f : Equiv.Perm F} (hn : x ∉ bad H f) : ∀ a ∈ H, x-a*f x ∉ U H :=
    fun a ha hh => hn (mem_filter.mpr ⟨mem_univ _,a,ha,hh⟩)
  intro b hb c hc
  obtain ⟨u,hu,y,hy',rfl⟩ := mem_mul.mp hb
  obtain ⟨v,hv,z,hz',rfl⟩ := mem_mul.mp hc
  simp only [mem_insert,mem_singleton] at hy' hz'
  rcases hy' with rfl|rfl <;> rcases hz' with rfl|rfl
  · exact safe h (rel hx) hu hv
  · exact safe h (rel hz) hu hv
  · intro hh
    exact safe h (rel hz) hv hu (by simpa using u_neg hh)
  · exact safe h (rel hy) hu hv

private theorem bad_linear (h : OddSubgroup H) (g : Equiv.Perm F) (r c : F)
    (hg : ∀ x, g x = r*x+c) (nh : ∀ a ∈ H, a*r = 1 → -(a*c) ∉ U H) :
    (bad H g).card ≤ H.card * (2*H.card) := by
  apply bad_bound h
  intro a ha t ht x y hx hy
  have e (z : F) : z-a*g z = (1-a*r)*z - a*c := by rw [hg]; ring
  rw [e] at hx hy
  by_cases he : a*r = 1
  · rw [he,sub_self,zero_mul,zero_sub] at hx
    exact (nh a ha he (hx.symm ▸ ht)).elim
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm he)) (sub_left_inj.mp (hx.trans hy.symm))

private theorem single (h : OddSubgroup H) (g : Equiv.Perm F) (n : ℕ)
    (hg : (bad H g).card ≤ H.card * (2*H.card))
    (hn : 2*cost H.card*n + 6*H.card^2 ≤ Fintype.card F) :
    (avoid H g univ).card * (2^bits H.card)^n ≤ (allowed H).card * (2^bits H.card-1)^n := by
  have hid : (bad H 1).card ≤ H.card * (2*H.card) := by
    apply bad_linear h _ 1 0 (by simp)
    intro a ha _
    rw [mul_zero,neg_zero,u_mem,neg_zero]
    exact fun he => h.nz _ (he.elim id id) rfl
  let S := bad H 1 ∪ (bad H 1).image g.symm ∪ bad H g
  have bound : S.card ≤ 6*H.card^2 := by
    calc
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hid (card_image_le.trans hid))) hg)
      _ = _ := by ring
  let T := (univ : Finset F) \ S
  have size : 2*cost H.card*n ≤ T.card := by
    have hi := le_card_sdiff S univ
    rw [card_univ] at hi
    unfold T
    omega
  have elig : ∀ x ∈ T, Free H (pair H g x) := by
    intro x hx
    have ht := (mem_sdiff.mp hx).2
    simp only [S,mem_union,not_or] at ht
    exact safe_pair h _ _ ht.1.1 (fun hh => ht.1.2 (mem_image.mpr ⟨_,hh,g.symm_apply_apply x⟩)) ht.2
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (savings h g n T elig size)
  intro A ha
  obtain ⟨ht,hf,hg'⟩ := mem_avoid.mp ha
  exact mem_avoid.mpr ⟨ht,hf,fun x _ => hg' x (mem_univ _)⟩

private def sumPerm (s : F) : Equiv.Perm F :=
  ⟨fun x => s-x,fun x => s-x,fun x => sub_sub_cancel s x,fun x => sub_sub_cancel s x⟩

private def diffPerm (d : F) : Equiv.Perm F :=
  ⟨fun x => x-d,fun x => x+d,fun x => sub_add_cancel x d,fun x => add_sub_cancel_right x d⟩

private theorem sum_bound (h : OddSubgroup H) (s : F) :
    (bad H (sumPerm s)).card ≤ H.card * (2*H.card) := by
  apply bad_linear h _ (-1) s
  · intro x; change s-x = _; ring
  intro a ha he
  have he' : a = -1 := by simpa using congrArg Neg.neg he
  exact (h.odd (he' ▸ ha)).elim

private theorem diff_bound (h : OddSubgroup H) {d : F} (hd : d ∉ U H) :
    (bad H (diffPerm d)).card ≤ H.card * (2*H.card) := by
  apply bad_linear h _ 1 (-d)
  · intro x; change x-d = _; ring
  intro a _ he
  rw [mul_one] at he
  simpa [he] using hd

theorem growth (h : OddSubgroup H) (n : ℕ) (hn : 2*cost H.card*n + 6*H.card^2 ≤ Fintype.card F) :
    (2^bits H.card)^n ≤ (allowed H).card * (2^bits H.card-1)^n := by
  have hh : ∅ ∈ avoid H (sumPerm 0) univ :=
    mem_avoid.mpr ⟨by simp [Stable],by simp [Free],by simp⟩
  exact le_trans (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,hh⟩))
    (single h _ n (sum_bound h 0) hn)

theorem concentration (h : OddSubgroup H) (n : ℕ)
    (hn : 2*cost H.card*n + 6*H.card^2 ≤ Fintype.card F) :
    ((allowed H).card - (complete H).card) * (2^bits H.card)^n ≤
      2*Fintype.card F * ((allowed H).card * (2^bits H.card-1)^n) := by
  let B (z : F) := avoid H (sumPerm z) univ ∪
    (if z ∈ U H then ∅ else avoid H (diffPerm z) univ)
  have hb : allowed H \ complete H ⊆ univ.biUnion B := by
    intro A hA
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hA
    obtain ⟨hs,hf⟩ := mem_allowed.mp ha
    by_contra hB
    apply hn
    refine mem_filter.mpr ⟨ha,?_,?_⟩
    · apply eq_univ_of_forall
      intro s
      by_contra hmiss
      apply hB
      refine mem_biUnion.mpr ⟨s,mem_univ _,mem_union_left _ (mem_avoid.mpr ⟨hs,hf,?_⟩)⟩
      intro x _ hx hy
      exact hmiss (mem_add.mpr ⟨_,hx,_,hy,show x+(s-x) = s by ring⟩)
    · intro d hd
      by_contra hmiss
      apply hB
      refine mem_biUnion.mpr ⟨d,mem_univ _,mem_union_right _ ?_⟩
      simp only [hd,ite_false]
      refine mem_avoid.mpr ⟨hs,hf,?_⟩
      intro x _ hx hy
      exact hmiss (mem_sub.mpr ⟨_,hx,_,hy,show x-(x-d) = d by ring⟩)
  let L := (allowed H).card * (2^bits H.card-1)^n
  let W : ℕ := (2^bits H.card)^n
  have size (z : F) : (B z).card * W ≤ 2*L := by
    have hv : (if z ∈ U H then ∅ else avoid H (diffPerm z) univ).card * W ≤ L := by
      split
      · simp
      · rename_i hz
        exact single h _ _ (diff_bound h hz) hn
    exact (Nat.mul_le_mul_right W (card_union_le _ _)).trans (by
      rw [Nat.add_mul,two_mul]
      exact Nat.add_le_add (single h _ _ (sum_bound h z) hn) hv)
  have hl := (card_le_card hb).trans (card_biUnion_le)
  rw [card_sdiff_of_subset (show complete H ⊆ allowed H from filter_subset _ _)] at hl
  calc
    _ ≤ (∑ z : F, (B z).card) * W := Nat.mul_le_mul_right _ hl
    _ = ∑ z : F, (B z).card * W := Finset.sum_mul _ _ _
    _ ≤ ∑ _z : F, 2*L := sum_le_sum fun z _ => size z
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,mul_comm _ 2]

omit [Fintype F] in
private theorem scale_inj {d : F} (hd : d ≠ 0) : Function.Injective (scale d) := by
  intro A B e
  exact image_injective (mul_right_injective₀ hd) e

omit [Fintype F] in
private theorem scale_stable (h : Stable H A) (d : F) : Stable H (scale d A) := by
  intro a ha y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,h _ ha _ hx,mul_left_comm _ _ _⟩

omit [Fintype F] in
private theorem u_neq (h : OddSubgroup H) {a : F} (ha : a ∈ U H) : a ≠ 0 := by
  rcases u_mem.mp ha with ha|ha
  · exact h.nz _ ha
  · exact fun e => h.nz _ ha (by simp [e])

omit [Fintype F] in
private theorem all_miss (h : OddSubgroup H) (ht : Stable H A) {d z : F}
    (hd : d ∉ A-A) (hz : z ∈ scale d (U H)) : z ∉ A-A := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  intro he
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp he
  have e : a⁻¹*x-a⁻¹*y = d := by
    rw [← mul_sub,hxy,mul_comm d,← mul_assoc,inv_mul_cancel₀ (u_neq h ha),one_mul]
  apply hd
  rcases u_mem.mp ha with ha|ha
  · exact mem_sub.mpr ⟨_,ht _ (h.inv _ ha) _ hx,_,ht _ (h.inv _ ha) _ hy,e⟩
  · exact mem_sub.mpr ⟨_,ht _ (h.inv _ ha) _ hy,_,ht _ (h.inv _ ha) _ hx,by
      rw [inv_neg,neg_mul,neg_mul,neg_sub_neg,e]⟩

private theorem normal (h : OddSubgroup H) {d : F} (hd : d ≠ 0)
    (ht : Stable H A) (hm : d ∉ A-A) : scale d⁻¹ A ∈ allowed H := by
  refine mem_allowed.mpr ⟨scale_stable ht _,?_⟩
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hz : x-y ∈ scale d (U H) := mem_image.mpr ⟨_,he,by
    rw [← mul_sub,← mul_assoc,mul_inv_cancel₀ hd,one_mul]⟩
  exact all_miss h ht hm hz (mem_sub.mpr ⟨_,hx,_,hy,rfl⟩)

private theorem upper (h : OddSubgroup H) :
    (winners H).card * (2*H.card) ≤ (Fintype.card F-1) * (allowed H).card := by
  let D := (univ : Finset F).erase 0
  have he : D.card = Fintype.card F-1 := by simp [D]
  rw [← he]
  apply card_mul_le_card_mul (fun (A : Finset F) (d : F) => d ∉ A-A)
  · intro A ha
    obtain ⟨ht,hw⟩ := (mem_filter.mp ha).2
    have hex : ∃ d, d ∉ A-A := by
      by_contra! he
      rw [eq_univ_of_forall he,card_univ] at hw
      exact (not_lt_of_ge (card_le_univ _)) hw
    obtain ⟨d,hd⟩ := hex
    have hn : d ≠ 0 := by
      rintro rfl
      obtain ⟨s,hs⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hw)
      obtain ⟨x,hx,_⟩ := mem_add.mp hs
      exact hd (mem_sub.mpr ⟨_,hx,_,hx,sub_self _⟩)
    have hz : (scale d (U H)).card = 2*H.card := by
      rw [scale,card_image_of_injective _ (mul_right_injective₀ hn),u_size h]
    rw [← hz]
    apply card_le_card
    intro z hz
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,all_miss h ht hd hz⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mul_ne_zero hn (u_neq h ha)
  · intro d hd
    have hn := (mem_erase.mp hd).1
    apply card_le_card_of_injOn (scale d⁻¹) _ (scale_inj (inv_ne_zero hn)).injOn
    intro A hA
    obtain ⟨ha,hm⟩ := mem_filter.mp hA
    exact normal h hn (mem_filter.mp ha).2.1 hm

private theorem scaled (h : OddSubgroup H) (ht : Stable H A) (hf : Free H A)
    (he : Exact H A) (hr : Rigid H A) {d : F} (hd : d ≠ 0) :
    scale d A ∈ typical H ∧ d ∉ scale d A - scale d A := by
  let B := scale d A
  have hs : B+B = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : d⁻¹*z ∈ A+A := by rw [he.1]; simp
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨_,mem_image.mpr ⟨_,hx,rfl⟩,_,mem_image.mpr ⟨_,hy,rfl⟩,by
      rw [← mul_add,hxy,← mul_assoc,mul_inv_cancel₀ hd,one_mul]⟩
  have miss (z : F) : z ∉ B-B ↔ z ∈ scale d (U H) := by
    constructor
    · intro hm
      have hz : d⁻¹*z ∈ U H := by
        by_contra hn
        obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp (he.2 _ hn)
        apply hm
        exact mem_sub.mpr ⟨_,mem_image.mpr ⟨_,hx,rfl⟩,_,mem_image.mpr ⟨_,hy,rfl⟩,by
          rw [← mul_sub,hxy,← mul_assoc,mul_inv_cancel₀ hd,one_mul]⟩
      exact mem_image.mpr ⟨_,hz,by rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]⟩
    · intro hz hm
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp hm
      obtain ⟨s,hsx,rfl⟩ := mem_image.mp hx
      obtain ⟨t,hty,rfl⟩ := mem_image.mp hy
      rw [← mul_sub] at hxy
      exact hf _ hsx _ hty (by rw [mul_left_cancel₀ hd hxy]; exact ha)
  have hm : d ∉ B-B := (miss d).mpr (mem_image.mpr ⟨1,u_mem.mpr (.inl h.one),mul_one _⟩)
  have hw : (B-B).card < (B+B).card := by
    rw [hs]
    exact card_lt_card ⟨subset_univ _,fun e => hm (e (mem_univ _))⟩
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,scale_stable ht _,hw⟩,hs,?_,d,hd,miss⟩,hm⟩
  intro a b ha
  constructor
  · intro hh
    have e : a ∈ H ∧ d⁻¹*b = 0 := by
      apply (hr a _ ha).mp
      intro x hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp (hh _ (mem_image.mpr ⟨_,hx,rfl⟩))
      have heq : a*x+d⁻¹*b = y := by
        apply mul_left_cancel₀ hd
        rw [mul_add,← mul_assoc d d⁻¹,mul_inv_cancel₀ hd,one_mul,eq,mul_left_comm d a x]
      rwa [heq]
    exact ⟨e.1,(mul_eq_zero.mp e.2).resolve_left (inv_ne_zero hd)⟩
  · rintro ⟨haha,rfl⟩ x hx
    simpa using scale_stable ht d a haha x hx

private theorem lower {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)} (h : OddSubgroup H) :
    (p-1) * (complete H).card ≤ (typical H).card * (2*H.card) := by
  let D := (univ : Finset (ZMod p)).erase 0
  have he : D.card = p-1 := by simp [D,ZMod.card]
  rw [← he]
  apply card_mul_le_card_mul (fun (d : ZMod p) (A : Finset (ZMod p)) => d ∉ A-A)
  · intro d hd
    have hn := (mem_erase.mp hd).1
    apply card_le_card_of_injOn (scale d) _ (scale_inj hn).injOn
    intro A hA
    obtain ⟨ha,he⟩ := mem_filter.mp hA
    obtain ⟨ht,hf⟩ := mem_allowed.mp ha
    exact mem_filter.mpr (scaled h ht hf he (stabilizer h ht hf he) hn)
  · intro A hA
    obtain ⟨d,hd,hz⟩ := (mem_filter.mp hA).2.2.2
    have hs : (scale d (U H)).card = 2*H.card := by
      rw [scale,card_image_of_injective _ (mul_right_injective₀ hd),u_size h]
    rw [← hs]
    apply card_le_card
    intro z he
    exact (hz z).mp (mem_filter.mp he).2

theorem result : Claim := by
  intro p hp H h n hn I V W
  have hs : 2*cost H.card*n + 6*H.card^2 ≤ Fintype.card (ZMod p) := by
    rwa [ZMod.card]
  have hc := concentration h n hs
  have hu := upper h
  rw [ZMod.card] at hu hc
  refine ⟨growth h n hs,hc,card_le_card (filter_subset _ _),hu,?_⟩
  calc
    _ ≤ (V - (p-1)*(complete H).card)*W^n :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (lower h) _)
    _ = (p-1) * ((I - (complete H).card) * W^n) := by rw [← mul_assoc,Nat.mul_sub]
    _ ≤ (p-1) * (2*p*(I*(W-1)^n)) := Nat.mul_le_mul_left _ hc
    _ = _ := by unfold V; ring

#print axioms result

end PrescribedStabilizers

namespace PrimeSymmetry
open scoped Fin.CommRing Pointwise
open Finset
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

private abbrev Cell (p : ℕ) := List (Fin p)
private abbrev Blocks (p : ℕ) := List (Cell p)

private def enc (l : Cell p) : ℕ := l.foldr (fun x m => (2^x.val) ||| m) 0

private def cross (f : Fin p → Fin p → Fin p) (a b : Cell p) : ℕ :=
  enc (a.flatMap (fun x => b.map (f x)))

private def against (f : Fin p → Fin p → Fin p) (a : Cell p) (B : Blocks p) : ℕ :=
  B.foldr (fun b m => cross f a b ||| m) 0

private def size (p m : ℕ) : ℕ := ((List.finRange p).filter (fun x => m.testBit x.val)).length

private def visit (A : Blocks p) (s d : ℕ) : Blocks p → ℕ
  | [] => if d == 2^p-1 then 0 else if size p d < size p s then 1 else 0
  | b :: B =>
    if d == 2^p-1 then 0 else
    visit A s d B + visit (b::A) (s ||| against (· + ·) b (b::A))
      (d ||| against (· - ·) b (b::A) ||| against (fun x y => y-x) b A) B

private abbrev Win (p : ℕ) [NeZero p] :=
  {A : Finset (Fin p) // (A - A).card < (A + A).card}

private def move (u : Fin p) (X : Finset (Fin p)) := X.image (u * ·)

private theorem move_inj {u : Fin p} {k : ℕ} (h : u^(k+1) = 1) :
    Function.Injective (u * ·) := by
  intro a b e
  have h' := congrArg (fun x => u^k * x) e
  simpa [← mul_assoc,← pow_succ,h] using h'

private theorem move_win {u : Fin p} (h : Function.Injective (u * ·)) (A : Win p) :
    (move u A - move u A).card < (move u A + move u A).card := by
  have f : move u A - move u A = move u (A.val - A.val) := by
    ext x
    simp only [move,mem_sub, mem_image]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨y-z,⟨y,hy,z,hz,rfl⟩,mul_sub _ _ _⟩
    · rintro ⟨_,⟨y,hy,z,hz,rfl⟩,rfl⟩
      exact ⟨u*y,⟨y,hy,rfl⟩,u*z,⟨z,hz,rfl⟩,(mul_sub _ _ _).symm⟩
  have g : move u A + move u A = move u (A.val + A.val) := by
    ext x
    simp only [move,mem_add,mem_image]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨y+z,⟨y,hy,z,hz,rfl⟩,mul_add _ _ _⟩
    · rintro ⟨_,⟨y,hy,z,hz,rfl⟩,rfl⟩
      exact ⟨u*y,⟨y,hy,rfl⟩,u*z,⟨z,hz,rfl⟩,(mul_add _ _ _).symm⟩
  rw [f,g,move,move,card_image_of_injective _ h,card_image_of_injective _ h]
  exact A.property

private def family (u : Fin p) (X Y : Finset (Fin p)) : Finset (Finset (Fin p)) :=
  univ.filter (fun A => (A-A).card < (A+A).card ∧ move u A = A ∧ X ⊆ A ∧ A ⊆ X ∪ Y)

private theorem orbit {u : Fin p} {k : ℕ} [Fact (k+1).Prime] (hu : u^(k+1) = 1) :
    M p ≡ (family u ∅ univ).card [MOD k+1] := by
  let f : Win p → Win p := fun A => ⟨move u A,move_win (move_inj hu) A⟩
  have it (n : ℕ) (A : Win p) : (f^[n] A).val = move (u^n) A := by
    induction n with
    | zero => simp [move]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change move u (f^[n] A).val = _
      rw [ih]
      simp [move, image_image, Function.comp_def, pow_succ', mul_assoc]
  have hid : f^[(k+1)^1] = id := by
    rw [pow_one]
    funext A
    apply Subtype.ext
    rw [it,hu]
    simp [move]
  have h := Equiv.Perm.card_fixedPoints_modEq hid
  let e : ↥(Function.fixedPoints f) ≃ ↥(family u ∅ univ) :=
    { toFun := fun A => ⟨A.val.val, by
        have hh : move u A.val.val = A.val.val := congrArg Subtype.val (show f A.val = A.val from A.property)
        simp [family,A.val.property,hh]⟩
      invFun := fun A => by
        have hh := A.property
        simp [family] at hh
        exact ⟨⟨A.val,hh.1⟩,show f _ = _ from Subtype.ext hh.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe] at h
  exact h

private def bits (p m : ℕ) : Finset (Fin p) := univ.filter fun x => m.testBit x.val

private def pool (B : Blocks p) := B.flatten.toFinset

private theorem size_eq (p m : ℕ) : size p m = (bits p m).card := by
  rw [size,← List.toFinset_card_of_nodup ((List.nodup_finRange p).filter _)]
  simp [bits]

omit [NeZero p] in
private theorem bit_or (a b : ℕ) : bits p (a ||| b) = bits p a ∪ bits p b := by
  ext; simp [bits,Nat.testBit_or]

omit [NeZero p] in
private theorem bit_zero : bits p 0 = ∅ := by ext; simp [bits]

omit [NeZero p] in
private theorem bit_full : bits p (2^p-1) = univ := by
  ext i; simp [bits,Nat.testBit_two_pow_sub_one]

omit [NeZero p] in
private theorem enc_ok (l : Cell p) : bits p (enc l) = l.toFinset := by
  induction l with
  | nil => exact bit_zero
  | cons x l ih =>
    change bits p (2^x.val ||| enc l) = _
    rw [bit_or,ih]
    ext i; simp [bits,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

private theorem against_ok (f : Fin p → Fin p → Fin p) (a : Cell p) (B : Blocks p)
    (x : Fin p) : x ∈ bits p (against f a B) ↔
    ∃ y ∈ a, ∃ z ∈ pool B, f y z = x := by
  induction B with
  | nil => simp [against,pool,bits]
  | cons b B ih =>
    change x ∈ bits p (cross f a b ||| against f a B) ↔ _
    rw [bit_or,mem_union,ih,cross,enc_ok]
    simp only [List.mem_toFinset,List.mem_flatMap,List.mem_map,pool,List.flatten_cons,List.mem_append]
    constructor
    · rintro (⟨y,hy,z,hz,h⟩ | ⟨y,hy,z,hz,h⟩)
      · exact ⟨y,hy,z,.inl hz,h⟩
      · exact ⟨y,hy,z,.inr hz,h⟩
    · rintro ⟨y,hy,z,hz|hz,h⟩
      · exact .inl ⟨y,hy,z,hz,h⟩
      · exact .inr ⟨y,hy,z,hz,h⟩

omit [NeZero p] in
private theorem pool_cons (a : Cell p) (B : Blocks p) :
    pool (a::B) = a.toFinset ∪ pool B := by simp [pool]

private theorem next_s {s : ℕ} {A : Blocks p} (h : bits p s = pool A + pool A)
    (b : Cell p) :
    bits p (s ||| against (· + ·) b (b::A)) = pool (b::A) + pool (b::A) := by
  rw [bit_or,h]
  ext x
  simp only [mem_union,mem_add,against_ok,pool_cons,List.mem_toFinset]
  constructor
  · rintro (⟨y,hy,z,hz,rfl⟩|⟨y,hy,z,hz,rfl⟩)
    · exact ⟨y,.inr hy,z,.inr hz,rfl⟩
    · exact ⟨y,.inl hy,z,hz,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    rcases hy with hy|hy
    · exact .inr ⟨y,hy,z,hz,rfl⟩
    rcases hz with hz|hz
    · exact .inr ⟨z,hz,y,.inr hy,add_comm _ _⟩
    · exact .inl ⟨y,hy,z,hz,rfl⟩

private theorem next_d {d : ℕ} {A : Blocks p} (h : bits p d = pool A - pool A)
    (b : Cell p) :
    bits p (d ||| against (· - ·) b (b::A) ||| against (fun x y => y-x) b A) =
    pool (b::A) - pool (b::A) := by
  rw [bit_or,bit_or,h]
  ext x
  simp only [mem_union,mem_sub,against_ok,pool_cons,List.mem_toFinset]
  constructor
  · rintro ((⟨y,hy,z,hz,rfl⟩|⟨y,hy,z,hz,rfl⟩)|⟨y,hy,z,hz,rfl⟩)
    · exact ⟨y,.inr hy,z,.inr hz,rfl⟩
    · exact ⟨y,.inl hy,z,hz,rfl⟩
    · exact ⟨z,.inr hz,y,.inl hy,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    rcases hy with hy|hy
    · exact .inl (.inr ⟨y,hy,z,hz,rfl⟩)
    rcases hz with hz|hz
    · exact .inr ⟨z,hz,y,hy,rfl⟩
    · exact .inl (.inl ⟨y,hy,z,hz,rfl⟩)

private def check (u : Fin p) (k : ℕ) (b : Cell p) : Bool :=
  !b.isEmpty && b.all (fun x => decide (u*x ∈ b) &&
    b.all (fun y => (List.range k).any (fun i => decide (u^i * x = y))))

omit [NeZero p] in
private theorem closed {u : Fin p} {X : Finset (Fin p)} (hf : move u X = X)
    {x : Fin p} (hx : x ∈ X) : u*x ∈ X :=
  hf ▸ (show u*x ∈ move u X from mem_image.mpr ⟨x,hx,rfl⟩)

private theorem whole {u : Fin p} {X : Finset (Fin p)} (hf : move u X = X)
    {b : Cell p} {k : ℕ} (hb : check u k b = true)
    {x : Fin p} (hx : x ∈ b) (hx' : x ∈ X) : b.toFinset ⊆ X := by
  have hi (n : ℕ) : u^n * x ∈ X := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact closed hf ih
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hb
  intro y hy
  obtain ⟨i,_,rfl⟩ := (hb.2 x hx).2 y (List.mem_toFinset.mp hy)
  exact hi i

private theorem split_count {u : Fin p} {k : ℕ} {b : Cell p}
    (hb : check u k b = true) {X Y : Finset (Fin p)}
    (hx : ∀ x ∈ b, x ∉ X) (hy : ∀ x ∈ b, x ∉ Y) :
    (family u X (b.toFinset ∪ Y)).card =
      (family u X Y).card + (family u (b.toFinset ∪ X) Y).card := by
  let S := family u X (b.toFinset ∪ Y)
  let P := fun Z : Finset (Fin p) => b.toFinset ⊆ Z
  have e₁ : S.filter P = family u (b.toFinset ∪ X) Y := by
    ext Z
    simp only [S,family,mem_filter,mem_univ,true_and,P,union_subset_iff]
    rw [← union_assoc,union_comm X]
    tauto
  have e₂ : S.filter (fun Z => ¬P Z) = family u X Y := by
    ext Z
    simp only [S,family,mem_filter,mem_univ,true_and,P]
    constructor
    · rintro ⟨⟨hw,hf,hX,hZ⟩,h⟩
      refine ⟨hw,hf,hX,?_⟩
      intro x hx'
      rcases mem_union.mp (hZ hx') with a|a
      · exact mem_union_left _ a
      rcases mem_union.mp a with c|d
      · exact (h (whole hf hb (List.mem_toFinset.mp c) hx')).elim
      · exact mem_union_right _ d
    · rintro ⟨hw,hf,hX,hZ⟩
      refine ⟨⟨hw,hf,hX,hZ.trans (union_subset_union_right subset_union_right)⟩,?_⟩
      intro h
      cases b with
      | nil => simp [check] at hb
      | cons x xs =>
        have hh := hZ (h (List.mem_toFinset.mpr (List.mem_cons_self ..)))
        exact (mem_union.mp hh).elim (hx x (List.mem_cons_self ..)) (hy x (List.mem_cons_self ..))
  rw [← e₁,← e₂,add_comm,card_filter_add_card_filter_not]

private theorem count_ok {u : Fin p} {k : ℕ} (hu : Function.Injective (u * ·))
    (B A : Blocks p) (s d : ℕ)
    (ht : ∀ b ∈ B, check u k b = true)
    (hn : B.flatten.Nodup) (hx : ∀ x ∈ pool B, x ∉ pool A)
    (hf : move u (pool A) = pool A)
    (hs : bits p s = pool A + pool A) (hd : bits p d = pool A - pool A) :
    visit A s d B = (family u (pool A) (pool B)).card := by
  induction B generalizing A s d with
  | nil =>
    have he : pool ([] : Blocks p) = ∅ := rfl
    rw [he,visit,size_eq,size_eq]
    by_cases h : d = 2^p-1
    · have hh : ¬(pool A - pool A).card < (pool A + pool A).card := by
        rw [← hd,h,bit_full,card_univ]; exact not_lt_of_ge (card_le_univ _)
      have h0 : family u (pool A) ∅ = ∅ := by
        ext Z
        simp only [family,mem_filter,mem_univ,true_and,union_empty,notMem_empty,iff_false]
        rintro ⟨hw,_,h1,h2⟩
        exact hh ((Subset.antisymm h2 h1) ▸ hw)
      simp [h,h0]
    · simp only [beq_iff_eq,h,ite_false,hs,hd]
      split
      · rename_i hw
        have e : family u (pool A) ∅ = {pool A} := by
          ext Z
          simp only [family,mem_filter,mem_univ,true_and,union_empty,mem_singleton]
          exact ⟨fun hh => Subset.antisymm hh.2.2.2 hh.2.2.1,by rintro rfl; exact ⟨hw,hf,Subset.rfl,Subset.rfl⟩⟩
        rw [e,card_singleton]
      · rename_i hw
        symm
        apply card_eq_zero.mpr
        ext Z
        simp only [family,mem_filter,mem_univ,true_and,union_empty,notMem_empty,iff_false]
        rintro ⟨ha,_,h1,h2⟩
        exact hw ((Subset.antisymm h2 h1) ▸ ha)
  | cons b B ih =>
    rw [visit]
    split
    · rename_i he
      have e := beq_iff_eq.mp he
      symm
      apply card_eq_zero.mpr
      ext Z
      simp only [family,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨hw,_,hX,_⟩
      have hl := card_le_card (sub_subset_sub hX hX)
      rw [← hd,e,bit_full,card_univ] at hl
      exact (not_lt_of_ge (hl.trans' (card_le_univ (Z+Z)))) hw
    · have hb := ht b (List.mem_cons_self ..)
      have ht' : ∀ a ∈ B, check u k a = true := fun a ha => ht a (List.mem_cons_of_mem _ ha)
      rw [List.flatten_cons] at hn
      obtain ⟨_,hh,he⟩ := List.nodup_append.mp hn
      rw [pool_cons] at hx ⊢
      have h1 : ∀ x ∈ b, x ∉ pool A := fun x h => hx x (mem_union_left _ (List.mem_toFinset.mpr h))
      have h2 : ∀ x ∈ b, x ∉ pool B := fun x h h' => he x h x (List.mem_toFinset.mp h') rfl
      have hy : ∀ x ∈ pool B, x ∉ pool A := fun x h => hx x (mem_union_right _ h)
      have hz : ∀ x ∈ pool B, x ∉ pool (b::A) := by
        rw [pool_cons]
        exact fun x h h' => (mem_union.mp h').elim
          (fun t => h2 x (List.mem_toFinset.mp t) h) (hy x h)
      have hfix : move u (pool (b::A)) = pool (b::A) := by
        apply eq_of_subset_of_card_le _ (by rw [move,card_image_of_injective _ hu])
        rw [pool_cons,move,image_union,show (pool A).image (u * ·) = pool A from hf]
        apply union_subset
        · apply image_subset_iff.mpr
          intro x hx
          simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
          exact mem_union_left _ (List.mem_toFinset.mpr (hb.2 x (List.mem_toFinset.mp hx)).1)
        · exact subset_union_right
      rw [split_count hb h1 h2,ih A s d ht' hh hy hf hs hd,
        ih (b::A) _ _ ht' hh hz hfix (next_s hs b) (next_d hd b),pool_cons]

private theorem certifySucc {u : Fin p} {k w : ℕ} [Fact (k+1).Prime]
    (hu : u^(k+1) = 1) (B : Blocks p)
    (checkB : B.all (check u (k+1)) = true)
    (hn : B.flatten.Nodup) (hlen : B.flatten.length = p)
    (hv : visit [] 0 0 B = w) : M p % (k+1) = w % (k+1) := by
  have hf : pool B = univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [pool,List.toFinset_card_of_nodup hn,hlen,card_univ,Fintype.card_fin]
  have h := count_ok (k:=k+1) (move_inj hu) B [] 0 0 (List.all_eq_true.mp checkB) hn
    (by simp [pool]) (by simp [pool,move]) (by simp [pool,bit_zero]) (by simp [pool,bit_zero])
  rw [hv,hf,show pool ([] : Blocks p) = ∅ from rfl] at h
  rw [h]
  exact orbit hu

omit [NeZero p] in
private theorem fork {A : Blocks p} {s d a b : ℕ} {X : Cell p} {B : Blocks p}
    (h : d ≠ 2^p - 1)
    (hl : visit A s d B = a)
    (hr : visit (X::A) (s ||| against (· + ·) X (X::A))
      (d ||| against (· - ·) X (X::A) ||| against (fun x y => y-x) X A) B = b) :
    visit A s d (X::B) = a+b := by
  simp [visit,h,hl,hr]

set_option maxHeartbeats 2000000

private theorem certify {u : Fin p} {k w : ℕ} [h : Fact k.Prime]
    (hu : u^k = 1) (B : Blocks p)
    (checkB : B.all (check u k) = true)
    (hn : B.flatten.Nodup) (hlen : B.flatten.length = p)
    (hv : visit [] 0 0 B = w) : M p % k = w % k := by
  cases k with
  | zero => exact absurd h.out (by decide)
  | succ k => exact certifySucc hu B checkB hn hlen hv

private def cells43 : Blocks 43 := [
  [0],
  [1, 6, 36],
  [2, 12, 29],
  [3, 18, 22],
  [4, 15, 24],
  [5, 8, 30],
  [7, 37, 42],
  [9, 11, 23],
  [10, 16, 17],
  [13, 35, 38],
  [14, 31, 41],
  [19, 28, 39],
  [20, 32, 34],
  [21, 25, 40],
  [26, 27, 33]]

private theorem fixed43 : visit [] 0 0 cells43 = 14 := by decide +kernel

private theorem mod43 : M 43 % 3 = 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := certify (u:=(6 : Fin 43)) (k:=3) (w:=14) (by decide +kernel) cells43
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fixed43
  exact Eq.trans hc (show (14 : ℕ) % 3 = 2 from rfl)

private def cells71 : Blocks 71 := [
  [0],
  [1, 5, 25, 54, 57],
  [2, 10, 37, 43, 50],
  [3, 4, 15, 20, 29],
  [6, 8, 30, 40, 58],
  [7, 23, 33, 35, 44],
  [9, 12, 16, 45, 60],
  [11, 26, 55, 59, 62],
  [13, 31, 41, 63, 65],
  [14, 17, 46, 66, 70],
  [18, 19, 24, 32, 49],
  [21, 28, 34, 61, 69],
  [22, 39, 47, 52, 53],
  [27, 36, 38, 48, 64],
  [42, 51, 56, 67, 68]]

private theorem fixed71 : visit [] 0 0 cells71 = 42 := by decide +kernel

private theorem mod71 : M 71 % 5 = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc := certify (u:=(5 : Fin 71)) (k:=5) (w:=42) (by decide +kernel) cells71
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fixed71
  exact Eq.trans hc (show (42 : ℕ) % 5 = 2 from rfl)

-- Split the search at 67 into smaller kernel reductions.
private def c0 : Cell 67 := [0]
private def c1 : Cell 67 := [1, 29, 37]
private def c2 : Cell 67 := [2, 7, 58]
private def c3 : Cell 67 := [3, 20, 44]
private def c4 : Cell 67 := [4, 14, 49]
private def c5 : Cell 67 := [5, 11, 51]
private def c6 : Cell 67 := [6, 21, 40]
private def c7 : Cell 67 := [8, 28, 31]
private def c8 : Cell 67 := [9, 60, 65]
private def c9 : Cell 67 := [10, 22, 35]
private def c10 : Cell 67 := [12, 13, 42]
private def c11 : Cell 67 := [15, 19, 33]
private def c12 : Cell 67 := [16, 56, 62]
private def c13 : Cell 67 := [17, 24, 26]
private def c14 : Cell 67 := [18, 53, 63]
private def c15 : Cell 67 := [23, 47, 64]
private def c16 : Cell 67 := [25, 54, 55]
private def c17 : Cell 67 := [27, 46, 61]
private def c18 : Cell 67 := [30, 38, 66]
private def c19 : Cell 67 := [32, 45, 57]
private def c20 : Cell 67 := [34, 48, 52]
private def c21 : Cell 67 := [36, 39, 59]
private def c22 : Cell 67 := [41, 43, 50]

private def rest0 : Blocks 67 := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest1 : Blocks 67 := [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest2 : Blocks 67 := [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest3 : Blocks 67 := [c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest4 : Blocks 67 := [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest5 : Blocks 67 := [c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest6 : Blocks 67 := [c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest7 : Blocks 67 := [c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest8 : Blocks 67 := [c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest9 : Blocks 67 := [c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest10 : Blocks 67 := [c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]
private def rest11 : Blocks 67 := [c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22]

private theorem branch12 : visit [] 0 0 rest11 = 2 := by decide +kernel

private theorem branch13 : visit [c10] 54043195646017536 73786976708765679619 rest11 = 5 := by decide +kernel

private theorem branch11 : visit [] 0 0 rest10 = 7 :=
  fork (A := []) (X := c10) (B := rest11) (s := 0) (d := 0)
    (a := 2) (b := 5) (by decide +kernel) branch12 branch13

private theorem branch14 : visit [c9] 144167968930005000 54047593608523777 rest10 = 5 := by decide +kernel

private theorem branch10 : visit [] 0 0 rest9 = 12 :=
  fork (A := []) (X := c9) (B := rest10) (s := 0) (d := 0)
    (a := 7) (b := 5) (by decide +kernel) branch11 branch14

private theorem branch15 : visit [c8] 9520609612261490820 4685995412279068705 rest9 = 4 := by decide +kernel

private theorem branch9 : visit [] 0 0 rest8 = 16 :=
  fork (A := []) (X := c8) (B := rest9) (s := 0) (d := 0)
    (a := 12) (b := 4) (by decide +kernel) branch10 branch15

private theorem branch16 : visit [c7] 5260204983244095488 18446902403393388553 rest8 = 11 := by decide +kernel

private theorem branch8 : visit [] 0 0 rest7 = 27 :=
  fork (A := []) (X := c7) (B := rest8) (s := 0) (d := 0)
    (a := 16) (b := 11) (by decide +kernel) branch9 branch16

private theorem branch18 : visit [c6] 2305917776138612736 4785100374441985 rest8 = 7 := by decide +kernel

private theorem branch19 : visit [c7, c6] 7571470939095920658 56984525536660862605 rest8 = 9 := by decide +kernel

private theorem branch17 : visit [c6] 2305917776138612736 4785100374441985 rest7 = 16 :=
  fork (A := [c6]) (X := c7) (B := rest8) (s := 2305917776138612736) (d := 4785100374441985)
    (a := 7) (b := 9) (by decide +kernel) branch18 branch19

private theorem branch7 : visit [] 0 0 rest6 = 43 :=
  fork (A := []) (X := c6) (B := rest7) (s := 0) (d := 0)
    (a := 27) (b := 16) (by decide +kernel) branch8 branch17

private theorem branch22 : visit [c5] 4683743646829315072 2305914477605814337 rest8 = 11 := by decide +kernel

private theorem branch23 : visit [c7, c5] 5260209424245044224 20753953776106340425 rest8 = 2 := by decide +kernel

private theorem branch21 : visit [c5] 4683743646829315072 2305914477605814337 rest7 = 13 :=
  fork (A := [c5]) (X := c7) (B := rest8) (s := 4683743646829315072) (d := 2305914477605814337)
    (a := 11) (b := 2) (by decide +kernel) branch22 branch23

private theorem branch24 : visit [c6, c5] 7136063599608544288 80927822110131850339 rest7 = 3 := by decide +kernel

private theorem branch20 : visit [c5] 4683743646829315072 2305914477605814337 rest6 = 16 :=
  fork (A := [c5]) (X := c6) (B := rest7) (s := 4683743646829315072) (d := 2305914477605814337)
    (a := 13) (b := 3) (by decide +kernel) branch21 branch24

private theorem branch6 : visit [] 0 0 rest5 = 59 :=
  fork (A := []) (X := c5) (B := rest6) (s := 0) (d := 0)
    (a := 43) (b := 16) (by decide +kernel) branch7 branch20

private theorem branch28 : visit [c4] 9232379238525698304 144150411106845697 rest8 = 6 := by decide +kernel

private theorem branch29 : visit [c7, c4] 14636739030923162880 30131046373276402777 rest8 = 2 := by decide +kernel

private theorem branch27 : visit [c4] 9232379238525698304 144150411106845697 rest7 = 8 :=
  fork (A := [c4]) (X := c7) (B := rest8) (s := 9232379238525698304) (d := 144150411106845697)
    (a := 6) (b := 2) (by decide +kernel) branch28 branch29

private theorem branch30 : visit [c6, c4] 11592357836777338120 39061173807960721285 rest7 = 2 := by decide +kernel

private theorem branch26 : visit [c4] 9232379238525698304 144150411106845697 rest6 = 10 :=
  fork (A := [c4]) (X := c6) (B := rest7) (s := 9232379238525698304) (d := 144150411106845697)
    (a := 8) (b := 2) (by decide +kernel) branch27 branch30

private theorem branch31 : visit [c5, c4] 52016575741533456128 133018584029049390799 rest6 = 7 := by decide +kernel

private theorem branch25 : visit [c4] 9232379238525698304 144150411106845697 rest5 = 17 :=
  fork (A := [c4]) (X := c5) (B := rest6) (s := 9232379238525698304) (d := 144150411106845697)
    (a := 10) (b := 7) (by decide +kernel) branch26 branch31

private theorem branch5 : visit [] 0 0 rest4 = 76 :=
  fork (A := []) (X := c4) (B := rest5) (s := 0) (d := 0)
    (a := 59) (b := 17) (by decide +kernel) branch6 branch25

private theorem branch35 : visit [c3] 18446885910720020544 1136895107137537 rest7 = 11 := by decide +kernel

private theorem branch36 : visit [c6, c3] 58800350233991721536 101472743293703864347 rest7 = 0 := by decide +kernel

private theorem branch34 : visit [c3] 18446885910720020544 1136895107137537 rest6 = 11 :=
  fork (A := [c3]) (X := c6) (B := rest7) (s := 18446885910720020544) (d := 1136895107137537)
    (a := 11) (b := 0) (by decide +kernel) branch35 branch36

private theorem branch37 : visit [c5, c3] 23185235705480693072 41222937874459689925 rest6 = 1 := by decide +kernel

private theorem branch33 : visit [c3] 18446885910720020544 1136895107137537 rest5 = 12 :=
  fork (A := [c3]) (X := c5) (B := rest6) (s := 18446885910720020544) (d := 1136895107137537)
    (a := 11) (b := 1) (by decide +kernel) branch34 branch37

private theorem branch38 : visit [c4, c3] 27972280617265398212 80924173904864545891 rest5 = 12 := by decide +kernel

private theorem branch32 : visit [c3] 18446885910720020544 1136895107137537 rest4 = 24 :=
  fork (A := [c3]) (X := c4) (B := rest5) (s := 18446885910720020544) (d := 1136895107137537)
    (a := 12) (b := 12) (by decide +kernel) branch33 branch38

private theorem branch4 : visit [] 0 0 rest3 = 100 :=
  fork (A := []) (X := c3) (B := rest4) (s := 0) (d := 0)
    (a := 76) (b := 24) (by decide +kernel) branch5 branch32

private theorem branch43 : visit [c2] 38046972601979388432 4685995412279068705 rest7 = 17 := by decide +kernel

private theorem branch44 : visit [c6, c2] 58799775191740216080 87710699407482406963 rest7 = 7 := by decide +kernel

private theorem branch42 : visit [c2] 38046972601979388432 4685995412279068705 rest6 = 24 :=
  fork (A := [c2]) (X := c6) (B := rest7) (s := 38046972601979388432) (d := 4685995412279068705)
    (a := 17) (b := 7) (by decide +kernel) branch43 branch44

private theorem branch45 : visit [c5, c2] 52251330259116717716 73006394507519150845 rest6 = 1 := by decide +kernel

private theorem branch41 : visit [c2] 38046972601979388432 4685995412279068705 rest5 = 25 :=
  fork (A := [c2]) (X := c5) (B := rest6) (s := 38046972601979388432) (d := 4685995412279068705)
    (a := 24) (b := 1) (by decide +kernel) branch42 branch45

private theorem branch46 : visit [c4, c2] 51965348352297880432 61665735848565489325 rest5 = 3 := by decide +kernel

private theorem branch40 : visit [c2] 38046972601979388432 4685995412279068705 rest4 = 28 :=
  fork (A := [c2]) (X := c4) (B := rest5) (s := 38046972601979388432) (d := 4685995412279068705)
    (a := 25) (b := 3) (by decide +kernel) branch41 branch46

private theorem branch47 : visit [c3, c2] 58802023724969119344 87761098795823626291 rest4 = 8 := by decide +kernel

private theorem branch39 : visit [c2] 38046972601979388432 4685995412279068705 rest3 = 36 :=
  fork (A := [c2]) (X := c3) (B := rest4) (s := 38046972601979388432) (d := 4685995412279068705)
    (a := 28) (b := 8) (by decide +kernel) branch40 branch47

private theorem branch3 : visit [] 0 0 rest2 = 136 :=
  fork (A := []) (X := c2) (B := rest3) (s := 0) (d := 0)
    (a := 100) (b := 36) (by decide +kernel) branch4 branch39

private theorem branch53 : visit [c1] 74075206946941567108 576461373194633473 rest7 = 11 := by decide +kernel

private theorem branch54 : visit [c6, c1] 76382261652467233924 23714144289241532713 rest7 = 5 := by decide +kernel

private theorem branch52 : visit [c1] 74075206946941567108 576461373194633473 rest6 = 16 :=
  fork (A := [c1]) (X := c6) (B := rest7) (s := 74075206946941567108) (d := 576461373194633473)
    (a := 11) (b := 5) (by decide +kernel) branch53 branch54

private theorem branch55 : visit [c5, c1] 78763741183115080900 12260605343077647697 rest6 = 5 := by decide +kernel

private theorem branch51 : visit [c1] 74075206946941567108 576461373194633473 rest5 = 21 :=
  fork (A := [c1]) (X := c5) (B := rest6) (s := 74075206946941567108) (d := 576461373194633473)
    (a := 16) (b := 5) (by decide +kernel) branch52 branch55

private theorem branch56 : visit [c4, c1] 83310974888894564772 19226346881677833481 rest5 = 7 := by decide +kernel

private theorem branch50 : visit [c1] 74075206946941567108 576461373194633473 rest4 = 28 :=
  fork (A := [c1]) (X := c4) (B := rest5) (s := 74075206946941567108) (d := 576461373194633473)
    (a := 21) (b := 7) (by decide +kernel) branch51 branch56

private theorem branch57 : visit [c3, c1] 92666806184357937364 38917023396853875589 rest4 = 8 := by decide +kernel

private theorem branch49 : visit [c1] 74075206946941567108 576461373194633473 rest3 = 36 :=
  fork (A := [c1]) (X := c3) (B := rest4) (s := 74075206946941567108) (d := 576461373194633473)
    (a := 28) (b := 8) (by decide +kernel) branch50 branch57

private theorem branch58 : visit [c2, c1] 112698658514302682012 81499498382952041827 rest3 = 4 := by decide +kernel

private theorem branch48 : visit [c1] 74075206946941567108 576461373194633473 rest2 = 40 :=
  fork (A := [c1]) (X := c2) (B := rest3) (s := 74075206946941567108) (d := 576461373194633473)
    (a := 36) (b := 4) (by decide +kernel) branch49 branch58

private theorem branch2 : visit [] 0 0 rest1 = 176 :=
  fork (A := []) (X := c1) (B := rest2) (s := 0) (d := 0)
    (a := 136) (b := 40) (by decide +kernel) branch3 branch48

private theorem branch68 : visit [c0] 1 1 rest10 = 5 := by decide +kernel

private theorem branch69 : visit [c9, c0] 144168003293938697 198198004715369473 rest10 = 1 := by decide +kernel

private theorem branch67 : visit [c0] 1 1 rest9 = 6 :=
  fork (A := [c0]) (X := c9) (B := rest10) (s := 1) (d := 1)
    (a := 5) (b := 1) (by decide +kernel) branch68 branch69

private theorem branch70 : visit [c8, c0] 47567019264287441541 43020635440456731301 rest9 = 4 := by decide +kernel

private theorem branch66 : visit [c0] 1 1 rest8 = 10 :=
  fork (A := [c0]) (X := c8) (B := rest9) (s := 1) (d := 1)
    (a := 6) (b := 4) (by decide +kernel) branch67 branch70

private theorem branch71 : visit [c7, c0] 5260204985660014849 19023363776588022025 rest8 = 2 := by decide +kernel

private theorem branch65 : visit [c0] 1 1 rest7 = 12 :=
  fork (A := [c0]) (X := c7) (B := rest8) (s := 1) (d := 1)
    (a := 10) (b := 2) (by decide +kernel) branch66 branch71

private theorem branch72 : visit [c6, c0] 2305918875652337729 2310699577980256321 rest7 = 4 := by decide +kernel

private theorem branch64 : visit [c0] 1 1 rest6 = 16 :=
  fork (A := [c0]) (X := c6) (B := rest7) (s := 1) (d := 1)
    (a := 12) (b := 4) (by decide +kernel) branch65 branch72

private theorem branch73 : visit [c5, c0] 4685995446643002401 6991909889884883041 rest6 = 5 := by decide +kernel

private theorem branch63 : visit [c0] 1 1 rest5 = 21 :=
  fork (A := [c0]) (X := c5) (B := rest6) (s := 1) (d := 1)
    (a := 16) (b := 5) (by decide +kernel) branch64 branch73

private theorem branch75 : visit [c4, c0] 9232942188479136017 9377092597170062353 rest6 = 6 := by decide +kernel

private theorem branch76 : visit [c5, c4, c0] 52019390491300581169 146937521627391676159 rest6 = 0 := by decide +kernel

private theorem branch74 : visit [c4, c0] 9232942188479136017 9377092597170062353 rest5 = 6 :=
  fork (A := [c4, c0]) (X := c5) (B := rest6) (s := 9232942188479136017) (d := 9377092597170062353)
    (a := 6) (b := 0) (by decide +kernel) branch75 branch76

private theorem branch62 : visit [c0] 1 1 rest4 = 27 :=
  fork (A := [c0]) (X := c4) (B := rest5) (s := 1) (d := 1)
    (a := 21) (b := 6) (by decide +kernel) branch63 branch74

private theorem branch78 : visit [c3, c0] 18446903502907113545 18448039298500526089 rest5 = 8 := by decide +kernel

private theorem branch79 : visit [c4, c3, c0] 27972861159405928925 108604018494321151099 rest5 = 4 := by decide +kernel

private theorem branch77 : visit [c3, c0] 18446903502907113545 18448039298500526089 rest4 = 12 :=
  fork (A := [c3, c0]) (X := c4) (B := rest5) (s := 18446903502907113545) (d := 18448039298500526089)
    (a := 8) (b := 4) (by decide +kernel) branch78 branch79

private theorem branch61 : visit [c0] 1 1 rest3 = 39 :=
  fork (A := [c0]) (X := c3) (B := rest4) (s := 1) (d := 1)
    (a := 27) (b := 12) (by decide +kernel) branch62 branch77

private theorem branch82 : visit [c2, c0] 38335202978131100309 43020635440456731301 rest5 = 7 := by decide +kernel

private theorem branch83 : visit [c4, c2, c0] 52253578728449592309 70898678034628705981 rest5 = 2 := by decide +kernel

private theorem branch81 : visit [c2, c0] 38335202978131100309 43020635440456731301 rest4 = 9 :=
  fork (A := [c2, c0]) (X := c4) (B := rest5) (s := 38335202978131100309) (d := 43020635440456731301)
    (a := 7) (b := 2) (by decide +kernel) branch82 branch83

private theorem branch84 : visit [c3, c2, c0] 59090271693307924221 144542641227394677439 rest4 = 3 := by decide +kernel

private theorem branch80 : visit [c2, c0] 38335202978131100309 43020635440456731301 rest3 = 12 :=
  fork (A := [c2, c0]) (X := c3) (B := rest4) (s := 38335202978131100309) (d := 43020635440456731301)
    (a := 9) (b := 3) (by decide +kernel) branch81 branch84

private theorem branch60 : visit [c0] 1 1 rest2 = 51 :=
  fork (A := [c0]) (X := c2) (B := rest3) (s := 1) (d := 1)
    (a := 39) (b := 12) (by decide +kernel) branch61 branch80

private theorem branch89 : visit [c1, c0] 74075207084917391495 74363438081960313091 rest6 = 6 := by decide +kernel

private theorem branch90 : visit [c5, c1, c0] 78765993120904592615 90733577464122396019 rest6 = 4 := by decide +kernel

private theorem branch88 : visit [c1, c0] 74075207084917391495 74363438081960313091 rest5 = 10 :=
  fork (A := [c1, c0]) (X := c5) (B := rest6) (s := 74075207084917391495) (d := 74363438081960313091)
    (a := 6) (b := 4) (by decide +kernel) branch89 branch90

private theorem branch91 : visit [c4, c1, c0] 83311537976823826871 102246265776506729755 rest5 = 2 := by decide +kernel

private theorem branch87 : visit [c1, c0] 74075207084917391495 74363438081960313091 rest4 = 12 :=
  fork (A := [c1, c0]) (X := c4) (B := rest5) (s := 74075207084917391495) (d := 74363438081960313091)
    (a := 10) (b := 2) (by decide +kernel) branch88 branch91

private theorem branch92 : visit [c3, c1, c0] 92666823914520854751 131150902509012943759 rest4 = 0 := by decide +kernel

private theorem branch86 : visit [c1, c0] 74075207084917391495 74363438081960313091 rest3 = 12 :=
  fork (A := [c1, c0]) (X := c3) (B := rest4) (s := 74075207084917391495) (d := 74363438081960313091)
    (a := 12) (b := 0) (by decide +kernel) branch87 branch92

private theorem branch93 : visit [c2, c1, c0] 112698658652278506399 119834138411129704423 rest3 = 3 := by decide +kernel

private theorem branch85 : visit [c1, c0] 74075207084917391495 74363438081960313091 rest2 = 15 :=
  fork (A := [c1, c0]) (X := c2) (B := rest3) (s := 74075207084917391495) (d := 74363438081960313091)
    (a := 12) (b := 3) (by decide +kernel) branch86 branch93

private theorem branch59 : visit [c0] 1 1 rest1 = 66 :=
  fork (A := [c0]) (X := c1) (B := rest2) (s := 1) (d := 1)
    (a := 51) (b := 15) (by decide +kernel) branch60 branch85

private theorem branch1 : visit [] 0 0 rest0 = 242 :=
  fork (A := []) (X := c0) (B := rest1) (s := 0) (d := 0)
    (a := 176) (b := 66) (by decide +kernel) branch2 branch59

private theorem mod67 : M 67 % 3 = 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := certify (u:=(29 : Fin 67)) (k:=3) (w:=242) (by decide +kernel) rest0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) branch1
  exact Eq.trans hc (show (242 : ℕ) % 3 = 2 from rfl)


theorem result : Claim := Claim.mk mod43 mod67 mod71

#print axioms result

end PrimeSymmetry

namespace AffineSymmetry
open Finset PrescribedStabilizers
open scoped Pointwise
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}

private theorem mem_sym {a b : ZMod p} :
    (a,b) ∈ symmetries A ↔ a ≠ 0 ∧ ∀ x ∈ A, a*x+b ∈ A := by
  simp only [symmetries, mem_filter, mem_univ, true_and]
  refine and_congr_right fun ha => ⟨fun he x hx => ?_,fun h => ?_⟩
  · exact he ▸ (mem_image_of_mem (fun x => a*x+b) hx)
  · apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact h x hx
    · rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ ha (add_right_cancel e))]

private def revMap (u : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u.1⁻¹, -(u.1⁻¹*u.2))

private theorem reverse_sym {u : ZMod p × ZMod p} (hu : u ∈ symmetries A) :
    revMap u ∈ symmetries A ∧ revMap (revMap u) = u := by
  obtain ⟨a,b⟩ := u
  obtain ⟨ha,he⟩ := (mem_filter.mp hu).2
  change a ≠ 0 at ha
  change A.image (fun x => a*x+b) = A at he
  constructor
  · refine mem_sym.mpr ⟨inv_ne_zero ha, fun x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (he.symm ▸ hx : x ∈ A.image (fun z => a*z+b))
    simpa [mul_add,← mul_assoc,ha] using hy
  · simp [revMap,ha]

/-- The inverse pairs up all symmetries except the identity.
A reflection would inject the sumset into the difference set. -/
theorem odd_symmetries (hw : (A-A).card < (A+A).card) : Odd (symmetries A).card := by
  have hid : (1,0) ∈ symmetries A := mem_sym.mpr ⟨one_ne_zero,by simp⟩
  let S := (symmetries A).erase (1,0)
  have ne (u : ZMod p × ZMod p) (hu : u ∈ S) : u.1.val ≠ (u.1⁻¹).val := by
    obtain ⟨a,b⟩ := u
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    obtain ⟨ha,h⟩ := mem_sym.mp hu
    intro e
    have hi : a = a⁻¹ := ZMod.val_injective p e
    have hs : a^2 = 1 := by simpa only [sq, ← hi] using mul_inv_cancel₀ ha
    rcases sq_eq_one_iff.mp hs with rfl|rfl
    · have hb : b = 0 := by
        apply PrescribedStabilizers.translation (A := A)
        · obtain ⟨z,hz⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hw)
          obtain ⟨x,hx,_⟩ := mem_add.mp hz
          exact ⟨x,hx⟩
        · intro hall
          have hfull : A-A = univ := eq_univ_of_forall fun z =>
            mem_sub.mpr ⟨z,by simp [hall],0,by simp [hall],sub_zero z⟩
          rw [hfull,card_univ] at hw
          exact (not_lt_of_ge (card_le_univ _)) hw
        · simpa using h
      exact hne (by rw [hb])
    · apply (not_le_of_gt hw)
      apply card_le_card_of_injOn (fun z => z-b) _ (fun _ _ _ _ e => sub_left_inj.mp e)
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      exact mem_sub.mpr ⟨_,hx,_,h y hy,by ring⟩
  have flip (u : ZMod p × ZMod p) (hu : u ∈ S) :
      revMap u ∈ S ∧ revMap (revMap u) = u := by
    obtain ⟨h1,h2⟩ := reverse_sym (mem_erase.mp hu).2
    refine ⟨mem_erase.mpr ⟨?_,h1⟩,h2⟩
    intro he
    rw [he] at h2
    exact (mem_erase.mp hu).1 (by simpa [revMap] using h2.symm)
  let P := fun u : ZMod p × ZMod p => u.1.val < (u.1⁻¹).val
  have he : (S.filter P).card = (S.filter (fun u => ¬P u)).card := by
    refine card_bij' (fun u _ => revMap u) (fun u _ => revMap u) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨(flip u h1).1,by simpa [P,revMap] using (not_lt_of_ge (le_of_lt h2))⟩
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨(flip u h1).1,by
        simpa [P,revMap] using (lt_of_le_of_ne (le_of_not_gt h2) (ne u h1).symm)⟩
    · exact fun u hu => (flip u (mem_filter.mp hu).1).2
    · exact fun u hu => (flip u (mem_filter.mp hu).1).2
  have hh := card_filter_add_card_filter_not (s := S) P
  have hc : S.card + 1 = (symmetries A).card := card_erase_add_one hid
  exact ⟨(S.filter P).card,by omega⟩

private theorem subgroup {k : ℕ} (hk : Odd k) (hp : 2 < p) (hd : k ∣ p-1) :
    ∃ H : Finset (ZMod p), OddSubgroup H ∧ H.card = k := by
  have hk0 : 0 < k := hk.pos
  have : Fact (2 < p) := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have ho := orderOf_pow_orderOf_div (x := g) (n := k) (by omega) (by rwa [hg])
  have hroot := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ho)
  refine ⟨Polynomial.nthRootsFinset k 1,?_,hroot.card_nthRootsFinset⟩
  constructor <;> simp only [Polynomial.mem_nthRootsFinset hk0]
  · exact one_pow _
  · intro a ha he
    rw [he,zero_pow hk0.ne'] at ha
    exact zero_ne_one ha
  · intro a ha b hb
    rw [mul_pow,ha,hb,one_mul]
  · intro a ha
    rw [inv_pow,ha,inv_one]
  · rw [hk.neg_one_pow]
    exact ZMod.neg_one_ne_one


private theorem complete_le {H : Finset (ZMod p)} (h : OddSubgroup H) :
    (complete H).card ≤ count p H.card := by
  apply card_le_card
  intro A hA
  classical
  obtain ⟨ha,he⟩ := mem_filter.mp hA
  obtain ⟨ht,hf⟩ := mem_allowed.mp ha
  have hr := stabilizer h ht hf he
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rw [he.1]
    have hm := minus hf (u_mem.mpr (.inl h.one))
    exact card_lt_card ⟨subset_univ _,fun e => hm (e (mem_univ _))⟩
  · have heq : symmetries A = H.image (fun a => (a,0)) := by
      ext ⟨a,b⟩
      rw [mem_sym,mem_image]
      constructor
      · rintro ⟨hn,hb⟩
        obtain ⟨hh,rfl⟩ := (hr a b hn).mp hb
        exact ⟨_,hh,rfl⟩
      · rintro ⟨c,hc,heq⟩
        cases heq
        exact ⟨h.nz _ hc,(hr _ _ (h.nz _ hc)).mpr ⟨hc,rfl⟩⟩
    rw [heq,card_image_of_injective _ (by intro a b heq; exact congrArg Prod.fst heq)]

/-- A block of W steps improves the counting ratio by at least a factor of two. -/
private theorem block (W : ℕ) (hw : 1 < W) : 2*(W-1)^W ≤ W^W := by
  let x := W-1
  have hx : x+1 = W := by omega
  have aux (i : ℕ) : (x+1+i)*x^i ≤ (x+1)^(i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (x+1) (i+1),pow_succ' x i]
      apply le_trans _ (Nat.mul_le_mul_right (x+1) ih)
      rw [← mul_assoc, mul_right_comm (x+1+i) (x^i) (x+1)]
      apply Nat.mul_le_mul_right; nlinarith
  change 2*x^W ≤ W^W
  have hh := aux x
  rw [hx] at hh
  calc
    2*x^W = (x+x)*x^x := by rw [← hx,pow_succ]; ring
    _ ≤ (W+x)*x^x := Nat.mul_le_mul_right _ (by omega)
    _ ≤ W^W := hh

private theorem many {W t I J n : ℕ} (hw : 1 < W) (ht : 1 ≤ t)
    (hn : n = W*(2*t)) (hp : 4*p ≤ 2^(2*t))
    (hi : W^n ≤ I*(W-1)^n) (hj : (I-J)*W^n ≤ 2*p*(I*(W-1)^n)) :
    2^t ≤ J := by
  have hpos : 0 < (W-1)^n := pow_pos (by omega) _
  have hb : 2^(2*t)*(W-1)^n ≤ W^n := by
    rw [hn,pow_mul (W-1) W,pow_mul W W,← mul_pow]
    exact Nat.pow_le_pow_left (block W hw) _
  have hi' := Nat.le_of_mul_le_mul_right (hb.trans hi) hpos
  have h1 : (I-J)*(4*p) ≤ 2*p*I := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_assoc (I-J),mul_assoc (2*p) I]
    exact le_trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hp).trans hb)) hj
  have h2 : 2*(I-J) ≤ I := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p from Nat.mul_pos (by decide) (Fact.out : p.Prime).pos)
    rw [← mul_assoc,show 2*p*2 = 4*p by ring,mul_comm (4*p)]
    exact h1
  have h3 : 2*2^t ≤ I := by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ 2*t by omega)).trans hi'
  omega

theorem abundance : Abundance := by
  intro k hk
  let W := 2^bits k
  have hw : 1 < W := Nat.one_lt_two_pow (show bits k ≠ 0 by unfold bits; omega)
  let C := 2*cost k*W*2 + 6*k^2 + 1
  have hc : 0 < C := by unfold C; omega
  refine ⟨C,C*(4*C)+3,hc,?_⟩
  intro p hp hlarge hd
  obtain ⟨H,h,hk'⟩ := subgroup hk (by omega : 2 < p) hd
  let t := p/C
  have ht : 4*C ≤ t := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; omega)
  have h1 : 1 ≤ t := by omega
  have ht' : t*C ≤ p := Nat.div_mul_le_self p C
  have ht'' : p < (t+1)*C := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self t)
  have hpow : 4*p ≤ 2^(2*t) := by
    rw [two_mul,pow_add]
    calc
      4*p ≤ 4*((t+1)*C) := Nat.mul_le_mul_left _ ht''.le
      _ = (t+1)*(4*C) := by ring
      _ ≤ 2^t*2^t := Nat.mul_le_mul (Nat.lt_two_pow_self) (by have := @Nat.lt_two_pow_self t; omega)
  let n := W*(2*t)
  have hs : 2*cost H.card*n + 6*H.card^2 ≤ p := by
    rw [hk']
    apply le_trans _ ht'
    unfold C n
    have hb := Nat.mul_le_mul_left (6*k^2) h1
    nlinarith
  obtain ⟨hi,hj,_⟩ := PrescribedStabilizers.result h n hs
  rw [hk'] at hi hj
  have he := many hw h1 rfl hpow hi hj
  exact he.trans (hk' ▸ complete_le h : (complete H).card ≤ count p k)

theorem classification : Classification := by
  intro k
  constructor
  · intro hk
    obtain ⟨C,N,_,h⟩ := abundance k hk
    obtain ⟨p,hp,hn,hd⟩ := Nat.exists_prime_gt_modEq_one N hk.pos.ne'
    have hpr : Fact p.Prime := ⟨hp⟩
    exact ⟨p,hpr,lt_of_lt_of_le (by positivity : 0 < 2^(p/C))
      (h p hn.le ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hd.symm))⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨A,hA⟩ := card_pos.mp h
    obtain ⟨hw,rfl⟩ := (mem_filter.mp hA).2
    exact odd_symmetries hw

#print axioms odd_symmetries
#print axioms abundance
#print axioms classification

end AffineSymmetry
