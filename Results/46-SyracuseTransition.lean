/-
Day 6 of Mathsmass 🎄

How quickly do Collatz Markov chains forget their starting state?

Take an odd positive integer, multiply by 3, add 1 and divide out all factors of 2.

For each modulus M = 2ᵃ3ᵇ, with a, b ≥ 1, this gives us a Markov chain on the odd residue classes modulo M.

For two such classes r and s, the transition probability from r to s is the limiting proportion of positive integers in r whose output lies in s.

We prove that it takes exactly a+b−1 steps for the distribution to become independent of the starting class.

This still holds if we replace 3 in both the rule and the modulus by any odd integer ≥ 3.

For the original rule, we also prove that the transition matrix has rank M/8 whenever a ≥ 3, correcting Chang’s Conjecture C.78.

https://arxiv.org/pdf/2603.11066v7#page=193

---

For input class r, use the first L positive integers congruent to r
modulo M and take L → ∞. The conclusion concerns the resulting finite
Markov chain. It makes no assertion about convergence of individual
Collatz orbits.

Write n = a−1. For odd q ≥ 3 and M = 2^(n+1) q^b, b ≥ 1, there are
d = 2^n q^b odd classes. JointKernel.Claim gives the characteristic
polynomial X^(d−1)(X−1) and the sharp time n+b. A power has identical
rows exactly when it sends all test functions to constants. The
permutation σ relabels the binary coordinates by parity sequences.

The rank calculation allows any odd factor qm with m odd and positive.
Put h = ord_q(2). JointArithmetic.Closed gives rank m·2^n for n < h
and m·(2^n − 2^(n−h)) otherwise. The exceptional rows, for inputs r
with 2^(n+1) dividing qr+1, have rank m. For q = 3 and m = 3^(b−1),
JointArithmetic.CollatzRank specialises the formula to M/8 for a ≥ 3.

Binary coordinates x,y stand for 2x+1, 2y+1. Each compatible number
k ≥ 1 of halvings contributes 2^(−k) to an entry. The rank calculation
keeps one row per input modulo m in the odd coordinate, since qr+1
modulo qm depends only on r modulo m. Repeated rows and periodic copies
of columns do not change the rank. JointArithmetic.Density gives the
limiting frequencies. JointKernel.entry_eq_row identifies the entries
of the operator with these same rows.

E. Y. Chang, Exploring Collatz Dynamics with Human-LLM Collaboration,
v7, Definition C.72, (61), (62) and Conjecture C.78. We use the odd
input domain with uniform lifts. The conjectured rank is M/8 + 3^b
for a ≥ 3 and b ≥ 2. Padding with zero rows and columns for even
classes leaves the rank unchanged.
https://arxiv.org/pdf/2603.11066v7#page=191

The case M = 72 was computed in result 40.
https://github.com/John-Colvin/By-The-Numbers/blob/main/Results/40-JointRanks.lean

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section
noncomputable section
namespace JointLabels

def h (q : ℕ) := orderOf (2 : ZMod q)

def lab (q m i : ℕ) (j : Fin m) : ZMod (q*m) :=
  ((q:ZMod (q*m))*j.val+1)*(2⁻¹)^(i+1)

end JointLabels
namespace JointBinary

def hit (q n i x y : ℕ) : Prop :=
  Nat.ModEq (2^(n+1)) (q*(2*x+1)+1) (2^(i+1)*(2*y+1))


instance decHit (q n i x y : ℕ) : Decidable (hit q n i x y) := by unfold hit; infer_instance
end JointBinary
namespace JointTail
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ}

def tail (L : ℕ → Fin m → α) (n : ℕ) (j : Fin m) (z : α) : ℝ :=
  ∑' i : ℕ, (1/2:ℝ)^(i+1) * (if z = L (n+i) j then (1:ℝ) else 0)

end JointTail
namespace JointLifts
open Finset

def input (q M x t : ℕ) := q*(x+M*t)+1

def Hit (q M x y k t : ℕ) : Prop :=
  ∃ u, input q M x t = 2^k*u ∧ Odd u ∧ u ≡ y [MOD M]

end JointLifts

namespace JointLifts
open Finset
open scoped Classical

noncomputable def freq (q M x y L : ℕ) : ℝ :=
  (((range L).filter (fun t => ∃ i : ℕ, Hit q M x y (i+1) t)).card : ℝ) / L

end JointLifts
namespace JointArithmetic
open Submodule Module Finset JointLabels JointBinary JointTail
abbrev Row (q m : ℕ) := ℕ × ZMod (q*m) → ℝ

def exceptional (q m n : ℕ) (j : Fin m) : Row q m :=
  fun p => (1/2:ℝ)^n * tail (lab q m) n j p.2

def row (q m n x : ℕ) (j : Fin m) : Row q m := fun p =>
  if hit q n n x 0 then exceptional q m n j p
  else ∑ i ∈ range n, if hit q n i x p.1 ∧ p.2 = lab q m i j then (1/2:ℝ)^(i+1) else 0

def space (q m n : ℕ) := span ℝ {v : Row q m | ∃ x < 2^n, ∃ j, v = row q m n x j}

def Claim : Prop := ∀ q m n : ℕ, 3 ≤ q → Odd q → Odd m →
    let d := m * ∑ i : Fin (min n (h q)), 2^(n-1-i.val)
    finrank ℝ (span ℝ (Set.range (exceptional q m n))) = m ∧
    finrank ℝ (space q m n) = d + if n < h q then m else 0

def Closed : Prop := ∀ q m n : ℕ, 3 ≤ q → Odd q → Odd m →
    finrank ℝ (space q m n) = if n < h q then m * 2^n else m * (2^n - 2^(n-h q))

end JointArithmetic

namespace JointArithmetic
open Filter Topology

def Density : Prop := ∀ q m n : ℕ, Odd q → Odd m →
    (∀ x y X Y : ℕ, ∀ j : Fin m,
      X ≡ 2*x+1 [MOD 2^(n+1)] → X ≡ j.val [MOD m] →
      Y ≡ 2*y+1 [MOD 2^(n+1)] → Odd Y →
      Tendsto (JointLifts.freq q (2^(n+1)*(q*m)) X Y) atTop
        (𝓝 (row q m n x j (y,(Y:ZMod (q*m)))))) ∧
    (∀ x : ℕ, ∀ j : Fin m, ∃ X : ℕ, 0 < X ∧ Odd X ∧ X ≡ 2*x+1 [MOD 2^(n+1)] ∧
      X ≡ j.val [MOD q*m] ∧ X ≡ j.val [MOD m]) ∧
    (∀ y : ℕ, ∀ z : ZMod (q*m), ∃ Y : ℕ, 0 < Y ∧ Odd Y ∧ Y ≡ 2*y+1 [MOD 2^(n+1)] ∧
      (Y:ZMod (q*m)) = z)
end JointArithmetic

namespace JointKernel
open Polynomial
abbrev Tests (n N : ℕ) := Fin (2^n) → ZMod N → ℚ

def delta {n N : ℕ} (y : Fin (2^n)) (v : ZMod N) : Tests n N :=
  fun x z => if x=y ∧ z=v then 1 else 0

def entry (q N n : ℕ) (x y : Fin (2^n)) (w v : ZMod N) : ℝ :=
  ∑' i : ℕ, if JointBinary.hit q n i x.val y.val ∧
    v = (2⁻¹)^(i+1) * (q*w+1) then (1/2:ℝ)^(i+1) else 0

def Uniform {n N : ℕ} (P : Module.End ℚ (Tests n N)) (t : ℕ) : Prop :=
  ∀ (f : Tests n N) x y w v, (P^t) f x w = (P^t) f y v

def Claim : Prop := ∀ q b n : ℕ, ∀ [NeZero (q^b)], 3 ≤ q → Odd q → 0 < b →
  ∃ (σ : Equiv.Perm (Fin (2^n))) (P : Module.End ℚ (Tests n (q^b))),
    (∀ x y w v, (P (delta (σ y) v) (σ x) w : ℝ) = entry q (q^b) n x y w v) ∧
    P.charpoly = X^(2^n*q^b-1) * (X-1) ∧ Uniform P (n+b) ∧
    ∀ t < n+b, ¬ Uniform P t
end JointKernel

namespace JointArithmetic

/-- Write a = u+3 and b = v+1. -/
def CollatzRank : Prop := ∀ u v : ℕ,
  Module.finrank ℝ (space 3 (3^v) (u+2)) = 2^(u+3) * 3^(v+1) / 8

end JointArithmetic

/-! ## Proofs -/

namespace JointLabels
variable {q m i i' : ℕ} {j j' : Fin m}

private theorem unit_two (ho : Odd q) : IsUnit (2 : ZMod q) := by
  simpa using (ZMod.isUnit_iff_coprime 2 q).mpr ho.coprime_two_left

theorem h_pos [NeZero q] (ho : Odd q) : 0 < h q :=
  (unit_two ho).isOfFinOrder.orderOf_pos

theorem shift (e : lab q m i j = lab q m i' j') (r : ℕ) :
    lab q m (i+r) j = lab q m (i'+r) j' := by
  have hh (k : ℕ) (a : Fin m) : lab q m (k+r) a = lab q m k a * (2⁻¹)^r := by
    rw [lab,lab,add_right_comm k r 1,pow_add,mul_assoc]
  rw [hh,hh,e]

theorem unhalve (ho : Odd q) (om : Odd m) (i : ℕ) (j : Fin m) :
    lab q m i j * 2^(i+1) = (q:ZMod (q*m))*j.val+1 := by
  rw [lab,mul_assoc,←mul_pow,ZMod.inv_mul_of_unit _ (unit_two (ho.mul om)),one_pow,mul_one]

theorem lab_injective [NeZero (q*m)] (ho : Odd q) (om : Odd m) (i : ℕ) :
    Function.Injective (lab q m i) := by
  intro a b e
  have he := congrArg (fun x : ZMod (q*m) => x * 2^(i+1)) e
  rw [unhalve ho om,unhalve ho om,add_left_inj,←Nat.cast_mul,←Nat.cast_mul] at he
  have ev := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left a.isLt ho.pos),
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left b.isLt ho.pos)] at ev
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left ho.pos ev)

private def project (q m : ℕ) : ZMod (q*m) →+* ZMod q :=
  ZMod.castHom (dvd_mul_right q m) _

private theorem proj_lab (ho : Odd q) (om : Odd m) (i : ℕ) (j : Fin m) :
    project q m (lab q m i j) * 2^(i+1) = 1 := by
  simpa [map_ofNat] using congrArg (project q m) (unhalve ho om i j)

theorem class_eq [NeZero q] (ho : Odd q) (om : Odd m)
    (e : lab q m i j = lab q m i' j') : i % h q = i' % h q := by
  have he := proj_lab ho om i j
  rw [e] at he
  have hu : IsUnit (project q m (lab q m i' j')) :=
    ⟨⟨_,_,he,(mul_comm _ _).trans he⟩,rfl⟩
  have hp := hu.mul_left_cancel (he.trans (proj_lab ho om i' j').symm)
  rw [pow_succ,pow_succ] at hp
  exact (unit_two ho).isOfFinOrder.pow_inj_mod.mp ((unit_two ho).mul_right_cancel hp)

private theorem lift_zero [NeZero (q*m)] (ho : Odd q) (z : ZMod (q*m))
    (hz : project q m z = 0) : ∃ a : Fin m, (q:ZMod (q*m))*a.val = z := by
  have hd : q ∣ z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [←map_natCast (project q m), ZMod.natCast_zmod_val,hz]
  refine ⟨⟨z.val / q,(Nat.div_lt_iff_lt_mul ho.pos).mpr (z.val_lt.trans_eq (mul_comm q m))⟩,?_⟩
  change (q:ZMod (q*m))*((z.val/q:ℕ):ZMod (q*m)) = z
  rw [←Nat.cast_mul,Nat.mul_div_cancel' hd,ZMod.natCast_zmod_val]

theorem perm [NeZero (q*m)] (ho : Odd q) (om : Odd m)
    (e : i % h q = i' % h q) : ∃ σ : Equiv.Perm (Fin m), ∀ j, lab q m i j = lab q m i' (σ j) := by
  have hp : (2:ZMod q)^i = 2^i' := by
    unfold h at e
    rw [←pow_mod_orderOf _ i,e,pow_mod_orderOf]
  have hs (a : Fin m) : ∃ b : Fin m, lab q m i a = lab q m i' b := by
    have hz : project q m (lab q m i a * 2^(i'+1) - 1) = 0 := by
      rw [map_sub,map_mul,map_pow,map_ofNat,map_one,pow_succ,←hp,←pow_succ,proj_lab ho om,sub_self]
    obtain ⟨b,hb⟩ := lift_zero ho _ hz
    refine ⟨b,((unit_two (ho.mul om)).pow (i'+1)).mul_right_cancel ?_⟩
    rw [unhalve ho om i' b,hb,sub_add_cancel]
  choose f hf using hs
  have hi : Function.Injective f := by
    intro a b h
    apply lab_injective ho om i
    rw [hf,hf,h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

end JointLabels

namespace JointBinary

variable {q n i j x y z : ℕ}

private theorem same_label (hi : i < n) :
    Nat.ModEq (2^(n+1)) (2^(i+1)*(2*y+1)) (2^(i+1)*(2*z+1)) ↔
      Nat.ModEq (2^(n-1-i)) y z := by
  rw [show 2^(n+1) = 2^(i+1)*(2*2^(n-1-i)) by
    rw [←pow_succ',←pow_add,show i + 1 + (n - 1 - i + 1) = n+1 by omega],
    Nat.ModEq.mul_left_cancel_iff' (Nat.ne_of_gt (Nat.pow_pos (by decide))),
    ←Nat.ModEq.mul_left_cancel_iff' (a:=y) (b:=z) (by decide : (2:ℕ) ≠ 0)]
  exact ⟨Nat.ModEq.add_right_cancel' 1, Nat.ModEq.add_right 1⟩

theorem fiber (hi : i < n) (h : ∃ y, hit q n i x y) :
    ∃ u < 2^(n-1-i), ∀ y, hit q n i x y ↔ y % 2^(n-1-i) = u := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z % 2^(n-1-i),Nat.mod_lt _ (Nat.pow_pos (by decide)),fun y => ?_⟩
  change hit q n i x y ↔ Nat.ModEq (2^(n-1-i)) y z
  rw [←same_label hi]
  unfold hit at *
  exact ⟨fun hy => hy.symm.trans hz,fun h => hz.trans h.symm⟩

private theorem high (hi : n ≤ i) :
    Nat.ModEq (2^(n+1)) (2^(i+1)*(2*y+1)) 0 :=
  Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (Nat.succ_le_succ hi)) _)

theorem beyond (hi : n ≤ i) (hj : n ≤ j) :
    hit q n i x y ↔ hit q n j x z := by
  unfold hit
  exact ⟨fun h => (h.trans (high hi)).trans (high hj).symm,
    fun h => (h.trans (high hj)).trans (high hi).symm⟩

private theorem lower (hi : i < n) (hij : i < j) (h : hit q n i x y)
    (h' : hit q n j x z) : False := by
  unfold hit at *
  have he := (h.symm.trans h').of_dvd (pow_dvd_pow 2 (show i+2 ≤ n+1 by omega))
  have h₀ : Nat.ModEq (2^(i+2)) (2^(i+1)*(2*y+1)) 0 := he.trans (high hij)
  rw [Nat.modEq_zero_iff_dvd,pow_succ] at h₀
  have hd : 2 ∣ 2*y+1 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) h₀
  omega

theorem unique_level (h : hit q n i x y) (h' : hit q n j x z) : min i n = min j n := by
  by_cases hi : i < j
  · have hni : n ≤ i := le_of_not_gt fun e => lower e hi h h'
    omega
  by_cases hj : j < i
  · have hnj : n ≤ j := le_of_not_gt fun e => lower e hj h' h
    omega
  omega

private theorem reduce (hq : Odd q) :
    hit q n i x y ↔ Nat.ModEq (2^n) (q*x+(q+1)/2) (2^i*(2*y+1)) := by
  obtain ⟨k,rfl⟩ := hq
  have e : (2*k+1)*(2*x+1)+1 = 2*((2*k+1)*x+(2*k+1+1)/2) := by
    rw [show (2*k+1+1)/2 = k+1 by omega]
    ring
  unfold hit
  rw [e,pow_succ',pow_succ',mul_assoc,Nat.ModEq.mul_left_cancel_iff' (by decide : (2:ℕ) ≠ 0)]

private theorem injective (hq : Odd q)
    (h : Nat.ModEq (2^n) (q*x+(q+1)/2) (q*z+(q+1)/2)) : Nat.ModEq (2^n) x z := by
  exact Nat.ModEq.cancel_left_of_coprime (hq.coprime_two_left.pow_left n)
    (Nat.ModEq.add_right_cancel' _ h)

theorem solve (hq : Odd q) (n i y : ℕ) : ∃ x < 2^n, hit q n i x y := by
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  let f (a : Fin (2^n)) : Fin (2^n) := ⟨(q*a.val+(q+1)/2) % 2^n,Nat.mod_lt _ hp⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    have he := injective (n:=n) (x:=a.val) (z:=b.val) hq (congrArg Fin.val h)
    rwa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at he
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hf
    ⟨(2^i*(2*y+1)) % 2^n,Nat.mod_lt _ hp⟩
  exact ⟨a.val,a.isLt,(reduce hq).mpr (congrArg Fin.val ha)⟩

theorem unique_input (hq : Odd q) (hx : x < 2^n) (hz : z < 2^n) (h : hit q n i x y)
    (h' : hit q n i z y) : x = z := by
  have he := injective hq (((reduce hq).mp h).trans ((reduce hq).mp h').symm)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hz] at he

theorem realize (hq : Odd q) (hi : i < n) {u : ℕ} (hu : u < 2^(n-1-i)) :
    ∃ x < 2^n, ∀ y, hit q n i x y ↔ y % 2^(n-1-i) = u := by
  obtain ⟨x,hx,h⟩ := solve hq n i u
  obtain ⟨v,_,hv⟩ := fiber hi ⟨u,h⟩
  have e := (hv u).mp h
  rw [Nat.mod_eq_of_lt hu] at e
  exact ⟨x,hx,e.symm ▸ hv⟩

theorem exceptional (hq : Odd q) (n : ℕ) :
    ∃ x < 2^n, ∀ i ≥ n, ∀ y, hit q n i x y := by
  obtain ⟨x,hx,h⟩ := solve hq n n 0
  exact ⟨x,hx,fun _ hi _ => (beyond le_rfl hi).mp h⟩

theorem exists_hit (hq : Odd q) (n x : ℕ) : ∃ i y, hit q n i x y := by
  have hp : 0 < q*x+(q+1)/2 := by obtain ⟨k,rfl⟩ := hq; omega
  obtain ⟨i,_,⟨y,rfl⟩,hy⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  exact ⟨i,y,(reduce hq).mpr (by rw [hy])⟩

end JointBinary

namespace JointTail
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ}
theorem summable (L : ℕ → Fin m → α) (n : ℕ) (j : Fin m) (z : α) :
    Summable (fun i : ℕ => (1/2:ℝ)^(i+1) * (if z = L (n+i) j then (1:ℝ) else 0)) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_two.comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.succ.inj h))
  · intro i; split <;> positivity
  · intro i; simp only [Function.comp_apply]; split <;> simp

theorem split_at (L : ℕ → Fin m → α) (n h : ℕ) (j : Fin m) (z : α) :
    tail L n j z =
      (∑ i ∈ range h, (1/2:ℝ)^(i+1) * (if z = L (n+i) j then 1 else 0)) +
      (1/2:ℝ)^h * tail L (n+h) j z := by
  unfold tail
  rw [← (summable L n j z).sum_add_tsum_nat_add h, ←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show i+h+1=h+(i+1) by omega,show n+(i+h)=n+h+i by omega,pow_add,mul_assoc]

theorem scaled (L : ℕ → Fin m → α) (n h : ℕ) (j : Fin m) (z : α) :
    (2:ℝ)^h * tail L n j z - tail L (n+h) j z =
      ∑ i ∈ range h, (2:ℝ)^(h-1-i) * (if z = L (n+i) j then 1 else 0) := by
  rw [split_at L n h,mul_add,←mul_assoc,←mul_pow,
    show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul,
    add_sub_cancel_right,mul_sum]
  apply sum_congr rfl
  intro i hi
  have e : h-1-i+(i+1) = h := by have := mem_range.mp hi; omega
  rw [←mul_assoc,div_pow,one_pow,←mul_div_assoc,mul_one,div_eq_iff (by positivity) |>.mpr
    (show (2:ℝ)^h = 2^(h-1-i) * 2^(i+1) by rw [←pow_add,e])]

theorem result (L : ℕ → Fin m → α) (n h : ℕ) (σ : Equiv.Perm (Fin m))
    (shift : ∀ i j, L (n+h+i) j = L (n+i) (σ j)) (j : Fin m) (z : α) :
    (2:ℝ)^h * tail L n j z - tail L n (σ j) z =
      ∑ i ∈ range h, (2:ℝ)^(h-1-i) * (if z = L (n+i) j then 1 else 0) := by
  have e : tail L (n+h) j z = tail L n (σ j) z := by simp only [tail,shift]
  rw [←e,scaled]

end JointTail

namespace JointLifts
open Finset
variable {q M x y k : ℕ}

theorem expand (q M x t : ℕ) : input q M x t = q*x+1 + M*(q*t) := by
  unfold input
  ring

theorem hit_iff (he : Even M) (hy : Odd y) (t : ℕ) :
    Hit q M x y k t ↔ input q M x t ≡ 2^k*y [MOD 2^k*M] := by
  have hp := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  constructor
  · rintro ⟨u,hu,_,h⟩
    rw [hu]
    exact h.mul_left' _
  · intro h
    have hd : 2^k ∣ input q M x t :=
      Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    obtain ⟨u,e⟩ := hd
    rw [e] at h
    have hu := Nat.ModEq.mul_left_cancel' hp.ne' h
    have h2 : u ≡ y [MOD 2] := hu.of_dvd (even_iff_two_dvd.mp he)
    exact ⟨u,e,Nat.odd_iff.mpr ((show u%2=y%2 from h2).trans (Nat.odd_iff.mp hy)),hu⟩

theorem cancel (hq : Odd q) (hm : 0 < M) (s t : ℕ)
    (h : input q M x s ≡ input q M x t [MOD 2^k*M]) : s ≡ t [MOD 2^k] := by
  rw [expand,expand, mul_comm (2^k) M] at h
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr hq).pow_left k)
    (Nat.ModEq.mul_left_cancel' hm.ne' (Nat.ModEq.add_left_cancel' _ h))

theorem necessary (he : Even M) (hy : Odd y) (t : ℕ) (h : Hit q M x y k t) :
    2^k*y ≡ q*x+1 [MOD M] := by
  have a := ((hit_iff he hy _).mp h).symm.of_dvd (dvd_mul_left M (2^k))
  rw [expand,add_comm (q*x+1)] at a
  exact a.trans Nat.ModEq.modulus_mul_add

theorem unique (hq : Odd q) (hm : 0 < M) (he : Even M) (hy : Odd y) (b : ℕ)
    (c : 2^k*y ≡ q*x+1 [MOD M]) :
    ∃! t : Fin (2^k), Hit q M x y k (b+t.val) := by
  let F : Fin (2^k) → Fin (2^k) := fun t =>
    ⟨(input q M x (b+t.val) / M) % 2^k,Nat.mod_lt _ (by simp)⟩
  have split (u v : ℕ) (a : u ≡ v [MOD M]) (d : u/M ≡ v/M [MOD 2^k]) :
      u ≡ v [MOD 2^k*M] := by
    have e := (d.mul_left' M).add_left (u%M)
    rw [Nat.mod_add_div,show u%M=v%M from a,Nat.mod_add_div,mul_comm M] at e
    exact e
  have base (t : ℕ) : input q M x t ≡ q*x+1 [MOD M] := by
    rw [expand,add_comm (q*x+1)]
    exact Nat.ModEq.modulus_mul_add
  have inj : Function.Injective F := by
    intro i j e
    have h := cancel hq hm (b+i.val) (b+j.val)
      (k:=k) (split _ _ ((base _).trans (base _).symm) (congrArg Fin.val e))
    have a := Nat.ModEq.add_left_cancel' b h
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using a)
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj
    ⟨(2^k*y/M)%2^k,Nat.mod_lt _ (by simp)⟩
  have a := split _ _ ((base (b+i.val)).trans c.symm) (congrArg Fin.val e)
  refine ⟨i,(hit_iff he hy _).mpr a,?_⟩
  intro j hj
  have h := cancel hq hm _ _ (((hit_iff he hy _).mp hj).trans a.symm)
  exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
    using Nat.ModEq.add_left_cancel' b h)

theorem tail (hq : Odd q) (hm : 0 < M) (K L : ℕ) :
    ((range L).filter fun t => 2^K ∣ input q M x t).card ≤ M*L / 2^K + 1 := by
  suffices z : ((range L).filter fun t => 2^K ∣ input q M x t).card ≤ (range (M*L / 2^K + 1)).card by simpa using z
  apply card_le_card_of_injOn (fun t => M*t / 2^K)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (mem_range.mp (mem_filter.mp hi).1).le)))
  · intro i hi j hj eq
    have a := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm
    rw [expand,expand,mul_left_comm M q,mul_left_comm M q] at a
    have b : M*i ≡ M*j [MOD 2^K] := Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_left.mpr hq).pow_left K) (Nat.ModEq.add_left_cancel' _ a)
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      _ = M*i%2^K + 2^K*(M*i/2^K) := (Nat.mod_add_div _ _).symm
      _ = M*j%2^K + 2^K*(M*j/2^K) := congrArg₂ (· + ·) b (congrArg _ eq)
      _ = _ := Nat.mod_add_div _ _

end JointLifts

namespace JointLifts
open Finset Filter Topology
open scoped Classical
variable {q M x y k : ℕ}

private noncomputable def hits (q M x y k L : ℕ) :=
  (range L).filter (fun t => Hit q M x y k t)

private theorem blocks (hq : Odd q) (hm : 0 < M) (he : Even M) (hy : Odd y)
    (c : 2^k*y ≡ q*x+1 [MOD M]) (L : ℕ) :
    L / 2^k ≤ (hits q M x y k L).card ∧ (hits q M x y k L).card ≤ L / 2^k + 1 := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  choose f hf using fun j => (unique hq hm he hy (2^k*j) c).exists
  let g := fun j => 2^k*j + (f j).val
  have hg (j : ℕ) : g j / 2^k = j := by
    unfold g
    rw [add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (f j).isLt,zero_add]
  constructor
  · suffices h : (range (L/2^k)).card ≤ (hits q M x y k L).card by simpa using h
    apply card_le_card_of_injOn g
    · intro j hj
      have h₁ := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt (mem_range.mp hj))
      have h₂ := h₁.trans (Nat.mul_div_le L (2^k))
      rw [Nat.mul_succ] at h₂
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.add_lt_add_left (f j).isLt _).trans_le h₂),hf j⟩
    intro a _ b _ hab
    exact (hg a).symm.trans ((congrArg (fun t => t / 2^k) hab).trans (hg b))
  · suffices h : (hits q M x y k L).card ≤ (range (L/2^k+1)).card by simpa using h
    apply card_le_card_of_injOn (fun t => t / 2^k)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    intro i hi j hj hij
    have a := cancel hq hm i j (((hit_iff he hy _).mp (mem_filter.mp hi).2).trans
      ((hit_iff he hy _).mp (mem_filter.mp hj).2).symm)
    exact (Nat.mod_add_div i (2^k)).symm.trans
      ((congrArg₂ (· + ·) a (congrArg (fun t => 2^k*t) hij)).trans (Nat.mod_add_div j _))

private theorem single (hq : Odd q) (hm : 0 < M) (he : Even M) (hy : Odd y) (k : ℕ) :
    Tendsto (fun L : ℕ => ((hits q M x y k L).card : ℝ) / L) atTop
      (𝓝 (if 2^k*y ≡ q*x+1 [MOD M] then (1/2:ℝ)^k else 0)) := by
  by_cases c : 2^k*y ≡ q*x+1 [MOD M]
  · rw [ite_eq_left c]
    have hz : Tendsto (fun L : ℕ => (1:ℝ)/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := hz.const_sub ((1/2:ℝ)^k)
    have h2 := hz.const_add ((1/2:ℝ)^k)
    rw [sub_zero] at h1
    rw [add_zero] at h2
    have h : ∀ᶠ L : ℕ in atTop, (1/2:ℝ)^k - 1/L ≤ ((hits q M x y k L).card:ℝ) / L ∧
        ((hits q M x y k L).card:ℝ) / L ≤ (1/2:ℝ)^k + 1/L := by
      filter_upwards [eventually_gt_atTop 0] with L hL
      have hp : (0:ℝ) < L := by exact_mod_cast hL
      obtain ⟨ha,hb⟩ := blocks hq hm he hy c L
      have hl : (L:ℝ) ≤ 2^k*(((hits q M x y k L).card:ℝ)+1) := by
        exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<2))).mp
          (Nat.lt_succ_of_le ha) |>.le.trans_eq (mul_comm _ _)
      have hu : (2:ℝ)^k*(hits q M x y k L).card ≤ L + 2^k := by
        have hh := Nat.mul_le_mul_left (2^k) hb
        rw [Nat.mul_succ] at hh
        exact_mod_cast hh.trans (Nat.add_le_add_right (Nat.mul_div_le L (2^k)) _)
      rw [div_pow,one_pow]
      constructor <;> field_simp <;> linarith only [hl,hu]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
      (h.mono fun _ hh => hh.1) (h.mono fun _ hh => hh.2)
  · have e (L : ℕ) : hits q M x y k L = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun t h => c (necessary he hy t (mem_filter.mp h).2)
    simp [e,c]

private theorem incompatible {i j t : ℕ} (h : Hit q M x y i t) (h' : Hit q M x y j t)
    (hij : i < j) : False := by
  obtain ⟨u,hu,ho,_⟩ := h
  obtain ⟨v,hv,_,_⟩ := h'
  have hd : 2^(i+1) ∣ 2^i*u := by
    rw [←hu,hv]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hij) _
  rw [pow_succ] at hd
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) hd))

private noncomputable def partialFreq (q M x y K L : ℕ) : ℝ :=
  ∑ i ∈ range K, ((hits q M x y (i+1) L).card : ℝ) / L

private theorem sandwich (hq : Odd q) (hm : 0 < M) (K L : ℕ) (hL : 0 < L) :
    partialFreq q M x y K L ≤ freq q M x y L ∧
    freq q M x y L ≤ partialFreq q M x y K L + (M:ℝ)*(1/2:ℝ)^K + 1/L := by
  let S := (range L).filter (fun t => ∃ i : ℕ, Hit q M x y (i+1) t)
  let B := fun i => hits q M x y (i+1) L
  let U := (range K).biUnion B
  let T := (range L).filter fun t => 2^K ∣ input q M x t
  have hd : (range K : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    intro t hi hj
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne h with h|h
    · exact incompatible hi' hj' (Nat.succ_lt_succ h)
    · exact incompatible hj' hi' (Nat.succ_lt_succ h)
  have hl : U ⊆ S := by
    intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,i,(mem_filter.mp hi).2⟩
  have hu : S ⊆ U ∪ T := by
    intro t ht
    obtain ⟨ha,i,hi⟩ := mem_filter.mp ht
    by_cases hk : i < K
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i,mem_range.mpr hk,mem_filter.mpr ⟨ha,hi⟩⟩))
    obtain ⟨u,hu,_,_⟩ := hi
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha,by
      rw [hu]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩))
  have he : partialFreq q M x y K L = (U.card:ℝ)/L := by
    unfold U partialFreq B
    rw [card_biUnion hd,Nat.cast_sum]
    simp only [B,div_eq_mul_inv,sum_mul]
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  rw [he]
  change (U.card:ℝ) / L ≤ (S.card:ℝ) / L ∧ (S.card:ℝ) / L ≤ _
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hl)) hp.le,?_⟩
  have hb : (S.card:ℝ) ≤ U.card + ((M*L/2^K:ℕ):ℝ) + 1 := by
    have h := (card_le_card hu).trans (card_union_le U T)
    have hh : T.card ≤ M*L/2^K + 1 := tail hq hm _ _
    exact_mod_cast (show S.card ≤ U.card + M*L/2^K + 1 by omega)
  have ht : (2:ℝ)^K*((M*L/2^K:ℕ):ℝ) ≤ (M:ℝ)*L := by
    exact_mod_cast Nat.mul_div_le (M*L) (2^K)
  rw [div_pow,one_pow]
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left hb (show 0 ≤ (2:ℝ)^K by positivity)]

theorem density (hq : Odd q) (hm : 0 < M) (he : Even M) (hy : Odd y) :
    Tendsto (freq q M x y) atTop
      (𝓝 (∑' i : ℕ, if 2^(i+1)*y ≡ q*x+1 [MOD M] then (1/2:ℝ)^(i+1) else 0)) := by
  let w (i : ℕ) := if 2^(i+1)*y ≡ q*x+1 [MOD M] then (1/2:ℝ)^(i+1) else 0
  have hs : Summable w := by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_two.comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.succ.inj h))
    · intro i; unfold w; split <;> positivity
    · intro i; simp only [w,Function.comp_apply]; split <;> simp
  have ht := hs.hasSum.tendsto_sum_nat
  have hp (K : ℕ) : Tendsto (partialFreq q M x y K) atTop (𝓝 (∑ i ∈ range K, w i)) := by
    unfold partialFreq
    exact tendsto_finsetSum (range K) (fun i _ => single hq hm he hy (i+1))
  have hz : Tendsto (fun L : ℕ => (1:ℝ)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (M:ℝ)
  have hu := ht.add hr
  rw [mul_zero,add_zero] at hu
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨K,hK⟩ := (ht.eventually (lt_mem_nhds hb)).exists
    filter_upwards [(hp K).eventually (lt_mem_nhds hK),eventually_gt_atTop 0] with L h hL
    exact h.trans_le (sandwich hq hm K L hL).1
  intro b hb
  obtain ⟨K,hK⟩ := (hu.eventually (gt_mem_nhds hb)).exists
  have hh := ((hp K).add_const ((M:ℝ)*(1/2:ℝ)^K)).add hz
  rw [add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hK),eventually_gt_atTop 0] with L h hL
  exact lt_of_le_of_lt (sandwich hq hm K L hL).2 h

end JointLifts

namespace JointArithmetic
open JointBinary JointLabels
variable {q m n x y X Y i : ℕ} {j : Fin m}

theorem compat (ho : Odd q) (om : Odd m)
    (hx : X ≡ 2*x+1 [MOD 2^(n+1)]) (hj : X ≡ j.val [MOD m])
    (hy : Y ≡ 2*y+1 [MOD 2^(n+1)]) :
    (2^(i+1)*Y ≡ q*X+1 [MOD 2^(n+1)*(q*m)]) ↔
      hit q n i x y ∧ (Y:ZMod (q*m)) = lab q m i j := by
  rw [←Nat.modEq_and_modEq_iff_modEq_mul ((ho.mul om).coprime_two_left.pow_left (n+1))]
  apply and_congr
  · have hl := (hx.mul_left q).add_right 1
    have hr := hy.mul_left (2^(i+1))
    exact ⟨fun e => hl.symm.trans (e.symm.trans hr),fun e => hr.trans (e.symm.trans hl.symm)⟩
  · have hl := (hj.mul_left' q).add_right 1
    have hu : IsUnit (2:ZMod (q*m)) := by
      simpa using (ZMod.isUnit_iff_coprime 2 (q*m)).mpr (ho.mul om).coprime_two_left
    rw [←(hu.pow (i+1)).mul_left_inj,unhalve ho om]
    have e : (2^(i+1)*Y ≡ q*X+1 [MOD q*m]) ↔ (2^(i+1)*Y ≡ q*j.val+1 [MOD q*m]) :=
      ⟨fun h => h.trans hl,fun h => h.trans hl.symm⟩
    rw [e,←ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [mul_comm (2^(i+1) : ZMod (q*m))]

private theorem representative (ho : Odd q) (om : Odd m) (n x a : ℕ) :
    ∃ X : ℕ, 0 < X ∧ Odd X ∧ X ≡ 2*x+1 [MOD 2^(n+1)] ∧ X ≡ a [MOD q*m] := by
  obtain ⟨X,hx,ha⟩ := Nat.chineseRemainder ((ho.mul om).coprime_two_left.pow_left (n+1))
    (2*x+1) a
  have hh : X ≡ 2*x+1 [MOD 2] := hx.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero n))
  have hp : Odd X := Nat.odd_iff.mpr (by unfold Nat.ModEq at hh; omega)
  exact ⟨X,hp.pos,hp,hx,ha⟩

theorem input (ho : Odd q) (om : Odd m) (n x : ℕ) (j : Fin m) :
    ∃ X : ℕ, 0 < X ∧ Odd X ∧ X ≡ 2*x+1 [MOD 2^(n+1)] ∧
      X ≡ j.val [MOD q*m] ∧ X ≡ j.val [MOD m] := by
  obtain ⟨X,hp,hh,hx,hj⟩ := representative ho om n x j.val
  exact ⟨X,hp,hh,hx,hj,hj.of_dvd (dvd_mul_left m q)⟩

theorem output (ho : Odd q) (om : Odd m) (n y : ℕ) (z : ZMod (q*m)) :
    ∃ Y : ℕ, 0 < Y ∧ Odd Y ∧ Y ≡ 2*y+1 [MOD 2^(n+1)] ∧ (Y:ZMod (q*m)) = z := by
  have : NeZero (q*m) := ⟨(ho.mul om).pos.ne'⟩
  obtain ⟨Y,hp,hh,hy,hz⟩ := representative ho om n y z.val
  exact ⟨Y,hp,hh,hy,((ZMod.natCast_eq_natCast_iff _ _ _).mpr hz).trans (ZMod.natCast_zmod_val z)⟩

end JointArithmetic

namespace JointArithmetic
open Submodule Module Finset JointLabels
variable {q m n : ℕ} [NeZero q] [NeZero (q*m)]

def cell (r x : ℕ) (z : ZMod (q*m)) : Row q m := fun p =>
  if p.1 % 2^r = x ∧ p.2 = z then 1 else 0

def generic (q m n : ℕ) := span ℝ {v : Row q m |
  ∃ i < n, ∃ x < 2^(n-1-i), ∃ j : Fin m, v = cell (n-1-i) x (lab q m i j)}

abbrev Index (n h m : ℕ) := Σ i : Fin (min n h), Fin (2^(n-1-i.val)) × Fin m

def basisRow (i : Index n (h q) m) : Row q m :=
  cell (n-1-i.1.val) i.2.1.val (lab q m i.1.val i.2.2)

def block (q m n : ℕ) (j : Fin m) : Row q m :=
  ∑ i ∈ range (h q), (2^((h q)-1-i) : ℝ) • cell 0 0 (lab q m (n+i) j)

variable (ho : Odd q) (om : Odd m)
include ho om
theorem free : LinearIndependent ℝ (basisRow (q:=q) (n:=n) (m:=m)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f e j
  let p := (j.2.1.val,lab q m j.1.val j.2.2)
  have a := congrFun e p
  rw [Finset.sum_apply, sum_eq_single j] at a
  · simpa [basisRow,cell,p,Nat.mod_eq_of_lt j.2.1.isLt] using a
  · intro i _ ne
    simp only [Pi.smul_apply,smul_eq_mul,basisRow,cell,p]
    rw [ite_eq_right, mul_zero]
    rintro ⟨hx,he⟩
    apply ne
    obtain ⟨i,x,y⟩ := i
    obtain ⟨j,z,w⟩ := j
    have hi := class_eq ho om he
    change j.val % h q = i.val % h q at hi
    rw [Nat.mod_eq_of_lt (lt_min_iff.mp j.isLt).2,Nat.mod_eq_of_lt (lt_min_iff.mp i.isLt).2] at hi
    obtain rfl := Fin.ext hi
    simp only [Nat.mod_eq_of_lt z.isLt] at hx
    have hy : w = y := lab_injective ho om _ he
    subst y
    have hx' : z = x := Fin.ext hx
    subst z
    rfl
  · simp
omit ho om [NeZero q] [NeZero (q*m)] in
theorem coarsen (S : Submodule ℝ (Row q m)) (c : ZMod (q*m)) (r : ℕ)
    (e : ∀ x < 2^r, cell r x c ∈ S) (a : ℕ) (ha : a ≤ r) (x : ℕ) (hx : x < 2^a) :
    cell a x c ∈ S := by
  induction ha using Nat.decreasingInduction generalizing x with
  | self => exact e x hx
  | of_succ a _ ih =>
    have he : cell a x c = cell (a+1) x c + cell (a+1) (x+2^a) c := by
      ext p
      have b : p.1 % 2^a = p.1 % 2^(a+1) % 2^a :=
        (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : a ≤ a+1))).symm
      have bound := Nat.mod_lt p.1 (Nat.pow_pos (by decide : 0 < 2) (n:=a+1))
      rw [pow_succ] at bound
      have z := Nat.mod_add_div (p.1 % 2^(a+1)) (2^a)
      have t : p.1 % 2^(a+1) / 2^a < 2 := (Nat.div_lt_iff_lt_mul (by simp)).mpr (by rw [mul_comm 2 (2^a),← pow_succ];exact Nat.mod_lt _ (by positivity))
      have d : p.1 % 2^(a+1) / 2^a = 0 ∨ p.1 % 2^(a+1) / 2^a = 1 := by exact (show ∀ k : ℕ, k < 2 → k = 0 ∨ k = 1 by omega) _ t
      rw [← pow_succ] at bound
      have bm := Nat.mod_lt (p.1 % 2^(a+1)) (Nat.pow_pos (n:=a) (by decide : 0<2))
      by_cases hz : p.2 = c
      swap
      · simp [cell,hz]
      rcases d with d|d <;> rw [d] at z <;> simp only [mul_zero,mul_one] at z <;>
        simp only [Pi.add_apply,cell,hz,and_true] <;> split_ifs <;> first | norm_num1; done | exfalso; omega
    rw [he]
    exact S.add_mem (ih x (by rw [pow_succ]; omega)) (ih _ (by rw [pow_succ]; omega))

theorem reduced : generic q m n = span ℝ (Set.range (basisRow (n:=n) (q:=q) (m:=m))) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,x,hx,j,rfl⟩
    let k : Fin (min n (h q)) := ⟨i % h q,lt_min ((Nat.mod_le i _).trans_lt hi) (Nat.mod_lt _ (h_pos ho))⟩
    obtain ⟨σ,he⟩ := perm ho om (show i % h q = k.val % h q by simp [k])
    rw [he]
    apply coarsen _ _ (n-1-k.val) _ _ _ _ hx
    · intro y hy
      exact subset_span ⟨⟨k,⟨y,hy⟩,σ j⟩, rfl⟩
    · have le : k.val ≤ i := Nat.mod_le _ _
      omega
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨i.1.val,(lt_min_iff.mp i.1.isLt).1,i.2.1.val,i.2.1.isLt,i.2.2,rfl⟩

theorem pivot (j k : Fin m) :
    block q m n j (0,lab q m n k) = if k = j then (2:ℝ)^(h q-1) else 0 := by
  rw [block,Finset.sum_apply,sum_eq_single 0]
  · simp [cell,(lab_injective ho om n).eq_iff]
  · intro i hi ne
    have e : lab q m n k ≠ lab q m (n+i) j := by
      intro he
      have a : Nat.ModEq (h q) (n+i) (n+0) := class_eq ho om he.symm
      have b := a.add_left_cancel' n
      rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.zero_mod] at b
      contradiction
    simp [cell,e]
  · simp [h_pos ho]

theorem separate (f : Fin m → ℝ) (j : Fin m) :
    (∑ i, f i • block q m n i) (0,lab q m n j) = f j * 2^(h q-1) := by
  rw [Finset.sum_apply]
  simp [Pi.smul_apply,pivot ho om]

theorem blockFree : LinearIndependent ℝ (block q m n) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f e j
  have a := separate (n:=n) ho om f j
  rw [e,Pi.zero_apply] at a
  exact (mul_eq_zero.mp a.symm).resolve_right (by positivity)

theorem contained (hn : h q ≤ n) :
    span ℝ (Set.range (block q m n)) ≤ generic q m n := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  let k := (n+i) % h q
  have hk : k < h q := Nat.mod_lt _ (h_pos ho)
  obtain ⟨σ,he⟩ := perm ho om (show (n+i)%h q = k%h q by rw [Nat.mod_eq_of_lt hk])
  rw [he]
  apply coarsen _ _ (n-1-k) _ _ (Nat.zero_le _) _ (by decide)
  intro x hx
  exact subset_span ⟨k,hk.trans_le hn,x,hx,σ j,rfl⟩

theorem apart (hn : n < h q) :
    Disjoint (generic q m n) (span ℝ (Set.range (block q m n))) := by
  rw [disjoint_def]
  intro v hv hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  have z : ∀ j, f j = 0 := by
    intro j
    let p := (0,lab q m n j)
    have e : generic q m n ≤ LinearMap.ker (LinearMap.proj p : Row q m →ₗ[ℝ] ℝ) := by
      apply span_le.mpr
      rintro _ ⟨i,hi,x,_,k,rfl⟩
      change cell _ _ _ p = 0
      have ne : lab q m n j ≠ lab q m i k := by
        intro eq
        have ht := class_eq ho om eq
        rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (hi.trans hn)] at ht
        omega
      simp [cell,p,ne]
    have a := separate (n:=n) ho om f j
    have b : (∑ i, f i • block q m n i) (0,lab q m n j) = 0 := e hv
    rw [b] at a
    exact (mul_eq_zero.mp a.symm).resolve_right (by positivity)
  simp [z]
end JointArithmetic

namespace JointArithmetic
open Submodule Module Finset JointLabels JointBinary
variable {q m n : ℕ} [NeZero q] [NeZero (q*m)] (ho : Odd q) (om : Odd m)

omit [NeZero q] [NeZero (q*m)] in
theorem simple {i x u : ℕ} (hi : i < n) (hu : u < 2^(n-1-i))
    (e : ∀ y, hit q n i x y ↔ y % 2^(n-1-i) = u) (j : Fin m) :
    row q m n x j = (1/2:ℝ)^(i+1) • cell (n-1-i) u (lab q m i j) := by
  have h := (e u).mpr (Nat.mod_eq_of_lt hu)
  have hn : ¬ hit q n n x 0 := by intro a; have := unique_level h a; omega
  ext p
  simp only [row,hn,↓reduceIte]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp only [e,Pi.smul_apply,smul_eq_mul,cell]
    split <;> simp
  · intro k hk hne
    have hy : ¬hit q n k x p.1 := by
      intro a
      have := unique_level h a
      have := mem_range.mp hk
      omega
    simp [hy]

omit [NeZero q] [NeZero (q*m)] in
include ho in
theorem decompose :
    space q m n = generic q m n ⊔ span ℝ (Set.range (exceptional q m n)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,_,j,rfl⟩
    by_cases hx : hit q n n x 0
    · have he : row q m n x j = exceptional q m n j := by ext; simp [row,hx]
      rw [he]
      exact Submodule.mem_sup_right (subset_span ⟨j,rfl⟩)
    obtain ⟨i,y,h⟩ := exists_hit ho n x
    have hi : i < n := by
      by_contra! h'
      exact hx ((beyond h' le_rfl).mp h)
    obtain ⟨u,hu,e⟩ := fiber hi ⟨y,h⟩
    rw [simple hi hu e]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (subset_span ⟨i,hi,u,hu,j,rfl⟩))
  apply sup_le
  · apply span_le.mpr
    rintro _ ⟨i,hi,u,hu,j,rfl⟩
    obtain ⟨x,hx,e⟩ := realize ho hi hu
    have h : row q m n x j ∈ space q m n := subset_span ⟨x,hx,j,rfl⟩
    rw [simple hi hu e] at h
    simpa [inv_smul_smul₀ (by positivity : (1/2:ℝ)^(i+1) ≠ 0)] using
      (space q m n).smul_mem (((1/2:ℝ)^(i+1))⁻¹) h
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨x,hx,h⟩ := JointBinary.exceptional ho n
    apply subset_span
    refine ⟨x,hx,j,?_⟩
    ext
    simp [row,h n le_rfl]

include ho om in
theorem blocks : span ℝ (Set.range (block q m n)) =
    span ℝ (Set.range (exceptional q m n)) := by
  let T := span ℝ (Set.range (exceptional q m n))
  let := FiniteDimensional.span_of_finite ℝ (Set.finite_range (exceptional q m n))
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨σ,he⟩ := perm ho om (show (n+h q)%h q = n%h q by simp)
    have rel : (1/2:ℝ)^n • block q m n j =
        (2:ℝ)^(h q) • exceptional q m n j - exceptional q m n (σ j) := by
      ext p
      have ht := JointTail.result (lab q m) n (h q) σ (fun i k => shift (he k) i) j p.2
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,exceptional,block,Finset.sum_apply,cell,
        pow_zero,Nat.mod_one,true_and]
      rw [←ht]
      ring
    have mem : (1/2:ℝ)^n • block q m n j ∈ T := by
      rw [rel]
      exact T.sub_mem (T.smul_mem _ (subset_span ⟨j,rfl⟩)) (subset_span ⟨σ j,rfl⟩)
    simpa [inv_smul_smul₀ (by positivity : (1/2:ℝ)^n ≠ 0)] using
      T.smul_mem (((1/2:ℝ)^n)⁻¹) mem
  · rw [finrank_span_eq_card (blockFree ho om)]
    exact finrank_range_le_card _

theorem result : Claim := by
  intro Q M N hq h₁ h₂ d
  let : NeZero Q := ⟨by omega⟩
  let : NeZero (Q*M) := ⟨Nat.mul_ne_zero (by omega) (by obtain ⟨u,hu⟩ := h₂; omega)⟩
  rw [decompose h₁,←blocks h₁ h₂]
  let G := generic Q M N
  let E := span ℝ (Set.range (block Q M N))
  have er : finrank ℝ E = M := by
    unfold E
    rw [finrank_span_eq_card (blockFree h₁ h₂),Fintype.card_fin]
  have gr : finrank ℝ G = d := by
    unfold G
    rw [reduced h₁ h₂,finrank_span_eq_card (free h₁ h₂)]
    simp [Index,Finset.mul_sum,mul_comm,d]
  let : FiniteDimensional ℝ G := by
    unfold G
    rw [reduced h₁ h₂]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  refine ⟨er,?_⟩
  change finrank ℝ (G ⊔ E : Submodule ℝ (Row Q M)) = _
  split
  next hn =>
    have a : Disjoint G E := apart h₁ h₂ hn
    have eq := Submodule.finrank_sup_add_finrank_inf_eq G E
    rw [a.eq_bot,finrank_bot,add_zero,er,gr] at eq
    exact eq
  next hn =>
    have l : E ≤ G := contained h₁ h₂ (by omega)
    rw [sup_eq_left.mpr l,gr,add_zero]

#print axioms result
end JointArithmetic

namespace JointArithmetic
open Finset JointLabels JointBinary JointTail

theorem series_any {q m n x : ℕ} (j : Fin m) (p : ℕ × ZMod (q*m)) :
    row q m n x j p = ∑' i : ℕ,
      if hit q n i x p.1 ∧ p.2 = lab q m i j then (1/2:ℝ)^(i+1) else 0 := by
  let f (i : ℕ) := if hit q n i x p.1 ∧ p.2 = lab q m i j then (1/2:ℝ)^(i+1) else 0
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_two.comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.succ.inj h))
    · intro i; unfold f; split <;> positivity
    · intro i; unfold f; simp only [Function.comp_apply]; split <;> simp
  change row q m n x j p = ∑' i, f i
  rw [←hs.sum_add_tsum_nat_add n,row]
  have hh (i : ℕ) : hit q n (i+n) x p.1 ↔ hit q n n x 0 :=
    beyond (Nat.le_add_left _ _) le_rfl
  split
  next h =>
    have e : ∑ i ∈ range n, f i = 0 := by
      apply sum_eq_zero
      intro i hi
      have hn : ¬hit q n i x p.1 := by
        intro ht
        have := unique_level ht h
        have := mem_range.mp hi
        omega
      simp [f,hn]
    rw [e,zero_add,exceptional,tail,←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [show i+n=n+i by omega]
    have a : hit q n (n+i) x p.1 := by rw [add_comm]; exact (hh i).mpr h
    simp only [f,a,true_and,pow_add]
    split <;> simp [mul_assoc]
  next h =>
    have e (i : ℕ) : f (i+n) = 0 := by simp [f,hh i,h]
    simp only [e,tsum_zero,add_zero]
    rfl

theorem series {q m n x : ℕ} (_ho : Odd q) (j : Fin m) (p : ℕ × ZMod (q*m)) :
    row q m n x j p = ∑' i : ℕ,
      if hit q n i x p.1 ∧ p.2 = lab q m i j then (1/2:ℝ)^(i+1) else 0 :=
  series_any j p

#print axioms series
end JointArithmetic
namespace JointArithmetic
theorem density : Density := by
  intro q m n ho om
  refine ⟨?_,input ho om n,output ho om n⟩
  intro x y X Y j hx hj hy hy'
  have hm : 0 < 2^(n+1)*(q*m) := Nat.mul_pos (by positivity) (ho.mul om).pos
  have he : Even (2^(n+1)*(q*m)) := by
    rw [pow_succ,mul_comm (2^n),mul_assoc]
    exact even_two_mul _
  rw [series_any]
  simp only [← compat ho om hx hj hy]
  exact JointLifts.density ho hm he hy'
#print axioms density
end JointArithmetic
namespace JointArithmetic
open Module JointLabels
private theorem geomSum (n k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin k, 2^(n-1-i.val)) + 2^(n-k) = (2:ℕ)^n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Fin.val_succ,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
      have a (i : Fin k) : n-(i.val+1) = n-1-i.val := by omega
      simp only [a,add_assoc,ih n (by omega)]
      ring

theorem closed : Closed := by
  intro q m n hq ho om
  have hh := (result q m n hq ho om).2
  rw [hh]
  have e := geomSum n (min n (h q)) (min_le_left _ _)
  split
  next hn =>
    rw [min_eq_left hn.le] at e
    rw [min_eq_left hn.le]
    rw [Nat.sub_self,pow_zero] at e
    rw [←e,mul_add,mul_one]
  next hn =>
    rw [min_eq_right (by omega : JointLabels.h q ≤ n)] at e ⊢
    rw [add_zero,show 2^n - 2^(n-JointLabels.h q) = (∑ i : Fin (JointLabels.h q), (2:ℕ)^(n-1-i.val)) by omega]
#print axioms closed
end JointArithmetic

namespace JointMixing
open Finset Function
variable {N : ℕ} [NeZero N]
abbrev Test (N : ℕ) := ZMod N → ℚ

def undo : Test N →ₗ[ℚ] Test N where
  toFun f x := 2*f (2*x) - f x
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp; ring

def geom (f : Test N) : Test N := Function.invFun undo f

def avg (n : ℕ) (f : ℕ → Test N) (x : ℕ) (z : ZMod N) :=
  (f x z + f (x+2^n) z) / 2

def scan : ℕ → (ℕ → Test N) → ℕ → Test N
  | 0, f, _ => geom (f 0)
  | n+1, f, x => fun z =>
    if x%2 = 1 then avg n f (x/2) (2⁻¹*z)
    else scan n (avg n f) (x/2) (2⁻¹*z)

def step (q n : ℕ) (f : ℕ → Test N) (x : ℕ) (z : ZMod N) :=
  scan n f x (q*z+1)

def Mixed (N q n t : ℕ) [NeZero N] : Prop :=
  ∀ (f : ℕ → Test N) (x y : ℕ), x < 2^n → y < 2^n → ∀ i j,
  (step q n)^[t] f x i = (step q n)^[t] f y j

def Claim : Prop := ∀ q b n : ℕ, ∀ [NeZero (q^b)], 3 ≤ q → Odd q → 0 < b →
  Mixed (q^b) q n (n+b) ∧ ∀ t < n+b, ¬ Mixed (q^b) q n t

end JointMixing
namespace JointMixing
open Finset Function
variable {N : ℕ} [NeZero N]
variable (h : (2 : ZMod N)*2⁻¹ = 1)
include h

theorem inject : Injective (undo (N := N)) := by
  intro f g e
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun z => |f z - g z|) univ_nonempty
  have eq (z : ZMod N) : 2*(f z - g z) = f (2⁻¹*z)-g (2⁻¹*z) := by
    have a := congrFun e (2⁻¹*z)
    change 2*f (2*(2⁻¹*z)) - _ = 2*g (2*(2⁻¹*z)) - _ at a
    rw [← mul_assoc,h,one_mul] at a
    linarith
  have m := hx (2⁻¹*x) (mem_univ _)
  rw [← eq x,abs_mul,abs_of_pos (show (0:ℚ)<2 by decide)] at m
  ext y
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hx y (mem_univ _)).trans (by linarith)) (abs_nonneg _)))

theorem recover (f : Test N) : undo (geom f) = f :=
  rightInverse_invFun (LinearMap.injective_iff_surjective.mp (inject h)) f

theorem contract (n : ℕ) (f : ℕ → Test N) :
    ∀ x < 2^n, avg n (scan (n+1) f) x = scan n (avg n f) x := by
  induction n generalizing f with
  | zero =>
    intro x hx
    ext z
    -- Only the low n bits are relevant to scan.
    have a := congrFun (recover h (avg 0 f 0)) (2⁻¹*z)
    change 2*geom _ (2*(2⁻¹*z)) - _ = _ at a
    rw [← mul_assoc,h,one_mul] at a
    have : x = 0 := by simp at hx; omega
    subst x
    simp only [avg,scan,pow_zero] at *
    norm_num at *
    linarith
  | succ n ih =>
    intro x hx
    ext z
    have e : (x + 2^(n+1))/2 = x/2 + 2^n := by rw [pow_succ]; omega
    have r : (x + 2^(n+1))%2 = x%2 := by rw [pow_succ]; omega
    rw [avg]; simp only [scan, r,e]
    split
    · rfl
    · exact congrFun (ih (avg (n+1) f) (x/2) (by rw [pow_succ] at hx; omega)) _

omit h [NeZero N] in
theorem scan_eq (n : ℕ) (f g : ℕ → Test N) (e : ∀ x < 2^n, f x = g x)
    (x : ℕ) (hx : x < 2^n) : scan n f x = scan n g x := by
  induction n generalizing f g x with
  | zero => rw [scan,scan,e 0 (by decide)]
  | succ n ih =>
    rw [pow_succ] at hx e
    have a : ∀ y < 2^n, avg n f y = avg n g y := by
      intro y hy
      ext z
      rw [avg,avg,e y (by omega),e (y+2^n) (by omega)]
    ext z
    simp only [scan,a (x/2) (by omega), ih _ _ a (x/2) (by omega)]

theorem push (q n t : ℕ) (f : ℕ → Test N) (x : ℕ) (hx : x < 2^n) :
    avg n ((step q (n+1))^[t] f) x = (step q n)^[t] (avg n f) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    ext z
    exact (congrFun (contract h n _ x hx) (q*z+1)).trans (congrFun (scan_eq n _ _ ih x hx) _)

omit h in
theorem fixed (c : ℚ) (hh : (2 : ZMod N)*2⁻¹ = 1) :
    geom (N := N) (fun _ => c) = fun _ => c := by
  apply inject hh
  rw [recover hh]
  ext z
  change c = 2*c - c
  ring

theorem flat (n : ℕ) (f : ℕ → Test N) (c : ℚ) (e : ∀ x < 2^n, ∀ z, f x z = c)
    (x : ℕ) (hx : x < 2^n) (z : ZMod N) : scan n f x z = c := by
  induction n generalizing f x z with
  | zero =>
    rw [scan,show f 0 = fun _ => c from funext (e 0 (by decide)),fixed c h]
  | succ n ih =>
    rw [pow_succ] at hx e
    have a : ∀ y < 2^n, ∀ w, avg n f y w = c := by
      intro y hy w
      rw [avg,e y (by omega),e (y+2^n) (by omega)]
      ring
    rw [scan]
    split
    · exact a _ (by omega) _
    · exact ih _ a _ (by omega) _

def Precision (u : ZMod N) (f : Test N) := ∀ x y, u*x = u*y → f x = f y

theorem smooth (u : ZMod N) (f : Test N) (e : Precision u f) :
    Precision u (geom f) := by
  let S := (univ : Finset (ZMod N × ZMod N)).filter fun p => u*p.1 = u*p.2
  obtain ⟨⟨x,y⟩,hm,hmx⟩ := exists_max_image S (fun p => |geom f p.1 - geom f p.2|)
    ⟨(0,0),by simp [S]⟩
  have xy : u*x = u*y := (mem_filter.mp hm).2
  have he : u*(2⁻¹*x) = u*(2⁻¹*y) := by rw [mul_left_comm,xy,mul_left_comm]
  have ge (z : ZMod N) : 2*geom f z - geom f (2⁻¹*z) = f (2⁻¹*z) := by
    have a := congrFun (recover h f) (2⁻¹*z)
    change 2*geom _ (2*(2⁻¹*z)) - _ = _ at a
    rwa [← mul_assoc,h,one_mul] at a
  have hh : geom f (2⁻¹*x)-geom f (2⁻¹*y) = 2*(geom f x-geom f y) := by
    linarith [ge x,ge y,e _ _ he]
  have m := hmx (2⁻¹*x,2⁻¹*y) (mem_filter.mpr ⟨mem_univ _,he⟩)
  simp only [hh,abs_mul,abs_of_pos (show (0:ℚ)<2 by decide)] at m
  intro a b hab
  have ma := hmx (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ma.trans (by linarith)) (abs_nonneg _)))

def K (q : ℕ) (f : Test N) (z : ZMod N) := geom f (q*z+1)

theorem erase (q t : ℕ) (f : Test N) : Precision ((q : ZMod N)^t) ((K q)^[t] f) := by
  induction t with
  | zero => simp [Precision]
  | succ t ih =>
    intro x y he
    rw [iterate_succ_apply']
    apply smooth h _ _ ih
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← pow_succ,he]

theorem realize (q t : ℕ) (f : Test N) (e : Precision ((q : ZMod N)^t) f) :
    ∃ g, (K q)^[t] g = f := by
  induction t generalizing f with
  | zero => exact ⟨f,rfl⟩
  | succ t ih =>
    let u := (q : ZMod N)^t
    let v := fun x : ZMod N => (q : ZMod N)^(t+1)*x
    let F := fun z : ZMod N => f (invFun v (u*(z-1)))
    have p : Precision u F := by
      intro x y he
      simp [F,mul_sub,he]
    have pp : Precision u (undo F) := by
      intro x y he
      have a : u*(2*x) = u*(2*y) := by rw [mul_left_comm,he,mul_left_comm]
      change 2*F _ - F _ = 2*F _ - F _
      rw [p x y he,p _ _ a]
    obtain ⟨g,hg⟩ := ih _ pp
    refine ⟨g,?_⟩
    rw [iterate_succ_apply',hg]
    ext x
    have eq : geom (undo F) = F := inject h (recover h _)
    rw [K,eq]
    apply e
    change v (invFun v (u*((q:ZMod N)*x+1-1))) = v x
    rw [add_sub_cancel_right,← mul_assoc]
    rw [show u * (q:ZMod N) = (q:ZMod N)^(t+1) by rw [pow_succ]]
    change v (invFun v (v x)) = v x
    exact invFun_eq ⟨x, rfl⟩

omit h [NeZero N] in
theorem zero_bits (q t : ℕ) (f : ℕ → Test N) :
    (step q 0)^[t] f 0 = (K q)^[t] (f 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    rfl

theorem upper (q b n : ℕ) (hz : (q : ZMod N)^b = 0) : Mixed N q n (n+b) := by
  induction n with
  | zero =>
    intro f x y hx hy i j
    simp only [pow_zero,Nat.lt_one_iff] at hx hy
    rw [hx,hy,zero_add,zero_bits]
    exact erase h _ _ _ i j (by rw [hz,zero_mul,zero_mul])
  | succ n ih =>
    intro f x y hx hy i j
    let g := (step q (n+1))^[n+b] f
    let c := (step q n)^[n+b] (avg n f) 0 0
    have e (x : ℕ) (hx : x < 2^n) (z : ZMod N) : avg n g x z = c := by
      unfold g
      rw [push h _ _ _ _ _ hx]
      exact ih _ _ _ hx (by simp) z 0
    have a (x : ℕ) (hx : x < 2^(n+1)) (z : ZMod N) : step q (n+1) g x z = c := by
      rw [step,scan]
      rw [pow_succ] at hx
      split
      · exact e _ (by omega) _
      · exact flat h n _ c e _ (by omega) _
    rw [Nat.succ_add,iterate_succ_apply']
    exact (a x hx i).trans (a y hy j).symm

theorem witness (q t n : ℕ) (hz : (q : ZMod N)^(t+1) = 0) (hn : (q : ZMod N)^t ≠ 0) :
    ∃ (f : ℕ → Test N) (x : ℕ), x < 2^n ∧
    (∀ z, (step q n)^[n+t] f x (2⁻¹*(q*z+1)) = 2) ∧
    (∀ y < 2^n, ∀ z, (step q n)^[n+t+1] f y z = 1) := by
  induction n with
  | zero =>
    let u := (q : ZMod N)^t
    let F : Test N := fun x => if u*x = u then 1 else 0
    have p : Precision u (undo F) := by
      intro x y he
      have a : u*(2*x) = u*(2*y) := by rw [mul_left_comm,he,mul_left_comm]
      change 2*F _ - F _ = 2*F _ - F _
      simp [F,a,he]
    obtain ⟨f,hf⟩ := realize h q t _ p
    have a (z : ZMod N) : u*(q*z+1) = u := by
      rw [mul_add,← mul_assoc,show u*q = 0 by rw [pow_succ] at hz; exact hz,zero_mul,zero_add,mul_one]
    refine ⟨fun _ => f,0,by decide,?_,?_⟩
    · intro z
      rw [zero_add,zero_bits,hf]
      have b : u*(2⁻¹*(q*z+1)) ≠ u := by
        intro e
        have c := congrArg (fun x => 2*x) e
        change 2*(u*(2⁻¹*(q*z+1))) = 2*u at c
        rw [mul_left_comm,← mul_assoc (2:ZMod N) 2⁻¹,h,one_mul,a] at c
        exact hn (add_left_cancel (show u+u = u+0 by rw [← two_mul,← c,add_zero]))
      change 2*F (2*(2⁻¹*(q*z+1))) - F _ = 2
      rw [← mul_assoc (2:ZMod N) 2⁻¹,h,one_mul]; simp [F,a,b]
    · intro y hy z
      have : y = 0 := by simpa using hy
      rw [this,zero_add,zero_bits,iterate_succ_apply',hf,K,show geom (undo F) = F from inject h (recover h _)]
      simp [F,a]
  | succ n ih =>
    obtain ⟨f,x,hx,b,c⟩ := ih
    let g := fun i => f (i % 2^n)
    have ag (i : ℕ) (hi : i < 2^n) : avg n g i = f i := by
      ext z
      simp [avg,g,Nat.mod_eq_of_lt hi]
    have eq (t : ℕ) (y : ℕ) (hy : y < 2^n) :
        avg n ((step q (n+1))^[t] g) y = (step q n)^[t] f y := by
      rw [push h _ _ _ _ _ hy]
      induction t generalizing y with
      | zero => exact ag _ hy
      | succ t ih =>
        rw [iterate_succ_apply',iterate_succ_apply']
        ext z
        exact congrFun (scan_eq n _ _ ih y hy) _
    refine ⟨g,2*x+1,by rw [pow_succ]; omega,?_,?_⟩
    · intro z
      rw [Nat.succ_add,iterate_succ_apply',step,scan]
      simp only [show (2*x+1)%2 = 1 by omega, ↓reduceIte, show (2*x+1)/2 = x by omega,eq _ x hx]
      exact b _
    · intro y hy z
      rw [Nat.succ_add,iterate_succ_apply',step,scan]
      rw [pow_succ] at hy
      split
      · rw [eq _ _ (by omega)]
        exact c _ (by omega) _
      · exact flat h n _ 1 (fun i hi w => (congrFun (eq _ i hi) w).trans (c i hi w)) _ (by omega) _

omit h in
theorem later (q n t s : ℕ) (m : Mixed N q n t) (le : t ≤ s) : Mixed N q n s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  intro f x y hx hy i j
  rw [iterate_add_apply]
  exact m _ x y hx hy i j

omit h [NeZero N] in
theorem result : Claim := by
  intro q b n inst hq ho hb
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hh : (2 : ZMod (q^(t+1)))*2⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 2 ((Nat.coprime_two_left.mpr ho).pow_right (t+1))
  have hz : (q : ZMod (q^(t+1)))^(t+1) = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hn : (q : ZMod (q^(t+1)))^t ≠ 0 := by
    rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by exact Nat.pow_pos (by omega))
      (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨upper hh _ _ _ hz,?_⟩
  intro s hs hm
  have m := later q n s (n+t) hm (by omega)
  obtain ⟨f,x,hx,e,a⟩ := witness hh q t n hz hn
  have c (y : ℕ) (hy : y < 2^n) (z : ZMod (q^(t+1))) :
      (step q n)^[n+t] f y z = 2 := (m f y x hy hx z _).trans (e 0)
  have z := a x hx 0
  rw [iterate_succ_apply',step,flat hh _ _ _ c _ hx] at z
  norm_num at z

abbrev StateTest (n N : ℕ) := Fin (2^n) → Test N

def transition (q n : ℕ) (f : StateTest n N) : StateTest n N :=
  fun x => step q n (fun y => f ⟨y % (2^n), Nat.mod_lt _ (by positivity)⟩) x.val

private theorem affine (n : ℕ) (c : ℚ) (f g : ℕ → Test N) (x : ℕ) :
    scan n (c • f + g) x = c • scan n f x + scan n g x := by
  induction n generalizing f g x with
  | zero =>
    apply inject h
    simp only [scan,map_add,map_smul,recover h,Pi.add_apply,Pi.smul_apply]
  | succ n ih =>
    have e : avg n (c • f + g) = c • avg n f + avg n g := by
      ext i j
      simp [avg];ring
    ext i
    rw [scan,e,Pi.add_apply,Pi.smul_apply,scan,scan]
    split
    · rfl
    · rw [ih];rfl

private def T (q n : ℕ) (h : (2 : ZMod N)*2⁻¹ = 1) : Module.End ℚ (StateTest n N) where
  toFun := transition q n
  map_add' f g := by
    let f' : ℕ → Test N := fun y => f ⟨y%2^n,Nat.mod_lt _ (by positivity)⟩
    let g' : ℕ → Test N := fun y => g ⟨y%2^n,Nat.mod_lt _ (by positivity)⟩
    ext i j
    have e := affine h n 1 f' g' i
    rw [one_smul,one_smul] at e
    exact congrFun e (q*j+1)
  map_smul' c f := by
    let f' : ℕ → Test N := fun y => f ⟨y%2^n,Nat.mod_lt _ (by positivity)⟩
    have z (x : ℕ) (hx : x < 2^n) : scan n (0 : ℕ → Test N) x = 0 := by
      ext j; exact flat h n _ 0 (by intros;rfl) _ hx _
    ext i j
    have e := affine h n c f' 0 i
    rw [add_zero,z _ i.isLt,add_zero] at e
    exact congrFun e (q*j+1)

private theorem applied (q n k : ℕ) (f : ℕ → Test N) (x : Fin (2^n)) :
    ((T q n h ^ k) (fun i => f i.val)) x = (step q n)^[k] f x.val := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,iterate_succ_apply']
    ext j
    apply congrFun (scan_eq n _ _ ?_ _ x.isLt)
    intro y hy
    rw [ih];simp [Nat.mod_eq_of_lt hy]

omit h [NeZero N] in
open Polynomial Module in
private theorem split_charpoly {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L : Module.End ℚ V) (u : V) (p : V →ₗ[ℚ] ℚ) (k : ℕ)
    (fix : L u = u) (norm : p u = 1) (e : ∀ x, (L ^ k) x = p x • u) :
    L.charpoly = X^(finrank ℚ V-1) * (X-1) := by
  have commute (x : V) : p (L x) = p x := by
    have a : (L ^ k) (L x) = L ((L ^ k) x) := by
      rw [←mul_apply_eq_comp,←mul_apply_eq_comp,←pow_succ,←pow_succ']
    rw [e,e,map_smul,fix] at a
    simpa [norm] using congrArg p a
  let W := LinearMap.ker p
  have stable (x : V) (hx : x ∈ W) : L x ∈ W := by
    rw [show W = LinearMap.ker p from rfl,LinearMap.mem_ker,commute]
    exact hx
  let A : Module.End ℚ W := L.restrict stable
  have nil : IsNilpotent A := by
    have ev (j : ℕ) (x : W) : ((A^j) x : V) = (L^j) (x : V) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,←ih];rfl
    refine ⟨k,?_⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [ev,e,show p (x : V) = 0 from x.property,zero_smul];rfl
  let F : (W × ℚ) ≃ₗ[ℚ] V :=
    { toFun := fun x => x.1.val + x.2 • u
      invFun := fun x => (⟨x - p x • u,show p (x - p x • u) = 0 by simp [norm]⟩,p x)
      left_inv := by
        rintro ⟨x,c⟩
        have hx : p x.val = 0 := x.property
        apply Prod.ext
        · apply Subtype.ext; simp [hx,norm]
        · simp [hx,norm]
      right_inv := by intro x;exact sub_add_cancel _ _
      map_add' := by intro x y; simp [add_smul];abel
      map_smul' := by intro c x;simp [mul_smul] }
  have intertwine : F.symm.conj L = A.prodMap (1 : Module.End ℚ ℚ) := by
    apply LinearMap.ext
    rintro ⟨x,c⟩
    apply F.injective
    change F (F.symm (L (F (x,c)))) = F (A x,c)
    rw [F.apply_symm_apply]
    change L (x.val + c • u) = L x.val + c • u
    rw [map_add,map_smul,fix]
  have dim := F.finrank_eq
  rw [finrank_prod,Module.finrank_self] at dim
  rw [←F.symm.charpoly_conj L,intertwine,LinearMap.charpoly_prodMap,
    nil.charpoly_eq_X_pow_finrank,LinearMap.charpoly_one,Module.finrank_self,pow_one,←dim,
    Nat.add_sub_cancel]

open Polynomial Module

private theorem finite_charpoly (q n k : ℕ) (mixed : Mixed N q n k) :
    (T q n h).charpoly = X^(2^n*N-1) * (X-1) := by
  let V := StateTest n N
  let u : V := fun _ _ => 1
  let x : Fin (2^n) := ⟨0,by positivity⟩
  let p : V →ₗ[ℚ] ℚ :=
    { toFun := fun f => ((T q n h ^ k) f) x 0
      map_add' := by intro f g;rw [map_add];rfl
      map_smul' := by intro c f;rw [map_smul];rfl }
  have fix : T q n h u = u := by
    funext i j
    exact flat h n (fun _ _ => 1) 1 (by intros;rfl) _ i.isLt (q*j+1)
  have norm : p u = 1 := by
    change ((T q n h ^ k) u) x 0 = 1
    have e (t : ℕ) : (T q n h ^ t) u = u := by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ',mul_apply_eq_comp,ih,fix]
    rw [e]
  have mix (f : V) : (T q n h ^ k) f = p f • u := by
    let g : ℕ → Test N := fun y => f ⟨y%2^n,Nat.mod_lt _ (by positivity)⟩
    have e : (fun i : Fin (2^n) => g i.val) = f := by
      funext i
      simp only [g,Nat.mod_eq_of_lt i.isLt]
    have a (i : Fin (2^n)) : ((T q n h ^ k) f) i = (step q n)^[k] g i.val := by
      simpa only [e] using applied h q n k g i
    funext i j
    change ((T q n h ^ k) f) i j = ((T q n h ^ k) f) x 0 * 1
    rw [a,a,mul_one]
    exact mixed g i x i.isLt x.isLt j 0
  rw [split_charpoly _ u p k fix norm mix]
  have dim : finrank ℚ (StateTest n N) = 2^n*N := by
    rw [finrank_pi_fintype]
    simp [Test,ZMod.card]
  rw [dim]

end JointMixing
namespace JointCode

def step (q r : ℕ) := if r % 2 = 1 then (q*r+1)/2 else r/2

/-- The initial parity is the least significant bit. -/
def prefixBits (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => 2*prefixBits q n (step q r) + r%2

/-- The n bits following the known odd parity of 2x+1. -/
def code (q n x : ℕ) := prefixBits q n (step q (2*x+1))

variable {q n i x y r s : ℕ}

theorem bits_lt (q n r : ℕ) : prefixBits q n r < 2^n := by
  induction n generalizing r with
  | zero => simp [prefixBits]
  | succ n ih =>
    rw [prefixBits,pow_succ']
    have := ih (step q r)
    omega

theorem code_lt (q n x : ℕ) : code q n x < 2^n := bits_lt _ _ _

private theorem doubled (ho : Odd q) (r : ℕ) :
    2*step q r = if r%2 = 1 then q*r+1 else r := by
  unfold step
  split
  · rename_i hr
    have hh := Nat.odd_iff.mp (ho.mul (Nat.odd_iff.mpr hr))
    omega
  · omega

private theorem step_eq (ho : Odd q) (hp : r%2 = s%2) :
    (step q r ≡ step q s [MOD 2^n]) ↔ (r ≡ s [MOD 2^(n+1)]) := by
  rw [←Nat.ModEq.mul_left_cancel_iff' (by decide : (2:ℕ) ≠ 0),
    doubled ho,doubled ho,hp,←pow_succ']
  split
  · exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime (ho.coprime_two_left.pow_left _)
        (h.add_right_cancel' 1),fun h => (h.mul_left q).add_right 1⟩
  · rfl

theorem bits_eq (ho : Odd q) :
    prefixBits q n r = prefixBits q n s ↔ r ≡ s [MOD 2^n] := by
  induction n generalizing r s with
  | zero => simp [prefixBits,Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    rw [prefixBits,prefixBits]
    constructor
    · intro e
      have hp : r%2 = s%2 := by omega
      exact (step_eq ho hp).mp (ih.mp (by omega))
    · intro h
      have hp : r%2 = s%2 := h.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero n))
      rw [ih.mpr ((step_eq ho hp).mpr h),hp]

theorem code_eq (ho : Odd q) :
    code q n x = code q n y ↔ x ≡ y [MOD 2^n] := by
  have hp : (2*x+1)%2 = (2*y+1)%2 := by omega
  rw [code,code,bits_eq ho,step_eq ho hp,pow_succ']
  exact ⟨fun h => Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) (h.add_right_cancel' 1),
    fun h => (h.mul_left' 2).add_right 1⟩

theorem perm (ho : Odd q) (n : ℕ) :
    ∃ σ : Equiv.Perm (Fin (2^n)), ∀ x : Fin (2^n), (σ x).val = code q n x.val := by
  let f (x : Fin (2^n)) : Fin (2^n) := ⟨code q n x.val,code_lt _ _ _⟩
  have hf : Function.Injective f := by
    intro x y h
    have e : x.val ≡ y.val [MOD 2^n] := (code_eq ho).mp (congrArg Fin.val h)
    rw [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at e
    exact Fin.ext e
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun _ => rfl⟩

theorem bits_succ (q n r : ℕ) : prefixBits q n r ≡ prefixBits q (n+1) r [MOD 2^n] := by
  induction n generalizing r with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    rw [pow_succ']
    exact ((ih (step q r)).mul_left' 2).add_right (r%2)

private theorem delayed (q n i y : ℕ) :
    prefixBits q n (2^i*(2*y+1)) ≡ 2^i*(2*code q n y+1) [MOD 2^n] := by
  induction n generalizing i with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    have hh : code q n y ≡ code q (n+1) y [MOD 2^n] := bits_succ _ _ _
    cases i with
    | zero =>
      rw [pow_zero,one_mul,one_mul,prefixBits,show (2*y+1)%2=1 by omega,pow_succ']
      exact (hh.mul_left' 2).add_right 1
    | succ i =>
      have e (a : ℕ) : step q (2*a) = a := by simp [step]
      rw [pow_succ' 2 i,mul_assoc,mul_assoc,prefixBits,e,
        show 2*(2^i*(2*y+1))%2 = 0 by omega,add_zero,pow_succ']
      exact ((ih i).trans (((hh.mul_left 2).add_right 1).mul_left _)).mul_left' 2

theorem compat (ho : Odd q) :
    JointBinary.hit q n i x y ↔ code q n x ≡ 2^i*(2*code q n y+1) [MOD 2^n] := by
  have e : q*(2*x+1)+1 = 2*step q (2*x+1) := by
    rw [doubled ho,ite_eq_left (by omega)]
  rw [JointBinary.hit,e,pow_succ' 2 i,mul_assoc,pow_succ',
    Nat.ModEq.mul_left_cancel_iff' (by decide : (2:ℕ) ≠ 0),←bits_eq ho]
  have h := delayed q n i y
  constructor
  · intro he
    unfold code at *
    rwa [he]
  · intro he
    have hm := he.trans h.symm
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (code_lt _ _ _),Nat.mod_eq_of_lt (bits_lt _ _ _)] at hm

end JointCode

namespace JointMixing
open Finset
variable {N : ℕ}

def atom (y : ℕ) (v : ZMod N) (x : ℕ) (z : ZMod N) : ℚ :=
  if x=y ∧ z=v then 1 else 0

private def term (n x y : ℕ) (w v : ZMod N) (i : ℕ) : ℝ :=
  if x ≡ 2^i*(2*y+1) [MOD 2^n] ∧ v=(2⁻¹)^(i+1)*w then (1/2:ℝ)^(i+1) else 0

private def value (n x y : ℕ) (w v : ZMod N) : ℝ := ∑' i, term n x y w v i

private lemma start (n x y : ℕ) (w v : ZMod N) :
    value n x y w v = term n x y w v 0 + ∑' i, term n x y w v (i+1) := by
  have hs : Summable (term n x y w v) := by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_two.comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.succ.inj h))
    · intro i; unfold term; split <;> positivity
    · intro i; unfold term; simp only [Function.comp_apply]; split <;> simp
  exact (hs.tsum_eq_zero_add)

private lemma decrease (n x y b u z : ℕ) (w v : ZMod N)
    (e : ∀ i, x ≡ 2^(i+1)*(2*y+1) [MOD 2^n] ↔ u ≡ 2^i*(2*z+1) [MOD 2^b]) :
    (∑' i, term n x y w v (i+1)) = (1/2:ℝ)*value b u z (2⁻¹*w) v := by
  rw [value,←tsum_mul_left]
  apply tsum_congr
  intro i
  unfold term
  simp only [e]
  rw [pow_succ (2⁻¹:ZMod N) (i+1),mul_assoc,pow_succ (1/2:ℝ) (i+1)]
  split <;> simp [mul_comm]

private lemma halve (x : ℕ) (w v : ZMod N) :
    2*value 0 x 0 w v = (atom 0 v 0 (2⁻¹*w):ℝ) + value 0 x 0 (2⁻¹*w) v := by
  rw [start,decrease 0 x 0 0 x 0 w v (fun _ => by simp [Nat.modEq_one])]
  by_cases e : v = 2⁻¹*w
  · simp [term,Nat.modEq_one,atom,e]; ring
  · simp [term,atom,e,Ne.symm e]

variable [NeZero N]

private lemma base (h : (2 : ZMod N)*2⁻¹ = 1) (x : ℕ) (f : Test N) (c : ℚ) (v : ZMod N)
    (hf : ∀ z, f z = c*atom 0 v 0 z) (w : ZMod N) :
    (geom f w:ℝ) = c*value 0 x 0 w v := by
  let D (z : ZMod N) := (geom f z:ℝ) - c*value 0 x 0 z v
  have eq (z : ZMod N) : 2*D z = D (2⁻¹*z) := by
    have a := congrFun (recover h f) (2⁻¹*z)
    change 2*geom _ (2*(2⁻¹*z)) - _ = _ at a
    rw [← mul_assoc,h,one_mul,hf] at a
    have b := congrArg (fun u : ℚ => (u:ℝ)) a
    push_cast at b
    unfold D
    linarith only [b,congrArg (fun u : ℝ => c*u) (halve x z v)]
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun r => |D r|) univ_nonempty
  have hh := hz (2⁻¹*z) (mem_univ _)
  rw [←eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hz w (mem_univ _)).trans
    (by linarith)) (abs_nonneg _)))

omit [NeZero N] in
private lemma odd_value (n x y : ℕ) (hx : x < 2^(n+1)) (ho : x%2=1)
    (w v : ZMod N) :
    value (n+1) x y w v = (1/2:ℝ)*(atom (y%2^n) v (x/2) (2⁻¹*w):ℝ) := by
  rw [start]
  have e (i : ℕ) : term (n+1) x y w v (i+1) = 0 := by
    have a : ¬x ≡ 2^(i+1)*(2*y+1) [MOD 2^(n+1)] := by
      intro h
      have b := h.of_dvd (show 2 ∣ 2^(n+1) by rw [pow_succ];exact dvd_mul_left _ _)
      rw [pow_succ',mul_assoc,Nat.ModEq,Nat.mul_mod_right] at b
      omega
    simp [term,a]
  have hxy : x ≡ 2*y+1 [MOD 2^(n+1)] ↔ x/2=y%2^n := by
    have he : x = 2*(x/2)+1 := by omega
    have hh : x/2 < 2^n := by rw [pow_succ] at hx;omega
    conv_lhs => lhs; rw [he]
    rw [pow_succ',Nat.ModEq.add_iff_right Nat.ModEq.rfl,
      Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0),Nat.ModEq,Nat.mod_eq_of_lt hh]
  simp only [e,tsum_zero,add_zero]
  simp only [term,pow_zero,one_mul,hxy,Nat.zero_add,pow_one,atom,eq_comm (a:=v)]
  split <;> simp

omit [NeZero N] in
private lemma even_value (n x y : ℕ) (ho : x%2 ≠ 1) (w v : ZMod N) :
    value (n+1) x y w v = (1/2:ℝ)*value n (x/2) (y%2^n) (2⁻¹*w) v := by
  have a : ¬ x ≡ 2*y+1 [MOD 2^(n+1)] := by
    intro e
    have b := e.of_dvd (show 2 ∣ 2^(n+1) by rw [pow_succ];exact dvd_mul_left _ _)
    rw [Nat.ModEq] at b
    omega
  rw [start,show term (n+1) x y w v 0 = 0 by simp [term,a],zero_add]
  apply decrease
  intro i
  have hh : x = 2*(x/2) := by omega
  conv_lhs => lhs; rw [hh]
  rw [pow_succ' 2 n,pow_succ' 2 i,mul_assoc,Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)]
  have hc := (((Nat.mod_modEq y (2^n)).mul_left 2).add_right 1).mul_left (2^i)
  exact ⟨fun e => e.trans hc.symm,fun e => e.trans hc⟩

omit [NeZero N] in
private lemma avg_atom (n y : ℕ) (hy : y < 2^(n+1)) (c : ℚ) (v : ZMod N)
    (f : ℕ → Test N) (hf : ∀ a < 2^(n+1), ∀ z, f a z = c * atom y v a z)
    (a : ℕ) (ha : a < 2^n) (z : ZMod N) :
    avg n f a z = c/2 * atom (y%2^n) v a z := by
  rw [pow_succ] at hy hf
  rw [avg,hf a (by omega),hf (a+2^n) (by omega)]
  unfold atom
  by_cases ez : z = v
  case neg => simp [ez]
  simp only [ez,and_true]
  by_cases h : y < 2^n
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> first | omega | ring
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> first | omega | ring

private lemma weighted (h : (2 : ZMod N)*2⁻¹ = 1)
    (n x y : ℕ) (hx : x < 2^n) (hy : y < 2^n) (w v : ZMod N)
    (c : ℚ) (f : ℕ → Test N) (hf : ∀ a < 2^n, ∀ z, f a z = c * atom y v a z) :
    (scan n f x w:ℝ) = c * value n x y w v := by
  induction n generalizing x y w c f with
  | zero =>
    have : y=0 := by simp at hy; omega
    subst y
    rw [scan]
    exact base h x _ c v (hf 0 (by decide)) w
  | succ n ih =>
    have hx' : x/2 < 2^n := by rw [pow_succ] at hx; omega
    have h' := avg_atom n y hy c v f hf
    rw [scan]
    split
    next ho =>
      change (avg n f (x/2) (2⁻¹*w):ℝ) = _
      rw [h' _ hx',odd_value n x y hx ho]
      push_cast
      ring
    next ho =>
      rw [ih (x/2) (y%2^n) hx' (Nat.mod_lt _ (by positivity)) _ _ _ h',
        even_value n x y ho]
      push_cast
      ring

theorem scan_atom (h : (2 : ZMod N)*2⁻¹ = 1)
    (n x y : ℕ) (hx : x < 2^n) (hy : y < 2^n) (w v : ZMod N) :
    (scan n (atom y v) x w:ℝ) = ∑' i : ℕ,
      if x ≡ 2^i*(2*y+1) [MOD 2^n] ∧ v=(2⁻¹)^(i+1)*w then (1/2:ℝ)^(i+1) else 0 := by
  have a := weighted h n x y hx hy w v 1 (atom y v) (fun _ _ _ => (one_mul _).symm)
  rw [Rat.cast_one,one_mul] at a
  exact a

theorem scan_atom_mod (h : (2 : ZMod N)*2⁻¹ = 1)
    (n x y : ℕ) (hy : y < 2^n) (w v : ZMod N) :
    (scan n (atom y v) (x%2^n) w:ℝ) = ∑' i : ℕ,
      if x ≡ 2^i*(2*y+1) [MOD 2^n] ∧ v=(2⁻¹)^(i+1)*w then (1/2:ℝ)^(i+1) else 0 := by
  rw [scan_atom h n _ y (Nat.mod_lt _ (by positivity)) hy]
  apply tsum_congr
  intro i
  split_ifs <;> simp_all [Nat.ModEq]

end JointMixing

namespace JointMixing
open Function
variable {N : ℕ} [NeZero N] (h : (2 : ZMod N)*2⁻¹ = 1)
include h
private theorem fixed_time (q n t : ℕ) :
    JointKernel.Uniform (n:=n) (N:=N) (T q n h) t ↔ Mixed N q n t := by
  constructor
  · intro e f x y hx hy i j
    have b := e (fun u => f u.val) ⟨x,hx⟩ ⟨y,hy⟩ i j
    rw [applied h,applied h] at b
    exact b
  · intro e f x y i j
    let g : ℕ → Test N := fun y => f ⟨y%2^n,Nat.mod_lt _ (by positivity)⟩
    have b : (fun i : Fin (2^n) => g i.val) = f := by
      funext i
      simp only [g,Nat.mod_eq_of_lt i.isLt]
    rw [←b,applied h,applied h]
    exact e g x y x.isLt y.isLt i j
end JointMixing

namespace JointKernel
open JointMixing
theorem result : Claim := by
  intro q b n _ hq ho hb
  obtain ⟨σ,hσ⟩ := JointCode.perm ho n
  have h : (2 : ZMod (q^b))*2⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 2 ((Nat.coprime_two_left.mpr ho).pow_right b)
  obtain ⟨a,d⟩ := JointMixing.result q b n hq ho hb
  refine ⟨σ,T q n h,?_,finite_charpoly h q n _ a,(fixed_time h q n _).mpr a,
    fun t ht e => d t ht ((fixed_time h q n t).mp e)⟩
  intro x y w v
  have eq : T q n h (delta (σ y) v) (σ x) w =
      scan n (atom (σ y).val v) (σ x).val (q*w+1) := by
    apply congrFun (scan_eq n (fun z => delta (σ y) v ⟨z%2^n,Nat.mod_lt _ (by positivity)⟩)
      (atom (σ y).val v) _ _ (σ x).isLt) (q*w+1)
    intro z hz
    ext k
    simp [delta,atom,Fin.ext_iff,Nat.mod_eq_of_lt hz]
  rw [eq,scan_atom h n _ _ (σ x).isLt (σ y).isLt]
  simp only [entry,hσ,JointCode.compat ho]
#print axioms result
end JointKernel

namespace JointKernel

theorem entry_eq_row {q m n : ℕ} (x y : Fin (2^n)) (w : ℕ) (v : ZMod (q*m))
    (j : Fin m) (hj : w ≡ j.val [MOD m]) :
    entry q (q*m) n x y w v = JointArithmetic.row q m n x.val j (y.val, v) := by
  have e : (q : ZMod (q*m))*w = (q : ZMod (q*m))*j.val := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hj.mul_left' q)
  rw [JointArithmetic.series_any, entry]
  apply tsum_congr
  intro i
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  simp only [JointLabels.lab, e, mul_comm ((2 : ZMod (q*m))⁻¹ ^ (i+1))]

#print axioms entry_eq_row
end JointKernel

namespace JointArithmetic

theorem collatzRank : CollatzRank := by
  intro u v
  have h3 : JointLabels.h 3 = 2 := by
    unfold JointLabels.h
    exact orderOf_eq_prime (by decide) (by decide)
  have ho : Odd 3 := by decide
  rw [closed 3 (3^v) (u+2) le_rfl ho ho.pow, h3, ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [pow_add, pow_add, pow_succ (3 : ℕ)]
  have e : 2^u * 2^2 - 2^u = 2^u * 3 := by omega
  rw [e, show 2^u * 2^3 * (3^v * 3) = 3^v * (2^u * 3) * 8 by ring]
  exact (Nat.mul_div_cancel _ (by decide : 0 < 8)).symm

#print axioms collatzRank
end JointArithmetic
