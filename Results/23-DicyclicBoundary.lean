/-
Exact counts for half-size subsets of dicyclic groups

Let G be the dicyclic group of order 4n, with n odd. Among subsets A
of size 2n, how often is |AA| larger than, smaller than or equal to
|AA⁻¹|? Divisor sums give all three counts.

We also count the interval family of Mandal and Neetu for both parities
of n ≥ 2.

---

In particular, along odd n the two strict counts are asymptotic to
4^n and 4n · 2^n respectively. Estimates gives explicit error bounds.

For earlier bounds see S. Mandal and Neetu, Exact and asymptotic counts
of MSTD, MDTS, and balanced sets in dicyclic groups, Theorems 1.8 and 1.9.
https://arxiv.org/abs/2602.09073v1

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
namespace Boundary
open Finset Function
open scoped Classical
set_option autoImplicit false

abbrev Word (N : ℕ) := ZMod N → Bool
variable {N n : ℕ} [NeZero N] [NeZero n]
abbrev C (n : ℕ) := ZMod (2*n)
def size (R : Word N) : ℕ := ∑ i, (R i).toNat

def absent (R F : Word N) (f : ZMod N → ZMod N) :=
  ∀ i, R i = true → F (f i) = false

/-- Missing labels for AA and AA⁻¹. Encode a subset as rotation exponents
R and exponents F in the coset a^i b, where b² = a^n and ba = a⁻¹b. -/
def rp (R F : Word (2*n)) (t : C n) :=
  absent R R (fun i => t-i) ∧ absent F F (fun i => i+(t-n))
def rq (R F : Word (2*n)) (t : C n) :=
  absent R R (fun i => i+t) ∧ absent F F (fun i => i+t)
def op (R F : Word (2*n)) (t : C n) :=
  absent R F (fun i => t-i) ∧ absent R F (fun i => t+i)
def oq (R F : Word (2*n)) (t : C n) :=
  absent R F (fun i => t-i) ∧ absent R F (fun i => t-i+n)

def loss {X : Type} [Fintype X] (P : X → Prop) : ℕ := #{i | P i}
def prodLoss (R F : Word (2*n)) := loss (rp R F) + loss (op R F)
def quotLoss (R F : Word (2*n)) := loss (rq R F) + loss (oq R F)
/-- More products than right quotients, hence fewer missing products. -/
def win (R F : Word (2*n)) := prodLoss R F < quotLoss R F
def lose (R F : Word (2*n)) := quotLoss R F < prodLoss R F

def Half (R F : Word (2*n)) := size R + size F = 2*n
def Sym (R : Word N) := ∀ i, R (-i) = R i
def Stable (R : Word (2*n)) := ∀ i, R (i+n) = R i
def Trans (R : Word (2*n)) := ∀ i, R (i+n) = !R i
def p (R : Word N) : ℕ := minimalPeriod (fun S : Word N => fun i => S (i+1)) R

/-- Exact-period counts, with optional negation symmetry. -/
def periods (N : ℕ) [NeZero N] (s : Prop) (d : ℕ) :=
  loss (fun R : Word N => (s → Sym R) ∧ p R = d)

def W (f : ℕ → ℕ) (k : ℕ) := ∑ d ∈ k.divisors, d*f d

def count (n : ℕ) [NeZero n] (P : Word (2*n) → Word (2*n) → Prop) :=
  ∑ R, loss (fun F => Half R F ∧ P R F)

def OddCounts (n : ℕ) [NeZero n] :=
  let U := periods (2*n) False
  let H := periods (2*n) True
  (∀ d ∈ (2*n).divisors,
      (∑ j ∈ d.divisors, U j) = 2^d ∧ (∑ j ∈ d.divisors, H j) = 2^(d/2+1)) ∧
  count n win + 3*W H n = 4^n + W U n ∧
  count n lose + 3*W H n = W H (2*n)

/-- Use the n rotation exponents r through r+n−1 modulo 2n. -/
def interval (n : ℕ) [NeZero n] (r : ℕ) : Word (2*n) := fun i => decide ((i-r).val < n)
def intervals (n : ℕ) [NeZero n] (P : Word (2*n) → Word (2*n) → Prop) :=
  ∑ r ∈ range (n+1), loss (fun F => size F = n ∧ P (interval n r) F)

def IntervalCounts (n : ℕ) [NeZero n] :=
  (Odd n → intervals n win + 2*n = (n+1)*2^n ∧ intervals n lose = 0) ∧
  (Even n → intervals n win = (n+1)*2^n ∧
     intervals n lose = ∑ r ∈ range (n+1), 2^Nat.gcd (2*n) (2*r+n-1))

def balanced (R F : Word (2*n)) := prodLoss R F = quotLoss R F
def Totals (n : ℕ) [NeZero n] :=
  count n win + count n lose + count n balanced = (4*n).choose (2*n) ∧
  intervals n win + intervals n lose + intervals n balanced =
    (n+1)*(2*n).choose n

def Estimates (n : ℕ) [NeZero n] :=
  count n win ≤ 4^n + n*2^n ∧
  4^n ≤ count n win + 3*(n*2^(n/2+1)) ∧
  count n lose ≤ 4*n*2^n ∧
  4*n*2^n ≤ count n lose + 3*(n*2^(n/2+1)) + 2*n*(2*n*2^(n/2+1))

def Claim : Prop := ∀ (n : ℕ) [NeZero n],
  (Odd n → OddCounts n) ∧ (1 < n → IntervalCounts n) ∧ Totals n

end Boundary
end

/-! ## Proofs -/

noncomputable section
namespace Boundary
open Finset Function
open scoped Classical
set_option autoImplicit false
variable {N n : ℕ} [NeZero N] [NeZero n]

private def anti (R : Word N) (t : ZMod N) := ∀ i, R (i+t) = !R i
private def mate (R : Word N) (t : ZMod N) : Word N := fun x => !R (t-x)
private def Fits (R F : Word N) := ∃ t, F = mate R t

private theorem complete {R F : Word N} {f : ZMod N → ZMod N}
    (hf : Bijective f) (h : absent R F f) :
    size R + size F ≤ N ∧ (size R + size F = N → ∀ i, F (f i) = !R i) := by
  have e : size R + size F = ∑ i, ((R i).toNat + (F (f i)).toNat) := by
    rw [sum_add_distrib]
    exact congrArg (size R + ·) ((Equiv.ofBijective f hf).sum_comp (fun i => (F i).toNat)).symm
  have h1 (i) (_ : i ∈ univ) : (R i).toNat + (F (f i)).toNat ≤ 1 := by
    cases z : R i
    · cases F (f i) <;> decide
    · rw [h i z]; decide
  have hn : ∑ _ : ZMod N, (1 : ℕ) = N := by simp [ZMod.card]
  rw [e]
  refine ⟨(sum_le_sum h1).trans_eq hn, ?_⟩
  intro he i
  have ht := (sum_eq_sum_iff_of_le h1).mp (he.trans hn.symm) i (mem_univ i)
  cases a : R i <;> cases b : F (f i) <;> simp_all

private theorem rot {R F : Word (2*n)} (hh : Half R F)
    (f g : C n → C n) (hf : Bijective f) (hg : Bijective g) :
    absent R R f ∧ absent F F g ↔
      (∀ i, R (f i) = !R i) ∧ (∀ i, F (g i) = !F i) := by
  constructor
  · rintro ⟨hr,hf'⟩
    obtain ⟨a,b⟩ := complete hf hr
    obtain ⟨c,d⟩ := complete hg hf'
    unfold Half at hh
    exact ⟨b (by omega),d (by omega)⟩
  · rintro ⟨a,b⟩
    exact ⟨fun i hi => by simp [a,hi], fun i hi => by simp [b,hi]⟩

omit [NeZero N] in
private theorem sub_bij (t : ZMod N) : Bijective (fun i => t-i) :=
  (show Involutive (fun i => t-i) from fun i => by simp).bijective

private theorem cross {R F : Word (2*n)} (hh : Half R F)
    (t : C n) (g : C n → C n) (hg : Bijective g) :
    absent R F (fun i => t-i) ∧ absent R F g ↔
      F = mate R t ∧ (∀ i, R (t-g i) = R i) := by
  constructor
  · rintro ⟨h,k⟩
    have e : F = mate R t := by
      funext i; simpa [mate] using (complete (sub_bij t) h).2 hh (t-i)
    refine ⟨e,fun i => ?_⟩
    simpa [e,mate] using (complete hg k).2 hh i
  · rintro ⟨rfl,h⟩
    exact ⟨fun i hi => by simp [mate,hi],fun i hi => by simp [mate,h,hi]⟩

omit [NeZero n] in
private theorem twice : (n : C n)+n = 0 := by rw [←two_mul]; norm_cast; simp

omit [NeZero N] in
private theorem anti_odd {R : Word N} {t : ZMod N} (h : anti R t) {d : ℕ}
    (hd : Odd d) : anti R (d*t) := by
  obtain ⟨k,rfl⟩ := hd
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro i
    rw [show i + (↑(2*(k+1)+1 : ℕ) : ZMod N)*t = (i+↑(2*k+1 : ℕ)*t+t)+t by push_cast; ring]
    rw [h,h,ih,Bool.not_not]

omit [NeZero N] in
private theorem not_zero (R : Word N) : ¬anti R 0 := by
  intro h; have := h 0; simp at this

private theorem anti_n {R : Word (2*n)} {t : C n} (h : anti R t) (hn : Odd n) :
    Trans R := by
  have k := anti_odd h hn
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective t
  rcases Nat.even_or_odd a with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [show (n : C n)*↑(i+i) = 0 by push_cast; rw [mul_add, ←add_mul,twice,zero_mul]] at k
    exact (not_zero _ k).elim
  · rw [show (n : C n)*↑(2*i+1) = n by push_cast; rw [mul_add,←mul_assoc,mul_two,twice,zero_mul,zero_add,mul_one]] at k
    exact k

private theorem rq_iff {R F : Word (2*n)} (hh : Half R F) (t : C n) :
    rq R F t ↔ anti R t ∧ anti F t :=
  rot hh _ _ (Equiv.addRight t).bijective (Equiv.addRight t).bijective

private theorem rp_iff {R F : Word (2*n)} (hh : Half R F) (t : C n) :
    rp R F t ↔ (∀ i, R (t-i) = !R i) ∧ anti F (t-n) :=
  rot hh _ _ (sub_bij t) (Equiv.addRight (t-n)).bijective

private theorem op_iff {R F : Word (2*n)} (hh : Half R F) (t : C n) :
    op R F t ↔ F = mate R t ∧ Sym R := by
  simpa [Sym,op,C] using cross hh t (fun i => t+i) (Equiv.addLeft t).bijective

private theorem oq_iff {R F : Word (2*n)} (hh : Half R F) (t : C n) :
    oq R F t ↔ F = mate R t ∧ Stable R := by
  have e (i : C n) : t - (t-i+n) = i+n := by
    linear_combination -(twice (n:=n))
  simpa [Stable,oq,C,e] using cross hh t (fun i => t-i+n)
    ((Equiv.addRight (n:C n)).bijective.comp (sub_bij t))

private theorem no_rp {R F : Word (2*n)} (hh : Half R F) (hn : Odd n) (t : C n) :
    ¬rp R F t := by
  rw [rp_iff hh]
  rintro ⟨a,b⟩
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective t
  rcases Nat.even_or_odd k with ⟨i,rfl⟩|⟨i,rfl⟩
  · have := a i; simp at this
  · have h := anti_odd b hn
    obtain ⟨j,hj⟩ := hn
    have he : (n : C n) * (↑(2*i+1 : ℕ) - ↑n) = 0 := by
      have ht : (n : C n) * 2 = 0 := by rw [mul_two,twice]
      rw [show (↑(2*i+1 : ℕ) - (n : C n)) = 2*((i : C n)-j) by
        rw [congrArg (fun j : ℕ => (j : C n)) hj]
        push_cast; ring, ←mul_assoc,ht,zero_mul]
    rw [he] at h; exact not_zero _ h

private theorem lc {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) :
    loss P = loss Q := by rw [show P = Q from funext fun i => propext (h i)]
private theorem lz {X : Type} [Fintype X] {P : X → Prop} (h : ∀ x, ¬P x) :
    loss P = 0 := by simp [loss,h]

omit [NeZero n] in
private theorem incompatible {R : Word (2*n)} (h : Trans R) : ¬Stable R := by
  intro k; have e := h 0; rw [k] at e; simp at e

omit [NeZero n] in

private theorem mate_trans {R : Word (2*n)} (t : C n) (h : Trans R) :
    Trans (mate R t) := by
  intro i
  have e : t-(i+n) = t-i+n := by linear_combination -(twice (n:=n))
  simp [mate,e,h _]

private theorem mate_half (R : Word (2*n)) (t : C n) : Half R (mate R t) := by
  unfold Half size
  have h := (Equiv.ofBijective _ (sub_bij t)).sum_comp (fun i => (mate R t i).toNat)
  rw [←h,←sum_add_distrib]
  trans ∑ _ : C n, 1
  · apply sum_congr rfl
    intro i _
    change (R i).toNat + (mate R t (t-i)).toNat = 1
    simp [mate]; cases R i <;> decide
  · simp [C,ZMod.card]

private theorem anti_size {R : Word (2*n)} {t : C n} (h : anti R t) : size R = n := by
  have e := Equiv.sum_comp (Equiv.addRight t) (fun i => (R i).toNat)
  have a : size R + size R = 2*n := by
    unfold size
    trans ∑ _ : C n, 1
    conv_lhs => rhs; rw [←e]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (R i).toNat + (R (i+t)).toNat = 1
    rw [h]; cases R i <;> decide
    simp [C,ZMod.card]
  omega

private theorem lperm {X : Type} [Fintype X] {P Q : X → Prop} (e : Equiv.Perm X)
    (h : ∀ x, P x ↔ Q (e x)) : loss P = loss Q := by
  apply card_bij (fun x _ => e x)
  · simp [h]
  · exact fun _ _ _ _ h => e.injective h
  · intro x hx
    refine ⟨e.symm x, ?_, by simp⟩
    simpa [h] using (show Q x from (mem_filter.mp hx).2)

private theorem cancel {R F : Word (2*n)} (hh : Half R F) (tr : Trans R)
    (sy : Sym R) (fi : Fits R F) : loss (op R F) = loss (rq R F) := by
  obtain ⟨t,rfl⟩ := fi
  apply lperm ((Equiv.subRight t).trans (Equiv.addRight (n:C n)))
  intro j
  rw [op_iff hh,rq_iff hh,and_iff_left sy]
  change _ ↔ anti R (j-t+n) ∧ anti (mate R t) (j-t+n)
  have he : mate R t = mate R j ↔ anti R (j-t+n) := by
    constructor
    · intro h i
      have a := congrFun h (t-i)
      simp [mate] at a
      rw [←add_assoc,tr,show i+(j-t)=j-(t-i) by abel,←a]
    · intro h
      funext i
      have a := h (t-i)
      rw [←add_assoc,tr,show t-i+(j-t)=j-i by abel] at a
      exact a.symm
  rw [he]
  refine (and_iff_left_of_imp ?_).symm
  intro a i
  have e := a (t-(i+(j-t+n)))
  rw [show t-(i+(j-t+n))+(j-t+n) = t-i by abel] at e
  simp [mate,e]

private def I (P : Prop) := if P then 1 else 0
private theorem iloss {X : Type} [Fintype X] (P : X → Prop) :
    ∑ x, I (P x) = loss P := by simp [I,loss]

private def shift (R : Word N) : Word N := fun i => R (i+1)
omit [NeZero N] in
private theorem it (R : Word N) (d : ℕ) (i : ZMod N) : (shift^[d] R) i = R (i+d) := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply']
    unfold shift at *
    rw [ih]; push_cast; congr 1; abel

omit [NeZero N] in
private theorem pd (R : Word N) (d : ℕ) : p R ∣ d ↔ ∀ i, R (i+d) = R i := by
  change minimalPeriod shift R ∣ d ↔ _
  rw [←isPeriodicPt_iff_minimalPeriod_dvd,IsPeriodicPt,IsFixedPt,funext_iff]
  simp [it]

omit [NeZero N] in
private theorem pn (R : Word N) : p R ∣ N := by simp [pd]
private theorem pp (R : Word N) : 0 < p R := Nat.pos_of_dvd_of_pos (pn R) (NeZero.pos N)

private theorem mates (R : Word N) : loss (Fits R) = p R := by
  symm
  conv_lhs => rw [←card_range (p R)]
  unfold loss
  apply card_bij (fun (d : ℕ) _ => mate R d)
  · exact fun d _ => mem_filter.mpr ⟨mem_univ _,d,rfl⟩
  · intro a ha b hb h
    apply iterate_injOn_Iio_minimalPeriod (f:=shift) (x:=R) (mem_range.mp ha) (mem_range.mp hb)
    funext i
    simpa [it,mate,add_comm] using congrFun h (-i)
  · intro F hF
    obtain ⟨t,rfl⟩ := (mem_filter.mp hF).2
    obtain ⟨d,rfl⟩ := ZMod.natCast_zmod_surjective t
    refine ⟨d%p R,mem_range.mpr (Nat.mod_lt _ (pp R)),?_⟩
    funext i
    have he : shift^[d%p R] R = shift^[d] R := iterate_mod_minimalPeriod_eq
    simp only [mate,sub_eq_add_neg,add_comm _ (-i)]
    rw [←it R (d%p R) (-i),he,it]

private theorem point (R F : Word (2*n)) (hn : Odd n) :
    let K := I (Sym R ∧ Stable R ∧ Fits R F) + I (Sym R ∧ Trans R ∧ Fits R F)
    I (Half R F ∧ win R F) + K = I (Trans R ∧ Trans F) + I (Stable R ∧ Fits R F) ∧
    I (Half R F ∧ lose R F) + K = I (Sym R ∧ Fits R F) := by
  dsimp only
  by_cases hh : Half R F
  · have a : 0 < loss (rq R F) ↔ Trans R ∧ Trans F := by
      simp only [loss,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and,rq_iff hh]
      exact ⟨fun ⟨_,h,k⟩ => ⟨anti_n h hn,anti_n k hn⟩,fun ⟨h,k⟩ => ⟨n,h,k⟩⟩
    have b : 0 < loss (op R F) ↔ Sym R ∧ Fits R F := by
      simp [loss,card_pos,Finset.Nonempty,op_iff hh,Fits,and_comm]
    have c : 0 < loss (oq R F) ↔ Stable R ∧ Fits R F := by
      simp [loss,card_pos,Finset.Nonempty,oq_iff hh,Fits,and_comm]
    have d (sy : Sym R) (st : Stable R) : loss (op R F) = loss (oq R F) :=
      lc fun t => by simp [op_iff hh,oq_iff hh,sy,st]
    have e (tr : Trans R) (fi : Fits R F) : Trans F := by
      obtain ⟨t,rfl⟩ := fi; exact mate_trans t tr
    have f : Trans R → ¬Stable R := incompatible
    have g := cancel hh
    simp only [win,lose,prodLoss,quotLoss,lz (no_rp hh hn),zero_add,hh,true_and,I]
    by_cases tr : Trans R <;> by_cases sy : Sym R <;> by_cases st : Stable R <;>
      by_cases fi : Fits R F <;> by_cases tf : Trans F <;>
      simp_all
  · have a : ¬Fits R F := by rintro ⟨t,rfl⟩; exact hh (mate_half _ _)
    have b : ¬(Trans R ∧ Trans F) := by
      rintro ⟨r,f⟩; apply hh; unfold Half
      rw [anti_size (t:=n) r,anti_size (t:=n) f,two_mul]
    simp [hh,I,a,b]

private theorem small (x : ZMod N) : min x.val (-x).val < N/2+1 := by
  by_cases h : x = 0
  · simp [h]
  · let := NeZero.mk h
    rw [ZMod.val_neg_of_ne_zero]; omega

private theorem symcount (N : ℕ) [NeZero N] :
    loss (Sym (N:=N)) = 2^(N/2+1) := by
  let ix (x : ZMod N) : Fin (N/2+1) := ⟨_,small x⟩
  have left (j : Fin (N/2+1)) : ix j.val = j := by
    apply Fin.ext
    have hj := j.isLt
    have hn := NeZero.pos N
    have e : (j.val : ZMod N).val = j.val := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    change min _ _ = _
    by_cases h : (j.val : ZMod N) = 0
    · simp [h] at e ⊢; exact e
    · let := NeZero.mk h
      rw [ZMod.val_neg_of_ne_zero,e]; omega
  rw [show (2:ℕ)^(N/2+1) = #(univ : Finset (Fin (N/2+1) → Bool)) by simp]
  unfold loss
  symm
  apply card_bij (fun f _ x => f (ix x))
  · intro f _
    exact mem_filter.mpr ⟨mem_univ _,fun i => by simp [ix,min_comm]⟩
  · intro f _ g _ h
    funext i; simpa only [left] using congrFun h (i.val : ZMod N)
  · intro R h
    refine ⟨fun i => R i.val,mem_univ _,?_⟩
    funext i
    change R (↑(min i.val (-i).val)) = R i
    rcases min_choice i.val (-i).val with e|e
    · simp [e]
    · rw [e,ZMod.natCast_zmod_val]; exact (mem_filter.mp h).2 i

private theorem filter_mem_iff {X : Type} {P : X → Prop} {x : X} {s : Finset X} :
    x ∈ @filter X P (fun i => Classical.propDecidable (P i)) s ↔ x ∈ s ∧ P x := mem_filter

private theorem pull {d : ℕ} [NeZero d] (hd : d ∣ N) (s : Prop) :
    loss (fun R : Word N => (s → Sym R) ∧ p R ∣ d) = loss (fun R : Word d => s → Sym R) := by
  let f := ZMod.castHom hd (ZMod d)
  have fs : Surjective f := by
    intro j; exact ⟨j.val,by simp⟩
  have sy (R : Word d) : Sym (R ∘ f) ↔ Sym R := by
    constructor
    · intro h i
      obtain ⟨i,rfl⟩ := fs i
      simpa using h i
    · intro h i; simp [h _]
  unfold loss
  symm
  apply card_bij (fun R _ => R ∘ f)
  · intro R h
    refine filter_mem_iff.mpr ⟨mem_univ _,fun hs => (sy R).mpr ((filter_mem_iff.mp h).2 hs),?_⟩
    simp [pd]
  · exact fun R _ S _ h => fs.injective_comp_right h
  · intro R h
    have hr := (filter_mem_iff.mp h).2
    have he : (fun j : ZMod d => R j.val) ∘ f = R := by
      funext i
      have hp : IsPeriodicPt shift d R := isPeriodicPt_iff_minimalPeriod_dvd.mpr hr.2
      have hh := congrFun (hp.iterate_mod_apply i.val) 0
      simp only [it,zero_add,ZMod.natCast_zmod_val] at hh
      simpa only [comp_apply,f,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast] using hh
    exact ⟨_,filter_mem_iff.mpr ⟨mem_univ _,fun hs => (sy _).mp (by rw [he];exact hr.1 hs)⟩,he⟩

private theorem cnt {d : ℕ} (hd : d ∣ N) : loss (fun R : Word N => p R ∣ d) = 2^d := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne'⟩
  simpa [loss,Word,ZMod.card] using pull hd False

private def parity : C n →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) _
private def twist (R : Word (2*n)) : Word (2*n) := fun i =>
  if parity i = 0 then R i else !R i

omit [NeZero n] in
private theorem tw2 (R : Word (2*n)) : twist (twist R) = R := by
  funext i; unfold twist; split <;> simp
omit [NeZero n] in
private theorem twsym (R : Word (2*n)) : Sym (twist R) ↔ Sym R := by
  unfold Sym twist
  apply forall_congr'
  intro i
  simp only [map_neg,neg_eq_zero]
  split <;> simp

omit [NeZero n] in
private theorem twanti (R : Word (2*n)) (d : ℕ) (hd : Odd d) :
    anti (twist R) d ↔ p R ∣ d := by
  have h : (d : ZMod 2) = 1 := by
    obtain ⟨k,rfl⟩ := hd
    push_cast; rw [show (2 : ZMod 2) = 0 by decide]; simp
  rw [pd]
  unfold twist anti
  apply forall_congr'
  intro i
  simp only [map_add,map_natCast,h]
  have e : parity i = 0 ∨ parity i = 1 := (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) _
  rcases e with e|e <;> simp [e,show (1:ZMod 2)+1 = 0 by decide]

omit [NeZero n] in
private theorem twper (R : Word (2*n)) (d : ℕ) (hd : Even d) :
    p (twist R) ∣ d ↔ p R ∣ d := by
  have h : (d : ZMod 2) = 0 := by
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.cast_add,←two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  rw [pd,pd]
  unfold twist
  apply forall_congr'
  intro i
  rw [map_add,map_natCast,h,add_zero]
  split <;> simp

omit [NeZero n] in
private theorem tper (R : Word (2*n)) (hn : Odd n) (hs : Stable R) :
    p (twist R) = 2*p R := by
  have h : p R ∣ n := (pd _ _).mpr hs
  have tr : Trans (twist R) := (twanti R n hn).mpr h
  apply dvd_antisymm
  · rw [twper R _ (even_two_mul _)]
    exact dvd_mul_left _ _
  · rcases Nat.even_or_odd (p (twist R)) with e|o
    · have hh := (twper R _ e).mp (dvd_refl _)
      exact ((Nat.coprime_two_left.mpr (hn.of_dvd_nat h)).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp e) hh)
    · exact (incompatible tr ((pd _ _).mp
        ((Nat.coprime_two_left.mpr o).symm.dvd_of_dvd_mul_left (pn _)))).elim

private theorem divsum (s : Prop) {d : ℕ} (hd : d ∣ N) :
    (∑ j ∈ d.divisors, periods N s j) = if s then 2^(d/2+1) else 2^d := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne'⟩
  trans loss (fun R : Word N => (s → Sym R) ∧ p R ∣ d)
  · simp only [periods,←iloss]
    rw [sum_comm]
    apply sum_congr rfl
    intro R _
    generalize (s → Sym R) = A
    by_cases a : A <;> simp [I,a,eq_comm (a:=p R),Nat.mem_divisors,NeZero.ne d]
  · rw [pull hd s]
    by_cases h : s
    · simpa [h] using symcount d
    · simp [h,loss,Word,ZMod.card]

private theorem weighted (s : Prop) {d : ℕ} (hd : d ∣ N) :
    W (periods N s) d = ∑ R : Word N, I ((s → Sym R) ∧ p R ∣ d) * p R := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne'⟩
  simp only [W,periods,←iloss,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  generalize (s → Sym R) = A
  by_cases a : A <;> simp [I,a,eq_comm (a:=p R),Nat.mem_divisors,NeZero.ne d,mul_ite,ite_mul]

private theorem anticount (t : ℕ) (ht : Odd t) :
    loss (fun R : Word (2*n) => anti R t) = 2^(Nat.gcd (2*n) t) := by
  rw [←cnt (Nat.gcd_dvd_left (2*n) t)]
  symm
  apply lperm (Involutive.toPerm twist tw2)
  intro R
  change _ ↔ anti (twist R) t
  rw [twanti _ _ ht,Nat.dvd_gcd_iff,and_iff_right (pn R)]

private theorem transcount (hn : Odd n) : loss (Trans (n:=n)) = 2^n := by
  change loss (fun R : Word (2*n) => anti R n) = _
  rw [anticount _ hn,Nat.gcd_eq_right (dvd_mul_left _ _)]

private theorem twistweight (hn : Odd n) :
    (∑ R : Word (2*n), I (Sym R ∧ Trans R) * p R) = 2*W (periods (2*n) True) n := by
  rw [weighted _ (dvd_mul_left n 2),mul_sum,
    ←Equiv.sum_comp (Involutive.toPerm twist tw2) (fun R => I (Sym R ∧ Trans R) * p R)]
  apply sum_congr rfl
  intro R _
  change I (Sym (twist R) ∧ anti (twist R) n) * p (twist R) = _
  simp only [twsym,twanti R _ hn,true_implies]
  by_cases hs : p R ∣ n
  · rw [tper R hn ((pd R _).mp hs)]; ring
  · simp [I,hs]

private theorem isum {X : Type} [Fintype X] (A : Prop) (P : X → Prop) :
    ∑ x, I (A ∧ P x) = I A * loss P := by
  by_cases h : A <;> simp [h,iloss,show I True = 1 by simp [I],show I False = 0 by simp [I]]

private theorem fixed (R : Word (2*n)) (hn : Odd n) :
    let k := I (Sym R ∧ Stable R) * p R + I (Sym R ∧ Trans R) * p R
    loss (fun F => Half R F ∧ win R F) + k =
      I (Trans R)*2^n + I (Stable R)*p R ∧
    loss (fun F => Half R F ∧ lose R F) + k = I (Sym R)*p R := by
  have h := sum_congr (s₁:=univ) rfl (fun F _ => (point R F hn).1)
  have k := sum_congr (s₁:=univ) rfl (fun F _ => (point R F hn).2)
  simp only [sum_add_distrib,←and_assoc,isum,mates,transcount hn] at h k
  rw [iloss] at h k
  exact ⟨h,k⟩

theorem oddCounts (hn : Odd n) : OddCounts n := by
  refine ⟨fun d hd => ?_,?_⟩
  · have e := (Nat.mem_divisors.mp hd).1
    exact ⟨by simpa using divsum False e,by simpa using divsum True e⟩
  have h := sum_congr (s₁:=univ) rfl (fun R _ => (fixed R hn).1)
  have k := sum_congr (s₁:=univ) rfl (fun R _ => (fixed R hn).2)
  simp only [sum_add_distrib,←sum_mul,iloss,transcount hn,twistweight hn] at h k
  have hu := weighted False (dvd_mul_left n 2)
  have hs := weighted True (dvd_mul_left n 2)
  have ht := weighted True (dvd_refl (2*n))
  simp only [false_implies,true_and,true_implies,show ∀ R : Word (2*n), p R ∣ n ↔ Stable R from
    fun R => pd R _] at hu hs
  simp only [pn,and_true,true_implies] at ht
  rw [←hs,←hu,←mul_pow,show 2*2=4 by decide] at h
  rw [←hs,←ht] at k
  unfold count
  constructor <;> omega

#print axioms oddCounts

private theorem itr (r : ℕ) : Trans (interval n r) := by
  intro i
  unfold interval
  rw [show i+↑n-↑r = i-↑r+↑n by abel,ZMod.val_add,ZMod.val_natCast,
    Nat.mod_eq_of_lt (show n < 2*n by have := NeZero.pos n;omega)]
  have := (i-↑r).val_lt
  by_cases h : (i-↑r).val < n
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [h]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp [h,show (i-↑r).val+n-2*n<n by omega]

private theorem istart (r : ℕ) (i : C n) :
    interval n r i = true ∧ interval n r (i-1) = false ↔ i = ↑r := by
  unfold interval
  rw [show i-1-↑r = i-↑r-1 by abel]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  have hn := NeZero.pos n
  by_cases h : i = ↑r
  · have : Fact (1 < 2*n) := ⟨by omega⟩
    let : NeZero (1 : C n) := ⟨by intro he;have := congrArg ZMod.val he;rw [ZMod.val_one,ZMod.val_zero] at this;omega⟩
    rw [h,sub_self,zero_sub,ZMod.val_neg_of_ne_zero,ZMod.val_one,ZMod.val_zero]
    simp;omega
  · have e : 0 < (i-↑r).val := by
      by_contra! k
      exact h (sub_eq_zero.mp (by rw [←ZMod.val_eq_zero];omega))
    have a : (i-↑r-1).val = (i-↑r).val-1 := by
      have : Fact (1 < 2*n) := ⟨by omega⟩
      rw [ZMod.val_sub (by rw [ZMod.val_one];exact e),ZMod.val_one]
    rw [a]
    simp [h];omega

private theorem iper (r : ℕ) (t : C n) (h : ∀ i, interval n r (i+t) = interval n r i) :
    t = 0 := by
  have k := (istart (n:=n) r r).mpr rfl
  have e := (istart (n:=n) r (↑r+t)).mp (by
    rw [show (r : C n) + t - 1 = r - 1 + t by abel,h,h];exact k)
  exact add_left_cancel (e.trans (add_zero _).symm)

private theorem ip (r : ℕ) : p (interval n r) = 2*n := by
  apply dvd_antisymm (pn _)
  rw [←ZMod.natCast_eq_zero_iff]
  exact iper r _ ((pd _ _).mp (dvd_refl _))

private theorem ia (r : ℕ) (t : C n) : anti (interval n r) t ↔ t = n := by
  refine ⟨fun h => sub_eq_zero.mp (iper (n:=n) r (t-(n:C n)) ?_),fun h => h.symm ▸ itr r⟩
  intro i
  rw [show i+(t-(n:C n)) = i+t+↑n by linear_combination -(twice (n:=n)),itr,h,Bool.not_not]

private theorem reflect (r : ℕ) (i : C n) : interval n r (2*↑r-1-i) = !interval n r i := by
  have hn := NeZero.pos n
  have : Fact (1 < 2*n) := ⟨by omega⟩
  let : NeZero (1 : C n) := ⟨by intro he;have := congrArg ZMod.val he;rw [ZMod.val_one,ZMod.val_zero] at this;omega⟩
  have e : (-1 : C n).val = 2*n-1 := by rw [ZMod.val_neg_of_ne_zero,ZMod.val_one]
  unfold interval
  rw [show (2 : C n)*↑r-1-i-↑r = -1-(i-↑r) by ring,
    ZMod.val_sub (by rw [e];have := (i-↑r).val_lt;omega),e]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

private theorem ir (r : ℕ) (t : C n) :
    (∀ i, interval n r (t-i) = !interval n r i) ↔ t = 2*↑r-1 := by
  refine ⟨fun h => sub_eq_zero.mp (iper (n:=n) r (t-((2:C n)*↑r-1)) ?_),fun h => h.symm ▸ reflect r⟩
  intro i
  rw [show i+(t-((2:C n)*↑r-1)) = t-(2*↑r-1-i) by abel,h,reflect,Bool.not_not]

private theorem isym (r : ℕ) (hr : r ≤ n) (hn : 1 < n) : Sym (interval n r) ↔ 2*r = n+1 := by
  have he : Sym (interval n r) ↔ (n : C n) = 2*↑r-1 := by
    rw [←ir]
    unfold Sym
    apply forall_congr'
    intro i
    rw [show (n : C n)-i = -i+↑n by abel,itr];simp
  rw [he,eq_sub_iff_add_eq]
  rw [←Nat.cast_succ,←Nat.cast_ofNat (R:=C n) (n:=2),←Nat.cast_mul]
  constructor
  · intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_natCast] at e
    change (n+1)%(2*n)=(2*r)%(2*n) at e
    rw [Nat.mod_eq_of_lt (by omega)] at e
    by_cases b : r = n
    · rw [b,Nat.mod_self] at e;omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e;omega
  · intro h;rw [h]

private theorem ih (r : ℕ) (F : Word (2*n)) : Half (interval n r) F ↔ size F = n := by
  unfold Half
  rw [anti_size (t:=n) (show anti (interval n r) n from itr r)];omega

private theorem oddIntervals (hn : 1 < n) (ho : Odd n) :
    intervals n win + 2*n = (n+1)*2^n ∧ intervals n lose = 0 := by
  have a (r : ℕ) (hr : r ∈ range (n+1)) := fixed (interval n r) ho
  have b (r : ℕ) (hr : r ∈ range (n+1)) :
      loss (fun F => size F = n ∧ win (interval n r) F) +
          (if r = (n+1)/2 then 2*n else 0) = 2^n ∧
      loss (fun F => size F = n ∧ lose (interval n r) F) = 0 := by
    have e := a r hr
    have he : 2*r=n+1 ↔ r=(n+1)/2 := by rw [Nat.odd_iff] at ho;omega
    simpa [ih,I,itr r,incompatible (itr (n:=n) r),ip,isym r (Nat.le_of_lt_succ (mem_range.mp hr)) hn,
      he,ite_mul] using e
  have h := sum_congr rfl (fun r hr => (b r hr).1)
  have k := sum_congr rfl (fun r hr => (b r hr).2)
  unfold intervals
  exact ⟨by simpa [sum_add_distrib,show (n+1)/2<n+1 by omega] using h,by simpa using k⟩

omit [NeZero n] in
private theorem nodouble (he : Even n) (d : ℕ) (ho : Odd d) (F : Word (2*n))
    (a : anti F d) : ¬Trans F := by
  intro h
  have ht := anti_odd (show anti F n from h) ho
  have hb : ∀ i, F (i+↑n*↑d) = F i := by
    obtain ⟨j,hj⟩ := he
    rw [congrArg (fun x : ℕ => (x:C n)) hj,Nat.cast_add,add_mul]
    have e (j : ℕ) (i : C n) : F (i+↑j*↑d+↑j*↑d) = F i := by
      induction j generalizing i with
      | zero => simp
      | succ j ih =>
        push_cast
        rw [show i+(↑j+1)*↑d+(↑j+1)*↑d = (i+↑j*↑d+↑j*↑d+↑d)+↑d by ring,a,a,ih,Bool.not_not]
    intro i; rw [←add_assoc,e]
  have k := ht 0
  rw [mul_comm (d:C n),hb] at k; simp at k

private theorem transall (n : ℕ) [NeZero n] : loss (Trans (n:=n)) = 2^n := by
  let f (F : Word (2*n)) : Word (2*n) := fun i => xor (F i) (interval n 0 i)
  have hi : Involutive f := by intro F;funext i;simp [f]
  rw [←cnt (dvd_mul_left n 2)]
  symm
  apply lperm (Involutive.toPerm f hi)
  intro R
  rw [pd]
  change _ ↔ Trans (f R)
  unfold Trans f
  apply forall_congr'
  intro i
  rw [itr]
  cases R (i+↑n) <;> cases R i <;> cases interval n 0 i <;> decide

private theorem evenFixed (hn : 1 < n) (he : Even n) (r : ℕ) (hr : r ≤ n) :
    loss (fun F => size F = n ∧ win (interval n r) F) = 2^n ∧
    loss (fun F => size F = n ∧ lose (interval n r) F) = 2^Nat.gcd (2*n) (2*r+n-1) := by
  let d := 2*r+n-1
  have hd : Odd d := by unfold d;rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega
  have e : (d:C n) = 2*↑r-1-↑n := by
    unfold d
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination twice (n:=n)
  have h (F : Word (2*n)) :
      (size F = n ∧ win (interval n r) F ↔ Trans F) ∧
      (size F = n ∧ lose (interval n r) F ↔ anti F d) := by
    by_cases hs : size F = n
    · have hh := (ih r F).mpr hs
      have sy : ¬Sym (interval n r) := by
        rw [isym r hr hn];rw [Nat.even_iff] at he;omega
      have a : loss (op (interval n r) F) = 0 := lz fun t => by simp [op_iff hh,sy]
      have b : loss (oq (interval n r) F) = 0 := lz fun t => by
        simp [oq_iff hh,incompatible (itr (n:=n) r)]
      have c : 0 < loss (rp (interval n r) F) ↔ anti F d := by
        simp [loss,card_pos,Finset.Nonempty,rp_iff hh,ir,e]
      have k : 0 < loss (rq (interval n r) F) ↔ Trans F := by
        simp [loss,card_pos,Finset.Nonempty,rq_iff hh,ia];rfl
      have g := nodouble he d hd F
      simp only [hs,true_and,win,lose,prodLoss,quotLoss,a,b,add_zero]
      rw [←c,←k]
      rw [←c,←k] at g
      omega
    · have a : ¬ Trans F := fun k => hs (anti_size (t:=n) k)
      have b : ¬ anti F d := fun k => hs (anti_size k)
      simp [hs,a,b]
  rw [lc (fun F => (h F).1),lc (fun F => (h F).2),transall,anticount d hd]
  exact ⟨rfl,rfl⟩

theorem intervalCounts (hn : 1 < n) : IntervalCounts n := by
  refine ⟨oddIntervals hn,fun he => ?_⟩
  have e (r : ℕ) (hr : r ∈ range (n+1)) := evenFixed hn he r (Nat.le_of_lt_succ (mem_range.mp hr))
  unfold intervals
  exact ⟨by simpa using sum_congr rfl (fun r hr => (e r hr).1),
    sum_congr rfl (fun r hr => (e r hr).2)⟩

#print axioms intervalCounts

private theorem choose {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) :
    loss (fun R : X → Bool => (∑ i, (R i).toNat) = k) = (Fintype.card X).choose k := by
  have e (R : X → Bool) : #{i | R i} = ∑ i, (R i).toNat := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    cases R i <;> decide
  rw [←card_univ,←card_powersetCard]
  unfold loss
  apply card_bij (fun R _ => univ.filter (fun i => R i = true))
  · intro R h
    exact mem_powersetCard.mpr ⟨subset_univ _, (e R).trans (filter_mem_iff.mp h).2⟩
  · intro R _ F _ h
    funext i
    rw [Bool.eq_iff_iff]
    simpa using (show i ∈ univ.filter (fun j => R j = true) ↔
      i ∈ univ.filter (fun j => F j = true) by rw [h])
  · intro S h
    let R := fun i => decide (i ∈ S)
    have a : univ.filter (fun i => R i = true) = S := by ext; simp [R]
    exact ⟨R,filter_mem_iff.mpr ⟨mem_univ _,by dsimp only;rw [←e R,a];exact (mem_powersetCard.mp h).2⟩,a⟩

private theorem total (n : ℕ) [NeZero n] :
    (∑ R : Word (2*n), loss (Half R)) = (4*n).choose (2*n) := by
  let X := C n
  let E : (X ⊕ X → Bool) ≃ (Word (2*n) × Word (2*n)) :=
    ⟨fun f => (fun i => f (.inl i),fun i => f (.inr i)),
      fun p => Sum.elim p.1 p.2,fun f => by funext i;cases i <;> rfl,fun _ => rfl⟩
  have h := Equiv.sum_comp E (fun p => I (Half p.1 p.2))
  rw [Fintype.sum_prod_type] at h
  simp only [iloss] at h
  rw [←h]
  have a (f : X ⊕ X → Bool) :
      Half (E f).1 (E f).2 ↔ (∑ i, (f i).toNat) = 2*n := by
    rw [Fintype.sum_sum_type];rfl
  rw [lc a,choose]
  simp [X,C,ZMod.card,show 2*n+2*n=4*n by omega]

private theorem splitCount (R : Word (2*n)) (P : Word (2*n) → Prop) :
    loss (fun F => P F ∧ win R F) + loss (fun F => P F ∧ lose R F) +
    loss (fun F => P F ∧ balanced R F) = loss P := by
  simp only [←iloss,←sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases h : P F
  · rcases lt_trichotomy (prodLoss R F) (quotLoss R F) with e|e|e
    · simp [h,I,win,lose,balanced,e,e.not_gt,e.ne]
    · simp [h,I,win,lose,balanced,e]
    · simp [h,I,win,lose,balanced,e,e.not_gt,e.ne']
  · simp [I,h]

theorem totals (n : ℕ) [NeZero n] : Totals n := by
  unfold Totals count intervals
  simp only [←sum_add_distrib,splitCount,total]
  have e : loss (fun F : Word (2*n) => size F = n) = (2*n).choose n := by
    simpa [size,C,ZMod.card] using choose (X:=C n) n
  simp [e]

#print axioms totals

theorem claim : Claim := fun n _ => ⟨oddCounts, intervalCounts, totals n⟩

#print axioms claim

private theorem weightBound {k : ℕ} (hk : k ≠ 0) (f : ℕ → ℕ) :
    W f k ≤ k * ∑ i ∈ k.divisors, f i := by
  rw [W,mul_sum]
  exact sum_le_sum fun _ hi => Nat.mul_le_mul_right _
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.dvd_of_mem_divisors hi))

theorem estimates (hn : Odd n) : Estimates n := by
  let U := periods (2*n) False
  let H := periods (2*n) True
  have nz := NeZero.ne n
  have nz' : 2*n ≠ 0 := by omega
  obtain ⟨spec,sw,sl⟩ := oddCounts hn
  have a := spec n (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,nz'⟩)
  have b := (spec (2*n) (Nat.mem_divisors_self _ nz')).2
  have wu := weightBound nz U
  have wh := weightBound nz H
  have wt := weightBound nz' H
  change (∑ i ∈ n.divisors, U i) = _ ∧ (∑ i ∈ n.divisors, H i) = _ at a
  change (∑ i ∈ (2*n).divisors, H i) = _ at b
  rw [a.1] at wu
  rw [a.2] at wh
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2),pow_succ] at b
  rw [b,show 2*n*(2^n*2) = 4*n*2^n by ring] at wt
  have tail : (∑ d ∈ (2*n).properDivisors, H d) ≤ 2*n * 2^(n/2+1) := by
    have le (d : ℕ) (hd : d ∈ (2*n).properDivisors) : H d ≤ 2^(n/2+1) := by
      obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hd
      have dp := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero nz')
      have dl : d ≤ n := by
        obtain ⟨l,hl⟩ := h1
        have : 2 ≤ l := by
          by_contra! hh
          rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl <;> simp at hl <;> omega
        have := Nat.mul_le_mul_left d this
        omega
      have e := (spec d (Nat.mem_divisors.mpr ⟨h1,nz'⟩)).2
      have s := single_le_sum (f:=H) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self d dp.ne')
      exact s.trans (e.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    apply (sum_le_sum le).trans
    rw [sum_const]
    have sub : (2*n).properDivisors ⊆ range (2*n) := fun _ h => mem_range.mpr (Nat.mem_properDivisors.mp h).2
    exact Nat.mul_le_mul_right _ ((card_le_card sub).trans_eq (card_range _))
  have low : 4*n*2^n ≤ W H (2*n) + 2*n*(2*n * 2^(n/2+1)) := by
    rw [← Nat.insert_self_properDivisors nz',sum_insert Nat.self_notMem_properDivisors] at b
    have one : 2*n*H (2*n) ≤ W H (2*n) :=
      single_le_sum (f:=fun d => d*H d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ nz')
    rw [show 4*n*2^n=2*n*(2^n*2) by ring,← b,mul_add]
    exact Nat.add_le_add one (Nat.mul_le_mul_left _ tail)
  change count n win + 3*W H n = 4^n + W U n at sw
  change count n lose + 3*W H n = W H (2*n) at sl
  unfold Estimates
  omega

#print axioms estimates

end Boundary
end
