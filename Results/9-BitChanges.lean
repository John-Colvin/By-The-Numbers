/-
Take any N consecutive, pairwise distinct terms of an odd Collatz orbit.

Write each in binary and count the places where neighbouring bits differ.

Fix any 0 < p < 1. For sufficiently large N, at least pN of these counts are ≥ c log N, where c > 0 depends only on p.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
Count adjacent unequal bits within each number, without leading zeros.
For example, 111001011 has four such pairs. The logarithm is natural.

The threshold for N may depend on p alone. The same c and threshold
work for every starting number.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Computability.Encoding
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- On positive odd integers this is the Syracuse map. See T. Tao,
“Almost all orbits of the Collatz map attain almost bounded values”,
eq. (1.1), https://arxiv.org/pdf/1909.03562#page=4. -/
def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- Binary digits, least significant first. Reversing the order leaves
the number of adjacent unequal pairs unchanged. -/
def canonicalWord (n : ℕ) : List Bool := Computability.encodeNat n

def changes : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b :: c :: w => if b = c then changes (c :: w) else changes (c :: w) + 1

def bitChanges (n : ℕ) : ℕ := changes (canonicalWord n)

namespace RunWindow
open Finset Filter

/-- The N terms start at x and end at the (N−1)st iterate. -/
def Distinct (x N : ℕ) : Prop :=
  Set.InjOn (fun j => T^[j] x) (Set.Iio N)

noncomputable def countAbove (x N : ℕ) (c : ℝ) : ℕ := by
  classical
  exact ((range N).filter fun j => c * Real.log N ≤ (bitChanges (T^[j] x) : ℝ)).card

def AtLeastHalf : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ x : ℕ, Odd x → Distinct x N → N ≤ 2 * countAbove x N c

def AnyFixedProportion : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℕ, Odd x → Distinct x N → p * N ≤ (countAbove x N c : ℝ)

end RunWindow
end Collatz

/-! ## Proofs -/

namespace Collatz
open Computability

theorem oddPart_eq_ordCompl (n : ℕ) : oddPart n = ordCompl[2] n := by
  rw [oddPart, Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [oddPart_eq_ordCompl, Nat.odd_iff]
  have h2 := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

theorem T_odd {n : ℕ} (_hn : Odd n) : Odd (T n) := by
  unfold T
  exact oddPart_odd (by omega)

theorem two_pow_padicValNat_mul_oddPart (n : ℕ) :
    2 ^ padicValNat 2 n * oddPart n = n := by
  rw [oddPart_eq_ordCompl, Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact Nat.ordProj_mul_ordCompl_eq_self n 2

theorem T_iterate_odd {n : ℕ} (h : Odd n) (r : ℕ) : Odd (T^[r] n) := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_odd ih

/-- LSB-first value of a bit word. -/
def wval : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * wval w

@[simp] theorem wval_nil : wval [] = 0 := rfl

theorem wval_cons (b : Bool) (w : List Bool) :
    wval (b :: w) = (if b then 1 else 0) + 2 * wval w := rfl

theorem wval_append (u v : List Bool) :
    wval (u ++ v) = wval u + 2 ^ u.length * wval v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append, wval_cons, wval_cons, ih, List.length_cons, pow_succ]
    ring

theorem wval_lt (w : List Bool) : wval w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [wval_cons, List.length_cons, pow_succ]
    have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
    omega

@[simp] theorem wval_false_cons (w : List Bool) : wval (false :: w) = 2 * wval w := by
  rw [wval_cons]
  simp

@[simp] theorem wval_true_cons (w : List Bool) : wval (true :: w) = 1 + 2 * wval w := by
  rw [wval_cons]
  simp

theorem wval_encodePosNum : ∀ n : PosNum, wval (encodePosNum n) = (n : ℕ)
  | .one => by simp [encodePosNum, wval]
  | .bit0 n => by
      rw [encodePosNum, wval_false_cons, wval_encodePosNum, PosNum.cast_bit0]
      omega
  | .bit1 n => by
      rw [encodePosNum, wval_true_cons, wval_encodePosNum, PosNum.cast_bit1]
      omega

theorem wval_encodeNum : ∀ n : Num, wval (encodeNum n) = (n : ℕ)
  | .zero => rfl
  | .pos n => by
      rw [encodeNum, wval_encodePosNum, Num.cast_pos]

@[simp] theorem wval_canonicalWord (n : ℕ) : wval (canonicalWord n) = n := by
  change wval (encodeNum n) = n
  exact (wval_encodeNum n).trans (Num.to_of_nat n)

/-- A word whose top (last) bit is set has positive value. -/
theorem wval_pos_of_getLast?_true : ∀ {w : List Bool},
    w.getLast? = some true → 0 < wval w
  | [], h => by simp at h
  | [b], h => by
      have hb : b = true := by simpa using h
      subst hb
      simp [wval]
  | a :: b :: l, h => by
      rw [List.getLast?_cons_cons] at h
      have hpos := wval_pos_of_getLast?_true h
      have hle : 2 * wval (b :: l) ≤ wval (a :: b :: l) := by
        rw [wval_cons]
        exact Nat.le_add_left _ _
      omega

/-- Equal values with equal head bits force equal heads and equal tails. -/
theorem wval_head_tail {x y : Bool} {l₁ l₂ : List Bool}
    (h : wval (x :: l₁) = wval (y :: l₂)) : x = y ∧ wval l₁ = wval l₂ := by
  rw [wval_cons, wval_cons] at h
  constructor
  · cases x <;> cases y <;> simp at h ⊢ <;> omega
  · cases x <;> cases y <;> simp at h <;> omega

/-- Words with set top bit are determined by their values. -/
theorem eq_of_wval_eq_of_getLast?_true : ∀ (w₁ w₂ : List Bool),
    w₁.getLast? = some true → w₂.getLast? = some true →
    wval w₁ = wval w₂ → w₁ = w₂
  | [], _, h₁, _, _ => by simp at h₁
  | _ :: _, [], _, h₂, _ => by simp at h₂
  | [b₁], [b₂], h₁, h₂, _ => by
      have hb₁ : b₁ = true := by simpa using h₁
      have hb₂ : b₂ = true := by simpa using h₂
      rw [hb₁, hb₂]
  | [b₁], b₂ :: c₂ :: t₂, h₁, h₂, hv => by
      exfalso
      rw [List.getLast?_cons_cons] at h₂
      have hp := wval_pos_of_getLast?_true h₂
      have ht := (wval_head_tail hv).2
      rw [wval_nil] at ht
      omega
  | b₁ :: c₁ :: t₁, [b₂], h₁, h₂, hv => by
      exfalso
      rw [List.getLast?_cons_cons] at h₁
      have hp := wval_pos_of_getLast?_true h₁
      have ht := (wval_head_tail hv).2
      rw [wval_nil] at ht
      omega
  | b₁ :: c₁ :: t₁, b₂ :: c₂ :: t₂, h₁, h₂, hv => by
      rw [List.getLast?_cons_cons] at h₁ h₂
      obtain ⟨hb, ht⟩ := wval_head_tail hv
      rw [hb, eq_of_wval_eq_of_getLast?_true (c₁ :: t₁) (c₂ :: t₂) h₁ h₂ ht]

theorem encodePosNum_ne_nil : ∀ p : PosNum, encodePosNum p ≠ []
  | .one => by simp [encodePosNum]
  | .bit0 _ => by simp [encodePosNum]
  | .bit1 _ => by simp [encodePosNum]

theorem encodePosNum_getLast?_true : ∀ p : PosNum,
    (encodePosNum p).getLast? = some true
  | .one => by simp [encodePosNum]
  | .bit0 p => by
      change (false :: encodePosNum p).getLast? = some true
      rcases hp : encodePosNum p with _ | ⟨b, t⟩
      · exact absurd hp (encodePosNum_ne_nil p)
      · rw [List.getLast?_cons_cons, ← hp]
        exact encodePosNum_getLast?_true p
  | .bit1 p => by
      change (true :: encodePosNum p).getLast? = some true
      rcases hp : encodePosNum p with _ | ⟨b, t⟩
      · exact absurd hp (encodePosNum_ne_nil p)
      · rw [List.getLast?_cons_cons, ← hp]
        exact encodePosNum_getLast?_true p

/-- Canonical words of positive naturals have their top bit set. -/
theorem canonicalWord_getLast?_true {n : ℕ} (hn : 0 < n) :
    (canonicalWord n).getLast? = some true := by
  change (encodeNum (n : Num)).getLast? = some true
  rcases hm : (n : Num) with _ | p
  · exfalso
    have h := Num.to_of_nat n
    rw [hm] at h
    simp at h
    omega
  · rw [encodeNum]
    exact encodePosNum_getLast?_true p

/-- CANONICITY: a word with set top bit is the canonical word of its value. -/
theorem canonicalWord_wval_eq {w : List Bool} (hw : w.getLast? = some true) :
    canonicalWord (wval w) = w :=
  eq_of_wval_eq_of_getLast?_true _ _
    (canonicalWord_getLast?_true (wval_pos_of_getLast?_true hw)) hw
    (wval_canonicalWord _)

namespace RunWindow
open Finset

/- For related bounds on the change in run count over one step, see
“Run counts of binary Collatz iterates”, https://rstation.ai/problems/collatz/papers/284/v2.
The argument below counts times with few runs over an entire segment. -/

/-- Number of maximal constant blocks: zero for the empty word, and one
    plus the number of adjacent bit changes for a nonempty word. -/
def binaryRunCount : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | b :: c :: w => if b = c then binaryRunCount (c :: w)
      else binaryRunCount (c :: w) + 1

theorem binaryRunCount_pos (b : Bool) : ∀ w, 0 < binaryRunCount (b :: w)
  | [] => by simp [binaryRunCount]
  | c :: w => by
      have h := binaryRunCount_pos c w
      simp only [binaryRunCount]
      split <;> omega

/-- Maximal constant blocks in the repository's canonical LSB-first word. -/
@[reducible] def runs (n : ℕ) : ℕ := binaryRunCount (canonicalWord n)

theorem binaryRunCount_cons_bounds (b : Bool) (w : List Bool) :
    binaryRunCount w ≤ binaryRunCount (b :: w) ∧
      binaryRunCount (b :: w) ≤ binaryRunCount w + 1 := by
  cases w with
  | nil => simp [binaryRunCount]
  | cons c w =>
    change binaryRunCount (c :: w) ≤
        (if b = c then binaryRunCount (c :: w) else binaryRunCount (c :: w) + 1) ∧
      (if b = c then binaryRunCount (c :: w) else binaryRunCount (c :: w) + 1) ≤
        binaryRunCount (c :: w) + 1
    split <;> omega

/-- Total valuation of the `r` steps from `n`. -/
def valSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, n => padicValNat 2 (3 * n + 1) + valSum r (T n)

/-- The exponent restriction for a power of nine to be one modulo a power of two. -/
theorem nine_pow_sub_one_dvd_iff {N k : ℕ} (hN : 3 ≤ N) :
    (2 : ℤ) ^ N ∣ (9 : ℤ) ^ k - 1 ↔ (2 : ℤ) ^ (N - 3) ∣ (k : ℤ) := by
  have h := Int.two_pow_sub_pow' (x := 9) (y := 1) k (by norm_num) (by norm_num)
  norm_num only [one_pow, Int.reduceSub] at h
  rw [show (8 : ℤ) = 2 ^ 3 by norm_num, emultiplicity_pow_self_of_prime Int.prime_two] at h
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, h]
  have he : (N : ℕ∞) = 3 + ((N - 3 : ℕ) : ℕ∞) := by
    exact_mod_cast (show N = 3 + (N - 3) by omega)
  rw [he]
  change (3 : ℕ∞) + ↑(N - 3) ≤ 3 + emultiplicity (2 : ℤ) (k : ℤ) ↔ _
  exact ENat.add_le_add_iff_left (by norm_num : (3 : ℕ∞) ≠ ⊤)

def AtCut (m x a k : ℕ) : Prop :=
  x ≠ 2 ^ k * a ∧ 4 ^ m * Nat.dist x (2 ^ k * a) ≤ 2 ^ k

theorem AtCut.step {m x a k : ℕ} (hc : AtCut (m + 2) x a k) :
    padicValNat 2 (3 * x + 1) < k ∧
    AtCut (m + 1) (T x) (3 * a) (k - padicValNat 2 (3 * x + 1)) := by
  obtain ⟨hne, h⟩ := hc
  let v := padicValNat 2 (3 * x + 1)
  have he : 2 ^ v * T x = 3 * x + 1 := two_pow_padicValNat_mul_oddPart _
  have nd : 3 * x + 1 ≠ 2 ^ k * (3 * a) := by
    rw [mul_left_comm]; omega
  have hb : 4 ^ (m + 1) * Nat.dist (3 * x + 1) (2 ^ k * (3 * a)) ≤ 2 ^ k := by
    rw [mul_left_comm (2 ^ k) 3 a]
    have hc : Nat.dist (3 * x + 1) (3 * (2 ^ k * a)) ≤ 4 * Nat.dist x (2 ^ k * a) := by
      unfold Nat.dist; omega
    rw [pow_succ 4 (m + 1), mul_assoc] at h
    exact (Nat.mul_le_mul_left _ hc).trans h
  have hd : Nat.dist (3 * x + 1) (2 ^ k * (3 * a)) < 2 ^ k := by
    have h4 : 2 ≤ 4 ^ (m + 1) := by
      rw [pow_succ]; have := Nat.pow_pos (by decide : 0 < 4) (n := m); omega
    have := Nat.mul_le_mul_right (Nat.dist (3 * x + 1) (2 ^ k * (3 * a))) h4
    have := Nat.dist_pos_of_ne nd
    omega
  have hv : v < k := by
    by_contra! hg
    obtain ⟨b, hb'⟩ := Nat.pow_dvd_pow 2 hg
    rw [← he, hb', mul_assoc, Nat.dist_mul_left] at hd
    rw [← he, hb', mul_assoc] at nd
    have hp : 0 < Nat.dist (b * T x) (3 * a) := Nat.dist_pos_of_ne (fun e => nd (by rw [e]))
    have := Nat.mul_le_mul_left (2 ^ k) hp
    omega
  have hp : 2 ^ k = 2 ^ v * 2 ^ (k - v) := by rw [← pow_add, Nat.add_sub_of_le hv.le]
  rw [← he, hp, mul_assoc] at nd
  rw [← he, hp, mul_assoc (2 ^ v), Nat.dist_mul_left, mul_left_comm] at hb
  exact ⟨hv, fun e => nd (by rw [e]), Nat.le_of_mul_le_mul_left hb (Nat.two_pow_pos _)⟩

/-- All cuts in the same initial state are translated by the same amount. -/
theorem AtCut.iterate {m x a k j : ℕ} (hc : AtCut m x a k) (hj : j < m) :
    valSum j x < k ∧
      AtCut (m - j) (T^[j] x) (a * 3 ^ j) (k - valSum j x) := by
  induction j generalizing m x a k with
  | zero =>
    have hk : 0 < k := by
      obtain ⟨hne,hd⟩ := hc
      have hm := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ m by omega)
      have hh := Nat.mul_le_mul hm (Nat.dist_pos_of_ne hne)
      norm_num at hh
      by_contra! hn
      have : 2 ^ k = 1 := by rw [show k = 0 by omega, pow_zero]
      omega
    simpa [valSum] using And.intro hk hc
  | succ j ih =>
    obtain ⟨u, rfl⟩ : ∃ u, m = u + 2 := ⟨m - 2, by omega⟩
    obtain ⟨hv,hc⟩ := hc.step
    obtain ⟨hd,he⟩ := ih hc (by omega)
    rw [valSum, Function.iterate_succ_apply, pow_succ', ← mul_assoc, mul_comm a 3,
      show u + 2 - (j + 1) = u + 1 - j by omega, ← Nat.sub_sub]
    exact ⟨by omega, he⟩

/-- Omitting bit zero removes both possible signs of the error. -/
theorem AtCut.above {m x a k : ℕ} (hc : AtCut m x a k) (hm : 0 < m) (ha : Odd a) :
    x / 2 ^ (k + 1) = a / 2 := by
  obtain ⟨hne,hd⟩ := hc
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ m by omega)
  have hh := Nat.mul_le_mul_right (Nat.dist x (2 ^ k * a)) h4
  obtain ⟨b,rfl⟩ := ha
  have hb : (2 * b + 1) / 2 = b := by omega
  rw [hb, pow_succ]
  have he : 2 ^ k * (2 * b + 1) = b * (2 ^ k * 2) + 2 ^ k := by ring
  rw [he] at hd hh hne
  norm_num only [pow_one] at hh
  unfold Nat.dist at *
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul, one_mul]; omega

private theorem block_value (n : ℕ) (b : Bool) :
    wval (List.replicate n b) + b.toNat = 2 ^ n * b.toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wval_cons, pow_succ]
    cases b <;> simp at * <;> omega

theorem cut_of_block {x m k : ℕ} {u t : List Bool} {b : Bool}
    (hx : x = wval (u ++ (List.replicate k b ++ t))) (ho : Odd x)
    (hk : 2 * m ≤ k) (hm : 0 < m) (ht : t.head? = some (!b) ∨ (t = [] ∧ b = true)) :
    ∃ a, Odd a ∧ AtCut m x a (u.length + k) := by
  let a := wval t + b.toNat
  have ha : Odd a := by
    unfold a
    rcases ht with ht|⟨rfl,rfl⟩
    · cases t with
      | nil => simp at ht
      | cons c t =>
        simp only [List.head?_cons, Option.some.injEq] at ht
        subst c
        cases b <;> simp
    · exact odd_one
  refine ⟨a, ha, ?_, ?_⟩
  · intro he
    have hp : 2 ∣ 2 ^ (u.length + k) * a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rw [← he] at hp
    rw [Nat.odd_iff] at ho
    omega
  · have hu := wval_lt u
    have hb := block_value k b
    rw [wval_append, wval_append, List.length_replicate] at hx
    have he : x + 2 ^ u.length * b.toNat = wval u + 2 ^ (u.length + k) * a := by
      rw [hx, pow_add]
      unfold a
      calc
        _ = wval u + 2^u.length * ((wval (List.replicate k b) + b.toNat) + 2^k*wval t) := by ring
        _ = _ := by rw [hb]; ring
    have hd : Nat.dist x (2 ^ (u.length + k) * a) ≤ 2 ^ u.length := by
      unfold Nat.dist
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_one, mul_zero] at he <;> omega
    have hp : 4 ^ m ≤ 2 ^ k := by
      simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using
        Nat.pow_le_pow_right (by decide : 0 < 2) hk
    conv_rhs => rw [pow_add, mul_comm]
    exact Nat.mul_le_mul hp hd

private def tails : ℕ → ℕ → Bool → Finset (List Bool)
  | 0, 0, _ => {[]}
  | 0, _ + 1, _ => ∅
  | n + 1, 0, b => (tails n 0 b).image (List.cons b)
  | n + 1, i + 1, b => (tails n (i + 1) b).image (List.cons b) ∪
      (tails n i (!b)).image (List.cons (!b))

private theorem tails_card (n i : ℕ) (b : Bool) : (tails n i b).card ≤ n.choose i := by
  induction n generalizing i b with
  | zero => cases i <;> simp [tails]
  | succ n ih =>
    cases i with
    | zero => rw [tails]; exact card_image_le.trans (by simpa using ih 0 b)
    | succ i =>
      rw [tails, Nat.choose_succ_succ, add_comm (n.choose i)]
      exact (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans (ih _ _)) (card_image_le.trans (ih _ _)))

private theorem tails_mem (b : Bool) (l : List Bool) (i : ℕ)
    (h : binaryRunCount (b :: l) = i + 1) : l ∈ tails l.length i b := by
  induction l generalizing i b with
  | nil => simp [binaryRunCount] at h; subst i; simp [tails]
  | cons c l ih =>
    rw [List.length_cons]
    by_cases hc : b = c
    · subst c
      rw [binaryRunCount, ite_eq_left rfl] at h
      cases i with
      | zero => rw [tails]; exact mem_image.mpr ⟨_, ih _ _ h, rfl⟩
      | succ i => rw [tails]; exact mem_union_left _ (mem_image.mpr ⟨_, ih _ _ h, rfl⟩)
    · rw [binaryRunCount, ite_eq_right hc] at h
      have := binaryRunCount_pos c l
      have he : c = !b := by cases c <;> cases b <;> simp_all
      subst c
      cases i with
      | zero => omega
      | succ i =>
        rw [tails]
        exact mem_union_right _ (mem_image.mpr ⟨_, ih _ _ (by omega), rfl⟩)

def binCount (w R : ℕ) : ℕ := ∑ i ∈ range R, (w - 1).choose i

private def residues (n R : ℕ) : Finset ℕ :=
  (range R).biUnion fun i => (tails n i true).image (fun t => wval (true :: t))

private theorem residues_card (n R : ℕ) : (residues n R).card ≤ binCount (n + 1) R := by
  unfold binCount residues
  rw [Nat.add_sub_cancel]
  exact card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (tails_card n i true))

private theorem period_dvd {w k : ℕ} (hw : 3 ≤ w) (h : 3 ^ k ≡ 1 [MOD 2 ^ w]) :
    2 ^ (w - 2) ∣ k := by
  have he : k = 2 * (k / 2) := by
    by_contra hn
    have h4 : 3 ^ k ≡ 1 [MOD 4] := h.of_dvd (Nat.pow_dvd_pow 2 (show 2 ≤ w by omega))
    have h9 : 3 ^ k ≡ 3 [MOD 4] := by
      rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul]
      simpa using ((show 3 ^ 2 ≡ 1 [MOD 4] by decide).pow (k / 2)).mul_right 3
    exact (by decide : ¬ 3 ≡ 1 [MOD 4]) (h9.symm.trans h4)
  rw [he, pow_mul, show (3:ℕ) ^ 2 = 9 by decide] at h
  have hv := Nat.modEq_iff_dvd.mp h.symm
  push_cast at hv
  have hd : 2 ^ (w - 3) ∣ k / 2 := by
    exact_mod_cast (nine_pow_sub_one_dvd_iff (k := k / 2) hw).mp hv
  rw [he, show w - 2 = (w - 3) + 1 by omega, pow_succ']
  exact Nat.mul_dvd_mul_left _ hd

theorem residue_injective {m w a : ℕ} (hw : 2 ≤ w) (hm : m ≤ 2 ^ (w - 2))
    (ha : Odd a) : Set.InjOn (fun j => a * 3 ^ j % 2 ^ w) (Set.Iio m) := by
  have aux : ∀ i j : ℕ, i < j → j < m → a * 3 ^ i ≡ a * 3 ^ j [MOD 2 ^ w] → False := by
    intro i j ij hj he
    have hw' : 3 ≤ w := by
      by_contra! hn
      rw [show w - 2 = 0 by omega, pow_zero] at hm
      omega
    have eq : a*3^i * 3^(j-i) = a*3^j := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ij.le]
    have hc : (2 ^ w).Coprime (a * 3 ^ i) :=
      (Nat.coprime_two_left.mpr (ha.mul ((by decide : Odd 3).pow))).pow_left w
    have ht : 3 ^ (j - i) ≡ 1 [MOD 2 ^ w] := Nat.ModEq.cancel_left_of_coprime hc
      (by rw [eq, mul_one]; exact he.symm)
    have := Nat.le_of_dvd (by omega : 0 < j - i) (period_dvd hw' ht)
    omega
  intro i hi j hj he
  change i < m at hi
  change j < m at hj
  rcases lt_trichotomy i j with h|h|h
  · exact (aux i j h hj he).elim
  · exact h
  · exact (aux j i h hi he.symm).elim

def hits (x N R : ℕ) : Finset ℕ := (range N).filter fun j => runs (T^[j] x) ≤ R

section Slices

/-- Exactly n binary digits, including any leading zeros. -/
def low : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => decide (x % 2 = 1) :: low n (x / 2)

theorem low_length (n x : ℕ) : (low n x).length = n := by
  induction n generalizing x <;> simp_all [low]

theorem low_value (n x : ℕ) : x ≡ wval (low n x) [MOD 2 ^ n] := by
  induction n generalizing x with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    have hh := ((ih (x / 2)).mul_left' 2).add_left (decide (x%2 = 1)).toNat
    rw [low, wval_cons, pow_succ']
    have he : (decide (x%2 = 1)).toNat + 2 * (x / 2) = x := by
      by_cases h : x%2 = 1 <;> simp [h] <;> omega
    rw [he] at hh
    generalize decide (x%2 = 1) = b at hh ⊢
    cases b <;> exact hh

/-- The t edges strictly above a cut in the actual state at time j. -/
def slice (x k t j : ℕ) : List Bool :=
  low (t + 1) (T^[j] x / 2 ^ (k - valSum j x + 1))

theorem AtCut.slice_eq {x k t a j : ℕ} (hc : AtCut (2 ^ t) x a k)
    (ha : Odd a) (hj : j < 2 ^ t) :
    slice x k t j = low (t + 1) (a * 3 ^ j / 2) := by
  unfold slice
  rw [(hc.iterate hj).2.above (by omega) (ha.mul ((by decide : Odd 3).pow))]

/-- At most one visit per possible low word above the moving cut.
The extra allowed change is between the omitted odd bit and the first slice bit. -/
theorem AtCut.slice_count {x k t a : ℕ} (hc : AtCut (2 ^ t) x a k)
    (ha : Odd a) (B : ℕ) :
    ((range (2 ^ t)).filter (fun j => binaryRunCount (slice x k t j) ≤ B + 1)).card ≤
      binCount (t + 2) (B + 2) := by
  refine le_trans ?_ (residues_card (t + 1) (B + 2))
  refine card_le_card_of_injOn (fun j => a * 3 ^ j % 2 ^ (t + 2)) ?_ ?_
  · intro j hj
    obtain ⟨hj,hr⟩ := mem_filter.mp hj
    rw [hc.slice_eq ha (mem_range.mp hj)] at hr
    let l := low (t + 1) (a * 3 ^ j / 2)
    have hlen : l.length = t + 1 := low_length _ _
    have ho := Nat.odd_iff.mp (ha.mul ((by decide : Odd 3).pow (n := j)))
    have hh := ((low_value (t + 1) (a * 3 ^ j / 2)).mul_left' 2).add_left 1
    rw [show 1 + 2 * (a * 3 ^ j / 2) = a * 3 ^ j by omega, ← pow_succ'] at hh
    have he : a * 3 ^ j % 2 ^ (t + 2) = wval (true :: l) := by
      have hl := wval_lt (true :: l)
      rw [List.length_cons, hlen] at hl
      exact Eq.trans hh (Nat.mod_eq_of_lt hl)
    obtain ⟨i,hi⟩ : ∃ i, binaryRunCount (true :: l) = i + 1 :=
      ⟨binaryRunCount (true :: l) - 1, by have := binaryRunCount_pos true l; omega⟩
    have hm := tails_mem true l i hi
    rw [hlen] at hm
    have := (binaryRunCount_cons_bounds true l).2
    change binaryRunCount l ≤ B + 1 at hr
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_image.mpr ⟨_, hm, he.symm⟩⟩
  · exact (residue_injective (w := t + 2) (m := 2 ^ t) (by omega) (by simp) ha).mono
      fun _ hj => mem_range.mp (mem_filter.mp hj).1

end Slices

/-- Match a time to an allowed time weakly to its right. A fixed upper
bound on the forbidden set at each source also bounds all unmatched sources. -/
theorem forward_matching (S : Finset ℕ) (bad : ℕ → Finset ℕ) (B : ℕ)
    (hb : ∀ i ∈ S, (bad i).card ≤ B) :
    ∃ D ⊆ S, ∃ f : ℕ → ℕ, Set.InjOn f D ∧
      (∀ i ∈ D, f i ∈ S ∧ i ≤ f i ∧ f i ∉ bad i) ∧ S.card ≤ D.card + B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅, Subset.rfl, id, Set.injOn_id _, by simp, by simp⟩
    let a := S.min' hs
    have ha : a ∈ S := min'_mem _ _
    obtain ⟨D,hd,f,hf,hg,hc⟩ := ih (S.erase a) (erase_ssubset ha)
      (fun i hi => hb i (mem_of_mem_erase hi))
    by_cases h : S.card ≤ D.card + B
    · exact ⟨D, hd.trans (erase_subset _ _), f, hf, fun i hi =>
        ⟨mem_of_mem_erase (hg i hi).1, (hg i hi).2⟩, h⟩
    obtain ⟨j,hj,hfree⟩ : ∃ j ∈ S, j ∉ D.image f ∪ bad a := by
      by_contra! hn
      have hu := (card_le_card (show S ⊆ D.image f ∪ bad a from hn)).trans
        (card_union_le _ _)
      exact h (hu.trans (Nat.add_le_add card_image_le (hb a ha)))
    have hne (i : ℕ) (hi : i ∈ D) : i ≠ a := (mem_erase.mp (hd hi)).1
    have hjf (i : ℕ) (hi : i ∈ D) : f i ≠ j :=
      fun he => hfree (mem_union_left _ (mem_image.mpr ⟨i,hi,he⟩))
    let g := fun i => if i = a then j else f i
    have hga : g a = j := ite_eq_left rfl
    have hgi (i : ℕ) (hi : i ∈ D) : g i = f i := ite_eq_right (hne i hi)
    refine ⟨insert a D, insert_subset ha (hd.trans (erase_subset _ _)), g, ?_, ?_, ?_⟩
    · intro i hi k hk he
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hk with rfl|hk
      · rfl
      · exact (hjf k hk ((hgi k hk).symm.trans (he.symm.trans hga))).elim
      · exact (hjf i hi ((hgi i hi).symm.trans (he.trans hga))).elim
      · exact hf hi hk ((hgi i hi).symm.trans (he.trans (hgi k hk)))
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [hga]
        exact ⟨hj, min'_le _ _ hj, fun h => hfree (mem_union_right _ h)⟩
      · rw [hgi i hi]
        exact ⟨mem_of_mem_erase (hg i hi).1, (hg i hi).2⟩
    · rw [card_insert_of_notMem (show a ∉ D from fun h => hne a h rfl)]
      rw [card_erase_of_mem ha] at hc
      omega

/-- At each poor time more than half the cuts have at most B changes. -/
def poor (x t B : ℕ) (K : Finset ℕ) : Finset ℕ :=
  (range (2 ^ t)).filter fun j =>
    K.card < 2 * (K.filter fun k => binaryRunCount (slice x k t j) ≤ B + 1).card

theorem poor_count {x t : ℕ} {K : Finset ℕ}
    (hk : ∀ k ∈ K, ∃ a, Odd a ∧ AtCut (2 ^ t) x a k) (B : ℕ) :
    (poor x t B K).card ≤ 2 * binCount (t + 2) (B + 2) := by
  by_cases he : K = ∅
  · simp [he, poor]
  let f := fun j k => if binaryRunCount (slice x k t j) ≤ B + 1 then 1 else 0
  have hsum (j : ℕ) (hj : j ∈ poor x t B K) : K.card ≤ 2 * ∑ k ∈ K, f j k := by
    simpa [f, ← sum_filter] using (mem_filter.mp hj).2.le
  have hcol (k : ℕ) (hk' : k ∈ K) :
      (∑ j ∈ poor x t B K, f j k) ≤ binCount (t + 2) (B + 2) := by
    obtain ⟨a,ha,hc⟩ := hk k hk'
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)) ?_
    simpa [f, ← sum_filter] using hc.slice_count ha B
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  calc
    _ = ∑ _j ∈ poor x t B K, K.card := by simp [mul_comm]
    _ ≤ ∑ j ∈ poor x t B K, 2 * ∑ k ∈ K, f j k := sum_le_sum hsum
    _ = 2 * ∑ k ∈ K, ∑ j ∈ poor x t B K, f j k := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _k ∈ K, binCount (t + 2) (B + 2) := Nat.mul_le_mul_left _ (sum_le_sum hcol)
    _ = _ := by simp [mul_left_comm]

/-- Simultaneous local form. In a cell of length 2^t one can match all but
the stated number of sources to distinct later (possibly equal) targets.
At least half of each source's slices have more than B changes at its target. -/
theorem cell_matching (x t B : ℕ) (S : Finset ℕ) (K : ℕ → Finset ℕ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, j < i + 2 ^ t)
    (hk : ∀ i ∈ S, ∀ k ∈ K i, ∃ a, Odd a ∧ AtCut (2 ^ t) (T^[i] x) a k) :
    ∃ D ⊆ S, ∃ f : ℕ → ℕ, Set.InjOn f D ∧
      (∀ i ∈ D, f i ∈ S ∧ i ≤ f i ∧
        2 * ((K i).filter fun k =>
          binaryRunCount (slice (T^[i] x) k t (f i - i)) ≤ B + 1).card ≤ (K i).card) ∧
      S.card ≤ D.card + 2 * binCount (t + 2) (B + 2) := by
  let bad := fun i => (poor (T^[i] x) t B (K i)).image (fun j => i + j)
  obtain ⟨D,hd,f,hf,hg,hc⟩ := forward_matching S bad (2 * binCount (t + 2) (B + 2))
    (fun i hi => card_image_le.trans (poor_count (hk i hi) B))
  refine ⟨D,hd,f,hf,?_,hc⟩
  intro i hi
  obtain ⟨hs,hl,hn⟩ := hg i hi
  refine ⟨hs,hl,le_of_not_gt (fun h => hn ?_)⟩
  have := hS i (hd hi) _ hs
  exact mem_image.mpr ⟨f i - i, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩,
    Nat.add_sub_of_le hl⟩

end RunWindow
end Collatz

namespace Collatz.RunWindow
open Finset
set_option autoImplicit false

variable {N R x t b : ℕ} {S : Finset ℕ}

def loss (N b t : ℕ) := (N / 2 ^ t + 1) * (2 * binCount (t + 2) (t / b + 2))

def ValidSlices (x t b : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, ∀ c ∈ A, a < c → a + 2 ^ (t + 1) ≤ c) ∧
  ∀ a ∈ A, t / b + 1 < binaryRunCount (low (t + 1) (x / 2 ^ a))

theorem join_cells (x t b : ℕ) (hS : S ⊆ range N) (K : ℕ → Finset ℕ)
    (hk : ∀ i ∈ S, ∀ k ∈ K i, ∃ a, Odd a ∧ AtCut (2 ^ t) (T^[i] x) a k) :
    ∃ E : Finset ℕ, E.card ≤ loss N b t ∧ ∃ f : ℕ → ℕ, Set.InjOn f ↑(S \ E) ∧
      ∀ i ∈ S \ E, f i ∈ S ∧ i ≤ f i ∧ f i - i < 2 ^ t ∧
        2 * ((K i).filter fun k =>
          binaryRunCount (slice (T^[i] x) k t (f i - i)) ≤ t / b + 1).card ≤ (K i).card := by
  classical
  let cell (c : ℕ) := S.filter (fun j => j / 2 ^ t = c)
  have hp : 0 < 2 ^ t := by positivity
  have close (c : ℕ) (i : ℕ) (hi : i ∈ cell c) (j : ℕ) (hj : j ∈ cell c) :
      j < i + 2 ^ t := by
    have h := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
    have a := Nat.mod_add_div i (2 ^ t)
    have z := Nat.mod_add_div j (2 ^ t)
    rw [h] at z
    have := Nat.mod_lt j hp
    omega
  choose D hD f hf hm hc using fun c => cell_matching x t (t / b) (cell c) K (close c)
    (fun i hi => hk i (mem_filter.mp hi).1)
  let E := (range (N / 2 ^ t + 1)).biUnion fun c => cell c \ D c
  have he (i : ℕ) (hi : i ∈ S \ E) : i ∈ D (i / 2 ^ t) := by
    obtain ⟨his,hiE⟩ := mem_sdiff.mp hi
    by_contra hn
    exact hiE (mem_biUnion.mpr ⟨i / 2 ^ t,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hS his)).le)),
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨his,rfl⟩,hn⟩⟩)
  refine ⟨E,?_,fun i => f (i / 2 ^ t) i,?_,?_⟩
  · apply card_biUnion_le.trans
    have h (c : ℕ) : (cell c \ D c).card ≤ 2 * binCount (t + 2) (t / b + 2) := by
      rw [card_sdiff_of_subset (hD c)]
      have := hc c
      omega
    exact (sum_le_sum (fun i _ => h i)).trans (by simp [loss])
  · intro i hi j hj eq
    change f (i / 2 ^ t) i = f (j / 2 ^ t) j at eq
    have a := (mem_filter.mp (hm _ i (he i hi)).1).2
    have z := (mem_filter.mp (hm _ j (he j hj)).1).2
    rw [eq] at a
    have e := a.symm.trans z
    rw [e] at eq
    exact hf _ (show i ∈ D (j / 2 ^ t) by rw [← e]; exact he i hi) (he j hj) eq
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := hm _ i (he i hi)
    have h4 := close _ i (hD _ (he i hi)) _ h1
    exact ⟨(mem_filter.mp h1).1,h2,by dsimp; omega,h3⟩

theorem translate_cuts {i j : ℕ} {K : Finset ℕ}
    (hi : i ≤ j) (hj : j - i < 2 ^ t)
    (hk : ∀ k ∈ K, ∃ a, Odd a ∧ AtCut (2 ^ t) (T^[i] x) a k)
    (hs : ∀ k ∈ K, ∀ l ∈ K, k < l → k + 2 ^ (t + 1) ≤ l)
    (hm : 2 * (K.filter fun k =>
      binaryRunCount (slice (T^[i] x) k t (j - i)) ≤ t / b + 1).card ≤ K.card) :
    ∃ A : Finset ℕ, ValidSlices (T^[j] x) t b A ∧ K.card ≤ 2 * A.card := by
  let s := valSum (j - i) (T^[i] x)
  let bad := K.filter fun k => binaryRunCount (slice (T^[i] x) k t (j - i)) ≤ t / b + 1
  let B := K \ bad
  let g := fun k => k - s + 1
  have above (k : ℕ) (h : k ∈ B) : s < k := by
    obtain ⟨a,_,h1⟩ := hk _ (mem_sdiff.mp h).1
    exact (h1.iterate hj).1
  refine ⟨B.image g,⟨?_,?_⟩,?_⟩
  · intro a ha c hc hac
    obtain ⟨k,hk',rfl⟩ := mem_image.mp ha
    obtain ⟨l,hl',rfl⟩ := mem_image.mp hc
    have := above k hk'
    have := above l hl'
    dsimp [g] at hac ⊢
    have h := hs k (mem_sdiff.mp hk').1 l (mem_sdiff.mp hl').1 (by omega)
    omega
  · intro a ha
    obtain ⟨k,hk',rfl⟩ := mem_image.mp ha
    obtain ⟨hk1,hk2⟩ := mem_sdiff.mp hk'
    have hh : t / b + 1 < binaryRunCount (slice (T^[i] x) k t (j - i)) :=
      lt_of_not_ge fun h => hk2 (mem_filter.mpr ⟨hk1,h⟩)
    rw [slice,← Function.iterate_add_apply,Nat.sub_add_cancel hi] at hh
    exact hh
  · have hginj : Set.InjOn g ↑B := by
      intro a ha c hc eq
      have := above a ha
      have := above c hc
      dsimp [g] at eq
      omega
    rw [card_image_of_injOn hginj]
    change 2 * bad.card ≤ K.card at hm
    unfold B
    rw [card_sdiff_of_subset (show bad ⊆ K from filter_subset _ _)]
    omega

theorem one_scale (x t b : ℕ) (hS : S ⊆ range N) (K : ℕ → Finset ℕ)
    (hk : ∀ i ∈ S, ∀ k ∈ K i, ∃ a, Odd a ∧ AtCut (2 ^ t) (T^[i] x) a k)
    (hs : ∀ i ∈ S, ∀ k ∈ K i, ∀ l ∈ K i, k < l → k + 2 ^ (t + 1) ≤ l) :
    ∃ (E : Finset ℕ) (A : ℕ → Finset ℕ), E.card ≤ loss N b t ∧
      (∀ j ∈ S, ValidSlices (T^[j] x) t b (A j)) ∧
      (∑ i ∈ S \ E, (K i).card) ≤ 2 * ∑ j ∈ S, (A j).card := by
  classical
  obtain ⟨E,hE,f,hf,hm⟩ := join_cells x t b hS K hk
  have existsA (j : ℕ) : ∃ A : Finset ℕ, ValidSlices (T^[j] x) t b A ∧
      ∀ i ∈ S \ E, f i = j → (K i).card ≤ 2 * A.card := by
    by_cases h : ∃ i ∈ S \ E, f i = j
    · obtain ⟨i,hi,rfl⟩ := h
      obtain ⟨_,h1,h2,h3⟩ := hm i hi
      have hi' := (mem_sdiff.mp hi).1
      obtain ⟨A,hA,hc⟩ := translate_cuts (b := b) h1 h2 (hk i hi') (hs i hi') h3
      exact ⟨A,hA,fun l hl e => by rw [hf hl hi e]; exact hc⟩
    · exact ⟨∅,by simp [ValidSlices],fun i hi e => (h ⟨i,hi,e⟩).elim⟩
  choose A hA hc using existsA
  refine ⟨E,A,hE,fun j _ => hA j,?_⟩
  have hsub : (S \ E).image f ⊆ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hm i hi).1
  calc
    _ ≤ ∑ i ∈ S \ E, 2 * (A (f i)).card := sum_le_sum fun i hi => hc _ i hi rfl
    _ = ∑ j ∈ (S \ E).image f, 2 * (A j).card := by rw [sum_image hf]
    _ ≤ ∑ j ∈ S, 2 * (A j).card := sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ = _ := (mul_sum ..).symm

theorem total_budget (x b : ℕ) (U : Finset ℕ) (hS : S ⊆ range N)
    (K : ℕ → ℕ → Finset ℕ)
    (hk : ∀ t i, i ∈ S → ∀ k ∈ K t i, ∃ a, Odd a ∧ AtCut (2 ^ t) (T^[i] x) a k)
    (hs : ∀ t i, i ∈ S → ∀ k ∈ K t i, ∀ l ∈ K t i, k < l → k + 2 ^ (t + 1) ≤ l)
    (hp : ∀ j ∈ S, ∀ A : ℕ → Finset ℕ, (∀ t ∈ U, ValidSlices (T^[j] x) t b (A t)) →
      (∑ t ∈ U, t * (A t).card) ≤ 2 * b * R) :
    ∃ G ⊆ S, S.card ≤ G.card + ∑ t ∈ U, loss N b t ∧
      (∑ i ∈ G, ∑ t ∈ U, t * (K t i).card) ≤ 4 * b * R * S.card := by
  classical
  choose E A he ha hc using fun t => one_scale x t b hS (K t) (hk t) (hs t)
  let G := S \ U.biUnion E
  refine ⟨G,sdiff_subset,?_,?_⟩
  · have e : (U.biUnion E).card ≤ ∑ t ∈ U, loss N b t :=
      card_biUnion_le.trans (sum_le_sum fun t _ => he t)
    exact (show S.card ≤ G.card + (U.biUnion E).card from card_le_card_sdiff_add_card).trans
      (Nat.add_le_add_left e _)
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ U, 2 * ∑ j ∈ S, t * (A t j).card := by
      refine sum_le_sum fun t ht => ?_
      have h : G ⊆ S \ E t := by
        intro i hi
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨h1,fun e => h2 (mem_biUnion.mpr ⟨t,ht,e⟩)⟩
      rw [← mul_sum, ← mul_sum, mul_left_comm 2 t]
      exact Nat.mul_le_mul_left _
        ((sum_le_sum_of_subset_of_nonneg h (by intros; omega)).trans (hc t))
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      have h := sum_le_sum (s := S) fun j hj =>
        hp j hj (fun t => A t j) (fun t _ => ha t j hj)
      exact (Nat.mul_le_mul_left 2 h).trans
        (by rw [sum_const,smul_eq_mul]; exact le_of_eq (by ring))

theorem small_weight {G : Finset ℕ} {E : ℕ} (hb : 0 < b) (hr : 0 < R) (w : ℕ → ℕ)
    (hg : S.card ≤ G.card + E) (hw : ∑ i ∈ G, w i ≤ 4 * b * R * S.card) :
    S.card ≤ 2 * E + 2 * (G.filter fun i => w i ≤ 16 * b * R).card := by
  let B := G.filter fun i => ¬ w i ≤ 16 * b * R
  have h : B.card * (16 * b * R) ≤ 4 * b * R * S.card := by
    rw [← smul_eq_mul,← sum_const]
    exact (sum_le_sum (fun i hi => le_of_not_ge (mem_filter.mp hi).2)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)).trans hw)
  have z : 4 * B.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 * b * R)
    convert h using 1
    ring
  have he := card_filter_add_card_filter_not (s := G) (fun i => w i ≤ 16 * b * R)
  unfold B at z
  omega

end Collatz.RunWindow

namespace Collatz.RunWindow
open Finset Filter

def runBit (x a : ℕ) := decide ((x / 2 ^ a) % 2 = 1)

def runEdges (x a t : ℕ) :=
  (Ico a (a + t)).filter fun i => runBit x i ≠ runBit x (i + 1)

theorem runEdges_count (x a t : ℕ) :
    binaryRunCount (low (t + 1) (x / 2 ^ a)) = (runEdges x a t).card + 1 := by
  induction t generalizing a with
  | zero => simp [low, binaryRunCount, runEdges]
  | succ t ih =>
    have h := ih (a + 1)
    rw [low, show x / 2 ^ a / 2 = x / 2 ^ (a + 1) by rw [Nat.div_div_eq_div_mul, pow_succ],
      low, binaryRunCount]
    rw [low] at h
    rw [h]
    have hi : Ico a (a + (t + 1)) = insert a (Ico (a + 1) (a + 1 + t)) := by
      ext i
      simp only [mem_Ico, mem_insert]
      omega
    unfold runEdges
    rw [hi, filter_insert]
    change (if runBit x a = runBit x (a + 1) then _ else _) = _
    by_cases he : runBit x a = runBit x (a + 1) <;> simp [he]

private theorem low_bound (t : ℕ) (w : List Bool) :
    binaryRunCount (low (t + 1) (wval w)) ≤ binaryRunCount w + 1 := by
  induction t generalizing w with
  | zero => simp [low, binaryRunCount]
  | succ t ih =>
    cases w with
    | nil =>
      have h := ih []
      simp only [wval_nil, low, Nat.zero_div, binaryRunCount] at h ⊢
      simpa using h
    | cons d w =>
      have hd : low (t + 1 + 1) (wval (d :: w)) = d :: low (t + 1) (wval w) := by
        rw [low, wval_cons]
        cases d <;> simp
        congr 1
        omega
      rw [hd]
      cases w with
      | nil =>
        have h := (binaryRunCount_cons_bounds d (low (t + 1) (wval []))).2
        exact h.trans (Nat.add_le_add_right (ih []) 1)
      | cons c w =>
        have hc : decide (wval (c :: w) % 2 = 1) = c := by
          rw [wval_cons]
          cases c <;> simp
        have h := ih (c :: w)
        rw [low, hc] at h ⊢
        change (if d = c then binaryRunCount (c :: _) else binaryRunCount (c :: _) + 1) ≤
          (if d = c then binaryRunCount (c :: w) else binaryRunCount (c :: w) + 1) + 1
        split <;> omega

theorem runEdges_bound (x t : ℕ) : (runEdges x 0 t).card ≤ runs x := by
  have h := low_bound t (canonicalWord x)
  rw [wval_canonicalWord] at h
  have he := runEdges_count x 0 t
  rw [pow_zero, Nat.div_one] at he
  unfold runs
  omega

private theorem cube_le_gap {u : ℕ} (hu : 16 ≤ u) : u * u * u ≤ 2 ^ (u + 1) := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ _ (u + 1)]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
    have h : (k + 16 + 1) * (k + 16 + 1) * (k + 16 + 1) + (k ^ 3 + 45 * k ^ 2 + 669 * k + 3279) =
        (k + 16) * (k + 16) * (k + 16) * 2 := by ring
    rw [add_comm 16 k]
    omega

private theorem old_scales {b D : ℕ} (hd : 8 * b + 1 ≤ D) (S : Finset ℕ)
    (hs : ∀ u ∈ S, ∀ v ∈ S, u < v → D * u ≤ v)
    (t : ℕ) (ht : ∀ u ∈ S, D * u ≤ t) : 8 * b * (∑ u ∈ S, u) ≤ t := by
  induction S using Finset.induction_on_max generalizing t with
  | empty => simp
  | insert u S hm ih =>
    have hu := mem_insert_self u S
    have hh := ih (fun v hv w hw => hs v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
      u (fun v hv => hs v (mem_insert_of_mem hv) u hu (hm v hv))
    rw [sum_insert (fun h => (hm u h).false), Nat.mul_add]
    have h := (Nat.mul_le_mul_right u hd).trans (ht u hu)
    rw [Nat.add_mul, one_mul] at h
    omega

private theorem sparse_sum {D : ℕ} (hd : 2 ≤ D) (t : ℕ) (S : Finset ℕ)
    (hs : ∀ u ∈ S, ∀ v ∈ S, u < v → D * u ≤ v) (m : ℕ) (hm : ∀ u ∈ S, m ≤ u) :
    m * (∑ u ∈ S, 2 * t / u) ≤ 4 * t := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert u S hu ih =>
    have hh := ih (fun v hv w hw => hs v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
      (2 * u) (fun v hv => (Nat.mul_le_mul_right u hd).trans
        (hs u (mem_insert_self _ _) v (mem_insert_of_mem hv) (hu v hv)))
    rw [Nat.mul_assoc] at hh
    refine (Nat.mul_le_mul_right _ (hm u (mem_insert_self _ _))).trans ?_
    rw [sum_insert (fun h => (hu u h).false), Nat.mul_add]
    have h := Nat.mul_div_le (2 * t) u
    omega

private theorem scale_overlap {x a u t : ℕ} (hu : 16 ≤ u) (hut : u < t) (V : Finset ℕ)
    (hv : ∀ i ∈ V, ∀ j ∈ V, i < j → i + 2 ^ (u + 1) ≤ j) :
    (runEdges x a t ∩ V.biUnion (fun i => runEdges x i u)).card ≤ 2 * t / u + u := by
  let q := 2 ^ (u + 1)
  have hq : 0 < q := Nat.two_pow_pos _
  let W := V.filter fun i => a ≤ i + u ∧ i < a + t
  have hw : W.card ≤ 2 * t / q + 1 := by
    rw [← card_range (2 * t / q + 1)]
    refine card_le_card_of_injOn (fun i => (i + u - a) / q) ?_ ?_
    · intro i hi
      obtain ⟨_,h⟩ := mem_filter.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · have hlt (i : ℕ) (hi : i ∈ W) (j : ℕ) (hj : j ∈ W) (hij : i < j) :
          (i + u - a) / q < (j + u - a) / q := by
        obtain ⟨hi,hh⟩ := mem_filter.mp hi
        have hg : i + q ≤ j := hv i hi j (mem_filter.mp hj).1 hij
        have h := Nat.div_le_div_right (c := q) (show i + u - a + q ≤ j + u - a by omega)
        rw [Nat.add_div_right _ hq] at h
        exact h
      intro i hi j hj he
      exact le_antisymm (le_of_not_gt (fun h => (hlt j hj i hi h).ne he.symm))
        (le_of_not_gt (fun h => (hlt i hi j hj h).ne he))
  have hsub : runEdges x a t ∩ V.biUnion (fun i => runEdges x i u) ⊆
      W.biUnion (fun i => Ico i (i + u)) := by
    intro j hj
    obtain ⟨hm,hn⟩ := mem_inter.mp hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hn
    have hm' := mem_Ico.mp (mem_filter.mp hm).1
    have hn' := mem_Ico.mp (mem_filter.mp hij).1
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi,by omega⟩,(mem_filter.mp hij).1⟩
  have hdiv : (2 * t / q) * u ≤ 2 * t / u := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr
    rw [mul_assoc]
    have hs : u * u ≤ q := (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans (cube_le_gap hu)
    exact (Nat.mul_le_mul_left _ hs).trans (Nat.div_mul_le_self _ _)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa [Nat.add_mul] using (Nat.mul_le_mul_right u hw).trans
    (show (2 * t / q + 1) * u ≤ 2 * t / u + u by rw [Nat.add_mul,one_mul]; omega)

private def packedEdges (A : ℕ → Finset ℕ) (x t : ℕ) :=
  (A t).biUnion fun i => runEdges x i t

private theorem fresh_bound {b D : ℕ} (hb : 3 ≤ b) (hd : 8 * b + 1 ≤ D) (S : Finset ℕ)
    (hl : ∀ u ∈ S, 16 * b ≤ u) (hs : ∀ u ∈ S, ∀ v ∈ S, u < v → D * u ≤ v)
    (A : ℕ → Finset ℕ) (x t a : ℕ) (ht : ∀ u ∈ S, D * u ≤ t)
    (hv : ∀ u ∈ S, ∀ i ∈ A u, ∀ j ∈ A u, i < j → i + 2 ^ (u + 1) ≤ j)
    (hr : t / b + 1 < binaryRunCount (low (t + 1) (x / 2 ^ a))) :
    t ≤ 2 * b * (runEdges x a t \ S.biUnion (packedEdges A x)).card := by
  have ho : (runEdges x a t ∩ S.biUnion (packedEdges A x)).card ≤
      ∑ u ∈ S, (2 * t / u + u) := by
    rw [inter_biUnion]
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro u hu
    have h := hl u hu
    have h' := (Nat.mul_le_mul_right u (show 2 ≤ D by omega)).trans (ht u hu)
    exact scale_overlap (by omega) (by omega) _ (hv u hu)
  have h1 := sparse_sum (by omega : 2 ≤ D) t S hs _ hl
  have h2 := old_scales hd S hs t ht
  rw [sum_add_distrib] at ho
  have h3 := Nat.mul_le_mul_left b ho
  rw [Nat.mul_add] at h3
  rw [Nat.mul_assoc] at h1 h2
  rw [runEdges_count] at hr
  have h4 := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp
    (show t / b < (runEdges x a t).card by omega)
  rw [mul_comm] at h4
  have h5 := congrArg (fun n : ℕ => b * n)
    (card_sdiff_add_card_inter (runEdges x a t) (S.biUnion (packedEdges A x)))
  rw [Nat.mul_add] at h5
  rw [Nat.mul_assoc]
  omega

private theorem packed_bound {b D : ℕ} (hb : 3 ≤ b) (hd : 8 * b + 1 ≤ D) (S : Finset ℕ)
    (hl : ∀ u ∈ S, 16 * b ≤ u) (hs : ∀ u ∈ S, ∀ v ∈ S, u < v → D * u ≤ v)
    (A : ℕ → Finset ℕ) (x : ℕ)
    (hv : ∀ u ∈ S, ∀ i ∈ A u, ∀ j ∈ A u, i < j → i + 2 ^ (u + 1) ≤ j)
    (hr : ∀ t ∈ S, ∀ a ∈ A t, t / b + 1 < binaryRunCount (low (t + 1) (x / 2 ^ a))) :
    (∑ t ∈ S, t * (A t).card) ≤ 2 * b * (S.biUnion (packedEdges A x)).card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert t S hm ih =>
    have ht := mem_insert_self t S
    have hl' := fun u (hu : u ∈ S) => hl u (mem_insert_of_mem hu)
    have hs' := fun u (hu : u ∈ S) v (hv : v ∈ S) =>
      hs u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    have hv' := fun u (hu : u ∈ S) => hv u (mem_insert_of_mem hu)
    have hi := ih hl' hs' hv' (fun u hu => hr u (mem_insert_of_mem hu))
    let P := S.biUnion (packedEdges A x)
    let F := fun a => runEdges x a t \ P
    have hdj : (↑(A t) : Set ℕ).PairwiseDisjoint F := by
      intro i hi j hj hn
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      have hki := mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hk).1).1
      have hkj := mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hk').1).1
      have hpow := Nat.lt_two_pow_self (n := t + 1)
      rcases lt_or_gt_of_ne hn with h|h
      · have := hv t ht i hi j hj h
        omega
      · have := hv t ht j hj i hi h
        omega
    have hsub : (A t).biUnion F ⊆ packedEdges A x t \ P := by
      intro k hk
      obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
      obtain ⟨hki,hp⟩ := mem_sdiff.mp hk
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hki⟩,hp⟩
    rw [sum_insert (fun h => (hm t h).false), biUnion_insert, ← sdiff_union_self_eq_union,
      card_union_of_disjoint sdiff_disjoint, Nat.mul_add]
    refine Nat.add_le_add ?_ hi
    refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card hsub))
    rw [card_biUnion hdj, mul_sum, mul_comm t, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha => fresh_bound hb hd S hl' hs' A x t a
      (fun u hu => hs u (mem_insert_of_mem hu) t ht (hm u hu)) hv' (hr t ht a ha)

/-- Packing of all retained slices at a single target. -/
theorem slice_packing {b : ℕ} (hb : 3 ≤ b) :
    ∀ᶠ t₀ : ℕ in atTop, ∀ D : ℕ, 8 * b + 1 ≤ D → ∀ S : Finset ℕ,
      (∀ t ∈ S, t₀ ≤ t) → (∀ u ∈ S, ∀ t ∈ S, u < t → D * u ≤ t) →
      ∀ (A : ℕ → Finset ℕ) (x : ℕ), Odd x →
        (∀ t ∈ S, ∀ a ∈ A t, ∀ c ∈ A t, a < c → a + 2 ^ (t + 1) ≤ c) →
        (∀ t ∈ S, ∀ a ∈ A t, t / b + 1 < binaryRunCount (low (t + 1) (x / 2 ^ a))) →
        (∑ t ∈ S, t * (A t).card) ≤ 2 * b * runs x := by
  refine (eventually_ge_atTop (16 * b)).mono ?_
  intro t₀ h₀ D hd S hl hs A x _ hv hr
  refine (packed_bound hb hd S (fun u hu => h₀.trans (hl u hu)) hs A x hv hr).trans
    (Nat.mul_le_mul_left _ ?_)
  let E := S.biUnion (packedEdges A x)
  refine le_trans (card_le_card ?_) (runEdges_bound x (E.sup id + 1))
  intro i hi
  have h : i ≤ E.sup id := Finset.le_sup (f := id) hi
  obtain ⟨u,_,hi⟩ := mem_biUnion.mp hi
  obtain ⟨a,_,hi⟩ := mem_biUnion.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,(mem_filter.mp hi).2⟩

end Collatz.RunWindow

namespace Collatz.RunWindow

open Finset

/- Entries record the length of each maximal run minus one. -/
private def expandRuns : Bool → List ℕ → List Bool
  | _, [] => []
  | b, k :: ks => List.replicate (k+1) b ++ expandRuns (!b) ks

private theorem code_split_block (b : Bool) (l : List Bool) :
    ∃ k t, b :: l = List.replicate (k + 1) b ++ t ∧
      (t = [] ∨ t.head? = some (!b)) ∧ binaryRunCount (b :: l) = binaryRunCount t + 1 := by
  induction l with
  | nil => exact ⟨0, [], rfl, Or.inl rfl, rfl⟩
  | cons c l ih =>
    by_cases h : b = c
    · subst c
      obtain ⟨k,t,he,ht,hn⟩ := ih
      exact ⟨k + 1,t, by rw [List.replicate_succ, List.cons_append, ← he], ht,
        by rw [binaryRunCount, ite_eq_left rfl, hn]⟩
    · exact ⟨0,c::l,rfl,Or.inr (by cases b <;> cases c <;> simp_all),
        by rw [binaryRunCount, ite_eq_right h]⟩

private theorem expand_exists (r : ℕ) (l : List Bool) (b : Bool)
    (hf : l.head? = some b ∨ l = []) (hr : binaryRunCount l = r) :
    ∃ ks, expandRuns b ks = l ∧ ks.length = r := by
  induction r generalizing l b with
  | zero =>
    cases l with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons c l => have := binaryRunCount_pos c l; omega
  | succ r ih =>
    cases l with
    | nil => simp [binaryRunCount] at hr
    | cons c l =>
      have eq : c = b := by simpa using hf
      subst c
      obtain ⟨k,t,he,ht,hc⟩ := code_split_block b l
      obtain ⟨ks,hk,hl⟩ := ih t (!b) ht.symm (by omega)
      exact ⟨k :: ks, by rw [expandRuns, hk, ← he], by simp [hl]⟩

private theorem odd_word (k : ℕ) :
    canonicalWord (2 * k + 1) = true :: canonicalWord k := by
  have hl : (true :: canonicalWord k).getLast? = some true := by
    cases k with
    | zero => rfl
    | succ k =>
      have he := canonicalWord_getLast?_true (Nat.succ_pos k)
      cases hw : canonicalWord (k + 1) with
      | nil => simp [hw] at he
      | cons b w => rw [hw] at he; exact he
  simpa [add_comm] using canonicalWord_wval_eq hl

private theorem code_exists (x : ℕ) :
    ∃ ks, Odd x → expandRuns true ks = canonicalWord x ∧ ks.length = runs x := by
  by_cases ho : Odd x
  · have hh : (canonicalWord x).head? = some true := by
      obtain ⟨n,rfl⟩ := ho
      rw [odd_word]; rfl
    obtain ⟨ks,h⟩ := expand_exists _ _ _ (Or.inl hh) rfl
    exact ⟨ks,fun _ => h⟩
  · exact ⟨[],fun h => (ho h).elim⟩

private noncomputable def code (x : ℕ) := Classical.choose (code_exists x)

private def endpoints (t : ℕ) : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | p, k :: ks =>
    let q := p + (k+1)
    if 2^(t+1) ≤ k+1 then insert q (endpoints t q ks) else endpoints t q ks

/-- Endpoints of all maximal blocks of length at least 2^(t+1) on odd inputs. -/
@[no_expose] noncomputable def cuts (x t : ℕ) := endpoints t 0 (code x)

private theorem endpoint_min (t p : ℕ) (ks : List ℕ) :
    ∀ a ∈ endpoints t p ks, p + 2^(t+1) ≤ a := by
  induction ks generalizing p with
  | nil => simp [endpoints]
  | cons k ks ih =>
    intro a ha
    simp only [endpoints] at ha
    split at ha
    · rcases mem_insert.mp ha with rfl|ha
      · omega
      · have := ih _ _ ha; omega
    · have := ih _ _ ha; omega

theorem cuts_sep (x t : ℕ) :
    ∀ a ∈ cuts x t, ∀ c ∈ cuts x t, a < c → a + 2^(t+1) ≤ c := by
  unfold cuts
  generalize code x = ks
  generalize (0 : ℕ) = p
  induction ks generalizing p with
  | nil => simp [endpoints]
  | cons k ks ih =>
    simp only [endpoints]
    split
    · intro a ha c hc h
      rcases mem_insert.mp hc with rfl|hc
      · rcases mem_insert.mp ha with rfl|ha
        · omega
        · have := endpoint_min _ _ _ _ ha; omega
      · rcases mem_insert.mp ha with rfl|ha
        · exact endpoint_min _ _ _ _ hc
        · exact ih _ _ ha _ hc h
    · exact ih _

private theorem endpoint_at {x t : ℕ} (ho : Odd x) (ks : List ℕ) (u : List Bool) (b : Bool)
    (hx : x = wval (u ++ expandRuns b ks))
    (hl : expandRuns b ks ≠ [] → (expandRuns b ks).getLast? = some true) :
    ∀ a ∈ endpoints t u.length ks, ∃ z, Odd z ∧ AtCut (2^t) x z a := by
  induction ks generalizing u b with
  | nil => simp [endpoints]
  | cons k ks ih =>
    rw [expandRuns] at hx hl
    have hh := hl (by simp [List.replicate_succ])
    have htail : expandRuns (!b) ks ≠ [] → (expandRuns (!b) ks).getLast? = some true :=
      fun h => by rwa [List.getLast?_append_of_ne_nil _ h] at hh
    have hi := ih (u ++ List.replicate (k+1) b) (!b) (by rw [List.append_assoc]; exact hx) htail
    rw [List.length_append,List.length_replicate] at hi
    simp only [endpoints]
    split
    · rename_i h
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rw [pow_succ'] at h
        apply cut_of_block hx ho h (Nat.two_pow_pos _)
        cases ks with
        | nil => exact Or.inr ⟨rfl, by simpa [expandRuns,List.replicate_succ'] using hh⟩
        | cons g gs => exact Or.inl (by simp [expandRuns,List.replicate_succ])
      · exact hi _ ha
    · exact hi

theorem cuts_at {x t : ℕ} (ho : Odd x) :
    ∀ k ∈ cuts x t, ∃ a, Odd a ∧ AtCut (2^t) x a k := by
  have he : expandRuns true (code x) = canonicalWord x :=
    ((Classical.choose_spec (code_exists x)) ho).1
  apply endpoint_at ho (code x) [] true
  · simp [he, wval_canonicalWord]
  · rw [he]; exact fun _ => canonicalWord_getLast?_true ho.pos

private def bill (S : Finset ℕ) (p : ℕ) (ks : List ℕ) : ℕ :=
  ∑ t ∈ S, t * (endpoints t p ks).card

private def charge (S : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ t ∈ S, if 2^(t+1) ≤ k+1 then t else 0

private theorem bill_cons (S : Finset ℕ) (p k : ℕ) (ks : List ℕ) :
    bill S p (k :: ks) = charge S k + bill S (p+(k+1)) ks := by
  unfold bill charge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have hn : p+(k+1) ∉ endpoints t (p+(k+1)) ks := by
    intro h
    have := endpoint_min _ _ _ _ h
    have := Nat.two_pow_pos (t+1)
    omega
  simp only [endpoints]
  split
  · rw [card_insert_of_notMem hn, Nat.mul_succ, add_comm]
  · simp

private def grid (t D d : ℕ) := (range (d+1)).image (fun i => t*D^i)

private theorem grid_mem (t D d : ℕ) : t*D^d ∈ grid t D d :=
  mem_image.mpr ⟨d,mem_range.mpr (by omega),rfl⟩

private theorem charge_lt {t D d k : ℕ} (h : charge (grid t D d) k < t * D ^ d) :
    k+1 < 2^(t*D^d+1) := by
  by_contra! hn
  have hh := single_le_sum (f := fun u => if 2^(u+1) ≤ k+1 then u else 0)
    (fun _ _ => Nat.zero_le _) (grid_mem t D d)
  rw [ite_eq_left hn] at hh
  exact Nat.not_le_of_gt h hh

private theorem width {t D k : ℕ} (ht : 1 ≤ t) (hD : 2 ≤ D) (d : ℕ)
    (h : k + 1 < 2 ^ (t * D ^ d + 1)) :
    k < 2^(t+1+(D-1)*charge (grid t D d) k) := by
  induction d with
  | zero =>
    simp only [pow_zero,mul_one] at h
    exact lt_of_lt_of_le (by omega : k < 2^(t+1))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | succ d ih =>
    have hsub : grid t D d ⊆ grid t D (d+1) :=
      image_subset_image (range_mono (by omega))
    by_cases hs : k+1 < 2^(t*D^d+1)
    · have hle : charge (grid t D d) k ≤ charge (grid t D (d+1)) k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      exact (ih hs).trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _))
    have hsum : t*D^(d+1) ≤ t+(D-1)*charge (grid t D (d+1)) k := by
      have hg : grid t D d = (range (d+1)).image (fun i => t*D^i) := rfl
      have hi : Set.InjOn (fun i : ℕ => t*D^i) (range (d+1)) :=
        (show StrictMono (fun i : ℕ => t*D^i) from
          fun i j hij =>
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hD hij) ht).injective.injOn
      have hlow : (∑ i ∈ range (d+1), t*D^i) ≤ charge (grid t D (d+1)) k := by
        refine le_trans ?_ (show charge (grid t D d) k ≤ charge (grid t D (d+1)) k from
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
        unfold charge
        rw [hg, sum_image hi]
        apply sum_le_sum
        intro i hi
        apply le_of_eq
        symm
        apply ite_eq_left
        exact (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ
          (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by omega)
            (Nat.le_of_lt_succ (mem_range.mp hi)))))).trans (le_of_not_gt hs)
      refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left (D-1) hlow) t)
      have he (n : ℕ) : t*D^n = t+(D-1)*(∑ i ∈ range n, t*D^i) := by
        induction n with
        | zero => simp
        | succ n hn =>
          rw [sum_range_succ, mul_add, ← add_assoc, ← hn, pow_succ, ← mul_assoc,
            show t*D^n*D = t*D^n*(1+(D-1)) from congrArg _ (by omega)]
          ring
      exact (he _).le
    exact lt_of_lt_of_le (by omega : k < 2^(t*D^(d+1)+1))
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- Doubling the charge in the exponent pays for the choice of its value. -/
private theorem charge_sum (t A B : ℕ) :
    (∑ e ∈ range (B + 1), 2 ^ (t + 1 + e) * 2 ^ (A + 2 * (B - e))) ≤
      2 ^ (t + 2 + A + 2 * B) := by
  induction B with
  | zero =>
    rw [sum_range_succ, sum_range_zero, Nat.zero_add]
    simp only [Nat.sub_zero, mul_zero, add_zero, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ B ih =>
    rw [sum_range_succ']
    have he (e : ℕ) :
        2 ^ (t + 1 + (e + 1)) * 2 ^ (A + 2 * (B + 1 - (e + 1))) =
        2 * (2 ^ (t + 1 + e) * 2 ^ (A + 2 * (B - e))) := by
      rw [← add_assoc, pow_succ', Nat.succ_sub_succ_eq_sub, mul_assoc]
    simp_rw [he]
    rw [← mul_sum, add_zero, Nat.sub_zero, ← pow_add,
      show t + 1 + (A + 2 * (B + 1)) = t + 2 + A + 2 * B + 1 by omega,
      show t + 2 + A + 2 * (B + 1) = t + 2 + A + 2 * B + 1 + 1 by omega,
      pow_succ 2 (t + 2 + A + 2 * B + 1), pow_succ 2 (t + 2 + A + 2 * B)]
    omega

private def choices (t : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | r + 1, B => insert [] ((range (B + 1)).biUnion fun e =>
      (range (2 ^ (t + 1 + e))).biUnion fun k => (choices t r (B - e)).image (k :: ·))

private theorem choices_card (t r B : ℕ) :
    (choices t r B).card ≤ 2 ^ ((t + 3) * r + 2 * B) := by
  induction r generalizing B with
  | zero => rw [choices, card_singleton, Nat.mul_zero, Nat.zero_add]; exact Nat.two_pow_pos _
  | succ r ih =>
    rw [choices]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1 |>.trans ?_)
    refine (Nat.add_le_add_right (sum_le_sum ?_) 1).trans
      ((Nat.add_le_add_right (charge_sum t ((t + 3) * r) B) 1).trans ?_)
    · intro e _
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum (fun k _ => card_image_le.trans (ih (B - e)))).trans ?_
      simp
    · rw [show (t + 3) * (r + 1) + 2 * B = t + 2 + (t + 3) * r + 2 * B + 1 by ring, pow_succ]
      have := Nat.two_pow_pos (t + 2 + (t + 3) * r + 2 * B)
      omega

private theorem mem_choices {t D d : ℕ} (ht : 1 ≤ t) (hD : 2 ≤ D)
    (ks : List ℕ) (p r B : ℕ) (hr : ks.length ≤ r)
    (hT : bill (grid t D d) p ks < t * D ^ d)
    (hB : (D - 1) * bill (grid t D d) p ks ≤ B) :
    ks ∈ choices t r B := by
  induction r generalizing p ks B with
  | zero =>
    have he : ks = [] := by simpa using hr
    simp [he, choices]
  | succ r ih =>
    rw [choices]
    cases ks with
    | nil => exact mem_insert_self _ _
    | cons k ks =>
      rw [bill_cons] at hT hB
      rw [mul_add] at hB
      rw [List.length_cons] at hr
      have hc : charge (grid t D d) k < t * D ^ d := by omega
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨(D - 1) * charge (grid t D d) k,
        mem_range.mpr (by omega), mem_biUnion.mpr
          ⟨k,mem_range.mpr (width ht hD d (charge_lt hc)),mem_image.mpr
            ⟨ks,ih ks (p + (k + 1)) _ (by omega) (by omega) (by omega),rfl⟩⟩⟩)

/-- Count distinct odd states with a bounded weighted number of maximal long blocks. -/
theorem code_count {t₀ D d C R : ℕ} (ht : 1 ≤ t₀) (hD : 2 ≤ D)
    (hT : C * R < t₀ * D ^ d) (X : Finset ℕ) (ho : ∀ x ∈ X, Odd x)
    (hr : ∀ x ∈ X, runs x ≤ R)
    (hc : ∀ x ∈ X, (∑ t ∈ (range (d + 1)).image (fun i => t₀ * D ^ i),
      t * (cuts x t).card) ≤ C * R) :
    X.card ≤ 2 ^ ((t₀ + 3 + 2 * ((D - 1) * C)) * R) := by
  rw [show (t₀ + 3 + 2 * ((D - 1) * C)) * R =
      (t₀ + 3) * R + 2 * ((D - 1) * (C * R)) by ring]
  refine le_trans ?_ (choices_card _ _ _)
  refine card_le_card_of_injOn code ?_ ?_
  · intro x hx
    have he : (code x).length = runs x := (Classical.choose_spec (code_exists x) (ho x hx)).2
    have hb : bill (grid t₀ D d) 0 (code x) ≤ C * R := hc x hx
    exact mem_choices ht hD _ 0 _ _ (he.le.trans (hr x hx)) (hb.trans_lt hT)
      (Nat.mul_le_mul_left _ hb)
  · intro x hx y hy h
    have val (z : ℕ) (hz : z ∈ X) : wval (expandRuns true (code z)) = z := by
      have he : expandRuns true (code z) = canonicalWord z :=
        (Classical.choose_spec (code_exists z) (ho z hz)).1
      rw [he, wval_canonicalWord]
    exact (val x hx).symm.trans ((congrArg (fun l => wval (expandRuns true l)) h).trans (val y hy))

end Collatz.RunWindow

namespace Collatz.RunWindow
open Real Finset Filter

def ScaleEstimate (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ K tmin : ℕ, ∀ N R t0 d : ℕ, 1 ≤ N → 1 ≤ R →
  tmin ≤ t0 → 1 ≤ t0 → 2 ^ (t0 * (8 * b + 1) ^ d) ≤ N →
  16 * b * R < t0 * (8 * b + 1) ^ d →
  H N R ≤ 2 * (∑ t ∈ (range (d + 1)).image (fun i => t0 * (8 * b + 1) ^ i),
    (N / 2 ^ t + 1) * (2 * binCount (t + 2) (t / b + 2))) + 2 * 2 ^ ((t0 + K) * R)

private theorem tilt {a z : ℝ} {b : ℕ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (haz : exp (-a) ≤ z) (hab : a ≤ z * b) (t : ℕ) :
    (binCount (t + 2) (t / b + 2) : ℝ) ≤ exp (a + z + 2 * z * t) := by
  have htb : t / b ≤ t := Nat.div_le_self _ _
  have hta : a * (t / b : ℕ) ≤ z * t := calc
    _ ≤ z * b * (t / b : ℕ) := by gcongr
    _ = z * ((t / b : ℕ) * (b : ℝ)) := by ring
    _ ≤ z * t := by gcongr; exact_mod_cast Nat.div_mul_le_self t b
  unfold binCount
  rw [show t + 2 - 1 = t + 1 by omega]
  push_cast
  apply le_of_mul_le_mul_left _ (exp_pos (-a * ((t / b : ℕ) + 1)))
  calc
    _ ≤ ∑ i ∈ range (t + 1 + 1), exp (-a * i) * ((t + 1).choose i : ℝ) := by
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show t / b + 2 ≤ t + 1 + 1 by omega)) (fun _ _ _ => by positivity))
      refine sum_le_sum fun i hi => ?_
      have hi' : (i : ℝ) ≤ (t / b : ℕ) + (1 : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hi' (neg_nonpos.mpr ha))) (by positivity)
    _ = (exp (-a) + 1) ^ (t + 1) := by
      rw [add_pow]
      refine sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, ← exp_nat_mul, mul_comm (-a)]
    _ ≤ (exp z) ^ (t + 1) := by
      gcongr
      linarith [add_one_le_exp z]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      push_cast
      linarith

private theorem sum_bound {a z c : ℝ} {b N m T : ℕ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (haz : exp (-a) ≤ z) (hab : a ≤ z * b) (hc : 0 < c) (he : c + 2 * z = log 2)
    (S : Finset ℕ) (hs : S ⊆ Ico m (T + 1)) (hT : 2 ^ T ≤ N) :
    ((∑ t ∈ S, (N / 2 ^ t + 1) * (2 * binCount (t + 2) (t / b + 2)) : ℕ) : ℝ) ≤
      4 * N * exp (a + z) * (exp (-c * m) * (1 - exp (-c))⁻¹) := by
  push_cast
  have hr : exp (-c) < 1 := exp_lt_one_iff.mpr (by linarith)
  calc
    _ ≤ ∑ t ∈ S, 4 * (N : ℝ) * exp (a + z) * exp (-c * t) := by
      refine sum_le_sum fun t ht => ?_
      have htN : 2 ^ t ≤ N := le_trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_lt_succ (mem_Ico.mp (hs ht)).2)) hT
      have hdiv : ((N / 2 ^ t : ℕ) : ℝ) + 1 ≤ 2 * ((N : ℝ) / 2 ^ t) := by
        have hd : ((N / 2 ^ t : ℕ) : ℝ) ≤ N / (2 : ℝ) ^ t := by
          simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ t))
        have hu : (1 : ℝ) ≤ (N : ℝ) / 2 ^ t :=
          (one_le_div (by positivity)).mpr (by exact_mod_cast htN)
        linarith
      refine (mul_le_mul hdiv (mul_le_mul_of_nonneg_left (tilt ha hz haz hab t)
        (by norm_num)) (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [show (2 : ℝ) ^ t = exp (t * log 2) by
        rw [exp_nat_mul, exp_log (by norm_num)], div_eq_mul_inv, ← exp_neg,
        show a + z + 2 * z * t = a + z + (-c * t + t * log 2) by rw [← he]; ring,
        exp_add (a + z), exp_add (-c * t), exp_neg]
      field_simp
      ring
    _ ≤ 4 * N * exp (a + z) * ∑ t ∈ Ico m (T + 1), exp (-c * t) := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ _ := by
      rw [sum_Ico_eq_sum_range]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg := (summable_geometric_of_lt_one (exp_pos _).le hr).sum_le_tsum
        (range (T + 1 - m)) (fun i _ => by positivity)
      rw [tsum_geometric_of_lt_one (exp_pos _).le hr] at hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos (-c * m)).le)
      rw [mul_sum]
      refine sum_le_sum fun i _ => le_of_eq ?_
      rw [← exp_nat_mul, ← exp_add, Nat.cast_add]
      congr 1
      ring

private theorem choose_scale {m N b R : ℕ} (hm : 1 ≤ m) (hb : 3 ≤ b)
    (hN : 2 ^ m ≤ N) (hbig : 2 ^ ((8 * b + 1) * (16 * b * R)) ≤ N) :
    ∃ d : ℕ, 2 ^ (m * (8 * b + 1) ^ d) ≤ N ∧ 16 * b * R < m * (8 * b + 1) ^ d := by
  let D := 8 * b + 1
  let n := Nat.log 2 N
  have hD : 1 < D := by unfold D; omega
  have hmn : m ≤ n := Nat.le_log_of_pow_le (by decide) hN
  have hn : D * (16 * b * R) ≤ n := Nat.le_log_of_pow_le (by decide) hbig
  let d := Nat.log D (n / m)
  have hd : D ^ d ≤ n / m := Nat.pow_log_le_self D
    (Nat.ne_of_gt ((Nat.le_div_iff_mul_le hm).mpr (by simpa using hmn)))
  refine ⟨d, Nat.pow_le_of_le_log (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hN)) (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hm).mp hd), ?_⟩
  have hd' : n / m < D ^ (d + 1) := Nat.lt_pow_succ_log_self hD _
  have hl := hn.trans_lt ((Nat.div_lt_iff_lt_mul hm).mp hd')
  rw [pow_succ, show D ^ d * D * m = D * (m * D ^ d) by ring] at hl
  exact lt_of_mul_lt_mul_left hl (by omega)

private theorem scale_parameters {N R L K b : ℕ} {v c : ℝ} (hN : 1 ≤ N)
    (hv : v * (R + 1 : ℝ) * log 2 = log N) (hc : c ≤ log 2)
    (hL : (8 * b + 1) * (16 * b) ≤ L) (hlarge : (L : ℝ) ≤ v)
    {m : ℕ} (hm : (m : ℝ) + K ≤ v) :
    2 ^ m ≤ N ∧ 2 ^ ((8 * b + 1) * (16 * b * R)) ≤ N ∧
    (2 : ℝ) ^ ((m + K) * R) ≤ N * exp (-c * v) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hv0 : 0 ≤ v := (Nat.cast_nonneg L).trans hlarge
  have hpow (p : ℕ) (hp : (p : ℝ) ≤ v * (R + 1 : ℝ)) : 2 ^ p ≤ N := by
    have h : (2 : ℝ) ^ p ≤ N := by
      apply (log_le_log_iff (by positivity) hNp).mp
      rw [log_pow, ← hv]
      gcongr
    exact_mod_cast h
  refine ⟨hpow _ (by nlinarith [mul_nonneg hv0 (Nat.cast_nonneg (α := ℝ) R)]),
    hpow _ ?_, ?_⟩
  · rw [← Nat.mul_assoc, Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr hL).trans hlarge) (by linarith) (by positivity) hv0
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_mul hNp.ne' (exp_pos _).ne', log_exp, ← hv]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) R)) hlog.le
    nlinarith [mul_le_mul_of_nonneg_right hc hv0]

set_option maxHeartbeats 800000 in
-- The final comparison combines floor casts, the finite sum and the exponential bound.
theorem ScaleEstimate.optimize {H : ℕ → ℕ → ℕ} (hs : ScaleEstimate H)
    (hH : ∀ N R, 1 ≤ N → 1 ≤ R → H N R ≤ N) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R : ℕ, 1 ≤ N → 1 ≤ R →
      (H N R : ℝ) / N ≤ C * (N : ℝ) ^ (-(1 - ε) / (R + 1 : ℝ)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  let z := ε * log 2 / 2
  let c := (1 - ε) * log 2
  have hz : 0 < z := by unfold z; positivity
  have hc : 0 < c := mul_pos (by linarith) hl
  have he : c + 2 * z = log 2 := by unfold c z; ring
  let a := -log z
  have ha : 0 ≤ a := neg_nonneg.mpr (log_nonpos hz.le
    (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]))
  have haz : exp (-a) ≤ z := by unfold a; rw [neg_neg, exp_log hz]
  obtain ⟨k, hk⟩ := exists_nat_gt (a / z)
  let b := k + 3
  have hb : 3 ≤ b := by omega
  have hab : a ≤ z * b := by
    rw [mul_comm, ← div_le_iff₀ hz]
    exact hk.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨K, tmin, hs⟩ := hs b hb
  let L := (8 * b + 1) * (16 * b) + K + tmin + 1
  let A := 8 * exp (a + z) * (1 - exp (-c))⁻¹ * exp (c * L)
  have hr : 0 < 1 - exp (-c) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + 2 + exp (c * L), by positivity, ?_⟩
  intro N R hN hR
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let v := log N / (R + 1 : ℝ) / log 2
  have hv : v * (R + 1 : ℝ) * log 2 = log N := by
    unfold v
    field_simp
  rw [rpow_def_of_pos hNp, show log N * (-(1 - ε) / (R + 1 : ℝ)) = -c * v by
    unfold c v; field_simp]
  apply (div_le_iff₀ hNp).mpr
  by_cases hlarge : (L : ℝ) ≤ v
  · let m := ⌊v⌋₊ - K
    have hfloor : L ≤ ⌊v⌋₊ := Nat.le_floor hlarge
    unfold L at hfloor
    have hm : 1 ≤ m := by unfold m; omega
    have hmk : (m : ℝ) + K ≤ v := by
      rw [← Nat.cast_add, show m + K = ⌊v⌋₊ by unfold m; omega]
      exact Nat.floor_le ((Nat.cast_nonneg L).trans hlarge)
    have hvm : v ≤ m + (L : ℝ) := by
      rw [← Nat.cast_add]
      apply (Nat.lt_floor_add_one v).le.trans
      exact_mod_cast (show ⌊v⌋₊ + 1 ≤ m + L by unfold m L; omega)
    obtain ⟨hp, hbig, hw⟩ := scale_parameters hN hv (by linarith : c ≤ log 2)
      (show (8 * b + 1) * (16 * b) ≤ L by unfold L; omega) hlarge hmk
    obtain ⟨d, hd, hd'⟩ := choose_scale hm hb hp hbig
    have hf := hs N R m d hN hR (by unfold m; omega) hm hd hd'
    let S := (range (d + 1)).image (fun i => m * (8 * b + 1) ^ i)
    have hS : S ⊆ Ico m (m * (8 * b + 1) ^ d + 1) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      exact mem_Ico.mpr ⟨Nat.le_mul_of_pos_right _ (by positivity),
        Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_lt_succ (mem_range.mp hi))))⟩
    have hsum := sum_bound ha hz.le haz hab hc he S hS hd
    have hx : exp (-c * m) ≤ exp (c * L) * exp (-c * v) := by
      rw [← exp_add, exp_le_exp]
      nlinarith
    have hf' := Nat.cast_le (α := ℝ) |>.mpr hf
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hf'
    refine hf'.trans ?_
    calc
      _ ≤ 2 * (4 * N * exp (a + z) *
            (exp (c * L) * exp (-c * v) * (1 - exp (-c))⁻¹)) +
            2 * (N * exp (-c * v)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (hsum.trans (by gcongr)) (by norm_num)) (mul_le_mul_of_nonneg_left hw (by norm_num))
      _ = (A + 2) * exp (-c * v) * N := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le) hNp.le
  · have hh : (H N R : ℝ) ≤ N := by exact_mod_cast hH N R hN hR
    refine hh.trans (le_mul_of_one_le_left hNp.le ?_)
    calc
      1 ≤ exp (c * L) * exp (-c * v) := by
        rw [← exp_add, one_le_exp_iff]
        nlinarith [lt_of_not_ge hlarge]
      _ ≤ _ := by gcongr; linarith

end Collatz.RunWindow

namespace Collatz.RunWindow
open Finset Filter
open scoped Topology
set_option autoImplicit false

/-- Maximum over all distinct initial windows, with empty supremum zero. -/
noncomputable def worstHits (N R : ℕ) : ℕ := by
  classical
  exact ((range (N+1)).filter fun h => ∃ x : ℕ, Odd x ∧
    Set.InjOn (fun j => T^[j] x) (Set.Iio N) ∧ (hits x N R).card = h).sup id

theorem worstHits_le {N R M : ℕ} (h : ∀ x, Odd x →
    Set.InjOn (fun j => T^[j] x) (Set.Iio N) → (hits x N R).card ≤ M) :
    worstHits N R ≤ M := by
  classical
  unfold worstHits
  refine Finset.sup_le fun k hk => ?_
  obtain ⟨x,ho,hi,rfl⟩ := (mem_filter.mp hk).2
  exact h x ho hi

theorem hits_le_worstHits {N R x : ℕ} (ho : Odd x)
    (hi : Set.InjOn (fun j => T^[j] x) (Set.Iio N)) :
    (hits x N R).card ≤ worstHits N R := by
  classical
  unfold worstHits
  refine Finset.le_sup (f := id) (b := (hits x N R).card) ?_
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by
    simpa using card_le_card (show hits x N R ⊆ range N from filter_subset _ _))),
    x,ho,hi,rfl⟩

theorem worstHits_bound (N R : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ R) : worstHits N R ≤ N :=
  worstHits_le fun x _ _ => by
    simpa using card_le_card (show hits x N R ⊆ range N from filter_subset _ _)

theorem worstHits_scale : ScaleEstimate worstHits := by
  intro b hb
  obtain ⟨tmin,htmin⟩ := eventually_atTop.1 (slice_packing hb)
  let D := 8 * b + 1
  have hd : 2 ≤ D := by unfold D; omega
  refine ⟨3 + 2 * ((D - 1) * (16 * b)),tmin,?_⟩
  intro N R t₀ d _ hr ht ht' _ hT
  let U := (range (d+1)).image fun i => t₀ * D ^ i
  have lowU : ∀ t ∈ U, t₀ ≤ t := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have sepU : ∀ u ∈ U, ∀ t ∈ U, u < t → D * u ≤ t := by
    intro u hu t ht h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have hij : i < j := lt_of_not_ge fun e => h.not_ge
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < D) e))
    rw [show D * (t₀ * D ^ i) = t₀ * D ^ (i+1) by rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hij)
  apply worstHits_le
  intro x ho hi
  let S := hits x N R
  have hS : S ⊆ range N := filter_subset _ _
  let K := fun t i => cuts (T^[i] x) t
  obtain ⟨G,hG,hcard,hbudget⟩ := total_budget (R := R) x b U hS K
    (fun _ i _ => cuts_at (T_iterate_odd ho i)) (fun _ _ _ => cuts_sep _ _)
    (fun j hj A hv => (htmin t₀ ht D le_rfl U lowU sepU A _ (T_iterate_odd ho j)
      (fun t h => (hv t h).1) (fun t h => (hv t h).2)).trans
        (Nat.mul_le_mul_left _ (mem_filter.mp hj).2))
  let w := fun i => ∑ t ∈ U, t * (K t i).card
  let L := G.filter fun i => w i ≤ 16 * b * R
  have sub : L ⊆ S := (filter_subset _ _).trans hG
  have hit : S.card ≤ 2 * (∑ t ∈ U, loss N b t) + 2 * L.card :=
    small_weight (by omega : 0 < b) hr w hcard hbudget
  let F := fun i => T^[i] x
  have inj : Set.InjOn F ↑L := hi.mono fun i h => mem_range.mp (hS (sub h))
  have hc := code_count (D := D) (C := 16 * b) (R := R) (d := d) ht' hd hT
    (L.image F)
    (by intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact T_iterate_odd ho i)
    (by intro y hy; obtain ⟨i,h,rfl⟩ := mem_image.mp hy; exact (mem_filter.mp (sub h)).2)
    (by intro y hy; obtain ⟨i,h,rfl⟩ := mem_image.mp hy; exact (mem_filter.mp h).2)
  rw [card_image_of_injOn inj, Nat.add_assoc t₀] at hc
  exact hit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)

theorem distinct_window_uniform {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R x : ℕ, 1 ≤ N → 1 ≤ R → Odd x →
      Set.InjOn (fun j => T^[j] x) (Set.Iio N) →
      ((hits x N R).card : ℝ) / N ≤ C * (N : ℝ) ^ (-(1 - ε) / (R + 1 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := worstHits_scale.optimize worstHits_bound hε hε'
  refine ⟨C,hC,fun N R x hn hr ho hi => le_trans ?_ (h N R hn hr)⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hits_le_worstHits ho hi)) (by positivity)

example : bitChanges 0b111001011 = 4 := by decide

/-- A nonempty binary word has one more run than unequal adjacent pairs. -/
theorem runs_eq_changes (b : Bool) : ∀ w, binaryRunCount (b :: w) = changes (b :: w) + 1
  | [] => rfl
  | d :: w => by
    rw [binaryRunCount, changes, runs_eq_changes d w]
    split <;> rfl

theorem runs_eq_bitChanges {x : ℕ} (hx : 0 < x) : runs x = bitChanges x + 1 := by
  unfold runs bitChanges
  have ht := canonicalWord_getLast?_true hx
  cases h : canonicalWord x with
  | nil => simp [h] at ht
  | cons b w => exact runs_eq_changes b w

/-- Every index below the threshold contributes to the count at run cap
⌊c log N⌋ + 1. This includes words consisting entirely of ones. -/
theorem count_partition (x N : ℕ) (c : ℝ) (ho : Odd x) :
    N ≤ countAbove x N c + (hits x N (⌊c * Real.log N⌋₊ + 1)).card := by
  classical
  let P := fun j : ℕ => c * Real.log N ≤ (bitChanges (T^[j] x) : ℝ)
  have h : (range N).filter (fun j => ¬ P j) ⊆ hits x N (⌊c * Real.log N⌋₊ + 1) := by
    intro j hj
    obtain ⟨hj,hsmall⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj, ?_⟩
    rw [runs_eq_bitChanges (T_iterate_odd ho j).pos]
    exact Nat.succ_le_succ (Nat.le_floor (lt_of_not_ge hsmall).le)
  have hh := card_filter_add_card_filter_not (s := range N) P
  rw [card_range] at hh
  exact hh.ge.trans (Nat.add_le_add_left (card_le_card h) _)

open Real

/-- Fix ε = 1/2 in the uniform estimate. For A > 0, taking c = 1/(4A)
and log N ≥ 8A makes the proportion below the threshold at most C exp(−A). -/
theorem any_fixed_proportion : AnyFixedProportion := by
  intro p _ hp
  obtain ⟨C,hC,hu⟩ := distinct_window_uniform (ε := 1/2) (by norm_num) (by norm_num)
  have hd : 0 < 1-p := by linarith
  let A := C / (1-p)
  have hA : 0 < A := by unfold A; positivity
  let c := 1 / (4*A)
  have hc : 0 < c := by unfold c; positivity
  have he : C * exp (-A) ≤ 1-p := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
    exact (div_le_iff₀ hd).mp (show A ≤ exp A by linarith [add_one_le_exp A])
  refine ⟨c,hc,?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (8*A)), eventually_ge_atTop 1] with N hN hn
  change 8*A ≤ log N at hN
  intro x ho hi
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let R := ⌊c * log N⌋₊ + 1
  have hr : (R : ℝ) + 1 ≤ c * log N + 2 := by
    have hl : 0 ≤ log N := by linarith
    unfold R
    push_cast
    linarith [Nat.floor_le (show 0 ≤ c * log N by positivity)]
  have hpow : (N : ℝ) ^ (-(1 - (1:ℝ)/2) / (R + 1 : ℝ)) ≤ exp (-A) := by
    rw [rpow_def_of_pos hpos, exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have heq : A * (c * log N + 2) = log N / 4 + 2*A := by
      unfold c
      field_simp
    linarith [mul_le_mul_of_nonneg_left hr hA.le]
  have hbound := (hu N R x hn (Nat.succ_pos _) ho hi).trans
    ((mul_le_mul_of_nonneg_left hpow hC.le).trans he)
  have htotal : (N : ℝ) ≤ countAbove x N c + ((hits x N R).card : ℝ) := by
    exact_mod_cast count_partition x N c ho
  linarith [(div_le_iff₀ hpos).mp hbound]

theorem at_least_half : AtLeastHalf := by
  obtain ⟨c,hc,h⟩ := any_fixed_proportion (1/2) (by norm_num) (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  intro x ho hi
  have hh : (N : ℝ) ≤ 2 * (countAbove x N c : ℝ) := by linarith [hN x ho hi]
  exact_mod_cast hh

#print axioms distinct_window_uniform
#print axioms any_fixed_proportion
#print axioms at_least_half


end Collatz.RunWindow
