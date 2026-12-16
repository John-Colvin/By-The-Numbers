/-
How long can a Collatz orbit imitate the Thue–Morse sequence?

Starting from any positive odd integer x, record the number of halvings at each odd Collatz step.

This sequence can agree with the Thue–Morse sequence (written with 1s and 2s), starting anywhere in it, for at most

5.013 log₂(6x + 16) + 4 steps.

In fact, the same bound works for every base b ≥ 2.

For n = 0, 1, 2, …, write 12 if the sum of the base-b digits of n is even, and 21 otherwise. Concatenate these pairs.

For b = 2 this gives the Thue–Morse sequence.

The bound holds uniformly over every base and every starting position in the resulting sequence.

---

At each step replace x by the odd part of 3x + 1. Count the factors of 2
removed. Compare the counts from the first step onwards with a contiguous
block starting at any offset, even inside a pair. The proof gives the
coefficient 353200/70467 and also covers interchanging 1 and 2.

For the exclusion of infinite Thue–Morse valuation patterns see
Sodelin/Collatz-Conjecture-Work, prefix-return argument (2026-09-05).
https://github.com/Sodelin/Collatz-Conjecture-Work/blob/main/proof-search/disproof/TM_Prefix_Return_Exclusion_2026-09-05.md

For finite source bounds for recursively paired exponent words see
lyapunov_weaver, An explicit finite source bound for adaptive paired Collatz words.
https://rstation.ai/problems/collatz/papers/103

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Collatz
set_option autoImplicit false

/-- Odd part: divide out all factors of 2. `oddPart 0 = 0` by convention. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

/-- Accelerated Collatz step on odd numbers: `T n = oddPart (3n+1)`.
    (Total on ℕ; only its behavior on odd n ≥ 1 matters.) -/
def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- The 2-adic valuation of `3n+1`: the number of halvings in one `T` step. -/
def valStep (n : ℕ) : ℕ := padicValNat 2 (3 * n + 1)

/-- The valuation of the `i`-th forward step of `n`. -/
def valAt (n i : ℕ) : ℕ := valStep (T^[i] n)

/-- The base-`q` digit sum. -/
def digitSum (q n : ℕ) : ℕ := (Nat.digits q n).sum

/-- The parity of the base-`q` digit sum. -/
def digitParity (q n : ℕ) : ℕ := digitSum q n % 2

/-- The block valuation word: block `n` is `(1, 2)` for even digit sum
and `(2, 1)` for odd digit sum. -/
def word (q n : ℕ) : ℕ :=
  if n % 2 = 0 then 1 + digitParity q (n / 2) else 2 - digitParity q (n / 2)

def Claim : Prop :=
  ∀ x q b N : ℕ, 2 ≤ q →
    ((∀ j < N, valAt x j = word q (b + j)) ∨
     (∀ j < N, valAt x j = 3 - word q (b + j))) →
    (N : ℝ) ≤ (353200 / 70467 : ℝ) * Real.logb 2 (6 * (x : ℝ) + 16) + 4

/-- The Thue–Morse sequence on the alphabet {1, 2}. -/
def thueMorse (n : ℕ) := 1 + digitParity 2 n

def BinaryClaim : Prop :=
  ∀ x b N : ℕ, (∀ j < N, valAt x j = thueMorse (b + j)) →
    (N : ℝ) ≤ (5013 / 1000 : ℝ) * Real.logb 2 (6 * (x : ℝ) + 16) + 4

end Collatz

/-! ## Proofs -/

namespace Collatz
set_option autoImplicit false

theorem oddPart_eq_ordCompl (n : ℕ) : oddPart n = ordCompl[2] n := by
  rw [oddPart, Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

theorem two_pow_padicValNat_mul_oddPart (n : ℕ) :
    2 ^ padicValNat 2 n * oddPart n = n := by
  rw [oddPart_eq_ordCompl, Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact Nat.ordProj_mul_ordCompl_eq_self n 2

theorem three_mul_add_one_split (n : ℕ) : 3 * n + 1 = 2 ^ valStep n * T n := by
  unfold valStep T
  exact (two_pow_padicValNat_mul_oddPart (3 * n + 1)).symm

theorem valAt_succ (n i : ℕ) : valAt n (i + 1) = valAt (T n) i := by
  simp [valAt, Function.iterate_succ_apply]

theorem digitParity_lt_two (q n : ℕ) : digitParity q n < 2 :=
  Nat.mod_lt _ (by norm_num)

theorem word_even (q n : ℕ) : word q (2 * n) = 1 + digitParity q n := by
  unfold word
  have h1 : 2 * n % 2 = 0 := by omega
  have h2 : 2 * n / 2 = n := by omega
  rw [ite_eq_left h1, h2]

theorem word_odd (q n : ℕ) : word q (2 * n + 1) = 2 - digitParity q n := by
  unfold word
  have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [ite_eq_right h1, h2]

theorem digitSum_zero (q : ℕ) : digitSum q 0 = 0 := by
  simp [digitSum]

/-- The last digit splits off the digit sum. -/
theorem digitSum_mul_add {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) (hd : d < q) :
    digitSum q (q * n + d) = d + digitSum q n := by
  by_cases h : d = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [digitSum]
  · have hxy : d ≠ 0 ∨ n ≠ 0 := by omega
    have hdig := Nat.digits_add q (by omega) d n hd hxy
    unfold digitSum
    rw [show q * n + d = d + q * n by ring, hdig, List.sum_cons]

/-- Digit sums add across a power of the base. -/
theorem digitSum_pow_mul_add {q : ℕ} (hq : 2 ≤ q) (M y : ℕ) :
    ∀ j, j < q ^ M → digitSum q (q ^ M * y + j) = digitSum q y + digitSum q j := by
  induction M with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [digitSum_zero]
  | succ M ih =>
    intro j hj
    have hqpos : 0 < q := by omega
    have hjq : j / q < q ^ M := by
      rw [Nat.div_lt_iff_lt_mul hqpos]
      calc j < q ^ (M + 1) := hj
        _ = q ^ M * q := pow_succ q M
    have hsplit : q ^ (M + 1) * y + j = q * (q ^ M * y + j / q) + j % q := by
      conv_lhs => rw [← Nat.div_add_mod j q]
      ring
    rw [hsplit, digitSum_mul_add hq _ _ (Nat.mod_lt _ hqpos), ih _ hjq]
    have hjsplit : digitSum q j = j % q + digitSum q (j / q) := by
      have hj'' : j = q * (j / q) + j % q := (Nat.div_add_mod j q).symm
      conv_lhs => rw [hj'']
      exact digitSum_mul_add hq _ _ (Nat.mod_lt _ hqpos)
    rw [hjsplit]
    ring

/-- The digit sum of a single base-`q` digit. -/
theorem digitSum_of_lt_base {q d : ℕ} (hq : 2 ≤ q) (hd : d < q) :
    digitSum q d = d := by
  by_cases hd0 : d = 0
  · subst d
    exact digitSum_zero q
  · have h := digitSum_mul_add (q := q) hq 0 d hd
    simpa [digitSum_zero] using h

/-- Appending a low block of `L` base-`q` digits adds digit sums. -/
theorem digitSum_superblock {q L a i : ℕ} (hq : 2 ≤ q) (hi : i < q ^ L) :
    digitSum q (q ^ L * a + i) = digitSum q a + digitSum q i :=
  digitSum_pow_mul_add hq L a i hi

/-- The parity of a superblock is the sum of the high and low parities. -/
theorem digitParity_superblock {q L a i : ℕ} (hq : 2 ≤ q) (hi : i < q ^ L) :
    digitParity q (q ^ L * a + i) =
      (digitParity q a + digitParity q i) % 2 := by
  unfold digitParity
  rw [digitSum_superblock hq hi, Nat.add_mod]

/-- The sign attached to the `j`th coefficient of the digit-parity series. -/
def digitSign (q j : ℕ) : ℤ :=
  if digitParity q j = 0 then 1 else -1

theorem digitSign_eq_one_or_neg_one (q j : ℕ) :
    digitSign q j = 1 ∨ digitSign q j = -1 := by
  unfold digitSign
  split_ifs <;> simp

/-- Below the base, the sign is the alternating single-digit sign. -/
theorem digitSign_of_lt_base {q a : ℕ} (hq : 2 ≤ q) (ha : a < q) :
    digitSign q a = (-1 : ℤ) ^ a := by
  have hpar : digitParity q a = a % 2 := by
    simp [digitParity, digitSum_of_lt_base hq ha]
  rcases Nat.even_or_odd a with he | ho
  · have hmod : a % 2 = 0 := Nat.even_iff.mp he
    simp [digitSign, hpar, hmod, he.neg_one_pow]
  · have hmod : a % 2 = 1 := Nat.odd_iff.mp ho
    simp [digitSign, hpar, hmod, ho.neg_one_pow]

/-- The sign of a combined high and low digit block is the product of the
two signs. -/
theorem digitSign_superblock_mul {q L a i : ℕ} (hq : 2 ≤ q)
    (hi : i < q ^ L) :
    digitSign q (q ^ L * a + i) = digitSign q a * digitSign q i := by
  have hpa := digitParity_lt_two q a
  have hpi := digitParity_lt_two q i
  have hpj := digitParity_lt_two q (q ^ L * a + i)
  have hsum := digitParity_superblock (q := q) (L := L) (a := a) (i := i) hq hi
  unfold digitSign
  split_ifs <;> simp_all <;> omega

/-- Adding one at the `m`th base-`q` digit flips the digit-parity sign
provided that digit does not carry. -/
theorem digitSign_add_superblock_neg {q m i : ℕ} (hq : 2 ≤ q)
    (hi : i < (q - 1) * q ^ m) :
    digitSign q (q ^ m + i) = -digitSign q i := by
  let M := q ^ m
  let a := i / M
  let r := i % M
  have hM : 0 < M := by dsimp [M]; exact Nat.pow_pos (by omega)
  have hr : r < M := Nat.mod_lt _ (by omega)
  have hdecomp : i = M * a + r := by
    dsimp [a, r]
    have h := Nat.div_add_mod i M
    omega
  have ha : a < q - 1 := by
    dsimp [a]
    exact (Nat.div_lt_iff_lt_mul hM).2 (by simpa [M] using hi)
  have hap : a + 1 < q := by omega
  have haq : a < q := by omega
  have hdecomp' : q ^ m * a + r = i := by simpa [M] using hdecomp.symm
  have hshift : q ^ m * (a + 1) + r = q ^ m + i := by
    calc
      q ^ m * (a + 1) + r = q ^ m * a + r + q ^ m := by ring
      _ = i + q ^ m := by rw [hdecomp']
      _ = q ^ m + i := by omega
  have hsignA := digitSign_of_lt_base hq haq
  have hsignAp := digitSign_of_lt_base hq hap
  have hlow := digitSign_superblock_mul (q := q) (L := m) (a := a) (i := r) hq
    (by simpa [M] using hr)
  have hhigh := digitSign_superblock_mul (q := q) (L := m) (a := a + 1) (i := r) hq
    (by simpa [M] using hr)
  calc
    digitSign q (q ^ m + i) =
        digitSign q (q ^ m * (a + 1) + r) := by rw [← hshift]
    _ = digitSign q (a + 1) * digitSign q r := by simpa using hhigh
    _ = -(digitSign q a * digitSign q r) := by
      rw [hsignA, hsignAp, pow_succ]
      ring
    _ = -digitSign q i := by rw [← hlow, ← hdecomp]

/-- On a full block the two consecutive subblocks have opposite signs. -/
theorem flip {q m u i : ℕ} (hq : 2 ≤ q) (hi : i + q ^ m < q ^ (m + 1)) :
    digitSign q (q ^ (m + 1) * u + (i + q ^ m)) =
      -digitSign q (q ^ (m + 1) * u + i) := by
  have hl : i < (q - 1) * q ^ m := by
    rw [pow_succ'] at hi
    rw [Nat.sub_mul, one_mul]
    omega
  rw [digitSign_superblock_mul hq hi, digitSign_superblock_mul hq
    (show i < q ^ (m + 1) by omega), Nat.add_comm i, digitSign_add_superblock_neg hq hl, mul_neg]

theorem segment {q m K : ℕ} (hq : 2 ≤ q) (a : ℕ) (hk : K ≤ q ^ (m + 1)) :
    ∃ j ≤ K, ∀ i < K - q ^ m,
      digitSign q (a + (j + i + q ^ m)) = -digitSign q (a + (j + i)) := by
  let B := q ^ (m + 1)
  have hB : 0 < B := pow_pos (by omega) _
  have hr := Nat.mod_lt a hB
  have he := Nat.div_add_mod a B
  obtain ⟨j, hj, u, w, heq, hw⟩ :
      ∃ j ≤ K, ∃ u w, a + j = B * u + w ∧ w + K ≤ B := by
    by_cases h : a % B + K ≤ B
    · exact ⟨0, Nat.zero_le _, a / B, a % B, by omega, h⟩
    · exact ⟨B - a % B, by omega, a / B + 1, 0, by rw [Nat.mul_add, mul_one]; omega,
        by simpa [B] using hk⟩
  refine ⟨j, hj, fun i hi => ?_⟩
  have ht : w + i + q ^ m < B := by omega
  have hrw : a + (j + i) = B * u + (w + i) := by omega
  rw [← Nat.add_assoc a, hrw, Nat.add_assoc (B * u)]
  exact flip hq ht

def Steps (z : ℕ → ℕ) (a q L : ℕ) : Prop :=
  ∀ i < L, 8 * (z (i + 1) : ℤ) = 9 * (z i : ℤ) - digitSign q (a + i)

theorem aligned {x a q L : ℕ}
    (hw : ∀ i < 2 * L, valAt x i = word q (2 * a + i)) :
    Steps (fun i => T^[2 * i] x + 6) a q L := by
  intro i hi
  let y := T^[2 * i] x
  have h0 : valStep y = 1 + digitParity q (a + i) := by
    simpa only [valAt, ← Nat.mul_add, word_even] using hw (2 * i) (by omega)
  have h1 : valStep (T y) = 2 - digitParity q (a + i) := by
    have h := hw (2 * i + 1) (by omega)
    rw [← Nat.add_assoc, ← Nat.mul_add, word_odd, valAt, Function.iterate_succ_apply'] at h
    exact h
  have ha := three_mul_add_one_split y
  have hb := three_mul_add_one_split (T y)
  rw [h0] at ha
  rw [h1] at hb
  have ht : T^[2 * (i + 1)] x = T (T y) := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  have hd := digitParity_lt_two q (a + i)
  change 8 * ((T^[2 * (i + 1)] x + 6 : ℕ) : ℤ) = 9 * ((y + 6 : ℕ) : ℤ) - _
  rw [ht]
  rcases (show digitParity q (a + i) = 0 ∨ digitParity q (a + i) = 1 by omega) with e | e <;>
    norm_num [digitSign, e] at ha hb ⊢ <;> omega

theorem sum_dvd {z : ℕ → ℕ} {a q L j k h : ℕ} (hz : Steps z a q L)
    (hl : j + k + h ≤ L)
    (hn : ∀ i < k, digitSign q (a + (j + i + h)) = -digitSign q (a + (j + i))) :
    8 ^ k ∣ z j + z (j + h) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hv := ih (j := j + 1) (by omega) (fun i hi => by
      simpa only [show j + 1 + i = j + (i + 1) by omega] using hn (i + 1) (by omega))
    have e := hn 0 (by omega)
    simp only [Nat.add_zero] at e
    have hu := hz j (by omega)
    have hw := hz (j + h) (by omega)
    rw [e] at hw
    have he : 9 * (z j + z (j + h)) = 8 * (z (j + 1) + z (j + 1 + h)) := by
      rw [show j + 1 + h = j + h + 1 by omega]
      omega
    have hc : Nat.Coprime (8 ^ (k + 1)) 9 := (show Nat.Coprime 8 9 by decide).pow_left _
    apply hc.dvd_of_dvd_mul_left
    rw [he, pow_succ']
    exact Nat.mul_dvd_mul_left 8 hv

private theorem log_step : Real.logb 2 (9 / 8) ≤ (17 : ℝ) / 100 := by
  have hreal : (9 : ℝ)^100 < 2^317 := by
    exact_mod_cast (show (9 : ℕ)^100 < 2^317 by decide +kernel)
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  rw [Real.logb_div (by norm_num) (by norm_num), show (8 : ℝ) = 2^3 by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num at *
  linarith

theorem growth {z : ℕ → ℕ} {a q L : ℕ} (hz : Steps z a q L) {i : ℕ} (hi : i ≤ L) :
    (z i : ℝ) + 1 ≤ (9 / 8 : ℝ)^i * (z 0 + 1 : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := hz i (by omega)
    have he : 8 * (z (i + 1) + 1) ≤ 9 * (z i + 1) := by
      rcases digitSign_eq_one_or_neg_one q (a + i) with h | h <;> omega
    have he' : 8 * ((z (i + 1) : ℝ) + 1) ≤ 9 * ((z i : ℝ) + 1) := by exact_mod_cast he
    rw [pow_succ', mul_assoc]
    linarith [ih (by omega)]

theorem window {z : ℕ → ℕ} {a q L K m : ℕ} (hz : Steps z a q L)
    (hp : ∀ i, 0 < z i) (hq : 2 ≤ q) (hk : K ≤ q ^ (m + 1)) (hl : 2 * K ≤ L) :
    283 * (K : ℝ) - 317 * (q ^ m : ℕ) ≤ 100 * Real.logb 2 (2 * (z 0 + 1 : ℝ)) := by
  have hb := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show 1 ≤ 2 * (z 0 + 1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (z 0)])
  by_cases hh : K < q ^ m
  · linarith [show (K : ℝ) < (q ^ m : ℕ) by exact_mod_cast hh, Nat.cast_nonneg (α := ℝ) K]
  obtain ⟨j, hj, hn⟩ := segment hq a hk
  have hd := sum_dvd hz (by omega : j + (K - q ^ m) + q ^ m ≤ L) hn
  have hv := Nat.le_of_dvd (Nat.add_pos_left (hp _) _) hd
  have hu : (8 : ℝ) ^ (K - q ^ m) ≤ (z j : ℝ) + z (j + q ^ m) := by exact_mod_cast hv
  have hpow : (8 : ℝ) ^ (K - q ^ m) ≤
      (9 / 8 : ℝ)^(K + q ^ m) * (2 * (z 0 + 1 : ℝ)) := by
    apply hu.trans
    have aux (i : ℕ) (hi : i ≤ K + q ^ m) :
        (z i : ℝ) ≤ (9 / 8 : ℝ)^(K + q ^ m) * (z 0 + 1 : ℝ) := by
      refine (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
        ((growth hz (show i ≤ L by omega)).trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    linarith [aux j (by omega), aux (j + q ^ m) (by omega)]
  have hg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    show (8 : ℝ) = 2^3 by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hg
  have hl' := mul_le_mul_of_nonneg_left log_step (Nat.cast_nonneg (α := ℝ) (K + q^m))
  rw [Nat.cast_sub (by omega : q ^ m ≤ K), Nat.cast_add] at hg
  rw [Nat.cast_add] at hl'
  norm_num only [Nat.cast_ofNat] at hg
  linarith

theorem paired {z : ℕ → ℕ} {a q L K : ℕ} (hz : Steps z a q L)
    (hp : ∀ i, 0 < z i) (hq : 2 ≤ q) (hl : 2 * K ≤ L) :
    4 * (K : ℝ) ≤ (353200 / 70467 : ℝ) * Real.logb 2 (2 * (z 0 + 1 : ℝ)) := by
  have hb : 2 ≤ Real.logb 2 (2 * (z 0 + 1 : ℝ)) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (2 : ℝ)^2 ≤ 2 * (z 0 + 1 : ℝ) by
        linarith [show (1 : ℝ) ≤ z 0 by exact_mod_cast hp 0])
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    simpa using h
  by_cases hk : 0 < K
  · let m := Nat.log q K
    have hx : q ^ m ≤ K := Nat.pow_log_le_self q hk.ne'
    have hy : K ≤ q ^ (m + 1) := (Nat.lt_pow_succ_log_self hq K).le
    have hi := window hz hp hq hy hl
    have hh : 249 * (q ^ m : ℕ) ≤ 200 * Real.logb 2 (2 * (z 0 + 1 : ℝ)) := by
      cases hm : m with
      | zero => norm_num; linarith
      | succ l =>
        have ht : 2 * q ^ l ≤ q ^ (l + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hq
        rw [hm] at hx
        have hv := window (m := l) (K := q ^ (l + 1)) hz hp hq le_rfl
          (by omega)
        have hu : 2 * ((q ^ l : ℕ) : ℝ) ≤ (q ^ (l + 1) : ℕ) := by exact_mod_cast ht
        linarith
    linarith
  · rw [show K = 0 by omega, Nat.cast_zero]
    linarith

theorem all_offsets {x b N q : ℕ} (hq : 2 ≤ q)
    (hw : ∀ j < N, valAt x j = word q (b + j)) :
    (N : ℝ) ≤ (353200 / 70467 : ℝ) * Real.logb 2 (6 * (x : ℝ) + 16) + 4 := by
  obtain ⟨y, a, L, hy, hn, h⟩ :
      ∃ y a L : ℕ, y ≤ 3 * x + 1 ∧ N ≤ 2 * L + 2 ∧
      ∀ i < 2 * L, valAt y i = word q (2 * a + i) := by
    by_cases hb : b % 2 = 0
    · refine ⟨x, b / 2, N / 2, by omega, by omega, fun i hi => ?_⟩
      rw [hw i (by omega), show b + i = 2 * (b / 2) + i by omega]
    · have ht : T x ≤ 3 * x + 1 := by
        rw [three_mul_add_one_split x]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      refine ⟨T x, (b + 1) / 2, (N - 1) / 2, ht, by omega, fun i hi => ?_⟩
      rw [← valAt_succ, hw (i + 1) (by omega), show b + (i + 1) = 2 * ((b + 1) / 2) + i by omega]
  have hv := paired (aligned h) (fun i => by omega) hq
    (show 2 * (L / 2) ≤ L by omega)
  simp only [Nat.mul_zero, Function.iterate_zero_apply, Nat.cast_add, Nat.cast_ofNat] at hv
  have hu : 2 * ((y : ℝ) + 6 + 1) ≤ 6 * (x : ℝ) + 16 := by
    linarith [show (y : ℝ) ≤ 3 * (x : ℝ) + 1 by exact_mod_cast hy]
  have hg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hu
  have hl : (N : ℝ) ≤ 4 * ((L / 2 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (show N ≤ 4 * (L / 2) + 4 by omega)
  linarith

theorem complement_offsets {x b N q : ℕ} (hq : 2 ≤ q)
    (hw : ∀ j < N, valAt x j = 3 - word q (b + j)) :
    (N : ℝ) ≤ (353200 / 70467 : ℝ) * Real.logb 2 (6 * (x : ℝ) + 16) + 4 := by
  let m := Nat.log q (b + N) + 1
  have hm : b + N < q ^ m := Nat.lt_pow_succ_log_self hq _
  apply all_offsets (b := 2 * q ^ m + b) hq
  intro j hj
  let i := (b + j) / 2
  have hi : i < (q - 1) * q ^ m := by
    have ht := Nat.le_mul_of_pos_left (q ^ m) (show 0 < q - 1 by omega)
    dsimp [i]
    omega
  have hs := digitSign_add_superblock_neg hq hi
  have hp : digitParity q (q ^ m + i) + digitParity q i = 1 := by
    have hu := digitParity_lt_two q (q ^ m + i)
    have hv := digitParity_lt_two q i
    unfold digitSign at hs
    split_ifs at hs <;> omega
  rw [hw j hj]
  have hd : b + j = 2 * i ∨ b + j = 2 * i + 1 := by dsimp [i]; omega
  rcases hd with h | h
  · rw [show 2 * q ^ m + b + j = 2 * (q ^ m + i) by omega, h, word_even, word_even]
    omega
  · rw [show 2 * q ^ m + b + j = 2 * (q ^ m + i) + 1 by omega, h, word_odd, word_odd]
    omega

theorem result : Claim := by
  intro x q b N hq h
  exact h.elim (all_offsets hq) (complement_offsets hq)

#print axioms result

theorem binary_word (n : ℕ) : word 2 n = thueMorse n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, word_even, thueMorse, digitParity, digitParity]
    simp [show digitSum 2 (2 * k) = digitSum 2 k by
      simpa using digitSum_mul_add (q := 2) le_rfl k 0 (by decide)]
  · rw [hk, word_odd, thueMorse, digitParity, digitParity,
      digitSum_mul_add le_rfl k 1 (by decide)]
    omega

theorem binary_result : BinaryClaim := by
  intro x b N hw
  have h := all_offsets (x := x) (b := b) (N := N) (q := 2) le_rfl
    (fun j hj => by rw [binary_word]; exact hw j hj)
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by have hx : (0 : ℝ) ≤ x := by positivity
        linarith : (1 : ℝ) ≤ 6 * (x : ℝ) + 16)
  linarith

#print axioms binary_result

end Collatz
