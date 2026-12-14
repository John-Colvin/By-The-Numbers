/-
Fix any α between 0 and ½. Among W-bit odd numbers not divisible by 3, the fraction reachable from a binary palindrome in at most αW odd Collatz steps falls exponentially as W grows.

The starting palindrome can be arbitrarily long.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros. Only the starting number must be a palindrome.
Zero steps are allowed.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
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

def BinaryPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

namespace PalindromeReach
open Finset Filter
open scoped Topology

/-- The W-bit odd positive integers not divisible by three. -/
noncomputable def targets (W : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2 ^ (W - 1)) (2 ^ W)).filter (fun y => Odd y ∧ ¬ 3 ∣ y)

/-- Count each target once, regardless of the number of starts or arrival times. -/
noncomputable def reached (W R : ℕ) : Finset ℕ := by
  classical
  exact (targets W).filter fun y =>
    ∃ n : ℕ, 0 < n ∧ BinaryPalindrome n ∧ ∃ r ≤ R, T^[r] n = y

noncomputable def fraction (W R : ℕ) : ℝ :=
  ((reached W R).card : ℝ) / (targets W).card

def ExponentialSparsity : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℕ in atTop,
      fraction W ⌊α * W⌋₊ ≤ Real.exp (-(c * W))

/-- The fraction tends to zero even for W/2 − 2√(W log W) steps,
where log is the natural logarithm. -/
def VanishingNearHalf : Prop :=
  Tendsto (fun W : ℕ => fraction W
    ⌊(W : ℝ) / 2 - 2 * Real.sqrt ((W : ℝ) * Real.log W)⌋₊) atTop (𝓝 0)

end PalindromeReach
end Collatz

/-! ## Proofs -/

namespace Collatz
set_option autoImplicit false

theorem oddPart_eq_ordCompl (n : ℕ) : oddPart n = ordCompl[2] n := by
  rw [oddPart, Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [oddPart_eq_ordCompl, Nat.odd_iff]
  have h2 := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

theorem T_odd {n : ℕ} (_hn : Odd n) : Odd (T n) := by
  unfold T
  exact oddPart_odd (by omega)

theorem one_le_nu {n : ℕ} (hn : n % 2 = 1) : 1 ≤ padicValNat 2 (3 * n + 1) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  omega

theorem two_pow_padicValNat_mul_oddPart (n : ℕ) :
    2 ^ padicValNat 2 n * oddPart n = n := by
  rw [oddPart_eq_ordCompl, Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact Nat.ordProj_mul_ordCompl_eq_self n 2

theorem T_iterate_odd {n : ℕ} (h : Odd n) (r : ℕ) : Odd (T^[r] n) := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_odd ih

namespace PalindromeReach
open Finset Real Filter
open scoped Topology
variable {n m r R W L y : ℕ}

def valStep (n : ℕ) := padicValNat 2 (3*n+1)
def valSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, r+1 => valStep n + valSum (T n) r

theorem valSum_succ' (n r : ℕ) : valSum n (r+1) = valStep n + valSum (T n) r := rfl
theorem three_mul_add_one_split (n : ℕ) : 3*n+1 = 2^valStep n * T n :=
  (two_pow_padicValNat_mul_oddPart _).symm

/-- The shortcut map of R. Terras, “A stopping time problem on the positive
integers” (1976), p. 241, https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf. -/
def S (n : ℕ) := if n % 2 = 0 then n/2 else (3*n+1)/2

theorem S_odd {n : ℕ} (h : n%2 = 1) : S n = (3*n+1)/2 := by simp [S,h]

private theorem two_mul_S_of_odd {n : ℕ} (h : n % 2 = 1) : 2 * S n = 3 * n + 1 := by
  rw [S_odd h]; omega

private theorem two_mul_S_of_even {n : ℕ} (h : n % 2 = 0) : 2 * S n = n := by
  unfold S; rw [ite_eq_left h]; omega

/-- Terras, Theorem 1.2, pp. 242–243. The first `k` parities of the `S`-orbit determine the value modulo
`2^k`. -/
theorem parity_prefix_congr (k : ℕ) : ∀ x y : ℕ,
    (∀ i, i < k → S^[i] x % 2 = S^[i] y % 2) → x % 2 ^ k = y % 2 ^ k := by
  induction k with
  | zero => intro x y _; simp only [pow_zero]; omega
  | succ k ih =>
    intro x y h
    have h0 : x % 2 = y % 2 := by
      have h0' := h 0 (by omega)
      simpa using h0'
    have hstep : S x % 2 ^ k = S y % 2 ^ k := by
      refine ih (S x) (S y) ?_
      intro i hi
      have hi' := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at hi'
    have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx2 with hx | hx
    · have hy : y % 2 = 0 := by omega
      have ex : 2 * (x / 2) = x := by omega
      have ey : 2 * (y / 2) = y := by omega
      have hSx := two_mul_S_of_even hx
      have hSy := two_mul_S_of_even hy
      calc x % 2 ^ (k + 1)
          = (2 * S x) % (2 * 2 ^ k) := by rw [hSx, hpow]
        _ = 2 * (S x % 2 ^ k) := Nat.mul_mod_mul_left 2 _ _
        _ = 2 * (S y % 2 ^ k) := by rw [hstep]
        _ = (2 * S y) % (2 * 2 ^ k) := (Nat.mul_mod_mul_left 2 _ _).symm
        _ = y % 2 ^ (k + 1) := by rw [hSy, hpow]
    · have hy : y % 2 = 1 := by omega
      have hSx := two_mul_S_of_odd hx
      have hSy := two_mul_S_of_odd hy
      have hmod : (3 * x + 1) % 2 ^ (k + 1) = (3 * y + 1) % 2 ^ (k + 1) := by
        calc (3 * x + 1) % 2 ^ (k + 1)
            = (2 * S x) % (2 * 2 ^ k) := by rw [hSx, hpow]
          _ = 2 * (S x % 2 ^ k) := Nat.mul_mod_mul_left 2 _ _
          _ = 2 * (S y % 2 ^ k) := by rw [hstep]
          _ = (2 * S y) % (2 * 2 ^ k) := (Nat.mul_mod_mul_left 2 _ _).symm
          _ = (3 * y + 1) % 2 ^ (k + 1) := by rw [hSy, hpow]
      have hme : Nat.ModEq (2 ^ (k + 1)) (3 * x + 1) (3 * y + 1) := hmod
      have hme2 : Nat.ModEq (2 ^ (k + 1)) (3 * x) (3 * y) :=
        Nat.ModEq.add_right_cancel' 1 hme
      have hco : Nat.gcd (2 ^ (k + 1)) 3 = 1 :=
        Nat.Coprime.pow_left (k + 1) (show Nat.Coprime 2 3 by decide)
      exact Nat.ModEq.cancel_left_of_coprime hco hme2

def odds (n t : ℕ) := (range t).filter fun i => S^[i] n % 2 = 1


theorem odds_succ (n t : ℕ) :
    (odds n (t+1)).card = (odds n t).card + S^[t] n % 2 := by
  unfold odds
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
    omega
  · omega

theorem odds_first (n t : ℕ) :
    (odds n (t+1)).card = n % 2 + (odds (S n) t).card := by
  induction t with
  | zero => rw [odds_succ]; simp [odds]
  | succ t ih =>
    rw [odds_succ,ih,Function.iterate_succ_apply,odds_succ,Nat.add_assoc]

theorem odds_halves (a b x : ℕ) :
    (odds (2^a*x) (a+b)).card = (odds x b).card := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, odds_first, pow_succ', mul_assoc, Nat.mul_mod_right,
        Nat.zero_add, show S (2 * (2^a*x)) = 2^a*x by simp [S], ih]

/-- Each odd step consumes one odd branch and then only halving branches. -/
theorem odd_budget (h : Odd n) (r : ℕ) : (odds n (valSum n r)).card = r := by
  induction r generalizing n with
  | zero => simp [valSum, odds]
  | succ r ih =>
    have ho := Nat.odd_iff.mp h
    obtain ⟨a,ha⟩ : ∃ a, valStep n = a + 1 := ⟨valStep n - 1, by
      unfold valStep; have := one_le_nu ho; omega⟩
    have hs : S n = 2^a*T n := by
      rw [S_odd ho, three_mul_add_one_split, ha, pow_succ', mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [valSum_succ', ha, Nat.succ_add, odds_first, ho, hs, odds_halves, ih (T_odd h)]
    omega

/-- The `i`-th binary digit of `n`; zero above the canonical top digit. -/
def bit (n i : ℕ) : ℕ := n / 2 ^ i % 2

theorem bit_zero (n : ℕ) : bit n 0 = n % 2 := by simp [bit]

theorem bit_succ (n i : ℕ) : bit n (i + 1) = bit (n / 2) i := by
  simp only [bit, pow_succ, Nat.div_div_eq_div_mul, mul_comm]

theorem bit_eq_one_of_pow_le {n i : ℕ} (h1 : 2 ^ i ≤ n) (h2 : n < 2 ^ (i + 1)) :
    bit n i = 1 := by
  have : n / 2 ^ i = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · rw [pow_succ] at h2; omega
  simp [bit, this]

theorem getElem_digits_two (x t : ℕ) (h : t < (Nat.digits 2 x).length) :
    (Nat.digits 2 x)[t] = bit x t := by
  induction t generalizing x with
  | zero =>
    have hx : x ≠ 0 := by
      rintro rfl; simp at h
    have hd := Nat.digits_def' (b := 2) (by norm_num) (Nat.pos_of_ne_zero hx)
    simp [hd, bit]
  | succ t ih =>
    have hx : x ≠ 0 := by
      rintro rfl; simp at h
    have hd := Nat.digits_def' (b := 2) (by norm_num) (Nat.pos_of_ne_zero hx)
    have h' : t < (Nat.digits 2 (x / 2)).length := by
      rw [hd] at h; simpa using h
    simp only [hd, List.getElem_cons_succ]
    rw [ih _ h', bit_succ]

theorem bit_reflect_of_binaryPalindrome {x t : ℕ} (hp : BinaryPalindrome x)
    (ht : t < (Nat.digits 2 x).length) :
    bit x t = bit x ((Nat.digits 2 x).length - 1 - t) := by
  have h2 : (Nat.digits 2 x).length - 1 - t < (Nat.digits 2 x).length := by omega
  rw [← getElem_digits_two x t ht, ← getElem_digits_two x _ h2]
  have h3 := List.getElem_reverse (l := Nat.digits 2 x) (i := t) (by simpa using ht)
  have h4 : (Nat.digits 2 x).reverse[t]'(by simpa using ht) = (Nat.digits 2 x)[t] := by
    simp only [BinaryPalindrome] at hp
    simp [hp]
  rw [← h4, h3]

theorem pow_length_le {x : ℕ} (hx : x ≠ 0) :
    2 ^ ((Nat.digits 2 x).length - 1) ≤ x ∧ x < 2 ^ (Nat.digits 2 x).length := by
  refine ⟨?_, Nat.lt_base_pow_length_digits (by norm_num)⟩
  have h := Nat.base_pow_length_digits_le 2 x (by norm_num) hx
  have hpos : 0 < (Nat.digits 2 x).length := by
    rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have : 2 ^ (Nat.digits 2 x).length = 2 * 2 ^ ((Nat.digits 2 x).length - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem odd_of_binaryPalindrome {x : ℕ} (hx : 0 < x) (hp : BinaryPalindrome x) : Odd x := by
  have hne : x ≠ 0 := by omega
  have hlen : 0 < (Nat.digits 2 x).length := by
    rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have h0 := bit_reflect_of_binaryPalindrome hp (t := 0) hlen
  have hpl := pow_length_le hne
  have htop : bit x ((Nat.digits 2 x).length - 1) = 1 := by
    apply bit_eq_one_of_pow_le hpl.1
    have : (Nat.digits 2 x).length - 1 + 1 = (Nat.digits 2 x).length := by omega
    rw [this]; exact hpl.2
  rw [Nat.odd_iff]
  have : (Nat.digits 2 x).length - 1 - 0 = (Nat.digits 2 x).length - 1 := by omega
  rw [this, htop, bit_zero] at h0
  omega

theorem reflect (hp : BinaryPalindrome n) {i : ℕ} (hi : i < n.size) :
    bit n i = bit n (n.size - 1 - i) := by
  have he : (Nat.digits 2 n).length = n.size := by
    apply le_antisymm
    · exact (Nat.digits_length_le_iff (by decide : 1 < 2) n).mpr (Nat.lt_size_self _)
    · exact Nat.size_le.mpr ((Nat.digits_length_le_iff (by decide : 1 < 2) n).mp le_rfl)
  rw [← he] at hi ⊢
  exact bit_reflect_of_binaryPalindrome hp hi

theorem bit_symm (hp : BinaryPalindrome n) {i : ℕ} (hi : i < n.size) :
    n.testBit i = n.testBit (n.size - 1 - i) := by
  have h := reflect hp hi
  simp only [bit] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq,h]

theorem split_bit (n t : ℕ) :
    n / 2 ^ t = 2 * (n / 2 ^ (t + 1)) + (n.testBit t).toNat := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ t) with h|h <;> simp [h] <;> omega

def top (n t : ℕ) := n / 2 ^ (n.size - t)

theorem top_succ {t : ℕ} (hp : BinaryPalindrome n) (ht : t < n.size) :
    top n (t+1) = 2 * top n t + (n.testBit t).toNat := by
  unfold top
  rw [split_bit n (n.size - (t + 1)),
    show n.size - (t + 1) + 1 = n.size - t by omega, bit_symm hp ht,
    show n.size - (t + 1) = n.size - 1 - t by omega]

def hlog (r : ℕ) : ℕ := Nat.log 2 (3 ^ r)
theorem two_pow_hlog_le (r : ℕ) : 2 ^ hlog r ≤ 3 ^ r :=
  Nat.pow_log_le_self 2 (by positivity)

theorem three_pow_lt (r : ℕ) : 3 ^ r < 2 ^ (hlog r + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- Count estimate for depth at most R and target less than 2^W. -/
def CountBound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ W L R : ℕ, 1 ≤ L → L ≤ W → 2 * R < L → R + 1 ≤ 2 ^ L →
    C W R ≤ (R + 1) * (2 ^ L + 2 ^ ((W + L + 1) / 2 + 1)) +
      (R + 1) * (W + 3) * (∑ i ∈ Finset.range (R + 1), Nat.choose L i) *
        (R + 4) * 2 ^ (W - L)

/-- The fair-binomial case of Hoeffding’s inequality, proved here by
exponential tilting. See W. Hoeffding, “Probability Inequalities for Sums
of Bounded Random Variables” (1963), https://doi.org/10.1080/01621459.1963.10500830. -/
theorem binomial_tail {L R : ℕ} (h : 2 * R < L) :
    ((∑ i ∈ Finset.range (R + 1), Nat.choose L i : ℕ) : ℝ) ≤
      2 ^ L * exp (- ((L : ℝ) - 2 * R) ^ 2 / (2 * L)) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hR : 2 * (R : ℝ) < L := by exact_mod_cast h
  let t := ((L : ℝ) - 2 * R) / L
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  push_cast
  apply le_of_mul_le_mul_left _ (exp_pos (t * (L - 2 * (R : ℝ))))
  calc
    _ ≤ ∑ i ∈ Finset.range (L + 1),
        exp (t * (L - 2 * (i : ℝ))) * (Nat.choose L i : ℝ) := by
      rw [Finset.mul_sum]
      refine le_trans (b := ∑ i ∈ Finset.range (R + 1),
        exp (t * (L - 2 * (i : ℝ))) * (Nat.choose L i : ℝ)) ?_
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ => by positivity))
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : (i : ℝ) ≤ R := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
    _ = (exp (-t) + exp t) ^ L := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add,
        Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      congr 2
      ring
    _ ≤ (2 * exp (t ^ 2 / 2)) ^ L := by
      apply pow_le_pow_left₀ (by positivity)
      have hh := Real.cosh_le_exp_half_sq t
      rw [Real.cosh_eq] at hh
      linarith
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, mul_left_comm (exp _), ← exp_add]
      congr 2
      dsimp [t]
      field_simp
      ring

private theorem pow_shrink {k W : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hk : (k : ℝ) + 10 * t ≤ W) :
    (2 : ℝ) ^ k ≤ 2 ^ W * exp (-5 * t) := by
  have hlog : (1 : ℝ) / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have he (n : ℕ) : (2 : ℝ) ^ n = exp (n * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [he, he, ← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (W : ℝ) - k by linarith)]

/-- Simultaneous estimate for logarithmic and linear choices of t. -/
theorem CountBound.uniform {C : ℕ → ℕ → ℕ} (hC : CountBound C)
    {W R : ℕ} {t : ℝ} (ht : 1 ≤ t) (hlog : log W ≤ t) (hsmall : 5000 * t ≤ W)
    (hR : 2 * (R : ℝ) ≤ W - 4 * √((W : ℝ) * t)) :
    (C W R : ℝ) / 2 ^ W ≤ exp (-t) := by
  have hw : 100 ≤ (W : ℝ) := by linarith
  have ht0 : 0 < t := by linarith
  let s := √((W : ℝ) * t)
  have hs : s ^ 2 = W * t := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 50 * t ≤ s := by nlinarith [mul_le_mul_of_nonneg_right hsmall ht0.le]
  let L := W - ⌈24 * t⌉₊
  have hk := Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * t)
  have hc : ⌈24 * t⌉₊ ≤ W := by
    exact_mod_cast (show (⌈24 * t⌉₊ : ℝ) ≤ W by linarith)
  have hL : (L : ℝ) = W - (⌈24 * t⌉₊ : ℝ) := Nat.cast_sub hc
  have hgap : 7 / 2 * s ≤ L - 2 * (R : ℝ) := by
    change 2 * (R : ℝ) ≤ W - 4 * s at hR
    linarith
  have hRL : 2 * R < L := by
    exact_mod_cast (show 2 * (R : ℝ) < L by linarith)
  have hLW : L ≤ W := Nat.sub_le _ _
  have hlw : (L : ℝ) ≤ W := by exact_mod_cast hLW
  have hcost := hC W L R (by omega) hLW hRL
    (le_trans (by omega : R + 1 ≤ L) (Nat.lt_two_pow_self (n := L)).le)
  have he : - ((L : ℝ) - 2 * R) ^ 2 / (2 * L) ≤ -5 * t := by
    have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    apply (div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mpr
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 7 / 2 * s)
      (by linarith : 0 ≤ (L : ℝ) - 2 * R) |>.mpr hgap,
      mul_le_mul_of_nonneg_right hlw ht0.le]
  have hb := (binomial_tail hRL).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity))
  have h1 := pow_shrink (W := W) (k := L) ht (by linarith [Nat.le_ceil (24 * t)])
  have h2 := pow_shrink (W := W) (k := (W + L + 1) / 2 + 1) ht (by
    have ha : 2 * (((W + L + 1) / 2 + 1 : ℕ) : ℝ) ≤ W + (L : ℝ) + 3 := by
      exact_mod_cast (show 2 * ((W + L + 1) / 2 + 1) ≤ W + L + 3 by omega)
    linarith [Nat.le_ceil (24 * t)])
  have hr : (R : ℝ) ≤ W := by exact_mod_cast (show R ≤ W by omega)
  have hr1 : (R : ℝ) + 1 ≤ 2 * W := by linarith
  have hr4 : (R : ℝ) + 4 ≤ 2 * W := by linarith
  have hw3 : (W : ℝ) + 3 ≤ 2 * W := by linarith
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ W)).mpr
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hcost
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  refine hcast.trans ?_
  calc
    _ ≤ 2 * (W : ℝ) * (2 ^ W * exp (-5*t) + 2 ^ W * exp (-5*t)) +
        (2 * W) * (2 * W) * (2 ^ L * exp (-5*t)) * (2 * W) * 2 ^ (W - L) := by
      gcongr
    _ = (4 * W + 8 * (W : ℝ)^3) * exp (-5*t) * 2 ^ W := by
      have hh : (2 : ℝ)^L * 2^(W-L) = 2^W := by rw [← pow_add, Nat.add_sub_of_le hLW]
      linear_combination 8 * (W : ℝ)^3 * exp (-5*t) * hh
    _ ≤ exp (4*t) * exp (-5*t) * 2 ^ W := by
      have hwexp : (W : ℝ) ^ 4 ≤ exp (4*t) := by
        have hwe : (W : ℝ) ≤ exp t := (Real.log_le_iff_le_exp (by linarith)).mp hlog
        simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Nat.cast_nonneg W) hwe 4
      have hw2 : (1 : ℝ) ≤ (W : ℝ)^2 := by nlinarith
      have hpoly : 4 * W + 8 * (W : ℝ)^3 ≤ exp (4*t) := by
        apply le_trans _ hwexp
        nlinarith [mul_le_mul_of_nonneg_left hw2 (Nat.cast_nonneg W),
          mul_le_mul_of_nonneg_right hw (pow_nonneg (Nat.cast_nonneg (α := ℝ) W) 3)]
      gcongr
    _ = _ := by rw [← exp_add, show 4*t + -5*t = -t by ring]

private theorem log_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ W : ℕ in atTop, 1 ≤ log W ∧ log W ≤ c * W := by
  have h0 : Tendsto (fun W : ℕ => log W / (W : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1), h0.eventually (gt_mem_nhds hc),
      eventually_ge_atTop 1] with W hw hdiv hw1
  have hw0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  exact ⟨hw, (div_le_iff₀ hw0).mp (le_of_lt hdiv)⟩

/-- The moving depth cutoff gives the explicit eventual upper bound 1/W. -/
theorem CountBound.moving_le {C : ℕ → ℕ → ℕ} (hC : CountBound C) :
    ∀ᶠ W : ℕ in atTop,
      (C W ⌊(W : ℝ) / 2 - 2 * √((W : ℝ) * log W)⌋₊ : ℝ) / 2 ^ W ≤ 1 / W := by
  filter_upwards [log_eventually (show (0 : ℝ) < 1 / 5000 by norm_num)] with W hw
  obtain ⟨ht, hc⟩ := hw
  have hw0 : 0 < (W : ℝ) := by linarith
  have hs : 0 ≤ (W : ℝ) / 2 - 2 * √((W : ℝ) * log W) := by
    have hl : 0 ≤ log W := by linarith
    nlinarith [Real.sq_sqrt (show 0 ≤ (W : ℝ) * log W by positivity),
      mul_le_mul_of_nonneg_left hc hw0.le]
  refine (hC.uniform ht le_rfl (by linarith) (by linarith [Nat.floor_le hs])).trans_eq ?_
  rw [exp_neg, exp_log hw0, one_div]

/-- Relative coverage vanishes at the moving depth cutoff. -/
theorem CountBound.moving {C : ℕ → ℕ → ℕ} (hC : CountBound C) :
    Tendsto (fun W : ℕ =>
      (C W ⌊(W : ℝ) / 2 - 2 * √((W : ℝ) * log W)⌋₊ : ℝ) / 2 ^ W)
        atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_natCast_atTop_atTop.const_div_atTop 1)
    (Eventually.of_forall fun _ => by positivity) hC.moving_le

/-- Every fixed slope below one half has exponentially small coverage.
Negative slopes are interpreted by the natural floor as depth zero. -/
theorem CountBound.linear {C : ℕ → ℕ → ℕ} (hC : CountBound C)
    {α : ℝ} (ha : α < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℕ in atTop,
      (C W ⌊α * W⌋₊ : ℝ) / 2 ^ W ≤ exp (-(c * W)) := by
  let a := max 0 α
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 / 2 := max_lt (by norm_num) ha
  let c := min (1 / 5000) ((1 - 2 * a)^2 / 16)
  have hgap : 0 < 1 - 2 * a := by linarith
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [log_eventually hc] with W hw
  have hsmall := mul_le_mul_of_nonneg_right (show c ≤ 1 / 5000 from min_le_left _ _)
    (Nat.cast_nonneg (α := ℝ) W)
  refine hC.uniform (hw.1.trans hw.2) hw.2 (by linarith) ?_
  have hfloor : (⌊α * W⌋₊ : ℝ) ≤ a * W := by
    refine le_trans (b := (⌊a * W⌋₊ : ℝ)) ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.floor_mono
      (mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) α) (Nat.cast_nonneg W))
  have hroot : √((W : ℝ) * (c * W)) ≤ (1 - 2 * a) * W / 4 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hc2 : c ≤ (1 - 2 * a)^2 / 16 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hc2 (sq_nonneg (W : ℝ))]
  linarith

private theorem normalize {W D A : ℕ} (hd : 2 ^ W ≤ 8 * D) :
    (A : ℝ) / D ≤ 8 * (A / (2 : ℝ) ^ W) := by
  have hh : (2 : ℝ)^W ≤ 8 * D := by exact_mod_cast hd
  have hp : 0 < (D : ℝ) := by linarith [show (0 : ℝ) < 2 ^ W by positivity]
  rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) A)]

theorem CountBound.moving_relative {C : ℕ → ℕ → ℕ} (hC : CountBound C)
    {D : ℕ → ℕ} (hD : ∀ᶠ W : ℕ in atTop, 2 ^ W ≤ 8 * D W) :
    Tendsto (fun W : ℕ =>
      (C W ⌊(W : ℝ) / 2 - 2 * √((W : ℝ) * log W)⌋₊ : ℝ) / D W)
        atTop (𝓝 0) := by
  have hh := hC.moving.const_mul 8
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => by positivity)
  filter_upwards [hD] with W hw using normalize hw

theorem CountBound.linear_relative {C : ℕ → ℕ → ℕ} (hC : CountBound C)
    {D : ℕ → ℕ} (hD : ∀ᶠ W : ℕ in atTop, 2 ^ W ≤ 8 * D W)
    {α : ℝ} (ha : α < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℕ in atTop,
      (C W ⌊α * W⌋₊ : ℝ) / D W ≤ exp (-(c * W)) := by
  obtain ⟨c, hc, h⟩ := hC.linear ha
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hD, h, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 * log 8 / c))] with W hd hw he
  refine (normalize hd).trans ((mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 8)).trans ?_)
  rw [← exp_log (by norm_num : (0 : ℝ) < 8), ← exp_add, exp_le_exp]
  linarith [(div_le_iff₀ hc).mp he]

/-- Relative error after clearing the dyadic denominator. -/
theorem corridor (r n D : ℕ) (h : ∀ i ≤ r, D < T^[i] n) :
    3 ^ r * n ≤ 2 ^ valSum n r * T^[r] n ∧
    2 ^ valSum n r * T^[r] n * D ≤ 3 ^ r * n * D + r * (2 ^ valSum n r * T^[r] n) := by
  induction r generalizing n with
  | zero => simp [valSum]
  | succ r ih =>
    have hn : D < n := h 0 (Nat.zero_le _)
    obtain ⟨hl,hu⟩ := ih (T n) (fun i hi => h (i + 1) (by omega))
    rw [Function.iterate_succ_apply,valSum_succ',pow_add 2,mul_assoc (2 ^ _)]
    have hb := Nat.mul_le_mul_left (2 ^ valStep n) hl
    rw [mul_left_comm _ (3 ^ r),← three_mul_add_one_split] at hb
    have he := Nat.mul_le_mul_left (2 ^ valStep n) hu
    rw [mul_add,← mul_assoc _ _ D, ← mul_assoc _ (3 ^ r * T n) D, mul_left_comm _ (3 ^ r),
      ← three_mul_add_one_split,mul_left_comm _ r] at he
    have hd := Nat.mul_le_mul_left (3 ^ r) (show D ≤ 3 * n + 1 by omega)
    rw [pow_succ]
    constructor
    · exact le_trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) hb
    · apply he.trans
      linarith only [hd.trans hb]

def shift (n r : ℕ) := n.size + hlog r - valSum n r

theorem scales (hn : 0 < n) (hy : T^[r] n < 2 ^ W)
    (h : ∀ i ≤ r, 2 ^ L < T^[i] n) (hr : r + 1 ≤ 2 ^ L) :
    valSum n r + shift n r = n.size + hlog r ∧ shift n r ≤ W := by
  obtain ⟨hl,hu⟩ := corridor r n (2 ^ L) h
  have hy0 := h r le_rfl
  have h0 : 2 ^ valSum n r ≤ 3 ^ r * n := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ L)
    have h1 := Nat.mul_le_mul_left (2 ^ valSum n r) hy0.le
    have h2 := Nat.mul_le_mul_left (2 ^ valSum n r * T^[r] n) hr
    rw [mul_add,mul_one,mul_comm _ r] at h2
    omega
  have he : valSum n r < n.size + (hlog r + 1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    rw [mul_comm] at h0
    exact h0.trans_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (three_pow_lt _))
  have hf : n.size - 1 + hlog r < valSum n r + W := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_add]
    have hb := Nat.mul_le_mul (Nat.lt_size.mp (show n.size - 1 < n.size from
      Nat.sub_lt (Nat.size_pos.mpr hn) (by decide))) (two_pow_hlog_le r)
    rw [mul_comm n] at hb
    exact (hb.trans hl).trans_lt (Nat.mul_lt_mul_of_pos_left hy (by positivity))
  unfold shift
  omega

/-- Terras's parity encoding fixes the low L bits. Reflection therefore
fixes the leading L bits even for sources of different widths. -/
theorem top_same (hp : BinaryPalindrome n) (hq : BinaryPalindrome m)
    (hn : L ≤ n.size) (hm : L ≤ m.size) (he : odds n L = odds m L) :
    top n L = top m L := by
  have low := parity_prefix_congr L n m (by
    intro i hi
    have h : i ∈ odds n L ↔ i ∈ odds m L := by rw [he]
    simp only [odds,mem_filter,mem_range,hi,true_and] at h
    omega)
  suffices ∀ t ≤ L, top n t = top m t from this L le_rfl
  intro t ht
  induction t with
  | zero => simp [top,Nat.div_eq_of_lt (Nat.lt_size_self _)]
  | succ t ih =>
    have h := congrArg (fun z : ℕ => z.testBit t) low
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show t < L by omega),Bool.true_and] at h
    rw [top_succ hp (by omega),top_succ hq (by omega),h,ih (by omega)]

theorem cluster (hn : 0 < n) (hw : L ≤ n.size) (hy : T^[r] n < 2 ^ W)
    (h : ∀ i ≤ r, 2 ^ L < T^[i] n) (hr : r + 1 ≤ 2 ^ L) :
    let a := 3 ^ r * top n L * 2 ^ shift n r
    a ≤ 2 ^ hlog r * T^[r] n * 2 ^ L ∧
    2 ^ hlog r * T^[r] n * 2 ^ L < a + (r + 2) * 2 ^ W * 2 ^ hlog r := by
  obtain ⟨e,hk⟩ := scales hn hy h hr
  obtain ⟨hl,hu⟩ := corridor r n (2 ^ L) h
  have el : 2 ^ valSum n r * 2 ^ shift n r = 2 ^ n.size * 2 ^ hlog r := by
    rw [← pow_add,e,pow_add]
  have ha : top n L * 2 ^ n.size ≤ n * 2 ^ L ∧
      n * 2 ^ L < (top n L + 1) * 2 ^ n.size := by
    rw [show 2 ^ n.size = 2 ^ (n.size - L) * 2 ^ L by rw [← pow_add,Nat.sub_add_cancel hw]]
    unfold top
    rw [← mul_assoc, ← mul_assoc (n / _ + 1)]
    exact ⟨Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _),
      Nat.mul_lt_mul_of_pos_right
        (by rw [mul_comm]; exact Nat.lt_mul_div_succ n (by positivity)) (by positivity)⟩
  dsimp only
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ valSum n r)
    calc
      _ = 3 ^ r * (top n L * 2 ^ n.size) * 2 ^ hlog r := by
        rw [← mul_assoc (3 ^ r),mul_assoc _ (2 ^ n.size),← el]
        ring
      _ ≤ 3 ^ r * (n * 2 ^ L) * 2 ^ hlog r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha.1)
      _ ≤ _ := by linarith only [Nat.mul_le_mul_right (2 ^ L * 2 ^ hlog r) hl]
  · have hk' : 3 ^ r * 2 ^ shift n r ≤ 2 * 2 ^ W * 2 ^ hlog r := by
      have hb := Nat.mul_le_mul (three_pow_lt r).le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      rw [pow_succ] at hb
      linarith only [hb]
    have hc : 2 ^ hlog r * T^[r] n * 2 ^ L <
        3 ^ r * (top n L + 1) * 2 ^ shift n r + r * 2 ^ W * 2 ^ hlog r := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ valSum n r)
      have eb : 2 ^ valSum n r * (3 ^ r * (top n L + 1) * 2 ^ shift n r) =
          3 ^ r * ((top n L + 1) * 2 ^ n.size) * 2 ^ hlog r := by
        rw [← mul_assoc (3 ^ r),mul_assoc _ (2 ^ n.size),← el]
        ring
      rw [mul_add,eb]
      linarith only [Nat.mul_le_mul_right (2 ^ hlog r) hu,
        Nat.mul_lt_mul_of_pos_left ha.2 (by positivity : 0 < 3 ^ r * 2 ^ hlog r),
        Nat.mul_le_mul_left (r * 2 ^ valSum n r * 2 ^ hlog r) hy.le]
    linarith only [hc,hk']

def good (W L r n : ℕ) : Prop :=
  0 < n ∧ BinaryPalindrome n ∧ W + L ≤ n.size ∧ T^[r] n < 2 ^ W ∧
  ∀ i ≤ r, 2 ^ L < T^[i] n

/-- At a fixed depth, encode the target by a scale, the first L shortcut
parities and a residue. The scale and parities put the target in an interval
shorter than the modulus, independently of the width of the source. -/
def tag (W L R r n : ℕ) :=
  (shift n r, odds n L, T^[r] n % ((R + 4) * 2 ^ (W - L)))

theorem same_tag (hW : L ≤ W) (hr : r ≤ R) (hd : R + 1 ≤ 2 ^ L)
    (hn : good W L r n) (hm : good W L r m) (he : tag W L R r n = tag W L R r m) :
    T^[r] n = T^[r] m := by
  suffices ∀ a b, good W L r a → good W L r b →
      tag W L R r a = tag W L R r b → T^[r] a ≤ T^[r] b → T^[r] b ≤ T^[r] a by
    rcases le_total (T^[r] n) (T^[r] m) with h | h
    · exact le_antisymm h (this n m hn hm he h)
    · exact le_antisymm (this m n hm hn he.symm h) h
  intro a b ha hb eq hab
  obtain ⟨pa,qa,wa,ya,ga⟩ := ha
  obtain ⟨pb,qb,wb,yb,gb⟩ := hb
  simp only [tag,Prod.mk.injEq] at eq
  have ht := top_same qa qb (by omega : L ≤ a.size) (by omega) eq.2.1
  have h1 := (cluster pa (by omega : L ≤ a.size) ya ga (by omega)).1
  have h2 := (cluster pb (by omega : L ≤ b.size) yb gb (by omega)).2
  rw [ht,eq.1] at h1
  have hu : T^[r] b < T^[r] a + (R + 4) * 2 ^ (W - L) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ hlog r * 2 ^ L)
    have he' : 2 ^ (W - L) * 2 ^ L = 2 ^ W := by rw [← pow_add, Nat.sub_add_cancel hW]
    have le := Nat.mul_le_mul_right (2 ^ W * 2 ^ hlog r) (show r + 2 ≤ R + 4 by omega)
    have id : 2 ^ hlog r * 2 ^ L * ((R + 4) * 2 ^ (W - L)) = (R + 4) * 2 ^ W * 2 ^ hlog r := by
      rw [← he']
      ring
    rw [mul_add,id]
    linarith only [h1,h2,le]
  have dv := (Nat.modEq_iff_dvd' hab).mp eq.2.2
  by_contra! h
  have := Nat.le_of_dvd (by omega) dv
  omega

def patterns (L R : ℕ) := (range (R + 1)).biUnion fun i => powersetCard i (range L)

theorem sizes_pattern (L R : ℕ) :
    (patterns L R).card ≤ ∑ i ∈ range (R + 1), Nat.choose L i := by
  unfold patterns
  apply card_biUnion_le.trans
  simp [card_powersetCard]

theorem tag_mem (hr : r ≤ R) (hd : R + 1 ≤ 2 ^ L) (hn : good W L r n) :
    tag W L R r n ∈ range (W + 3) ×ˢ patterns L R ×ˢ range ((R + 4) * 2 ^ (W - L)) := by
  obtain ⟨pn,qn,wn,yn,gn⟩ := hn
  have hs := (scales pn yn gn (by omega)).2
  have ht : n.size ≤ W + valSum n r := by
    apply Nat.size_le.mpr
    rw [pow_add, mul_comm]
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left n (by positivity : 0 < 3^r)).trans
      (corridor r n (2^L) gn).1) (Nat.mul_lt_mul_of_pos_left yn (by positivity))
  have hsub : odds n L ⊆ odds n (valSum n r) := by
    intro i hi
    simp only [odds,mem_filter,mem_range] at hi ⊢
    exact ⟨by omega,hi.2⟩
  have hc := card_le_card hsub
  unfold tag
  rw [odd_budget (odd_of_binaryPalindrome pn qn)] at hc
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_product.mpr
    ⟨mem_biUnion.mpr ⟨(odds n L).card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩,
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩⟩



noncomputable def big (W L r : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ W)).filter fun y => ∃ n, good W L r n ∧ T^[r] n = y

theorem big_card (hW : L ≤ W) (hr : r ≤ R) (hd : R + 1 ≤ 2 ^ L) :
    (big W L r).card ≤ (W + 3) * (∑ i ∈ range (R + 1), Nat.choose L i) * (R + 4) * 2 ^ (W - L) := by
  classical
  have ex (y : ℕ) (hy : y ∈ big W L r) : ∃ n, good W L r n ∧ T^[r] n = y :=
    (mem_filter.mp hy).2
  choose! f hf using ex
  apply le_trans (b := (range (W + 3) ×ˢ patterns L R ×ˢ range ((R + 4) * 2 ^ (W - L))).card)
  · apply card_le_card_of_injOn (fun y => tag W L R r (f y))
    · exact fun y hy => tag_mem hr hd (hf y hy).1
    intro a ha b hb e
    exact (hf a ha).2.symm.trans ((same_tag hW hr hd (hf a ha).1 (hf b hb).1 e).trans
      (hf b hb).2)
  simp only [card_product,card_range,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sizes_pattern L R)))

noncomputable def short (W L : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ (W + L - 1))).filter fun n => 0 < n ∧ BinaryPalindrome n

/-- Given the width of a positive binary palindrome, its low half including
the centre determines it. The low bit is one, so it can encode width parity.
The leading one in the code records the length of the half. -/
def half (n : ℕ) := (n.size + 1) / 2

def code (n : ℕ) := 2 ^ half n + n % 2 ^ half n - n.size % 2

theorem code_bounds (hn : 0 < n) (hp : BinaryPalindrome n) :
    2 ^ half n ≤ code n ∧ code n < 2 ^ (half n + 1) ∧ n % 2 ^ half n % 2 = 1 := by
  have hw := Nat.size_pos.mpr hn
  have hd : 2 ∣ 2 ^ half n := dvd_pow_self _ (by unfold half; omega)
  have h : n % 2 ^ half n % 2 = 1 :=
    (Nat.mod_mod_of_dvd n hd).trans (Nat.odd_iff.mp (odd_of_binaryPalindrome hn hp))
  have := Nat.mod_lt n (Nat.two_pow_pos (half n))
  unfold code
  rw [pow_succ]
  omega

theorem code_inj (hn : 0 < n) (hp : BinaryPalindrome n)
    (hm : 0 < m) (hq : BinaryPalindrome m) (he : code n = code m) : n = m := by
  obtain ⟨ln,un,on'⟩ := code_bounds hn hp
  obtain ⟨lm,um,om⟩ := code_bounds hm hq
  have hk : half n = half m := by
    rw [he] at ln un
    exact (Nat.log_eq_of_pow_le_of_lt_pow ln un).symm.trans
      (Nat.log_eq_of_pow_le_of_lt_pow lm um)
  unfold code at he
  rw [← hk] at he om
  have hmod : n % 2 ^ half n = m % 2 ^ half n := by omega
  have hw : n.size = m.size := by
    have : n.size % 2 = m.size % 2 := by omega
    unfold half at hk
    omega
  have low (i : ℕ) (hi : i < half n) : n.testBit i = m.testBit i := by
    have e := congrArg (fun a : ℕ => a.testBit i) hmod
    simpa [Nat.testBit_mod_two_pow,hi] using e
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < half n
  · exact low i hi
  by_cases hs : i < n.size
  · rw [bit_symm hp hs,bit_symm hq (by omega),← hw]
    exact low _ (by unfold half at *; omega)
  rw [Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega : n.size ≤ i)),
    Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega : m.size ≤ i))]

theorem short_card (W L : ℕ) : (short W L).card ≤ 2 ^ ((W + L + 1)/2 + 1) := by
  classical
  apply le_trans _ (card_range _).le
  apply card_le_card_of_injOn code
  · intro n hn
    obtain ⟨h,hp,hq⟩ := mem_filter.mp hn
    have hw := Nat.size_le.mpr (mem_range.mp h)
    exact mem_range.mpr ((code_bounds hp hq).2.1.trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold half; omega)))
  · intro n hn m hm he
    obtain ⟨_,hp,hq⟩ := mem_filter.mp hn
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hm
    exact code_inj hp hq ha hb he

/-- Count short starts, small intermediate values and long starts separately. -/
theorem coverage : CountBound (fun W R => (reached W R).card) := by
  intro W L R _ hW _ hd
  classical
  let F (j : ℕ) := ((Icc 1 (2 ^ L) ∪ short W L).image (T^[j])) ∪ big W L j
  have sub : reached W R ⊆ (range (R + 1)).biUnion F := by
    intro y hy
    obtain ⟨ht,n,hp,hq,r,hr',rfl⟩ := mem_filter.mp hy
    have hY := (mem_Ico.mp (mem_filter.mp ht).1).2
    have hr := mem_range.mpr (Nat.lt_succ_of_le hr')
    by_cases hs : n.size < W + L
    · refine mem_biUnion.mpr ⟨r,hr,mem_union_left _ (mem_image.mpr ⟨n,?_,rfl⟩)⟩
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (Nat.size_le.mp (by omega)),hp,hq⟩)
    by_cases hg : ∀ i ≤ r, 2 ^ L < T^[i] n
    · exact mem_biUnion.mpr ⟨r,hr,mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr hY,n,⟨hp,hq,by omega,hY,hg⟩,rfl⟩)⟩
    push Not at hg
    obtain ⟨i,hi,hx⟩ := hg
    have hpos := Nat.odd_iff.mp (T_iterate_odd (odd_of_binaryPalindrome hp hq) i)
    have hle := mem_range.mp hr
    refine mem_biUnion.mpr ⟨r - i,mem_range.mpr (by omega),mem_union_left _
      (mem_image.mpr ⟨T^[i] n,mem_union_left _ (mem_Icc.mpr ⟨by omega,hx⟩),?_⟩)⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi]
  let B := (W + 3) * (∑ i ∈ range (R + 1), Nat.choose L i) * (R + 4) * 2 ^ (W - L)
  have each (j : ℕ) (hj : j ∈ range (R + 1)) :
      (F j).card ≤ 2 ^ L + 2 ^ ((W + L + 1)/2 + 1) + B := by
    apply (card_union_le _ _).trans
    refine Nat.add_le_add (card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add ?_ (short_card W L)))) (big_card hW (Nat.le_of_lt_succ (mem_range.mp hj)) hd)
    rw [Nat.card_Icc]
    omega
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum each).trans
  rw [sum_const,card_range,smul_eq_mul]
  unfold B
  exact le_of_eq (by ring)

/-- Every four consecutive integers contain an odd nonmultiple of three. -/
theorem targets_large :
    ∀ᶠ W : ℕ in atTop, 2 ^ W ≤ 8 * (targets W).card := by
  filter_upwards [eventually_ge_atTop 3] with W hw
  let b := 2 ^ (W - 1)
  let f (i : ℕ) := if 3 ∣ b + 4*i + 1 then b + 4*i + 3 else b + 4*i + 1
  have hb : b = 4 * 2 ^ (W-3) := by
    unfold b
    rw [show W-1 = 2+(W-3) by omega, pow_add]
    rfl
  have he : 2 ^ W = 8 * 2 ^ (W-3) := by
    conv => lhs; rw [show W = 3+(W-3) by omega, pow_add]
    rfl
  have h : (range (2 ^ (W-3))).card ≤ (targets W).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have := mem_range.mp hi
      change f i ∈ targets W
      rw [targets,mem_filter,mem_Ico,Nat.odd_iff]
      change (b ≤ f i ∧ f i < 2^W) ∧ f i % 2 = 1 ∧ ¬ 3 ∣ f i
      unfold f
      split <;> omega
    · intro i _ j _ hij
      unfold f at hij
      split_ifs at hij <;> omega
  rw [card_range] at h
  omega

theorem exponential_sparsity : ExponentialSparsity := by
  intro α _ ha
  exact coverage.linear_relative targets_large ha

theorem near_half : VanishingNearHalf :=
  coverage.moving_relative targets_large

#print axioms exponential_sparsity
#print axioms near_half
end PalindromeReach
end Collatz
