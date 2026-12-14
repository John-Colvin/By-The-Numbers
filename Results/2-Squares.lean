/-
Can the odd Collatz map take an odd square greater than 1 to a square in exactly k steps?

For k = 2, never.

For every other positive k, infinitely many starting squares work. Both squares can be arbitrarily large.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
The notation T^[k] means k iterations of T. Intermediate terms may also be squares.

For related results at k = 1, 2 and 3, see cassian_mahler,
https://rstation.ai/problems/collatz/papers/331/v1

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

def NoSquareAfterTwoSteps : Prop :=
  ∀ y z : ℕ, Odd y → 1 < y → T^[2] (y ^ 2) ≠ z ^ 2

def ArbitrarilyLargeSquares : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 2 → ∀ B : ℕ, ∃ y z : ℕ,
    B < y ∧ B < z ∧ Odd y ∧ Odd z ∧ T^[k] (y ^ 2) = z ^ 2

end Collatz

/-! ## Proofs -/

namespace Collatz

set_option autoImplicit false

private theorem two_pow_multiplicity_mul_oddPart (n : ℕ) :
    2 ^ multiplicity 2 n * oddPart n = n := by
  rw [oddPart, Nat.padicValNat_def]
  exact Nat.mul_div_cancel' (pow_multiplicity_dvd _ _)

/-! ### The two-step obstruction -/

/-- For odd `y`, `3y² + 1 ≡ 4 [MOD 8]`, so the 2-adic valuation is exactly 2. -/
private theorem odd_square_multiplicity_eq_two {y : ℕ} (hy : Odd y) :
    multiplicity 2 (3 * y ^ 2 + 1) = 2 := by
  obtain ⟨k, rfl⟩ := hy
  have he : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  obtain ⟨t, ht⟩ := he
  have ht2 : k * (k + 1) = 2 * t := by rw [ht, ← Nat.two_mul]
  have hsq : (2 * k + 1) ^ 2 = 8 * t + 1 := by
    calc
      (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * t) + 1 := by rw [ht2]
      _ = 8 * t + 1 := by ring
  have hform : 3 * (2 * k + 1) ^ 2 + 1 = 4 * (6 * t + 1) := by
    rw [hsq]
    ring
  have hodd : Odd (6 * t + 1) := by
    rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod]
    norm_num
  have hne : 6 * t + 1 ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hodd)
  rw [hform, show (4 : ℕ) = 2 ^ 2 by norm_num,
    Nat.multiplicity_mul (by decide) hne, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (Odd.not_two_dvd_nat hodd)]

/-- The odd Collatz step on an odd square divides by exactly `4`. -/
private theorem T_odd_square_four {y : ℕ} (hy : Odd y) : 4 * T (y ^ 2) = 3 * y ^ 2 + 1 := by
  have hv := odd_square_multiplicity_eq_two hy
  have h := two_pow_multiplicity_mul_oddPart (3 * y ^ 2 + 1)
  rw [hv, show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  simpa [T] using h

private lemma two_pow_mod_three (e : ℕ) : 2 ^ e % 3 = if Even e then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : Even e
      · have hnot : ¬ Even (e + 1) := fun h => (Nat.even_add_one.mp h) he
        rw [ite_eq_left he, ite_eq_right hnot]
      · have hsucc : Even (e + 1) := Nat.even_add_one.mpr he
        rw [ite_eq_right he, ite_eq_left hsucc]

private lemma T_one : T 1 = 1 := by
  have hv : multiplicity 2 (3 * 1 + 1) = 2 := by
    rw [show (3 * 1 + 1 : ℕ) = 2 ^ 2 by decide]
    exact Nat.multiplicity_prime_pow 2
  rw [T, oddPart, Nat.padicValNat_def, hv]
  decide

/-- `9y² + 7 = 2^e z²` with `y ≥ 1` forces `y = 1`. -/
private theorem nine_sq_add_seven_eq_pow_two_mul_sq {y z e : ℕ} (hy : 1 ≤ y)
    (h : 9 * y ^ 2 + 7 = 2 ^ e * z ^ 2) : y = 1 := by
  have _ : 0 < y := hy
  have hcong : (9 * y ^ 2 + 7) % 3 = 1 := by
    have h9 : 9 * y ^ 2 + 7 = 3 * (3 * y ^ 2) + 7 := by ring
    rw [h9, Nat.mul_add_mod_self_left]
  have hmod : (2 ^ e * z ^ 2) % 3 = 1 := by rwa [h] at hcong
  have hz3 : ¬ 3 ∣ z := by
    intro hd
    have hzsq : 3 ∣ z ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hd z
    have hdiv : 3 ∣ 2 ^ e * z ^ 2 := dvd_mul_of_dvd_right hzsq _
    have h0 : (2 ^ e * z ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    exact absurd (h0.symm.trans hmod) (by decide : (0 : ℕ) ≠ 1)
  have hzmod : z % 3 = 1 ∨ z % 3 = 2 := by
    have hlt : z % 3 < 3 := Nat.mod_lt _ (by decide)
    have hne : z % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hz3
    omega
  have hzsq1 : z ^ 2 % 3 = 1 := by
    rcases hzmod with hz | hz
    · rw [Nat.pow_mod, hz]
    · rw [Nat.pow_mod, hz]
  have he1 : 2 ^ e % 3 = 1 := by
    have hmul : (2 ^ e * z ^ 2) % 3 = (2 ^ e % 3) * (z ^ 2 % 3) % 3 := Nat.mul_mod _ _ _
    rw [hmod, hzsq1, Nat.mul_one, Nat.mod_mod] at hmul
    exact hmul.symm
  have heven : Even e := by
    have hform := two_pow_mod_three e
    rw [he1] at hform
    by_contra hne
    rw [ite_eq_right hne] at hform
    exact absurd hform (by decide : (1 : ℕ) ≠ 2)
  obtain ⟨m, hm⟩ := heven
  have hm2 : e = 2 * m := by rw [hm, ← Nat.two_mul]
  have hsq : (2 ^ m * z) ^ 2 = (3 * y) ^ 2 + 7 := by
    calc
      (2 ^ m * z) ^ 2 = (2 ^ m) ^ 2 * z ^ 2 := by rw [mul_pow]
      _ = 2 ^ (m * 2) * z ^ 2 := by rw [← pow_mul]
      _ = 2 ^ (2 * m) * z ^ 2 := by rw [Nat.mul_comm m 2]
      _ = 2 ^ e * z ^ 2 := by rw [← hm2]
      _ = 9 * y ^ 2 + 7 := by rw [← h]
      _ = (3 * y) ^ 2 + 7 := by ring
  set A := 2 ^ m * z
  set B := 3 * y
  have hlt : B < A := by
    have hsqlt : B ^ 2 < A ^ 2 := by
      rw [hsq]
      exact Nat.lt_add_of_pos_right (by decide : 0 < 7)
    by_contra hge
    exact lt_irrefl _ (lt_of_lt_of_le hsqlt (Nat.pow_le_pow_left (Nat.le_of_not_gt hge) 2))
  have hle : B ≤ A := hlt.le
  have hfac : (A + B) * (A - B) = 7 := by
    rw [← Nat.pow_two_sub_pow_two, hsq, Nat.add_sub_cancel_left]
  have hdvd : A - B ∣ 7 := ⟨A + B, by
    rw [Nat.mul_comm]
    exact hfac.symm⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with hd | hd
  · have hsum : A + B = 7 := by simpa [hd] using hfac
    have hAB : A + B = 1 + 2 * B := by
      calc
        A + B = (A - B + B) + B := by rw [Nat.sub_add_cancel hle]
        _ = (A - B) + 2 * B := by ring
        _ = 1 + 2 * B := by rw [hd]
    have hB : B = 3 := by omega
    rw [show B = 3 * y from rfl] at hB
    omega
  · have hmul : (A + B) * 7 = 7 := by simpa [hd] using hfac
    have hsum : A + B = 1 :=
      Nat.eq_of_mul_eq_mul_right (by decide : 0 < 7) (by simpa using hmul)
    have hge : 7 ≤ A + B := by
      have : A - B ≤ A + B := le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      simpa [hd] using this
    omega

/-- For odd `y`, a square value of `T(T(y²))` forces `y = 1`. -/
private theorem T_two_step_odd_square_eq_one {y z : ℕ} (hy : Odd y)
    (h : T (T (y ^ 2)) = z ^ 2) : y = 1 := by
  have h4 : 4 * T (y ^ 2) = 3 * y ^ 2 + 1 := T_odd_square_four hy
  have hdec :
      2 ^ multiplicity 2 (3 * T (y ^ 2) + 1) * T (T (y ^ 2)) =
        3 * T (y ^ 2) + 1 := by
    simpa [T] using two_pow_multiplicity_mul_oddPart (3 * T (y ^ 2) + 1)
  set a1 := multiplicity 2 (3 * T (y ^ 2) + 1)
  have hmul : 2 ^ (a1 + 2) * T (T (y ^ 2)) = 9 * y ^ 2 + 7 := by
    calc
      2 ^ (a1 + 2) * T (T (y ^ 2)) = (2 ^ a1 * 2 ^ 2) * T (T (y ^ 2)) := by rw [pow_add]
      _ = 2 ^ 2 * (2 ^ a1 * T (T (y ^ 2))) := by ring
      _ = 4 * (3 * T (y ^ 2) + 1) := by
            rw [show (2 : ℕ) ^ 2 = 4 by decide, hdec]
      _ = 3 * (4 * T (y ^ 2)) + 4 := by ring
      _ = 3 * (3 * y ^ 2 + 1) + 4 := by rw [h4]
      _ = 9 * y ^ 2 + 7 := by ring
  rw [h] at hmul
  exact nine_sq_add_seven_eq_pow_two_mul_sq
    (Nat.pos_of_ne_zero fun hy0 => Nat.not_odd_zero (hy0 ▸ hy)) hmul.symm

theorem noSquareAfterTwoSteps : NoSquareAfterTwoSteps := by
  intro y z hy hgt h
  exact (ne_of_gt hgt) (T_two_step_odd_square_eq_one hy h)

/-! ### The affine formula for a fixed sequence of halving counts -/

/-- Exact valuation word of length `k` starting from `n`. -/
private noncomputable def valWord (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => multiplicity 2 (3 * n + 1) :: valWord (T n) k

private theorem valWord_length (n k : ℕ) : (valWord n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [valWord, ih]

private def colN : List ℕ → ℕ
  | [] => 0
  | v :: t => 3 ^ t.length + 2 ^ v * colN t

private theorem T_iter_valWord_affine (n k : ℕ) :
    T^[k] n * 2 ^ (valWord n k).sum = 3 ^ k * n + colN (valWord n k) := by
  induction k generalizing n with
  | zero => simp [valWord, colN]
  | succ k ih =>
    let v := multiplicity 2 (3 * n + 1)
    let w := valWord (T n) k
    have hstep : 2 ^ v * T n = 3 * n + 1 := two_pow_multiplicity_mul_oddPart _
    rw [Function.iterate_succ_apply]
    calc
      T^[k] (T n) * 2 ^ (v + w.sum) =
          2 ^ v * (T^[k] (T n) * 2 ^ w.sum) := by ring
      _ = 2 ^ v * (3 ^ k * T n + colN w) := by rw [ih (T n)]
      _ = 3 ^ k * (2 ^ v * T n) + 2 ^ v * colN w := by ring
      _ = 3 ^ k * (3 * n + 1) + 2 ^ v * colN w := by rw [hstep]
      _ = 3 ^ (k + 1) * n + colN (v :: w) := by
        simp only [colN, w, valWord_length, pow_succ]
        ring

/-- If `a ≡ b (mod 2^(e+1))` and `v₂(a) ≤ e`, then `v₂(b) = v₂(a)` and
`a / 2^(v₂ a) ≡ b / 2^(v₂ a) (mod 2^(e + 1 - v₂ a))`. -/
private lemma multiplicity_two_congr_step {a b e : ℕ} (ha : a ≠ 0)
    (hv : multiplicity 2 a ≤ e) (hcong : a ≡ b [MOD 2 ^ (e + 1)]) :
    multiplicity 2 b = multiplicity 2 a ∧
      oddPart a ≡ oddPart b [MOD 2 ^ (e + 1 - multiplicity 2 a)] := by
  set v := multiplicity 2 a
  have hdvd_a : 2 ^ v ∣ a := pow_multiplicity_dvd _ _
  have hnot_a : ¬ 2 ^ (v + 1) ∣ a := by
    intro h
    have hle : v + 1 ≤ multiplicity 2 a :=
      (multiplicity_dvd_iff_le ha).mp h
    omega
  have hle_exp : v + 1 ≤ e + 1 := by omega
  have hcong_v1 : a ≡ b [MOD 2 ^ (v + 1)] :=
    hcong.of_dvd (Nat.pow_dvd_pow 2 hle_exp)
  have hcong_v : a ≡ b [MOD 2 ^ v] :=
    hcong.of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hdvd_b : 2 ^ v ∣ b := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.ModEq] at hcong_v
    rw [← hcong_v, ← Nat.dvd_iff_mod_eq_zero]
    exact hdvd_a
  have hnot_b : ¬ 2 ^ (v + 1) ∣ b := by
    intro h
    apply hnot_a
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.ModEq] at hcong_v1
    rw [hcong_v1, ← Nat.dvd_iff_mod_eq_zero]
    exact h
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hnot_b (dvd_zero _)
  have hvb : multiplicity 2 b = v := by
    have hge : v ≤ multiplicity 2 b := (multiplicity_dvd_iff_le hb0).mp hdvd_b
    have hlt : ¬ v + 1 ≤ multiplicity 2 b := fun h => hnot_b ((multiplicity_dvd_iff_le hb0).mpr h)
    omega
  refine ⟨hvb, ?_⟩
  simp only [oddPart, Nat.padicValNat_def]
  rw [hvb]
  have hmul : 2 ^ v * (a / 2 ^ v) = a := Nat.mul_div_cancel' hdvd_a
  have hmul' : 2 ^ v * (b / 2 ^ v) = b := Nat.mul_div_cancel' hdvd_b
  have hpow : 2 ^ (e + 1) = 2 ^ v * 2 ^ (e + 1 - v) := by
    rw [← pow_add]; congr 1; omega
  rw [Nat.ModEq] at hcong ⊢
  rw [← hmul, ← hmul', hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcong
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hcong

/-- If `n ≡ n' (mod 2^(S+1))` where `S` is the sum of
the first `k` valuations of `n`, then `n'` has the exact same first `k` valuations. -/
private theorem valWord_eq_of_modEq {n n' k : ℕ}
    (hcong : n ≡ n' [MOD 2 ^ ((valWord n k).sum + 1)]) :
    valWord n' k = valWord n k := by
  induction k generalizing n n' with
  | zero => rfl
  | succ k ih =>
    simp only [valWord, List.sum_cons] at hcong ⊢
    set v := multiplicity 2 (3 * n + 1)
    set S' := (valWord (T n) k).sum
    have h3cong : 3 * n + 1 ≡ 3 * n' + 1 [MOD 2 ^ (v + S' + 1)] := by
      exact (hcong.mul_left 3).add_right 1
    have hv_le : v ≤ v + S' := Nat.le_add_right v S'
    obtain ⟨hvb, hTcong⟩ := multiplicity_two_congr_step (a := 3 * n + 1) (b := 3 * n' + 1)
      (e := v + S') (by omega) hv_le h3cong
    have hexp : v + S' + 1 - v = S' + 1 := by omega
    rw [hexp] at hTcong
    change T n ≡ T n' [MOD 2 ^ (S' + 1)] at hTcong
    rw [hvb, ih hTcong]

/-! ### Generating large solutions with Pell's equation -/

/-- Non-squareness of `2^S · 3^k` whenever `k` or `S` is odd. -/
private theorem not_isSquare_two_pow_mul_three_pow {S k : ℕ} (h : Odd k ∨ Odd S) :
    ¬ IsSquare (2 ^ S * 3 ^ k : ℤ) := by
  rintro ⟨m, hm⟩
  have hnat : 2 ^ S * 3 ^ k = m.natAbs ^ 2 := by
    have h1 : ((2 ^ S * 3 ^ k : ℕ) : ℤ) = ((m.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq]
      exact hm
    exact_mod_cast h1
  have hm0 : m.natAbs ≠ 0 := by
    intro h0
    rw [h0] at hnat
    have : 0 < 2 ^ S * 3 ^ k := by positivity
    omega
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hv3 : multiplicity 3 (2 ^ S * 3 ^ (2 * j + 1)) = 2 * j + 1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hndvd : ¬ 3 ∣ 2 ^ S := by
        intro hd
        have hcop : Nat.Coprime 3 (2 ^ S) := (by decide : Nat.Coprime 3 2).pow_right S
        have h31 : 3 ∣ 1 := by
          have := Nat.dvd_gcd (dvd_refl 3) hd
          rwa [hcop.gcd_eq_one] at this
        omega
      rw [Nat.multiplicity_mul (by positivity) (by positivity),
        Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hndvd, zero_add]
    have hv3' : multiplicity 3 (m.natAbs ^ 2) = 2 * multiplicity 3 m.natAbs := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact Nat.multiplicity_pow m.natAbs 2
    rw [hnat, hv3'] at hv3
    omega
  · have hv2 : multiplicity 2 (2 ^ (2 * j + 1) * 3 ^ k) = 2 * j + 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hndvd : ¬ 2 ∣ 3 ^ k := by
        intro hd
        have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
        have h21 : 2 ∣ 1 := by
          have := Nat.dvd_gcd (dvd_refl 2) hd
          rwa [hcop.gcd_eq_one] at this
        omega
      rw [Nat.multiplicity_mul (by positivity) (by positivity),
        Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
    have hv2' : multiplicity 2 (m.natAbs ^ 2) = 2 * multiplicity 2 m.natAbs := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact Nat.multiplicity_pow m.natAbs 2
    rw [hnat, hv2'] at hv2
    omega

/-- Lift one pair of squares while preserving the halving counts. -/
private theorem infinite_odd_square_distance_of_seed {k y0 z0 : ℕ}
    (hy0 : Odd y0) (hz0 : Odd z0) (hseed : T^[k] (y0 ^ 2) = z0 ^ 2)
    (hodd : Odd k ∨ Odd (valWord (y0 ^ 2) k).sum) :
    ∀ N, ∃ y z, N < y ∧ N < z ∧ Odd y ∧ Odd z ∧ T^[k] (y ^ 2) = z ^ 2 := by
  set w := valWord (y0 ^ 2) k
  set S := w.sum
  have haff0 : 2 ^ S * z0 ^ 2 = 3 ^ k * y0 ^ 2 + colN w := by
    have h := T_iter_valWord_affine (y0 ^ 2) k
    rw [hseed, mul_comm] at h
    exact h
  have hDpos : (0 : ℤ) < (2 ^ S * 3 ^ k : ℤ) := by positivity
  have hDnot : ¬ IsSquare (2 ^ S * 3 ^ k : ℤ) := not_isSquare_two_pow_mul_three_pow hodd
  obtain ⟨xZ, tZ, hPellZ, htZne⟩ := Pell.exists_of_not_isSquare hDpos hDnot
  let x : ℕ := xZ.natAbs
  let t : ℕ := tZ.natAbs
  have htpos : 1 ≤ t := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr htZne)
  have hPell1 : x ^ 2 = 1 + 2 ^ S * 3 ^ k * t ^ 2 := by
    have hZ : (x : ℤ) ^ 2 - (2 ^ S * 3 ^ k : ℤ) * (t : ℤ) ^ 2 = 1 := by
      simpa only [x, t, Int.natAbs_sq] using hPellZ
    zify
    linarith
  have hxpos : 1 ≤ x := by
    have : 1 ≤ x ^ 2 := by omega
    nlinarith
  let x2 : ℕ := 1 + 2 * (2 ^ S * 3 ^ k * t ^ 2)
  let t2 : ℕ := 2 * x * t
  have hPell2 : x2 ^ 2 = 1 + 2 ^ S * 3 ^ k * t2 ^ 2 := by
    have hZ : (x2 : ℤ) ^ 2 - (2 ^ S * 3 ^ k : ℤ) * (t2 : ℤ) ^ 2 = 1 := by
      have hP1Z : (x : ℤ) ^ 2 = 1 + (2 ^ S * 3 ^ k : ℤ) * (t : ℤ) ^ 2 := by exact_mod_cast hPell1
      have hx2Z : (x2 : ℤ) = 1 + 2 * ((2 ^ S * 3 ^ k : ℤ) * (t : ℤ) ^ 2) := by
        push_cast [x2]; ring
      have ht2Z : (t2 : ℤ) = 2 * (x : ℤ) * (t : ℤ) := by push_cast [t2]; ring
      rw [hx2Z, ht2Z]
      nlinarith
    zify
    linarith
  have ht2_pos : 1 ≤ t2 := by
    dsimp [t2]
    nlinarith
  have hx2_mod : x2 ≡ 1 [MOD 2 ^ (S + 1)] := by
    dsimp [x2]
    have hd : 2 ^ (S + 1) ∣ 2 * (2 ^ S * 3 ^ k * t ^ 2) :=
      ⟨3 ^ k * t ^ 2, by rw [pow_succ']; ring⟩
    rw [Nat.ModEq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, Nat.add_zero, Nat.mod_mod]
  have ht2_dvd : 2 ^ (S + 1) ∣ 2 ^ S * t2 :=
    ⟨x * t, by dsimp [t2]; rw [pow_succ']; ring⟩
  let seq : ℕ → ℕ × ℕ := fun n =>
    Nat.rec (z0, y0) (fun _ p => (x2 * p.1 + 3 ^ k * t2 * p.2, 2 ^ S * t2 * p.1 + x2 * p.2)) n
  have hseq_eq : ∀ n, 2 ^ S * (seq n).1 ^ 2 = 3 ^ k * (seq n).2 ^ 2 + colN w := by
    intro n
    induction n with
    | zero => exact haff0
    | succ n ih =>
      simp only [seq] at ih ⊢
      zify at ih hPell2 ⊢
      nlinarith
  have hseq_y_mod : ∀ n, (seq n).2 ≡ y0 [MOD 2 ^ (S + 1)] := by
    intro n
    induction n with
    | zero => exact Nat.ModEq.refl y0
    | succ n ih =>
      simp only [seq] at ih ⊢
      have h0 : 2 ^ S * t2 * (seq n).1 ≡ 0 [MOD 2 ^ (S + 1)] :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left ht2_dvd _)
      have h1 : x2 * (seq n).2 ≡ 1 * y0 [MOD 2 ^ (S + 1)] := hx2_mod.mul ih
      simpa using h0.add h1
  have hseq_z_odd : ∀ n, Odd (seq n).1 := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih =>
      simp only [seq] at ih ⊢
      have hx2_odd : Odd x2 := ⟨2 ^ S * 3 ^ k * t ^ 2, by dsimp [x2]; ring⟩
      have ht2_even : Even (3 ^ k * t2 * (seq n).2) :=
        ⟨3 ^ k * x * t * (seq n).2, by dsimp [t2]; ring⟩
      exact (hx2_odd.mul ih).add_even ht2_even
  have hseq_y_gt : ∀ n, y0 + n ≤ (seq n).2 := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      simp only [seq] at ih ⊢
      have hz_pos : 1 ≤ (seq n).1 := by obtain ⟨r, hr⟩ := hseq_z_odd n; omega
      have h1 : 1 ≤ 2 ^ S * t2 * (seq n).1 :=
        Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos S) ht2_pos) hz_pos
      have h2 : 1 ≤ x2 := by dsimp [x2]; omega
      nlinarith
  have hseq_z_gt : ∀ n, n ≤ (seq n).1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hy_pos : 1 ≤ (seq n).2 := by
        have := hseq_y_gt n
        obtain ⟨r, hr⟩ := hy0
        omega
      have h1 : 1 ≤ 3 ^ k * t2 * (seq n).2 :=
        Nat.mul_pos (Nat.mul_pos (by positivity) ht2_pos) hy_pos
      have h2 : 1 ≤ x2 := by dsimp [x2]; omega
      change n + 1 ≤ x2 * (seq n).1 + 3 ^ k * t2 * (seq n).2
      nlinarith
  intro N
  refine ⟨(seq (N + 1)).2, (seq (N + 1)).1, ?_, hseq_z_gt (N + 1), ?_, hseq_z_odd (N + 1), ?_⟩
  · have := hseq_y_gt (N + 1)
    have : 1 ≤ y0 := by obtain ⟨r, hr⟩ := hy0; omega
    omega
  · have hmod2 : (seq (N + 1)).2 ≡ y0 [MOD 2] :=
      (hseq_y_mod (N + 1)).of_dvd (by
        rw [pow_succ']
        exact dvd_mul_right 2 _)
    rw [Nat.odd_iff]
    rw [Nat.ModEq] at hmod2
    rw [hmod2, ← Nat.odd_iff]
    exact hy0
  · have hsq_mod : (seq (N + 1)).2 ^ 2 ≡ y0 ^ 2 [MOD 2 ^ (S + 1)] :=
      (hseq_y_mod (N + 1)).pow 2
    have hw_eq : valWord ((seq (N + 1)).2 ^ 2) k = w :=
      valWord_eq_of_modEq hsq_mod.symm
    have haff := T_iter_valWord_affine ((seq (N + 1)).2 ^ 2) k
    rw [hw_eq] at haff
    have hmul : 2 ^ S * T^[k] ((seq (N + 1)).2 ^ 2) = 2 ^ S * (seq (N + 1)).1 ^ 2 := by
      rw [mul_comm, haff, ← hseq_eq (N + 1)]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos S) hmul

/-! ### Starting solutions -/

private lemma val_eval {n a m : ℕ} (hm : Odd m) (heq : 3 * n + 1 = 2 ^ a * m) :
    multiplicity 2 (3 * n + 1) = a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by obtain ⟨r, hr⟩ := hm; omega
  have h2ndvd : ¬ 2 ∣ m := by rw [Nat.odd_iff] at hm; omega
  rw [heq, Nat.multiplicity_mul (by positivity) hm0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd h2ndvd, add_zero]

private lemma T_eval {n a m : ℕ} (hm : Odd m) (heq : 3 * n + 1 = 2 ^ a * m) : T n = m := by
  rw [T, oddPart, Nat.padicValNat_def, val_eval hm heq, heq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

private lemma valWord_one (r : ℕ) : (valWord 1 r).sum = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [valWord, List.sum_cons, T_one]
    have hv : multiplicity 2 (3 * 1 + 1) = 2 :=
      val_eval odd_one (by norm_num : 3 * 1 + 1 = 2 ^ 2 * 1)
    rw [hv, ih]
    ring

private lemma T_iter_one (r : ℕ) : T^[r] 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, T_one]

/-- Concrete seed `y₀ = 3` (`3² = 9`) hits `1` in `6` steps with valuation sum `13` (odd),
covering every `k ≥ 6`. -/
private lemma seed_nine_six :
    T^[6] (3 ^ 2) = 1 ^ 2 ∧ (valWord (3 ^ 2) 6).sum = 13 := by
  have h1 : T 9 = 7 := T_eval (by decide) (by norm_num : 3 * 9 + 1 = 2 ^ 2 * 7)
  have v1 : multiplicity 2 (3 * 9 + 1) = 2 := val_eval (by decide) (by norm_num : 3 * 9 + 1 = 2 ^ 2 * 7)
  have h2 : T 7 = 11 := T_eval (by decide) (by norm_num : 3 * 7 + 1 = 2 ^ 1 * 11)
  have v2 : multiplicity 2 (3 * 7 + 1) = 1 := val_eval (by decide) (by norm_num : 3 * 7 + 1 = 2 ^ 1 * 11)
  have h3 : T 11 = 17 := T_eval (by decide) (by norm_num : 3 * 11 + 1 = 2 ^ 1 * 17)
  have v3 : multiplicity 2 (3 * 11 + 1) = 1 := val_eval (by decide) (by norm_num : 3 * 11 + 1 = 2 ^ 1 * 17)
  have h4 : T 17 = 13 := T_eval (by decide) (by norm_num : 3 * 17 + 1 = 2 ^ 2 * 13)
  have v4 : multiplicity 2 (3 * 17 + 1) = 2 := val_eval (by decide) (by norm_num : 3 * 17 + 1 = 2 ^ 2 * 13)
  have h5 : T 13 = 5 := T_eval (by decide) (by norm_num : 3 * 13 + 1 = 2 ^ 3 * 5)
  have v5 : multiplicity 2 (3 * 13 + 1) = 3 := val_eval (by decide) (by norm_num : 3 * 13 + 1 = 2 ^ 3 * 5)
  have h6 : T 5 = 1 := T_eval (by decide) (by norm_num : 3 * 5 + 1 = 2 ^ 4 * 1)
  have v6 : multiplicity 2 (3 * 5 + 1) = 4 := val_eval (by decide) (by norm_num : 3 * 5 + 1 = 2 ^ 4 * 1)
  constructor
  · change T (T (T (T (T (T 9))))) = 1
    rw [h1, h2, h3, h4, h5, h6]
  · change multiplicity 2 (3 * 9 + 1) + (multiplicity 2 (3 * T 9 + 1) +
      (multiplicity 2 (3 * T (T 9) + 1) + (multiplicity 2 (3 * T (T (T 9)) + 1) +
      (multiplicity 2 (3 * T (T (T (T 9))) + 1) + (multiplicity 2 (3 * T (T (T (T (T 9)))) + 1) + 0))))) = 13
    rw [h1, h2, h3, h4, h5, v1, v2, v3, v4, v5, v6]

private lemma valWord_add (n a b : ℕ) :
    (valWord n (a + b)).sum = (valWord n a).sum + (valWord (T^[a] n) b).sum := by
  induction a generalizing n with
  | zero => simp [valWord]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [valWord, List.sum_cons, Function.iterate_succ_apply]
    rw [ih (T n), add_assoc]

theorem arbitrarilyLargeSquares : ArbitrarilyLargeSquares := by
  intro k hk hne
  by_cases hodd : Odd k
  · exact infinite_odd_square_distance_of_seed (y0 := 1) (z0 := 1)
      odd_one odd_one (by simpa using T_iter_one k) (Or.inl hodd)
  rcases lt_or_ge k 6 with hlt | hge
  · have hk4 : k = 4 := by
      have := Nat.even_or_odd k
      rcases this with ⟨r, hr⟩ | ho
      · omega
      · contradiction
    subst k
    have h1 : T 127449 = 95587 := T_eval (by decide) (by norm_num : 3 * 127449 + 1 = 2 ^ 2 * 95587)
    have v1 : multiplicity 2 (3 * 127449 + 1) = 2 :=
      val_eval (by decide) (by norm_num : 3 * 127449 + 1 = 2 ^ 2 * 95587)
    have h2 : T 95587 = 143381 := T_eval (by decide) (by norm_num : 3 * 95587 + 1 = 2 ^ 1 * 143381)
    have v2 : multiplicity 2 (3 * 95587 + 1) = 1 :=
      val_eval (by decide) (by norm_num : 3 * 95587 + 1 = 2 ^ 1 * 143381)
    have h3 : T 143381 = 6721 := T_eval (by decide) (by norm_num : 3 * 143381 + 1 = 2 ^ 6 * 6721)
    have v3 : multiplicity 2 (3 * 143381 + 1) = 6 :=
      val_eval (by decide) (by norm_num : 3 * 143381 + 1 = 2 ^ 6 * 6721)
    have h4 : T 6721 = 5041 := T_eval (by decide) (by norm_num : 3 * 6721 + 1 = 2 ^ 2 * 5041)
    have v4 : multiplicity 2 (3 * 6721 + 1) = 2 :=
      val_eval (by decide) (by norm_num : 3 * 6721 + 1 = 2 ^ 2 * 5041)
    have hseed : T^[4] (357 ^ 2) = 71 ^ 2 := by
      change T (T (T (T 127449))) = 5041
      rw [h1, h2, h3, h4]
    have hS : (valWord (357 ^ 2) 4).sum = 11 := by
      change multiplicity 2 (3 * 127449 + 1) + (multiplicity 2 (3 * T 127449 + 1) +
        (multiplicity 2 (3 * T (T 127449) + 1) +
        (multiplicity 2 (3 * T (T (T 127449)) + 1) + 0))) = 11
      rw [h1, h2, h3, v1, v2, v3, v4]
    exact infinite_odd_square_distance_of_seed (k := 4) (y0 := 357) (z0 := 71)
      (by decide) (by decide) hseed (Or.inr (by rw [hS]; exact ⟨5, rfl⟩))
  · -- k ≥ 6, seed y0 = 3, z0 = 1, S = 13 + 2 * (k - 6) (odd)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
    have h6 := seed_nine_six
    have hseed : T^[6 + r] (3 ^ 2) = 1 ^ 2 := by
      rw [Nat.add_comm, Function.iterate_add_apply, h6.1]
      simpa using T_iter_one r
    have hS : (valWord (3 ^ 2) (6 + r)).sum = 13 + 2 * r := by
      rw [valWord_add, h6.1, h6.2]
      have h1 : (valWord (1 ^ 2) r).sum = 2 * r := by simpa using valWord_one r
      rw [h1]
    exact infinite_odd_square_distance_of_seed (k := 6 + r) (y0 := 3) (z0 := 1)
      (by decide) odd_one hseed (Or.inr (by rw [hS]; exact ⟨6 + r, by ring⟩))

#print axioms noSquareAfterTwoSteps
#print axioms arbitrarilyLargeSquares

end Collatz
