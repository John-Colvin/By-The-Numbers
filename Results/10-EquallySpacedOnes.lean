/-
Let x and y be two terms, n ≥ 1 steps apart, in an odd Collatz orbit, with x first.

Suppose the binary expansion of each contains at least two 1s, all equally spaced.

Then there are fewer than 2n zeros between consecutive 1s in x, with exactly two exceptions.

9 → 7
129 → 97 → 73

---

For positive odd x, obtain T(x) by halving 3x + 1 until it is odd.
The spacing and the number of 1s may differ between x and y.
There is no condition on the intervening terms.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz.EquallySpacedOnes
set_option autoImplicit false

/-- The Syracuse map on positive odd integers. See T. Tao,
“Almost all orbits of the Collatz map attain almost bounded values”,
eq. (1.1), https://arxiv.org/pdf/1909.03562#page=4. -/
def T (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- For P, m ≥ 1, the m binary 1s occupy positions 0, P, …, (m−1)P.
There are P−1 zeros between consecutive 1s. -/
def repunit (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + 2 ^ P * repunit P i

/-- A violation of the proposed bound, with independent spacings P and Q. -/
def Exception (x y n : ℕ) : Prop :=
  1 ≤ n ∧ T^[n] x = y ∧
  ∃ P Q m l : ℕ, 1 ≤ P ∧ 1 ≤ Q ∧ 2 ≤ m ∧ 2 ≤ l ∧
    x = repunit P m ∧ y = repunit Q l ∧ 2 * n ≤ P - 1

def Claim : Prop :=
  ∀ x y n : ℕ, Exception x y n ↔
    (x = 9 ∧ y = 7 ∧ n = 1) ∨ (x = 129 ∧ y = 73 ∧ n = 2)

end Collatz.EquallySpacedOnes

/-! ## Proofs -/

namespace Collatz.EquallySpacedOnes
set_option autoImplicit false

@[simp] theorem repunit_zero (P : ℕ) : repunit P 0 = 0 := rfl

theorem repunit_succ (P i : ℕ) : repunit P (i + 1) = 1 + 2 ^ P * repunit P i := rfl

/-- Peeling the top digit instead of the bottom one. -/
theorem repunit_succ' (P i : ℕ) : repunit P (i + 1) = repunit P i + 2 ^ (i * P) := by
  induction i with
  | zero => simp [repunit]
  | succ i ih =>
    calc repunit P (i + 1 + 1)
        = 1 + 2 ^ P * repunit P (i + 1) := repunit_succ P (i + 1)
      _ = 1 + 2 ^ P * (repunit P i + 2 ^ (i * P)) := by rw [ih]
      _ = (1 + 2 ^ P * repunit P i) + 2 ^ (i * P + P) := by
          rw [pow_add]
          ring
      _ = repunit P (i + 1) + 2 ^ ((i + 1) * P) := by
          rw [← repunit_succ, show i * P + P = (i + 1) * P from by ring]

theorem repunit_add (P k i : ℕ) :
    repunit P (k + i) = repunit P k + 2 ^ (k * P) * repunit P i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc repunit P (k + (i + 1))
        = repunit P ((k + i) + 1) := by
          rw [show k + (i + 1) = (k + i) + 1 from by ring]
      _ = repunit P (k + i) + 2 ^ ((k + i) * P) := repunit_succ' P (k + i)
      _ = repunit P k + 2 ^ (k * P) * repunit P i + 2 ^ (k * P + i * P) := by
          rw [ih, show (k + i) * P = k * P + i * P from by ring]
      _ = repunit P k + 2 ^ (k * P) * (repunit P i + 2 ^ (i * P)) := by
          rw [pow_add]
          ring
      _ = repunit P k + 2 ^ (k * P) * repunit P (i + 1) := by
          rw [← repunit_succ' P i]

theorem le_repunit (p : ℕ) : ∀ m, m ≤ repunit p m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    rw [repunit_succ']
    have h1 := le_repunit p m
    have h2 := Nat.one_le_two_pow (n := m * p)
    omega

theorem repunit_geom {P M : ℕ} (hM : M + 1 = 2 ^ P) :
    ∀ q, M * repunit P q + 1 = 2 ^ (q * P)
  | 0 => by simp
  | q + 1 => by
    rw [repunit_succ]
    calc M * (1 + 2 ^ P * repunit P q) + 1
        = 2 ^ P * (M * repunit P q) + (M + 1) := by ring
      _ = 2 ^ P * (M * repunit P q) + 2 ^ P * 1 := by rw [hM, mul_one]
      _ = 2 ^ P * (M * repunit P q + 1) := by ring
      _ = 2 ^ P * 2 ^ (q * P) := by rw [repunit_geom hM q]
      _ = 2 ^ ((q + 1) * P) := by
          rw [← pow_add]
          congr 1
          ring

theorem valuation_two_pow_mul_odd (a c : ℕ) (hc : Odd c) :
    padicValNat 2 (2 ^ a * c) = a := by
  have hnot : ¬ 2 ∣ c := by rw [Nat.odd_iff] at hc; omega
  have hc0 : c ≠ 0 := by rw [Nat.odd_iff] at hc; omega
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity : 2 ^ a ≠ 0) hc0,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hnot, Nat.add_zero]

theorem T_one_add_two_pow {P c : ℕ} (hP : 3 ≤ P) :
    T (1 + 2 ^ P * c) = 1 + 3 * 2 ^ (P - 2) * c := by
  have he : 2 ^ P = 4 * 2 ^ (P - 2) := by
    calc
      2 ^ P = 2 ^ (2 + (P - 2)) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  have heven : Even (3 * 2 ^ (P - 2) * c) := by
    have hh : 2 ∣ 2 ^ (P - 2) := dvd_pow_self 2 (by omega)
    rw [even_iff_two_dvd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 3) c
  have hy : Odd (1 + 3 * 2 ^ (P - 2) * c) := heven.one_add
  have hr : 3 * (1 + 2 ^ P * c) + 1 = 2 ^ 2 * (1 + 3 * 2 ^ (P - 2) * c) := by
    rw [he]
    ring
  unfold T
  rw [hr, valuation_two_pow_mul_odd _ _ hy, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 2)]

theorem iterate_one_add_two_pow (J : ℕ) {P c : ℕ} (hP : 2 * J < P) :
    T^[J] (1 + 2 ^ P * c) = 1 + 3 ^ J * 2 ^ (P - 2 * J) * c := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hstep := T_one_add_two_pow (c := 3 ^ J * c) (P := P - 2 * J) (by omega)
    have hs : P - 2 * J - 2 = P - 2 * (J + 1) := by omega
    calc
      T (1 + 3 ^ J * 2 ^ (P - 2 * J) * c) =
          T (1 + 2 ^ (P - 2 * J) * (3 ^ J * c)) := by congr 1; ring
      _ = 1 + 3 * 2 ^ (P - 2 * J - 2) * (3 ^ J * c) := hstep
      _ = _ := by rw [hs, pow_succ]; ring

theorem repunit_odd {P m : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m) : Odd (repunit P m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [repunit_succ]
  have he : Even (2 ^ P * repunit P r) := by
    rw [even_iff_two_dvd]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  exact he.one_add

theorem repunit_pred {P m : ℕ} (hm : 1 ≤ m) :
    repunit P m = 1 + 2 ^ P * repunit P (m - 1) := by
  have hh : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hh, repunit_succ]

theorem large_spacing_target_relation {J P Q m l : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hm : 2 ≤ m) (hl : 2 ≤ l) (hlarge : 2 * J < P)
    (he : T^[J] (repunit P m) = repunit Q l) :
    Q = P - 2 * J ∧ 3 ^ J * repunit P (m - 1) = repunit Q (l - 1) := by
  have hpref := iterate_one_add_two_pow J (c := repunit P (m - 1)) hlarge
  rw [← repunit_pred (by omega : 1 ≤ m), he, repunit_pred (by omega : 1 ≤ l)] at hpref
  have hb : 2 ^ (P - 2 * J) * (3 ^ J * repunit P (m - 1)) =
      2 ^ Q * repunit Q (l - 1) := by
    have hh := Nat.add_left_cancel hpref
    calc
      2 ^ (P - 2 * J) * (3 ^ J * repunit P (m - 1)) =
          3 ^ J * 2 ^ (P - 2 * J) * repunit P (m - 1) := by ring
      _ = _ := hh.symm
  have hodd : Odd (3 ^ J * repunit P (m - 1)) :=
    ((by decide : Odd (3 : ℕ)).pow).mul (repunit_odd hP (by omega))
  have hv := congrArg (padicValNat 2) hb
  rw [valuation_two_pow_mul_odd _ _ hodd,
    valuation_two_pow_mul_odd _ _ (repunit_odd hQ (by omega))] at hv
  have hpow : 2 ^ (P - 2 * J) = 2 ^ Q := congrArg (fun a : ℕ => 2 ^ a) hv
  rw [hpow] at hb
  have hrel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos Q) hb
  exact ⟨hv.symm,hrel⟩

theorem repunit_mul (P a b : ℕ) :
    repunit P (a * b) = repunit P a * repunit (a * P) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, repunit_add, ih, repunit_succ']
    rw [show a * b * P = b * (a * P) by ring]
    ring

theorem repunit_dvd_mersenne (P a : ℕ) : repunit P a ∣ 2 ^ (a * P) - 1 := by
  have hg := repunit_geom (P := P) (M := 2 ^ P - 1)
    (Nat.sub_add_cancel (Nat.one_le_pow P 2 (by decide))) a
  have he : 2 ^ (a * P) - 1 = (2 ^ P - 1) * repunit P a := by omega
  rw [he]
  exact dvd_mul_left _ _

theorem repunit_gt_top {P a : ℕ} (ha : 2 ≤ a) :
    2 ^ ((a - 1) * P) < repunit P a := by
  have hp : 0 < repunit P (a - 1) := by
    have hh := le_repunit P (a - 1)
    omega
  have he : a = (a - 1) + 1 := by omega
  rw [he, repunit_succ']
  simpa only [Nat.add_sub_cancel] using Nat.lt_add_of_pos_left hp

/-- The full digit length is forced, even when the exponent is not a multiple of the spacing. -/
theorem full_length_dvd {P a B : ℕ} (hP : 1 ≤ P) (ha : 2 ≤ a)
    (hd : repunit P a ∣ 2 ^ B - 1) : a * P ∣ B := by
  let g := Nat.gcd (a * P) B
  have hg : repunit P a ∣ 2 ^ g - 1 := by
    simpa only [g, Nat.pow_sub_one_gcd_pow_sub_one] using
      Nat.dvd_gcd (repunit_dvd_mersenne P a) hd
  have hdiv : g ∣ a * P := Nat.gcd_dvd_left _ _
  have hpos : 0 < a * P := by positivity
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left B hpos
  have hgle : g ≤ a * P := Nat.le_of_dvd hpos hdiv
  have hge : g = a * P := by
    by_contra he
    have hlt : g < a * P := by omega
    obtain ⟨k,hk⟩ := hdiv
    have hk2 : 2 ≤ k := by
      by_contra hn
      have hk1 : k = 0 ∨ k = 1 := by omega
      rcases hk1 with rfl | rfl <;> simp_all
    have htwo : 2 * g ≤ a * P := by nlinarith
    have hap : 2 * g ≤ 2 * ((a - 1) * P) := by
      have ha' : a ≤ 2 * (a - 1) := by omega
      have hh := Nat.mul_le_mul_right P ha'
      nlinarith
    have hpow : 2 ^ g - 1 < repunit P a := by
      have he := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show g ≤ (a - 1) * P by omega)
      have ht := repunit_gt_top (P := P) ha
      exact lt_of_le_of_lt (Nat.sub_le _ _) (he.trans_lt ht)
    have hnonzero : 0 < 2 ^ g - 1 := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ g by omega)
      norm_num at hh
      omega
    have hsize := Nat.le_of_dvd hnonzero hg
    omega
  rw [← hge]
  exact Nat.gcd_dvd_right _ _

theorem three_pow_ne_two_pow_add_one {m k : ℕ} (hm : 3 ≤ m) : 3 ^ m ≠ 2 ^ k + 1 := by
  intro he
  rcases Nat.even_or_odd m with hev | hod
  · obtain ⟨t, ht⟩ := hev
    have ht2 : 2 ≤ t := by omega
    have ha : 9 ≤ 3 ^ t := by
      simpa only [Nat.reducePow] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ht2
    have hs : (3 ^ t) ^ 2 = 2 ^ k + 1 := by
      rw [← pow_mul, show t * 2 = m by omega]
      exact he
    have hsub : 3 ^ t - 1 + 1 = 3 ^ t := Nat.sub_add_cancel (by omega)
    have hf : (3 ^ t - 1) * (3 ^ t + 1) = 2 ^ k := by nlinarith
    have hd₀ : 3 ^ t - 1 ∣ 2 ^ k := by rw [← hf]; exact dvd_mul_right _ _
    have hd₁ : 3 ^ t + 1 ∣ 2 ^ k := by rw [← hf]; exact dvd_mul_left _ _
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₀
    obtain ⟨s, _, hss⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₁
    have hr2 : 2 ≤ r := by
      by_contra hh
      have hp : 2 ^ r ≤ 2 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (by omega : r ≤ 1)
      omega
    have hs2 : 2 ≤ s := by
      by_contra hh
      have hp : 2 ^ s ≤ 2 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (by omega : s ≤ 1)
      omega
    have hd4₀ : 4 ∣ 3 ^ t - 1 := by rw [hr]; exact pow_dvd_pow 2 hr2
    have hd4₁ : 4 ∣ 3 ^ t + 1 := by rw [hss]; exact pow_dvd_pow 2 hs2
    have hz₀ := Nat.mod_eq_zero_of_dvd hd4₀
    have hz₁ := Nat.mod_eq_zero_of_dvd hd4₁
    omega
  · obtain ⟨t, ht⟩ := hod
    have hmod : 3 ^ m % 8 = 3 := by
      rw [ht, pow_add, pow_mul]
      norm_num [Nat.pow_mod, Nat.mul_mod]
    have h27 : 27 ≤ 3 ^ m := by
      simpa only [Nat.reducePow] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hm
    have hk3 : 3 ≤ k := by
      by_contra hh
      have hp : 2 ^ k ≤ 4 := by
        simpa only [Nat.reducePow] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (by omega : k ≤ 2)
      omega
    have hd8 : 8 ∣ 2 ^ k := pow_dvd_pow 2 hk3
    have hz := Nat.mod_eq_zero_of_dvd hd8
    omega

theorem even_spacing_not_three_power {P a J : ℕ} (hP : 1 ≤ P) (ha : 2 ≤ a)
    (hEven : Even P) : repunit P a ≠ 3 ^ J := by
  intro he
  have hJ : 1 ≤ J := by
    by_contra hh
    have hj0 : J = 0 := by omega
    rw [hj0, pow_zero] at he
    have hl := le_repunit P a
    omega
  have hbase : 2 ^ P % 3 = 1 := by
    obtain ⟨k,hk⟩ := hEven
    rw [show P = 2 * k by omega, pow_mul]
    norm_num [Nat.pow_mod]
  have hmod : ∀ t : ℕ, repunit P t % 3 = t % 3 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [repunit_succ, Nat.add_mod, Nat.mul_mod, hbase, ih]
      omega
  have hd : 3 ∣ a := by
    have hr : 3 ∣ repunit P a := by rw [he]; exact dvd_pow_self 3 (by omega)
    have hz := Nat.mod_eq_zero_of_dvd hr
    rw [hmod] at hz
    exact Nat.dvd_of_mod_eq_zero hz
  obtain ⟨k,hk⟩ := hd
  have hd3 : repunit P 3 ∣ 3 ^ J := by
    rw [← he, hk, repunit_mul]
    exact dvd_mul_right _ _
  obtain ⟨s,_,hss⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd3
  obtain ⟨z,hbaseEq⟩ : ∃ z : ℕ, 2 ^ P = 3 * z + 1 := by
    refine ⟨2 ^ P / 3, ?_⟩
    have hh := Nat.mod_add_div (2 ^ P) 3
    omega
  have hres : repunit P 3 % 9 = 3 := by
    have hr : repunit P 3 = 9 * (z * z + z) + 3 := by
      simp only [repunit, mul_zero, add_zero, mul_one]
      rw [hbaseEq]
      ring
    rw [hr]
    omega
  have hs1 : s ≤ 1 := by
    by_contra hh
    have hd9 : 9 ∣ repunit P 3 := by
      rw [hss]
      exact pow_dvd_pow 3 (show 2 ≤ s by omega)
    have hz := Nat.mod_eq_zero_of_dvd hd9
    omega
  have hsize : repunit P 3 ≤ 3 := by
    rw [hss]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hs1
  have hp2 : 2 ≤ 2 ^ P := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hP
  simp only [repunit, mul_zero, add_zero, mul_one] at hsize
  nlinarith

/-- The only positive powers of 3 that are nontrivial binary repunits are 3 and 9. -/
theorem three_power_repunit {J P a : ℕ} (hJ : 1 ≤ J) (hP : 1 ≤ P)
    (ha : 2 ≤ a) (he : 3 ^ J = repunit P a) :
    (J = 1 ∧ P = 1 ∧ a = 2) ∨ (J = 2 ∧ P = 3 ∧ a = 2) := by
  have hOdd : Odd P := by
    rcases Nat.even_or_odd P with h | h
    · exact False.elim (even_spacing_not_three_power hP ha h he.symm)
    · exact h
  have hbase : 2 ^ P % 3 = 2 := by
    obtain ⟨k,hk⟩ := hOdd
    rw [show P = 2 * k + 1 by omega, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hEven : Even a := by
    rcases Nat.even_or_odd a with h | h
    · exact h
    · obtain ⟨k,hk⟩ := h
      have hdiv : 3 ∣ repunit P (2 * k) := by
        rw [repunit_mul]
        apply dvd_mul_of_dvd_left
        apply Nat.dvd_of_mod_eq_zero
        simp only [repunit, mul_zero, add_zero, mul_one]
        rw [Nat.add_mod, hbase]
      have hmod : repunit P a % 3 = 1 := by
        rw [show a = 2 * k + 1 by omega, repunit_succ, Nat.add_mod, Nat.mul_mod,
          Nat.mod_eq_zero_of_dvd hdiv]
        norm_num
      have hd : 3 ∣ repunit P a := by rw [← he]; exact dvd_pow_self 3 (by omega)
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega
  obtain ⟨k,hk⟩ := hEven
  have haEq : a = 2 * k := by omega
  have hfactor : repunit (2 * P) k ∣ 3 ^ J := by
    rw [he, haEq, repunit_mul]
    exact dvd_mul_left _ _
  have hk1 : k = 1 := by
    have hkpos : 1 ≤ k := by omega
    by_contra hh
    have hk2 : 2 ≤ k := by omega
    obtain ⟨s,_,hss⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hfactor
    exact even_spacing_not_three_power (by omega) hk2 (by exact even_two_mul P) hss
  have ha2 : a = 2 := by omega
  rw [ha2] at he
  have hE : 3 ^ J = 2 ^ P + 1 := by simpa only [repunit, mul_zero, add_zero, mul_one,
    Nat.add_comm] using he
  have hJ2 : J ≤ 2 := by
    by_contra hh
    exact three_pow_ne_two_pow_add_one (by omega) hE
  rcases (show J = 1 ∨ J = 2 by omega) with rfl | rfl
  · left
    have hp : P = 1 := by
      have hh : 2 ^ P = 2 ^ 1 := by norm_num at hE ⊢; omega
      exact Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hh
    exact ⟨rfl,hp,ha2⟩
  · right
    have hp : P = 3 := by
      have hh : 2 ^ P = 2 ^ 3 := by norm_num at hE ⊢; omega
      exact Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hh
    exact ⟨rfl,hp,ha2⟩

/-- If one repunit is a multiple of another, their bases constrain the multiplier. -/
theorem spacing_dvd_of_repunit_multiple {P Q a b c : ℕ} (hP : 1 ≤ P) (ha : 2 ≤ a)
    (he : c * repunit P a = repunit Q b) : 2 ^ P - 1 ∣ c * (2 ^ Q - 1) := by
  have hdR : repunit P a ∣ repunit Q b := by
    refine ⟨c, ?_⟩
    simpa only [Nat.mul_comm] using he.symm
  have hn := full_length_dvd hP ha (hdR.trans (repunit_dvd_mersenne Q b))
  obtain ⟨k,hk⟩ := hn
  have hPgeom := repunit_geom (P := P) (M := 2 ^ P - 1)
    (Nat.sub_add_cancel (Nat.one_le_pow P 2 (by decide))) a
  have hQgeom := repunit_geom (P := Q) (M := 2 ^ Q - 1)
    (Nat.sub_add_cancel (Nat.one_le_pow Q 2 (by decide))) b
  have hNgeom := repunit_geom (P := a * P) (M := 2 ^ (a * P) - 1)
    (Nat.sub_add_cancel (Nat.one_le_pow (a * P) 2 (by decide))) k
  rw [show k * (a * P) = b * Q by nlinarith [hk]] at hNgeom
  have hRpos : 0 < repunit P a := by have hh := le_repunit P a; omega
  have hc : c * (2 ^ Q - 1) = (2 ^ P - 1) * repunit (a * P) k := by
    apply Nat.eq_of_mul_eq_mul_left hRpos
    have hpSub : 2 ^ (a * P) - 1 = (2 ^ P - 1) * repunit P a := by omega
    rw [hpSub] at hNgeom
    rw [← he] at hQgeom
    nlinarith only [hQgeom, hNgeom]
  exact ⟨repunit (a * P) k, hc⟩

/-- Multiplication by a power of 3 can decrease the spacing only from 2 to 1 or 6 to 3. -/
theorem drop_spacing_of_three_power_multiple {J P Q a b : ℕ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (ha : 2 ≤ a) (hQP : Q < P)
    (he : 3 ^ J * repunit P a = repunit Q b) :
    (P = 2 ∧ Q = 1) ∨ (P = 6 ∧ Q = 3) := by
  let g := Nat.gcd P Q
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left Q (by omega : 0 < P)
  have hgQ : g ≤ Q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right P Q)
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left P Q
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right P Q
  change P = g * s at hs
  change Q = g * t at ht
  have hs2 : 2 ≤ s := by
    by_contra hh
    rcases (show s = 0 ∨ s = 1 by omega) with h | h <;> rw [h] at hs <;> omega
  have ht1 : 1 ≤ t := by
    by_contra hh
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.mul_zero] at ht
    omega
  have hDpos : 0 < 2 ^ g - 1 := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hgp
    norm_num at hh
    omega
  have hD : 2 ^ g - 1 + 1 = 2 ^ g :=
    Nat.sub_add_cancel (Nat.one_le_pow g 2 (by decide))
  have hDP : 2 ^ P - 1 = (2 ^ g - 1) * repunit g s := by
    have hh := repunit_geom hD s
    rw [show s * g = P by nlinarith [hs]] at hh
    omega
  have hDQ : 2 ^ Q - 1 = (2 ^ g - 1) * repunit g t := by
    have hh := repunit_geom hD t
    rw [show t * g = Q by nlinarith [ht]] at hh
    omega
  have hcop : Nat.Coprime (repunit g s) (repunit g t) := by
    change Nat.gcd (repunit g s) (repunit g t) = 1
    have hh := Nat.pow_sub_one_gcd_pow_sub_one 2 P Q
    change Nat.gcd (2 ^ P - 1) (2 ^ Q - 1) = 2 ^ g - 1 at hh
    rw [hDP, hDQ, Nat.gcd_mul_left] at hh
    apply Nat.eq_of_mul_eq_mul_left hDpos
    simpa only [Nat.mul_one] using hh
  obtain ⟨r,hr⟩ := spacing_dvd_of_repunit_multiple hP ha he
  have hd : repunit g s ∣ 3 ^ J * repunit g t := by
    refine ⟨r, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hDpos
    calc
      (2 ^ g - 1) * (3 ^ J * repunit g t) = 3 ^ J * (2 ^ Q - 1) := by
        rw [hDQ]; ring
      _ = (2 ^ P - 1) * r := hr
      _ = (2 ^ g - 1) * (repunit g s * r) := by rw [hDP]; ring
  have hd3 : repunit g s ∣ 3 ^ J :=
    hcop.dvd_mul_left.mp (by simpa only [Nat.mul_comm] using hd)
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd3
  have hu1 : 1 ≤ u := by
    by_contra hh
    have hu0 : u = 0 := by omega
    rw [hu0, pow_zero] at hu
    have hl := le_repunit g s
    omega
  rcases three_power_repunit hu1 hgp hs2 hu.symm with h | h
  · left
    obtain ⟨_,hg,hs2⟩ := h
    rw [hg,hs2] at hs
    norm_num at hs
    exact ⟨hs, by omega⟩
  · right
    obtain ⟨_,hg,hs2⟩ := h
    rw [hg,hs2] at hs
    norm_num at hs
    rw [hg] at ht
    exact ⟨hs, by omega⟩

theorem large_spacing_return {J P Q m l : ℕ} (hJ : 1 ≤ J) (hP : 1 ≤ P)
    (hQ : 1 ≤ Q) (hm : 2 ≤ m) (hl : 2 ≤ l) (hlarge : 2 * J < P)
    (he : T^[J] (repunit P m) = repunit Q l) :
    (J = 1 ∧ P = 3 ∧ Q = 1 ∧ m = 2 ∧ l = 3) ∨
      (J = 2 ∧ P = 7 ∧ Q = 3 ∧ m = 2 ∧ l = 3) := by
  obtain ⟨hq,hrel⟩ := large_spacing_target_relation hP hQ hm hl hlarge he
  have hm2 : m = 2 := by
    by_contra hh
    have hma : 2 ≤ m - 1 := by omega
    rcases drop_spacing_of_three_power_multiple hP hQ hma (by omega : Q < P) hrel with
      ⟨hp,hq'⟩ | ⟨hp,hq'⟩ <;> omega
  subst m
  simp only [repunit, mul_zero, add_zero, mul_one] at hrel
  have hl3 : 2 ≤ l - 1 := by
    by_contra hh
    have hl2 : l = 2 := by omega
    rw [hl2] at hrel
    norm_num [repunit] at hrel
    have h3 : 3 ≤ 3 ^ J := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hJ
    omega
  rcases three_power_repunit hJ hQ hl3 hrel with ⟨hj,hq',hl'⟩ | ⟨hj,hq',hl'⟩
  · left; exact ⟨hj, by omega, hq', rfl, by omega⟩
  · right; exact ⟨hj, by omega, hq', rfl, by omega⟩

theorem classification : Claim := by
  intro x y n
  constructor
  · rintro ⟨hn, he, P, Q, m, l, hP, hQ, hm, hl, rfl, rfl, hgap⟩
    rcases large_spacing_return hn hP hQ hm hl (by omega) he with
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide +kernel
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨by decide, by decide +kernel, 3, 1, 2, 3, by decide +kernel⟩
    · refine ⟨by decide, ?_, 7, 3, 2, 3, by decide +kernel⟩
      change T (T 129) = 73
      rw [show T 129 = 97 by decide +kernel]
      decide +kernel

#print axioms classification

end Collatz.EquallySpacedOnes
