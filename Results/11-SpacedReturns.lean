/-
Take n steps of the odd Collatz map. Suppose the first and last terms each have at least two 1s in binary, all equally spaced.

For n ≥ 3, each of the n+1 terms has at most n² bits.

For n = 1 to 13, the exact counts of possible starts are
2, 3, 2, 2, 6, 0, 4, 1, 2, 2, 0, 9, 0.

---

The spacing and the number of 1s may differ between the endpoints.
There is no condition on intermediate terms. For positive odd x,
obtain T(x) by halving 3x + 1 until it is odd.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz.SpacedReturns
set_option autoImplicit false

def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- The Syracuse map on positive odd integers. See T. Tao,
“Almost all orbits of the Collatz map attain almost bounded values”,
eq. (1.1), https://arxiv.org/pdf/1909.03562#page=4. -/
def T (x : ℕ) : ℕ := oddPart (3 * x + 1)

/-- For P, m ≥ 1, the m binary 1s occupy positions 0, P, …, (m−1)P.
There are P−1 zeros between consecutive 1s. -/
def repunit (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + 2 ^ P * repunit P i

def EquallySpaced (x : ℕ) : Prop :=
  ∃ P m : ℕ, 1 ≤ P ∧ 2 ≤ m ∧ x = repunit P m

def Starts (n x : ℕ) : Prop := EquallySpaced x ∧ EquallySpaced (T^[n] x)

def BitBound : Prop :=
  ∀ n x : ℕ, 3 ≤ n → Starts n x → ∀ i ≤ n, T^[i] x < 2 ^ (n ^ 2)

def Count (n c : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x, x ∈ s ↔ Starts n x) ∧ s.card = c

def ExactCounts : Prop :=
  Count 1 2 ∧ Count 2 3 ∧ Count 3 2 ∧ Count 4 2 ∧ Count 5 6 ∧ Count 6 0 ∧
  Count 7 4 ∧ Count 8 1 ∧ Count 9 2 ∧ Count 10 2 ∧ Count 11 0 ∧ Count 12 9 ∧ Count 13 0

end Collatz.SpacedReturns

/-! ## Proofs -/

namespace Collatz.SpacedReturns
set_option autoImplicit false

theorem two_dvd_iff {a n : ℕ} (ha : a ≠ 0) : 2 ^ n ∣ a ↔ n ≤ padicValNat 2 a := by
  rw [Nat.padicValNat_def, multiplicity_dvd_iff_le ha]

theorem oddPart_eq_ordCompl (n : ℕ) : oddPart n = ordCompl[2] n := by
  rw [oddPart, Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [oddPart_eq_ordCompl, Nat.odd_iff]
  have h2 := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

theorem oddPart_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  have h2 : ¬ 2 ∣ n := by rw [Nat.odd_iff] at hn; omega
  rw [oddPart, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h2, pow_zero, Nat.div_one]

theorem oddPart_two_pow_mul (k n : ℕ) : oddPart (2 ^ k * n) = oddPart n := by
  rw [oddPart_eq_ordCompl, oddPart_eq_ordCompl, Nat.ordCompl_mul]
  have h1 : ordCompl[2] (2 ^ k) = 1 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.div_self (Nat.two_pow_pos k)]
  rw [h1, one_mul]

theorem two_pow_padicValNat_mul_oddPart (n : ℕ) :
    2 ^ padicValNat 2 n * oddPart n = n := by
  rw [oddPart_eq_ordCompl, Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact Nat.ordProj_mul_ordCompl_eq_self n 2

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
  rw [hr, oddPart_two_pow_mul, oddPart_of_odd hy]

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

theorem repunit_one_mod {P Q m : ℕ} (hQP : Q ≤ P) (hm : 1 ≤ m) :
    repunit P m ≡ 1 [MOD 2 ^ Q] := by
  rw [repunit_pred hm]
  have hd : 2 ^ Q ∣ 2 ^ P * repunit P (m - 1) :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 hQP) _
  simpa only [Nat.add_zero] using hd.modEq_zero_nat.add_left 1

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

/-- The source spacing bound is independent of both loop counts and the target spacing. -/
theorem source_spacing_bound {J P Q m l : ℕ} (hJ : 0 < J) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hm : 2 ≤ m) (hl : 2 ≤ l) (he : T^[J] (repunit P m) = repunit Q l) :
    P ≤ 2 * J + padicValNat 2 (3 ^ J - 1) := by
  by_cases hsmall : P ≤ 2 * J
  · omega
  have hlarge : 2 * J < P := by omega
  obtain ⟨hq,hrel⟩ := large_spacing_target_relation hP hQ hm hl hlarge he
  have hv := hq.symm
  have hleft : 3 ^ J * repunit P (m - 1) ≡ 3 ^ J [MOD 2 ^ Q] := by
    simpa only [mul_one] using (repunit_one_mod (by omega : Q ≤ P) (by omega : 1 ≤ m - 1)).mul_left
      (3 ^ J)
  have hright := repunit_one_mod (le_rfl : Q ≤ Q) (by omega : 1 ≤ l - 1)
  rw [← hrel] at hright
  have hd : 2 ^ Q ∣ 3 ^ J - 1 := (hleft.symm.trans hright).symm.dvd'
  have h3 : 3 ≤ 3 ^ J := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hJ
  have hle := (two_dvd_iff (by omega : 3 ^ J - 1 ≠ 0)).mp hd
  omega

theorem repunit_one_eq (m : ℕ) : repunit 1 m = 2 ^ m - 1 := by
  have hh := repunit_geom (P := 1) (M := 1) (by decide) m
  simp only [one_mul, mul_one] at hh
  omega

theorem T_two_mul_sub_one {N : ℕ} (hN : 0 < N) (hev : Even N) :
    T (2 * N - 1) = 3 * N - 1 := by
  have hy : Odd (3 * N - 1) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hev
    omega
  have hr : 3 * (2 * N - 1) + 1 = 2 * (3 * N - 1) := by omega
  unfold T
  rw [hr]
  change oddPart (2 ^ 1 * (3 * N - 1)) = 3 * N - 1
  rw [oddPart_two_pow_mul, oddPart_of_odd hy]

theorem iterate_mersenne (J : ℕ) {m : ℕ} (hm : J + 1 ≤ m) :
    T^[J] (2 ^ m - 1) = 3 ^ J * 2 ^ (m - J) - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    let N := 3 ^ J * 2 ^ (m - J - 1)
    have hN : 0 < N := by dsimp [N]; positivity
    have hev : Even N := by
      rw [even_iff_two_dvd]
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    have hpow : 2 ^ (m - J) = 2 * 2 ^ (m - J - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have he : 3 ^ J * 2 ^ (m - J) = 2 * N := by dsimp [N]; rw [hpow]; ring
    rw [he, T_two_mul_sub_one hN hev]
    have hs : m - J - 1 = m - (J + 1) := by omega
    congr 1
    dsimp [N]
    rw [hs, pow_succ]
    ring

theorem period_one_source_loop_lt {J Q m l : ℕ} (hJ : 0 < J) (hQ : 1 ≤ Q)
    (he : T^[J] (repunit 1 m) = repunit Q l) : m < J + 2 := by
  by_contra hh
  have hm : J + 2 ≤ m := by omega
  rw [repunit_one_eq, iterate_mersenne J (by omega)] at he
  have hd : 4 ∣ 3 ^ J * 2 ^ (m - J) := dvd_mul_of_dvd_right
    (show 4 ∣ 2 ^ (m - J) from pow_dvd_pow 2 (by omega : 2 ≤ m - J)) _
  have hp : 0 < 3 ^ J * 2 ^ (m - J) := by positivity
  have hy : (3 ^ J * 2 ^ (m - J) - 1) % 4 = 3 := by
    have hh := Nat.mod_eq_zero_of_dvd hd
    omega
  have hl : 1 ≤ l := by
    by_contra hh
    have hl0 : l = 0 := by omega
    rw [hl0, repunit_zero] at he
    omega
  have hQ1 : Q = 1 := by
    by_contra hh
    have hmod := repunit_one_mod (by omega : 2 ≤ Q) hl
    change repunit Q l % 4 = 1 at hmod
    rw [← he] at hmod
    omega
  subst Q
  rw [repunit_one_eq] at he
  have hpow : 3 ^ J * 2 ^ (m - J) = 2 ^ l := by
    have hh : 0 < 2 ^ l := by positivity
    omega
  have hthree : 3 ∣ 2 ^ l := by
    rw [← hpow]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  have hn := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hthree
  norm_num at hn

theorem period_two {J : ℕ} (hJ : 0 < J) (m : ℕ) :
    T^[J] (repunit 2 m) = 1 := by
  have h : T (repunit 2 m) = 1 := by
    unfold T
    rw [repunit_geom (P := 2) (M := 3) (by decide) m, ← Nat.mul_one (2 ^ (m * 2)),
      oddPart_two_pow_mul, oddPart_of_odd odd_one]
  rw [show J = J - 1 + 1 by omega, Function.iterate_succ_apply, h]
  exact Function.iterate_fixed (show T 1 = 1 by decide +kernel) _

theorem three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rcases ih with h | h
    · right
      rw [pow_succ, Nat.mul_mod, h]
    · left
      rw [pow_succ, Nat.mul_mod, h]

theorem spacing_not_dvd_three_pow {P : ℕ} (hP : 3 ≤ P) (J : ℕ) :
    ¬ (2 ^ P - 1) ∣ 3 ^ J := by
  intro hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  have heq : 3 ^ k + 1 = 2 ^ P := by rw [← hk]; exact Nat.sub_add_cancel Nat.one_le_two_pow
  have hmod : 2 ^ P % 8 = 0 := Nat.mod_eq_zero_of_dvd
    (show 8 ∣ 2 ^ P from pow_dvd_pow 2 hP)
  have hh := congrArg (fun n : ℕ => n % 8) heq
  rw [Nat.add_mod, hmod] at hh
  rcases three_pow_mod_eight k with h | h <;> rw [h] at hh <;> norm_num at hh

theorem spacing_not_dvd_tail_coefficient {P : ℕ} (hP : 3 ≤ P) (J e : ℕ) :
    ¬ (2 ^ P - 1) ∣ 3 ^ J * 2 ^ e := by
  have hD : (2 ^ P - 1) + 1 = 2 ^ P := Nat.sub_add_cancel Nat.one_le_two_pow
  have htwo : 2 ∣ 2 ^ P := dvd_pow_self 2 (by omega)
  have hnot : ¬ 2 ∣ 2 ^ P - 1 := by omega
  have hcop := (Nat.prime_two.coprime_iff_not_dvd).mpr hnot
  have hcope := (Nat.Coprime.pow_left e hcop).symm
  intro hd
  exact spacing_not_dvd_three_pow hP J ((hcope.dvd_mul_right).mp hd)

theorem power_offset_exponent_lt {P D E B C r l Q : ℕ} (hP : 1 ≤ P)
    (hD : D + 1 = 2 ^ P) (hE : 1 ≤ E) (hB : 1 ≤ B) (hC : 0 < C)
    (he : E * B * 2 ^ (r) + C = D * 2 ^ (l * Q)) :
    r < padicValNat 2 C + P := by
  let k := padicValNat 2 C
  by_contra hn
  have hr : k + P ≤ r := by omega
  have hr' : k + 1 ≤ r := by omega
  have hEB : 1 ≤ E * B := by nlinarith
  have hleft : 2 ^ (r) ≤ E * B * 2 ^ (r) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (r)) hEB
  have hl : k + 1 ≤ l * Q := by
    by_contra hh
    have hl' : l * Q ≤ k := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl'
    have hright : D * 2 ^ (l * Q) ≤ D * 2 ^ k := Nat.mul_le_mul_left D hpow
    have hsmall : D * 2 ^ k < 2 ^ (k + P) := by
      rw [pow_add]
      have hh := Nat.mul_lt_mul_of_pos_right (show D < 2 ^ P by omega) (Nat.two_pow_pos k)
      simpa only [Nat.mul_comm] using hh
    have hlarge := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    omega
  have hdivLeft : 2 ^ (k + 1) ∣ E * B * 2 ^ (r) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 hr') _
  have hdivRight : 2 ^ (k + 1) ∣ D * 2 ^ (l * Q) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 hl) _
  have hdivC : 2 ^ (k + 1) ∣ C := by
    apply (Nat.dvd_add_right hdivLeft).mp
    rw [he]
    exact hdivRight
  have hv := (two_dvd_iff (Nat.ne_of_gt hC)).mp hdivC
  dsimp [k] at hv
  omega

/-- Once the initial k steps have removed exactly 2k factors of two,
the remaining term after multiplication by D is positive and below D. -/
theorem initial_difference {P k m D : ℕ} (hk : 1 ≤ k) (hp : 2*k < P)
    (hm : 2 ≤ m) (hD : D + 1 = 2^P) :
    ∃ d : ℕ, 0 < d ∧ d < D ∧
      D * T^[k] (repunit P m) = 3^k * 2^(m*P - 2*k) + d := by
  let b := 3^k * 2^(P - 2*k)
  have h3 : 3^k < (4 : ℕ)^k := Nat.pow_lt_pow_left (by decide) (by omega)
  have hb : b < D := by
    have he : 2^P = 4^k * 2^(P - 2*k) := by
      rw [show (4 : ℕ) = 2^2 from rfl, ← pow_mul, ← pow_add, Nat.add_sub_of_le hp.le]
    have ht : 2 ≤ 2^(P - 2*k) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ P - 2*k)
    have hl := Nat.mul_le_mul_right (2^(P - 2*k)) (Nat.succ_le_of_lt h3)
    rw [Nat.succ_mul] at hl
    dsimp [b]
    omega
  refine ⟨D-b, by omega, Nat.sub_lt (by omega) (by dsimp [b]; positivity), ?_⟩
  rw [repunit_pred (by omega : 1 ≤ m), iterate_one_add_two_pow k hp]
  have he : m*P - 2*k = (P-2*k) + (m-1)*P := by
    have hh : m*P = P + (m-1)*P := by rw [add_comm P, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  rw [he,pow_add,← repunit_geom hD]
  change D * (1 + b * repunit P (m - 1)) = _
  have hdb : D - b + b = D := Nat.sub_add_cancel hb.le
  rw [← mul_assoc (3^k)]
  change _ = b * _ + (D-b)
  nlinarith only [hdb]

/-- If enough binary positions remain, the next division count is read
from 3d+D. The odd factor D does not change that count. -/
theorem difference_step {D x d S t a : ℕ} (ho : Odd D)
    (hx : D*x = a * 2^(t-S) + d) (hd : 0 < d)
    (ht : S + padicValNat 2 (3*d+D) < t) :
    D * T x = (a*3) * 2^(t-(S + padicValNat 2 (3*d+D))) + oddPart (3*d+D) := by
  let v := padicValNat 2 (3*d+D)
  let u := t-(S+v)
  let z := (a*3)*2^u + oddPart (3*d+D)
  have hu : 1 ≤ u := by dsimp [u,v]; omega
  have he : D * (3*x+1) = 2^v * z := by
    have hp : 2^(t-S) = 2^v * 2^u := by
      rw [← pow_add, show v + u = t-S by dsimp [u]; omega]
    rw [hp] at hx
    dsimp only [z]
    rw [mul_add (2^v), show 2^v * oddPart (3*d+D) = 3*d+D from two_pow_padicValNat_mul_oddPart _]
    nlinarith only [hx]
  have hz : Odd z := by
    have hev : Even (a*3*2^u) := even_iff_two_dvd.mpr
      (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _)
    exact hev.add_odd (oddPart_odd (by omega))
  have hv : padicValNat 2 (3*x+1) = v := by
    have h := congrArg (padicValNat 2) he
    rw [valuation_two_pow_mul_odd _ _ hz, Nat.padicValNat_def,
      Nat.multiplicity_mul ho.pos.ne' (by omega),
      multiplicity_eq_zero_of_not_dvd (Odd.not_two_dvd_nat ho), zero_add,
      ← Nat.padicValNat_def] at h
    exact h
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v)
  change 2^v * (D * oddPart (3*x+1)) = 2^v * z
  rw [mul_left_comm, ← he]
  exact congrArg (D * ·) (hv ▸ two_pow_padicValNat_mul_oddPart (3*x+1))

/-- Control the product 2^S d at once. This avoids rounding the
number of removed bits up to a whole number of spacings at each step. -/
theorem difference_budget {P k m D : ℕ} (hk : 1 ≤ k) (hp : 2*k < P)
    (hm : 2 ≤ m) (hD : D + 1 = 2^P) (j : ℕ) :
    ∃ S d : ℕ, 0 < d ∧ d < 2^(P + 2*j) ∧
      2^S * d < 2^(2*k + P + (P+1)*j) ∧
      (S < m*P → D * T^[k+j] (repunit P m) = 3^(k+j) * 2^(m*P-S) + d) := by
  induction j with
  | zero =>
    obtain ⟨d,hd,hlt,he⟩ := initial_difference hk hp hm hD
    refine ⟨2*k,d,hd,by simpa using (show d < 2^P by omega),?_,fun _ => he⟩
    rw [mul_zero,add_zero,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  | succ j ih =>
    obtain ⟨S,d,hd,hdlt,hprod,hstep⟩ := ih
    let v := padicValNat 2 (3*d+D)
    let y := oddPart (3*d+D)
    have hy : 0 < y := (oddPart_odd (show 3*d+D ≠ 0 by omega)).pos
    have he : 2^v * y = 3*d+D := two_pow_padicValNat_mul_oddPart _
    refine ⟨S+v,y,hy,?_,?_,?_⟩
    · have hl := Nat.le_mul_of_pos_left y (Nat.two_pow_pos v)
      have hl' := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : P ≤ P + 2*j)
      rw [show P + 2*(j+1) = (P+2*j)+2 by omega, pow_add]
      norm_num
      omega
    · have h2 : 2 ≤ 2^P := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ P)
      have hsmall : 3*d+D ≤ d * 2^(P+1) := by
        rw [pow_succ]
        nlinarith [Nat.mul_le_mul_left d (show 3+D ≤ 2^P*2 by omega),
          Nat.le_mul_of_pos_left D hd]
      rw [Nat.mul_succ (P+1), ← add_assoc, pow_add _ (2*k+P+(P+1)*j), pow_add _ S,
        mul_assoc, he]
      exact (Nat.mul_le_mul_left _ hsmall).trans_lt (by
        rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hprod (Nat.two_pow_pos _))
    · intro ht
      have ho : Odd D := by
        have h2 : 2 ∣ 2^P := dvd_pow_self _ (by omega)
        rw [Nat.odd_iff]; omega
      rw [← add_assoc, Function.iterate_succ_apply', pow_succ (3 : ℕ)]
      exact difference_step ho (hstep (by omega)) hd ht

/-- Beyond the cutoff, the target spacing must be below N. Clearing the
two geometric sums then gives a positive offset with too few factors of two. -/
theorem difference_cutoff {n m P Q l D S d A N : ℕ}
    (hp : 3 ≤ P) (hq : 1 ≤ Q) (hl : 2 ≤ l)
    (hD : D + 1 = 2^P) (hDN : D < 2^N)
    (hd : 0 < d) (hdN : d < 2^N) (hA : 2^S*d < 2^A)
    (he : S < m*P → D * repunit Q l = 3^n * 2^(m*P-S) + d) :
    m*P < A + N + P := by
  by_contra hh
  have hS : S < A := by
    by_contra h
    have h₂ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : A ≤ S)
    have h₃ := Nat.le_mul_of_pos_right (2^S) hd
    omega
  let t := m*P-S
  have ht : N ≤ t := by dsimp [t]; omega
  have hx : D * repunit Q l = 3^n * 2^t + d := he (by omega)
  have hQ : Q < N := by
    by_contra h
    have hmod : D * repunit Q l ≡ D [MOD 2^N] := by
      simpa using (repunit_one_mod (by omega : N ≤ Q) (by omega : 1 ≤ l)).mul_left D
    have hz : 2^N ∣ 3^n * 2^t := dvd_mul_of_dvd_right (pow_dvd_pow 2 ht) _
    have heq : d = D := by
      rw [hx] at hmod
      change (3^n * 2^t + d) % 2^N = D % 2^N at hmod
      simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hz, Nat.zero_add, Nat.mod_eq_of_lt hdN,
        Nat.mod_eq_of_lt hDN] using hmod
    rw [heq] at hx
    have hdiv : D ∣ 3^n * 2^t :=
      (Nat.dvd_add_left (dvd_refl D)).mp (by rw [← hx]; exact dvd_mul_right _ _)
    exact spacing_not_dvd_tail_coefficient hp n t (by rwa [show 2^P-1 = D by omega])
  let E := 2^Q-1
  let C := d*E + D
  have hE : E+1 = 2^Q := Nat.sub_add_cancel Nat.one_le_two_pow
  have hepos : 1 ≤ E := by
    have hh : 2 ≤ 2^Q := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq
    omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hclear : E * 3^n * 2^t + C = D * 2^(l*Q) := by
    rw [← repunit_geom hE]
    dsimp [C]
    nlinarith only [congrArg (E * ·) hx]
  have hb := power_offset_exponent_lt (by omega : 1 ≤ P) hD hepos
    (Nat.one_le_pow n 3 (by decide)) hC hclear
  have hsmall : C < d * 2^(N+1) := by
    have hE' := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hQ.le
    have h₁ := Nat.mul_le_mul_left d (show E ≤ 2^N by omega)
    have h₂ := Nat.le_mul_of_pos_left (2^N) hd
    dsimp [C]
    rw [pow_succ,← mul_assoc]
    omega
  have hbig : 2^S*C < 2^(A+(N+1)) := by
    rw [pow_add]
    refine (Nat.mul_lt_mul_of_pos_left hsmall (Nat.two_pow_pos S)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hA (Nat.two_pow_pos _)
  have hv : 2^(S + padicValNat 2 C) ≤ 2^S*C := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hC ((two_dvd_iff hC.ne').mpr le_rfl))
  have hlt : S + padicValNat 2 C < A + (N+1) := by
    by_contra! hh
    exact (hv.trans_lt hbig).not_ge (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hh)
  dsimp [t] at hb
  omega

def budget (n P : ℕ) : ℕ :=
  let k := min n ((P-1)/2)
  2*k + P + (P+1)*(n-k) + (P + 2*(n-k))

theorem budget_bound {n m P Q l : ℕ} (hn : 0 < n) (hp : 3 ≤ P) (hm : 2 ≤ m)
    (hq : 1 ≤ Q) (hl : 2 ≤ l) (h : T^[n] (repunit P m) = repunit Q l) :
    m*P < budget n P + P := by
  let k := min n ((P-1)/2)
  let D := 2^P-1
  have hD : D+1 = 2^P := Nat.sub_add_cancel Nat.one_le_two_pow
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkp : 2*k < P := by dsimp [k]; omega
  have hk' : k + (n-k) = n := by dsimp [k]; omega
  obtain ⟨S,d,hd,hdN,hA,he⟩ := difference_budget hk hkp hm hD (n-k)
  rw [hk', h] at he
  have hDN : D < 2^(P + 2*(n-k)) :=
    (show D < 2^P by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact difference_cutoff hp hq hl hD hDN hd hdN hA he

def spacingCheck (P : ℕ) : ℕ → ℕ → Bool
  | 0,n => decide (n = 0)
  | fuel + 1,n => if n = 0 then true else decide (n % 2 ^ P = 1) && spacingCheck P fuel (n / 2 ^ P)

theorem spacingCheck_sound {P fuel n : ℕ} (h : spacingCheck P fuel n = true) :
    ∃ m, n = repunit P m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa only [spacingCheck,decide_eq_true_eq] using h
    exact ⟨0,by simpa only [repunit_zero] using hn⟩
  | succ fuel ih =>
    by_cases hn : n = 0
    · exact ⟨0,by simpa only [repunit_zero] using hn⟩
    have hh : n % 2 ^ P = 1 ∧ spacingCheck P fuel (n / 2 ^ P) = true := by
      simpa only [spacingCheck,ite_eq_right hn,Bool.and_eq_true,decide_eq_true_eq] using h
    obtain ⟨m,hm⟩ := ih hh.2
    refine ⟨m + 1,?_⟩
    rw [repunit_succ,← hm]
    have hd := Nat.mod_add_div n (2 ^ P)
    omega

theorem spacingCheck_complete {P fuel m : ℕ} (hP : 1 ≤ P) (hm : m ≤ fuel) :
    spacingCheck P fuel (repunit P m) = true := by
  have hrad : 1 < 2 ^ P := by
    have hh := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hP
    norm_num only [pow_one] at hh
    omega
  induction fuel generalizing m with
  | zero =>
    have hz : m = 0 := by omega
    subst m
    rfl
  | succ fuel ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [repunit_succ]
      have hn : 1 + 2 ^ P * repunit P m ≠ 0 := by omega
      simp only [spacingCheck,ite_eq_right hn,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · simp only [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_eq_of_lt hrad]
      · have hd : (1 + 2 ^ P * repunit P m) / 2 ^ P = repunit P m := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos P),Nat.div_eq_of_lt hrad,Nat.zero_add]
        rw [hd]
        exact ih (by omega)

/-- A nonterminal repunit's first nonzero binary gap uniquely determines its spacing. -/
theorem repunit_spacing_valuation {P m : ℕ} (hP : 1 ≤ P) (hm : 2 ≤ m) :
    padicValNat 2 (repunit P m - 1) = P := by
  rw [repunit_pred (by omega : 1 ≤ m)]
  have hh : 1 + 2 ^ P * repunit P (m - 1) - 1 = 2 ^ P * repunit P (m - 1) := by omega
  rw [hh,valuation_two_pow_mul_odd _ _ (repunit_odd hP (by omega))]

def check (x : ℕ) : Bool :=
  let P := padicValNat 2 (x-1)
  decide (2 ≤ x ∧ 1 ≤ P) && spacingCheck P x x

theorem check_iff (x : ℕ) : check x = true ↔ EquallySpaced x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hP⟩,hc⟩
    obtain ⟨m,he⟩ := spacingCheck_sound hc
    refine ⟨_,m,hP,?_,he⟩
    by_contra hh
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
      simp [repunit] at he <;> omega
  · rintro ⟨P,m,hP,hm,rfl⟩
    rw [repunit_spacing_valuation hP hm]
    exact ⟨⟨hm.trans (le_repunit P m),hP⟩, spacingCheck_complete hP (le_repunit P m)⟩

def maxLength (n P : ℕ) : ℕ :=
  if P = 1 then n+1 else if P = 2 then 0 else (budget n P + P - 1) / P

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2*n + padicValNat 2 (3^n-1) + 1)).biUnion fun P =>
    ((Finset.range (maxLength n P + 1)).filter fun m => 1 ≤ P ∧ 2 ≤ m).image (P,·)

def catalogue (n : ℕ) : Finset ℕ :=
  ((pairs n).image fun p => repunit p.1 p.2).filter fun x => check (T^[n] x) = true

theorem catalogue_iff {n : ℕ} (hn : 0 < n) (x : ℕ) :
    x ∈ catalogue n ↔ Starts n x := by
  constructor
  · intro hx
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨P,m⟩,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨P',_,hh⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨m',hm',he⟩ := Finset.mem_image.mp hh
    have hPP : P' = P := congrArg Prod.fst he
    have hmm : m' = m := congrArg Prod.snd he
    subst P'
    subst m'
    obtain ⟨_,hP,hm⟩ := Finset.mem_filter.mp hm'
    exact ⟨⟨P,m,hP,hm,rfl⟩,(check_iff _).mp ht⟩
  · rintro ⟨⟨P,m,hP,hm,rfl⟩,ht⟩
    obtain ⟨Q,l,hQ,hl,he⟩ := ht
    have hp := source_spacing_bound hn hP hQ hm hl he
    have hb : m ≤ maxLength n P := by
      by_cases h1 : P = 1
      · subst P
        have hh := period_one_source_loop_lt hn hQ he
        change m ≤ n+1
        omega
      by_cases h2 : P = 2
      · subst P
        rw [period_two hn] at he
        have hh := le_repunit Q l
        omega
      rw [maxLength, ite_eq_right h1, ite_eq_right h2]
      have hh := budget_bound hn (by omega : 3 ≤ P) hm hQ hl he
      exact (Nat.le_div_iff_mul_le (by omega : 0 < P)).mpr (by omega)
    apply Finset.mem_filter.mpr
    refine ⟨?_,(check_iff _).mpr ⟨Q,l,hQ,hl,he⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨(P,m),?_,rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨P,Finset.mem_range.mpr (by omega),?_⟩
    apply Finset.mem_image.mpr
    exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hP,hm⟩,rfl⟩

theorem exponent_bound {n P : ℕ} (hn : 14 ≤ n) (hp : 3 ≤ P) (h : P < 4*n) :
    budget n P + n ≤ n^2 := by
  let k := min n ((P-1)/2)
  have hk : k ≤ n := min_le_left _ _
  change 2*k + P + (P+1)*(n-k) + (P + 2*(n-k)) + n ≤ n^2
  by_cases he : k = n
  · rw [he, Nat.sub_self, mul_zero, mul_zero]
    nlinarith
  have hP : P ≤ 2*k+2 := by dsimp [k] at *; omega
  have hmul := Nat.mul_le_mul_right (n-k) (show P+1 ≤ 2*k+3 by omega)
  let j := n-k
  have hj : n = k+j := by dsimp [j]; omega
  change 2*k + P + (P+1)*j + (P + 2*j) + n ≤ n^2
  change (P+1)*j ≤ (2*k+3)*j at hmul
  rw [hj] at hn ⊢
  have hsq : 2*k*j + 2*k ≤ k^2+j^2+2*j+1 := by
    have hsq := sq_nonneg ((k : ℤ) - j - 1)
    zify
    nlinarith
  nlinarith [Nat.mul_le_mul_left (k+j) hn]

theorem repunit_bits {P m : ℕ} (hp : 1 ≤ P) (hm : 1 ≤ m) :
    repunit P m < 2^((m-1)*P + 1) := by
  obtain ⟨a,rfl⟩ : ∃ a, m = a+1 := ⟨m-1,by omega⟩
  rw [repunit_succ', Nat.add_sub_cancel, pow_succ]
  have hD : 2^P-1+1 = 2^P := Nat.sub_add_cancel Nat.one_le_two_pow
  have he := repunit_geom hD a
  have h2 : 2 ≤ 2^P := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hp
  have hsmall := Nat.le_mul_of_pos_left (repunit P a) (show 0 < 2^P-1 by omega)
  omega

theorem large_bound {n x : ℕ} (hn : 14 ≤ n) (hx : Starts n x) : x < 2^(n^2-n) := by
  obtain ⟨⟨P,m,hP,hm,rfl⟩,Q,l,hQ,hl,he⟩ := hx
  refine (repunit_bits hP (by omega : 1 ≤ m)).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  by_cases h1 : P = 1
  · subst P
    have hh := period_one_source_loop_lt (by omega : 0 < n) hQ he
    rw [mul_one]
    have hle : n+1+n ≤ n^2 := by nlinarith
    omega
  by_cases h2 : P = 2
  · subst P
    rw [period_two (by omega : 0 < n)] at he
    have hh := le_repunit Q l
    omega
  have hp : 3 ≤ P := by omega
  have hs := source_spacing_bound (by omega : 0 < n) hP hQ hm hl he
  have hv : padicValNat 2 (3^n-1) < 2*n := by
    have h3 : 3 ≤ 3^n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ n)
    have hu : 3^n ≤ 2^(2*n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) n
    have hv := Nat.le_of_dvd (by omega : 0 < 3^n-1)
      ((two_dvd_iff (by omega : 3^n-1 ≠ 0)).mpr le_rfl)
    by_contra! hc
    have hh := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hc
    omega
  have hb := budget_bound (by omega : 0 < n) hp hm hQ hl he
  have hl' := exponent_bound hn hp (by omega)
  rw [Nat.sub_mul, one_mul]
  have hpos : n < n^2 := by nlinarith
  omega

theorem cat1 : catalogue 1 = {3, 9} := by decide +kernel

theorem cat2 : catalogue 2 = {7, 17, 129} := by decide +kernel

theorem cat3 : catalogue 3 = {9, 65} := by decide +kernel

theorem cat4 : catalogue 4 = {7, 15} := by decide +kernel

theorem cat5 : catalogue 5 = {9, 33, 65, 257, 273, 4369} := by decide +kernel

theorem cat6 : catalogue 6 = ∅ := by decide +kernel

theorem cat7 : catalogue 7 = {33, 65, 273, 69905} := by decide +kernel

theorem cat8 : catalogue 8 = {4369} := by decide +kernel

theorem cat9 : catalogue 9 = {513, 1025} := by decide +kernel

theorem cat10 : catalogue 10 = {4369, 4681} := by decide +kernel

theorem cat11 : catalogue 11 = ∅ := by decide +kernel

theorem cat12 : catalogue 12 = {127, 255, 511, 1023, 4369, 4681, 8193, 16385, 1048577} := by decide +kernel

theorem cat13 : catalogue 13 = ∅ := by decide +kernel

theorem exact_counts : ExactCounts := by
  refine ⟨⟨_,catalogue_iff (n := 1) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 2) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 3) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 4) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 5) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 6) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 7) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 8) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 9) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 10) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 11) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 12) (by decide),?_⟩,
    ⟨_,catalogue_iff (n := 13) (by decide),?_⟩⟩
  all_goals
    simp only [cat1,cat2,cat3,cat4,cat5,cat6,cat7,cat8,cat9,cat10,cat11,cat12,cat13]
    decide +kernel

theorem iterate_growth {x : ℕ} (hx : Odd x) (i : ℕ) : T^[i] x ≤ 2^i * x := by
  have step : ∀ y : ℕ, Odd y → T y ≤ 2*y := by
    intro y hy
    have he : 2 ∣ 3*y+1 := by rw [Nat.odd_iff] at hy; omega
    have hv : 1 ≤ padicValNat 2 (3*y+1) := (two_dvd_iff (by omega)).mp he
    have hpow : 2 ≤ 2^padicValNat 2 (3*y+1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv
    have h := Nat.mul_le_mul_right (T y) hpow
    have hh : 2^padicValNat 2 (3*y+1) * T y = 3*y+1 := two_pow_padicValNat_mul_oddPart _
    have hp := hy.pos
    omega
  induction i with
  | zero => simp
  | succ i ih =>
    have ho : Odd (T^[i] x) := by
      cases i with
      | zero => exact hx
      | succ j => rw [Function.iterate_succ_apply']; exact oddPart_odd (by omega)
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (step _ ho).trans (Nat.mul_le_mul_left 2 ih)

theorem short_segments {n : ℕ} (hn : 3 ≤ n) (hs : n < 14) :
    ∀ x ∈ catalogue n, ∀ i ∈ Finset.range (n+1), T^[i] x < 2^(n^2) := by
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
    n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [cat3,cat4,cat5,cat6,cat7,cat8,cat9,cat10,cat11,cat12,cat13]
    decide +kernel

theorem bit_bound : BitBound := by
  intro n x hn hx i hi
  by_cases hs : n < 14
  · exact short_segments hn hs x ((catalogue_iff (by omega) x).mpr hx) i
      (Finset.mem_range.mpr (by omega))
  have ho : Odd x := by
    obtain ⟨P,m,hP,hm,he⟩ := hx.1
    rw [he]
    exact repunit_odd hP (by omega)
  have h := large_bound (by omega) hx
  have hn2 : n ≤ n^2 := by nlinarith
  apply (iterate_growth ho i).trans_lt
  calc
    2^i*x < 2^i * 2^(n^2-n) := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
    _ ≤ 2^(n^2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms bit_bound
#print axioms exact_counts

end Collatz.SpacedReturns
