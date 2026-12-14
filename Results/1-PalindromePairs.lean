/-
For each bit length, there is exactly one binary palindrome n whose odd Collatz successor T(n) is also a binary palindrome.

The bits of n alternate from each end to the centre.

1 → 1
11 → 101
101 → 1
1001 → 111
10101 → 1
101101 → 10001

If n has odd length, T(n) = 1.
If n has even length 2h, T(n) = 2^(h+1) + (−1)^(h+1).

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros. The six pairs above are written in binary.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

def BinaryPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

/-- Adjacent bits differ throughout the lower half, including the
central bit for odd lengths. Reflection gives the upper half. -/
def AlternatesToCentre (n : ℕ) : Prop :=
  ∀ i : ℕ, 2 * (i + 1) < (Nat.digits 2 n).length →
    n / 2 ^ i % 2 ≠ n / 2 ^ (i + 1) % 2

def OnePerLength : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃! n : ℕ, 0 < n ∧ (Nat.digits 2 n).length = L ∧
    BinaryPalindrome n ∧ BinaryPalindrome (T n)

def DigitCriterion : Prop :=
  ∀ n : ℕ, 0 < n → BinaryPalindrome n →
    (BinaryPalindrome (T n) ↔ AlternatesToCentre n)

def OddLength : Prop :=
  ∀ n h : ℕ, 0 < n → (Nat.digits 2 n).length = 2 * h + 1 →
    BinaryPalindrome n → BinaryPalindrome (T n) →
    3 * n + 1 = 2 ^ (2 * h + 2) ∧ T n = 1

def EvenLength : Prop :=
  ∀ n h : ℕ, 0 < n → (Nat.digits 2 n).length = 2 * h →
    BinaryPalindrome n → BinaryPalindrome (T n) →
    3 * n + 1 = 2 ^ h * T n ∧
    T n = (if Even h then 2 ^ (h + 1) - 1 else 2 ^ (h + 1) + 1)

end Collatz

/-! ## Proofs -/

namespace Collatz

theorem oddPart_eq_ordCompl (n : ℕ) : oddPart n = ordCompl[2] n := by
  rw [oddPart, Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [oddPart_eq_ordCompl, Nat.odd_iff]
  have h2 := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

theorem T_odd {n : ℕ} (_hn : Odd n) : Odd (T n) := by
  unfold T
  exact oddPart_odd (by omega)

/-- For odd `n`, `3n+1` is even, so the 2-adic valuation is at least one. -/
theorem one_le_nu {n : ℕ} (hn : n % 2 = 1) : 1 ≤ padicValNat 2 (3 * n + 1) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  omega

/-- The 01-chain over 1: `chain 0 = 0`, `chain (j+1) = 4 * chain j + 1`.
    Explicitly `chain j = (4^j - 1)/3`; in LSB-first binary, `j` copies of `10`…
    i.e. `1, 5, 21, 85, …` -/
def chain : ℕ → ℕ
  | 0 => 0
  | j + 1 => 4 * chain j + 1

@[simp] theorem chain_zero : chain 0 = 0 := rfl

theorem chain_succ (j : ℕ) : chain (j + 1) = 4 * chain j + 1 := rfl

theorem three_mul_chain_add_one (j : ℕ) : 3 * chain j + 1 = 4 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chain_succ, pow_succ]
    omega

theorem two_pow_padicValNat_mul_oddPart (n : ℕ) :
    2 ^ padicValNat 2 n * oddPart n = n := by
  rw [oddPart_eq_ordCompl, Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact Nat.ordProj_mul_ordCompl_eq_self n 2

/-- `BinaryPalindrome` is `List.Palindrome` of the canonical digit list. -/
theorem binaryPalindrome_iff_palindrome (n : ℕ) :
    BinaryPalindrome n ↔ (Nat.digits 2 n).Palindrome :=
  ⟨List.Palindrome.of_reverse_eq, List.Palindrome.reverse_eq⟩

namespace BinaryPalindromeOrbit

/-! ### Even-length palindromes are divisible by three -/

theorem ofDigits_two_mod_three_of_palindrome {l : List ℕ} (hp : l.Palindrome)
    (he : Even l.length) : Nat.ofDigits 2 l % 3 = 0 := by
  induction hp with
  | nil => simp
  | singleton x => simp at he
  | cons_concat x hp ih =>
    rename_i m
    have hm : Even m.length := by
      simpa [Nat.even_add_one] using he
    obtain ⟨j, hj⟩ := hm
    have h4 : (4 : ℕ) ^ j % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hpow : (2 : ℕ) ^ m.length = 4 ^ j := by
      rw [hj, ← two_mul, pow_mul]; norm_num
    have hmod : (4 : ℕ) ^ j * x % 3 = x % 3 := by
      rw [Nat.mul_mod, h4]; simp
    have ih' := ih ⟨j, hj⟩
    simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, hpow]
    generalize (4 : ℕ) ^ j * x = w at hmod
    generalize Nat.ofDigits 2 m = s at ih'
    omega

/-! ### Basic facts on `T` -/

theorem pow_padicValNat_mul_T (n : ℕ) : 2 ^ padicValNat 2 (3 * n + 1) * T n = 3 * n + 1 :=
  two_pow_padicValNat_mul_oddPart (3 * n + 1)

theorem not_three_dvd_T (n : ℕ) : ¬ 3 ∣ T n := by
  rintro ⟨u, hu⟩
  have h := pow_padicValNat_mul_T n
  rw [hu] at h
  generalize 2 ^ padicValNat 2 (3 * n + 1) = a at h
  have h' : 3 * n + 1 = 3 * (a * u) := by rw [← h]; ring
  omega

theorem T_pos_of_odd {n : ℕ} (hn : Odd n) : 0 < T n := by
  obtain ⟨u, hu⟩ := T_odd hn
  omega

/-! ### Low blocks -/

theorem low_block_unique {n M r : ℕ} (hM : Nat.Coprime M 3) (hr : r < M)
    (h : 3 * r + 1 ≡ 3 * n + 1 [MOD M]) : n % M = r := by
  have h1 : 3 * r ≡ 3 * n [MOD M] := Nat.ModEq.add_right_cancel' 1 h
  have h2 : r ≡ n [MOD M] := Nat.ModEq.cancel_left_of_coprime hM h1
  have h3 : r % M = n % M := h2
  rw [← h3, Nat.mod_eq_of_lt hr]

theorem four_pow_eq (m : ℕ) : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
  rw [pow_mul]; norm_num

theorem low_block_even {n m : ℕ} (hk : 3 * n + 1 ≡ 2 ^ (2 * m) [MOD 2 ^ (2 * m + 1)]) :
    n % 2 ^ (2 * m + 1) = chain m := by
  have h3 := three_mul_chain_add_one m
  have hP : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, four_pow_eq]; ring
  apply low_block_unique
  · exact Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
  · rw [hP]; omega
  · rw [h3, four_pow_eq]; exact hk.symm

theorem low_block_odd {n m : ℕ}
    (hk : 3 * n + 1 ≡ 2 ^ (2 * m + 1) [MOD 2 ^ (2 * m + 2)]) :
    n % 2 ^ (2 * m + 2) = chain m + 3 * 4 ^ m := by
  have h3 := three_mul_chain_add_one m
  have hP1 : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, four_pow_eq]; ring
  have hP2 : (2 : ℕ) ^ (2 * m + 2) = 4 * 4 ^ m := by
    rw [pow_succ, pow_succ, four_pow_eq]; ring
  rw [hP1, hP2] at hk
  apply low_block_unique
  · exact Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
  · rw [hP2]; omega
  · have e : 3 * (chain m + 3 * 4 ^ m) + 1 = 2 * 4 ^ m + (4 * 4 ^ m) * 2 := by omega
    rw [hP2, e]
    unfold Nat.ModEq at hk ⊢
    rw [Nat.add_mul_mod_self_left]
    exact hk.symm

/-! ### Explicit alternating blocks and their reflections -/

/-- Little-endian bit list `1,0,1,0,…` with `m` copies of `1,0`. -/
def chainBits : ℕ → List ℕ
  | 0 => []
  | m + 1 => 1 :: 0 :: chainBits m

theorem length_chainBits (m : ℕ) : (chainBits m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [chainBits, List.length_cons, ih]; omega

theorem chainBits_lt (m : ℕ) : ∀ d ∈ chainBits m, d < 2 := by
  induction m with
  | zero => simp [chainBits]
  | succ m ih =>
    intro d hd
    simp only [chainBits, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · omega
    · omega
    · exact ih d hd

theorem ofDigits_chainBits (m : ℕ) : Nat.ofDigits 2 (chainBits m) = chain m := by
  induction m with
  | zero => simp [chainBits]
  | succ m ih =>
    simp only [chainBits, Nat.ofDigits_cons, ih, chain_succ]
    omega

theorem ofDigits_reverse_chainBits (m : ℕ) :
    Nat.ofDigits 2 (chainBits m).reverse = 2 * chain m := by
  induction m with
  | zero => simp [chainBits]
  | succ m ih =>
    have h3 := three_mul_chain_add_one m
    have hrev : (chainBits (m + 1)).reverse = (chainBits m).reverse ++ [0, 1] := by
      simp [chainBits]
    have hp : (2 : ℕ) ^ (2 * m) = 4 ^ m := (four_pow_eq m).symm
    rw [hrev, Nat.ofDigits_append, ih, List.length_reverse, length_chainBits, hp]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil,  chain_succ]
    omega

/-- Low block for even `k = 2m`: `chain m` padded to `2m + 1` bits. -/
def evenBlock (m : ℕ) : List ℕ := chainBits m ++ [0]

/-- Low block for odd `k = 2m + 1`: `chain m + 3 * 4 ^ m` in `2m + 2` bits. -/
def oddBlock (m : ℕ) : List ℕ := chainBits m ++ [1, 1]

theorem length_evenBlock (m : ℕ) : (evenBlock m).length = 2 * m + 1 := by
  simp [evenBlock, length_chainBits]

theorem length_oddBlock (m : ℕ) : (oddBlock m).length = 2 * m + 2 := by
  simp [oddBlock, length_chainBits]

theorem evenBlock_lt (m : ℕ) : ∀ d ∈ evenBlock m, d < 2 := by
  intro d hd
  simp only [evenBlock, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact chainBits_lt m d hd
  · omega

theorem oddBlock_lt (m : ℕ) : ∀ d ∈ oddBlock m, d < 2 := by
  intro d hd
  simp only [oddBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | rfl | rfl
  · exact chainBits_lt m d hd
  · omega
  · omega

theorem ofDigits_evenBlock (m : ℕ) : Nat.ofDigits 2 (evenBlock m) = chain m := by
  simp [evenBlock, Nat.ofDigits_append, ofDigits_chainBits]

theorem ofDigits_oddBlock (m : ℕ) :
    Nat.ofDigits 2 (oddBlock m) = chain m + 3 * 4 ^ m := by
  have hp : (2 : ℕ) ^ (2 * m) = 4 ^ m := (four_pow_eq m).symm
  simp only [oddBlock, Nat.ofDigits_append, ofDigits_chainBits, length_chainBits, hp,
    Nat.ofDigits_cons, Nat.ofDigits_nil]
  ring

theorem ofDigits_reverse_evenBlock (m : ℕ) :
    Nat.ofDigits 2 (evenBlock m).reverse = 4 * chain m := by
  have h := ofDigits_reverse_chainBits m
  simp only [evenBlock, List.reverse_append, List.reverse_singleton, List.singleton_append,
    Nat.ofDigits_cons, h]
  omega

theorem ofDigits_reverse_oddBlock (m : ℕ) :
    Nat.ofDigits 2 (oddBlock m).reverse = 3 + 8 * chain m := by
  have h := ofDigits_reverse_chainBits m
  simp only [oddBlock, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.ofDigits_cons, h]
  omega

/-! ### Reflection of a low block to the leading block -/

theorem div_eq_ofDigits_reverse {n j : ℕ} (hp : BinaryPalindrome n)
    (hj : j ≤ (Nat.digits 2 n).length) (t : List ℕ) (ht : t.length = j)
    (hb : ∀ d ∈ t, d < 2) (hlow : n % 2 ^ j = Nat.ofDigits 2 t) :
    n / 2 ^ ((Nat.digits 2 n).length - j) = Nat.ofDigits 2 t.reverse := by
  have htake : (Nat.digits 2 n).take j = t := by
    apply Nat.ofDigits_inj_of_len_eq (by norm_num : 1 < 2)
    · simp [ht, hj]
    · intro d hd
      exact Nat.digits_lt_base (by norm_num) (List.mem_of_mem_take hd)
    · exact hb
    · rw [← Nat.self_mod_pow_eq_ofDigits_take j n (by norm_num), hlow]
  have hdrop : (Nat.digits 2 n).drop ((Nat.digits 2 n).length - j) = t.reverse := by
    have h1 : (Nat.digits 2 n).reverse.take j =
        ((Nat.digits 2 n).drop ((Nat.digits 2 n).length - j)).reverse := List.take_reverse
    rw [hp, htake] at h1
    rw [h1, List.reverse_reverse]
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by norm_num), hdrop]

/-! ### Arithmetic bounds -/

theorem div_bounds (n D : ℕ) (hD : 0 < D) : n / D * D ≤ n ∧ n < n / D * D + D := by
  have h1 := Nat.div_add_mod n D
  have h2 := Nat.mod_lt n hD
  constructor
  · exact Nat.div_mul_le_self n D
  · rw [Nat.mul_comm]; omega

theorem bound_even {n y D E Z : ℕ} (hE : 4 ≤ E) (hD : 1 ≤ D) (hZ : E * D = Z)
    (hy : 3 * y + 4 = 2 * E) (hlo : y * D ≤ n) (hhi : n < y * D + D) :
    Z < 3 * n + 1 ∧ 3 * n + 1 < 2 * Z := by
  have h1 : 3 * (y * D) + 4 * D = 2 * Z := by
    rw [← hZ]
    calc 3 * (y * D) + 4 * D = (3 * y + 4) * D := by ring
      _ = 2 * E * D := by rw [hy]
      _ = 2 * (E * D) := by ring
  have h2 : 4 * D ≤ Z := hZ ▸ Nat.mul_le_mul_right D hE
  omega

theorem bound_odd {n y D E Z : ℕ} (hE : 4 ≤ E) (hD : 1 ≤ D) (hZ : E * D = Z)
    (hy : 3 * y = 2 * E + 1) (hlo : y * D ≤ n) (hhi : n < y * D + D) :
    2 * Z < 3 * n + 1 ∧ 3 * n + 1 < 4 * Z := by
  have h1 : 3 * (y * D) = 2 * Z + D := by
    rw [← hZ]
    calc 3 * (y * D) = (3 * y) * D := by ring
      _ = (2 * E + 1) * D := by rw [hy]
      _ = 2 * (E * D) + D := by ring
  have h2 : 4 * D ≤ Z := hZ ▸ Nat.mul_le_mul_right D hE
  omega

/-- The core length bounds for a binary palindrome `n` and `k = v₂ (3n+1)`
with `1 ≤ k < L`. -/
theorem three_mul_add_one_bounds {n k : ℕ} (hp : BinaryPalindrome n) (hk1 : 1 ≤ k)
    (hmod : 3 * n + 1 ≡ 2 ^ k [MOD 2 ^ (k + 1)]) (hkL : k < (Nat.digits 2 n).length) :
    (k % 2 = 0 → 2 ^ (Nat.digits 2 n).length < 3 * n + 1 ∧
        3 * n + 1 < 2 ^ ((Nat.digits 2 n).length + 1)) ∧
    (k % 2 = 1 → 2 ^ ((Nat.digits 2 n).length + 1) < 3 * n + 1 ∧
        3 * n + 1 < 2 ^ ((Nat.digits 2 n).length + 2)) := by
  set L := (Nat.digits 2 n).length with hL
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
  · -- k = 2m
    subst hm
    have hlow : n % 2 ^ (2 * m + 1) = Nat.ofDigits 2 (evenBlock m) := by
      rw [ofDigits_evenBlock]; exact low_block_even hmod
    have hdiv := div_eq_ofDigits_reverse hp (j := 2 * m + 1) (by omega) (evenBlock m)
      (length_evenBlock m) (evenBlock_lt m) hlow
    rw [ofDigits_reverse_evenBlock] at hdiv
    have h3 := three_mul_chain_add_one m
    have hD : 0 < 2 ^ (L - (2 * m + 1)) := Nat.two_pow_pos _
    obtain ⟨hlo, hhi⟩ := div_bounds n (2 ^ (L - (2 * m + 1))) hD
    rw [hdiv] at hlo hhi
    have hZ : 2 ^ (2 * m + 1) * 2 ^ (L - (2 * m + 1)) = 2 ^ L := by
      rw [← pow_add]; congr 1; omega
    have hE : 4 ≤ 2 ^ (2 * m + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hy : 3 * (4 * chain m) + 4 = 2 * 2 ^ (2 * m + 1) := by
      have e : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
        rw [pow_succ, four_pow_eq]; ring
      rw [e]; omega
    have hb := bound_even hE (Nat.one_le_two_pow) hZ hy hlo hhi
    refine ⟨fun _ => ⟨hb.1, ?_⟩, fun h => by omega⟩
    rw [pow_succ]; omega
  · -- k = 2m + 1
    subst hm
    have hmod' : 3 * n + 1 ≡ 2 ^ (2 * m + 1) [MOD 2 ^ (2 * m + 2)] := hmod
    have hlow : n % 2 ^ (2 * m + 2) = Nat.ofDigits 2 (oddBlock m) := by
      rw [ofDigits_oddBlock]; exact low_block_odd hmod'
    have hdiv := div_eq_ofDigits_reverse hp (j := 2 * m + 2) (by omega) (oddBlock m)
      (length_oddBlock m) (oddBlock_lt m) hlow
    rw [ofDigits_reverse_oddBlock] at hdiv
    have h3 := three_mul_chain_add_one m
    have hD : 0 < 2 ^ (L - (2 * m + 2)) := Nat.two_pow_pos _
    obtain ⟨hlo, hhi⟩ := div_bounds n (2 ^ (L - (2 * m + 2))) hD
    rw [hdiv] at hlo hhi
    have hZ : 2 ^ (2 * m + 2) * 2 ^ (L - (2 * m + 2)) = 2 ^ L := by
      rw [← pow_add]; congr 1; omega
    have hE : 4 ≤ 2 ^ (2 * m + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hy : 3 * (3 + 8 * chain m) = 2 * 2 ^ (2 * m + 2) + 1 := by
      have e : (2 : ℕ) ^ (2 * m + 2) = 4 * 4 ^ m := by
        rw [pow_succ, pow_succ, four_pow_eq]; ring
      rw [e]; omega
    have hb := bound_odd hE (Nat.one_le_two_pow) hZ hy hlo hhi
    refine ⟨fun h => by omega, fun _ => ⟨?_, ?_⟩⟩
    · rw [pow_succ]; omega
    · have : (2 : ℕ) ^ (L + 2) = 4 * 2 ^ L := by rw [pow_succ, pow_succ]; ring
      omega

theorem modEq_two_pow_padicValNat {n : ℕ} (hn : Odd n) :
    3 * n + 1 ≡ 2 ^ padicValNat 2 (3 * n + 1) [MOD 2 ^ (padicValNat 2 (3 * n + 1) + 1)] := by
  set k := padicValNat 2 (3 * n + 1) with hk
  have h := pow_padicValNat_mul_T n
  rw [← hk] at h
  obtain ⟨u, hu⟩ := T_odd hn
  rw [hu] at h
  have h' : 3 * n + 1 = 2 ^ k + 2 ^ (k + 1) * u := by
    rw [← h, pow_succ]; ring
  unfold Nat.ModEq
  rw [h', Nat.add_mul_mod_self_left]

/-! ### Large valuations -/

theorem T_eq_one_of_le_padicValNat {n : ℕ} (hn : Odd n)
    (hLk : (Nat.digits 2 n).length ≤ padicValNat 2 (3 * n + 1)) : T n = 1 := by
  set k := padicValNat 2 (3 * n + 1) with hk
  have hT := pow_padicValNat_mul_T n
  rw [← hk] at hT
  have hlt : n < 2 ^ (Nat.digits 2 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hpow : 2 ^ (Nat.digits 2 n).length ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hLk
  have h3 : 2 ^ k * T n < 2 ^ k * 3 := by omega
  have h4 : T n < 3 := Nat.lt_of_mul_lt_mul_left h3
  obtain ⟨u, hu⟩ := T_odd hn
  omega

end BinaryPalindromeOrbit

open BinaryPalindromeOrbit

/-- Even-length positive binary palindromes are divisible by `3`.  (Positivity is
not used: `0` has empty digit list and is divisible by `3`.) -/
theorem three_dvd_of_binaryPalindrome_of_even_length {n : ℕ} (_hn : 0 < n)
    (hp : BinaryPalindrome n) (he : Even (Nat.digits 2 n).length) : 3 ∣ n := by
  have h := ofDigits_two_mod_three_of_palindrome
    ((binaryPalindrome_iff_palindrome n).mp hp) he
  rw [Nat.ofDigits_digits] at h
  omega

end Collatz

namespace Collatz
namespace PalindromeBits

/-- The `i`-th binary digit of `n`; zero above the canonical top digit. -/
def bit (n i : ℕ) : ℕ := n / 2 ^ i % 2

theorem bit_lt_two (n i : ℕ) : bit n i < 2 := Nat.mod_lt _ (by norm_num)

theorem bit_zero (n : ℕ) : bit n 0 = n % 2 := by simp [bit]

theorem bit_succ (n i : ℕ) : bit n (i + 1) = bit (n / 2) i := by
  simp only [bit, pow_succ, Nat.div_div_eq_div_mul, mul_comm]

theorem bit_two_mul_zero (n : ℕ) : bit (2 * n) 0 = 0 := by
  simp [bit]

theorem bit_two_mul_succ (n i : ℕ) : bit (2 * n) (i + 1) = bit n i := by
  simp only [bit, pow_succ]
  rw [mul_comm (2 ^ i) 2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]

theorem bit_two_pow_mul_add (k x t : ℕ) : bit (2 ^ k * x) (k + t) = bit x t := by
  simp only [bit, pow_add]
  rw [Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]

theorem bit_two_pow_mul_of_lt (k x i : ℕ) (hi : i < k) : bit (2 ^ k * x) i = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have h : 2 ^ (i + d + 1) * x = 2 ^ i * (2 * (2 ^ d * x)) := by ring
  simp only [bit]
  rw [h, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
  omega

theorem bit_eq_zero_of_lt {n i : ℕ} (h : n < 2 ^ i) : bit n i = 0 := by
  simp [bit, Nat.div_eq_of_lt h]

theorem bit_eq_one_of_pow_le {n i : ℕ} (h1 : 2 ^ i ≤ n) (h2 : n < 2 ^ (i + 1)) :
    bit n i = 1 := by
  have : n / 2 ^ i = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · rw [pow_succ] at h2; omega
  simp [bit, this]

theorem eq_of_bit_eq {x y : ℕ} (h : ∀ i, bit x i = bit y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := h i
  simp only [bit] at this
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  simp [this]

theorem bit_eq_ite_testBit (n i : ℕ) : bit n i = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := bit_lt_two n i
  unfold bit at *
  by_cases h : n / 2 ^ i % 2 = 1
  · simp [h]
  · have h0 : n / 2 ^ i % 2 = 0 := by omega
    simp [h0]

theorem bit_two_pow_sub_one (m t : ℕ) : bit (2 ^ m - 1) t = if t < m then 1 else 0 := by
  rw [bit_eq_ite_testBit]
  simp

theorem bit_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    bit (2 ^ m + 1) t = if t = 0 ∨ t = m then 1 else 0 := by
  rw [bit_eq_ite_testBit]
  rcases Nat.lt_trichotomy t m with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp
    · have : (1 : ℕ).testBit t = false := by
        apply Nat.testBit_lt_two_pow
        calc 1 < 2 ^ t := Nat.one_lt_two_pow (by omega)
          _ = 2 ^ t := rfl
      simp [this, show t ≠ 0 by omega, show t ≠ m by omega]
  · subst h
    rw [Nat.testBit_two_pow_add_eq]
    have : (1 : ℕ).testBit t = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.one_lt_two_pow (by omega)
    simp [this]
  · have h1 : (2 ^ m + 1).testBit t = false := by
      apply Nat.testBit_lt_two_pow
      calc 2 ^ m + 1 < 2 ^ (m + 1) := by
            rw [pow_succ]
            have := Nat.one_lt_two_pow (show m ≠ 0 by omega)
            omega
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
    simp [h1, show t ≠ 0 by omega, show t ≠ m by omega]

/-! ### Digits versus bits -/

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

theorem length_digits_two_eq {x M : ℕ} (hM : 1 ≤ M) (h1 : 2 ^ (M - 1) ≤ x) (h2 : x < 2 ^ M) :
    (Nat.digits 2 x).length = M := by
  have hx : x ≠ 0 := by
    have : 0 < 2 ^ (M - 1) := Nat.two_pow_pos _
    omega
  rw [Nat.length_digits 2 x (by norm_num) hx]
  have h2' : x < 2 ^ (M - 1 + 1) := by
    have : M - 1 + 1 = M := by omega
    rw [this]; exact h2
  rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2']
  omega

theorem pow_length_le {x : ℕ} (hx : x ≠ 0) :
    2 ^ ((Nat.digits 2 x).length - 1) ≤ x ∧ x < 2 ^ (Nat.digits 2 x).length := by
  refine ⟨?_, Nat.lt_base_pow_length_digits (by norm_num)⟩
  have h := Nat.base_pow_length_digits_le 2 x (by norm_num) hx
  have hpos : 0 < (Nat.digits 2 x).length := by
    rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have : 2 ^ (Nat.digits 2 x).length = 2 * 2 ^ ((Nat.digits 2 x).length - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem binaryPalindrome_of_bits {x M : ℕ} (hM : 1 ≤ M) (h1 : 2 ^ (M - 1) ≤ x)
    (h2 : x < 2 ^ M) (hs : ∀ t, t < M → bit x t = bit x (M - 1 - t)) :
    BinaryPalindrome x := by
  have hlen := length_digits_two_eq hM h1 h2
  unfold BinaryPalindrome
  apply List.ext_getElem
  · simp
  · intro t ht1 ht2
    have ht : t < M := by simpa [hlen] using ht2
    rw [List.getElem_reverse, getElem_digits_two x _ (by omega), getElem_digits_two x t ht2]
    have := hs t ht
    rw [hlen]
    exact this.symm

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

/-! ### Carries of `x + y + 1` -/

/-- The carry into column `i` of `x + y + 1`. -/
def carry (x y i : ℕ) : ℕ := (x % 2 ^ i + y % 2 ^ i + 1) / 2 ^ i

theorem carry_zero (x y : ℕ) : carry x y 0 = 1 := by
  simp [carry, Nat.mod_one]

theorem carry_le_one (x y i : ℕ) : carry x y i ≤ 1 := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos i)
  have hy := Nat.mod_lt y (Nat.two_pow_pos i)
  have : (x % 2 ^ i + y % 2 ^ i + 1) / 2 ^ i < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)]
    omega
  unfold carry; omega

theorem bit_add_add_one (x y i : ℕ) :
    bit (x + y + 1) i = (bit x i + bit y i + carry x y i) % 2 := by
  have hD := Nat.two_pow_pos i
  have hx := Nat.div_add_mod x (2 ^ i)
  have hy := Nat.div_add_mod y (2 ^ i)
  have hsum : x + y + 1 = (x % 2 ^ i + y % 2 ^ i + 1) + 2 ^ i * (x / 2 ^ i + y / 2 ^ i) := by
    nlinarith [hx, hy]
  have hdiv : (x + y + 1) / 2 ^ i =
      (x % 2 ^ i + y % 2 ^ i + 1) / 2 ^ i + (x / 2 ^ i + y / 2 ^ i) := by
    rw [hsum]; exact Nat.add_mul_div_left _ _ hD
  simp only [bit, carry]
  rw [hdiv]
  omega

theorem carry_succ (x y i : ℕ) :
    carry x y (i + 1) = (bit x i + bit y i + carry x y i) / 2 := by
  have hD := Nat.two_pow_pos i
  have hx : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2) := Nat.mod_pow_succ
  have hy : y % 2 ^ (i + 1) = y % 2 ^ i + 2 ^ i * (y / 2 ^ i % 2) := Nat.mod_pow_succ
  have hnum : x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + 1 =
      (x % 2 ^ i + y % 2 ^ i + 1) + 2 ^ i * (bit x i + bit y i) := by
    rw [hx, hy]; simp only [bit]; ring
  have hdiv : (x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + 1) / 2 ^ i =
      (x % 2 ^ i + y % 2 ^ i + 1) / 2 ^ i + (bit x i + bit y i) := by
    rw [hnum]; exact Nat.add_mul_div_left _ _ hD
  have hdiv2 : (x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + 1) / 2 ^ (i + 1) =
      ((x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + 1) / 2 ^ i) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  unfold carry
  rw [hdiv2, hdiv]
  omega

end PalindromeBits
end Collatz

namespace Collatz
namespace PalindromeBits

/-- Transducer equations for the column addition producing the output digits `b`
from the digit sequences `a`, `p` and carries `c`, with carry `1` into column `0`. -/
structure CarryData (a p c b : ℕ → ℕ) : Prop where
  a_lt : ∀ i, a i < 2
  p_lt : ∀ i, p i < 2
  c_le : ∀ i, c i ≤ 1
  c_zero : c 0 = 1
  b_eq : ∀ i, b i = (a i + p i + c i) % 2
  c_succ : ∀ i, c (i + 1) = (a i + p i + c i) / 2

theorem carryData (n : ℕ) :
    CarryData (bit n) (bit (2 * n)) (carry n (2 * n)) (bit (3 * n + 1)) := by
  have h3 : 3 * n + 1 = n + 2 * n + 1 := by omega
  refine ⟨bit_lt_two n, bit_lt_two _, carry_le_one _ _, carry_zero _ _, ?_, carry_succ _ _⟩
  intro i
  rw [h3]
  exact bit_add_add_one _ _ _

namespace CarryData

variable {a p c b : ℕ → ℕ} (D : CarryData a p c b)
include D

theorem alt_step {i : ℕ} (h : a i ≠ p i) : b i = 1 - c i ∧ c (i + 1) = c i := by
  have h1 := D.a_lt i
  have h2 := D.p_lt i
  have h3 := D.c_le i
  rw [D.b_eq, D.c_succ]
  omega

theorem rep_step {i : ℕ} (h : a i = p i) : b i = c i ∧ c (i + 1) = a i := by
  have h1 := D.a_lt i
  have h2 := D.p_lt i
  have h3 := D.c_le i
  rw [D.b_eq, D.c_succ]
  omega

/-- Across an alternating run the carry is constant and the output digit is its
complement. -/
theorem run {s t γ : ℕ} (hst : s ≤ t) (hγ : c s = γ)
    (halt : ∀ i, s ≤ i → i < t → a i ≠ p i) :
    (∀ i, s ≤ i → i ≤ t → c i = γ) ∧ ∀ i, s ≤ i → i < t → b i = 1 - γ := by
  induction t, hst using Nat.le_induction with
  | base =>
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => by omega⟩
    have : i = s := by omega
    subst this; exact hγ
  | succ t hst ih =>
    obtain ⟨ihc, ihb⟩ := ih (fun i h1 h2 => halt i h1 (by omega))
    have hs := D.alt_step (halt t hst (by omega))
    have hct := ihc t hst le_rfl
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · rcases Nat.lt_or_ge i (t + 1) with h | h
      · exact ihc i h1 (by omega)
      · have : i = t + 1 := by omega
        subst this; rw [hs.2, hct]
    · rcases Nat.lt_or_ge i t with h | h
      · exact ihb i h1 h
      · have : i = t := by omega
        subst this; rw [hs.1, hct]

end CarryData

/-! ### Valuation as first repeat -/

section Valuation

variable {n k : ℕ}

theorem bit_three_mul_add_one_lt {n : ℕ} (_hn : Odd n) {i : ℕ}
    (hi : i < padicValNat 2 (3 * n + 1)) : bit (3 * n + 1) i = 0 := by
  have h := BinaryPalindromeOrbit.pow_padicValNat_mul_T n
  rw [← h]
  exact bit_two_pow_mul_of_lt _ _ _ hi

theorem bit_three_mul_add_one_val {n : ℕ} (hn : Odd n) :
    bit (3 * n + 1) (padicValNat 2 (3 * n + 1)) = 1 := by
  have h := BinaryPalindromeOrbit.pow_padicValNat_mul_T n
  obtain ⟨u, hu⟩ := T_odd hn
  have e : bit (3 * n + 1) (padicValNat 2 (3 * n + 1)) =
      bit (2 ^ padicValNat 2 (3 * n + 1) * T n) (padicValNat 2 (3 * n + 1)) := by rw [h]
  have := bit_two_pow_mul_add (padicValNat 2 (3 * n + 1)) (T n) 0
  rw [add_zero] at this
  rw [e, this, bit_zero, hu]
  omega

/-- Valuation as first repeat: with `k = v₂ (3 n + 1)`, the digits alternate
before `k`, the carry is `1` up to `k`, and `a k = a (k - 1)`. -/
theorem valuation_facts {n : ℕ} (hn : Odd n) :
    1 ≤ padicValNat 2 (3 * n + 1) ∧
    (∀ i, i ≤ padicValNat 2 (3 * n + 1) → carry n (2 * n) i = 1) ∧
    (∀ i, i < padicValNat 2 (3 * n + 1) → bit n i ≠ bit (2 * n) i) ∧
    bit n (padicValNat 2 (3 * n + 1)) = bit (2 * n) (padicValNat 2 (3 * n + 1)) := by
  have D := carryData n
  have hk1 : 1 ≤ padicValNat 2 (3 * n + 1) := one_le_nu (Nat.odd_iff.mp hn)
  set k := padicValNat 2 (3 * n + 1) with hk
  have ha0 : bit n 0 = 1 := by rw [bit_zero]; exact Nat.odd_iff.mp hn
  have key : ∀ i, i ≤ k → carry n (2 * n) i = 1 ∧ (i < k → bit n i ≠ bit (2 * n) i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨carry_zero _ _, fun _ => ?_⟩
      rw [ha0, bit_two_mul_zero]; omega
    | succ i ih =>
      intro hi
      obtain ⟨hc, _⟩ := ih (by omega)
      have hb : bit (3 * n + 1) i = 0 := bit_three_mul_add_one_lt hn (by omega)
      have h1 := D.a_lt i
      have h2 := D.p_lt i
      have hbe := D.b_eq i
      rw [hb, hc] at hbe
      have hne : bit n i ≠ bit (2 * n) i := by omega
      refine ⟨?_, fun hlt => ?_⟩
      · have := D.c_succ i
        rw [hc] at this
        omega
      · have hb' : bit (3 * n + 1) (i + 1) = 0 := bit_three_mul_add_one_lt hn hlt
        have hc1 : carry n (2 * n) (i + 1) = 1 := by
          have := D.c_succ i
          rw [hc] at this
          omega
        have hbe' := D.b_eq (i + 1)
        rw [hb', hc1] at hbe'
        omega
  refine ⟨hk1, fun i hi => (key i hi).1, fun i hi => (key i hi.le).2 hi, ?_⟩
  have hb : bit (3 * n + 1) k = 1 := bit_three_mul_add_one_val hn
  have hc := (key k le_rfl).1
  have hbe := D.b_eq k
  rw [hb, hc] at hbe
  have h1 := D.a_lt k
  have h2 := D.p_lt k
  omega

end Valuation

/-! ### Reflection of repeats and the output mismatch -/

section Reflection

variable {a p c b : ℕ → ℕ}

theorem p_eq (hp1 : ∀ i, p (i + 1) = a i) {j : ℕ} (hj : 1 ≤ j) : p j = a (j - 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp [hp1]

/-- A repeated adjacent pair at `j` reflects to a repeated adjacent pair at `L - j`. -/
theorem repeat_reflect {L : ℕ} (hp1 : ∀ i, p (i + 1) = a i)
    (hrefl : ∀ i, i < L → a i = a (L - 1 - i)) {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < L) :
    (a j = p j ↔ a (L - j) = p (L - j)) := by
  have e1 : a j = a (L - 1 - j) := hrefl j hjL
  have e2 : a (L - j) = a (j - 1) := by
    have := hrefl (L - j) (by omega)
    rwa [show L - 1 - (L - j) = j - 1 by omega] at this
  rw [p_eq hp1 hj1, p_eq hp1 (show 1 ≤ L - j by omega), e1, e2,
    show L - j - 1 = L - 1 - j by omega]
  exact eq_comm

theorem low_values (D : CarryData a p c b) (hp1 : ∀ i, p (i + 1) = a i) (ha0 : a 0 = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (halt : ∀ i, i < k → a i ≠ p i) (hak : a k = p k) :
    a (k - 1) = k % 2 ∧ a k = k % 2 := by
  have hval : ∀ i, i < k → a i = (i + 1) % 2 := by
    intro i
    induction i with
    | zero => intro _; simpa using ha0
    | succ i ih =>
      intro hi
      have h1 := halt (i + 1) hi
      rw [hp1] at h1
      have := ih (by omega)
      have := D.a_lt (i + 1)
      omega
  have h1 := p_eq hp1 hk1
  have h2 := hval (k - 1) (by omega)
  omega

/-- After the last repeat `L - k` of a palindrome with first repeat `k < L`, the
output digits up to column `L` are the complement of `k % 2`. -/
theorem high_block (D : CarryData a p c b) (hp1 : ∀ i, p (i + 1) = a i) (ha0 : a 0 = 1)
    {L k : ℕ} (hrefl : ∀ i, i < L → a i = a (L - 1 - i)) (hzero : ∀ i, L ≤ i → a i = 0)
    (hk1 : 1 ≤ k) (hkL : k < L) (halt : ∀ i, i < k → a i ≠ p i) (hak : a k = p k) :
    ∀ j, L - k + 1 ≤ j → j < L + 1 → b j = 1 - k % 2 := by
  obtain ⟨hak1, hak'⟩ := low_values D hp1 ha0 hk1 halt hak
  have hrep : ∀ j, 1 ≤ j → j < L → (a j = p j ↔ a (L - j) = p (L - j)) :=
    fun j h1 h2 => repeat_reflect hp1 hrefl h1 h2
  have hLk : a (L - k) = p (L - k) := (hrep k hk1 (by omega)).1 hak
  have haLk : a (L - k) = k % 2 := by
    have := hrefl (L - k) (by omega)
    rw [show L - 1 - (L - k) = k - 1 by omega] at this
    rw [this, hak1]
  have hcLk1 : c (L - k + 1) = k % 2 := by
    rw [(D.rep_step hLk).2, haLk]
  have hhigh_alt : ∀ j, L - k + 1 ≤ j → j < L + 1 → a j ≠ p j := by
    intro j h1 h2
    rcases Nat.lt_or_ge j L with hjL | hjL
    · intro heq
      exact halt (L - j) (by omega) ((hrep j (by omega) hjL).1 heq)
    · have hjL' : j = L := by omega
      subst hjL'
      have hp := p_eq hp1 (show 1 ≤ j by omega)
      have h3 := hrefl (j - 1) (by omega)
      rw [show j - 1 - (j - 1) = 0 by omega] at h3
      rw [hzero j le_rfl, hp]
      omega
  exact (D.run (s := L - k + 1) (t := L + 1) (γ := k % 2) (by omega) hcLk1 hhigh_alt).2

/-- The second-repeat case split for an even-length palindrome of length `L = 2 h`
whose first repeat `k` is strictly below the centre: an explicit pair of
output positions `k + j` and `L + k % 2 - j` with different digits. -/
theorem mismatch_core (D : CarryData a p c b) (hp1 : ∀ i, p (i + 1) = a i) (ha0 : a 0 = 1)
    {L h k : ℕ} (hL : L = 2 * h)
    (hrefl : ∀ i, i < L → a i = a (L - 1 - i)) (hzero : ∀ i, L ≤ i → a i = 0)
    (hk1 : 1 ≤ k) (hkh : k < h)
    (halt : ∀ i, i < k → a i ≠ p i) (hak : a k = p k) :
    ∃ j, 1 ≤ j ∧ j ≤ h - k ∧ j ≤ k + 1 + k % 2 ∧ b (k + j) ≠ b (L + k % 2 - j) := by
  have e_lt : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set e := k % 2 with he
  obtain ⟨hak1, hak'⟩ := low_values D hp1 ha0 hk1 halt hak
  have hck : c (k + 1) = e := by
    rw [(D.rep_step hak).2, hak']
  have centre : a h = p h := by
    have h1 := p_eq hp1 (show 1 ≤ h by omega)
    have h2 := hrefl h (by omega)
    rw [show L - 1 - h = h - 1 by omega] at h2
    omega
  obtain ⟨r, hkr, hrh, har, hmid⟩ : ∃ r, k < r ∧ r ≤ h ∧ a r = p r ∧
      ∀ i, k < i → i < r → a i ≠ p i := by
    classical
    have hex : ∃ r, k < r ∧ a r = p r := ⟨h, hkh, centre⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hkh, centre⟩,
      (Nat.find_spec hex).2, fun i hi hlt hr => ?_⟩
    exact Nat.find_min hex hlt ⟨hi, hr⟩
  have hval2 : ∀ i, k ≤ i → i < r → a i = i % 2 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; omega
    | succ i hi ih =>
      intro hlt
      have h1 := hmid (i + 1) (by omega) hlt
      rw [hp1] at h1
      have := ih (by omega)
      have := D.a_lt (i + 1)
      omega
  have hf : a r = (r - 1) % 2 := by
    have h1 := p_eq hp1 (show 1 ≤ r by omega)
    have h2 := hval2 (r - 1) (by omega) (by omega)
    omega
  -- low run between the two repeats
  obtain ⟨hc2, hb2⟩ := D.run (s := k + 1) (t := r) (γ := e) (by omega) hck
    (fun i h1 h2 => hmid i (by omega) h2)
  have hbr : b r = e := by
    rw [(D.rep_step har).1]
    exact hc2 r (by omega) le_rfl
  -- reflected repeats
  have hrep : ∀ j, 1 ≤ j → j < L → (a j = p j ↔ a (L - j) = p (L - j)) :=
    fun j h1 h2 => repeat_reflect hp1 hrefl h1 h2
  have hLk : a (L - k) = p (L - k) := (hrep k hk1 (by omega)).1 hak
  have haLk : a (L - k) = e := by
    have := hrefl (L - k) (by omega)
    rw [show L - 1 - (L - k) = k - 1 by omega] at this
    rw [this, hak1]
  have hcLk1 : c (L - k + 1) = e := by
    rw [(D.rep_step hLk).2, haLk]
  have hhigh_alt : ∀ j, L - k + 1 ≤ j → j < L + 1 → a j ≠ p j := by
    intro j h1 h2
    rcases Nat.lt_or_ge j L with hjL | hjL
    · intro heq
      exact halt (L - j) (by omega) ((hrep j (by omega) hjL).1 heq)
    · have hjL' : j = L := by omega
      subst hjL'
      have hp := p_eq hp1 (show 1 ≤ j by omega)
      have h3 := hrefl (j - 1) (by omega)
      rw [show j - 1 - (j - 1) = 0 by omega] at h3
      rw [hzero j le_rfl, hp]
      omega
  obtain ⟨hc3, hb3⟩ := D.run (s := L - k + 1) (t := L + 1) (γ := e) (by omega) hcLk1 hhigh_alt
  have hLr : a (L - r) = p (L - r) := (hrep r (by omega) (by omega)).1 har
  have haLr : a (L - r) = a r := by
    have := hrefl (L - r) (by omega)
    rw [show L - 1 - (L - r) = r - 1 by omega] at this
    have h2 := hval2 (r - 1) (by omega) (by omega)
    omega
  have hcLr1 : c (L - r + 1) = a r := by
    rw [(D.rep_step hLr).2, haLr]
  have hmirror_alt : ∀ j, L - r + 1 ≤ j → j < L - k → a j ≠ p j := by
    intro j h1 h2 heq
    exact hmid (L - j) (by omega) (by omega) ((hrep j (by omega) (by omega)).1 heq)
  obtain ⟨hc4, hb4⟩ := D.run (s := L - r + 1) (t := L - k) (γ := a r) (by omega) hcLr1
    hmirror_alt
  have hbLk : b (L - k) = a r := by
    rw [(D.rep_step hLk).1]
    exact hc4 (L - k) (by omega) le_rfl
  have hbLk1 : k + 1 < r → b (L - k - 1) = 1 - a r :=
    fun h => hb4 (L - k - 1) (by omega) (by omega)
  have hfa := D.a_lt r
  by_cases hlt : r < 2 * k + e
  · refine ⟨r - k, by omega, by omega, by omega, ?_⟩
    rw [show k + (r - k) = r by omega, hbr, hb3 (L + e - (r - k)) (by omega) (by omega)]
    omega
  · replace hlt := not_lt.mp hlt
    by_cases hbi : b (2 * k + e) = a r
    · rcases Nat.eq_or_lt_of_le hlt with heq | hgt
      · exfalso
        rw [heq, hbr] at hbi
        omega
      · have h1 : b (2 * k + e) = 1 - e := hb2 (2 * k + e) (by omega) hgt
        have hr2 : 2 * k + e + 2 ≤ r := by omega
        refine ⟨k + e + 1, by omega, by omega, by omega, ?_⟩
        rw [show k + (k + e + 1) = 2 * k + e + 1 by omega,
          show L + e - (k + e + 1) = L - k - 1 by omega,
          hb2 (2 * k + e + 1) (by omega) (by omega), hbLk1 (by omega)]
        omega
    · refine ⟨k + e, by omega, by omega, by omega, ?_⟩
      rw [show k + (k + e) = 2 * k + e by omega, show L + e - (k + e) = L - k by omega, hbLk]
      exact hbi

end Reflection

end PalindromeBits
end Collatz

namespace Collatz
namespace PalindromePair

open PalindromeBits BinaryPalindromeOrbit

/-- Exact binary length of `T n` for a palindrome `n` with `v₂ (3 n + 1)` below
the length. -/
theorem length_digits_T_of_lt {n : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hkL : padicValNat 2 (3 * n + 1) < (Nat.digits 2 n).length) :
    (Nat.digits 2 (T n)).length + padicValNat 2 (3 * n + 1) =
      (Nat.digits 2 n).length + 1 + padicValNat 2 (3 * n + 1) % 2 := by
  set k := padicValNat 2 (3 * n + 1) with hk
  set L := (Nat.digits 2 n).length with hL
  have hk1 : 1 ≤ k := one_le_nu (Nat.odd_iff.mp hn)
  have hmod := modEq_two_pow_padicValNat hn
  rw [← hk] at hmod
  obtain ⟨he, ho⟩ := three_mul_add_one_bounds hp hk1 hmod hkL
  have hT := pow_padicValNat_mul_T n
  rw [← hk] at hT
  have hTpos := T_pos_of_odd hn
  have hlen : ∀ e, 2 ^ e ≤ T n → T n < 2 ^ (e + 1) →
      (Nat.digits 2 (T n)).length = e + 1 := by
    intro e h1 h2
    rw [Nat.length_digits 2 (T n) (by norm_num) (by omega),
      Nat.log_eq_of_pow_le_of_lt_pow h1 h2]
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · obtain ⟨h1, h2⟩ := he hk2
    have e1 : 2 ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (L + 1) = 2 ^ k * 2 ^ (L - k + 1) := by rw [← pow_add]; congr 1; omega
    have a1 : 2 ^ (L - k) < T n :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) (by rw [hT, ← e1]; exact h1)
    have a2 : T n < 2 ^ (L - k + 1) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) (by rw [hT, ← e2]; exact h2)
    have := hlen (L - k) a1.le a2
    omega
  · obtain ⟨h1, h2⟩ := ho hk2
    have e1 : 2 ^ (L + 1) = 2 ^ k * 2 ^ (L + 1 - k) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (L + 2) = 2 ^ k * 2 ^ (L + 1 - k + 1) := by rw [← pow_add]; congr 1; omega
    have a1 : 2 ^ (L + 1 - k) < T n :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) (by rw [hT, ← e1]; exact h1)
    have a2 : T n < 2 ^ (L + 1 - k + 1) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) (by rw [hT, ← e2]; exact h2)
    have := hlen (L + 1 - k) a1.le a2
    omega

/-- The digits of `T n` are the digits of `3 n + 1` shifted by the valuation. -/
theorem bit_T {n : ℕ} (t : ℕ) :
    bit (T n) t = bit (3 * n + 1) (padicValNat 2 (3 * n + 1) + t) := by
  have h := pow_padicValNat_mul_T n
  have := bit_two_pow_mul_add (padicValNat 2 (3 * n + 1)) (T n) t
  rw [h] at this
  exact this.symm

theorem bit_reflect_n {n : ℕ} (hp : BinaryPalindrome n) :
    ∀ i, i < (Nat.digits 2 n).length →
      bit n i = bit n ((Nat.digits 2 n).length - 1 - i) :=
  fun _ hi => bit_reflect_of_binaryPalindrome hp hi

theorem bit_zero_n (n : ℕ) : ∀ i, (Nat.digits 2 n).length ≤ i → bit n i = 0 := by
  intro i hi
  apply bit_eq_zero_of_lt
  calc n < 2 ^ (Nat.digits 2 n).length := Nat.lt_base_pow_length_digits (by norm_num)
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi

theorem bit_zero_odd {n : ℕ} (hn : Odd n) : bit n 0 = 1 := by
  rw [bit_zero]; exact Nat.odd_iff.mp hn

/-- The central pair of an even-length palindrome is a repeat. -/
theorem centre_repeat {n h : ℕ} (hp : BinaryPalindrome n) (hL : (Nat.digits 2 n).length = 2 * h)
    (hh : 1 ≤ h) : bit n h = bit (2 * n) h := by
  have h1 : bit (2 * n) h = bit n (h - 1) := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simpa using bit_two_mul_succ n h'
  have h2 := bit_reflect_n hp h (by omega)
  rw [hL, show 2 * h - 1 - h = h - 1 by omega] at h2
  rw [h1, h2]

/-- The valuation of an even-length palindrome is at most half the length. -/
theorem valuation_le_half {n h : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hL : (Nat.digits 2 n).length = 2 * h) (hh : 1 ≤ h) :
    padicValNat 2 (3 * n + 1) ≤ h := by
  by_contra hlt
  obtain ⟨_, _, halt, _⟩ := valuation_facts hn
  exact halt h (by omega) (centre_repeat hp hL hh)

/-- Quantitative mismatch supplier for an even-length palindrome with valuation
below the centre: the digits of `T n` at mirror positions `j` and `M - 1 - j`
differ for an explicit `j`. -/
theorem exists_mismatch_of_lt_half {n h : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hL : (Nat.digits 2 n).length = 2 * h) (hk : padicValNat 2 (3 * n + 1) < h) :
    ∃ j, 1 ≤ j ∧ j ≤ h - padicValNat 2 (3 * n + 1) ∧
      j ≤ padicValNat 2 (3 * n + 1) + 1 + padicValNat 2 (3 * n + 1) % 2 ∧
      bit (T n) j ≠ bit (T n) ((Nat.digits 2 (T n)).length - 1 - j) := by
  obtain ⟨hk1, _, halt, hak⟩ := valuation_facts hn
  set k := padicValNat 2 (3 * n + 1) with hkdef
  have hlen := length_digits_T_of_lt hn hp (by omega)
  obtain ⟨j, hj1, hj2, hj3, hne⟩ := mismatch_core (carryData n)
    (fun i => bit_two_mul_succ n i) (bit_zero_odd hn) (L := (Nat.digits 2 n).length)
    (h := h) (k := k) hL (bit_reflect_n hp) (bit_zero_n n) hk1 hk halt hak
  refine ⟨j, hj1, hj2, hj3, ?_⟩
  rw [bit_T, bit_T]
  have e : k + ((Nat.digits 2 (T n)).length - 1 - j) = (Nat.digits 2 n).length + k % 2 - j := by
    omega
  rw [e]
  exact hne

/-- **Midpoint valuation.**  If `n` is an even-length binary palindrome with a
palindromic odd Collatz successor, then `v₂ (3 n + 1)` is half the length. -/
theorem valuation_eq_half_of_pair {n h : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hL : (Nat.digits 2 n).length = 2 * h) (hh : 1 ≤ h) (hpT : BinaryPalindrome (T n)) :
    padicValNat 2 (3 * n + 1) = h := by
  have hle := valuation_le_half hn hp hL hh
  by_contra hne
  have hk : padicValNat 2 (3 * n + 1) < h := by omega
  obtain ⟨j, hj1, hj2, hj3, hmis⟩ := exists_mismatch_of_lt_half hn hp hL hk
  have hlen := length_digits_T_of_lt hn hp (by omega)
  apply hmis
  exact bit_reflect_of_binaryPalindrome hpT (by omega)

/-- For an even-length palindrome `n` of length `2 h` with midpoint valuation, the
successor is all ones (`h` even) or `1, 0^h, 1` (`h` odd). -/
theorem T_eq_of_valuation_half {n h : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hL : (Nat.digits 2 n).length = 2 * h) (hh : 1 ≤ h)
    (hk : padicValNat 2 (3 * n + 1) = h) :
    (Even h → T n = 2 ^ (h + 1) - 1) ∧ (¬ Even h → T n = 2 ^ (h + 1) + 1) := by
  obtain ⟨hk1, _, halt, hak⟩ := valuation_facts hn
  have hlen := length_digits_T_of_lt hn hp (by omega)
  have hhb := high_block (carryData n) (fun i => bit_two_mul_succ n i) (bit_zero_odd hn)
    (L := (Nat.digits 2 n).length) (bit_reflect_n hp) (bit_zero_n n) hk1 (by omega) halt hak
  rw [hk, hL] at hlen hhb
  have hTne : T n ≠ 0 := (T_pos_of_odd hn).ne'
  have hTodd := T_odd hn
  have hpl := pow_length_le hTne
  set M := (Nat.digits 2 (T n)).length with hM
  have htop : bit (T n) (M - 1) = 1 := by
    apply bit_eq_one_of_pow_le hpl.1
    have : M - 1 + 1 = M := by omega
    rw [this]; exact hpl.2
  have hb0 : bit (T n) 0 = 1 := bit_zero_odd hTodd
  have hbm : ∀ t, 1 ≤ t → t ≤ h → bit (T n) t = 1 - h % 2 := by
    intro t h1 h2
    rw [bit_T, hk]
    exact hhb (h + t) (by omega) (by omega)
  have hbz : ∀ t, M ≤ t → bit (T n) t = 0 := bit_zero_n (T n)
  constructor
  · intro he
    have he0 : h % 2 = 0 := Nat.even_iff.mp he
    apply eq_of_bit_eq
    intro t
    rw [bit_two_pow_sub_one]
    by_cases h0 : t = 0
    · subst h0; rw [hb0]; simp
    by_cases h1 : t ≤ h
    · rw [hbm t (by omega) h1]; simp [show t < h + 1 by omega, he0]
    · rw [hbz t (by omega)]; simp [show ¬ t < h + 1 by omega]
  · intro he
    have he1 : h % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one h with h0 | h0
      · exact absurd (Nat.even_iff.mpr h0) he
      · exact h0
    apply eq_of_bit_eq
    intro t
    rw [bit_two_pow_add_one (by omega)]
    by_cases h0 : t = 0
    · subst h0; rw [hb0]; simp
    by_cases h1 : t ≤ h
    · rw [hbm t (by omega) h1]; simp [show t ≠ 0 by omega, show t ≠ h + 1 by omega, he1]
    by_cases h2 : t = h + 1
    · subst h2
      have : M - 1 = h + 1 := by omega
      rw [← this, htop]; simp
    · rw [hbz t (by omega)]; simp [h0, h2]

/-- If `h` is below the valuation of an odd-length palindrome of length `2 h + 1`, then
no repeat occurs below the centre, so `v₂ (3 n + 1)` reaches the length and `T n = 1`. -/
theorem T_eq_one_of_gt_half {n h : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hL : (Nat.digits 2 n).length = 2 * h + 1) (hk : h < padicValNat 2 (3 * n + 1)) :
    T n = 1 := by
  apply T_eq_one_of_le_padicValNat hn
  by_contra hlt
  have hlt' : padicValNat 2 (3 * n + 1) < (Nat.digits 2 n).length := by omega
  obtain ⟨hk1, _, halt, hak⟩ := valuation_facts hn
  have hr := repeat_reflect (a := bit n) (p := bit (2 * n)) (L := (Nat.digits 2 n).length)
    (fun i => bit_two_mul_succ n i) (bit_reflect_n hp) hk1 hlt'
  exact halt ((Nat.digits 2 n).length - padicValNat 2 (3 * n + 1)) (by omega) (hr.mp hak)

/-! ### The outputs are canonical palindromes -/

theorem binaryPalindrome_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    BinaryPalindrome (2 ^ m - 1) := by
  have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have h2 := Nat.two_pow_pos (m - 1)
  apply binaryPalindrome_of_bits hm
  · omega
  · have := Nat.two_pow_pos m; omega
  · intro t ht
    rw [bit_two_pow_sub_one, bit_two_pow_sub_one]
    simp [ht, show m - 1 - t < m by omega]

theorem binaryPalindrome_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    BinaryPalindrome (2 ^ m + 1) := by
  have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have h2 := Nat.one_lt_two_pow (show m ≠ 0 by omega)
  apply binaryPalindrome_of_bits (M := m + 1) (by omega)
  · simp only [Nat.add_sub_cancel]; omega
  · omega
  · intro t ht
    rw [bit_two_pow_add_one hm, bit_two_pow_add_one hm]
    simp only [Nat.add_sub_cancel]
    by_cases h3 : t = 0 ∨ t = m
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]

/-! ### Low bit lists -/

/-- The `c` low binary digits of `lo`, little-endian. -/
def lowBits (c lo : ℕ) : List ℕ := (List.range c).map (bit lo)

@[simp] theorem length_lowBits (c lo : ℕ) : (lowBits c lo).length = c := by simp [lowBits]

theorem lowBits_lt (c lo : ℕ) : ∀ d ∈ lowBits c lo, d < 2 := by
  intro d hd
  simp only [lowBits, List.mem_map] at hd
  obtain ⟨i, _, rfl⟩ := hd
  exact bit_lt_two _ _

theorem lowBits_succ (c lo : ℕ) : lowBits (c + 1) lo = lowBits c lo ++ [bit lo c] := by
  simp [lowBits, List.range_succ]

theorem ofDigits_lowBits (c lo : ℕ) : Nat.ofDigits 2 (lowBits c lo) = lo % 2 ^ c := by
  induction c with
  | zero => simp [lowBits, Nat.mod_one]
  | succ c ih =>
    rw [lowBits_succ, Nat.ofDigits_append, ih, length_lowBits, Nat.mod_pow_succ]
    simp [Nat.ofDigits, bit]

/-! ### Reflection -/

/-- The palindrome with low half `lo`, of length `2 c - s`. -/
def palOf (c s lo : ℕ) : ℕ :=
  Nat.ofDigits 2 (lowBits c lo ++ (lowBits (c - s) lo).reverse)

theorem digits_palOf {c s lo : ℕ} (hc : 1 ≤ c) (hs : s ≤ 1) (hlo : lo % 2 = 1) :
    Nat.digits 2 (palOf c s lo) = lowBits c lo ++ (lowBits (c - s) lo).reverse := by
  unfold palOf
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro d hd
    simp only [List.mem_append, List.mem_reverse] at hd
    rcases hd with hd | hd
    · exact lowBits_lt _ _ d hd
    · exact lowBits_lt _ _ d hd
  · intro hne
    rcases Nat.eq_zero_or_pos (c - s) with h0 | h0
    · have hc1 : c = 1 := by omega
      subst hc1
      have hs1 : s = 1 := by omega
      subst hs1
      simp [lowBits, bit_zero, hlo]
    · have hne' : (lowBits (c - s) lo).reverse ≠ [] := by
        rw [Ne, List.reverse_eq_nil_iff, ← List.length_eq_zero_iff, length_lowBits]; omega
      rw [List.getLast_append_of_ne_nil hne hne', List.getLast_reverse]
      have : (lowBits (c - s) lo).head (by
          rw [Ne, ← List.length_eq_zero_iff, length_lowBits]; omega) = bit lo 0 := by
        obtain ⟨d, hd⟩ : ∃ d, c - s = d + 1 := ⟨c - s - 1, by omega⟩
        simp only [hd, lowBits, List.range_succ_eq_map, List.map_cons, List.head_cons]
      rw [this, bit_zero, hlo]
      omega

theorem length_digits_palOf {c s lo : ℕ} (hc : 1 ≤ c) (hs : s ≤ 1) (hlo : lo % 2 = 1) :
    (Nat.digits 2 (palOf c s lo)).length = 2 * c - s := by
  rw [digits_palOf hc hs hlo]
  simp
  omega

theorem binaryPalindrome_palOf {c s lo : ℕ} (hc : 1 ≤ c) (hs : s ≤ 1) (hlo : lo % 2 = 1) :
    BinaryPalindrome (palOf c s lo) := by
  unfold BinaryPalindrome
  rw [digits_palOf hc hs hlo]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · simp
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp [lowBits_succ]

theorem palOf_mod {c s lo : ℕ} (hlt : lo < 2 ^ c) :
    palOf c s lo % 2 ^ c = lo := by
  unfold palOf
  rw [Nat.ofDigits_append, ofDigits_lowBits, length_lowBits, Nat.add_mul_mod_self_left,
    Nat.mod_mod, Nat.mod_eq_of_lt hlt]

/-- The first repeated digit determines how many factors of two are removed. -/
theorem alternates_iff {n : ℕ} (hn : Odd n) :
    AlternatesToCentre n ↔
      (Nat.digits 2 n).length ≤ 2 * padicValNat 2 (3 * n + 1) := by
  obtain ⟨hk, _, halt, hrep⟩ := valuation_facts hn
  set k := padicValNat 2 (3 * n + 1)
  constructor
  · intro ha
    by_contra! h
    have hstep : k - 1 + 1 = k := by omega
    have hne : bit n (k - 1) ≠ bit n (k - 1 + 1) := ha _ (by omega)
    rw [hstep] at hne
    have heq := bit_two_mul_succ n (k - 1)
    rw [hstep] at heq
    exact hne (heq.symm.trans hrep.symm)
  · intro h i hi
    have hne := halt (i + 1) (by omega)
    rw [bit_two_mul_succ] at hne
    exact Ne.symm hne

/-- For odd lengths a palindromic successor forces the valuation past the top. -/
theorem odd_pair_valuation {n h : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hL : (Nat.digits 2 n).length = 2 * h + 1) (ht : BinaryPalindrome (T n)) :
    2 * h + 1 ≤ padicValNat 2 (3 * n + 1) := by
  by_contra! hk
  have he := length_digits_T_of_lt hn hp (by omega)
  have hev : Even (Nat.digits 2 (T n)).length := by rw [Nat.even_iff]; omega
  exact not_three_dvd_T n (three_dvd_of_binaryPalindrome_of_even_length (T_pos_of_odd hn) ht hev)

/-- Reflect the low half of the alternating expansion of (4^c - 1) / 3.
The reflection preserves the congruence 3n + 1 ≡ 0 modulo 2^c. -/
theorem reflected_exists {c s : ℕ} (hc : 1 ≤ c) (hs : s ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (Nat.digits 2 n).length = 2 * c - s ∧
      BinaryPalindrome n ∧ AlternatesToCentre n := by
  let lo := chain c % 2 ^ c
  have hlo : lo % 2 = 1 := by
    unfold lo
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : c ≠ 0))]
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [chain_succ]
    omega
  let n := palOf c s lo
  have hp : BinaryPalindrome n := binaryPalindrome_palOf hc hs hlo
  have hL : (Nat.digits 2 n).length = 2 * c - s := length_digits_palOf hc hs hlo
  have hn : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega] at hL
    simp at hL
    omega
  refine ⟨n, hn, hL, hp, (alternates_iff (odd_of_binaryPalindrome hn hp)).mpr ?_⟩
  have hm : n ≡ chain c [MOD 2 ^ c] :=
    palOf_mod (s := s) (show lo < 2 ^ c from Nat.mod_lt _ (Nat.two_pow_pos c))
  have hd : 2 ^ c ∣ 3 * n + 1 := by
    have h := (hm.mul_left 3).add_right 1
    rw [three_mul_chain_add_one, four_pow_eq] at h
    exact Nat.modEq_zero_iff_dvd.mp
      (h.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))))
  have hval : c ≤ padicValNat 2 (3 * n + 1) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (by omega)).mp hd
  omega

end PalindromePair

open PalindromeBits PalindromePair BinaryPalindromeOrbit

theorem digitCriterion : DigitCriterion := by
  intro n hpos hp
  have hn := odd_of_binaryPalindrome hpos hp
  rw [alternates_iff hn]
  have hlen : 0 < (Nat.digits 2 n).length := by
    rw [List.length_pos_iff]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne'
  obtain ⟨h, hL | hL⟩ := Nat.even_or_odd' (Nat.digits 2 n).length
  · have hh : 1 ≤ h := by omega
    constructor
    · intro ht
      have := valuation_eq_half_of_pair hn hp hL hh ht
      omega
    · intro hval
      have := valuation_le_half hn hp hL hh
      obtain ⟨he, ho⟩ := T_eq_of_valuation_half hn hp hL hh (by omega)
      by_cases hpar : Even h
      · rw [he hpar]
        exact binaryPalindrome_two_pow_sub_one (by omega)
      · rw [ho hpar]
        exact binaryPalindrome_two_pow_add_one (by omega)
  · constructor
    · intro ht
      have := odd_pair_valuation hn hp hL ht
      omega
    · intro hval
      rw [T_eq_one_of_gt_half hn hp hL (by omega)]
      simp [BinaryPalindrome]

theorem oddLength : OddLength := by
  intro n h hpos hL hp ht
  have hn := odd_of_binaryPalindrome hpos hp
  have hk := odd_pair_valuation hn hp hL ht
  have ht1 := T_eq_one_of_le_padicValNat hn (by omega)
  have he := pow_padicValNat_mul_T n
  rw [ht1, mul_one] at he
  have hb := pow_length_le hpos.ne'
  rw [hL] at hb
  have hlo : 2 ^ (2*h+1) < 2 ^ padicValNat 2 (3*n+1) := by
    rw [he]
    rw [Nat.add_sub_cancel] at hb
    rw [pow_succ]
    omega
  have hhi : 2 ^ padicValNat 2 (3*n+1) < 2 ^ (2*h+3) := by
    rw [he, pow_succ, pow_succ]
    omega
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi
  rw [show padicValNat 2 (3*n+1) = 2*h+2 by omega] at he
  exact ⟨he.symm, ht1⟩

theorem evenLength : EvenLength := by
  intro n h hpos hL hp ht
  have hn := odd_of_binaryPalindrome hpos hp
  have hh : 1 ≤ h := by
    have : 0 < (Nat.digits 2 n).length := by
      rw [List.length_pos_iff]
      exact Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne'
    omega
  have hk := valuation_eq_half_of_pair hn hp hL hh ht
  have he := pow_padicValNat_mul_T n
  rw [hk] at he
  refine ⟨he.symm, ?_⟩
  obtain ⟨heven, hodd⟩ := T_eq_of_valuation_half hn hp hL hh hk
  split
  · exact heven ‹Even h›
  · exact hodd ‹¬ Even h›

theorem onePerLength : OnePerLength := by
  intro L hL
  let c := (L + 1) / 2
  obtain ⟨n, hn, hl, hp, ha⟩ := reflected_exists (c := c) (s := L % 2) (by omega) (by omega)
  rw [show 2 * c - L % 2 = L by omega] at hl
  have ht := (digitCriterion n hn hp).mpr ha
  refine ⟨n, ⟨hn, hl, hp, ht⟩, ?_⟩
  rintro m ⟨hm, hml, hmp, hmt⟩
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' L
  · obtain ⟨a, b⟩ := evenLength n h hn hl hp ht
    obtain ⟨a', b'⟩ := evenLength m h hm hml hmp hmt
    rw [b] at a
    rw [b'] at a'
    omega
  · have a := (oddLength n h hn hl hp ht).1
    have b := (oddLength m h hm hml hmp hmt).1
    omega

end Collatz

#print axioms Collatz.onePerLength
#print axioms Collatz.digitCriterion
#print axioms Collatz.oddLength
#print axioms Collatz.evenLength
