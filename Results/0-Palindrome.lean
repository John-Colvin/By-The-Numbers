/-
If every term of an odd Collatz orbit is a binary palindrome, it goes
straight to 1, with the sole exception of 3 → 5 → 1.

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros.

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
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Collatz

/-- Odd part: divide out all factors of 2. `oddPart 0 = 0` by convention. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (padicValNat 2 n)

/-- Accelerated Collatz step on odd numbers: `T n = oddPart (3n+1)`.
    (Total on ℕ; only its behavior on odd n ≥ 1 matters.) -/
def T (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- `n` is an ancestor of 1 (equivalently: the Collatz orbit of `n` reaches 1). -/
def Reaches1 (n : ℕ) : Prop := ∃ k : ℕ, T^[k] n = 1

/-- `n` is a binary palindrome: its canonical base-2 digit list equals its
reverse. -/
def BinaryPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

/-- The two possible forms of three consecutive binary palindromes. -/
def PalindromeTriple : Prop :=
  ∀ n : ℕ, Odd n → BinaryPalindrome n → BinaryPalindrome (T n) →
    BinaryPalindrome (T (T n)) →
    (T n = 1 ∧ T (T n) = 1) ∨ (n = 3 ∧ T n = 5 ∧ T (T n) = 1)

/-- The restriction on a pair of consecutive palindromes. -/
def PalindromePair : Prop :=
  ∀ n : ℕ, Odd n → BinaryPalindrome n → BinaryPalindrome (T n) → 3 ∣ n ∨ T n = 1

/-- Only the two successors have to be palindromes. -/
def TwoStep : Prop :=
  ∀ n : ℕ, Odd n → BinaryPalindrome (T n) → BinaryPalindrome (T (T n)) → T (T n) = 1

/-- The bound for an orbit consisting entirely of palindromes. -/
def Confined : Prop :=
  ∀ n : ℕ, Odd n → (∀ j : ℕ, BinaryPalindrome (T^[j] n)) → T (T n) = 1 ∧ Reaches1 n

/-- Three is the only exception to immediate arrival among palindromic orbits. -/
def OnlyThree : Prop :=
  ∀ n : ℕ, Odd n → (∀ j : ℕ, BinaryPalindrome (T^[j] n)) → (T n ≠ 1 ↔ n = 3)

/-- The orbit of 3 attains the bound. -/
def Sharp : Prop :=
  Odd 3 ∧ T 3 = 5 ∧ T 5 = 1 ∧ T 3 ≠ 1 ∧ T (T 3) = 1 ∧
    ∀ j : ℕ, BinaryPalindrome (T^[j] 3)

end Collatz

/-! ## Proofs -/

namespace Collatz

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

theorem T_odd {n : ℕ} (_hn : Odd n) : Odd (T n) := by
  unfold T
  exact oddPart_odd (by omega)

theorem T_one : T 1 = 1 := by
  unfold T
  have h : (3 * 1 + 1 : ℕ) = 2 ^ 2 * 1 := by norm_num
  rw [h, oddPart_two_pow_mul, oddPart_of_odd odd_one]

theorem T_four_mul_add_one (n : ℕ) (_hn : Odd n) : T (4 * n + 1) = T n := by
  unfold T
  have h : 3 * (4 * n + 1) + 1 = 2 ^ 2 * (3 * n + 1) := by ring
  rw [h, oddPart_two_pow_mul]

theorem T_iterate_one : ∀ j : ℕ, T^[j] 1 = 1
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', T_iterate_one j, T_one]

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

/-! ### Length parity of the odd step -/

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

theorem length_digits_T_parity_of_lt {n : ℕ} (hn : Odd n) (hp : BinaryPalindrome n)
    (hkL : padicValNat 2 (3 * n + 1) < (Nat.digits 2 n).length) :
    (Nat.digits 2 (T n)).length % 2 = 1 - (Nat.digits 2 n).length % 2 := by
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

end BinaryPalindromeOrbit

open BinaryPalindromeOrbit

/-- Binary-length parity flips along an odd Collatz step from a binary palindrome,
unless the successor is `1`. -/
theorem length_digits_T_parity_of_binaryPalindrome {n : ℕ} (hn : Odd n)
    (hp : BinaryPalindrome n) (h1 : T n ≠ 1) :
    (Nat.digits 2 (T n)).length % 2 = 1 - (Nat.digits 2 n).length % 2 := by
  by_cases hkL : padicValNat 2 (3 * n + 1) < (Nat.digits 2 n).length
  · exact length_digits_T_parity_of_lt hn hp hkL
  · exact absurd (T_eq_one_of_le_padicValNat hn (by omega)) h1

/-- Even-length positive binary palindromes are divisible by `3`.  (Positivity is
not used: `0` has empty digit list and is divisible by `3`.) -/
theorem three_dvd_of_binaryPalindrome_of_even_length {n : ℕ} (_hn : 0 < n)
    (hp : BinaryPalindrome n) (he : Even (Nat.digits 2 n).length) : 3 ∣ n := by
  have h := ofDigits_two_mod_three_of_palindrome
    ((binaryPalindrome_iff_palindrome n).mp hp) he
  rw [Nat.ofDigits_digits] at h
  omega

theorem palindromePair : PalindromePair := by
  intro n hn hp hq
  by_cases h : T n = 1
  · exact Or.inr h
  have hlen : ¬ Even (Nat.digits 2 (T n)).length := fun he =>
    not_three_dvd_T n (three_dvd_of_binaryPalindrome_of_even_length (T_pos_of_odd hn) hq he)
  have hpar := length_digits_T_parity_of_binaryPalindrome hn hp h
  have hpos : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  left
  apply three_dvd_of_binaryPalindrome_of_even_length hpos hp
  rw [Nat.even_iff]
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hlen
  omega

theorem twoStep : TwoStep := by
  intro n hn h1 h2
  exact (palindromePair (T n) (T_odd hn) h1 h2).resolve_left (not_three_dvd_T n)

theorem confined : Confined := by
  intro n hn h
  have h1 : BinaryPalindrome (T n) := h 1
  have h2 : BinaryPalindrome (T (T n)) := h 2
  have hT := twoStep n hn h1 h2
  exact ⟨hT, 2, hT⟩

theorem sharp : Sharp := by
  have h3 : T 3 = 5 := by
    have e : (3 * 3 + 1 : ℕ) = 2 ^ 1 * 5 := by norm_num
    unfold T
    rw [e, oddPart_two_pow_mul, oddPart_of_odd (by decide)]
  have h5 : T 5 = 1 := by
    have := T_four_mul_add_one 1 odd_one
    rw [T_one] at this
    simpa using this
  refine ⟨by decide, h3, h5, by rw [h3]; norm_num, by rw [h3, h5], ?_⟩
  intro j
  rcases j with _ | _ | j
  · simp [BinaryPalindrome]
  · simp [h3, BinaryPalindrome]
  · have : T^[j + 2] 3 = 1 := by
      rw [Function.iterate_add_apply]
      have e2 : T^[2] 3 = 1 := by
        change T (T 3) = 1
        rw [h3, h5]
      rw [e2, T_iterate_one]
    rw [this]
    simp [BinaryPalindrome]

theorem onlyThree : OnlyThree := by
  intro n hn hall
  constructor
  · intro h
    have hp : BinaryPalindrome n := hall 0
    have h2 := (confined n hn hall).1
    have hn0 := hn.pos
    by_cases hn4 : n < 4
    · have h1 : n ≠ 1 := fun he => h (by rw [he, T_one])
      rw [Nat.odd_iff] at hn
      omega
    set L := (Nat.digits 2 n).length
    set k := padicValNat 2 (3 * n + 1)
    set l := padicValNat 2 (3 * T n + 1)
    have hk : k < L := by
      by_contra! hle
      exact h (T_eq_one_of_le_padicValNat hn hle)
    have hk1 : 1 ≤ k := one_le_nu (Nat.odd_iff.mp hn)
    have hu : n < 2 ^ L := Nat.lt_base_pow_length_digits (by decide : 1 < 2)
    have hl : 2 ^ L ≤ 2 * n := Nat.base_pow_length_digits_le 2 n (by decide) hn0.ne'
    have hL : 3 ≤ L := by
      by_contra! hlt
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show L ≤ 2 by omega)
      omega
    -- The two steps give 2^(k+l) = 9n + 3 + 2^k, forcing k+l = L+3.
    have heq : 2 ^ (k+l) = 9*n + 3 + 2^k := by
      have hpow : 2^l * T (T n) = 3 * T n + 1 := pow_padicValNat_mul_T (T n)
      rw [h2, mul_one] at hpow
      have hfirst : 2^k * T n = 3*n+1 := pow_padicValNat_mul_T n
      rw [pow_add, hpow, mul_add, mul_one, mul_left_comm, hfirst]
      ring
    have hkl : 2^k ≤ 2^L := Nat.pow_le_pow_right (by decide) hk.le
    have hs : k+l = L+3 := by
      rcases lt_trichotomy (k+l) (L+3) with hlt | he | hgt
      · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+l ≤ L+2 by omega)
        rw [pow_add 2 L] at ht
        have hbad := ht.trans (Nat.mul_le_mul_right _ hl)
        rw [heq] at hbad
        have hstrict : 2*n*2^2 < 9*n + 3 + 2^k := by
          calc
            2*n*2^2 = 8*n := by ring
            _ ≤ 9*n := Nat.mul_le_mul_right n (by decide)
            _ < 9*n + 3 := Nat.lt_add_of_pos_right (by decide)
            _ ≤ _ := Nat.le_add_right _ _
        exact (Nat.not_lt_of_ge hbad hstrict).elim
      · exact he
      · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+4 ≤ k+l by omega)
        rw [pow_add 2 L] at ht
        omega
    rw [hs, pow_add] at heq
    have h8 : 8 ∣ 2^L := pow_dvd_pow 2 hL
    -- Reflect the low bits. For k = 1 the leading bits are 110, otherwise 10.
    by_cases he : k = 1
    · rw [he] at heq
      have ha := div_eq_ofDigits_reverse hp (j := 3) hL [1,1,0] rfl
        (by decide) (by change n % 8 = 3; omega)
      change n / 2 ^ (L-3) = 6 at ha
      have hb := (div_bounds n (2^(L-3)) (Nat.two_pow_pos _)).2
      rw [ha] at hb
      have hc : 2^L = 2^(L-3)*2^3 := by rw [← pow_add, Nat.sub_add_cancel hL]
      omega
    · have hd : 4 ∣ 2^k := pow_dvd_pow 2 (show 2 ≤ k by omega)
      have ha := div_eq_ofDigits_reverse hp (j := 2) (by omega) [1,0] rfl
        (by decide) (by change n % 4 = 1; omega)
      change n / 2 ^ (L-2) = 2 at ha
      have hb := (div_bounds n (2^(L-2)) (Nat.two_pow_pos _)).2
      rw [ha] at hb
      have hc : 2^L = 2^(L-2)*2^2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      omega
  · rintro rfl
    exact sharp.2.2.2.1

theorem palindromeTriple : PalindromeTriple := by
  intro n hn h0 h1 h2
  have hit := twoStep n hn h1 h2
  by_cases h : T n = 1
  · exact Or.inl ⟨h, hit⟩
  have hall : ∀ j : ℕ, BinaryPalindrome (T^[j] n) := by
    rintro (_ | _ | j)
    · exact h0
    · exact h1
    · have hj : T^[j + 2] n = 1 := by
        rw [Function.iterate_add_apply, show T^[2] n = 1 from hit, T_iterate_one]
      rw [hj]
      simp [BinaryPalindrome]
  have h3 := (onlyThree n hn hall).mp h
  exact Or.inr ⟨h3, by rw [h3]; exact sharp.2.1, hit⟩

end Collatz

#print axioms Collatz.palindromeTriple
#print axioms Collatz.onlyThree
#print axioms Collatz.palindromePair
#print axioms Collatz.twoStep
#print axioms Collatz.confined
#print axioms Collatz.sharp
