/-
Let N(y) count the binary palindromes that land on y after 12 odd Collatz steps.

N(685) = 76 and N(721) = 71.

For every other y, either N(y) ≤ 71 or N(y) = ∞.

---

For positive odd n, obtain T(n) by halving 3n + 1 until it is odd.
A binary palindrome reads the same forwards and backwards in base 2
without leading zeros. Only the starting number must be a palindrome.
The counts range over all positive odd starting numbers.

Checking the full proof builds and runs the embedded C certificate generator
with Lean’s leanc in a temporary directory. The Lean kernel verifies the
certificate. The generator needs a little-endian host and 386 MiB of
temporary space for the table.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

meta import Lean
public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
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

def ancestors (y : ℕ) : Set ℕ :=
  {n | Odd n ∧ BinaryPalindrome n ∧ T^[12] n = y}

/-- The number of binary palindromes that land on y after 12 odd Collatz steps.
The value ⊤ means infinitely many. -/
noncomputable def N (y : ℕ) : ℕ∞ := (ancestors y).encard

def Record685 : Prop :=
  N 685 = 76 ∧ N 721 = 71 ∧
  ∀ y : ℕ, y ≠ 685 → y ≠ 721 → N y ≤ 71 ∨ N y = ⊤

end Collatz

/-! ## Proofs -/


/-
Each natural number encodes one bit at each of 2^24 positions. A list
of these numbers encodes a column of natural numbers, low bit first.
The next lemmas express the checks at any one position.
-/
namespace Packed
set_option maxHeartbeats 2000000
set_option autoImplicit false

abbrev V := List Nat
def size : Nat := 16777216
def mask (n : Nat) := (1 <<< n) - 1
def allBits := mask size
def inv (x : Nat) := allBits ^^^ x
def mux (b x y : Nat) := y ^^^ (b &&& (x ^^^ y))
def ok (x : Nat) := x &&& allBits = allBits
def val (i : Nat) : V → Nat
 | [] => 0
 | a::as => (a.testBit i).toNat + 2*val i as

variable {i : Nat}

@[simp] theorem bitMask (k i : Nat) : (mask k).testBit i = decide (i < k) := by
  simp [mask,Nat.shiftLeft_eq]
theorem bitAll (h : i < size) : allBits.testBit i = true := by simp [allBits,h]
theorem bitInv (h : i < size) (x : Nat) : (inv x).testBit i = !(x.testBit i) := by
  simp [inv,bitAll h]
theorem bitMux (i b x y : Nat) : (mux b x y).testBit i =
    if b.testBit i then x.testBit i else y.testBit i := by
  simp only [mux,Nat.testBit_and,Nat.testBit_xor]
  cases b.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
theorem readOk {x : Nat} (hx : ok x) (h : i < size) : x.testBit i = true := by
  simpa [bitAll h] using congrArg (fun a => a.testBit i) hx

def fill (x : V) (n : Nat) := x ++ List.replicate (n-x.length) 0
theorem valFill (i : Nat) (x : V) (n : Nat) : val i (fill x n) = val i x := by
  unfold fill
  generalize n - x.length = k
  induction x with
  | nil => simp; induction k <;> simp_all [List.replicate_succ,val]
  | cons a as ih => simp [val,ih]
theorem lenFill (x : V) (n : Nat) : n ≤ (fill x n).length := by
  simp [fill]; omega

def hd (x : V) := x.headD 0
theorem splitVal (i : Nat) (x : V) :
    val i x = ((hd x).testBit i).toNat + 2*val i x.tail := by
  cases x <;> simp [hd,val]

def sumAux : V → V → Nat → V
  | [],_,c => [c]
  | a::as,y,c =>
    let b := hd y
    (a ^^^ b ^^^ c) :: sumAux as y.tail ((a &&& b) ||| ((a ^^^ b) &&& c))
def plus (x y : V) := sumAux (fill x y.length) y 0

theorem sumAuxVal (i : Nat) (x y : V) (c : Nat) (h : y.length ≤ x.length) :
    val i (sumAux x y c) = val i x + val i y + (c.testBit i).toNat := by
  induction x generalizing y c with
  | nil => simp at h; subst y; simp [sumAux,val]
  | cons a as ih =>
    have hl : y.tail.length ≤ as.length := by simp at h ⊢; omega
    rw [sumAux,val,ih _ _ hl,val,splitVal i y]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
    cases a.testBit i <;> cases (hd y).testBit i <;> cases c.testBit i <;>
      simp <;> omega

@[simp] theorem plusVal (i : Nat) (x y : V) : val i (plus x y) = val i x + val i y := by
  simp [plus,sumAuxVal _ _ _ _ (lenFill x y.length),valFill]

def diffAux : V → V → Nat
  | [],_ => 0
  | a::as,y => (a ^^^ hd y) ||| diffAux as y.tail
def eq (x y : V) := inv (diffAux (fill x y.length) y)
def ltAux : V → V → Nat → Nat
  | [],_,c => c
  | a::as,y,c => ltAux as y.tail (mux (a ^^^ hd y) (hd y) c)
def lt (x y : V) := ltAux (fill x y.length) y 0

theorem diffAuxVal (i : Nat) (x y : V) (h : y.length ≤ x.length) :
    (diffAux x y).testBit i = decide (val i x ≠ val i y) := by
  induction x generalizing y with
  | nil => simp at h; subst y; simp [diffAux,val]
  | cons a as ih =>
    have hl : y.tail.length ≤ as.length := by simp at h ⊢; omega
    rw [diffAux,Nat.testBit_or,Nat.testBit_xor,ih _ hl,val,splitVal i y]
    cases a.testBit i <;> cases (hd y).testBit i <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem ltAuxVal (i : Nat) (x y : V) (c : Nat) (h : y.length ≤ x.length) :
    (ltAux x y c).testBit i = decide (val i x < val i y + (c.testBit i).toNat) := by
  induction x generalizing y c with
  | nil => simp at h; subst y; cases hc : c.testBit i <;> simp [ltAux,val,hc]
  | cons a as ih =>
    have hl : y.tail.length ≤ as.length := by simp at h ⊢; omega
    rw [ltAux,ih _ _ hl,bitMux,Nat.testBit_xor,val,splitVal i y]
    cases a.testBit i <;> cases (hd y).testBit i <;> cases c.testBit i <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem bitEq (h : i < size) (x y : V) :
    (eq x y).testBit i = decide (val i x = val i y) := by
  simp [eq,bitInv h,diffAuxVal _ _ _ (lenFill x y.length),valFill]
@[simp] theorem bitLt (i : Nat) (x y : V) :
    (lt x y).testBit i = decide (val i x < val i y) := by
  simp [lt,ltAuxVal _ _ _ _ (lenFill x y.length),valFill]

def twice (x : V) := 0::x
def thrice (x : V) := plus x (twice x)
def pick (b : Nat) (x : V) := x.map (b &&& ·)
def lo (x : V) := hd x
@[simp] theorem valTwice (i : Nat) (x : V) : val i (twice x) = 2*val i x := by
  simp [twice,val]
@[simp] theorem valThrice (i : Nat) (x : V) : val i (thrice x) = 3*val i x := by
  simp [thrice]; omega
@[simp] theorem valPick (i b : Nat) (x : V) :
    val i (pick b x) = if b.testBit i then val i x else 0 := by
  induction x <;> cases h : b.testBit i <;> simp_all [pick,val]
@[simp] theorem bitLo (i : Nat) (x : V) :
    (lo x).testBit i = decide (val i x % 2 = 1) := by
  rw [lo,splitVal i x]
  cases (hd x).testBit i <;> simp

def conAux : Nat → Nat → V
  | 0,_ => []
  | k+1,n => (if n%2 == 1 then allBits else 0)::conAux k (n/2)
def con (n : Nat) := conAux n.log2.succ n
theorem conAuxVal (h : i < size) (k n : Nat) (hn : n < 2^k) :
    val i (conAux k n) = n := by
  induction k generalizing n with
  | zero => simp [conAux,val]; simp at hn; omega
  | succ k ih =>
    rw [conAux,val,ih _ (by rw [Nat.pow_succ] at hn; omega)]
    split <;> simp_all [bitAll h] <;> omega
theorem conVal (h : i < size) (n : Nat) : val i (con n) = n := by
  exact conAuxVal h _ n (Nat.lt_log2_self)
end Packed

namespace Packed

/-- Exchange disjoint pairs of positions distance d apart, as selected by m. -/
def swap (d m x : Nat) : Nat :=
  let z := (x ^^^ (x >>> d)) &&& m
  x ^^^ z ^^^ (z <<< d)

/-- The 47 layers for 2^24 positions use the symmetric layout of a Beneš
network. See V. E. Beneš, “Optimal Rearrangeable Multistage Connecting
Networks” (1964), https://doi.org/10.1002/j.1538-7305.1964.tb04103.x.
We check the supplied swaps directly. No rearrangeability theorem is needed. -/
def stride (k : Nat) := 1 <<< min k (46-k)
def route : V → Nat → Nat
  | [], x => x
  | a::as, x => swap (stride as.length) a (route as x)
def legal : V → Prop
  | [] => True
  | a::as =>
    let d := stride as.length
    a &&& (a <<< d) = 0 ∧ a <<< d < (1 <<< size) ∧ legal as

def switch (d m i : Nat) :=
  if m.testBit i then i+d else if (m <<< d).testBit i then i-d else i

theorem noBoth {m d i : Nat} (h : m &&& (m <<< d) = 0)
    (h1 : m.testBit i) : (m <<< d).testBit i = false := by
  simpa [h1] using congrArg (fun x => x.testBit i) h

theorem switchTwice (d m i : Nat) (h : m &&& (m <<< d) = 0) :
    switch d m (switch d m i) = i := by
  by_cases a : m.testBit i
  · have b : (m <<< d).testBit (i+d) = true := by simp [a]
    have c : m.testBit (i+d) = false := by
      by_contra! he
      simp at he
      exact Bool.noConfusion (b.symm.trans (noBoth h he))
    simp [switch,a,b,c]
  · by_cases b : (m <<< d).testBit i
    · have c := b
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at c
      simp [switch,a,b,c.2]
      omega
    · simp [switch,a,b]

theorem switchBound {d m i : Nat} (h : m <<< d < (1 <<< size)) (hi : i < size) :
    switch d m i < size := by
  unfold switch
  split
  · rename_i a
    by_contra! e
    have b : (m <<< d).testBit (i+d) = true := by simp [a]
    rw [Nat.shiftLeft_eq 1,one_mul] at h
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) e))] at b
    exact Bool.noConfusion b
  · split <;> omega

theorem swapBit (d m i x : Nat) (h : m &&& (m <<< d) = 0) :
    (swap d m x).testBit i = x.testBit (switch d m i) := by
  have both := noBoth (i:=i) h
  rw [Nat.testBit_shiftLeft] at both
  simp only [swap,switch,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.add_comm d i]
  by_cases le : d ≤ i
  · rw [show d+(i-d)=i by omega]
    cases a : m.testBit i <;> cases b : m.testBit (i-d) <;>
      simp [le,a,b] at both ⊢;
      cases x.testBit i <;> cases x.testBit (i-d) <;> cases x.testBit (i+d) <;> rfl
  · cases m.testBit i <;> simp [le]

def addr : V → Nat → Nat
  | [], i => i
  | a::as,i => addr as (switch (stride as.length) a i)
theorem routing {m : V} (h : legal m) :
    Function.Injective (addr m) ∧ (∀ i, i < size → addr m i < size) ∧
    ∀ i x, (route m x).testBit i = x.testBit (addr m i) := by
  induction m with
  | nil => exact ⟨fun _ _ e => e,fun _ hi => hi,fun _ _ => rfl⟩
  | cons a as ih =>
    rw [legal] at h
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨hin,hb,hs⟩ := ih h3
    refine ⟨?_,fun i hi => hb _ (switchBound h2 hi),fun i x => ?_⟩
    · intro i j e
      rw [addr,addr] at e
      have z := congrArg (switch (stride as.length) a) (hin e)
      rwa [switchTwice _ _ _ h1,switchTwice _ _ _ h1] at z
    · rw [route,swapBit _ _ _ _ h1,hs,addr]

end Packed

namespace Packed

/-- The left and right states are (a,u) and (b,v), with powers of three
in place of their exponents. The tag distinguishes the two lifts.
A zero right power marks an input used to seed the search. -/
structure Row where
  a : Nat
  u : Nat
  b : Nat
  v : Nat
  tag : Nat

def A (t : V) := t.take 20
def U (t : V) := (t.drop 20).take 20
def B (t : V) := (t.drop 40).take 21
def W (t : V) := (t.drop 61).take 21
def F (t : V) := (t.drop 82).take 1
def Q (t : V) := t.drop 83
def row (t : V) (i : Nat) : Row :=
  ⟨val i (A t),val i (U t),val i (B t),val i (W t),val i (F t)⟩
def code (t : V) := W t ++ U t ++ A t ++ B t
def key (t : V) (i : Nat) := val i (code t)
def shift (k : Nat) (t : V) := t.map (· >>> k)
def imp (p q : Nat) := inv p ||| q
def nextIndex (x : V) := eq (shift 1 x) (plus x (con 1)) ||| inv (mask (size-1))
def firstIndex (x : V) := eq x (con 0) ||| inv 1
def sorted (t : V) :=
  (inv (lt (shift 1 (code t)) (code t)) &&& inv (eq (shift 1 (B t)) (con 0))) |||
   eq (B t) (con 0) ||| inv (mask (size-1))
def apart (t : V) := inv (eq (code t) (shift 71 (code t))) |||
   inv (eq (B t) (con 531441)) ||| inv (mask (size-71)) |||
   (eq (A t) (con 1) &&& (inv (lo (W t)) ||| eq (W t) (con 685) |||
    eq (W t) (con 1) ||| eq (W t) (con 11) ||| eq (W t) (con 173) |||
    eq (W t) (con 177149) ||| eq (W t) (con 354295))) |||
   (eq (A t) (con 3) &&&
     ((eq (U t) (con 1) &&& (eq (W t) (con 354293) ||| eq (W t) (con 354295))) |||
       (eq (U t) (con 2) &&& eq (W t) (con 177149))))

def excluded (a u v : Nat) : Prop :=
  (a = 1 ∧ (v%2 = 0 ∨ v = 685 ∨ v = 1 ∨ v = 11 ∨ v = 173 ∨ v = 177149 ∨ v = 354295)) ∨
  (a = 3 ∧ ((u = 1 ∧ (v = 354293 ∨ v = 354295)) ∨ (u = 2 ∧ v = 177149)))

variable {i : Nat}
theorem bitImp (h : i < size) (p q : Nat) :
    (imp p q).testBit i = true ↔ (p.testBit i = true → q.testBit i = true) := by
  simp only [imp,Nat.testBit_or,bitInv h]
  cases p.testBit i <;> simp
theorem valMap (x : V) (f : Nat → Nat) (i j : Nat)
    (h : ∀ a, (f a).testBit i = a.testBit j) :
    val i (x.map f) = val j x := by
  induction x <;> simp_all [val]
theorem rowRoute (t m : V) (i : Nat) (h : legal m) :
    row (t.map (route m)) i = row t (addr m i) := by
  simp only [row,A,B,U,W,F,← List.map_drop,← List.map_take,
    valMap _ _ i _ ((routing h).2.2 i)]
theorem valShift (i k : Nat) (x : V) : val i (shift k x) = val (i+k) x := by
  exact valMap _ _ _ _ (fun a => by simp [Nat.add_comm])
theorem valAppend (i : Nat) (x y : V) : val i (x++y) =
    val i x + 2^x.length * val i y := by
  induction x <;> simp_all [val,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_add]
  omega

theorem sameKey {i j : Nat} {t : V}
    (ha : (row t i).a = (row t j).a) (hu : (row t i).u = (row t j).u)
    (hb : (row t i).b = (row t j).b) (hv : (row t i).v = (row t j).v) :
    key t i = key t j := by
  simp only [row] at ha hu hb hv
  simp only [key,code,valAppend,ha,hu,hb,hv]

theorem indexCorrect {x : V} (hz : ok (firstIndex x)) (hs : ok (nextIndex x))
    (hi : i < size) : val i x = i := by
  induction i with
  | zero =>
    have h := readOk hz hi
    simp only [firstIndex,Nat.testBit_or,bitEq hi,bitInv hi,conVal hi,Nat.testBit_one_zero] at h
    simpa using h
  | succ i ih =>
    have h0 : i < size := by omega
    have h1 : i < size - 1 := by omega
    have h := readOk hs h0
    simpa [nextIndex,bitEq h0,bitInv h0,valShift,conVal h0,h1,ih h0] using h

theorem monotone {t : V} (hs : ok (sorted t)) {i j : Nat} (h : i ≤ j) (hj : j < size)
    (h0 : (row t i).b ≠ 0) : key t i ≤ key t j ∧ (row t j).b ≠ 0 := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨le_rfl,h0⟩
  | succ j hj' ih =>
    have hj0 : j < size := by omega
    have h1 : j < size-1 := by omega
    have z := readOk hs hj0
    specialize ih hj0
    have hh : val j (B t) ≠ 0 := ih.2
    simp [sorted,bitInv hj0,bitEq hj0,conVal hj0,valShift,h1,hh] at z
    exact ⟨ih.1.trans z.1,z.2⟩

theorem spaced {t : V} (hs : ok (apart t)) (hi : i+71 < size)
    (hb : (row t i).b = 531441) (he : ¬excluded (row t i).a (row t i).u (row t i).v) :
    key t i ≠ key t (i+71) := by
  have h0 : i < size := by omega
  have h1 : i < size-71 := by omega
  have z := readOk hs h0
  simp only [row] at hb he
  simp [apart,bitInv h0,bitEq h0,valShift,conVal h0,h1,hb,or_assoc] at z
  simp only [excluded] at he
  exact z.resolve_right he
end Packed

namespace Packed

/-- Check the seed addresses for carries at level 3*p. For each carry
there are three seeds, the empty centre and the two one-bit centres. -/
def level (x t : V) (p : Nat) :=
  let k := x.drop 3
  imp (inv (lt k (con p)) &&& lt k (con (2*p)) &&&
    inv (lo (x.drop 1) &&& lo (x.drop 2)))
    (eq (B t) (con 0) &&& eq (A t) (con (3*p)) &&&
     eq (plus (U t) (A t)) (plus (thrice k) (plus (con 1) [lo x]))
     )
def seedBase (t : V) := eq (B t) (con 0) &&& inv (eq (A t) (con 0))
def seedCopy (t e : V) := imp (seedBase t)
    (eq (A e) (A t) &&& eq (U e) (U t) &&& eq (F e) (con 0))
def seedNil (x t e : V) :=
  imp (seedBase t &&& inv (lo (x.drop 1) ||| lo (x.drop 2)))
    (eq (B e) (A t) &&& eq (W e) (U t))
def rightStep (b w : V) (d : Nat) (e : V) :=
  let l := plus w (pick d b)
  mux (lo l)
    (eq (B e) (thrice b) &&& eq (twice (W e)) (plus (thrice l) (con 1)))
    (eq (B e) b &&& eq (twice (W e)) l)
def seedBit (x t e : V) :=
  imp (seedBase t &&& (lo (x.drop 1) ||| lo (x.drop 2)))
    (rightStep (A t) (U t) (lo (x.drop 2)) e)

def cycleV (t : V) :=
  let pair := fun u v => eq (U t) (con u) &&& eq (W t) (con v)
  eq (A t) (B t) &&&
    ((eq (A t) (con 3) &&& eq (plus (U t) (W t)) (con 3)) |||
     (eq (A t) (con 9) &&& (pair 1 8 ||| pair 8 1 ||| pair 2 4 |||
        pair 4 2 ||| pair 5 7 ||| pair 7 5)))
def digit (t : V) := inv (lt (twice (U t)) (A t))
def active (t : V) :=
  inv (eq (B t) (con 0)) &&& inv (lt (con 531441) (B t)) &&&
  inv (cycleV t) &&& inv (eq (B t) (con 531441) &&& (lo (W t) ^^^ digit t))
def leftEdge (t e : V) := imp (active t)
    (eq (A e) (A t) &&& eq (plus (U e) (pick (digit t) (A t))) (twice (U t)) &&&
     eq (F e) (con 0))
def rightEdge (t e : V) := imp (active t)
    (rightStep (B t) (W t) (digit t) e)
def veto (t e : V) :=
  let m := thrice (thrice (Q t))
  let isR := fun r => eq (U e) (plus m (con r))
  eq (A t) (con 1) ||| (lt (con 3) (A t) &&& isR 1) ||| isR 2 ||| isR 5 ||| isR 8
def oddEdge (t e o : V) := imp (active t &&& inv (veto t e))
  (eq (thrice (A o)) (A t) &&& eq (plus (thrice (U o)) (con 1)) (U e) &&&
   eq (B o) (B e) &&& eq (W o) (W e) &&& eq (F o) (con 1))

def next (b v d : Nat) : Nat × Nat :=
  let w := v + if d = 1 then b else 0
  if w%2 = 1 then (3*b,(3*w+1)/2) else (b,w/2)
def cycle (r : Row) := r.a = r.b ∧
   ((r.a = 3 ∧ r.u+r.v = 3) ∨ (r.a = 9 ∧
    ((r.u=1 ∧ r.v=8) ∨ (r.u=8 ∧ r.v=1) ∨ (r.u=2 ∧ r.v=4) ∨
     (r.u=4 ∧ r.v=2) ∨ (r.u=5 ∧ r.v=7) ∨ (r.u=7 ∧ r.v=5))))
def dig (r : Row) := if 2*r.u < r.a then 0 else 1
def live (r : Row) := r.b ≠ 0 ∧ r.b ≤ 531441 ∧ ¬cycle r ∧
    (r.b = 531441 → r.v%2 = dig r)
def oddOK (a u : Nat) := (a = 3 ∧ u = 1) ∨ (a > 3 ∧ u%3 = 1 ∧ u%9 ≠ 1)
def right (r : Row) := next r.b r.v (dig r)
def z (r : Row) := 2*r.u - if dig r = 1 then r.a else 0

def levels (x t : V) : Nat → Nat
  | 0 => allBits
  | j+1 => level x t (3^j) &&& levels x t j

def invalid : V → Nat
  | [] => 0
  | a::as =>
    let l := a <<< stride as.length
    (a &&& l) ||| (l >>> size) ||| invalid as

structure Checked (x t e o m n : V) : Prop where
  me : invalid m = 0
  mo : invalid n = 0
  em : t.map (route m) = e
  om : t.map (route n) = o
  ix : ok (firstIndex x)
  nx : ok (nextIndex x)
  so : ok (sorted t)
  ap : ok (apart t)
  se : ok (levels x t 12)
  sc : ok (seedCopy t e)
  sn : ok (seedNil x t e)
  sb : ok (seedBit x t e)
  le : ok (leftEdge t e)
  re : ok (rightEdge t e)
  oe : ok (oddEdge t e o)

def certificate := ∃ x t e o m n, Checked x t e o m n
end Packed

namespace Packed
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {i : Nat} {x t e o m n : V}
theorem valid {m : V} (h : invalid m = 0) : legal m := by
  induction m with
  | nil => trivial
  | cons a as ih =>
    simp only [invalid,Nat.or_eq_zero_iff] at h
    rw [legal]
    exact ⟨h.1.1,by simpa [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
      using h.1.2,ih h.2⟩

theorem getLevel {p j : Nat} (hp : p < j) (h : (levels x t j).testBit i) :
    (level x t (3^p)).testBit i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [levels,Nat.testBit_and,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl|hlt
    · exact h.1
    · exact ih hlt h.2

theorem valDrop (i : Nat) (x : V) (k : Nat) : val i (x.drop k) = val i x / 2^k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have a := splitVal i x
    have b : val i x.tail = val i x / 2 := by
      rw [a]; cases (hd x).testBit i <;> simp; omega
    rw [← List.drop_tail,ih,b,Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem stepOK {a u : V} {d : Nat} (hi : i < size)
    (hs : (rightStep a u d e).testBit i) :
    ((row e i).b,(row e i).v) = next (val i a) (val i u) (d.testBit i).toNat := by
  simp only [rightStep,bitMux,bitLo,plusVal,valPick,Nat.testBit_and,
    bitEq hi,decide_eq_true_eq,valThrice,valTwice,conVal hi] at hs
  simp only [row,next]
  cases hd : d.testBit i <;> simp [hd] at hs ⊢ <;> split at hs <;>
    split <;> simp <;> omega

theorem bitDigit (t : V) (hi : i < size) :
    ((digit t).testBit i).toNat = dig (row t i) := by
  simp only [digit,bitInv hi,bitLt,valTwice,dig,row]
  by_cases h : 2*val i (U t) < val i (A t) <;> simp [h]

theorem isActive (hi : i < size) (hr : live (row t i)) : (active t).testBit i := by
  obtain ⟨hb,hm,hc,hh⟩ := hr
  have c : (cycleV t).testBit i ≠ true := by
    simpa only [ne_eq,cycleV,cycle,row,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
      bitEq hi,conVal hi,plusVal,decide_eq_true_eq,or_assoc] using hc
  have a : (lo (W t) ^^^ digit t).testBit i = false ∨ val i (B t) ≠ 531441 := by
    by_cases h : val i (B t) = 531441
    · left
      specialize hh h
      rw [← bitDigit _ hi] at hh
      change val i (W t)%2 = _ at hh
      rw [Nat.testBit_xor,bitLo,hh]
      cases (digit t).testBit i <;> rfl
    · exact Or.inr h
  simp only [row] at hb hm
  simp only [active,Nat.testBit_and,bitInv hi,bitEq hi,bitLt,conVal hi]
  rcases a with a|a <;> simp [hb,hm,c,a]

theorem liftEven (s : Checked x t e o m n) (hi : i < size) (hr : live (row t i)) :
    (row e i).a = (row t i).a ∧ (row e i).u = z (row t i) ∧
    ((row e i).b,(row e i).v) = right (row t i) ∧ (row e i).tag = 0 := by
  have a := isActive hi hr
  have l := (bitImp hi _ _).mp (readOk s.le hi) a
  have r := (bitImp hi _ _).mp (readOk s.re hi) a
  have f := stepOK hi r
  rw [bitDigit _ hi] at f
  simp only [Nat.testBit_and,Bool.and_eq_true,bitEq hi,decide_eq_true_eq,plusVal,
    valPick,valTwice,conVal hi] at l
  refine ⟨l.1.1,?_,f,l.2⟩
  have h := l.1.2
  rw [z,← bitDigit _ hi]
  change val i (U e) = 2*val i (U t) - if _ then val i (A t) else 0
  cases hd : (digit t).testBit i <;> simp [hd] at h ⊢ <;> omega

theorem liftOdd (s : Checked x t e o m n) (hi : i < size) (hr : live (row t i))
    (hz : oddOK (row t i).a (z (row t i))) :
    3*(row o i).a = (row t i).a ∧ 3*(row o i).u+1 = z (row t i) ∧
    ((row o i).b,(row o i).v) = right (row t i) ∧ (row o i).tag = 1 := by
  obtain ⟨_,hu,hv,_⟩ := liftEven s hi hr
  rw [← hu] at hz
  have g : (veto t e).testBit i = false := by
    simp only [oddOK,row] at hz
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq,veto,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      bitEq hi,bitLt,decide_eq_true_eq,conVal hi,plusVal,valThrice]
    omega
  have h := (bitImp hi _ _).mp (readOk s.oe hi)
    (by rw [Nat.testBit_and,isActive hi hr,bitInv hi,g];rfl)
  simp only [Nat.testBit_and,Bool.and_eq_true,bitEq hi,decide_eq_true_eq,plusVal,
    valThrice,conVal hi] at h
  rw [← hu,← hv]
  exact ⟨h.1.1.1.1,h.1.1.1.2,Prod.ext h.1.1.2 h.1.2,h.2⟩
end Packed

namespace Packed
variable {i j u k : Nat} {x t e o m n : V}

def start (j u k : Nat) := 8*(3^j + u/3) + 2*k + (u%3-1)
def firstPair (a u k : Nat) := if k = 0 then (a,u) else next a u (k-1)

theorem startBounds (hj : j < 12) (hu : u < 3^(j+1)) (hk : k < 3) :
    start j u k < size := by
  have hh : 3^j ≤ 177147 := Nat.pow_le_pow_right (n:=3) (by decide) (show j ≤ 11 by omega)
  rw [Nat.pow_succ] at hu
  unfold start size; omega

theorem startsHere (s : Checked x t e o m n)
    (hj : j < 12) (hu : u < 3^(j+1)) (hu' : u%3 ≠ 0) (hk : k < 3)
    (hi : i = start j u k) :
    (row t i).b = 0 ∧ (row e i).a = 3^(j+1) ∧ (row e i).u = u ∧
    ((row e i).b,(row e i).v) = firstPair (3^(j+1)) u k ∧ (row e i).tag = 0 := by
  have bound : i < size := hi ▸ startBounds hj hu hk
  have hx := indexCorrect s.ix s.nx bound
  have hf := (bitImp bound _ _).mp (getLevel hj (readOk s.se bound))
  simp only [Nat.testBit_and,bitInv bound,bitLt,bitEq bound,bitLo,valDrop,hx,conVal bound,
    plusVal,valThrice,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hq : i / 8 = 3^j+u/3 := by unfold start at hi; omega
  have hm : i / 2 % 2 = k % 2 := by unfold start at hi; omega
  have hn : i / 4 % 2 = k / 2 := by
    unfold start at hi
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> omega
  rw [Nat.pow_succ] at hu
  have ho : i%2 = u%3-1 := by unfold start at hi; omega
  have h := hf (by
    simp [hq,hm,hn]
    omega)
  have ha : val i (A t) = 3^(j+1) := by rw [h.1.2,Nat.pow_succ,Nat.mul_comm]
  have hv : val i (U t) = u := by
    have g := h.2
    simp only [val,bitLo,hx] at g
    simp only [h.1.2,ho] at g
    rcases (show u%3=1 ∨ u%3=2 by omega) with hr|hr <;> simp [hr] at g <;> omega
  have base : (seedBase t).testBit i := by
    simp [seedBase,bitEq bound,bitInv bound,conVal bound,h.1.1,ha]
  have sc := (bitImp bound _ _).mp (readOk s.sc bound) base
  simp only [Nat.testBit_and,Bool.and_eq_true,bitEq bound,decide_eq_true_eq,ha,hv,conVal bound] at sc
  refine ⟨h.1.1,sc.1.1,sc.1.2,?_,sc.2⟩
  have hl : (lo (x.drop 1)).testBit i = decide (k%2=1) := by rw [bitLo,valDrop,hx];exact congrArg (fun a => decide (a=1)) hm
  have hr : (lo (x.drop 2)).testBit i = decide (k/2=1) := by rw [bitLo,valDrop,hx];exact congrArg (fun a => decide (a=1)) hn
  by_cases h0 : k=0
  · have sn := (bitImp bound _ _).mp (readOk s.sn bound)
      (by simp only [Nat.testBit_and,Nat.testBit_or,base,bitInv bound,hl,hr,h0];rfl)
    simp only [Nat.testBit_and,Bool.and_eq_true,bitEq bound,decide_eq_true_eq,ha,hv] at sn
    simp only [firstPair,h0,ite_true]; exact Prod.ext sn.1 sn.2
  · have sb := (bitImp bound _ _).mp (readOk s.sb bound)
      (by simp only [Nat.testBit_and,Nat.testBit_or,base,hl,hr];simp;omega)
    have st := stepOK bound sb
    simp only [firstPair,h0,ite_false]
    rw [← ha,← hv,st,hr]
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> rfl
end Packed

namespace Packed

def centre (i : Nat) : List Nat := if i/2%4 = 0 then [] else [i/4%2]
def outer (r s : Row) (w : List Nat) :=
  if r.b = 0 ∨ s.a = 1 then w else dig r :: (w ++ [dig r])
def send (t m n : V) (j : Nat) := if (row t j).tag = 0 then addr m else addr n

/-- A row records a word obtained from a seed by repeated lifting.
The two injections and the tag let us recover its unique predecessor. -/
inductive Built (t m n : V) : Nat → List Nat → Prop where
  | root {i : Nat} (h : (row t i).b = 0) : Built t m n i (centre i)
  | link {i j : Nat} {w : List Nat} (hb : (row t j).b ≠ 0) (he : send t m n j i = j)
      (inner : Built t m n i w) : Built t m n j (outer (row t i) (row t j) w)

variable {x t e o m n : V} {i : Nat} {w w' : List Nat}
theorem uniqueCode (s : Checked x t e o m n)
    (h : Built t m n i w) (h' : Built t m n i w') : w = w' := by
  induction h generalizing w' with
  | root h => cases h' with
    | root => rfl
    | link hb => contradiction
  | @link i j w hb he inner ih =>
    cases h' with
    | root => contradiction
    | @link k _ v hb' he' inner' =>
      have a : Function.Injective (send t m n j) := by
        unfold send
        split
        · exact (routing (valid s.me)).1
        · exact (routing (valid s.mo)).1
      have eq := a (he.trans he'.symm)
      subst k
      rw [ih inner']

theorem visitE (s : Checked x t e o m n) (h : Built t m n i w)
    (hb : (row e i).b ≠ 0) (ht : (row e i).tag = 0) :
    Built t m n (addr m i) (outer (row t i) (row e i) w) := by
  have he : row e i = row t (addr m i) := by rw [← s.em,rowRoute _ _ _ (valid s.me)]
  rw [he] at hb ht ⊢
  exact .link hb (by simp [send,ht]) h

theorem visitO (s : Checked x t e o m n) (h : Built t m n i w)
    (hb : (row o i).b ≠ 0) (ht : (row o i).tag = 1) :
    Built t m n (addr n i) (outer (row t i) (row o i) w) := by
  have he : row o i = row t (addr n i) := by rw [← s.om,rowRoute _ _ _ (valid s.mo)]
  rw [he] at hb ht ⊢
  exact .link hb (by simp [send,ht]) h

def holds (r : Row) (a u b v : Nat) :=
  r.a = a ∧ r.u = u ∧ r.b = b ∧ r.v = v

def present (t m n : V) (a u b v : Nat) (w : List Nat) :=
  ∃ i, i < size ∧ holds (row t i) a u b v ∧ Built t m n i w

/-- Among sorted rows with equal terminal key, take the first position.
A further position at distance at least 71 would contradict the spacing check. -/
theorem limited (s : Checked x t e o m n) {a u v : Nat}
    (he : ¬excluded a u v) :
    ∃ l : List (List Nat), l.length ≤ 71 ∧ ∀ w, present t m n a u 531441 v w → w ∈ l := by
  classical
  let f (i : Nat) := if h : ∃ w, Built t m n i w then h.choose else []
  by_cases ex : ∃ i, i < size ∧ holds (row t i) a u 531441 v
  · let i := Nat.find ex
    obtain ⟨hi,ha,hu,hb,hv⟩ := Nat.find_spec ex
    refine ⟨(List.range 71).map (fun d => f (i+d)),by simp,?_⟩
    rintro w ⟨j,hj,⟨ja,ju,jb,jv⟩,hw⟩
    have leij : i ≤ j := Nat.find_min' ex ⟨hj,ja,ju,jb,jv⟩
    have ltj : j < i+71 := by
      by_contra! h
      have nz : (row t i).b ≠ 0 := by rw [show (row t i).b = _ from hb]; decide
      have h1 := monotone s.so (show i ≤ i+71 by omega) (h.trans_lt hj) nz
      have h2 := monotone s.so h hj h1.2
      have h3 : key t i = key t j :=
        sameKey (ha.trans ja.symm) (hu.trans ju.symm) (hb.trans jb.symm) (hv.trans jv.symm)
      exact spaced s.ap (h.trans_lt hj) hb (by rwa [ha,hu,hv])
        (le_antisymm h1.1 (h2.1.trans h3.ge))
    refine List.mem_map.mpr ⟨j-i,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le leij]
    have exw : ∃ w, Built t m n j w := ⟨w,hw⟩
    unfold f; split
    · exact uniqueCode s exw.choose_spec hw
    · contradiction
  · refine ⟨[],by simp,?_⟩
    rintro w ⟨i,hi,hr,_⟩
    exact (ex ⟨i,hi,hr⟩).elim
end Packed
namespace Packed
theorem levelZero (x t : V) : ok (levels x t 0) := by simp [levels,ok]
theorem addLevel (x t : V) (j : Nat) (h : ok (level x t (3^j)))
    (hs : ok (levels x t j)) : ok (levels x t (j+1)) := by
  unfold ok at *
  rw [levels,Nat.and_assoc,hs,h]

theorem mapStep (m : V) (x y : Nat) (xs ys : V)
    (ha : route m x = y) (hb : xs.map (route m) = ys) :
    (x::xs).map (route m) = y::ys := by rw [List.map_cons,ha,hb]
theorem mapZero (m : V) : ([] : V).map (route m) = [] := rfl
theorem found (x t e o m n : V) (h : Checked x t e o m n) : certificate :=
  ⟨x,t,e,o,m,n,h⟩

open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private meta def word (xs : ByteArray) : Nat → Nat → Nat
  | 0, i => xs[i]!.toNat
  | n+1, i => word xs n i ||| (word xs n (i+(1<<<n)) <<< (8<<<n))

private meta def loadWords (path : System.FilePath) : IO (Array Nat) := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 193 * (1<<<21) do throw <| IO.userError "incorrect certificate length"
  let mut xs := #[]
  for i in [:193] do
    xs := xs.push (word bytes 21 (i <<< 21))
    if i % 32 == 0 then IO.eprintln s!"read {i} columns"
  return xs

private meta def fullMask : Nat := (1 <<< 16777216)-1
private meta def iseq (x y : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) x y
private meta def reflex (x : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) x
private meta def nilV := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
private meta def consV (x r : Expr) := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) x r
private meta def natList (xs : List Nat) : Expr :=
  xs.foldr (fun x r => consV (mkRawNatLit x) r) nilV

private meta def register (nm : Name) (ty pf : Expr) : CoreM Expr := do
  let declName := (← getCurrNamespace) ++ nm
  addDecl <| .thmDecl {name := declName, type := ty, value := pf, levelParams := []}
  return mkConst declName

private meta def mapped (xs ms : List Nat) (label : String) : CoreM (Expr × Expr) := do
  let m := natList ms
  let mut xv := nilV
  let mut yv := nilV
  let mut pf := mkApp (mkConst ``mapZero) m
  let mut j := 0
  for x in xs.reverse do
    let mut y := x
    let mut k := 0
    for a in ms.reverse do
      let d := 1 <<< min k (46-k)
      let z := (y ^^^ (y >>> d)) &&& a
      y := y ^^^ z ^^^ (z <<< d)
      k := k+1
    let xx := mkRawNatLit x
    let yy := mkRawNatLit y
    let ty := iseq (mkApp2 (mkConst ``route) m xx) yy
    let pr ← register (Name.mkSimple s!"{label}_{j}") ty (reflex yy)
    pf := mkApp7 (mkConst ``mapStep) m xx yy xv yv pr pf
    xv := consV xx xv
    yv := consV yy yv
    if j%20 == 0 then IO.eprintln s!"{label} {j}"
    j := j+1
  return (yv,pf)

private meta def certify (xs : Array Nat) : CoreM Unit := do
  let cols := (xs.extract 0 99).toList
  let ms := (xs.extract 99 146).toList.reverse
  let ns := (xs.extract 146 193).toList.reverse
  let t := natList cols
  let m := natList ms
  let n := natList ns
  let x := natList <| (List.range 24).map fun j =>
    let d := 1 <<< j
    (fullMask / ((1 <<< d)+1)) <<< d
  let zero := mkRawNatLit 0
  let me ← register `goodE (iseq (mkApp (mkConst ``invalid) m) zero) (reflex zero)
  let mo ← register `goodO (iseq (mkApp (mkConst ``invalid) n) zero) (reflex zero)
  let (e,he) ← mapped cols ms "even"
  let (o,ho) ← mapped cols ns "odd"
  let args := #[x,t,e,o,m,n]
  let mut pf := mkAppN (mkConst ``Checked.mk) (args ++ #[me,mo,he,ho])
  let mut lev := mkApp2 (mkConst ``levelZero) x t
  for j in [:12] do
    let ty := mkApp (mkConst ``ok) (mkApp3 (mkConst ``level) x t (mkRawNatLit (3^j)))
    let h ← register (Name.mkSimple s!"seed_{j}") ty (reflex (mkConst ``allBits))
    lev := mkApp5 (mkConst ``addLevel) x t (mkRawNatLit j) h lev
  let tests := #[(``firstIndex,#[x]),(``nextIndex,#[x]),(``sorted,#[t]),(``apart,#[t]),
    (``seedCopy,#[t,e]),(``seedNil,#[x,t,e]),
    (``seedBit,#[x,t,e]),(``leftEdge,#[t,e]),(``rightEdge,#[t,e]),(``oddEdge,#[t,e,o])]
  for (fn,params) in tests do
    IO.eprintln s!"checking {fn}"
    let ty := mkApp (mkConst ``ok) (mkAppN (mkConst fn) params)
    let q ← register (fn.appendAfter "_checked") ty (reflex (mkConst ``allBits))
    pf := mkApp pf q
    if fn == ``apart then pf := mkApp pf lev
  discard <| register `validTable (mkConst ``certificate)
    (mkApp (mkAppN (mkConst ``found) args) pf)

/-
The helper only proposes data. Each check above produces a proof by
reflexivity. In particular, a truncated table cannot omit a required
transition, even if the generator's recursion limit is too small.
-/
private meta def generator : String := r#"
// Untrusted witness generator for the packed palindrome checks.
#include <stdint.h>
#include <stddef.h>
// The Lean toolchain supplies a C compiler but may omit the libc headers.
#if __has_include(<stdio.h>) && __has_include(<stdlib.h>)
#include <stdio.h>
#include <stdlib.h>
#else
typedef struct stream FILE;
extern FILE *fopen(const char *, const char *);
extern size_t fwrite(const void *, size_t, size_t, FILE *);
extern int fclose(FILE *);
extern void *calloc(size_t, size_t);
extern void free(void *);
extern void exit(int);
extern void qsort(void *, size_t, size_t, int (*)(const void *,const void *));
#endif

enum { L = 24, N = 1 << L, M = 531441, S = 16 * (M / 3), WORDS = N / 64 };
typedef struct { int a, u, b, v, tag, parent; } Row;
static Row *rows;
static int count = S;
static FILE *out;

static void *alloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    if (!p) exit(2);
    return p;
}
static int cut(int a, int u, int b, int v) {
    return a == b && ((a == 3 && u+v == 3) ||
        (a == 9 &&
         ((u == 1 && v == 8) || (u == 8 && v == 1) || (u == 2 && v == 4) ||
          (u == 4 && v == 2) || (u == 5 && v == 7) || (u == 7 && v == 5))));
}
static void visit(int a, int u, int b, int v, int tag, int parent, int depth) {
    if (count == N || depth > 200) exit(3);
    int i = count++;
    rows[i] = (Row){a, u, b, v, tag, parent};
    if (b > M || cut(a,u,b,v) || (a == 1 && b == M && v%2)) return;
    int d = 2*u/a, z = 2*u-d*a, w = v+d*b;
    if (w%2) {
        if (b == M) return;
        b *= 3;
        w = 3*w+1;
    }
    visit(a,z,b,w/2,0,i,depth+1);
    if (a == 3 && u == 2) visit(1,0,b,w/2,1,i,depth+1);
    if (a > 3 && (z%9 == 4 || z%9 == 7)) visit(a/3,(z-1)/3,b,w/2,1,i,depth+1);
}
static int compare(const void *x, const void *y) {
    int i = *(const int*)x, j = *(const int*)y;
    Row r = rows[i], s = rows[j];
    if (r.b != s.b) return r.b-s.b;
    if (r.a != s.a) return r.a-s.a;
    if (r.u != s.u) return r.u-s.u;
    if (r.v != s.v) return r.v-s.v;
    return i-j;
}
static void put(uint64_t *m, int i) {
    m[i/64] |= (uint64_t)1 << (i%64);
}
static void emit(uint64_t *m, size_t fields) {
    if (fwrite(m, 8, WORDS*fields, out) != WORDS*fields) exit(4);
    free(m);
}
static void network(int *p) {
    int *inv = alloc(N, sizeof(int));
    for (int i=0; i<N; ++i) inv[i] = -1;
    for (int i=0; i<N; ++i) if (p[i] >= 0) {
        if (inv[p[i]] != -1) exit(5);
        inv[p[i]] = i;
    }
    for (int i=0,t=0; i<N; ++i) if (p[i] < 0) {
        while (t<N && inv[t] != -1) ++t;
        if (t == N) exit(6);
        p[i] = t;
        inv[t++] = i;
    }
    uint64_t *m = alloc((2*L-1)*WORDS, 8);
    signed char *c = alloc(N, 1);
    // Alternate colours on cycles to route the permutation in two halves.
    for (int k=0; k<L-1; ++k) {
        int d = 1 << k;
        for (int i=0; i<N; ++i) c[i] = -1;
        for (int i=0; i<N; ++i) if (c[i] < 0) {
            int x = i;
            do {
                c[x] = 0;
                c[x^d] = 1;
                x = inv[p[x^d]^d];
            } while (x != i);
        }
        for (int i=0; i<N; ++i) if (!(i&d)) {
            if (c[i]) {
                put(m+(2*L-2-k)*WORDS, i);
                int tmp = p[i];
                p[i] = p[i^d];
                p[i^d] = tmp;
            }
            if (c[inv[i]]) put(m+k*WORDS, i);
        }
        for (int i=0; i<N; ++i) {
            p[i] = (p[i]&~d)|(i&d);
            inv[p[i]] = i;
        }
    }
    for (int i=0; i<N/2; ++i) if (p[i] != i) put(m+(L-1)*WORDS, i);
    emit(m, 2*L-1);
    free(c);
    free(inv);
    free(p);
}
static void field(uint64_t *m, int i, int x, int len) {
    if (x >> len) exit(7);
    for (int j=0; j<len; ++j) if ((x>>j)&1) put(m+j*WORDS, i);
}
int main(int argc, char **argv) {
    if (argc != 2 || !(out = fopen(argv[1], "wb"))) return 1;
    rows = alloc(N, sizeof(Row));
    for (int a=3; a<=M; a*=3) for (int u=1; u<a; ++u) if (u%3) {
        for (int k=0; k<3; ++k) {
            int i = 8*(a/3+u/3)+2*k+(u%3-1);
            rows[i] = (Row){a,u,0,0,0,0};
            int v = u+(k == 2 ? a : 0), odd = k && v%2;
            visit(a, u, odd ? 3*a : a, k ? (odd ? 3*v+1 : v)/2 : u, 0, i, 0);
        }
    }
    int *order = alloc(count-S, sizeof(int)), *at = alloc(count, sizeof(int));
    for (int i=S; i<count; ++i) order[i-S] = i;
    qsort(order, count-S, sizeof(int), compare);
    for (int i=0; i<S; ++i) at[i] = i;
    for (int i=S; i<count; ++i) at[order[i-S]] = N-count+i;
    free(order);
    int *p[2] = {alloc(N, sizeof(int)), alloc(N, sizeof(int))};
    for (int i=0; i<N; ++i) p[0][i] = p[1][i] = -1;
    uint64_t *m = alloc(99*WORDS, 8);
    for (int j=0; j<count; ++j) {
        Row r = rows[j];
        if (!r.a) continue;
        int i = at[j];
        if (r.b) p[r.tag][at[r.parent]] = i;
        field(m, i, r.a, 20);
        field(m+20*WORDS, i, r.u, 20);
        field(m+40*WORDS, i, r.b, 21);
        field(m+61*WORDS, i, r.v, 21);
        field(m+82*WORDS, i, r.tag, 1);
        field(m+83*WORDS, i, (2*r.u%r.a)/9, 16);
    }
    free(at);
    free(rows);
    emit(m, 99);
    network(p[0]);
    network(p[1]);
    return fclose(out) != 0;
}
"#

private meta def makeTable : IO (Array Nat) := IO.FS.withTempDir fun dir => do
  let src := dir / "pal.c"
  let exe := dir / "pal"
  let data := dir / "table.bin"
  IO.FS.writeFile src generator
  let cc := (← IO.appDir) / "leanc"
  discard <| IO.Process.run {cmd := cc.toString, args := #["-O3",src.toString,"-o",exe.toString]}
  discard <| IO.Process.run {cmd := exe.toString, args := #[data.toString]}
  loadWords data

run_cmd do
  let xs ← makeTable
  liftCoreM (certify xs)

#print axioms validTable
end Packed

namespace Collatz

set_option autoImplicit false

private abbrev Node := ℕ × ℕ

/-- Read one binary digit and apply the shortcut map to the resulting carry
input x. For the map x ↦ x/2 or (3x+1)/2 see D. J. Bernstein and J. C. Lagarias,
“The 3x+1 conjugacy map”, https://websites.umich.edu/lagarias/doc/bernstein.pdf.
The first component counts the odd branches taken. -/
private def step (p : Node) (b : ℕ) : Node :=
  let x := 3 ^ p.1 * b + p.2
  if x % 2 = 0 then (p.1,x/2) else (p.1+1,(3*x+1)/2)

private def good (p : Node) : Bool :=
  1 ≤ p.1 && p.2 < 3 ^ p.1 && p.2 % 3 != 0

/-- Invert a single bit, trying both parities of the previous value. -/
private def prev (q : Node) (b : ℕ) : List Node :=
  [(q.1, 2*q.2 - 3^q.1*b),
   (q.1-1, (2*q.2-1)/3 - 3^(q.1-1)*b)].filter fun z =>
     good z && step z b == q

private abbrev Test := List ℕ → Bool

private def wrap (b : ℕ) (w : List ℕ) := b :: (w ++ [b])

/-- Given the states at the two ends, check the empty and one-bit centres,
then move one bit inwards from both ends. -/
private def check : ℕ → Node → Node → Test → Bool
  | 0, _, _, _ => false
  | k+1, p, q, ok =>
    (p != q || ok []) && [0,1].all fun b =>
      let t := step p b
      (t != q || ok [b]) && (prev q b).all fun z =>
        decide (z.1 < t.1) || check k t z (fun w => ok (wrap b w))

private def run (p : Node) (w : List ℕ) := w.foldl step p

private theorem advance {p : Node} {b : ℕ} (h : good p) (hb : b < 2) :
    good (step p b) ∧ p.1 ≤ (step p b).1 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at *
  have hd : 3 ∣ 3^p.1 * b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have he : 3^p.1 * b ≤ 3^p.1 := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl <;> simp
  unfold step
  dsimp only
  split <;> simp only [pow_succ] <;> omega

private theorem progress {p : Node} {w : List ℕ} (hp : good p)
    (hw : ∀ b ∈ w, b < 2) : good (run p w) ∧ p.1 ≤ (run p w).1 := by
  induction w generalizing p with
  | nil => exact ⟨hp,le_rfl⟩
  | cons b w ih =>
    simp only [List.forall_mem_cons] at hw
    obtain ⟨h,t⟩ := advance hp hw.1
    obtain ⟨h',t'⟩ := ih h hw.2
    exact ⟨h',t.trans t'⟩

private theorem back {p : Node} (hp : good p) (b : ℕ) : p ∈ prev (step p b) b := by
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [hp]⟩
  obtain ⟨i,j⟩ := p
  simp only [step]
  split
  · apply List.mem_cons.mpr
    left
    simp only [Prod.mk.injEq, true_and]
    omega
  · apply List.mem_cons.mpr
    right
    simp only [List.mem_singleton,Prod.mk.injEq,Nat.add_sub_cancel,true_and]
    omega

/-- Check all lengths by removing matching ends. Running out of fuel
rejects the certificate, even when the remaining word might be empty. -/
private theorem sound {k : ℕ} {p q : Node} {ok : Test} {w : List ℕ}
    (hc : check k p q ok) (hp : good p) (hw : w.Palindrome)
    (hd : ∀ b ∈ w, b < 2) (hr : run p w = q) : ok w := by
  induction k generalizing p q ok w with
  | zero => simp [check] at hc
  | succ k ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at hc
    cases hw with
    | nil =>
      change p = q at hr
      simpa [hr] using hc.1
    | singleton b =>
      have hb := hd b (by simp)
      change step p b = q at hr
      simpa [hr] using (hc.2 b (by simp; omega)).1
    | @cons_concat b w hw =>
      have hb := hd b (by simp)
      have h := (hc.2 b (by simp; omega)).2
      let z := run (step p b) w
      have he : step z b = q := by simpa [z,run] using hr
      have ht := (advance hp hb).1
      have hw' : ∀ a ∈ w, a < 2 := fun a ha => hd a (by simp [ha])
      have hz : good z ∧ (step p b).1 ≤ z.1 := progress ht hw'
      have hm : z ∈ prev q b := he ▸ back hz.1 b
      have hc' := h z hm
      simp only [decide_eq_false (Nat.not_lt.mpr hz.2), Bool.false_or] at hc'
      exact ih (ok := fun u => ok (wrap b u)) (w := w) hc' ht hw hw' rfl

/-- Undo the implicit leading zeros and then the leading one. -/
private def trailing (ends : List Node) : ℕ → Node → Bool
  | 0, _ => false
  | k+1, q => (prev q 1).all ends.contains && (prev q 0).all (trailing ends k)

private theorem final_states {ends : List Node} {k : ℕ} {p q : Node} (hc : trailing ends k q)
    (hp : good p) (s : ℕ) (hr : run (step p 1) (List.replicate s 0) = q) :
    p ∈ ends := by
  induction k generalizing q s with
  | zero => simp [trailing] at hc
  | succ k ih =>
    simp only [trailing,Bool.and_eq_true,List.all_eq_true] at hc
    cases s with
    | zero =>
      change step p 1 = q at hr
      subst q
      simpa using hc.1 p (back hp 1)
    | succ s =>
      let z := run (step p 1) (List.replicate s 0)
      have hz : good z := (progress (advance hp (by decide : 1 < 2)).1
        (show ∀ b ∈ List.replicate s 0, b < 2 by simp [List.mem_replicate])).1
      have he : step z 0 = q := by
        rw [List.replicate_succ'] at hr
        simpa [run,z] using hr
      rw [← he] at hc
      exact ih (hc.2 z (back hz 0)) s rfl

private theorem oddPart_eq_ordCompl (n : ℕ) : oddPart n = ordCompl[2] n := by
  rw [oddPart, Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

private theorem oddPart_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  have h2 : ¬ 2 ∣ n := by rw [Nat.odd_iff] at hn; omega
  rw [oddPart, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h2, pow_zero, Nat.div_one]

private theorem oddPart_two_pow_mul (k n : ℕ) : oddPart (2 ^ k * n) = oddPart n := by
  rw [oddPart_eq_ordCompl, oddPart_eq_ordCompl, Nat.ordCompl_mul]
  have h1 : ordCompl[2] (2 ^ k) = 1 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.div_self (Nat.two_pow_pos k)]
  rw [h1, one_mul]

/-- After reading the low digits, the current integer is
3^j times the unread part plus the carry, where j counts odd branches. -/
private def remaining (y : ℕ) (p : Node) (x : ℕ) : Prop :=
  p.1 ≤ 12 ∧ T^[12-p.1] (oddPart x) = y

private theorem halve (n : ℕ) (he : n % 2 = 0) : oddPart (n/2) = oddPart n := by
  have h := oddPart_two_pow_mul 1 (n/2)
  rw [show 2^1 * (n/2) = n by omega] at h
  exact h.symm

private theorem move {y : ℕ} (p : Node) (b z : ℕ)
    (h : remaining y p (3^p.1 * (b + 2*z) + p.2))
    (hs : p.1 = 12 → 3^p.1 * (b + 2*z) + p.2 ≠ y) :
    remaining y (step p b) (3^(step p b).1 * z + (step p b).2) := by
  let x := 3^p.1 * (b + 2*z) + p.2
  have hx : x = 2*(3^p.1 * z) + (3^p.1 * b + p.2) := by unfold x; ring
  obtain ⟨hj,hy⟩ := h
  change T^[12-p.1] (oddPart x) = y at hy
  unfold step
  dsimp only
  split
  · refine ⟨hj,?_⟩
    rw [show 3^p.1 * z + (3^p.1 * b + p.2)/2 = x/2 by omega,
      halve x (by omega)]
    exact hy
  · have ho := oddPart_of_odd (show Odd x from Nat.odd_iff.mpr (by omega))
    rw [ho] at hy
    have ht : p.1 < 12 := by
      by_contra! hn
      have he : p.1 = 12 := by omega
      rw [he] at hy
      exact hs he hy
    refine ⟨by omega,?_⟩
    have h3 : 3^(p.1+1)*z = 3*(3^p.1 * z) := by rw [pow_succ]; ring
    rw [show 3^(p.1+1) * z + (3*(3^p.1*b+p.2)+1)/2 = (3*x+1)/2 by omega,
      halve _ (by omega)]
    rw [show 12-p.1 = 12-(p.1+1)+1 by omega, Function.iterate_succ_apply] at hy
    exact hy

private theorem finish {y : ℕ} (p : Node) (hp : good p) (h : remaining y p p.2) :
    ∃ s, run p (List.replicate s 0) = (12,y) := by
  by_cases done : p.1 = 12 ∧ p.2 = y
  · exact ⟨0,Prod.ext done.1 done.2⟩
  have hm := move (y := y) p 0 0 (by simpa using h) (by simpa using not_and.mp done)
  have ht : remaining y (step p 0) (step p 0).2 := by simpa using hm
  have hg := (advance hp (by decide : 0 < 2)).1
  obtain ⟨s,hs⟩ := finish (y := y) (step p 0) hg ht
  refine ⟨s+1,?_⟩
  rw [List.replicate_succ]
  exact hs
termination_by (12 - p.1,p.2)
decreasing_by
  have hi := ht.1
  have hpos : 0 < p.2 := by
    simp only [good,Bool.and_eq_true,bne_iff_ne] at hp
    omega
  simp only [step, mul_zero, zero_add] at hi ⊢
  split <;> rename_i he
  · apply Prod.Lex.right
    omega
  · apply Prod.Lex.left
    simp [he] at hi
    omega

private theorem consume {y : ℕ} (hylt : y < 3^12) (p : Node) (w : List ℕ) (hp : good p) (hd : ∀ b ∈ w, b < 2)
    (h : remaining y p (3^p.1 * Nat.ofDigits 2 (w ++ [1]) + p.2)) :
    remaining y (step (run p w) 1) (step (run p w) 1).2 := by
  induction w generalizing p with
  | nil =>
    have hm := move (y := y) p 1 0 (by simpa using h) (by intro he; rw [he]; omega)
    simpa [run] using hm
  | cons b w ih =>
    simp only [List.forall_mem_cons] at hd
    rw [List.cons_append, Nat.ofDigits_cons] at h
    have hz : 0 < Nat.ofDigits 2 (w ++ [1]) := by
      rw [Nat.ofDigits_append]
      simp
    have hm := move (y := y) p b (Nat.ofDigits 2 (w ++ [1])) h (by intro he; rw [he]; omega)
    exact ih _ (advance hp hd.1).1 hd.2 hm

private theorem complete {n y : ℕ} {starts : List ℕ} {ends : List Node}
    (hylt : y < 3^12) (hne : T^[12] 1 ≠ y) (htail : trailing ends 32 (12,y))
    (hn : Odd n) (hp : BinaryPalindrome n)
    (hy : T^[12] n = y) (cert : ∀ q ∈ ends, check 48 (1,2) q (fun w => starts.contains (Nat.ofDigits 2 (wrap 1 w))) = true) : n ∈ starts := by
  have h1 : n ≠ 1 := by
    rintro rfl
    exact hne hy
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn0
  rw [Nat.odd_iff.mp hn] at hd
  have hw : (Nat.digits 2 n).Palindrome := List.Palindrome.of_reverse_eq hp
  obtain ⟨w,hpal,he⟩ : ∃ w : List ℕ, w.Palindrome ∧ Nat.digits 2 n = wrap 1 w := by
    generalize Nat.digits 2 n = l at hw hd ⊢
    cases hw with
    | nil => simp at hd
    | singleton b =>
      simp [Nat.digits_eq_nil_iff_eq_zero] at hd
      omega
    | @cons_concat b w h =>
      have hb := List.head_eq_of_cons_eq hd
      exact ⟨w,h,by rw [hb]; rfl⟩
  have hbits : ∀ b ∈ w, b < 2 := by
    intro b hb
    apply Nat.digits_lt_base (m := n) (by decide)
    rw [he]
    simp [wrap,hb]
  have hv : Nat.ofDigits 2 (wrap 1 w) = n := by rw [← he, Nat.ofDigits_digits]
  have hx : remaining y (0,0) (3^0 * (1 + 2 * Nat.ofDigits 2 (w ++ [1])) + 0) := by
    refine ⟨by decide,?_⟩
    rw [pow_zero,one_mul,add_zero,← Nat.ofDigits_cons,show 1 :: (w ++ [1]) = wrap 1 w by rfl,
      hv,oddPart_of_odd hn]
    exact hy
  have hs := move (0,0) 1 (Nat.ofDigits 2 (w ++ [1])) hx (by simp)
  have hgood : good (1,2) := by decide
  let p := run (1,2) w
  have hg : good p := (progress hgood hbits).1
  obtain ⟨s,ht⟩ := finish (y := y) (step p 1) (advance hg (by decide : 1 < 2)).1
    (consume hylt (1,2) w hgood hbits hs)
  have hq := final_states htail hg s ht
  have h := sound (cert p hq) hgood hpal hbits rfl
  simpa [hv] using h

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Target685

/-- All the starting values, in increasing order. -/
def starts : List ℕ := [
  172821, 345365, 1383189, 2765589, 5532437, 22117653, 44237589, 44249877, 88474389,
  88503061, 88537877, 177015573, 177077013, 354114325, 354138901, 354199317, 707603733,
  1416627989, 2833671957, 5666506517, 5667481365, 11332467477, 11334043413, 22660754197,
  22666348309, 22667085589, 22667970325, 22668101397, 22668125973, 22670219029,
  45334152981, 45339830037, 45340432149, 45346305813, 90643131157, 90663418645,
  90666108693, 90672187157, 90677602069, 90692040469, 181331101461, 181331494677,
  181359535893, 181402439445, 362659841813, 725378123541, 1450649126677, 1450650175253,
  1450666919701, 1450688612117, 1450694952725, 2901305657109, 2901392508693,
  2901510965013, 5803013293845, 11605263714069, 23210454877973, 23211125786389,
  23211143612181, 23217295701781, 23219595349781, 46422287730453, 92841767012117,
  371273705171733, 371378377475861, 1485513105622805, 1485513496479509,
  1485513905424149, 2971024147105557, 2971026875238165, 11880857156610837,
  23776739247623957, 47536445042476821, 1521166241428162325, 97354639904447153941,
  49845575628613176542997]

def ExactList : Prop :=
  starts.length = 76 ∧ starts.Pairwise (· < ·) ∧
  starts.head? = some 172821 ∧ starts.getLast? = some 49845575628613176542997 ∧
  ∀ n : ℕ, n ∈ starts ↔ Odd n ∧ BinaryPalindrome n ∧ T^[12] n = 685

private def listed (w : List ℕ) := starts.contains (Nat.ofDigits 2 (wrap 1 w))

private def initial (q : Node) := check 48 (1,2) q listed

/-- Possible states just before reading the final 1. -/
private def ends : List Node :=
  [(12,169999), (11,56666), (11,56665), (11,56645), (10,18881),
   (10,18871), (9,6290), (9,6289), (8,2096), (11,56581),
   (10,18860), (10,18859), (9,6286), (10,18839), (9,6277),
   (8,2092), (9,6269), (8,2089), (8,2087), (7,695)]

private theorem trailing_ok : trailing ends 32 (12,685) = true := by decide +kernel

private theorem witnesses : ∀ n ∈ starts, n % 2 = 1 ∧
    (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ T^[12] n = 685 := by decide +kernel

/-- Split the kernel computation by the state at the final digit. -/
private theorem certificate : ∀ q ∈ ends, initial q = true := by
  simp only [ends, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply And.intro | decide +kernel

theorem exactly_seventy_six : ExactList := by
  refine ⟨by decide, by decide +kernel, by decide, by decide, fun n => ⟨?_,?_⟩⟩
  · intro h
    exact ⟨Nat.odd_iff.mpr (witnesses n h).1,(witnesses n h).2⟩
  · rintro ⟨ho,hp,ht⟩
    exact complete (ends := ends) (by decide) (by decide +kernel) trailing_ok ho hp ht certificate

theorem count : N 685 = 76 := by
  have he : ancestors 685 = (↑starts.toFinset : Set ℕ) := by
    ext n
    rw [Finset.mem_coe,List.mem_toFinset]
    exact (exactly_seventy_six.2.2.2.2 n).symm
  have hn : starts.Nodup := exactly_seventy_six.2.1.imp (fun h => ne_of_lt h)
  rw [N,he,Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup hn,
    exactly_seventy_six.1]
  simp

#print axioms count

end Target685

namespace Target721

/-- All the starting values, in increasing order. -/
def starts : List ℕ := [
  2911629, 23297421, 46595469, 93191565, 93213581, 186383757, 186422157, 372769677,
  372786061, 745487757, 745661325, 1491075981, 1491329933, 1491342221, 2981633421,
  2982002061, 2982298509, 2982667149, 5965276045, 5965341581, 5965353869, 5966744461,
  11928896397, 11930493837, 11930899341, 11931956109, 23857202061, 23861257101,
  23864898445, 23865029517, 47707495821, 47722193805, 47724467085, 47733689229,
  95430574989, 95467686797, 190888207245, 190889190285, 190890369933, 190935092109,
  381724951437, 381778781069, 381781795725, 381788820365, 381809775501, 381840487309,
  763380153741, 763558749069, 763560715149, 1527117112205, 1527492856717, 3054984973197,
  6107857208205, 6108481446797, 6109971303309, 12215517856653, 12218873377677,
  24439925721997, 48857179471245, 48862044242829, 48879545961357, 97724195816333,
  97758624500621, 195425369898381, 195443184403341, 195448392008589, 195471408489357,
  195517541665677, 6256621908347789, 400423818802711437, 3203390555062487949]

def ExactList : Prop :=
  starts.length = 71 ∧ starts.Pairwise (· < ·) ∧
  starts.head? = some 2911629 ∧ starts.getLast? = some 3203390555062487949 ∧
  ∀ n : ℕ, n ∈ starts ↔ Odd n ∧ BinaryPalindrome n ∧ T^[12] n = 721

private def listed (w : List ℕ) := starts.contains (Nat.ofDigits 2 (wrap 1 w))

private def initial (q : Node) := check 48 (1,2) q listed

/-- Possible states just before reading the final 1. -/
private def ends : List Node :=
  [(12, 206863), (11, 68954), (11, 68953), (10, 22984), (11, 68933), (10, 22975), (9,
  7658), (9, 7657), (8, 2552), (10, 22967), (9, 7655), (11, 68869), (10, 22955), (9,
  7651), (10, 22951), (9, 7649), (8, 2549)]

private theorem trailing_ok : trailing ends 32 (12,721) = true := by decide +kernel

private theorem witnesses : ∀ n ∈ starts, n % 2 = 1 ∧
    (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ T^[12] n = 721 := by decide +kernel

/-- Split the kernel computation by the state at the final digit. -/
private theorem certificate : ∀ q ∈ ends, initial q = true := by
  simp only [ends, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply And.intro | decide +kernel

theorem exactly_seventy_one : ExactList := by
  refine ⟨by decide, by decide +kernel, by decide, by decide, fun n => ⟨?_,?_⟩⟩
  · intro h
    exact ⟨Nat.odd_iff.mpr (witnesses n h).1,(witnesses n h).2⟩
  · rintro ⟨ho,hp,ht⟩
    exact complete (ends := ends) (by decide) (by decide +kernel) trailing_ok ho hp ht certificate

theorem count : N 721 = 71 := by
  have he : ancestors 721 = (↑starts.toFinset : Set ℕ) := by
    ext n
    rw [Finset.mem_coe,List.mem_toFinset]
    exact (exactly_seventy_one.2.2.2.2 n).symm
  have hn : starts.Nodup := exactly_seventy_one.2.1.imp (fun h => ne_of_lt h)
  rw [N,he,Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup hn,
    exactly_seventy_one.1]
  simp

#print axioms count

end Target721

namespace Ranking


/- Search outward from the centre. The two fields of a state are
the number of odd branches so far and the current carry. -/
private abbrev Word := List ℕ
private def cut (p q : Node) : Bool :=
  if p.1 == 1 && q.1 == 1 then p.2 + q.2 == 3
  else if p.1 == 2 && q.1 == 2 then
    [(1,8),(2,4),(4,2),(5,7),(7,5),(8,1)].contains (p.2,q.2)
  else false

private def M : ℕ := 531441

private def skipBig (p q : Node) : Bool :=
  p.1 == 1 && ((p.2 == 1 && (q.2 == 354293 || q.2 == 354295)) ||
    (p.2 == 2 && q.2 == 177149))

private def skipSmall (y : ℕ) : Bool := y == 1 || y == 11 || y == 173 || y == 177149 || y == 354295

private def fastOdd (n : ℕ) : ℕ :=
  if n > 0 ∧ n % 2 = 0 then fastOdd (n/2) else n
termination_by n

private def fastT (n : ℕ) := fastOdd (3*n+1)

private def result (q : Node) := fastT^[12 - q.1] (fastOdd q.2)

private def bits (w : Word) : Prop := ∀ b ∈ w, b < 2
private def path (p q : Node) (w : Word) : Prop :=
  bits w ∧ w.reverse = w ∧ run p w = q
private def short (p q : Node) : Prop :=
  ∃ B : ℕ, ∀ w, path p q w → w.length ≤ B

private theorem surround {p q r s : Node} {w u : Word}
    (hu : bits u) (hr : run p u = r) (hs : run s u.reverse = q)
    (hw : path r s w) : path p q (u ++ w ++ u.reverse) := by
  refine ⟨?_,by simp [hw.2.1],?_⟩
  · have hb := hw.1
    simp [bits] at hu hb ⊢
    intro b h
    rcases h with h|h|h
    · exact hu b h
    · exact hb b h
    · exact hu b h
  · simp only [run,List.foldl_append] at *
    have he := hw.2.2
    unfold run at he
    rw [hr,he,hs]

private theorem shorter {p q r s : Node} {u : Word}
    (hu : bits u) (hr : run p u = r) (hs : run s u.reverse = q)
    (h : short p q) : short r s := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun w hw => ?_⟩
  have := hB _ (surround hu hr hs hw)
  simp only [List.length_append] at this
  omega

private def loops (p q : Node) (u v w : Word) : Bool :=
  let r := run p u
  let s := run r w
  (u ++ v ++ w).all (· < 2) && !v.isEmpty && w.reverse == w &&
  run r v == r && run s v.reverse == s && run s u.reverse == q

private theorem pump {p q : Node} (u v w : Word) (hc : loops p q u v w) : ¬ short p q := by
  let r := run p u
  let s := run r w
  simp only [loops, Bool.and_eq_true, List.all_append, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,hne⟩,hpal⟩,hr⟩,hs⟩,hq⟩ := hc
  intro h
  obtain ⟨B,hB⟩ := shorter (r:=r) (s:=s) (u:=u) hu rfl hq h
  have hlong (k : ℕ) : ∃ z, path r s z ∧ k ≤ z.length := by
    induction k with
    | zero => exact ⟨w,⟨hw,hpal,rfl⟩,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨z,hz,hk⟩ := ih
      refine ⟨_,surround (u:=v) hv hr hs hz,?_⟩
      have := List.length_pos_of_ne_nil (show v ≠ [] by simpa using hne)
      simp only [List.length_append]
      omega
  obtain ⟨z,hz,hk⟩ := hlong (B+1)
  exact (Nat.not_succ_le_self _) (hk.trans (hB z hz))

private theorem no_cut {p q : Node} (hp : good p) (hq : good q)
    (h : short p q) : cut p q = false := by
  obtain ⟨j,a⟩ := p
  obtain ⟨l,b⟩ := q
  by_contra! hc
  simp only [Bool.not_eq_false,cut, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hp hq
  split at hc
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp at hc
    have ht : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pump [] [1,0] [1] (by decide +kernel) h
    · exact pump [] [0,1] [0] (by decide +kernel) h
  split at hc
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp at hc
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pump [] [1,1,1,0,0,0] [1,1,1] (by decide +kernel) h
    · exact pump [] [0,1,1,1,0,0] [0,1,1,1,0] (by decide +kernel) h
    · exact pump [] [0,0,1,1,1,0] [0] (by decide +kernel) h
    · exact pump [] [1,1,0,0,0,1] [1] (by decide +kernel) h
    · exact pump [] [1,0,0,0,1,1] [1,0,0,0,1] (by decide +kernel) h
    · exact pump [] [0,0,0,1,1,1] [0,0,0] (by decide +kernel) h
  contradiction

open Packed
set_option maxHeartbeats 4000000
variable {x t e o m n : V}

private theorem translate (p : Node) {d : Nat} (hd : d < 2) :
    Packed.next (3^p.1) p.2 d = (3^(step p d).1,(step p d).2) := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;>
    simp only [Packed.next,step,Nat.mul_zero,Nat.mul_one,zero_add] <;>
    simp [Nat.add_comm] <;> split <;> split <;>
    simp [Nat.pow_succ,Nat.mul_comm] <;> omega

private theorem startWord (s : Checked x t e o m n) {p : Node} (hp : good p) (hj : p.1 ≤ 12)
    {k : Nat} (hk : k < 3) :
    let q := firstPair (3^p.1) p.2 k
    present t m n (3^p.1) p.2 q.1 q.2 (if k = 0 then [] else [k-1]) := by
  obtain ⟨j,u⟩ := p
  cases j with
  | zero => simp [good] at hp
  | succ j =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hp
    let i := start j u k
    have hj' : j < 12 := hj
    have hi := startBounds hj' hp.1.2 hk
    obtain ⟨hb,ha,hu,hv,ht⟩ := startsHere s hj' hp.1.2 hp.2 hk (i:=i) rfl
    have hz : (row e i).b ≠ 0 := by
      have h := congrArg Prod.fst hv
      simp only [firstPair,Packed.next] at h
      repeat' split at h
      all_goals change (row e i).b = _ at h; rw [h]; simp
    have eq : centre i = if k = 0 then [] else [k-1] := by
      unfold centre i start
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> split <;> simp <;> omega
    have ht' := visitE s (.root hb) hz ht
    simp only [outer,hb,true_or,ite_true,eq] at ht'
    refine ⟨addr m i,(routing (valid s.me)).2.1 _ hi,?_,ht'⟩
    rw [← rowRoute t m _ (valid s.me),s.em]
    exact ⟨ha,hu,congrArg Prod.fst hv,congrArg Prod.snd hv⟩

private theorem no_cycle {p q : Node} {r : Row} (hp : good p) (hq : good q)
    (hs : short p q) (hr : holds r (3^p.1) p.2 (3^q.1) q.2) : ¬cycle r := by
  have h := no_cut hp hq hs
  obtain ⟨ha,hu,hb,hv⟩ := hr
  rw [cycle,ha,hu,hb,hv]
  rintro ⟨he,h0⟩
  have hj := Nat.pow_right_injective (by decide : 1 < 3) he
  rcases h0 with ⟨e,f⟩|⟨e,f⟩
  · have h1 := Nat.pow_right_injective (by decide : 1 < 3) (show 3^p.1 = 3^1 from e)
    simp [cut,← hj,h1,f] at h
  · have h2 := Nat.pow_right_injective (by decide : 1 < 3) (show 3^p.1 = 3^2 from e)
    rcases f with ⟨f,g⟩|⟨f,g⟩|⟨f,g⟩|⟨f,g⟩|⟨f,g⟩|⟨f,g⟩ <;>
      simp [cut,← hj,h2,f,g] at h

private theorem liveStep {p q : Node} {r : Row} {b : Nat}
    (hp : good p) (hq : good q) (hr : holds r (3^p.1) p.2 (3^q.1) q.2)
    (hs : short p q) (hd : dig r = b) (hb : b < 2) (hj : (step q b).1 ≤ 12) :
    live r ∧ right r = (3^(step q b).1,(step q b).2) := by
  obtain ⟨ha,hu,hB,hv⟩ := hr
  have hq' := (advance hq hb).2.trans hj
  refine ⟨⟨by rw [hB];exact pow_ne_zero _ (by decide),by rw [hB]; exact Nat.pow_le_pow_right (n:=3) (by decide) hq',no_cycle hp hq hs ⟨ha,hu,hB,hv⟩,?_⟩,?_⟩
  · rw [hB,hv,hd]
    intro he
    have := Nat.pow_right_injective (by decide : 1 < 3) (show 3^q.1 = 3^12 from he)
    simp only [step,this] at hj
    rcases (by omega : b=0 ∨ b=1) with rfl|rfl <;> split at hj <;> omega
  · rw [right,hB,hv,hd,translate _ hb]

private theorem reverseStep {p : Node} {r : Row} {b : Nat} (hp : good p) (hb : b < 2)
    (ha : r.a = 3^(step p b).1) (hu : r.u = (step p b).2) :
    dig r = b ∧ ((r.a = 3^p.1 ∧ z r = p.2) ∨
      (r.a = 3*3^p.1 ∧ z r = 3*p.2+1 ∧ oddOK r.a (z r))) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hp
  have h : 3 ≤ 3^p.1 := Nat.pow_le_pow_right (n:=3) (by decide) hp.1.1
  have e : dig r = b := by
    unfold dig
    split
    · rename_i he
      rw [ha,hu] at he
      rcases (by omega : b=0 ∨ b=1) with rfl|rfl
      · rfl
      · simp only [step,Nat.mul_one] at he
        split at he <;> simp only [Nat.pow_succ] at he <;> omega
    · rename_i he
      rw [ha,hu] at he
      rcases (by omega : b=0 ∨ b=1) with rfl|rfl
      · simp only [step,Nat.mul_zero,zero_add] at he
        split at he <;> simp only [Nat.pow_succ] at he <;> omega
      · rfl
  refine ⟨e,?_⟩
  unfold oddOK
  rw [z,e,ha,hu]
  rcases (by omega : b=0 ∨ b=1) with rfl|rfl <;>
    simp only [step,Nat.mul_zero,Nat.mul_one,zero_add] <;>
    split <;> simp [Nat.pow_succ] <;> omega

private theorem grow (s : Checked x t e o m n) {p q : Node} {w : Word} {b : Nat}
    (hp : good p) (hq : good q) (hb : b < 2) (hj : (step q b).1 ≤ 12)
    (hs : short (step p b) q)
    (h : present t m n (3^(step p b).1) (step p b).2 (3^q.1) q.2 w) :
    present t m n (3^p.1) p.2 (3^(step q b).1) (step q b).2 (wrap b w) := by
  obtain ⟨i,hi,hr,hw⟩ := h
  obtain ⟨hd,hz⟩ := reverseStep hp hb hr.1 hr.2.1
  obtain ⟨hl,hv⟩ := liveStep (advance hp hb).1 hq hr hs hd hb hj
  have ha : 3 ≤ 3^p.1 := Nat.pow_le_pow_right (n:=3) (by decide)
    (show 1 ≤ p.1 by simp [good] at hp; exact hp.1.1)
  rcases hz with ⟨ha',hz⟩|⟨ha',hz,hg⟩
  · obtain ⟨ea,eu,ev,et⟩ := liftEven s hi hl
    have a := ea.trans ha'
    have u := eu.trans hz
    have r := ev.trans hv
    have nz : (row e i).b ≠ 0 := by rw [(Prod.mk.inj r).1]; simp
    have h' := visitE s hw nz et
    rw [outer,ite_eq_right (by have := hl.1; omega),hd] at h'
    refine ⟨addr m i,(routing (valid s.me)).2.1 _ hi,?_,h'⟩
    rw [← rowRoute t m _ (valid s.me),s.em]
    exact ⟨a,u,Prod.mk.inj r⟩
  · obtain ⟨oa,ou,ov,ot⟩ := liftOdd s hi hl hg
    have a : (row o i).a = 3^p.1 := by omega
    have u : (row o i).u = p.2 := by omega
    have r := ov.trans hv
    have nz : (row o i).b ≠ 0 := by rw [(Prod.mk.inj r).1]; simp
    have h' := visitO s hw nz ot
    rw [outer,ite_eq_right (by have := hl.1; omega),hd] at h'
    refine ⟨addr n i,(routing (valid s.mo)).2.1 _ hi,?_,h'⟩
    rw [← rowRoute t n _ (valid s.mo),s.om]
    exact ⟨a,u,Prod.mk.inj r⟩

private theorem allPaths (s : Checked x t e o m n) {p q : Node} {w : Word}
    (hp : good p) (hj : q.1 ≤ 12) (hh : short p q) (hw : path p q w) :
    present t m n (3^p.1) p.2 (3^q.1) q.2 w := by
  obtain ⟨hb,hr,he⟩ := hw
  have hw := List.Palindrome.of_reverse_eq hr
  clear hr
  induction hw generalizing p q with
  | nil =>
    change p = q at he
    subst q
    exact startWord s hp hj (k:=0) (by decide)
  | singleton b =>
    change step p b = q at he
    subst q
    have h := hb b (by simp)
    have hv := startWord s hp ((advance hp h).2.trans hj) (k:=b+1) (by omega)
    simpa [firstPair,translate p h] using hv
  | @cons_concat b w hw ih =>
    let q' := run (step p b) w
    have hz : step q' b = q := by simpa [run,q'] using he
    clear he
    subst q
    have hb' := hb b (by simp)
    have hv : bits w := fun a ha => hb a (by simp [ha])
    have ht := (advance hp hb').1
    have hg : good q' := (progress ht hv).1
    have hs : short (step p b) q' := shorter (u:=[b]) (by simpa [bits] using hb') rfl rfl hh
    exact grow s hp hg hb' hj hs (ih ht ((advance hg hb').2.trans hj) hs hv rfl)

private theorem pad (s : Checked x t e o m n) {q : Node} {w : Word} {k y : Nat}
    (hq : good q) (hr : run q (List.replicate k 0) = (12,y))
    (h : present t m n 1 0 (3^q.1) q.2 w) : present t m n 1 0 531441 y w := by
  induction k generalizing q with
  | zero =>
    change q = (12,y) at hr
    subst q
    exact h
  | succ k ih =>
    obtain ⟨i,hi,⟨ha,hu,hb,hv⟩,hw⟩ := h
    rw [List.replicate_succ] at hr
    change run (step q 0) (List.replicate k 0) = (12,y) at hr
    have hg := (advance hq (b:=0) (by decide)).1
    have hq' := (progress (w:=List.replicate k 0) hg (by simp [List.mem_replicate])).2
    rw [hr] at hq'
    have hd : dig (row t i) = 0 := by simp [dig,ha,hu]
    have hj := (advance hq (b:=0) (by decide)).2.trans hq'
    have hl : live (row t i) := by
      refine ⟨by rw [hb]; simp,by rw [hb]; exact Nat.pow_le_pow_right (n:=3) (by decide) hj,
        by simp [cycle,ha],?_⟩
      rw [hb,hv,hd]
      intro he
      have eq := Nat.pow_right_injective (by decide : 1 < 3) (show 3^q.1 = 3^12 from he)
      simp only [step,eq,mul_zero,zero_add] at hq'
      split at hq' <;> omega
    obtain ⟨ea,eu,ev,et⟩ := liftEven s hi hl
    rw [right,hb,hv,hd,translate q (by decide : 0 < 2)] at ev
    rw [ha] at ea
    have z0 : (row e i).u = 0 := by rw [eu,z,hd,hu]; rfl
    have h' := visitE s hw (by rw [(Prod.mk.inj ev).1]; simp) et
    simp only [outer,ea,or_true,ite_true] at h'
    apply ih hg hr
    refine ⟨addr m i,(routing (valid s.me)).2.1 _ hi,?_,h'⟩
    rw [← rowRoute t m _ (valid s.me),s.em]
    exact ⟨ea,z0,Prod.mk.inj ev⟩

private theorem smallPath (s : Checked x t e o m n) {q : Node} {w : Word} {y : Nat}
    (hs : short (1,2) q) (hp : path (1,2) q w)
    (hj : (step q 1).1 ≤ 12) (hy : remaining y (step q 1) (step q 1).2) :
    present t m n 1 0 531441 y w := by
  have hg : good (1,2) := by decide
  have hq : good q := hp.2.2 ▸ (progress hg hp.1).1
  have hstep := advance hq (by decide : 1 < 2)
  obtain ⟨k,hk⟩ := finish (y:=y) _ hstep.1 hy
  apply pad s hstep.1 hk
  obtain ⟨i,hi,hr,hw⟩ := allPaths s hg (hstep.2.trans hj) hs hp
  have ha : (row t i).a = 3 := hr.1
  have hu : (row t i).u = 2 := hr.2.1
  have hd : dig (row t i) = 1 := by simp [dig,ha,hu]
  have hz : z (row t i) = 1 := by rw [z,hd,hu,ha];rfl
  obtain ⟨hl,hv⟩ := liveStep hg hq hr hs hd (by decide) hj
  obtain ⟨oa,ou,ov,ot⟩ := liftOdd s hi hl (Or.inl ⟨ha,hz⟩)
  have a : (row o i).a = 1 := by omega
  have u : (row o i).u = 0 := by omega
  have r := ov.trans hv
  have h' := visitO s hw (by rw [(Prod.mk.inj r).1];simp) ot
  simp only [outer,a,or_true,ite_true] at h'
  refine ⟨addr n i,(routing (valid s.mo)).2.1 _ hi,?_,h'⟩
  rw [← rowRoute t n _ (valid s.mo),s.om]
  exact ⟨a,u,Prod.mk.inj r⟩
private theorem half_step (n : ℕ) (he : n % 2 = 0) : oddPart (n/2) = oddPart n := by
  have h := oddPart_two_pow_mul 1 (n/2)
  rw [show 2^1 * (n/2) = n by omega] at h
  exact h.symm

private theorem fast (n : ℕ) : fastOdd n = oddPart n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [fastOdd]
    split
    next h => rw [ih _ (by omega),half_step n h.2]
    next h =>
      by_cases e : n = 0
      · simp [e,oddPart]
      · exact (oddPart_of_odd (Nat.odd_iff.mpr (by omega))).symm

private theorem result_eq (p : Node) : result p = T^[12-p.1] (oddPart p.2) := by
  have he : fastT = T := funext fun n => fast (3*n+1)
  rw [result,he,fast]

private def value (p : Node) (w : Word) := 3^p.1 * Nat.ofDigits 2 w + p.2

private theorem single (p : Node) (b : ℕ) (w : Word) :
    let x := value p (b::w)
    let t := step p b
    t.1 = p.1 + x%2 ∧ oddPart (value t w) = T^[x%2] (oddPart x) := by
  intro x t
  let z := Nat.ofDigits 2 w
  have hx : x = 2*(3^p.1 * z) + (3^p.1 * b + p.2) := by
    unfold x value z
    rw [Nat.ofDigits_cons]
    ring
  change (step p b).1 = _ ∧ oddPart (3^(step p b).1 * z + (step p b).2) = _
  unfold step
  dsimp only
  split
  · have he : x % 2 = 0 := by omega
    refine ⟨by omega,?_⟩
    rw [show 3^p.1 * z + (3^p.1 * b + p.2)/2 = x/2 by omega, half_step x he,he]
    rfl
  · have he : x % 2 = 1 := by omega
    have h3 : 3^(p.1+1)*z = 3*(3^p.1 * z) := by rw [pow_succ]; ring
    refine ⟨by omega,?_⟩
    rw [show 3^(p.1+1) * z + (3*(3^p.1*b+p.2)+1)/2 = (3*x+1)/2 by omega,
      half_step _ (by omega),he,oddPart_of_odd (Nat.odd_iff.mpr he)]
    rfl

private theorem link (u v : Word) (p : Node) (h : (run p u).1 ≤ 12) :
    T^[12-p.1] (oddPart (value p (u ++ v))) =
    T^[12-(run p u).1] (oddPart (value (run p u) v)) := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih =>
    change _ = T^[12-(run (step p b) u).1] (oddPart (value (run (step p b) u) v))
    rw [← ih (step p b) h, List.cons_append,(single p b (u++v)).2,
      ← Function.iterate_add_apply]
    have hl (z : Node) (w : Word) : z.1 ≤ (run z w).1 := by
      induction w generalizing z with
      | nil => exact le_rfl
      | cons a l ih =>
        apply le_trans _ (ih (step z a))
        simp only [step]
        split <;> simp
    have ht := (hl (step p b) u).trans h
    have hm := (single p b (u++v)).1
    rw [show 12-(step p b).1 + value p (b::(u++v)) % 2 = 12-p.1 by omega]

private theorem link0 (u v : Word) (h : (run (0,0) u).1 ≤ 12) :
    T^[12] (oddPart (Nat.ofDigits 2 (u ++ v))) =
    T^[12-(run (0,0) u).1] (oddPart (value (run (0,0) u) v)) := by
  have hh := link u v (0,0) h
  simpa only [value,pow_zero,one_mul,add_zero,Nat.sub_zero] using hh

private theorem small_result (p : Node) (hp : good p) (hj : p.1 ≤ 12) :
    result p < M := by
  rw [result_eq]
  have aux (i x : ℕ) (hx : x < 3^i) : ∀ k, T^[k] x < 3^(i+k) := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply',Nat.add_succ,pow_succ]
      change oddPart (3 * T^[k] x + 1) < _
      unfold oddPart
      apply lt_of_le_of_lt (Nat.div_le_self _ _)
      omega
  have hh := aux p.1 (oddPart p.2) (lt_of_le_of_lt (Nat.div_le_self _ _)
    (by simp [good] at hp; exact hp.1.2)) (12-p.1)
  rw [Nat.add_sub_of_le hj] at hh
  exact hh

def Hit (n y : ℕ) := Odd n ∧ BinaryPalindrome n ∧ T^[12] n = y

private def bounded (y : ℕ) := ∃ B, ∀ n, Hit n y → (Nat.digits 2 n).length ≤ B
private def make (u w : Word) := Nat.ofDigits 2 (u ++ w ++ u.reverse)

private theorem build {u w : Word} (hu : bits u) (h1 : ∃ t, u = 1::t)
    (hw : bits w) (he : w.reverse = w) :
    Odd (make u w) ∧ BinaryPalindrome (make u w) ∧
    (Nat.digits 2 (make u w)).length ≥ w.length := by
  have hd : Nat.digits 2 (make u w) = u ++ w ++ u.reverse := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro b hb
      simp only [List.mem_append,List.mem_reverse] at hb
      rcases hb with (h|h)|h
      · exact hu b h
      · exact hw b h
      · exact hu b h
    · obtain ⟨t,rfl⟩ := h1
      simp
  refine ⟨?_,by simp [BinaryPalindrome,hd,he],by simp [hd]; omega⟩
  obtain ⟨t,rfl⟩ := h1
  unfold make
  rw [List.cons_append,List.cons_append,Nat.ofDigits_cons]
  exact Nat.odd_iff.mpr (by omega)

private theorem short_small {y : ℕ} {q : Node} (hb : bounded y)
    (hj : (step q 1).1 ≤ 12) (hy : result (step q 1) = y) : short (1,2) q := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B,fun w hw => ?_⟩
  obtain ⟨ho,hp,hl⟩ := build (u:=[1]) (by simp [bits]) ⟨[],rfl⟩ hw.1 hw.2.1
  apply hl.trans (hB _ ⟨ho,hp,?_⟩)
  let u := [1] ++ w ++ [1]
  have hu : run (0,0) u = step q 1 := by
    have h := hw.2.2
    simp only [u,run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact congrArg (fun x => step x 1) h
  rw [← oddPart_of_odd ho]
  have h := link0 u [] (by rwa [hu])
  rw [hu, List.append_nil, value] at h
  rw [result_eq] at hy
  simp only [Nat.ofDigits_nil,mul_zero,zero_add] at h
  exact h.trans hy

set_option maxRecDepth 8192
set_option maxHeartbeats 500000
private theorem not_skipped {y : ℕ} (hb : bounded y) : skipSmall y = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [skipSmall,Bool.or_eq_true,beq_iff_eq,or_assoc] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact pump [] [0,1] [0] (by decide +kernel)
      (short_small (q:=(1,1)) hb (by decide) (by rw [result_eq]; decide +kernel))
  · exact pump [0,1,0,1,0,1,0,0] [0,1,1,1,0,0] [0,1,1,1,0] (by decide +kernel)
      (short_small (q:=(7,728)) hb (by decide) (by rw [result_eq]; decide +kernel))
  · exact pump [0,1,0,1,0,1,0,1,0,0] [0,1,1,1,0,0] [0,1,1,1,0] (by decide +kernel)
      (short_small (q:=(9,6560)) hb (by decide) (by rw [result_eq]; decide +kernel))
  · exact pump [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1] [0,0,0,1,1,1] [0,0,0] (by decide +kernel)
      (short_small (q:=(11,59051)) hb (by decide) (by rw [result_eq]; decide +kernel))
  · exact pump [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1] [0,0,0,1,1,1] [0,0,0] (by decide +kernel)
      (short_small (q:=(12,177149)) hb (by decide) (by rw [result_eq]; decide +kernel))

private theorem not_skipped_big {p : Node} {r : ℕ} (h : short p (12,r)) :
    skipBig p (12,r) = false := by
  obtain ⟨j,i⟩ := p
  apply Bool.eq_false_iff.mpr
  intro e
  simp only [skipBig,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with ⟨rfl,⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩⟩
  · exact pump [1,0,1,0,1,0,1,0,1,0,1,0,0] [0,1,1,1,0,0] [0,1,1,1,0] (by decide +kernel) h
  · exact pump [1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1] [0,0,0,1,1,1] [0,0,0] (by decide +kernel) h
  · exact pump [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1] [0,0,0,1,1,1] [0,0,0] (by decide +kernel) h

private theorem short_big {y r : ℕ} {u : Word} (hb : bounded y)
    (hu : bits u) (h1 : ∃ t, u = 1::t)
    (hy : value (12,r) u.reverse = y) (ho : Odd y) :
    short (run (0,0) u) (12,r) := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B,fun w hw => ?_⟩
  obtain ⟨hg,hp,hl⟩ := build hu h1 hw.1 hw.2.1
  apply hl.trans (hB _ ⟨hg,hp,?_⟩)
  have ht : run (0,0) (u ++ w) = (12,r) := by simpa [run] using hw.2.2
  have h := link0 (u ++ w) u.reverse (by rw [ht])
  rw [ht,hy,oddPart_of_odd ho] at h
  rw [← oddPart_of_odd hg]
  exact h

/-- Continue through the digits until the exact odd endpoint, or until
the digits run out. -/
private theorem read_to_end {p : Node} {w : Word} {y : ℕ}
    (hp : good p) (hj : p.1 ≤ 12) (hw : bits w)
    (hy : T^[12-p.1] (oddPart (value p w)) = y) :
    ((run p w).1 ≤ 12 ∧ result (run p w) = y) ∨
      ∃ u v r, w = u ++ v ∧ v ≠ [] ∧ run p u = (12,r) ∧
        value (12,r) v = y ∧ Odd y := by
  induction w generalizing p with
  | nil =>
    left
    refine ⟨hj,?_⟩
    rw [result_eq]
    simpa [value,run] using hy
  | cons b w ih =>
    have hb := hw b (by simp)
    have hw' : bits w := fun x hx => hw x (by simp [hx])
    by_cases h : (step p b).1 ≤ 12
    · have he := link [b] w p h
      have ht : T^[12-(step p b).1] (oddPart (value (step p b) w)) = y := he.symm.trans hy
      rcases ih (advance hp hb).1 h hw' ht with a|⟨u,v,r,e,hv,hr,hx,ho⟩
      · exact .inl a
      · exact .inr ⟨b::u,v,r,by rw [e]; rfl,hv,hr,hx,ho⟩
    · have hm := (single p b w).1
      have he : p.1 = 12 := by omega
      have ho : Odd (value p (b::w)) := Nat.odd_iff.mpr (by omega)
      rw [he,show 12-12=0 by decide,Function.iterate_zero_apply,oddPart_of_odd ho] at hy
      have hpair : p = (12,p.2) := Prod.ext he rfl
      refine .inr ⟨[],b::w,p.2,rfl,by simp,hpair,?_,hy ▸ ho⟩
      rw [← hpair]
      exact hy

private def cover (y : ℕ) := ∃ l : List ℕ, l.length ≤ 71 ∧ ∀ n, Hit n y → n ∈ l

private theorem digits_bits {n : ℕ} : bits (Nat.digits 2 n) :=
  fun _ h => Nat.digits_lt_base (by decide +kernel) h

private theorem first {n y : ℕ} (hn : Hit n y) :
    ∃ w, Nat.digits 2 n = 1::w ∧ bits w ∧
      T^[12-((1,2) : Node).1] (oddPart (value (1,2) w)) = y := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn.1; omega
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn0
  rw [Nat.odd_iff.mp hn.1] at hd
  refine ⟨_,hd,fun b hb => digits_bits (n:=n) b (by rw [hd]; simp [hb]),?_⟩
  have h := link0 [1] (Nat.digits 2 (n/2)) (by decide)
  rw [List.singleton_append,← hd,Nat.ofDigits_digits,oddPart_of_odd hn.1] at h
  exact h.symm.trans hn.2.2

private theorem positive_tail {n : ℕ} {u v : Word}
    (hv : v ≠ []) (hd : Nat.digits 2 n = u ++ v) :
    0 < Nat.ofDigits 2 v ∧ Nat.digits 2 (Nat.ofDigits 2 v) = v := by
  induction u generalizing n with
  | nil =>
    rw [List.nil_append] at hd
    subst v
    rw [Nat.ofDigits_digits]
    exact ⟨Nat.pos_of_ne_zero (Nat.digits_ne_nil_iff_ne_zero.mp hv),rfl⟩
  | cons b u ih =>
    have hn : n ≠ 0 := by rintro rfl; simp at hd
    rw [Nat.digits_eq_cons_digits_div (by decide) hn,List.cons_append] at hd
    exact ih (List.cons.inj hd).2

private theorem small_cover (hs : certificate) {y : ℕ} (hb : bounded y)
    (hy : y < M) (he : y ≠ 685) : cover y := by
  obtain ⟨x,tab,ev,od,m,routeO,s⟩ := hs
  by_cases haveStart : ∃ n, Hit n y
  case neg => exact ⟨[],by simp,fun n hn => (haveStart ⟨n,hn⟩).elim⟩
  obtain ⟨n₀,h₀⟩ := haveStart
  have ho : y%2 ≠ 0 := by
    rw [← h₀.2.2,show 12 = 11+1 by rfl,Function.iterate_succ_apply',T,oddPart_eq_ordCompl]
    exact fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (Nat.dvd_of_mod_eq_zero h)
  have hx : ¬excluded 1 0 y := by
    have hm := not_skipped hb
    simp [skipSmall] at hm
    simp [excluded,he,ho,hm]
  obtain ⟨l,hl,hc⟩ := limited s hx
  refine ⟨l.map (make [1]),by simpa,fun n hn => ?_⟩
  obtain ⟨w,hd,hw,h⟩ := first hn
  have hgood : good (1,2) := by decide
  have ht := read_to_end hgood (by decide) hw h
  rcases ht with ⟨hj,hr⟩|⟨u,v,r,e,hv,_,hx,_⟩
  · have hm := not_skipped hb
    have hpal : (1::w).Palindrome := hd ▸ List.Palindrome.of_reverse_eq hn.2.1
    obtain ⟨t,rfl,ht⟩ : ∃ t : Word, w = t++[1] ∧ t.Palindrome := by
      cases hpal with
      | singleton =>
        have h1 : result (1,2) = 1 := by rw [result_eq]; decide +kernel
        change result (1,2) = y at hr
        rw [← hr,h1] at hm
        exact (Bool.noConfusion hm)
      | @cons_concat b t ht => exact ⟨_,rfl,ht⟩
    let q := run (1,2) t
    have eq : run (1,2) (t++[1]) = step q 1 := by simp [run,q]
    rw [eq] at hj hr
    have hw' : path (1,2) q t := ⟨fun b hx => hw b (by simp [hx]), ht.reverse_eq,rfl⟩
    have hc' := hc t (smallPath s (short_small hb hj hr) hw' hj
      ⟨hj,by rwa [← result_eq]⟩)
    apply List.mem_map.mpr
    refine ⟨t,hc',?_⟩
    rw [make,show [1] ++ t ++ [1].reverse = 1::(t++[1]) by simp,← hd,Nat.ofDigits_digits]
  · have hd' : Nat.digits 2 n = (1::u) ++ v := by rw [hd,e]; rfl
    have hh := (positive_tail hv hd').1
    change 531441 * Nat.ofDigits 2 v + r = y at hx
    unfold M at hy
    omega

private def headWord (y : ℕ) := (Nat.digits 2 (y/M)).reverse
private def startState (u : Word) := run (0,0) u

private theorem large_form {n y : ℕ} (hn : Hit n y) (hy : M ≤ y) :
    ∃ u, Nat.digits 2 n = u ++ (headWord y).reverse ∧
      startState u = (12,y%M) ∧ Odd y := by
  obtain ⟨w,hd,hw,h⟩ := first hn
  have hgood : good (1,2) := by decide
  rcases read_to_end hgood (by decide) hw h with ⟨hj,hr⟩|⟨u,v,r,e,hv,ht,hx,ho⟩
  · have := small_result _ (progress hgood hw).1 hj
    omega
  have hd' : Nat.digits 2 n = (1::u) ++ v := by rw [hd,e]; rfl
  have hu : bits u := fun b ha => hw b (by rw [e]; simp [ha])
  have hg := (progress hgood hu).1
  rw [ht] at hg
  have hr : r < M := by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact hg.1.2
  change M * Nat.ofDigits 2 v + r = y at hx
  have eq : y / M = Nat.ofDigits 2 v ∧ y % M = r := by unfold M at *; omega
  exact ⟨1::u,by rw [headWord,List.reverse_reverse,eq.1,(positive_tail hv hd').2]; exact hd',
    by rw [eq.2]; exact ht,ho⟩

private theorem key_val (y : ℕ) : value (12,y%M) (headWord y).reverse = y := by
  simp only [value,headWord,List.reverse_reverse,Nat.ofDigits_digits]
  exact Nat.div_add_mod y M

private theorem level_le (p : Node) (w : Word) : p.1 ≤ (run p w).1 := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons b w ih =>
    apply le_trans _ (ih (step p b))
    simp only [step]
    split <;> simp

private theorem header_prefix {n y : ℕ} {u : Word} (hn : Hit n y)
    (hd : Nat.digits 2 n = u ++ (headWord y).reverse) :
    headWord y <+: Nat.digits 2 n := by
  refine ⟨u.reverse,?_⟩
  have h := hn.2.1
  unfold BinaryPalindrome at h
  conv_rhs => rw [← h, hd, List.reverse_append, List.reverse_reverse]

private theorem stays {a u : Word} (ha : a <+: u) :
    (startState a).1 ≤ (startState u).1 := by
  obtain ⟨v,rfl⟩ := ha
  simpa [startState,run] using level_le (startState a) v

private theorem no_early {y : ℕ} {u a : Word} (ho : Odd y)
    (ht : startState u = (12,y%M)) (hl : u <+: a)
    (hh : a <+: u ++ (headWord y).reverse)
    (hs : (startState a).1 ≤ 12) : a = u := by
  obtain ⟨v,rfl⟩ := hl
  cases v with
  | nil => simp
  | cons b v =>
    have hp : (startState (u ++ [b])).1 ≤ 12 :=
      (stays (u:=u ++ b::v) ⟨v,by simp⟩).trans hs
    rw [show startState (u ++ [b]) = step (startState u) b by simp [startState,run],
      ht] at hp
    obtain ⟨t,he⟩ := hh
    rw [List.append_assoc,List.append_cancel_left_eq,List.cons_append] at he
    have hv : value (12,y%M) (b::(v ++ t)) = y := by rw [he,key_val]
    have h := (single (12,y%M) b (v ++ t)).1
    rw [hv,Nat.odd_iff.mp ho] at h
    omega

private theorem long_header {y n : ℕ} (hn : Hit n y) (hy : M ≤ y)
    (hs : (startState (headWord y)).1 ≤ 12) :
    ∃ w, path (startState (headWord y)) (12,y%M) w ∧ make (headWord y) w = n := by
  obtain ⟨u,hd,ht,ho⟩ := large_form hn hy
  have hp := header_prefix hn hd
  rw [hd] at hp
  have hh : headWord y <+: u := by
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append u _) with h|h
    · exact h
    · rw [no_early ho ht h hp hs]
  obtain ⟨w,rfl⟩ := hh
  refine ⟨w,⟨?_,?_,?_⟩,?_⟩
  · intro b h
    apply digits_bits (n:=n)
    rw [hd]
    simp [h]
  · have h := hn.2.1
    unfold BinaryPalindrome at h
    rw [hd,List.reverse_append,List.reverse_reverse,List.reverse_append,
      ← List.append_assoc,List.append_cancel_right_eq,List.append_cancel_left_eq] at h
    exact h
  · simpa [startState,run] using ht
  · rw [make,← hd,Nat.ofDigits_digits]

private theorem stuck {y n m : ℕ} (hn : Hit n y) (hm : Hit m y) (hy : M ≤ y)
    (hs : ¬ (startState (headWord y)).1 ≤ 12) : n = m := by
  obtain ⟨u,hd,ht,ho⟩ := large_form hn hy
  obtain ⟨v,he,hv,_⟩ := large_form hm hy
  have aux {x : ℕ} {a : Word} (hx : Hit x y) (hd : Nat.digits 2 x = a ++ (headWord y).reverse)
      (ht : startState a = (12,y%M)) : a <+: headWord y ∧ headWord y <+: a ++ (headWord y).reverse := by
    have hp := header_prefix hx hd
    rw [hd] at hp
    refine ⟨?_,hp⟩
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append a _) hp with h|h
    · exact h
    · exact (hs ((stays h).trans (by rw [ht]))).elim
  obtain ⟨hu,hu'⟩ := aux hn hd ht
  obtain ⟨hw,hw'⟩ := aux hm he hv
  have eq : u = v := by
    rcases List.prefix_or_prefix_of_prefix hu hw with h|h
    · exact (no_early ho ht h (hw.trans hu') (by rw [hv])).symm
    · exact no_early ho hv h (hu.trans hw') (by rw [ht])
  exact Nat.digits.injective 2 (hd.trans (by rw [eq,← he]))

private theorem big_cover (hs : certificate) {y : ℕ} (hb : bounded y)
    (hy : M ≤ y) : cover y := by
  by_cases h : ∃ n, Hit n y
  · obtain ⟨n,hn⟩ := h
    by_cases hj : (startState (headWord y)).1 ≤ 12
    · obtain ⟨u,hd,_,ho⟩ := large_form hn hy
      have pref := header_prefix hn hd
      have hu : bits (headWord y) := fun b h => digits_bits (n:=n) b (pref.subset h)
      have h1 : ∃ t, headWord y = 1::t := by
        obtain ⟨t,he,_⟩ := first hn
        have hnz : headWord y ≠ [] := by
          have hpos : 0 < y / M := Nat.div_pos hy (by decide)
          simp [headWord,Nat.digits_eq_nil_iff_eq_zero,hpos.ne']
        obtain ⟨v,hv⟩ := pref
        cases e : headWord y with
        | nil => exact (hnz e).elim
        | cons a z =>
          rw [e,he,List.cons_append] at hv
          exact ⟨z,by rw [(List.cons.inj hv).1]⟩
      let p := startState (headWord y)
      have hg : good p := by
        obtain ⟨t,he⟩ := h1
        unfold p startState
        rw [he]
        exact (progress (p:=(1,2)) (w:=t) (by decide)
          (fun b h => hu b (by rw [he]; simp [h]))).1
      have hh := short_big hb hu h1 (key_val y) ho
      obtain ⟨x,tab,ev,od,m,routeO,s⟩ := hs
      have hx : ¬excluded (3^p.1) p.2 (y%M) := by
        have h1 : 3 ≤ 3^p.1 := Nat.pow_le_pow_right (n:=3) (by decide)
          (show 1 ≤ p.1 by simp [good] at hg; exact hg.1.1)
        have hk : skipBig p (12,y%M) = false := not_skipped_big hh
        rintro (⟨a,_⟩|⟨a,b⟩)
        · omega
        · have hj' := Nat.pow_right_injective (by decide : 1 < 3) (show 3^p.1 = 3^1 from a)
          simp [skipBig,hj'] at hk
          rcases b with ⟨f,g|g⟩|⟨f,g⟩ <;> simp [f,g] at hk
      obtain ⟨l,hl,hc⟩ := limited s hx
      refine ⟨l.map (make (headWord y)),by simpa,fun m hm => ?_⟩
      obtain ⟨w,hpath,hw⟩ := long_header hm hy hj
      exact List.mem_map.mpr ⟨w,hc w (allPaths s hg le_rfl hh hpath),hw⟩
    · exact ⟨[n],by simp,fun m hm => List.mem_singleton.mpr (stuck hm hn hy hj)⟩
  · exact ⟨[],by decide,fun n hn => (h ⟨n,hn⟩).elim⟩

private theorem unique_maximum_check (hs : certificate) (y : ℕ) (he : y ≠ 685) (hb : bounded y) :
    cover y := by
  rcases lt_or_ge y M with h|h
  · exact small_cover hs hb h he
  · exact big_cover hs hb h

#print axioms unique_maximum_check

private theorem record_of_certificate (hs : certificate) : Record685 := by
  refine ⟨Target685.count,Target721.count,?_⟩
  intro y hy _
  by_cases hf : (ancestors y).Finite
  · left
    have hb : bounded y := by
      refine ⟨hf.toFinset.sup (fun n => (Nat.digits 2 n).length),fun n h => ?_⟩
      exact Finset.le_sup (f:=fun n => (Nat.digits 2 n).length) (hf.mem_toFinset.mpr h)
    obtain ⟨l,hl,hc⟩ := unique_maximum_check hs y hy hb
    have sub : ancestors y ⊆ (↑l.toFinset : Set ℕ) :=
      fun n h => List.mem_toFinset.mpr (hc n h)
    apply (Set.encard_le_encard sub).trans
    rw [Set.encard_coe_eq_coe_finsetCard]
    simpa using ENat.natCast_le_natCast.mpr (l.toFinset_card_le.trans hl)
  · exact Or.inr (Set.encard_eq_top_iff.mpr hf)

#print axioms record_of_certificate

theorem record_685 : Record685 := record_of_certificate Packed.validTable

#print axioms record_685

end Ranking
end Collatz
