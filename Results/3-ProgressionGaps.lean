/-
How many points do k arithmetic progressions with a common step need to produce the maximum number of distinct gaps between consecutive points?

Chung and Graham suggested a quadratic growth rate in 1976.

Four per progression suffice on the line (k ≥ 2) and circle (k ≥ 3).

---

On the line, for every k ≥ 2, the 4k points give 3k − 3 distinct gap lengths.
On the circle, for every k ≥ 3, they give 3k, counting the wraparound gap.
The same construction works in both settings after scaling to a unit circle.

The proof below gives the examples. For the upper bounds and the question
on p. 75, see F. R. K. Chung and R. L. Graham, On the set of distances
determined by the union of arithmetic progressions (1976).
https://fanchung.ucsd.edu/mypaps/fanpap/fc9set.pdf

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace ProgressionGaps

/-- Positive distances between distinct consecutive points of a real set. -/
def lineGaps (P : Set ℝ) : Set ℝ :=
  {d | ∃ x ∈ P, 0 < d ∧ x + d ∈ P ∧ ∀ y, x < y → y < x + d → y ∉ P}

/-- Equal-length real arithmetic progressions with a common difference. -/
def lineProgressions {k n : ℕ} (β : Fin k → ℝ) (α : ℝ) : Set ℝ :=
  Set.range fun p : Fin k × Fin n => β p.1 + (p.2.val : ℝ) * α

/-- Positive clockwise gaps on the unit circle.
The fractional part tests membership in the periodic lift, including at the
wraparound and, for a singleton, at the next lift of the same point. -/
def circleGaps (P : Set ℝ) : Set ℝ :=
  {d | ∃ x ∈ P, 0 < d ∧ Int.fract (x + d) ∈ P ∧
    ∀ y, x < y → y < x + d → Int.fract y ∉ P}

/-- The union of `k` circular arithmetic progressions of `n` terms
with a common difference. -/
noncomputable def progressionPoints {k n : ℕ} (β : Fin k → ℝ) (α : ℝ) : Set ℝ :=
  Set.range fun p : Fin k × Fin n => Int.fract (β p.1 + (p.2.val : ℝ) * α)

def LineClaim : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (β : Fin k → ℝ) (α : ℝ), 0 < α ∧
    let P := lineProgressions (n := 4) β α
    P.encard = (4 * k : ℕ) ∧ (lineGaps P).encard = (3 * k - 3 : ℕ)

def CircleClaim : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (β : Fin k → ℝ) (α : ℝ), 0 < α ∧ α < 1 ∧
    let P := progressionPoints (n := 4) β α
    P.encard = (4 * k : ℕ) ∧ (circleGaps P).encard = (3 * k : ℕ)

end ProgressionGaps

/-! ## Proofs -/

namespace ProgressionGaps

/-- A strict ordering supplies both the point count and the consecutive distances. -/
theorem encard_ordered {s : ℕ} (z : ℕ → ℝ) (P : Set ℝ)
    (hm : StrictMonoOn z (Set.Iio s)) (hc : ∀ x, x ∈ P ↔ ∃ i < s, z i = x) :
    P.encard = s := by
  let F : Fin s → ℝ := fun i => z i
  have heq : P = Set.range F := by
    ext x
    rw [hc]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨_, i.isLt, h⟩⟩
  have hf : Function.Injective F := fun i j h => Fin.ext (hm.injOn i.isLt j.isLt h)
  rw [heq, hf.encard_range]
  simp

private theorem consecutive_unique {P : ℝ → Prop} {x d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (hdp : P (x + d)) (hep : P (x + e))
    (hdm : ∀ y, x < y → y < x + d → ¬ P y) (hem : ∀ y, x < y → y < x + e → ¬ P y) :
    d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact (hem _ (by linarith) (by linarith) hdp).elim
  · exact h
  · exact (hdm _ (by linarith) (by linarith) hep).elim

private theorem no_index_between {s i j : ℕ} {z : ℕ → ℝ}
    (hm : StrictMonoOn z (Set.Iio s)) (hi : i + 1 < s) (hj : j < s) :
    ¬ (z i < z j ∧ z j < z (i + 1)) := by
  rintro ⟨hl, hr⟩
  have hi' : i < s := by omega
  have h1 := (hm.lt_iff_lt hi' hj).mp hl
  have h2 := (hm.lt_iff_lt hj hi).mp hr
  omega

theorem lineGaps_ordered {s : ℕ} (z : ℕ → ℝ) (P : Set ℝ)
    (hm : StrictMonoOn z (Set.Iio s)) (hc : ∀ x, x ∈ P ↔ ∃ i < s, z i = x) (d : ℝ) :
    d ∈ lineGaps P ↔ ∃ i, i + 1 < s ∧ z (i + 1) - z i = d := by
  have nextGap (i : ℕ) (hi : i + 1 < s) : z i + (z (i + 1) - z i) ∈ P ∧
      ∀ y, z i < y → y < z i + (z (i + 1) - z i) → y ∉ P := by
    rw [add_sub_cancel]
    refine ⟨(hc _).mpr ⟨_, hi, rfl⟩, ?_⟩
    intro y hl hr hy
    obtain ⟨j, hj, rfl⟩ := (hc _).mp hy
    exact no_index_between hm hi hj ⟨hl, hr⟩
  constructor
  · rintro ⟨x, hx, hd, hx', hbetween⟩
    obtain ⟨i, hi, rfl⟩ := (hc _).mp hx
    obtain ⟨j, hj, he⟩ := (hc _).mp hx'
    have hlt : i < j := (hm.lt_iff_lt hi hj).mp (by linarith)
    have hi' : i + 1 < s := by omega
    have hpos := hm hi hi' (Nat.lt_succ_self i)
    exact ⟨i, hi', consecutive_unique (P := (· ∈ P)) (by linarith) hd
      (nextGap i hi').1 hx' (nextGap i hi').2 hbetween⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' := lt_trans (Nat.lt_succ_self i) hi
    exact ⟨z i, (hc _).mpr ⟨i, hi', rfl⟩, sub_pos.mpr (hm hi' hi (by omega)),
      (nextGap i hi).1, (nextGap i hi).2⟩

theorem circleGaps_ordered {s : ℕ} (hs : 0 < s) (z : ℕ → ℝ) (P : Set ℝ)
    (h0 : z 0 = 0) (hend : z s = 1) (hm : StrictMonoOn z (Set.Iio (s + 1)))
    (hc : ∀ x, x ∈ P ↔ ∃ i < s, z i = x) (d : ℝ) :
    d ∈ circleGaps P ↔ ∃ i < s, z (i + 1) - z i = d := by
  have hb (i : ℕ) (hi : i < s) : 0 ≤ z i ∧ z i < 1 := by
    rw [← h0, ← hend]
    exact ⟨hm.monotoneOn (Nat.zero_lt_succ _) (by exact Nat.lt_succ_of_lt hi)
      (Nat.zero_le i), hm (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self s) hi⟩
  have nextGap (i : ℕ) (hi : i < s) :
      Int.fract (z i + (z (i + 1)-z i)) ∈ P ∧
      ∀ y, z i < y → y < z i + (z (i + 1)-z i) → Int.fract y ∉ P := by
    rw [add_sub_cancel]
    have he : z (i + 1) ≤ 1 := hend ▸ hm.monotoneOn (show i + 1 < s + 1 by omega)
      (Nat.lt_succ_self s) (by omega)
    constructor
    · rcases Nat.lt_or_ge (i + 1) s with ht | ht
      · rw [Int.fract_eq_self.mpr (hb _ ht)]
        exact (hc _).mpr ⟨_, ht, rfl⟩
      · rw [show i + 1=s by omega, hend, Int.fract_one]
        exact (hc 0).mpr ⟨0, hs, h0⟩
    · intro y hl hr
      rw [Int.fract_eq_self.mpr ⟨(hb i hi).1.trans hl.le, hr.trans_le he⟩]
      intro hy
      obtain ⟨j, hj, rfl⟩ := (hc _).mp hy
      exact no_index_between hm (by omega) (by omega) ⟨hl, hr⟩
  constructor
  · rintro ⟨x, hx, hd, hx', hbetween⟩
    obtain ⟨i, hi, rfl⟩ := (hc _).mp hx
    have hpos := hm (Nat.lt_succ_of_lt hi) (show i + 1 < s + 1 by omega) (Nat.lt_succ_self i)
    exact ⟨i, hi, consecutive_unique (P := fun y => Int.fract y ∈ P) (by linarith) hd
      (nextGap i hi).1 hx' (nextGap i hi).2 hbetween⟩
  · rintro ⟨i, hi, rfl⟩
    have hpos := hm (Nat.lt_succ_of_lt hi) (show i + 1 < s + 1 by omega) (Nat.lt_succ_self i)
    exact ⟨z i, (hc _).mpr ⟨i, hi, rfl⟩, sub_pos.mpr hpos, (nextGap i hi).1, (nextGap i hi).2⟩

section
variable {q : ℕ} [NeZero q]

private theorem grid_modulus_pos : (0 : ℝ) < q := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)

/-- Normalizing the finite set of lengths preserves its cardinality. -/
theorem normalizedLengths_encard (D : Finset ℕ) :
    ((fun h : ℕ => (h : ℝ) / q) '' (D : Set ℕ)).encard = D.card := by
  have hinj : Function.Injective (fun h : ℕ => (h : ℝ) / q) := by
    intro h k he
    have he' := (div_left_inj₀ (grid_modulus_pos (q := q)).ne').mp he
    exact_mod_cast he'
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
end

/-! ### Integer coordinates -/

/-- The common difference before normalizing the circumference. -/
def U (k : ℕ) : ℕ := 100 * k

/-- The displacement from one progression start to the next. -/
def d (k i : ℕ) : ℕ := 170 * k + (if i = 0 then 1 else 3 * i)

/-- The start of progression `i` before reducing modulo the period. -/
def b (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => b k i + d k i

@[simp] theorem b_zero (k : ℕ) : b k 0 = 0 := rfl

theorem b_succ (k i : ℕ) : b k (i + 1) = b k i + d k i := rfl

/-- The common integer circumference of the circular construction. -/
def period (k : ℕ) : ℕ := b k k

/-- The unwrapped integer representative of a term. -/
def point (k i j : ℕ) : ℕ := b k i + j * U k

/-- The full set of integer points in the linear construction. -/
def linePoints (k : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin k × Fin 4)).image fun p => point k p.1 p.2

theorem mem_linePoints {k x : ℕ} :
    x ∈ linePoints k ↔ ∃ i < k, ∃ j < 4, point k i j = x := by
  constructor
  · intro hx
    obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_image.mp hx
    exact ⟨i, i.isLt, j, j.isLt, he⟩
  · rintro ⟨i, hi, j, hj, he⟩
    exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_univ _, he⟩

/-- The first within-band gap between terms of consecutive progressions. -/
def leftGap (k i : ℕ) : ℕ := 2 * U k - d k i

/-- The second within-band gap between terms of consecutive progressions. -/
def rightGap (k i : ℕ) : ℕ := d k i - U k

/-- The gap between terms of progressions separated by two start displacements. -/
def skipGap (k i j : ℕ) : ℕ := d k i + d k j - 3 * U k

/-- The cyclic successor index of a progression. -/
def next (k i : ℕ) : ℕ := (i + 1) % k

theorem next_lt {k i : ℕ} (hk : 0 < k) : next k i < k :=
  Nat.mod_lt _ hk

theorem next_eq_of_lt {k i : ℕ} (hi : i + 1 < k) : next k i = i + 1 :=
  Nat.mod_eq_of_lt hi

theorem next_eq_zero {k i : ℕ} (hi : i + 1 = k) : next k i = 0 := by
  simp [next, hi]

/-- Candidate gaps on the line, with the end gaps and internal gaps. -/
def lineLengths (k : ℕ) : Finset ℕ :=
  {U k} ∪ (Finset.range (k - 1)).image (leftGap k) ∪
    (Finset.range (k - 1)).image (rightGap k) ∪
    (Finset.range (k - 2)).image (fun i => skipGap k i (i + 1))

/-- Candidate gaps on the circle, using cyclic adjacent start displacements. -/
def circleLengths (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (leftGap k) ∪
    (Finset.range k).image (rightGap k) ∪
    (Finset.range k).image (fun i => skipGap k i (next k i))

theorem mem_lineLengths {k h : ℕ} :
    h ∈ lineLengths k ↔
      ((h = U k ∨ (∃ i < k - 1, leftGap k i = h)) ∨
        (∃ i < k - 1, rightGap k i = h)) ∨
      (∃ i < k - 2, skipGap k i (i + 1) = h) := by
  simp only [lineLengths, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range]

theorem mem_circleLengths {k h : ℕ} :
    h ∈ circleLengths k ↔
      ((∃ i < k, leftGap k i = h) ∨ (∃ i < k, rightGap k i = h)) ∨
      (∃ i < k, skipGap k i (next k i) = h) := by
  simp only [circleLengths, Finset.mem_union, Finset.mem_image, Finset.mem_range]

theorem d_bounds {k i : ℕ} (hi : i < k) : 170 * k ≤ d k i ∧ d k i < 173 * k := by
  unfold d
  split <;> omega

theorem d_injective (k : ℕ) : Function.Injective (d k) := by
  intro i j hij
  simp only [d, Nat.add_left_cancel_iff] at hij
  split at hij <;> split at hij <;> omega

/-! ### Distinct lengths -/

private theorem left_band {k i : ℕ} (hi : i < k) :
    27 * k < leftGap k i ∧ leftGap k i ≤ 30 * k := by
  have h := d_bounds hi
  unfold leftGap U
  omega

private theorem right_band {k i : ℕ} (hi : i < k) :
    70 * k ≤ rightGap k i ∧ rightGap k i < 73 * k := by
  have h := d_bounds hi
  unfold rightGap U
  omega

private theorem skip_band {k i j : ℕ} (hi : i < k) (hj : j < k) :
    40 * k ≤ skipGap k i j ∧ skipGap k i j < 46 * k := by
  have h₁ := d_bounds hi
  have h₂ := d_bounds hj
  unfold skipGap U
  omega

private theorem left_inj {k i j : ℕ} (hi : i < k) (hj : j < k)
    (h : leftGap k i = leftGap k j) : i = j := by
  have hi' := (d_bounds hi).2
  have hj' := (d_bounds hj).2
  apply d_injective k
  unfold leftGap U at h
  omega

private theorem right_inj {k i j : ℕ} (hi : i < k) (hj : j < k)
    (h : rightGap k i = rightGap k j) : i = j := by
  have hi' := (d_bounds hi).1
  have hj' := (d_bounds hj).1
  apply d_injective k
  unfold rightGap U at h
  omega

private theorem line_skip_eq (k i : ℕ) :
    skipGap k i (i + 1) = 40 * k + (if i = 0 then 4 else 6 * i + 3) := by
  by_cases hi : i = 0
  · simp [skipGap, d, U, hi]
    omega
  · simp [skipGap, d, U, hi]
    omega

private theorem line_skip_injective (k : ℕ) :
    Function.Injective (fun i => skipGap k i (i + 1)) := by
  intro i j h
  change skipGap k i (i + 1) = skipGap k j (j + 1) at h
  rw [line_skip_eq, line_skip_eq] at h
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] at h <;> omega

private theorem circle_skip_eq {k i : ℕ} (hk : 3 ≤ k) (hi : i < k) :
    skipGap k i (next k i) =
      40 * k + (if i = 0 then 4 else if i + 1 = k then 3 * i + 1 else 6 * i + 3) := by
  by_cases hlast : i + 1 = k
  · have hi0 : i ≠ 0 := by omega
    rw [next_eq_zero hlast]
    simp [skipGap, d, U, hi0, hlast]
    omega
  · rw [next_eq_of_lt (by omega : i + 1 < k), line_skip_eq]
    simp [hlast]

private theorem circle_skip_inj {k i j : ℕ} (hk : 3 ≤ k) (hi : i < k) (hj : j < k)
    (h : skipGap k i (next k i) = skipGap k j (next k j)) : i = j := by
  rw [circle_skip_eq hk hi, circle_skip_eq hk hj] at h
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    by_cases hiLast : i + 1 = k <;> by_cases hjLast : j + 1 = k <;>
      simp [hi0, hj0, hiLast, hjLast] at h <;> omega

private theorem gap_union_spec {k n m : ℕ} (f : ℕ → ℕ) (hk : 0 < k)
    (hn : n ≤ k) (hm : m ≤ k) (hf : ∀ i < m, f i < k)
    (hskip : ∀ i j, i < m → j < m → skipGap k i (f i) = skipGap k j (f j) → i = j) :
    let gaps := (Finset.range n).image (leftGap k) ∪
      ((Finset.range n).image (rightGap k) ∪
        (Finset.range m).image (fun i => skipGap k i (f i)))
    gaps.card = n + n + m ∧ ∀ h ∈ gaps, h < U k := by
  let L := (Finset.range n).image (leftGap k)
  let R := (Finset.range n).image (rightGap k)
  let S := (Finset.range m).image (fun i => skipGap k i (f i))
  have lband {h : ℕ} (hh : h ∈ L) : h ≤ 30 * k := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    exact (left_band ((Finset.mem_range.mp hi).trans_le hn)).2
  have rband {h : ℕ} (hh : h ∈ R) : 70 * k ≤ h ∧ h < 73 * k := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    exact right_band ((Finset.mem_range.mp hi).trans_le hn)
  have sband {h : ℕ} (hh : h ∈ S) : 40 * k ≤ h ∧ h < 46 * k := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    exact skip_band ((Finset.mem_range.mp hi).trans_le hm) (hf i (Finset.mem_range.mp hi))
  have hL : L.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact left_inj ((Finset.mem_range.mp hi).trans_le hn)
      ((Finset.mem_range.mp hj).trans_le hn) hij
  have hR : R.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact right_inj ((Finset.mem_range.mp hi).trans_le hn)
      ((Finset.mem_range.mp hj).trans_le hn) hij
  have hS : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hskip i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun h hr hs => ?_
    have hr' := (rband hr).1
    have hs' := (sband hs).2
    omega
  have hLRS : Disjoint L (R ∪ S) := by
    refine Finset.disjoint_left.mpr fun h hl hrs => ?_
    have hl' := lband hl
    rcases Finset.mem_union.mp hrs with hr | hs
    · have h := (rband hr).1
      omega
    · have h := (sband hs).1
      omega
  change (L ∪ (R ∪ S)).card = n + n + m ∧ ∀ h ∈ L ∪ (R ∪ S), h < U k
  constructor
  · rw [Finset.card_union_of_disjoint hLRS, Finset.card_union_of_disjoint hRS, hL, hR, hS,
      Nat.add_assoc]
  · intro h hh
    simp only [Finset.mem_union] at hh
    unfold U
    rcases hh with hl | hr | hs
    · have h := lband hl
      omega
    · have h := (rband hr).2
      omega
    · have h := (sband hs).2
      omega

/-- The linear spectrum has exactly the Chung–Graham bound for every
`k ≥ 2`. -/
theorem card_lineLengths {k : ℕ} (hk : 2 ≤ k) : (lineLengths k).card = 3 * k - 3 := by
  let L := (Finset.range (k - 1)).image (leftGap k)
  let R := (Finset.range (k - 1)).image (rightGap k)
  let S := (Finset.range (k - 2)).image (fun i => skipGap k i (i + 1))
  have hspec : (L ∪ (R ∪ S)).card = (k - 1) + (k - 1) + (k - 2) ∧
      ∀ h ∈ L ∪ (R ∪ S), h < U k :=
    gap_union_spec (fun i => i + 1) (by omega) (by omega) (by omega)
      (fun i hi => by omega) (fun _ _ _ _ h => line_skip_injective k h)
  have hU : Disjoint ({U k} : Finset ℕ) (L ∪ (R ∪ S)) := by
    refine Finset.disjoint_left.mpr ?_
    intro h hh hright
    have he := Finset.mem_singleton.mp hh
    exact (hspec.2 h hright).ne he
  change ((({U k} ∪ L) ∪ R) ∪ S).card = _
  simp only [Finset.union_assoc]
  rw [Finset.card_union_of_disjoint hU, Finset.card_singleton, hspec.1]
  omega

/-- The circular spectrum has exactly the Chung–Graham bound for every
`k ≥ 3`. -/
theorem card_circleLengths {k : ℕ} (hk : 3 ≤ k) : (circleLengths k).card = 3 * k := by
  have hk' : 0 < k := by omega
  have h := (gap_union_spec (next k) hk' (n := k) (m := k) le_rfl le_rfl
    (fun _ _ => next_lt hk') (fun _ _ hi hj he => circle_skip_inj hk hi hj he)).1
  rw [circleLengths, Finset.union_assoc, h]
  omega

/-! ### Increasing orders -/

private theorem b_mono (k : ℕ) : Monotone (b k) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [b_succ]
  exact Nat.le_add_right _ _

private theorem d_spacing {k i : ℕ} (hk : 0 < k) (hi : i < k) :
    U k < d k i ∧ d k i < 2 * U k := by
  unfold U d
  split <;> omega

private theorem d_sum_bound (k i j : ℕ) (hk : 0 < k) : 3 * U k < d k i + d k j := by
  unfold U d
  omega

private theorem leftGap_pos {k i : ℕ} (hk : 0 < k) (hi : i < k) : 0 < leftGap k i := by
  have h := (d_spacing hk hi).2
  unfold leftGap
  omega

private theorem rightGap_pos {k i : ℕ} (hk : 0 < k) (hi : i < k) : 0 < rightGap k i := by
  have h := (d_spacing hk hi).1
  unfold rightGap
  omega

private theorem skipGap_pos (k i j : ℕ) (hk : 0 < k) : 0 < skipGap k i j := by
  have h := d_sum_bound k i j hk
  unfold skipGap
  omega

private def offset (k p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => leftGap k p
  | 2 => U k
  | _ => U k + leftGap k p

private def cell (k i p r : ℕ) : ℕ := b k i + offset k p r

private def cellGap (k p r : ℕ) : ℕ := if r = 1 then rightGap k p else leftGap k p

private theorem cell_succ {k i p r : ℕ} (hk : 0 < k) (hp : p < k) (hr : r < 3) :
    cell k i p (r + 1) = cell k i p r + cellGap k p r := by
  have hb := d_spacing hk hp
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
    simp [cell, offset, cellGap, leftGap, rightGap] <;> omega

private theorem cellGap_pos {k p r : ℕ} (hk : 0 < k) (hp : p < k) :
    0 < cellGap k p r := by
  unfold cellGap
  split
  · exact rightGap_pos hk hp
  · exact leftGap_pos hk hp

private theorem cell_end {k i p : ℕ} (hk : 0 < k) (hp : p < k) :
    b k (i + 1) = cell k i p 3 + skipGap k p i := by
  have hb := d_spacing hk hp
  have hs := d_sum_bound k p i hk
  simp only [b_succ, cell, offset, leftGap, skipGap]
  omega

private theorem cell_lt_end {k i p r : ℕ} (hk : 0 < k) (hp : p < k) (hr : r < 4) :
    cell k i p r < b k (i + 1) := by
  have hb := d_spacing hk hp
  have hs := d_sum_bound k p i hk
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [b_succ, cell, offset, leftGap] <;> omega

private def prev (k i : ℕ) : ℕ := if i = 0 then k - 1 else i - 1

private theorem prev_lt {k i : ℕ} (hi : i < k) : prev k i < k := by
  unfold prev
  split <;> omega

private theorem next_prev {k i : ℕ} (hi : i < k) : next k (prev k i) = i := by
  unfold next prev
  split
  · rename_i h
    have he : k - 1 + 1 = k := by omega
    simp [he, h]
  · rename_i h
    have he : i - 1 + 1 = i := by omega
    simp [he, Nat.mod_eq_of_lt hi]

private theorem next_bounded {k i : ℕ} (hi : i < k) : next k i < k :=
  Nat.mod_lt _ (by omega)

private theorem prev_next {k i : ℕ} (hi : i < k) : prev k (next k i) = i := by
  by_cases h : i + 1 < k
  · simp [next, Nat.mod_eq_of_lt h, prev]
  · have he : i + 1 = k := by omega
    rw [next_eq_zero he]
    change k - 1 = i
    omega

private theorem block_index {n : ℕ} : 4 * (n / 4) + n % 4 = n := by
  have h := Nat.mod_add_div n 4
  omega

/-- The increasing order on one period, with the period endpoint appended. -/
@[no_expose] def circleOrder (k n : ℕ) : ℕ :=
  if n = 4 * k then period k else cell k (n / 4) (prev k (n / 4)) (n % 4)

/-- The increasing order after cutting the construction open on the line. -/
@[no_expose] def lineOrder (k n : ℕ) : ℕ :=
  if n < 2 then point k 0 n
  else if n + 2 < 4 * k then cell k ((n + 2) / 4) ((n + 2) / 4 - 1) ((n + 2) % 4)
  else point k (k - 1) (n + 4 - 4 * k)

private theorem circleOrder_cell {k i r : ℕ} (hi : i < k) (hr : r < 4) :
    circleOrder k (4 * i + r) = cell k i (prev k i) r := by
  have hne : 4 * i + r ≠ 4 * k := by omega
  have hdiv : (4 * i + r) / 4 = i := by omega
  have hmod : (4 * i + r) % 4 = r := by omega
  simp only [circleOrder, ite_eq_right hne, hdiv, hmod]

private theorem circleOrder_cell_zero {k i : ℕ} (hi : i ≤ k) :
    circleOrder k (4 * i) = b k i := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · simpa [cell, offset] using circleOrder_cell hlt (r := 0) (by omega)
  · simp [circleOrder, period]

theorem circleOrder_zero (k : ℕ) : circleOrder k 0 = 0 := by
  simpa using circleOrder_cell_zero (k := k) (i := 0) (Nat.zero_le k)

theorem circleOrder_end (k : ℕ) : circleOrder k (4 * k) = period k := by
  simp [circleOrder]

theorem lineOrder_zero (k : ℕ) : lineOrder k 0 = 0 := by
  simp [lineOrder, point]

private theorem lineOrder_mid {k i r : ℕ} (hi : 0 < i) (hik : i < k) (hr : r < 4) :
    lineOrder k (4 * i + r - 2) = cell k i (i - 1) r := by
  have ha : ¬ 4 * i + r - 2 < 2 := by omega
  have hb : 4 * i + r - 2 + 2 < 4 * k := by omega
  have hdiv : (4 * i + r - 2 + 2) / 4 = i := by omega
  have hmod : (4 * i + r - 2 + 2) % 4 = r := by omega
  simp only [lineOrder, ite_eq_right ha, ite_eq_left hb, hdiv, hmod]

private theorem lineOrder_ending {k r : ℕ} (hk : 2 ≤ k) (hr : r < 2) :
    lineOrder k (4 * k - 2 + r) = point k (k - 1) (r + 2) := by
  have ha : ¬ 4 * k - 2 + r < 2 := by omega
  have hb : ¬ 4 * k - 2 + r + 2 < 4 * k := by omega
  have he : 4 * k - 2 + r + 4 - 4 * k = r + 2 := by omega
  simp only [lineOrder, ite_eq_right ha, ite_eq_right hb, he]

private theorem cell_point {k i r : ℕ} (hi : 0 < i) (hik : i < k) (hr : r < 4) :
    cell k i (i - 1) r = point k (if r % 2 = 0 then i else i - 1)
      (r / 2 + 2 * (r % 2)) := by
  have hb := d_spacing (show 0 < k by omega) (show i - 1 < k by omega)
  have he := b_succ k (i - 1)
  have he' : i - 1 + 1 = i := by omega
  rw [he'] at he
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [cell, point, offset, leftGap] <;> omega

private theorem circleCell_point {k i r : ℕ} (hi : i < k) (hr : r < 4) :
    cell k i (prev k i) r = point k (if r % 2 = 0 then i else prev k i)
      (r / 2 + 2 * (r % 2)) % period k := by
  have hcell : cell k i (prev k i) r < period k :=
    (cell_lt_end (show 0 < k by omega) (prev_lt hi) hr).trans_le
      (b_mono k (show i + 1 ≤ k by omega))
  by_cases h0 : i = 0
  · subst i
    have hbk := b_succ k (k - 1)
    have he : k - 1 + 1 = k := by omega
    rw [he] at hbk
    have hstep := d_spacing (show 0 < k by omega) (show k - 1 < k by omega)
    have hcases : point k (if r % 2 = 0 then 0 else prev k 0) (r / 2 + 2 * (r % 2)) =
        (r % 2) * period k + cell k 0 (prev k 0) r := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [prev, point, cell, offset, leftGap, period, hbk] <;> omega
    rw [hcases, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hcell]
  · rw [prev, ite_eq_right h0] at hcell ⊢
    rw [cell_point (Nat.pos_of_ne_zero h0) hi hr] at hcell
    rw [Nat.mod_eq_of_lt hcell, cell_point (Nat.pos_of_ne_zero h0) hi hr]

/-- The linear order lists precisely the progression points. -/
theorem lineOrder_coverage {k x : ℕ} (hk : 2 ≤ k) :
    (∃ n < 4 * k, lineOrder k n = x) ↔ ∃ i < k, ∃ j < 4, point k i j = x := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    by_cases ha : n < 2
    · exact ⟨0, by omega, n, by omega, by simp [lineOrder, ha]⟩
    by_cases hb : n + 2 < 4 * k
    · let i := (n + 2) / 4
      let r := (n + 2) % 4
      have hi : 0 < i := by dsimp [i]; omega
      have hik : i < k := by dsimp [i]; omega
      have hr : r < 4 := Nat.mod_lt _ (by omega)
      have he : lineOrder k n = cell k i (i - 1) r := by simp [lineOrder, ha, hb, i, r]
      rw [cell_point hi hik hr] at he
      exact ⟨_, by split <;> omega, _, by omega, he.symm⟩
    · exact ⟨k - 1, by omega, n + 4 - 4 * k, by omega, by simp [lineOrder, ha, hb]⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    by_cases hj0 : j < 2
    · by_cases hi0 : i = 0
      · subst i
        exact ⟨j, by omega, by simp [lineOrder, hj0]⟩
      · refine ⟨4 * i + 2 * j - 2, by omega, ?_⟩
        rw [lineOrder_mid (Nat.pos_of_ne_zero hi0) hi (show 2 * j < 4 by omega),
          cell_point (Nat.pos_of_ne_zero hi0) hi (show 2 * j < 4 by omega)]
        have hr : (2 * j) % 2 = 0 := by omega
        have hdiv : (2 * j) / 2 = j := by omega
        simp [hr, hdiv]
    · by_cases hilast : i + 1 = k
      · refine ⟨4 * k - 2 + (j - 2), by omega, ?_⟩
        rw [lineOrder_ending hk (show j - 2 < 2 by omega)]
        congr 1 <;> omega
      · have hip : i + 1 < k := by omega
        let r := 2 * (j - 2) + 1
        have hr : r < 4 := by dsimp [r]; omega
        refine ⟨4 * (i + 1) + r - 2, by omega, ?_⟩
        rw [lineOrder_mid (Nat.succ_pos _) hip hr, cell_point (Nat.succ_pos _) hip hr]
        have hrm : r % 2 = 1 := by dsimp [r]; omega
        have hrd : r / 2 + 2 = j := by dsimp [r]; omega
        simp [hrm, hrd]

/-- The circular order lists precisely the distinct residues of the progression points. -/
theorem circleOrder_coverage {k x : ℕ} :
    (∃ n < 4 * k, circleOrder k n = x) ↔ ∃ i < k, ∃ j < 4, point k i j % period k = x := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    let i := n / 4
    let r := n % 4
    have hi : i < k := by dsimp [i]; omega
    have hr : r < 4 := Nat.mod_lt _ (by omega)
    have he : 4 * i + r = n := block_index
    rw [← he, circleOrder_cell hi hr, circleCell_point hi hr]
    refine ⟨_, ?_, _, by omega, rfl⟩
    split
    · exact hi
    · exact prev_lt hi
  · rintro ⟨i, hi, j, hj, rfl⟩
    by_cases hj0 : j < 2
    · refine ⟨4 * i + 2 * j, by omega, ?_⟩
      rw [circleOrder_cell hi (show 2 * j < 4 by omega),
        circleCell_point hi (show 2 * j < 4 by omega)]
      have hr : (2 * j) % 2 = 0 := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      simp [hr, hdiv]
    · let r := 2 * (j - 2) + 1
      have hr : r < 4 := by dsimp [r]; omega
      have hn := next_bounded hi
      refine ⟨4 * next k i + r, by omega, ?_⟩
      rw [circleOrder_cell hn hr, circleCell_point hn hr]
      have hrm : r % 2 = 1 := by dsimp [r]; omega
      have hrd : r / 2 + 2 = j := by dsimp [r]; omega
      simp [hrm, hrd, prev_next hi]

private theorem strictMonoOn_bounded {f : ℕ → ℕ} {m : ℕ}
    (hs : ∀ n, n + 1 < m → f n < f (n + 1)) : StrictMonoOn f (Set.Iio m) := by
  intro a ha b hb hab
  change a < m at ha
  change b < m at hb
  induction b with
  | zero => omega
  | succ t ih =>
    by_cases he : a = t
    · subst a
      exact hs t hb
    · exact (ih (by omega) (by omega)).trans (hs t hb)

private theorem circleOrder_inner_succ {k i r : ℕ} (hi : i < k) (hr : r < 3) :
    circleOrder k (4 * i + r + 1) = circleOrder k (4 * i + r) + cellGap k (prev k i) r := by
  rw [Nat.add_assoc, circleOrder_cell hi (show r + 1 < 4 by omega),
    circleOrder_cell hi (show r < 4 by omega)]
  exact cell_succ (by omega) (prev_lt hi) hr

private theorem circleOrder_end_succ {k i : ℕ} (hi : i < k) :
    circleOrder k (4 * i + 3 + 1) = circleOrder k (4 * i + 3) + skipGap k (prev k i) i := by
  have he : 4 * i + 3 + 1 = 4 * (i + 1) := by omega
  rw [he, circleOrder_cell_zero (show i + 1 ≤ k by omega), circleOrder_cell hi (by omega)]
  exact cell_end (by omega) (prev_lt hi)

private theorem lineOrder_inner_succ {k i r : ℕ} (hi : 0 < i) (hik : i < k) (hr : r < 3) :
    lineOrder k (4 * i + r - 2 + 1) = lineOrder k (4 * i + r - 2) + cellGap k (i - 1) r := by
  have he : 4 * i + r - 2 + 1 = 4 * i + (r + 1) - 2 := by omega
  rw [he, lineOrder_mid hi hik (show r + 1 < 4 by omega),
    lineOrder_mid hi hik (show r < 4 by omega)]
  exact cell_succ (by omega) (by omega) hr

private theorem lineOrder_end_succ {k i : ℕ} (hi : 0 < i) (hik : i + 1 < k) :
    lineOrder k (4 * i + 3 - 2 + 1) = lineOrder k (4 * i + 3 - 2) + skipGap k (i - 1) i := by
  have he : 4 * i + 3 - 2 + 1 = 4 * (i + 1) + 0 - 2 := by omega
  rw [he, lineOrder_mid (Nat.succ_pos _) hik (by omega),
    lineOrder_mid hi (show i < k by omega) (by omega)]
  simpa [cell, offset] using cell_end (k := k) (i := i) (p := i - 1) (by omega) (by omega)

private theorem lineOrder_frontZero_succ (k : ℕ) : lineOrder k 1 = lineOrder k 0 + U k := by
  simp [lineOrder, point]

private theorem lineOrder_frontOne_succ {k : ℕ} (hk : 2 ≤ k) :
    lineOrder k (1 + 1) = lineOrder k 1 + rightGap k 0 := by
  have h := (d_spacing (show 0 < k by omega) (show 0 < k by omega)).1
  have he : 1 + 1 = 4 * 1 + 0 - 2 := rfl
  rw [he, lineOrder_mid (by omega) (show 1 < k by omega) (by omega)]
  change b k 1 + 0 = b k 0 + 1 * U k + (d k 0 - U k)
  rw [show (1 : ℕ) = 0 + 1 by rfl, b_succ]
  omega

private theorem lineOrder_lastMid_succ {k : ℕ} (hk : 2 ≤ k) :
    lineOrder k (4 * k - 3 + 1) = lineOrder k (4 * k - 3) + rightGap k (k - 2) := by
  have h := d_spacing (show 0 < k by omega) (show k - 2 < k by omega)
  have he : 4 * k - 3 = 4 * (k - 1) + 3 - 2 := by omega
  have he' : 4 * k - 3 + 1 = 4 * k - 2 + 0 := by omega
  rw [he', lineOrder_ending hk (by omega), he,
    lineOrder_mid (by omega) (show k - 1 < k by omega) (by omega)]
  have hp : k - 1 - 1 = k - 2 := by omega
  simp only [cell, offset, point, hp, leftGap, rightGap]
  omega

private theorem lineOrder_last_succ {k : ℕ} (hk : 2 ≤ k) :
    lineOrder k (4 * k - 2 + 1) = lineOrder k (4 * k - 2) + U k := by
  rw [lineOrder_ending hk (by omega), show 4 * k - 2 = 4 * k - 2 + 0 by rfl,
    lineOrder_ending hk (by omega)]
  simp only [point]
  omega

private theorem lineOrder_succ_spec {k n : ℕ} (hk : 2 ≤ k) (hn : n + 1 < 4 * k) :
    ∃ g, 0 < g ∧ lineOrder k (n + 1) = lineOrder k n + g ∧
      (g = U k ∨ (∃ i, i + 1 < k ∧ (g = leftGap k i ∨ g = rightGap k i)) ∨
        ∃ i, i + 2 < k ∧ g = skipGap k i (i + 1)) := by
  have hk' : 0 < k := by omega
  have hU : 0 < U k := by unfold U; omega
  by_cases hz : n = 0
  · subst n
    exact ⟨U k, hU, lineOrder_frontZero_succ k, Or.inl rfl⟩
  by_cases ho : n = 1
  · subst n
    exact ⟨rightGap k 0, rightGap_pos hk' hk', lineOrder_frontOne_succ hk,
      Or.inr (Or.inl ⟨0, by omega, Or.inr rfl⟩)⟩
  by_cases hh : n = 4 * k - 2
  · subst n
    exact ⟨U k, hU, lineOrder_last_succ hk, Or.inl rfl⟩
  by_cases hh' : n = 4 * k - 3
  · subst n
    exact ⟨rightGap k (k - 2), rightGap_pos hk' (by omega), lineOrder_lastMid_succ hk,
      Or.inr (Or.inl ⟨k - 2, by omega, Or.inr rfl⟩)⟩
  let i := (n + 2) / 4
  let r := (n + 2) % 4
  have he : 4 * i + r - 2 = n := by
    have h := @block_index (n + 2)
    dsimp [i, r]
    omega
  have hi : 0 < i := by dsimp [i]; omega
  have hik : i < k := by dsimp [i]; omega
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  rw [← he]
  by_cases hr' : r < 3
  · refine ⟨cellGap k (i - 1) r, cellGap_pos hk' (by omega), lineOrder_inner_succ hi hik hr',
      Or.inr (Or.inl ⟨i - 1, by omega, ?_⟩)⟩
    unfold cellGap
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hthree : r = 3 := by omega
    have hnext : i + 1 < k := by omega
    have hnext' : i - 1 + 1 = i := by omega
    exact ⟨skipGap k (i - 1) i, skipGap_pos k (i - 1) i hk',
      by rw [hthree]; exact lineOrder_end_succ hi hnext,
      Or.inr (Or.inr ⟨i - 1, by omega, by rw [hnext']⟩)⟩

private theorem circleOrder_succ_spec {k n : ℕ} (hn : n < 4 * k) :
    ∃ g, 0 < g ∧ circleOrder k (n + 1) = circleOrder k n + g ∧
      ∃ i < k, g = leftGap k i ∨ g = rightGap k i ∨ g = skipGap k i (next k i) := by
  let i := n / 4
  let r := n % 4
  have hi : i < k := by dsimp [i]; omega
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  have hprev := prev_lt hi
  have he : 4 * i + r = n := block_index
  have hk : 0 < k := by omega
  rw [← he]
  by_cases hr' : r < 3
  · refine ⟨cellGap k (prev k i) r, cellGap_pos hk hprev, circleOrder_inner_succ hi hr',
      prev k i, hprev, ?_⟩
    unfold cellGap
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · have hr'' : r = 3 := by omega
    exact ⟨skipGap k (prev k i) i, skipGap_pos k _ _ hk,
      by rw [hr'']; exact circleOrder_end_succ hi, prev k i, hprev,
      Or.inr (Or.inr (by rw [next_prev hi]))⟩

/-- The linear enumeration is strictly increasing on its `4*k` entries. -/
theorem lineOrder_strictMonoOn {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (lineOrder k) (Set.Iio (4 * k)) := by
  apply strictMonoOn_bounded
  intro n hn
  obtain ⟨g, hg, he, _⟩ := lineOrder_succ_spec hk hn
  omega

/-- The circular enumeration is strictly increasing through the period endpoint. -/
theorem circleOrder_strictMonoOn (k : ℕ) : StrictMonoOn (circleOrder k) (Set.Iio (4 * k + 1)) := by
  apply strictMonoOn_bounded
  intro n hn
  obtain ⟨g, hg, he, _⟩ := circleOrder_succ_spec (k := k) (n := n) (by omega)
  omega

private theorem lineOrder_gap_iff_raw {k g : ℕ} (hk : 2 ≤ k) :
    (∃ n, n + 1 < 4 * k ∧ lineOrder k (n + 1) - lineOrder k n = g) ↔
    g = U k ∨ (∃ i, i + 1 < k ∧ (g = leftGap k i ∨ g = rightGap k i)) ∨
      ∃ i, i + 2 < k ∧ g = skipGap k i (i + 1) := by
  constructor
  · rintro ⟨n, hn, he⟩
    obtain ⟨t, _, ht, hclass⟩ := lineOrder_succ_spec hk hn
    rw [ht, Nat.add_sub_cancel_left] at he
    exact he ▸ hclass
  · rintro (rfl | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨0, by omega, by rw [lineOrder_frontZero_succ]; omega⟩
    · refine ⟨4 * (i + 1) + 0 - 2, by omega, ?_⟩
      rw [lineOrder_inner_succ (r := 0) (Nat.succ_pos _) hi (by omega)]
      simp [cellGap]
    · refine ⟨4 * (i + 1) + 1 - 2, by omega, ?_⟩
      rw [lineOrder_inner_succ (r := 1) (Nat.succ_pos _) hi (by omega)]
      simp [cellGap]
    · refine ⟨4 * (i + 1) + 3 - 2, by omega, ?_⟩
      rw [lineOrder_end_succ (Nat.succ_pos _) hi]
      simp

private theorem circleOrder_gap_iff_raw {k g : ℕ} :
    (∃ n < 4 * k, circleOrder k (n + 1) - circleOrder k n = g) ↔
    ∃ i < k, g = leftGap k i ∨ g = rightGap k i ∨ g = skipGap k i (next k i) := by
  constructor
  · rintro ⟨n, hn, he⟩
    obtain ⟨t, _, ht, hclass⟩ := circleOrder_succ_spec hn
    rw [ht, Nat.add_sub_cancel_left] at he
    exact he ▸ hclass
  · rintro ⟨i, hi, rfl | rfl | rfl⟩
    · have hnext := next_bounded hi
      refine ⟨4 * next k i + 0, by omega, ?_⟩
      rw [circleOrder_inner_succ (r := 0) hnext (by omega)]
      simp [cellGap, prev_next hi]
    · have hnext := next_bounded hi
      refine ⟨4 * next k i + 1, by omega, ?_⟩
      rw [circleOrder_inner_succ (r := 1) hnext (by omega)]
      simp [cellGap, prev_next hi]
    · have hnext := next_bounded hi
      refine ⟨4 * next k i + 3, by omega, ?_⟩
      rw [circleOrder_end_succ hnext]
      simp [prev_next hi]

/-- The finite set of consecutive gaps in the linear enumeration is `lineLengths`. -/
theorem lineOrder_gap_iff {k g : ℕ} (hk : 2 ≤ k) :
    (∃ n, n + 1 < 4 * k ∧ lineOrder k (n + 1) - lineOrder k n = g) ↔ g ∈ lineLengths k := by
  rw [lineOrder_gap_iff_raw hk, mem_lineLengths]
  constructor
  · rintro (rfl | ⟨i, hi, h | h⟩ | ⟨i, hi, h⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, by omega, h.symm⟩))
    · exact Or.inl (Or.inr ⟨i, by omega, h.symm⟩)
    · exact Or.inr ⟨i, by omega, h.symm⟩
  · rintro (((rfl | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, by omega, Or.inl h.symm⟩)
    · exact Or.inr (Or.inl ⟨i, by omega, Or.inr h.symm⟩)
    · exact Or.inr (Or.inr ⟨i, by omega, h.symm⟩)

/-- The finite set of consecutive gaps through the period endpoint is `circleLengths`. -/
theorem circleOrder_gap_iff {k g : ℕ} :
    (∃ n < 4 * k, circleOrder k (n + 1) - circleOrder k n = g) ↔ g ∈ circleLengths k := by
  rw [circleOrder_gap_iff_raw, mem_circleLengths]
  constructor
  · rintro ⟨i, hi, h | h | h⟩
    · exact Or.inl (Or.inl ⟨i, hi, h.symm⟩)
    · exact Or.inl (Or.inr ⟨i, hi, h.symm⟩)
    · exact Or.inr ⟨i, hi, h.symm⟩
  · rintro ((⟨i, hi, h⟩ | ⟨i, hi, h⟩) | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h.symm⟩
    · exact ⟨i, hi, Or.inr (Or.inl h.symm)⟩
    · exact ⟨i, hi, Or.inr (Or.inr h.symm)⟩

/-! ### Real coordinates -/

private theorem period_pos {k : ℕ} (hk : 0 < k) : 0 < period k := by
  have h := circleOrder_strictMonoOn k (show 0 < 4 * k + 1 by omega)
    (show 4 * k < 4 * k + 1 by omega) (show 0 < 4 * k by omega)
  rwa [circleOrder_zero, circleOrder_end] at h

/-- The real progressions in the linear example, in integral coordinates. -/
def realLinePoints (k : ℕ) : Set ℝ :=
  lineProgressions (n := 4) (fun i : Fin k => (b k i : ℝ)) (U k)

/-- The same progression starts and difference normalized by their circumference. -/
noncomputable def realCirclePoints (k : ℕ) : Set ℝ :=
  progressionPoints (n := 4) (fun i : Fin k => (b k i : ℝ) / period k)
    ((U k : ℝ) / period k)

private theorem line_cover {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    x ∈ realLinePoints k ↔ ∃ i < 4 * k, (lineOrder k i : ℝ) = x := by
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := (lineOrder_coverage hk).mpr ⟨_, i.isLt, _, j.isLt, rfl⟩
    exact ⟨a, ha, by rw [he]; simp [point]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, j, hj, he⟩ := (lineOrder_coverage hk).mp ⟨a, ha, rfl⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), by simpa [point] using congrArg (fun n : ℕ => (n : ℝ)) he⟩

private theorem circ_term (k i j : ℕ) :
    Int.fract ((b k i : ℝ) / period k + j * ((U k : ℝ) / period k)) =
      ((point k i j % period k : ℕ) : ℝ) / period k := by
  rw [← Int.fract_div_natCast_eq_div_natCast_mod]
  congr 1
  simp only [point, Nat.cast_add, Nat.cast_mul]
  ring

private theorem circle_cover (k : ℕ) (x : ℝ) :
    x ∈ realCirclePoints k ↔ ∃ i < 4 * k, (circleOrder k i : ℝ) / period k = x := by
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := circleOrder_coverage.mpr ⟨_, i.isLt, _, j.isLt, rfl⟩
    exact ⟨a, ha, by rw [he]; exact (circ_term _ _ _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, j, hj, he⟩ := circleOrder_coverage.mp ⟨a, ha, rfl⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), (circ_term k i j).trans (by rw [he])⟩

/-- Four points in each of k progressions give exactly 3k−3 linear distances.
The second identity specifies the entire set of distances. -/
theorem four_line_spectrum {k : ℕ} (hk : 2 ≤ k) :
    (realLinePoints k).encard = (4 * k : ℕ) ∧
      lineGaps (realLinePoints k) = (fun n : ℕ => (n : ℝ)) '' (lineLengths k : Set ℕ) := by
  let z := fun i => (lineOrder k i : ℝ)
  have hm : StrictMonoOn z (Set.Iio (4 * k)) :=
    fun _ hi _ hj hij => Nat.cast_lt.mpr (lineOrder_strictMonoOn hk hi hj hij)
  refine ⟨encard_ordered z _ hm (line_cover hk), ?_⟩
  ext x
  rw [lineGaps_ordered z _ hm (line_cover hk)]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have inc := (lineOrder_strictMonoOn hk (show i < 4 * k by omega) hi (Nat.lt_succ_self i)).le
    exact ⟨_, (lineOrder_gap_iff hk).mp ⟨i, hi, rfl⟩, Nat.cast_sub inc⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, hi, he⟩ := (lineOrder_gap_iff hk).mpr hg
    have inc := (lineOrder_strictMonoOn hk (show i < 4 * k by omega) hi (Nat.lt_succ_self i)).le
    exact ⟨i, hi, by dsimp [z]; rw [← Nat.cast_sub inc, he]⟩

/-- Four terms per progression realize all 3k normalized circular distances. -/
theorem four_circle_spectrum {k : ℕ} (hk : 3 ≤ k) :
    (realCirclePoints k).encard = (4 * k : ℕ) ∧
      circleGaps (realCirclePoints k) =
        (fun n : ℕ => (n : ℝ) / period k) '' (circleLengths k : Set ℕ) := by
  let z := fun i => (circleOrder k i : ℝ) / period k
  have hp : (0 : ℝ) < period k := by exact_mod_cast period_pos (by omega : 0 < k)
  have hm : StrictMonoOn z (Set.Iio (4 * k + 1)) := by
    intro i hi j hj hij
    exact (div_lt_div_iff_of_pos_right hp).mpr
      (Nat.cast_lt.mpr (circleOrder_strictMonoOn k hi hj hij))
  have sub : Set.Iio (4 * k) ⊆ Set.Iio (4 * k + 1) := Set.Iio_subset_Iio (Nat.le_succ _)
  refine ⟨encard_ordered z _ (hm.mono sub) (circle_cover k), ?_⟩
  ext x
  rw [circleGaps_ordered (by omega : 0 < 4 * k) z _ (by simp [z, circleOrder_zero])
    (by simp [z, circleOrder_end, hp.ne']) hm (circle_cover k)]
  have diff (i : ℕ) (hi : i < 4 * k) :
      ((circleOrder k (i + 1) - circleOrder k i : ℕ) : ℝ) / period k = z (i + 1) - z i := by
    have inc := (circleOrder_strictMonoOn k (by exact Nat.lt_succ_of_lt hi)
      (show i + 1 < 4 * k + 1 by omega) (Nat.lt_succ_self i)).le
    rw [Nat.cast_sub inc, sub_div]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, circleOrder_gap_iff.mp ⟨i, hi, rfl⟩, diff _ hi⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, hi, he⟩ := circleOrder_gap_iff.mpr hg
    exact ⟨i, hi, by rw [← diff i hi, he]⟩

/-- Linear point count and number of distinct consecutive distances. -/
theorem four_line_counts {k : ℕ} (hk : 2 ≤ k) :
    (realLinePoints k).encard = (4 * k : ℕ) ∧
    (lineGaps (realLinePoints k)).encard = (3 * k - 3 : ℕ) := by
  obtain ⟨hP, hG⟩ := four_line_spectrum hk
  refine ⟨hP, ?_⟩
  rw [hG, (Nat.cast_injective (R := ℝ)).encard_image, Set.encard_coe_eq_coe_finsetCard,
    card_lineLengths hk]

/-- Circular point count and number of distinct clockwise distances. -/
theorem four_circle_counts {k : ℕ} (hk : 3 ≤ k) :
    (realCirclePoints k).encard = (4 * k : ℕ) ∧
    (circleGaps (realCirclePoints k)).encard = (3 * k : ℕ) := by
  obtain ⟨hP, hG⟩ := four_circle_spectrum hk
  let _ : NeZero (period k) := ⟨(period_pos (by omega : 0 < k)).ne'⟩
  exact ⟨hP, by rw [hG, normalizedLengths_encard, card_circleLengths hk]⟩

theorem line : LineClaim := by
  intro k hk
  exact ⟨fun i => (b k i : ℝ), U k, by exact_mod_cast (show 0 < U k by unfold U; omega),
    four_line_counts hk⟩

theorem circle : CircleClaim := by
  intro k hk
  have hp : (0 : ℝ) < period k := by exact_mod_cast period_pos (by omega : 0 < k)
  have hu : 0 < U k := by unfold U; omega
  have hlt : U k < period k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    unfold period U
    rw [b_succ]
    unfold d
    omega
  exact ⟨fun i => (b k i : ℝ) / period k, (U k : ℝ) / period k,
    div_pos (by exact_mod_cast hu) hp, (div_lt_one hp).mpr (by exact_mod_cast hlt),
    four_circle_counts hk⟩

#print axioms line
#print axioms circle

end ProgressionGaps
