/-
A 475-speed cover for the shifted lonely runner problem

There are 475 distinct positive integer speeds with initial positions on the
unit circle such that at every time at least one runner is within 1/481 of
the origin. At time 6/1924 the nearest runner is exactly 1/481 away.

---

A runner (v, a, h) has speed v and initial position (a + h/481)/4.
Distances are measured modulo one. This is the shifted problem.

The local replacement method is due to D. Poliakova, More (shifted)
runners, less loneliness, https://arxiv.org/abs/2609.23952.
C. Fang gives a 476-speed construction for the same radius in
Compatible local replacements for shifted lonely runners,
https://hexagonmath.org/pdf/2611.01188v1.
For the original disproof see M. Blanco, F. Criado and F. Santos,
https://arxiv.org/abs/2603.24784.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace ShiftedRunners
set_option autoImplicit false

abbrev Runner := ℕ × ℤ × ℤ

def removed : List ℕ :=
  [4,8,12,16,20,24,32,36,40,48,60,64,80,96,108,120,128,144,160,180,192,
   216,240,256,288,320,324,360,384,432,480,540,648,768,864,960]

def replacements : List Runner :=
  [(12,2,-2),(24,2,-2),(48,2,-2),(60,2,-2),(96,2,-2),(120,2,-2),(180,2,-2),
   (216,2,-2),(432,2,-2),(192,2,2),(240,2,2),(324,2,2),(384,2,2),(480,2,2),
   (16,0,4),(64,0,4),(80,0,4),(288,0,4),(256,0,-4),(320,0,-4),(648,0,-8),
   (1,3,-1),(3,3,-1),(9,3,-1),(27,3,-1),(81,3,-1),
   (5,1,1),(15,1,1),(135,1,1),(405,1,1),(45,1,-1)]

def runners : List Runner :=
  replacements ++ (((List.range 480).map (fun i => 2*(i+1))).filter
    (fun v => v ∉ removed)).map (fun v => (v,0,0))

noncomputable def position (d t : ℝ) (r : Runner) : ℝ :=
  r.1 * t + (r.2.1 + r.2.2 * d) / 4

def Claim : Prop :=
  runners.length = 475 ∧ (runners.map Prod.fst).Nodup ∧
  (∀ r ∈ runners, 0 < r.1) ∧
  (∀ t : ℝ, ∃ r ∈ runners, ∃ j : ℤ, |position (1/481) t r - j| ≤ 1/481) ∧
  (∀ r ∈ runners, ∀ j : ℤ, 1/481 ≤ |position (1/481) (6/1924) r - j|)

end ShiftedRunners

/-! ## Proofs -/

namespace ShiftedRunners
set_option autoImplicit false

private def fits (q : ℕ) (k i : ℤ) (r : Runner) : Bool :=
  let m : ℤ := ↑(4*r.1 / q)
  decide (m * q = 4 * (r.1 : ℤ) ∧
    (k*m + r.2.1) % 4 = 0 ∧
    -24 ≤ m*i + 6*r.2.2 ∧ m*(i+1) + 6*r.2.2 ≤ 24)

private def valid (qs : List ℕ) (rs : List Runner) : Bool :=
  qs.all fun q => decide (q % 4 = 0) &&
    [1,3].all fun k => (List.range 12).all fun i =>
      rs.any (fits q k ((i : ℤ) - 6))

private theorem checked : valid removed replacements = true := by decide +kernel

private theorem mesh {x : ℝ} (h : |x| ≤ 1) :
    ∃ i : ℕ, i < 12 ∧ (i : ℝ) - 6 ≤ 6*x ∧ 6*x ≤ (i : ℝ) - 6 + 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  by_cases hh : x = 1
  · exact ⟨11, by decide, by norm_num [hh], by norm_num [hh]⟩
  let i := ⌊6*x+6⌋₊
  have hi : (i : ℝ) ≤ 6*x+6 := Nat.floor_le (by linarith)
  have hu : 6*x+6 < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have hlt : (i : ℝ) < 12 := by linarith [lt_of_le_of_ne hr hh]
  exact ⟨i, by exact_mod_cast hlt, by linarith, by linarith⟩

private theorem replace {qs : List ℕ} {rs : List Runner}
    (h : valid qs rs = true) {q : ℕ} (hq : q ∈ qs)
    {t d : ℝ} (hd : 0 < d) {k : ℤ} (hk : k % 2 = 1)
    (ht : |(q : ℝ)*t-k| ≤ d) :
    ∃ r ∈ rs, ∃ j : ℤ, |position d t r - j| ≤ d := by
  have hx : |((q : ℝ)*t-k)/d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact ht
  obtain ⟨i,hi,hl,hu⟩ := mesh hx
  rw [← mul_div_assoc, le_div_iff₀ hd] at hl
  rw [← mul_div_assoc, div_le_iff₀ hd] at hu
  have hk' : k%4 ∈ ([1,3] : List ℤ) := by simp; omega
  have hq0 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true] at hq0
  have hq' := hq0.2
  have hs := List.all_eq_true.mp (List.all_eq_true.mp hq' _ hk') i (List.mem_range.mpr hi)
  obtain ⟨r,hr,hf⟩ := List.any_eq_true.mp hs
  let m : ℤ := ↑(4*r.1 / q)
  simp only [fits, decide_eq_true_eq] at hf
  obtain ⟨hqm,hm,h1,h2⟩ := hf
  have hmod : (k*m+r.2.1)%4 = 0 := by
    rw [Int.add_emod, Int.mul_emod]
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod] at hm
    exact hm
  obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero hmod
  refine ⟨r, hr, j, ?_⟩
  have he : (m : ℝ)*q = 4 * (r.1 : ℝ) := by unfold m; exact_mod_cast hqm
  have he' : (k : ℝ)*m + r.2.1 = 4 * (j : ℝ) := by exact_mod_cast hj
  have hml : -24 ≤ (m : ℝ)*((i : ℝ)-6)+6*r.2.2 := by exact_mod_cast h1
  have hmu : (m : ℝ)*((i : ℝ)-6+1)+6*r.2.2 ≤ 24 := by exact_mod_cast h2
  have hm0 : 0 ≤ (m : ℝ) := by unfold m; positivity
  unfold position
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hm0, mul_le_mul_of_nonneg_right hml hd.le,
      congrArg (fun y : ℝ => y*t) he, he']
  · linarith only [mul_le_mul_of_nonneg_left hu hm0, mul_le_mul_of_nonneg_right hmu hd.le,
      congrArg (fun y : ℝ => y*t) he, he']

private theorem nearest (N : ℕ) (hn : 0 < N) (t : ℝ) :
    ∃ w : ℕ, 0 < w ∧ w ≤ N ∧ ∃ k : ℤ,
      |((2*w : ℕ) : ℝ)*t-k| ≤ 1/((N : ℝ)+1) ∧ (2*w % 4 = 0 → k%2 = 1) := by
  classical
  let P (w : ℕ) := 0 < w ∧ w ≤ N ∧ ∃ k : ℤ, |((2*w : ℕ) : ℝ)*t-k| ≤ 1/((N : ℝ)+1)
  have ex : ∃ w, P w := by
    obtain ⟨w,hw,hN,h⟩ := Real.exists_nat_abs_mul_sub_round_le (2*t) hn
    refine ⟨w,hw,hN,round ((w : ℝ)*(2*t)), ?_⟩
    push_cast
    rw [mul_comm (2 : ℝ),mul_assoc]
    exact h
  let w := Nat.find ex
  obtain ⟨hw,hN,k,h⟩ := (show P w from Nat.find_spec ex)
  refine ⟨w,hw,hN,k,h,?_⟩
  intro he
  by_contra hbad
  have hw' : 2*w = 2*(2*(w/2)) := by omega
  have hk : k = 2*(k/2) := by omega
  have hw'' : (((2*w : ℕ) : ℝ)) = 2 * (((2*(w/2) : ℕ) : ℝ)) := by exact_mod_cast hw'
  have hk' : (k : ℝ) = 2*((k/2 : ℤ) : ℝ) := by exact_mod_cast hk
  have hh : P (w/2) := by
    refine ⟨by omega, by omega, k/2, ?_⟩
    rw [hw'', hk', abs_le] at h
    rw [abs_le]
    constructor <;> linarith [show 0 < 1/((N : ℝ)+1) by positivity]
  exact Nat.find_min ex (show w/2 < w by omega) hh

theorem coverage (t : ℝ) : ∃ r ∈ runners, ∃ j : ℤ, |position (1/481) t r - j| ≤ 1/481 := by
  obtain ⟨w,hw,hN,k,h,hk⟩ := nearest 480 (by decide) t
  norm_num at h
  by_cases he : 2*w ∈ removed
  · have h4 : (2*w)%4 = 0 := by
      have hq0 := List.all_eq_true.mp checked (2*w) he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0
      exact hq0.1
    obtain ⟨r,hr,j,hj⟩ := replace (t := t) checked he (by norm_num : (0 : ℝ) < 1/481) (hk h4) (by simpa using h)
    exact ⟨r,List.mem_append_left _ hr,j,hj⟩
  · refine ⟨(2*w,0,0),List.mem_append_right _ (List.mem_map.mpr ⟨2*w,?_,rfl⟩),k,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w-1,List.mem_range.mpr (by omega),by omega⟩,
        by simpa using he⟩
    · simpa [position] using h

private def residue (r : Runner) : ℤ := 6*r.1 + 481*r.2.1 + r.2.2

private theorem lower (r : Runner) (hr : r ∈ runners) (j : ℤ) :
    1/481 ≤ |position (1/481) (6/1924) r - j| := by
  have hc : runners.all (fun u => decide (4 ≤ residue u % 1924 ∧ residue u % 1924 ≤ 1920)) = true :=
    by decide +kernel
  have hb := of_decide_eq_true (List.all_eq_true.mp hc r hr)
  have hd : residue r - 1924*j ≤ -4 ∨ 4 ≤ residue r - 1924*j := by omega
  unfold residue at hd
  unfold position
  rw [le_abs]
  rcases hd with h|h
  · right
    have hh : 6*(r.1 : ℝ) + 481*r.2.1 + r.2.2 - 1924*j ≤ -4 := by exact_mod_cast h
    linarith
  · left
    have hh : (4 : ℝ) ≤ 6*(r.1 : ℝ) + 481*r.2.1 + r.2.2 - 1924*j := by exact_mod_cast h
    linarith

theorem result : Claim := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, coverage, lower⟩
  have hp : runners.all (fun r => decide (0 < r.1)) = true := by decide +kernel
  simpa [List.all_eq_true] using hp

#print axioms result
end ShiftedRunners
