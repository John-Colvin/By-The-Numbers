/-
Day 9 of Mathsmass 🎄

We prove one direction of Hanbaek Lyu’s conjecture on firefly synchronisation and settle the 3×3 case in full.

Place one firefly in each cell of a rectangular grid with at least two rows and two columns. Neighbours share an edge. There’s no wrap-around.

Each firefly has a clock which cycles through k states, numbered 0 to k−1, where k ≥ 3.

A firefly flashes in state b = ⌊(k−1)/2⌋.

At each tick all the clocks advance one step simultaneously, with one exception. A firefly in a state greater than b waits if a neighbour is flashing.

Once all the clocks agree, they stay synchronised forever.

Lyu conjectured that on any finite square grid, k = 4 is the only value that guarantees synchronisation from every starting configuration.

For every k ≠ 4, we construct a starting configuration of least period k+1 that never synchronises. The construction works on every rectangular grid.

For nine fireflies in a 3×3 square, we prove that k = 4 always works. The clocks agree within 33 ticks and the fireflies flash together within 36.

Up to rotations and reflections, just one starting configuration attains both bounds.

1 0 2
3 1 3
3 2 3

At tick 33 all nine clocks read 2. At tick 36 the fireflies flash together for the first time.

Whether k = 4 guarantees synchronisation on square grids of all sizes remains open.

Lyu’s conjecture (see abstract)
https://arxiv.org/abs/1610.00837

---

Hanbaek Lyu, Time Complexity of Synchronization of Discrete Pulse-coupled
Oscillators on Trees, Journal of Cellular Automata 18 (2026), 289–317.
The finite-grid question is in the abstract. Conjecture 1.1 in the
preprint concerns random configurations on an infinite lattice.

The initial state is at tick 0. The two sharp bounds on a 3×3 grid with
four states are 33 ticks to synchronisation and 36 ticks to the first
simultaneous flash. The same eight configurations attain both bounds.

For k ≠ 4 the construction repeats a two-by-two tile, truncated at the
boundary. For k = 4 the proof encodes all 262,144 configurations at once,
using two bits per cell. Lean verifies both the correspondence with the
grid dynamics and the finite calculations.

Lean 4.36.0, core library only.
-/
module

@[expose] public section

namespace Firefly

theorem nzPos {k : Nat} [NeZero k] : 0 < k :=
  Nat.pos_of_ne_zero (NeZero.ne k)

/-! ## Section 1: Finite-grid firefly cellular automaton -/

/-- A finite `m × n` grid with cell colors in `{0, …, k - 1}`. -/
abbrev Grid (m n k : Nat) := Fin m → Fin n → Fin k

/-- The blinking color `b = ⌊(k - 1) / 2⌋`. -/
def blinkColor (k : Nat) : Nat := (k - 1) / 2

/-- Orthogonal (von Neumann) adjacency on an `m × n` grid with free boundaries
(no wraparound). -/
def adj {m n : Nat} (p q : Fin m × Fin n) : Prop :=
  (p.1.val = q.1.val ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2.val = q.2.val ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- Cell `(r, c)` has an orthogonal neighbor currently in the blink state `b`. -/
def hasBlinkNeighbor {m n k : Nat} (g : Grid m n k) (r : Fin m) (c : Fin n) : Prop :=
  ∃ (r' : Fin m) (c' : Fin n), adj (r, c) (r', c') ∧ (g r' c').val = blinkColor k

/-- Computable Boolean test for `hasBlinkNeighbor`. -/
def hasBlinkNeighborB {m n k : Nat} (g : Grid m n k) (r : Fin m) (c : Fin n) : Bool :=
  let b := blinkColor k
  (if _ : r.val > 0 then (g ⟨r.val - 1, by omega⟩ c).val == b else false) ||
  (if h : r.val + 1 < m then (g ⟨r.val + 1, h⟩ c).val == b else false) ||
  (if _ : c.val > 0 then (g r ⟨c.val - 1, by omega⟩).val == b else false) ||
  (if h : c.val + 1 < n then (g r ⟨c.val + 1, h⟩).val == b else false)

/-- One simultaneous tick of the `k`-color firefly cellular automaton:
a cell in state `x > b` waits (keeps `x`) if an orthogonal neighbor is in
state `b`; otherwise it advances to `(x + 1) mod k`. -/
def step {m n k : Nat} [NeZero k] (g : Grid m n k) : Grid m n k :=
  fun r c =>
    let x := g r c
    if x.val > blinkColor k ∧ hasBlinkNeighborB g r c = true then
      x
    else
      ⟨(x.val + 1) % k, Nat.mod_lt _ nzPos⟩

/-- The grid obtained after `t` simultaneous ticks starting from `g`. -/
def orbit {m n k : Nat} [NeZero k] (g : Grid m n k) : Nat → Grid m n k
  | 0 => g
  | t + 1 => step (orbit g t)

/-- A grid is synchronized if all cells have the same color. -/
def Synchronized {m n k : Nat} (g : Grid m n k) : Prop :=
  ∃ x : Fin k, ∀ (r : Fin m) (c : Fin n), g r c = x

/-- An initial grid eventually synchronizes if some tick yields a synchronized grid. -/
def EventuallySynchronizes {m n k : Nat} [NeZero k] (g : Grid m n k) : Prop :=
  ∃ t : Nat, Synchronized (orbit g t)

/-- `g` synchronizes at exact time `t`: it is synchronized at tick `t` and at
no earlier tick. -/
def SyncTime {m n k : Nat} [NeZero k] (g : Grid m n k) (t : Nat) : Prop :=
  Synchronized (orbit g t) ∧ ∀ s < t, ¬ Synchronized (orbit g s)

/-- `g` is periodic with minimal positive period `p`. -/
def HasLeastPeriod {m n k : Nat} [NeZero k] (g : Grid m n k) (p : Nat) : Prop :=
  p > 0 ∧ orbit g p = g ∧ ∀ q, 0 < q → q < p → orbit g q ≠ g

/-- Construct a `3 × 3` 4-color grid from its 9 entries in row-major order. -/
def gridOfDigits (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Fin 4) : Grid 3 3 4
  | ⟨0, _⟩, ⟨0, _⟩ => d0
  | ⟨0, _⟩, ⟨1, _⟩ => d1
  | ⟨0, _⟩, ⟨2, _⟩ => d2
  | ⟨1, _⟩, ⟨0, _⟩ => d3
  | ⟨1, _⟩, ⟨1, _⟩ => d4
  | ⟨1, _⟩, ⟨2, _⟩ => d5
  | ⟨2, _⟩, ⟨0, _⟩ => d6
  | ⟨2, _⟩, ⟨1, _⟩ => d7
  | ⟨2, _⟩, ⟨2, _⟩ => d8

/-- The unique seed worst-case configuration `102 / 313 / 323`. -/
def worstSeed : Grid 3 3 4 :=
  gridOfDigits 1 0 2 3 1 3 3 2 3

/-- 90-degree clockwise rotation of a `3 × 3` grid. -/
def rot90 {k : Nat} (g : Grid 3 3 k) : Grid 3 3 k :=
  fun r c => g ⟨2 - c.val, by omega⟩ r

/-- Horizontal reflection (left–right flip) of a `3 × 3` grid. -/
def reflectH {k : Nat} (g : Grid 3 3 k) : Grid 3 3 k :=
  fun r c => g r ⟨2 - c.val, by omega⟩

/-- Apply `r` quarter turns after optionally reflecting horizontally. -/
def applyDihedral {k : Nat} (r : Fin 4) (f : Bool) (g : Grid 3 3 k) : Grid 3 3 k :=
  let g' := if f then reflectH g else g
  match r with
  | ⟨0, _⟩ => g'
  | ⟨1, _⟩ => rot90 g'
  | ⟨2, _⟩ => rot90 (rot90 g')
  | ⟨3, _⟩ => rot90 (rot90 (rot90 g'))

/-- `g` is a rotation or reflection of `102 / 313 / 323`. -/
def isDihedralOfSeed (g : Grid 3 3 4) : Prop :=
  ∃ (r : Fin 4) (f : Bool), g = applyDihedral r f worstSeed

/-- All nine fireflies flash at tick t. -/
def Flash (g : Grid 3 3 4) (t : Nat) : Prop :=
  ∀ i j, (orbit g t i j).val = blinkColor 4

def FirstFlash (g : Grid 3 3 4) (t : Nat) : Prop :=
  Flash g t ∧ ∀ s < t, ¬ Flash g s

/-- The periodic obstruction for rectangles, and the complete 3×3 result
with sharp bounds for both synchronisation and the first shared flash. -/
def Claim : Prop :=
  (∀ (k m n : Nat) [NeZero k], k ≥ 3 → k ≠ 4 → m ≥ 2 → n ≥ 2 →
    ∃ g : Grid m n k, HasLeastPeriod g (k + 1) ∧ ¬ EventuallySynchronizes g) ∧
  (∀ (k : Nat) [NeZero k], k ≥ 3 →
    ((∀ g : Grid 3 3 k, EventuallySynchronizes g) ↔ k = 4)) ∧
  (∀ g : Grid 3 3 4, Synchronized (orbit g 33) ∧
    (SyncTime g 33 ↔ isDihedralOfSeed g) ∧
    (∃ t ≤ 36, Flash g t) ∧
    (FirstFlash g 36 ↔ isDihedralOfSeed g) ∧
    (SyncTime g 33 → orbit g 33 = fun _ _ => 2)) ∧
  (SyncTime worstSeed 33 ∧ FirstFlash worstSeed 36)

end Firefly

/-! ## Proofs -/

namespace Firefly

theorem hasBlinkNeighborB_eq_true_iff {m n k : Nat} (g : Grid m n k) (r : Fin m) (c : Fin n) :
    hasBlinkNeighborB g r c = true ↔ hasBlinkNeighbor g r c := by
  unfold hasBlinkNeighborB hasBlinkNeighbor
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((h1 | h2) | h3) | h4)
    · split at h1
      · simp only [beq_iff_eq] at h1
        refine ⟨⟨r.val - 1, by omega⟩, c, Or.inr ⟨rfl, Or.inr ?_⟩, h1⟩
        dsimp only; omega
      · cases h1
    · split at h2
      · simp only [beq_iff_eq] at h2
        exact ⟨⟨r.val + 1, by assumption⟩, c, Or.inr ⟨rfl, Or.inl rfl⟩, h2⟩
      · cases h2
    · split at h3
      · simp only [beq_iff_eq] at h3
        refine ⟨r, ⟨c.val - 1, by omega⟩, Or.inl ⟨rfl, Or.inr ?_⟩, h3⟩
        dsimp only; omega
      · cases h3
    · split at h4
      · simp only [beq_iff_eq] at h4
        exact ⟨r, ⟨c.val + 1, by assumption⟩, Or.inl ⟨rfl, Or.inl rfl⟩, h4⟩
      · cases h4
  · rintro ⟨r', c', hadj, hval⟩
    dsimp only [adj] at hadj
    rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · right
      have hpos : c.val + 1 < n := by have := c'.isLt; omega
      have hr' : r' = r := Fin.ext hr.symm
      have hc' : c' = ⟨c.val + 1, hpos⟩ := Fin.ext hc.symm
      rw [dite_eq_left hpos, beq_iff_eq, ← hr', ← hc']
      exact hval
    · left; right
      have hpos : c.val > 0 := by omega
      have hr' : r' = r := Fin.ext hr.symm
      have hc' : c' = ⟨c.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [dite_eq_left hpos, beq_iff_eq, ← hr', ← hc']
      exact hval
    · left; left; right
      have hpos : r.val + 1 < m := by have := r'.isLt; omega
      have hr' : r' = ⟨r.val + 1, hpos⟩ := Fin.ext hr.symm
      have hc' : c' = c := Fin.ext hc.symm
      rw [dite_eq_left hpos, beq_iff_eq, ← hr', ← hc']
      exact hval
    · left; left; left
      have hpos : r.val > 0 := by omega
      have hr' : r' = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hc' : c' = c := Fin.ext hc.symm
      rw [dite_eq_left hpos, beq_iff_eq, ← hr', ← hc']
      exact hval

theorem step_apply_hold {m n k : Nat} [NeZero k] (g : Grid m n k) (r : Fin m) (c : Fin n)
    (hx : (g r c).val > blinkColor k) (hn : hasBlinkNeighbor g r c) :
    step g r c = g r c := by
  unfold step
  have hnb : hasBlinkNeighborB g r c = true := (hasBlinkNeighborB_eq_true_iff g r c).mpr hn
  exact ite_eq_left ⟨hx, hnb⟩

theorem step_apply_advance {m n k : Nat} [NeZero k] (g : Grid m n k) (r : Fin m) (c : Fin n)
    (h : ¬ ((g r c).val > blinkColor k ∧ hasBlinkNeighbor g r c)) :
    (step g r c).val = ((g r c).val + 1) % k := by
  unfold step
  have h' : ¬ ((g r c).val > blinkColor k ∧ hasBlinkNeighborB g r c = true) := by
    intro ⟨hx, hnb⟩
    exact h ⟨hx, (hasBlinkNeighborB_eq_true_iff g r c).mp hnb⟩
  change (if (g r c).val > blinkColor k ∧ hasBlinkNeighborB g r c = true then g r c
    else ⟨((g r c).val + 1) % k, Nat.mod_lt _ nzPos⟩).val = ((g r c).val + 1) % k
  rw [ite_eq_right h']

theorem step_eq_self_iff {m n k : Nat} [NeZero k] (hk : k ≥ 2)
    (g : Grid m n k) (r : Fin m) (c : Fin n) :
    step g r c = g r c ↔ (g r c).val > blinkColor k ∧ hasBlinkNeighbor g r c := by
  constructor
  · intro heq
    have hcontra : ¬ ¬ ((g r c).val > blinkColor k ∧ hasBlinkNeighbor g r c) := by
      intro h
      have hval := step_apply_advance g r c h
      rw [heq] at hval
      have hlt := (g r c).isLt
      by_cases hlast : (g r c).val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have htop : (g r c).val + 1 = k := by omega
        rw [htop, Nat.mod_self] at hval; omega
    exact by
      by_cases hh : (g r c).val > blinkColor k ∧ hasBlinkNeighbor g r c
      · exact hh
      · exact absurd hh hcontra
  · rintro ⟨hx, hn⟩
    exact step_apply_hold g r c hx hn

theorem orbit_add {m n k : Nat} [NeZero k] (g : Grid m n k) (s t : Nat) :
    orbit g (s + t) = orbit (orbit g s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (orbit g (s + t)) = step (orbit (orbit g s) t)
    rw [ih]

/-- A synchronized grid at color `x` advances uniformly to `(x + 1) mod k`. -/
theorem step_const {m n k : Nat} [NeZero k] (x : Fin k) :
    step (fun (_ : Fin m) (_ : Fin n) => x) =
      fun _ _ => ⟨(x.val + 1) % k, Nat.mod_lt _ nzPos⟩ := by
  funext r c
  apply Fin.ext
  apply step_apply_advance
  rintro ⟨hx, _, _, _, hb⟩
  dsimp at hx hb
  omega

theorem synchronized_step {m n k : Nat} [NeZero k] {g : Grid m n k} (h : Synchronized g) :
    Synchronized (step g) := by
  rcases h with ⟨x, hx⟩
  have hg : g = fun _ _ => x := by funext r c; exact hx r c
  rw [hg, step_const]
  exact ⟨⟨(x.val + 1) % k, Nat.mod_lt _ nzPos⟩, fun _ _ => rfl⟩

theorem synchronized_orbit_add {m n k : Nat} [NeZero k] {g : Grid m n k}
    (h : Synchronized g) (t : Nat) : Synchronized (orbit g t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact synchronized_step ih

theorem synchronized_orbit_mono {m n k : Nat} [NeZero k] {g : Grid m n k}
    {s t : Nat} (h : Synchronized (orbit g s)) (hst : s ≤ t) :
    Synchronized (orbit g t) := by
  have heq : t = s + (t - s) := by omega
  rw [heq, orbit_add]
  exact synchronized_orbit_add h (t - s)

theorem orbit_const {m n k : Nat} [NeZero k] (x : Fin k) (t : Nat) :
    orbit (fun (_ : Fin m) (_ : Fin n) => x) t =
      fun _ _ => ⟨(x.val + t) % k, Nat.mod_lt _ nzPos⟩ := by
  induction t with
  | zero =>
    funext r c
    apply Fin.ext
    simp [orbit, Nat.mod_eq_of_lt x.isLt]
  | succ t ih =>
    simp only [orbit, ih, step_const]
    funext r c
    apply Fin.ext
    simp [Nat.add_assoc, Nat.mod_add_mod]

theorem syncTime_of_not_sync_prev {m n k : Nat} [NeZero k] {g : Grid m n k} {D : Nat}
    (hD : D ≥ 1) (hsync : Synchronized (orbit g D))
    (hprev : ¬ Synchronized (orbit g (D - 1))) : SyncTime g D := by
  refine ⟨hsync, fun s hs hss => hprev ?_⟩
  exact synchronized_orbit_mono hss (by omega)

/-! ## Section 2: Necessary condition (`k ≥ 3`, `k ≠ 4`, `m, n ≥ 2`) -/

private theorem blinkColor_props {k : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) :
    let b := blinkColor k
    1 ≤ b ∧ 2 * b ≤ k - 1 ∧ 1 ≤ k - 2 * b ∧ k - 2 * b ≤ b := by
  unfold blinkColor
  omega

/-- Map a grid coordinate `(r, c)` to its corner of the `2 × 2` parity tile,
ordered clockwise starting at the upper left:
`(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 1) ↦ 2`, `(1, 0) ↦ 3`. -/
def cornerOf (r c : Nat) : Fin 4 :=
  match r % 2, c % 2 with
  | 0, 0 => 0
  | 0, _ => 1
  | _, 0 => 3
  | _, _ => 2

/-- Blink time modulo `P = k + 1` of each corner of the `2 × 2` parity tile. -/
def blinkTime (k : Nat) (i : Fin 4) : Nat :=
  let b := blinkColor k
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => 2 * b
  | ⟨3, _⟩ => k

/-- Clockwise lag from corner `i` to corner `i + 1 (mod 4)`. -/
def lag (k : Nat) (i : Fin 4) : Nat :=
  let b := blinkColor k
  match i with
  | ⟨0, _⟩ => b
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => k - 2 * b
  | ⟨3, _⟩ => 1

/-- Clockwise next corner on the 4-cycle. -/
def nextCorner (i : Fin 4) : Fin 4 :=
  ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩

/-- Counterclockwise previous corner on the 4-cycle. -/
def prevCorner (i : Fin 4) : Fin 4 :=
  ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩

/-- Proposed color of a corner with outgoing clockwise lag `j` at elapsed time
`t ∈ {0, …, k}` since its last blink. -/
def phaseColor (k j t : Nat) : Nat :=
  let b := blinkColor k
  (b + t - if t > j then 1 else 0) % k

private theorem phaseColor_eq_blink_iff {k j t : Nat}
    (hk : k ≥ 3) (hk4 : k ≠ 4) (hj1 : 1 ≤ j) (hjb : j ≤ blinkColor k) (ht : t ≤ k) :
    phaseColor k j t = blinkColor k ↔ t = 0 := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  unfold phaseColor
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.not_lt_zero, ite_false, Nat.add_zero, Nat.sub_zero, iff_true]
    exact Nat.mod_eq_of_lt (by omega)
  · constructor
    · intro h
      by_cases htj : t > j
      · rw [ite_eq_left htj] at h; dsimp only at h
        by_cases hwrap : blinkColor k + t - 1 < k
        · rw [Nat.mod_eq_of_lt hwrap] at h; omega
        · have hsub : blinkColor k + t - 1 = k + (blinkColor k + t - 1 - k) := by omega
          have hrem : blinkColor k + t - 1 - k < k := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hrem] at h; omega
      · rw [ite_eq_right htj] at h; dsimp only at h
        have hlt : blinkColor k + t < k := by omega
        rw [Nat.sub_zero, Nat.mod_eq_of_lt hlt] at h; omega
    · intro h; exact absurd h ht0

private theorem phaseColor_at_lag_gt_blink {k j : Nat}
    (hk : k ≥ 3) (hk4 : k ≠ 4) (hj1 : 1 ≤ j) (hjb : j ≤ blinkColor k) :
    phaseColor k j j > blinkColor k := by
  have ⟨_, h2b, _, _⟩ := blinkColor_props hk hk4
  unfold phaseColor
  simp only [Nat.lt_irrefl, ite_false, Nat.sub_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem phaseColor_hold_step {k j : Nat} :
    phaseColor k j (j + 1) = phaseColor k j j := by
  unfold phaseColor
  rw [ite_eq_left (by omega : j + 1 > j), ite_eq_right (by omega : ¬ j > j)]
  congr 1

private theorem phaseColor_not_gt_blink_late {k j t : Nat}
    (hk : k ≥ 3) (hk4 : k ≠ 4) (_hj1 : 1 ≤ j) (hjb : j ≤ blinkColor k)
    (ht_lo : k + 1 - blinkColor k ≤ t) (ht_hi : t ≤ k) :
    ¬ (phaseColor k j t > blinkColor k) := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  unfold phaseColor
  dsimp only
  rw [ite_eq_left (by omega : t > j)]
  have hsub : blinkColor k + t - 1 = k + (blinkColor k + t - 1 - k) := by omega
  have hrem : blinkColor k + t - 1 - k < k := by omega
  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
  omega

private theorem phaseColor_advance_step {k j t : Nat}
    (hk : k ≥ 3) (hk4 : k ≠ 4) (_hj1 : 1 ≤ j) (hjb : j ≤ blinkColor k)
    (ht : t ≤ k) (hneq : t ≠ j) :
    (phaseColor k j t + 1) % k = phaseColor k j ((t + 1) % (k + 1)) := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  unfold phaseColor
  dsimp only
  by_cases htk : t = k
  · subst htk
    have hmodP : (t + 1) % (t + 1) = 0 := Nat.mod_self _
    rw [hmodP, ite_eq_left (by omega : t > j), ite_eq_right (by omega : ¬ (0 > j))]
    rw [show blinkColor t + t - 1 = t + (blinkColor t - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : blinkColor t - 1 < t), Nat.add_zero, Nat.sub_zero,
      show blinkColor t - 1 + 1 = blinkColor t by omega, Nat.mod_eq_of_lt (by omega : blinkColor t < t),
      Nat.add_zero, Nat.mod_eq_of_lt (by omega : blinkColor t < t)]
  · have hmodP : (t + 1) % (k + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmodP]
    by_cases hlt : t < j
    · rw [ite_eq_right (by omega : ¬ (t > j)), ite_eq_right (by omega : ¬ (t + 1 > j))]
      rw [Nat.sub_zero, Nat.sub_zero, Nat.mod_add_mod]
      exact congrArg (· % k) (by omega)
    · rw [ite_eq_left (by omega : t > j), ite_eq_left (by omega : t + 1 > j)]
      rw [Nat.mod_add_mod]
      exact congrArg (· % k) (by omega)

/-- Elapsed time modulo `k + 1` since corner `i`'s last blink at global time `s`. -/
def elapsed (k s : Nat) (i : Fin 4) : Nat :=
  (s + (k + 1) - blinkTime k i) % (k + 1)

private theorem blinkTime_lt {k : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    blinkTime k i < k + 1 := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => change 0 < k + 1; omega
  | 1 => change blinkColor k < k + 1; omega
  | 2 => change 2 * blinkColor k < k + 1; omega
  | 3 => change k < k + 1; omega
  | n + 4 => omega

private theorem lag_bounds {k : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    1 ≤ lag k i ∧ lag k i ≤ blinkColor k := by
  have ⟨hb1, h2b, h1, h2⟩ := blinkColor_props hk hk4
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => change 1 ≤ blinkColor k ∧ blinkColor k ≤ blinkColor k; omega
  | 1 => change 1 ≤ blinkColor k ∧ blinkColor k ≤ blinkColor k; omega
  | 2 => change 1 ≤ k - 2 * blinkColor k ∧ k - 2 * blinkColor k ≤ blinkColor k; omega
  | 3 => change 1 ≤ 1 ∧ 1 ≤ blinkColor k; omega
  | n + 4 => omega

private theorem blinkTime_next {k : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    blinkTime k (nextCorner i) = (blinkTime k i + lag k i) % (k + 1) := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    change blinkColor k = (0 + blinkColor k) % (k + 1)
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  | 1 =>
    change 2 * blinkColor k = (blinkColor k + blinkColor k) % (k + 1)
    rw [show blinkColor k + blinkColor k = 2 * blinkColor k by omega, Nat.mod_eq_of_lt (by omega)]
  | 2 =>
    change k = (2 * blinkColor k + (k - 2 * blinkColor k)) % (k + 1)
    rw [show 2 * blinkColor k + (k - 2 * blinkColor k) = k by omega, Nat.mod_eq_of_lt (by omega)]
  | 3 =>
    have hnc : nextCorner ⟨3, hv⟩ = 0 := Fin.ext (by change (3 + 1) % 4 = 0; decide)
    rw [hnc]
    change 0 = (k + 1) % (k + 1)
    exact (Nat.mod_self (k + 1)).symm
  | n + 4 => omega

private theorem nextCorner_prevCorner (i : Fin 4) : nextCorner (prevCorner i) = i := by
  apply Fin.ext
  unfold nextCorner prevCorner
  dsimp only
  omega

private theorem blinkTime_prev {k : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    blinkTime k i = (blinkTime k (prevCorner i) + lag k (prevCorner i)) % (k + 1) := by
  have h := blinkTime_next hk hk4 (prevCorner i)
  rwa [nextCorner_prevCorner] at h

private theorem elapsed_eq_mod_form {k s : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    elapsed k s i = (s % (k + 1) + (k + 1) - blinkTime k i) % (k + 1) := by
  have hbt := blinkTime_lt hk hk4 i
  unfold elapsed
  have hsub : s + (k + 1) - blinkTime k i =
      (s % (k + 1) + (k + 1) - blinkTime k i) + (k + 1) * (s / (k + 1)) := by
    have := Nat.div_add_mod s (k + 1)
    omega
  rw [hsub, Nat.add_mul_mod_self_left]

private theorem elapsed_eq_zero_iff {k s : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    elapsed k s i = 0 ↔ s % (k + 1) = blinkTime k i := by
  have hbt := blinkTime_lt hk hk4 i
  rw [elapsed_eq_mod_form hk hk4 i]
  have hr : s % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  by_cases heq : s % (k + 1) = blinkTime k i
  · simp [heq]
  · constructor
    · intro h
      by_cases hlt : s % (k + 1) < blinkTime k i
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [show s % (k + 1) + (k + 1) - blinkTime k i =
            (k + 1) + (s % (k + 1) - blinkTime k i) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro h; exact absurd h heq

private theorem elapsed_succ {k s : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    elapsed k (s + 1) i = (elapsed k s i + 1) % (k + 1) := by
  have hbt := blinkTime_lt hk hk4 i
  unfold elapsed
  rw [show s + 1 + (k + 1) - blinkTime k i = (s + (k + 1) - blinkTime k i) + 1 by omega]
  simp [Nat.add_mod]

private theorem elapsed_next_eq_zero_iff {k s : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4) :
    elapsed k s (nextCorner i) = 0 ↔ elapsed k s i = lag k i := by
  have ⟨hj1, hjb⟩ := lag_bounds hk hk4 i
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  have hbt := blinkTime_lt hk hk4 i
  have hnext := blinkTime_next hk hk4 i
  rw [elapsed_eq_zero_iff hk hk4 (nextCorner i), hnext, elapsed_eq_mod_form hk hk4 i]
  have hr : s % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  by_cases hwrap : blinkTime k i + lag k i < k + 1
  · rw [Nat.mod_eq_of_lt hwrap]
    constructor
    · intro h
      rw [h, show blinkTime k i + lag k i + (k + 1) - blinkTime k i = (k + 1) + lag k i by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · intro h
      by_cases hlt : s % (k + 1) < blinkTime k i
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [show s % (k + 1) + (k + 1) - blinkTime k i =
            (k + 1) + (s % (k + 1) - blinkTime k i) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
  · have hwrap_eq : (blinkTime k i + lag k i) % (k + 1) = blinkTime k i + lag k i - (k + 1) := by
      have hlt_2P : blinkTime k i + lag k i < 2 * (k + 1) := by omega
      have heq : blinkTime k i + lag k i = (k + 1) + (blinkTime k i + lag k i - (k + 1)) := by omega
      have hrem : blinkTime k i + lag k i - (k + 1) < k + 1 := by omega
      calc (blinkTime k i + lag k i) % (k + 1)
          = ((k + 1) + (blinkTime k i + lag k i - (k + 1))) % (k + 1) := congrArg (· % _) heq
        _ = blinkTime k i + lag k i - (k + 1) := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
    rw [hwrap_eq]
    constructor
    · intro h
      rw [h, show blinkTime k i + lag k i - (k + 1) + (k + 1) - blinkTime k i = lag k i by omega,
        Nat.mod_eq_of_lt (by omega)]
    · intro h
      by_cases hlt : s % (k + 1) < blinkTime k i
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [show s % (k + 1) + (k + 1) - blinkTime k i =
            (k + 1) + (s % (k + 1) - blinkTime k i) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega

private theorem elapsed_prev_eq_zero_imp_late {k s : Nat} (hk : k ≥ 3) (hk4 : k ≠ 4) (i : Fin 4)
    (h : elapsed k s (prevCorner i) = 0) :
    k + 1 - blinkColor k ≤ elapsed k s i := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  have ⟨hj1, hjb⟩ := lag_bounds hk hk4 (prevCorner i)
  have hbt_p := blinkTime_lt hk hk4 (prevCorner i)
  have hprev := blinkTime_prev hk hk4 i
  have hsr := (elapsed_eq_zero_iff hk hk4 (prevCorner i)).mp h
  rw [elapsed_eq_mod_form hk hk4 i, hsr, hprev]
  by_cases hwrap : blinkTime k (prevCorner i) + lag k (prevCorner i) < k + 1
  · rw [Nat.mod_eq_of_lt hwrap]
    have hsimp : blinkTime k (prevCorner i) + (k + 1) -
        (blinkTime k (prevCorner i) + lag k (prevCorner i)) =
        k + 1 - lag k (prevCorner i) := by omega
    rw [hsimp, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hwrap_eq : (blinkTime k (prevCorner i) + lag k (prevCorner i)) % (k + 1) =
        blinkTime k (prevCorner i) + lag k (prevCorner i) - (k + 1) := by
      have hlt_2P : blinkTime k (prevCorner i) + lag k (prevCorner i) < 2 * (k + 1) := by omega
      have heq : blinkTime k (prevCorner i) + lag k (prevCorner i) =
          (k + 1) + (blinkTime k (prevCorner i) + lag k (prevCorner i) - (k + 1)) := by omega
      have hrem : blinkTime k (prevCorner i) + lag k (prevCorner i) - (k + 1) < k + 1 := by omega
      calc (blinkTime k (prevCorner i) + lag k (prevCorner i)) % (k + 1)
          = ((k + 1) + (blinkTime k (prevCorner i) + lag k (prevCorner i) - (k + 1))) % (k + 1) :=
            congrArg (· % _) heq
        _ = blinkTime k (prevCorner i) + lag k (prevCorner i) - (k + 1) := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
    rw [hwrap_eq]
    have hsimp : blinkTime k (prevCorner i) + (k + 1) -
        (blinkTime k (prevCorner i) + lag k (prevCorner i) - (k + 1)) =
        (k + 1) + (k + 1 - lag k (prevCorner i)) := by omega
    rw [hsimp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Color of corner `i` at global time `s` in the rotating-wave orbit. -/
def tileColor (k s : Nat) (i : Fin 4) : Nat :=
  phaseColor k (lag k i) (elapsed k s i)

/-- The rotating-wave grid at time `s` on an `m × n` rectangle, lifted from the
`2 × 2` parity tile by `(r % 2, c % 2)`. -/
def tileOrbit (k : Nat) [NeZero k] (m n s : Nat) : Grid m n k :=
  fun r c => ⟨tileColor k s (cornerOf r.val c.val), Nat.mod_lt _ nzPos⟩

/-- Initial configuration of the rotating-wave orbit: the `2 × 2` parity tile
`[[b, 0], [b + 1, k - b]]` tiled over the `m × n` rectangle. -/
def tileInit (k : Nat) [NeZero k] (m n : Nat) : Grid m n k :=
  tileOrbit k m n 0

/-- Confirm that `tileInit` is precisely the tiled `2 × 2` matrix
`[[b, 0], [b + 1, k - b]]`. -/
theorem tileInit_apply {k m n : Nat} [NeZero k] (hk : k ≥ 3) (hk4 : k ≠ 4)
    (r : Fin m) (c : Fin n) :
    (tileInit k m n r c).val =
      match r.val % 2, c.val % 2 with
      | 0, 0 => blinkColor k
      | 0, _ => 0
      | _, 0 => blinkColor k + 1
      | _, _ => k - blinkColor k := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  unfold tileInit tileOrbit tileColor phaseColor elapsed blinkTime lag cornerOf
  have h1 : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have h2 : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  rcases h1 with hr | hr <;> rcases h2 with hc | hc <;> simp only [hr, hc]
  · change (blinkColor k + (0 + (k + 1) - 0) % (k + 1) -
      if (0 + (k + 1) - 0) % (k + 1) > blinkColor k then 1 else 0) % k = blinkColor k
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.not_lt_zero, ite_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  · change (blinkColor k + (0 + (k + 1) - blinkColor k) % (k + 1) -
      if (0 + (k + 1) - blinkColor k) % (k + 1) > blinkColor k then 1 else 0) % k = 0
    have hmod1 : (0 + (k + 1) - blinkColor k) % (k + 1) = k + 1 - blinkColor k := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, ite_eq_left (by omega : k + 1 - blinkColor k > blinkColor k),
      show blinkColor k + (k + 1 - blinkColor k) - 1 = k by omega, Nat.mod_self]
  · change (blinkColor k + (0 + (k + 1) - k) % (k + 1) -
      if (0 + (k + 1) - k) % (k + 1) > 1 then 1 else 0) % k = blinkColor k + 1
    have hmod1 : (0 + (k + 1) - k) % (k + 1) = 1 := by
      rw [Nat.zero_add, show k + 1 - k = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, ite_eq_right (by omega : ¬ (1 > 1)), Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]
  · change (blinkColor k + (0 + (k + 1) - 2 * blinkColor k) % (k + 1) -
      if (0 + (k + 1) - 2 * blinkColor k) % (k + 1) > k - 2 * blinkColor k then 1 else 0) % k =
      k - blinkColor k
    have hmod1 : (0 + (k + 1) - 2 * blinkColor k) % (k + 1) = k + 1 - 2 * blinkColor k := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, ite_eq_left (by omega : k + 1 - 2 * blinkColor k > k - 2 * blinkColor k),
      show blinkColor k + (k + 1 - 2 * blinkColor k) - 1 = k - blinkColor k by omega,
      Nat.mod_eq_of_lt (by omega)]

private theorem cornerOf_step_c (r c : Nat) :
    cornerOf r (c + 1) = nextCorner (cornerOf r c) ∨
    cornerOf r (c + 1) = prevCorner (cornerOf r c) := by
  unfold cornerOf nextCorner prevCorner
  have h1 : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have h2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases h1 with hr | hr <;> rcases h2 with hc | hc
  · left; simp only [hr, hc, show (c + 1) % 2 = 1 by omega]; rfl
  · right; simp only [hr, hc, show (c + 1) % 2 = 0 by omega]; rfl
  · right; simp only [hr, hc, show (c + 1) % 2 = 1 by omega]; rfl
  · left; simp only [hr, hc, show (c + 1) % 2 = 0 by omega]; rfl

private theorem cornerOf_step_r (r c : Nat) :
    cornerOf (r + 1) c = nextCorner (cornerOf r c) ∨
    cornerOf (r + 1) c = prevCorner (cornerOf r c) := by
  unfold cornerOf nextCorner prevCorner
  have h1 : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have h2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases h1 with hr | hr <;> rcases h2 with hc | hc
  · right; simp only [hr, hc, show (r + 1) % 2 = 1 by omega]; rfl
  · left; simp only [hr, hc, show (r + 1) % 2 = 1 by omega]; rfl
  · left; simp only [hr, hc, show (r + 1) % 2 = 0 by omega]; rfl
  · right; simp only [hr, hc, show (r + 1) % 2 = 0 by omega]; rfl

private theorem cornerOf_symm {a b : Fin 4} (h : b = nextCorner a ∨ b = prevCorner a) :
    a = nextCorner b ∨ a = prevCorner b := by
  rcases h with rfl | rfl
  · right; apply Fin.ext; unfold nextCorner prevCorner; dsimp only; omega
  · left; apply Fin.ext; unfold nextCorner prevCorner; dsimp only; omega

private theorem cornerOf_adj_iff {r c r' c' : Nat}
    (h : (r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨ (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))) :
    cornerOf r' c' = nextCorner (cornerOf r c) ∨ cornerOf r' c' = prevCorner (cornerOf r c) := by
  rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · rw [← hr, ← hc]; exact cornerOf_step_c r c
  · rw [← hr, ← hc]; exact cornerOf_symm (cornerOf_step_c r c')
  · rw [← hc, ← hr]; exact cornerOf_step_r r c
  · rw [← hc, ← hr]; exact cornerOf_symm (cornerOf_step_r r' c)

private theorem exists_adj_with_corner {m n : Nat} (hm : m ≥ 2) (hn : n ≥ 2)
    (r : Fin m) (c : Fin n) (j : Fin 4)
    (hj : j = nextCorner (cornerOf r.val c.val) ∨ j = prevCorner (cornerOf r.val c.val)) :
    ∃ (r' : Fin m) (c' : Fin n), adj (r, c) (r', c') ∧ cornerOf r'.val c'.val = j := by
  let rFlip : Fin m := if _ : r.val = 0 then ⟨1, by omega⟩ else ⟨r.val - 1, by omega⟩
  let cFlip : Fin n := if _ : c.val = 0 then ⟨1, by omega⟩ else ⟨c.val - 1, by omega⟩
  have hAdjR : adj (r, c) (rFlip, c) := by
    right; refine ⟨rfl, ?_⟩
    by_cases hr : r.val = 0
    · left; have : rFlip.val = 1 := by simp [rFlip, hr]
      dsimp only; omega
    · right; have : rFlip.val = r.val - 1 := by simp [rFlip, hr]
      dsimp only; omega
  have hAdjC : adj (r, c) (r, cFlip) := by
    left; refine ⟨rfl, ?_⟩
    by_cases hc : c.val = 0
    · left; have : cFlip.val = 1 := by simp [cFlip, hc]
      dsimp only; omega
    · right; have : cFlip.val = c.val - 1 := by simp [cFlip, hc]
      dsimp only; omega
  have hrp : rFlip.val % 2 = 1 - r.val % 2 := by
    by_cases hr : r.val = 0
    · have : rFlip.val = 1 := by simp [rFlip, hr]
      rw [this, hr]
    · have : rFlip.val = r.val - 1 := by simp [rFlip, hr]
      rw [this]; omega
  have hcp : cFlip.val % 2 = 1 - c.val % 2 := by
    by_cases hc : c.val = 0
    · have : cFlip.val = 1 := by simp [cFlip, hc]
      rw [this, hc]
    · have : cFlip.val = c.val - 1 := by simp [cFlip, hc]
      rw [this]; omega
  have h1 : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have h2 : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  rcases h1 with hr | hr <;> rcases h2 with hc | hc <;>
    rcases hj with rfl | rfl
  · exact ⟨r, cFlip, hAdjC, by simp only [cornerOf, nextCorner, hr, hcp, hc]; rfl⟩
  · exact ⟨rFlip, c, hAdjR, by simp only [cornerOf, prevCorner, hrp, hr, hc]; rfl⟩
  · exact ⟨rFlip, c, hAdjR, by simp only [cornerOf, nextCorner, hrp, hr, hc]; rfl⟩
  · exact ⟨r, cFlip, hAdjC, by simp only [cornerOf, prevCorner, hr, hcp, hc]; rfl⟩
  · exact ⟨rFlip, c, hAdjR, by simp only [cornerOf, nextCorner, hrp, hr, hc]; rfl⟩
  · exact ⟨r, cFlip, hAdjC, by simp only [cornerOf, prevCorner, hr, hcp, hc]; rfl⟩
  · exact ⟨r, cFlip, hAdjC, by simp only [cornerOf, nextCorner, hr, hcp, hc]; rfl⟩
  · exact ⟨rFlip, c, hAdjR, by simp only [cornerOf, prevCorner, hrp, hr, hc]; rfl⟩

private theorem hasBlinkNeighbor_tileOrbit_iff {k m n s : Nat} [NeZero k]
    (hk : k ≥ 3) (hk4 : k ≠ 4) (hm : m ≥ 2) (hn : n ≥ 2) (r : Fin m) (c : Fin n) :
    hasBlinkNeighbor (tileOrbit k m n s) r c ↔
      elapsed k s (nextCorner (cornerOf r.val c.val)) = 0 ∨
      elapsed k s (prevCorner (cornerOf r.val c.val)) = 0 := by
  let i := cornerOf r.val c.val
  constructor
  · rintro ⟨r', c', hadj, hval⟩
    have hcorner := cornerOf_adj_iff hadj
    unfold tileOrbit tileColor at hval
    have ⟨hj1, hjb⟩ := lag_bounds hk hk4 (cornerOf r'.val c'.val)
    have hle : elapsed k s (cornerOf r'.val c'.val) ≤ k := by
      have := Nat.mod_lt (s + (k + 1) - blinkTime k (cornerOf r'.val c'.val)) (by omega : k + 1 > 0)
      unfold elapsed; omega
    have hz := (phaseColor_eq_blink_iff hk hk4 hj1 hjb hle).mp hval
    rcases hcorner with h | h
    · left; rwa [← h]
    · right; rwa [← h]
  · intro h
    rcases h with hz | hz
    · rcases exists_adj_with_corner hm hn r c (nextCorner i) (Or.inl rfl) with ⟨r', c', hadj, hc'⟩
      refine ⟨r', c', hadj, ?_⟩
      change tileColor k s (cornerOf r'.val c'.val) = blinkColor k
      rw [hc']
      have ⟨hj1, hjb⟩ := lag_bounds hk hk4 (nextCorner i)
      have hle : elapsed k s (nextCorner i) ≤ k := by
        have := Nat.mod_lt (s + (k + 1) - blinkTime k (nextCorner i)) (by omega : k + 1 > 0)
        unfold elapsed; omega
      exact (phaseColor_eq_blink_iff hk hk4 hj1 hjb hle).mpr hz
    · rcases exists_adj_with_corner hm hn r c (prevCorner i) (Or.inr rfl) with ⟨r', c', hadj, hc'⟩
      refine ⟨r', c', hadj, ?_⟩
      change tileColor k s (cornerOf r'.val c'.val) = blinkColor k
      rw [hc']
      have ⟨hj1, hjb⟩ := lag_bounds hk hk4 (prevCorner i)
      have hle : elapsed k s (prevCorner i) ≤ k := by
        have := Nat.mod_lt (s + (k + 1) - blinkTime k (prevCorner i)) (by omega : k + 1 > 0)
        unfold elapsed; omega
      exact (phaseColor_eq_blink_iff hk hk4 hj1 hjb hle).mpr hz

private theorem step_tileOrbit {k m n s : Nat} [NeZero k]
    (hk : k ≥ 3) (hk4 : k ≠ 4) (hm : m ≥ 2) (hn : n ≥ 2) :
    step (tileOrbit k m n s) = tileOrbit k m n (s + 1) := by
  funext r c
  apply Fin.ext
  let i := cornerOf r.val c.val
  let j := lag k i
  let t := elapsed k s i
  have ⟨hj1, hjb⟩ := lag_bounds hk hk4 i
  have ht_le : t ≤ k := by
    have := Nat.mod_lt (s + (k + 1) - blinkTime k i) (by omega : k + 1 > 0)
    show (s + (k + 1) - blinkTime k i) % (k + 1) ≤ k; omega
  have hsucc : elapsed k (s + 1) i = (t + 1) % (k + 1) := elapsed_succ hk hk4 i
  by_cases htj : t = j
  · have hnext : elapsed k s (nextCorner i) = 0 :=
      (elapsed_next_eq_zero_iff hk hk4 i).mpr htj
    have hnb : hasBlinkNeighbor (tileOrbit k m n s) r c :=
      (hasBlinkNeighbor_tileOrbit_iff hk hk4 hm hn r c).mpr (Or.inl hnext)
    have hgt : (tileOrbit k m n s r c).val > blinkColor k := by
      show phaseColor k j t > blinkColor k
      rw [htj]; exact phaseColor_at_lag_gt_blink hk hk4 hj1 hjb
    rw [step_apply_hold _ r c hgt hnb]
    show phaseColor k j t = phaseColor k j (elapsed k (s + 1) i)
    rw [hsucc, htj]
    have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
    rw [Nat.mod_eq_of_lt (by omega)]
    exact phaseColor_hold_step.symm
  · have hnot : ¬ ((tileOrbit k m n s r c).val > blinkColor k ∧
        hasBlinkNeighbor (tileOrbit k m n s) r c) := by
      rintro ⟨hgt, hnb⟩
      have hor := (hasBlinkNeighbor_tileOrbit_iff hk hk4 hm hn r c).mp hnb
      rcases hor with hnext | hprev
      · exact htj ((elapsed_next_eq_zero_iff hk hk4 i).mp hnext)
      · have hlate := elapsed_prev_eq_zero_imp_late hk hk4 i hprev
        exact phaseColor_not_gt_blink_late hk hk4 hj1 hjb hlate ht_le hgt
    rw [step_apply_advance _ r c hnot]
    show (phaseColor k j t + 1) % k = phaseColor k j (elapsed k (s + 1) i)
    rw [hsucc]
    exact phaseColor_advance_step hk hk4 hj1 hjb ht_le htj

private theorem orbit_tileInit {k m n s : Nat} [NeZero k]
    (hk : k ≥ 3) (hk4 : k ≠ 4) (hm : m ≥ 2) (hn : n ≥ 2) :
    orbit (tileInit k m n) s = tileOrbit k m n s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [orbit, ih, step_tileOrbit hk hk4 hm hn]

private theorem tileOrbit_period {k m n : Nat} [NeZero k] (hk : k ≥ 3) (hk4 : k ≠ 4) (s : Nat) :
    tileOrbit k m n (s + (k + 1)) = tileOrbit k m n s := by
  funext r c
  apply Fin.ext
  have hbt := blinkTime_lt hk hk4 (cornerOf r.val c.val)
  show phaseColor k (lag k (cornerOf r.val c.val))
      ((s + (k + 1) + (k + 1) - blinkTime k (cornerOf r.val c.val)) % (k + 1)) =
    phaseColor k (lag k (cornerOf r.val c.val))
      ((s + (k + 1) - blinkTime k (cornerOf r.val c.val)) % (k + 1))
  congr 1
  rw [show s + (k + 1) + (k + 1) - blinkTime k (cornerOf r.val c.val) =
      (s + (k + 1) - blinkTime k (cornerOf r.val c.val)) + (k + 1) by omega,
      Nat.add_mod_right]

/-- **Theorem 1 (Necessary condition).** For every `k ≥ 3` with `k ≠ 4` and
every `m × n` rectangle with `m ≥ 2` and `n ≥ 2` (free boundaries, orthogonal
neighbors), there exists an initial configuration of least period `k + 1` that
never synchronizes. -/
theorem nonSync_period_k_add_one {k m n : Nat} [NeZero k]
    (hk : k ≥ 3) (hk4 : k ≠ 4) (hm : m ≥ 2) (hn : n ≥ 2) :
    ∃ g : Grid m n k, HasLeastPeriod g (k + 1) ∧ ¬ EventuallySynchronizes g := by
  have ⟨hb1, h2b, _, _⟩ := blinkColor_props hk hk4
  refine ⟨tileInit k m n, ?_, ?_⟩
  · refine ⟨by omega, ?_, ?_⟩
    · rw [orbit_tileInit hk hk4 hm hn]
      have hper := tileOrbit_period (k := k) (m := m) (n := n) hk hk4 0
      rw [Nat.zero_add] at hper
      exact hper
    · intro q hq0 hqP heq
      rw [orbit_tileInit hk hk4 hm hn] at heq
      have hcell := congrArg (fun g => (g ⟨0, by omega⟩ ⟨0, by omega⟩).val) heq
      change tileColor k q (cornerOf 0 0) = tileColor k 0 (cornerOf 0 0) at hcell
      have hc0 : cornerOf 0 0 = 0 := rfl
      rw [hc0] at hcell
      unfold tileColor elapsed blinkTime at hcell
      simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self] at hcell
      have h0 : phaseColor k (lag k 0) 0 = blinkColor k := by
        unfold phaseColor; simp only [Nat.not_lt_zero, ite_false, Nat.add_zero, Nat.sub_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h0] at hcell
      have ⟨hj1, hjb⟩ := lag_bounds hk hk4 0
      have hmod : (q + (k + 1)) % (k + 1) = q := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hqP]
      rw [hmod] at hcell
      have hz := (phaseColor_eq_blink_iff hk hk4 hj1 hjb (by omega)).mp hcell
      omega
  · rintro ⟨s, x, hx⟩
    let d := (blinkColor k + k - x.val) % k
    have hsync_d : orbit (tileInit k m n) (s + d) =
        fun _ _ => ⟨blinkColor k, by omega⟩ := by
      rw [orbit_add]
      have hg : orbit (tileInit k m n) s = fun _ _ => x := by
        funext r c; exact hx r c
      rw [hg, orbit_const]
      funext r c
      apply Fin.ext
      show (x.val + d) % k = blinkColor k
      dsimp [d]
      rw [Nat.add_mod_mod]
      have hxlt := x.isLt
      rw [show x.val + (blinkColor k + k - x.val) = blinkColor k + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [orbit_tileInit hk hk4 hm hn] at hsync_d
    have h00 := congrArg (fun g => (g ⟨0, by omega⟩ ⟨0, by omega⟩).val) hsync_d
    have h01 := congrArg (fun g => (g ⟨0, by omega⟩ ⟨1, by omega⟩).val) hsync_d
    change tileColor k (s + d) (cornerOf 0 0) = blinkColor k at h00
    change tileColor k (s + d) (cornerOf 0 1) = blinkColor k at h01
    have hc0 : cornerOf 0 0 = 0 := rfl
    have hc1 : cornerOf 0 1 = 1 := rfl
    rw [hc0] at h00
    rw [hc1] at h01
    have ⟨hj0, hjb0⟩ := lag_bounds hk hk4 0
    have ⟨hj1, hjb1⟩ := lag_bounds hk hk4 1
    have hle0 : elapsed k (s + d) 0 ≤ k := by
      have := Nat.mod_lt (s + d + (k + 1) - blinkTime k 0) (by omega : k + 1 > 0)
      unfold elapsed; omega
    have hle1 : elapsed k (s + d) 1 ≤ k := by
      have := Nat.mod_lt (s + d + (k + 1) - blinkTime k 1) (by omega : k + 1 > 0)
      unfold elapsed; omega
    have hz0 := (phaseColor_eq_blink_iff hk hk4 hj0 hjb0 hle0).mp h00
    have hz1 := (phaseColor_eq_blink_iff hk hk4 hj1 hjb1 hle1).mp h01
    have hs0 := (elapsed_eq_zero_iff hk hk4 0).mp hz0
    have hs1 := (elapsed_eq_zero_iff hk hk4 1).mp hz1
    have hs0' : (s + d) % (k + 1) = 0 := hs0
    have hs1' : (s + d) % (k + 1) = blinkColor k := hs1
    omega

/-! ## Section 3: Exact `3 × 3` analysis for `k = 4` (all `4^9 = 262,144` states) -/

/-- The eight rotations and reflections of `102 / 313 / 323` on `3 × 3`,
listed in lexicographic order of their row-major strings. -/
def worstGrids : List (Grid 3 3 4) :=
  [ gridOfDigits 1 0 2 3 1 3 3 2 3   -- 102313323
  , gridOfDigits 1 3 3 0 1 2 2 3 3   -- 133012233
  , gridOfDigits 2 0 1 3 1 3 3 2 3   -- 201313323
  , gridOfDigits 2 3 3 0 1 2 1 3 3   -- 233012133
  , gridOfDigits 3 2 3 3 1 3 1 0 2   -- 323313102
  , gridOfDigits 3 2 3 3 1 3 2 0 1   -- 323313201
  , gridOfDigits 3 3 1 2 1 0 3 3 2   -- 331210332
  , gridOfDigits 3 3 2 2 1 0 3 3 1 ] -- 332210331

/-- Encode a `3 × 3` 4-color grid as a base-4 integer in `[0, 262144)` in
row-major order (cell `i` occupies bits `2i` and `2i + 1`). -/
def idxOfGrid (g : Grid 3 3 4) : Nat :=
  (g 0 0).val +
  (g 0 1).val * 4 +
  (g 0 2).val * 16 +
  (g 1 0).val * 64 +
  (g 1 1).val * 256 +
  (g 1 2).val * 1024 +
  (g 2 0).val * 4096 +
  (g 2 1).val * 16384 +
  (g 2 2).val * 65536

theorem idxOfGrid_lt (g : Grid 3 3 4) : idxOfGrid g < 262144 := by
  unfold idxOfGrid
  have := (g 0 0).isLt; have := (g 0 1).isLt; have := (g 0 2).isLt
  have := (g 1 0).isLt; have := (g 1 1).isLt; have := (g 1 2).isLt
  have := (g 2 0).isLt; have := (g 2 1).isLt; have := (g 2 2).isLt
  omega

private theorem testBit_idxOfGrid_cell (g : Grid 3 3 4) (r c : Fin 3) :
    (idxOfGrid g).testBit (2 * (3 * r.val + c.val)) = (g r c).val.testBit 0 ∧
    (idxOfGrid g).testBit (2 * (3 * r.val + c.val) + 1) = (g r c).val.testBit 1 := by
  have h0 := (g 0 0).isLt; have h1 := (g 0 1).isLt; have h2 := (g 0 2).isLt
  have h3 := (g 1 0).isLt; have h4 := (g 1 1).isLt; have h5 := (g 1 2).isLt
  have h6 := (g 2 0).isLt; have h7 := (g 2 1).isLt; have h8 := (g 2 2).isLt
  unfold idxOfGrid
  rcases r with ⟨rv, hrv⟩; rcases c with ⟨cv, hcv⟩
  match rv, cv with
  | 0, 0 =>
    change (idxOfGrid g).testBit 0 = (g 0 0).val.testBit 0 ∧ (idxOfGrid g).testBit 1 = (g 0 0).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 0, 1 =>
    change (idxOfGrid g).testBit 2 = (g 0 1).val.testBit 0 ∧ (idxOfGrid g).testBit 3 = (g 0 1).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 0, 2 =>
    change (idxOfGrid g).testBit 4 = (g 0 2).val.testBit 0 ∧ (idxOfGrid g).testBit 5 = (g 0 2).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 1, 0 =>
    change (idxOfGrid g).testBit 6 = (g 1 0).val.testBit 0 ∧ (idxOfGrid g).testBit 7 = (g 1 0).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 1, 1 =>
    change (idxOfGrid g).testBit 8 = (g 1 1).val.testBit 0 ∧ (idxOfGrid g).testBit 9 = (g 1 1).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 1, 2 =>
    change (idxOfGrid g).testBit 10 = (g 1 2).val.testBit 0 ∧ (idxOfGrid g).testBit 11 = (g 1 2).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 2, 0 =>
    change (idxOfGrid g).testBit 12 = (g 2 0).val.testBit 0 ∧ (idxOfGrid g).testBit 13 = (g 2 0).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 2, 1 =>
    change (idxOfGrid g).testBit 14 = (g 2 1).val.testBit 0 ∧ (idxOfGrid g).testBit 15 = (g 2 1).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | 2, 2 =>
    change (idxOfGrid g).testBit 16 = (g 2 2).val.testBit 0 ∧ (idxOfGrid g).testBit 17 = (g 2 2).val.testBit 1
    unfold idxOfGrid; simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.div_one]
    constructor <;> exact decide_eq_decide.mpr (by omega)
  | n + 3, _ | _, n + 3 => omega

/-- Injectivity of `idxOfGrid`. -/
theorem idxOfGrid_injective {g₁ g₂ : Grid 3 3 4} (h : idxOfGrid g₁ = idxOfGrid g₂) : g₁ = g₂ := by
  have h0 := (g₁ 0 0).isLt; have h1 := (g₁ 0 1).isLt; have h2 := (g₁ 0 2).isLt
  have h3 := (g₁ 1 0).isLt; have h4 := (g₁ 1 1).isLt; have h5 := (g₁ 1 2).isLt
  have h6 := (g₁ 2 0).isLt; have h7 := (g₁ 2 1).isLt; have h8 := (g₁ 2 2).isLt
  have k0 := (g₂ 0 0).isLt; have k1 := (g₂ 0 1).isLt; have k2 := (g₂ 0 2).isLt
  have k3 := (g₂ 1 0).isLt; have k4 := (g₂ 1 1).isLt; have k5 := (g₂ 1 2).isLt
  have k6 := (g₂ 2 0).isLt; have k7 := (g₂ 2 1).isLt; have k8 := (g₂ 2 2).isLt
  unfold idxOfGrid at h
  funext r c
  apply Fin.ext
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ => change (g₁ 0 0).val = (g₂ 0 0).val; omega
  | ⟨0, _⟩, ⟨1, _⟩ => change (g₁ 0 1).val = (g₂ 0 1).val; omega
  | ⟨0, _⟩, ⟨2, _⟩ => change (g₁ 0 2).val = (g₂ 0 2).val; omega
  | ⟨1, _⟩, ⟨0, _⟩ => change (g₁ 1 0).val = (g₂ 1 0).val; omega
  | ⟨1, _⟩, ⟨1, _⟩ => change (g₁ 1 1).val = (g₂ 1 1).val; omega
  | ⟨1, _⟩, ⟨2, _⟩ => change (g₁ 1 2).val = (g₂ 1 2).val; omega
  | ⟨2, _⟩, ⟨0, _⟩ => change (g₁ 2 0).val = (g₂ 2 0).val; omega
  | ⟨2, _⟩, ⟨1, _⟩ => change (g₁ 2 1).val = (g₂ 2 1).val; omega
  | ⟨2, _⟩, ⟨2, _⟩ => change (g₁ 2 2).val = (g₂ 2 2).val; omega

/-- The eight base-4 indices of `worstGrids`. -/
def worstCodes : List Nat :=
  [245217, 256317, 245202, 252222, 138747, 77307, 192927, 127407]

theorem worstGrids_codes_eq : worstGrids.map idxOfGrid = worstCodes := by
  rfl

theorem mem_worstGrids_iff_code (g : Grid 3 3 4) :
    g ∈ worstGrids ↔ idxOfGrid g ∈ worstCodes := by
  rw [← worstGrids_codes_eq]
  constructor
  · exact List.mem_map_of_mem
  · intro h
    rcases List.mem_map.mp h with ⟨g', hg', heq⟩
    rwa [← idxOfGrid_injective heq]

theorem mem_worstGrids_iff_dihedral (g : Grid 3 3 4) :
    g ∈ worstGrids ↔ isDihedralOfSeed g := by
  rw [mem_worstGrids_iff_code]
  constructor
  · intro h
    have hcases :
        idxOfGrid g = 245217 ∨ idxOfGrid g = 256317 ∨ idxOfGrid g = 245202 ∨
        idxOfGrid g = 252222 ∨ idxOfGrid g = 138747 ∨ idxOfGrid g = 77307 ∨
        idxOfGrid g = 192927 ∨ idxOfGrid g = 127407 := by
      simpa [worstCodes] using h
    rcases hcases with h | h | h | h | h | h | h | h
    · exact ⟨0, false, idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨3, true,  idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨0, true,  idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨3, false, idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨2, true,  idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨2, false, idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨1, false, idxOfGrid_injective (by rw [h]; rfl)⟩
    · exact ⟨1, true,  idxOfGrid_injective (by rw [h]; rfl)⟩
  · rintro ⟨r, f, rfl⟩
    have hc00 : idxOfGrid (applyDihedral 0 false worstSeed) = 245217 := rfl
    have hc01 : idxOfGrid (applyDihedral 0 true  worstSeed) = 245202 := rfl
    have hc10 : idxOfGrid (applyDihedral 1 false worstSeed) = 192927 := rfl
    have hc11 : idxOfGrid (applyDihedral 1 true  worstSeed) = 127407 := rfl
    have hc20 : idxOfGrid (applyDihedral 2 false worstSeed) = 77307  := rfl
    have hc21 : idxOfGrid (applyDihedral 2 true  worstSeed) = 138747 := rfl
    have hc30 : idxOfGrid (applyDihedral 3 false worstSeed) = 252222 := rfl
    have hc31 : idxOfGrid (applyDihedral 3 true  worstSeed) = 256317 := rfl
    rcases r with ⟨rv, hrv⟩
    match rv, f with
    | 0, false => change idxOfGrid (applyDihedral 0 false worstSeed) ∈ worstCodes; rw [hc00]; simp [worstCodes]
    | 0, true  => change idxOfGrid (applyDihedral 0 true  worstSeed) ∈ worstCodes; rw [hc01]; simp [worstCodes]
    | 1, false => change idxOfGrid (applyDihedral 1 false worstSeed) ∈ worstCodes; rw [hc10]; simp [worstCodes]
    | 1, true  => change idxOfGrid (applyDihedral 1 true  worstSeed) ∈ worstCodes; rw [hc11]; simp [worstCodes]
    | 2, false => change idxOfGrid (applyDihedral 2 false worstSeed) ∈ worstCodes; rw [hc20]; simp [worstCodes]
    | 2, true  => change idxOfGrid (applyDihedral 2 true  worstSeed) ∈ worstCodes; rw [hc21]; simp [worstCodes]
    | 3, false => change idxOfGrid (applyDihedral 3 false worstSeed) ∈ worstCodes; rw [hc30]; simp [worstCodes]
    | 3, true  => change idxOfGrid (applyDihedral 3 true  worstSeed) ∈ worstCodes; rw [hc31]; simp [worstCodes]
    | n + 4, _ => omega

/-! ### Bit-sliced simulation of all `262,144` starting configurations -/

/-- All-ones mask of width `262,144 = 4^9`. -/
def allMask : Nat := (1 <<< 262144) - 1

/-- Bitwise complement truncated to `262,144` bits. -/
def notMask (x : Nat) : Nat := allMask ^^^ x

/-- Repeat a `w`-bit pattern `2^d` times by repeated doubling. -/
def repeatPow2 (pat w : Nat) : Nat → Nat
  | 0 => pat
  | d + 1 =>
    let p := repeatPow2 pat w d
    p ||| (p <<< (w <<< d))

/-- The `262,144`-bit mask whose `idx`-th bit equals `idx.testBit bit`
for every `idx < 262,144`. -/
def bitMask (bit : Nat) : Nat :=
  let period := 1 <<< bit
  let pat := ((1 <<< period) - 1) <<< period
  repeatPow2 pat (1 <<< (bit + 1)) (17 - bit)

private theorem testBit_one_shiftLeft_sub_one {n idx : Nat} :
    ((1 <<< n) - 1).testBit idx = decide (idx < n) := by
  rw [show (1 : Nat) <<< n = 2 ^ n by rw [Nat.shiftLeft_eq, Nat.one_mul],
    Nat.testBit_two_pow_sub_one]

private theorem testBit_allMask {idx : Nat} (h : idx < 262144) :
    allMask.testBit idx = true := by
  unfold allMask
  rw [testBit_one_shiftLeft_sub_one]
  exact decide_eq_true h

private theorem testBit_notMask {x idx : Nat} (h : idx < 262144) :
    (notMask x).testBit idx = !x.testBit idx := by
  unfold notMask
  rw [Nat.testBit_xor, testBit_allMask h]
  cases x.testBit idx <;> rfl

private theorem testBit_eq_false_of_lt_two_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  rw [Nat.div_eq_of_lt hlt]
  decide

private theorem repeatPow2_lt {pat w d : Nat} (hpat : pat < 2 ^ w) :
    repeatPow2 pat w d < 2 ^ (w <<< d) := by
  induction d with
  | zero =>
    simpa [repeatPow2, Nat.shiftLeft_eq] using hpat
  | succ d ih =>
    unfold repeatPow2
    have hw : w <<< (d + 1) = w <<< d + w <<< d := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    have hpow : 2 ^ (w <<< (d + 1)) = 2 ^ (w <<< d) * 2 ^ (w <<< d) := by
      rw [hw, Nat.pow_add]
    have hsh : repeatPow2 pat w d <<< (w <<< d) < 2 ^ (w <<< (d + 1)) := by
      rw [Nat.shiftLeft_eq, hpow]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos (by omega))
    have hp : repeatPow2 pat w d < 2 ^ (w <<< (d + 1)) := by
      rw [hpow]
      exact Nat.lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    exact Nat.or_lt_two_pow hp hsh

private theorem testBit_repeatPow2 {pat w d idx : Nat}
    (hpat : pat < 2 ^ w) (hidx : idx < w <<< d) :
    (repeatPow2 pat w d).testBit idx = pat.testBit (idx % w) := by
  induction d generalizing idx with
  | zero =>
    rw [repeatPow2]
    rw [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one] at hidx
    rw [Nat.mod_eq_of_lt hidx]
  | succ d ih =>
    unfold repeatPow2
    rw [Nat.testBit_or]
    let span := w <<< d
    have hw2 : w <<< (d + 1) = span + span := by
      dsimp [span]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    have hplt : repeatPow2 pat w d < 2 ^ span := repeatPow2_lt hpat
    by_cases hlt : idx < span
    · rw [Nat.testBit_shiftLeft]
      have hge : decide (span ≤ idx) = false := decide_eq_false (by omega)
      rw [hge, Bool.false_and, Bool.or_false]
      exact ih hlt
    · have hfalse : (repeatPow2 pat w d).testBit idx = false :=
        testBit_eq_false_of_lt_two_pow hplt (by omega)
      rw [hfalse, Bool.false_or, Nat.testBit_shiftLeft]
      have hge : decide (span ≤ idx) = true := decide_eq_true (by omega)
      rw [hge, Bool.true_and]
      have hidx' : idx - span < span := by omega
      rw [ih hidx']
      have hmod : (idx - span) % w = idx % w := by
        have hdvd : w ∣ span := by
          dsimp [span]; rw [Nat.shiftLeft_eq]; exact Nat.dvd_mul_right w _
        rcases hdvd with ⟨q, hq⟩
        calc (idx - span) % w
            = ((idx - span) + w * q) % w := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = ((idx - span) + span) % w := by rw [← hq]
          _ = idx % w := congrArg (· % w) (by omega)
      rw [hmod]

private theorem testBit_bitMask {bit idx : Nat} (hbit : bit < 18) (hidx : idx < 262144) :
    (bitMask bit).testBit idx = idx.testBit bit := by
  unfold bitMask
  let p := 1 <<< bit
  have hp_eq : p = 2 ^ bit := by dsimp [p]; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hw_eq : 1 <<< (bit + 1) = 2 * p := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, hp_eq]; omega
  have hpat_lt : ((1 <<< p) - 1) <<< p < 2 ^ (1 <<< (bit + 1)) := by
    rw [hw_eq, show 2 * p = p + p by omega, Nat.pow_add, Nat.shiftLeft_eq]
    have h1 : (1 <<< p) - 1 < 2 ^ p := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have : 0 < 2 ^ p := Nat.pow_pos (by omega)
      omega
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
  have hspan : (1 <<< (bit + 1)) <<< (17 - bit) = 262144 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add,
      show bit + 1 + (17 - bit) = 18 by omega]
  rw [testBit_repeatPow2 hpat_lt (by rw [hspan]; exact hidx)]
  rw [hw_eq]
  let r := idx % (2 * p)
  have hp_pos : 0 < p := by rw [hp_eq]; exact Nat.pow_pos (by omega)
  have hr_lt : r < 2 * p := Nat.mod_lt _ (Nat.mul_pos (by omega) hp_pos)
  rw [Nat.testBit_shiftLeft]
  have hpat_bit : (decide (p ≤ r) && ((1 <<< p) - 1).testBit (r - p)) = decide (p ≤ r) := by
    rw [testBit_one_shiftLeft_sub_one]
    by_cases hpr : p ≤ r
    · simp [hpr, show r - p < p by omega]
    · simp [hpr]
  show (decide (p ≤ r) && ((1 <<< p) - 1).testBit (r - p)) = idx.testBit bit
  rw [hpat_bit, Nat.testBit_eq_decide_div_mod_eq, ← hp_eq]
  have hdiv : idx = (2 * p) * (idx / (2 * p)) + r := (Nat.div_add_mod idx (2 * p)).symm
  have hdivp : idx / p = 2 * (idx / (2 * p)) + r / p := by
    have hmul : (2 * p) * (idx / (2 * p)) = p * (2 * (idx / (2 * p))) := by
      rw [Nat.mul_comm 2 p, Nat.mul_assoc]
    calc idx / p = ((2 * p) * (idx / (2 * p)) + r) / p := congrArg (· / p) hdiv
      _ = (p * (2 * (idx / (2 * p))) + r) / p := by rw [hmul]
      _ = 2 * (idx / (2 * p)) + r / p := Nat.mul_add_div hp_pos _ _
  rw [hdivp, Nat.mul_add_mod]
  refine decide_eq_decide.mpr ?_
  have hr_div_lt : r / p < 2 := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by omega)
  have h1 : 1 ≤ r / p ↔ p ≤ r := by
    constructor
    · intro h; have := (Nat.le_div_iff_mul_le hp_pos).mp h; rwa [Nat.one_mul] at this
    · intro h; exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [Nat.one_mul]; exact h)
  constructor
  · intro hpr
    have hge : 1 ≤ r / p := h1.mpr hpr
    have heq : r / p = 1 := by omega
    rw [heq]
  · intro hmod
    have hr_ne : r / p ≠ 0 := by intro h0; rw [h0] at hmod; cases hmod
    exact h1.mp (Nat.pos_of_ne_zero hr_ne)

/-- Two bit planes (low bit and high bit) for each of the 9 cells of a `3 × 3`
grid, bit-sliced across all `262,144` starting configurations simultaneously. -/
structure Planes where
  lo0 : Nat
  hi0 : Nat
  lo1 : Nat
  hi1 : Nat
  lo2 : Nat
  hi2 : Nat
  lo3 : Nat
  hi3 : Nat
  lo4 : Nat
  hi4 : Nat
  lo5 : Nat
  hi5 : Nat
  lo6 : Nat
  hi6 : Nat
  lo7 : Nat
  hi7 : Nat
  lo8 : Nat
  hi8 : Nat

/-- Initial bit planes encoding every `3 × 3` 4-color grid at bit position
`idxOfGrid g`. -/
def initPlanes : Planes :=
  { lo0 := bitMask 0,  hi0 := bitMask 1
    lo1 := bitMask 2,  hi1 := bitMask 3
    lo2 := bitMask 4,  hi2 := bitMask 5
    lo3 := bitMask 6,  hi3 := bitMask 7
    lo4 := bitMask 8,  hi4 := bitMask 9
    lo5 := bitMask 10, hi5 := bitMask 11
    lo6 := bitMask 12, hi6 := bitMask 13
    lo7 := bitMask 14, hi7 := bitMask 15
    lo8 := bitMask 16, hi8 := bitMask 17 }

/-- One simultaneous bit-sliced step of the `k = 4` firefly cellular automaton
on the `3 × 3` grid with free boundaries.

For each cell with state bits `(lo, hi)`:
- `blink = lo ∧ ¬hi` (true iff state is `1`),
- `hold = hi ∧ (some orthogonal neighbor blinks)` (true iff state is `2` or `3`
  and a neighbor is at `1`),
- `next_lo = (¬lo) ⊕ hold`,
- `next_hi = (hi ⊕ lo) ∨ hold`. -/
def stepPlanes (p : Planes) : Planes :=
  let b0 := p.lo0 &&& notMask p.hi0
  let b1 := p.lo1 &&& notMask p.hi1
  let b2 := p.lo2 &&& notMask p.hi2
  let b3 := p.lo3 &&& notMask p.hi3
  let b4 := p.lo4 &&& notMask p.hi4
  let b5 := p.lo5 &&& notMask p.hi5
  let b6 := p.lo6 &&& notMask p.hi6
  let b7 := p.lo7 &&& notMask p.hi7
  let b8 := p.lo8 &&& notMask p.hi8
  let h0 := p.hi0 &&& (b1 ||| b3)
  let h1 := p.hi1 &&& (b0 ||| b2 ||| b4)
  let h2 := p.hi2 &&& (b1 ||| b5)
  let h3 := p.hi3 &&& (b0 ||| b4 ||| b6)
  let h4 := p.hi4 &&& (b1 ||| b3 ||| b5 ||| b7)
  let h5 := p.hi5 &&& (b2 ||| b4 ||| b8)
  let h6 := p.hi6 &&& (b3 ||| b7)
  let h7 := p.hi7 &&& (b4 ||| b6 ||| b8)
  let h8 := p.hi8 &&& (b5 ||| b7)
  { lo0 := notMask p.lo0 ^^^ h0, hi0 := (p.hi0 ^^^ p.lo0) ||| h0
    lo1 := notMask p.lo1 ^^^ h1, hi1 := (p.hi1 ^^^ p.lo1) ||| h1
    lo2 := notMask p.lo2 ^^^ h2, hi2 := (p.hi2 ^^^ p.lo2) ||| h2
    lo3 := notMask p.lo3 ^^^ h3, hi3 := (p.hi3 ^^^ p.lo3) ||| h3
    lo4 := notMask p.lo4 ^^^ h4, hi4 := (p.hi4 ^^^ p.lo4) ||| h4
    lo5 := notMask p.lo5 ^^^ h5, hi5 := (p.hi5 ^^^ p.lo5) ||| h5
    lo6 := notMask p.lo6 ^^^ h6, hi6 := (p.hi6 ^^^ p.lo6) ||| h6
    lo7 := notMask p.lo7 ^^^ h7, hi7 := (p.hi7 ^^^ p.lo7) ||| h7
    lo8 := notMask p.lo8 ^^^ h8, hi8 := (p.hi8 ^^^ p.lo8) ||| h8 }

/-- Iterate `stepPlanes` for `t` ticks. -/
def iterPlanes : Nat → Planes → Planes
  | 0, p => p
  | t + 1, p => iterPlanes t (stepPlanes p)

/-- Mask of bit positions where all 9 cells agree on both bit planes (i.e. are
synchronized). -/
def eqMask (p : Planes) : Nat :=
  let allLo1 := p.lo0 &&& p.lo1 &&& p.lo2 &&& p.lo3 &&& p.lo4 &&& p.lo5 &&& p.lo6 &&& p.lo7 &&& p.lo8
  let allLo0 := notMask p.lo0 &&& notMask p.lo1 &&& notMask p.lo2 &&& notMask p.lo3 &&&
                notMask p.lo4 &&& notMask p.lo5 &&& notMask p.lo6 &&& notMask p.lo7 &&& notMask p.lo8
  let allHi1 := p.hi0 &&& p.hi1 &&& p.hi2 &&& p.hi3 &&& p.hi4 &&& p.hi5 &&& p.hi6 &&& p.hi7 &&& p.hi8
  let allHi0 := notMask p.hi0 &&& notMask p.hi1 &&& notMask p.hi2 &&& notMask p.hi3 &&&
                notMask p.hi4 &&& notMask p.hi5 &&& notMask p.hi6 &&& notMask p.hi7 &&& notMask p.hi8
  (allLo1 ||| allLo0) &&& (allHi1 ||| allHi0)

/-- Bitmask of initial states NOT synchronized at tick 32. -/
def nonSync32 : Nat := allMask ^^^ eqMask (iterPlanes 32 initPlanes)

/-- Bitmask of initial states NOT synchronized at tick 33. -/
def nonSync33 : Nat := allMask ^^^ eqMask (iterPlanes 33 initPlanes)

/-- Bitmask containing precisely the eight worst-case indices `worstCodes`. -/
def worstMask : Nat :=
  (1 <<< 245217) ||| (1 <<< 256317) ||| (1 <<< 245202) ||| (1 <<< 252222) |||
  (1 <<< 138747) ||| (1 <<< 77307)  ||| (1 <<< 192927) ||| (1 <<< 127407)

private theorem testBit_one_shiftLeft (k idx : Nat) :
    ((1 : Nat) <<< k).testBit idx = decide (idx = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

private theorem testBit_worstMask (idx : Nat) :
    worstMask.testBit idx = decide (idx ∈ worstCodes) := by
  unfold worstMask worstCodes
  simp only [Nat.testBit_or, testBit_one_shiftLeft]
  by_cases h0 : idx = 245217 <;> by_cases h1 : idx = 256317 <;>
    by_cases h2 : idx = 245202 <;> by_cases h3 : idx = 252222 <;>
    by_cases h4 : idx = 138747 <;> by_cases h5 : idx = 77307 <;>
    by_cases h6 : idx = 192927 <;> by_cases h7 : idx = 127407 <;>
    simp_all

private theorem bool_blink_spec (x : Fin 4) :
    (x.val.testBit 0 && !x.val.testBit 1) = (x.val == 1) := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 => simp [Nat.testBit]
  | n + 4 => omega

private theorem bool_step_spec (x : Fin 4) (nb : Bool) :
    let lo := x.val.testBit 0
    let hi := x.val.testBit 1
    let hold := hi && nb
    let res : Fin 4 := if x.val > 1 ∧ nb = true then x else ⟨(x.val + 1) % 4, by omega⟩
    xor (!lo) hold = res.val.testBit 0 ∧
    ((xor hi lo) || hold) = res.val.testBit 1 := by
  rcases x with ⟨v, hv⟩
  match v, nb with
  | 0, false | 0, true | 1, false | 1, true
  | 2, true | 3, false =>
    dsimp only
    simp [Nat.testBit_eq_decide_div_mod_eq]
  | 2, false | 3, true =>
    dsimp only
    simp [Nat.testBit_eq_decide_div_mod_eq]
    exact ⟨rfl, rfl⟩
  | n + 4, _ => omega

/-- Slice `idx` of bit planes `p` agrees with grid `g` at all 9 cells. -/
def PlanesMatch (p : Planes) (idx : Nat) (g : Grid 3 3 4) : Prop :=
  (p.lo0.testBit idx = (g 0 0).val.testBit 0 ∧ p.hi0.testBit idx = (g 0 0).val.testBit 1) ∧
  (p.lo1.testBit idx = (g 0 1).val.testBit 0 ∧ p.hi1.testBit idx = (g 0 1).val.testBit 1) ∧
  (p.lo2.testBit idx = (g 0 2).val.testBit 0 ∧ p.hi2.testBit idx = (g 0 2).val.testBit 1) ∧
  (p.lo3.testBit idx = (g 1 0).val.testBit 0 ∧ p.hi3.testBit idx = (g 1 0).val.testBit 1) ∧
  (p.lo4.testBit idx = (g 1 1).val.testBit 0 ∧ p.hi4.testBit idx = (g 1 1).val.testBit 1) ∧
  (p.lo5.testBit idx = (g 1 2).val.testBit 0 ∧ p.hi5.testBit idx = (g 1 2).val.testBit 1) ∧
  (p.lo6.testBit idx = (g 2 0).val.testBit 0 ∧ p.hi6.testBit idx = (g 2 0).val.testBit 1) ∧
  (p.lo7.testBit idx = (g 2 1).val.testBit 0 ∧ p.hi7.testBit idx = (g 2 1).val.testBit 1) ∧
  (p.lo8.testBit idx = (g 2 2).val.testBit 0 ∧ p.hi8.testBit idx = (g 2 2).val.testBit 1)

private theorem initPlanes_match (g : Grid 3 3 4) :
    PlanesMatch initPlanes (idxOfGrid g) g := by
  have hlt := idxOfGrid_lt g
  unfold PlanesMatch initPlanes
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    rw [testBit_bitMask (by omega) hlt]
  · exact (testBit_idxOfGrid_cell g 0 0).1
  · exact (testBit_idxOfGrid_cell g 0 0).2
  · exact (testBit_idxOfGrid_cell g 0 1).1
  · exact (testBit_idxOfGrid_cell g 0 1).2
  · exact (testBit_idxOfGrid_cell g 0 2).1
  · exact (testBit_idxOfGrid_cell g 0 2).2
  · exact (testBit_idxOfGrid_cell g 1 0).1
  · exact (testBit_idxOfGrid_cell g 1 0).2
  · exact (testBit_idxOfGrid_cell g 1 1).1
  · exact (testBit_idxOfGrid_cell g 1 1).2
  · exact (testBit_idxOfGrid_cell g 1 2).1
  · exact (testBit_idxOfGrid_cell g 1 2).2
  · exact (testBit_idxOfGrid_cell g 2 0).1
  · exact (testBit_idxOfGrid_cell g 2 0).2
  · exact (testBit_idxOfGrid_cell g 2 1).1
  · exact (testBit_idxOfGrid_cell g 2 1).2
  · exact (testBit_idxOfGrid_cell g 2 2).1
  · exact (testBit_idxOfGrid_cell g 2 2).2

private theorem stepPlanes_match {p : Planes} {idx : Nat} {g : Grid 3 3 4}
    (hidx : idx < 262144) (hm : PlanesMatch p idx g) :
    PlanesMatch (stepPlanes p) idx (step g) := by
  rcases hm with ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩, ⟨l3, h3⟩, ⟨l4, h4⟩,
                  ⟨l5, h5⟩, ⟨l6, h6⟩, ⟨l7, h7⟩, ⟨l8, h8⟩⟩
  have hb0 : (p.lo0 &&& notMask p.hi0).testBit idx = ((g 0 0).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l0, h0]; exact bool_blink_spec _
  have hb1 : (p.lo1 &&& notMask p.hi1).testBit idx = ((g 0 1).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l1, h1]; exact bool_blink_spec _
  have hb2 : (p.lo2 &&& notMask p.hi2).testBit idx = ((g 0 2).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l2, h2]; exact bool_blink_spec _
  have hb3 : (p.lo3 &&& notMask p.hi3).testBit idx = ((g 1 0).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l3, h3]; exact bool_blink_spec _
  have hb4 : (p.lo4 &&& notMask p.hi4).testBit idx = ((g 1 1).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l4, h4]; exact bool_blink_spec _
  have hb5 : (p.lo5 &&& notMask p.hi5).testBit idx = ((g 1 2).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l5, h5]; exact bool_blink_spec _
  have hb6 : (p.lo6 &&& notMask p.hi6).testBit idx = ((g 2 0).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l6, h6]; exact bool_blink_spec _
  have hb7 : (p.lo7 &&& notMask p.hi7).testBit idx = ((g 2 1).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l7, h7]; exact bool_blink_spec _
  have hb8 : (p.lo8 &&& notMask p.hi8).testBit idx = ((g 2 2).val == 1) := by
    rw [Nat.testBit_and, testBit_notMask hidx, l8, h8]; exact bool_blink_spec _
  have hb_eq : (4 - 1) / 2 = 1 := rfl
  have hf0 : (0 : Fin 3).val = 0 := rfl
  have hf1 : (1 : Fin 3).val = 1 := rfl
  have hf2 : (2 : Fin 3).val = 2 := rfl
  have hm0 : ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
  have hm1 : ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
  have hm2 : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
  unfold PlanesMatch stepPlanes step hasBlinkNeighborB blinkColor
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l0, h0, hb1, hb3, hb_eq, hf0, Nat.reduceAdd, Nat.reduceSub, hm1,
      show ¬ (0 > 0) by omega, show (1 < 3) by omega, dite_true, dite_false,
      Bool.false_or, Bool.or_false]
    have hnb : ((g 0 1).val == 1 || (g 1 0).val == 1) = ((g 1 0).val == 1 || (g 0 1).val == 1) :=
      Bool.or_comm _ _
    have h := bool_step_spec (g 0 0) ((g 1 0).val == 1 || (g 0 1).val == 1)
    dsimp only at h
    simpa only [hnb] using h
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l1, h1, hb0, hb2, hb4, hb_eq, hf0, hf1, Nat.reduceAdd, Nat.reduceSub, hm0, hm1, hm2,
      show ¬ (0 > 0) by omega, show (1 > 0) by omega, show (1 < 3) by omega, show (2 < 3) by omega,
      dite_true, dite_false, Bool.false_or]
    have hnb : ((g 0 0).val == 1 || (g 0 2).val == 1 || (g 1 1).val == 1) =
        ((g 1 1).val == 1 || (g 0 0).val == 1 || (g 0 2).val == 1) := by
      cases ((g 0 0).val == 1) <;> cases ((g 0 2).val == 1) <;> cases ((g 1 1).val == 1) <;> rfl
    have h := bool_step_spec (g 0 1) ((g 1 1).val == 1 || (g 0 0).val == 1 || (g 0 2).val == 1)
    dsimp only at h
    simpa only [hnb] using h
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l2, h2, hb1, hb5, hb_eq, hf0, hf2, Nat.reduceAdd, Nat.reduceSub, hm1,
      show ¬ (0 > 0) by omega, show (1 < 3) by omega, show (2 > 0) by omega, show ¬ (3 < 3) by omega,
      dite_true, dite_false, Bool.false_or, Bool.or_false]
    have hnb : ((g 0 1).val == 1 || (g 1 2).val == 1) = ((g 1 2).val == 1 || (g 0 1).val == 1) :=
      Bool.or_comm _ _
    have h := bool_step_spec (g 0 2) ((g 1 2).val == 1 || (g 0 1).val == 1)
    dsimp only at h
    simpa only [hnb] using h
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l3, h3, hb0, hb4, hb6, hb_eq, hf0, hf1, Nat.reduceAdd, Nat.reduceSub, hm0, hm1, hm2,
      show (1 > 0) by omega, show (2 < 3) by omega, show ¬ (0 > 0) by omega, show (1 < 3) by omega,
      dite_true, dite_false, Bool.or_false]
    have hnb : ((g 0 0).val == 1 || (g 1 1).val == 1 || (g 2 0).val == 1) =
        ((g 0 0).val == 1 || (g 2 0).val == 1 || (g 1 1).val == 1) := by
      cases ((g 0 0).val == 1) <;> cases ((g 1 1).val == 1) <;> cases ((g 2 0).val == 1) <;> rfl
    have h := bool_step_spec (g 1 0) ((g 0 0).val == 1 || (g 2 0).val == 1 || (g 1 1).val == 1)
    dsimp only at h
    simpa only [hnb] using h
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l4, h4, hb1, hb3, hb5, hb7, hb_eq, hf1, Nat.reduceAdd, Nat.reduceSub, hm0, hm2,
      show (1 > 0) by omega, show (2 < 3) by omega, dite_true]
    have hnb : ((g 0 1).val == 1 || (g 1 0).val == 1 || (g 1 2).val == 1 || (g 2 1).val == 1) =
        ((g 0 1).val == 1 || (g 2 1).val == 1 || (g 1 0).val == 1 || (g 1 2).val == 1) := by
      cases ((g 0 1).val == 1) <;> cases ((g 1 0).val == 1) <;>
        cases ((g 1 2).val == 1) <;> cases ((g 2 1).val == 1) <;> rfl
    have h := bool_step_spec (g 1 1)
      ((g 0 1).val == 1 || (g 2 1).val == 1 || (g 1 0).val == 1 || (g 1 2).val == 1)
    dsimp only at h
    simpa only [hnb] using h
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l5, h5, hb2, hb4, hb8, hb_eq, hf1, hf2, Nat.reduceAdd, Nat.reduceSub, hm0, hm1, hm2,
      show (1 > 0) by omega, show (2 < 3) by omega, show (2 > 0) by omega, show ¬ (3 < 3) by omega,
      dite_true, dite_false, Bool.or_false]
    have hnb : ((g 0 2).val == 1 || (g 1 1).val == 1 || (g 2 2).val == 1) =
        ((g 0 2).val == 1 || (g 2 2).val == 1 || (g 1 1).val == 1) := by
      cases ((g 0 2).val == 1) <;> cases ((g 1 1).val == 1) <;> cases ((g 2 2).val == 1) <;> rfl
    have h := bool_step_spec (g 1 2) ((g 0 2).val == 1 || (g 2 2).val == 1 || (g 1 1).val == 1)
    dsimp only at h
    simpa only [hnb] using h
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l6, h6, hb3, hb7, hb_eq, hf0, hf2, Nat.reduceAdd, Nat.reduceSub, hm1,
      show (2 > 0) by omega, show ¬ (3 < 3) by omega, show ¬ (0 > 0) by omega, show (1 < 3) by omega,
      dite_true, dite_false, Bool.or_false]
    exact bool_step_spec (g 2 0) ((g 1 0).val == 1 || (g 2 1).val == 1)
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l7, h7, hb4, hb6, hb8, hb_eq, hf1, hf2, Nat.reduceAdd, Nat.reduceSub, hm0, hm1, hm2,
      show (2 > 0) by omega, show ¬ (3 < 3) by omega, show (1 > 0) by omega, show (2 < 3) by omega,
      dite_true, dite_false, Bool.or_false]
    exact bool_step_spec (g 2 1) ((g 1 1).val == 1 || (g 2 0).val == 1 || (g 2 2).val == 1)
  · simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, testBit_notMask hidx,
      l8, h8, hb5, hb7, hb_eq, hf2, Nat.reduceAdd, Nat.reduceSub, hm1,
      show (2 > 0) by omega, show ¬ (3 < 3) by omega, dite_true, dite_false, Bool.or_false]
    exact bool_step_spec (g 2 2) ((g 1 2).val == 1 || (g 2 1).val == 1)

private theorem iterPlanes_match {p : Planes} {idx : Nat} {g : Grid 3 3 4}
    (t : Nat) (hidx : idx < 262144) (hm : PlanesMatch p idx g) :
    PlanesMatch (iterPlanes t p) idx (orbit g t) := by
  induction t generalizing p g with
  | zero => exact hm
  | succ t ih =>
    simp only [iterPlanes]
    have hstep := stepPlanes_match hidx hm
    have horb : orbit g (t + 1) = orbit (step g) t := by
      rw [show t + 1 = 1 + t by omega, orbit_add]; rfl
    rw [horb]
    exact ih hstep

private theorem fin4_eq_of_testBits {x y : Fin 4}
    (h0 : x.val.testBit 0 = y.val.testBit 0)
    (h1 : x.val.testBit 1 = y.val.testBit 1) : x = y := by
  apply Fin.ext
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h0 h1
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at h0 h1
  have h0' : (x.val % 2 = 1) ↔ (y.val % 2 = 1) := by
    exact decide_eq_decide.mp h0
  have h1' : (x.val / 2 % 2 = 1) ↔ (y.val / 2 % 2 = 1) := by
    exact decide_eq_decide.mp h1
  omega

private theorem eqMask_testBit_iff {p : Planes} {idx : Nat} {g : Grid 3 3 4}
    (hidx : idx < 262144) (hm : PlanesMatch p idx g) :
    (eqMask p).testBit idx = true ↔ Synchronized g := by
  rcases hm with ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩, ⟨l3, h3⟩, ⟨l4, h4⟩,
                  ⟨l5, h5⟩, ⟨l6, h6⟩, ⟨l7, h7⟩, ⟨l8, h8⟩⟩
  unfold eqMask
  simp only [Nat.testBit_and, Nat.testBit_or, testBit_notMask hidx,
    l0, l1, l2, l3, l4, l5, l6, l7, l8,
    h0, h1, h2, h3, h4, h5, h6, h7, h8,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨g 0 0, fun r c => ?_⟩
    have hL : (g 0 1).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 0 2).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 1 0).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 1 1).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 1 2).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 2 0).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 2 1).val.testBit 0 = (g 0 0).val.testBit 0 ∧
              (g 2 2).val.testBit 0 = (g 0 0).val.testBit 0 := by
      rcases hlo with ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ |
                      ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ <;> simp_all
    have hH : (g 0 1).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 0 2).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 1 0).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 1 1).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 1 2).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 2 0).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 2 1).val.testBit 1 = (g 0 0).val.testBit 1 ∧
              (g 2 2).val.testBit 1 = (g 0 0).val.testBit 1 := by
      rcases hhi with ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ |
                      ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ <;> simp_all
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact fin4_eq_of_testBits hL.1 hH.1
    | ⟨0, _⟩, ⟨2, _⟩ => exact fin4_eq_of_testBits hL.2.1 hH.2.1
    | ⟨1, _⟩, ⟨0, _⟩ => exact fin4_eq_of_testBits hL.2.2.1 hH.2.2.1
    | ⟨1, _⟩, ⟨1, _⟩ => exact fin4_eq_of_testBits hL.2.2.2.1 hH.2.2.2.1
    | ⟨1, _⟩, ⟨2, _⟩ => exact fin4_eq_of_testBits hL.2.2.2.2.1 hH.2.2.2.2.1
    | ⟨2, _⟩, ⟨0, _⟩ => exact fin4_eq_of_testBits hL.2.2.2.2.2.1 hH.2.2.2.2.2.1
    | ⟨2, _⟩, ⟨1, _⟩ => exact fin4_eq_of_testBits hL.2.2.2.2.2.2.1 hH.2.2.2.2.2.2.1
    | ⟨2, _⟩, ⟨2, _⟩ => exact fin4_eq_of_testBits hL.2.2.2.2.2.2.2 hH.2.2.2.2.2.2.2
  · rintro ⟨x, hx⟩
    simp only [hx]
    constructor
    · cases x.val.testBit 0 <;> simp
    · cases x.val.testBit 1 <;> simp

/-- Kernel verification: no initial configuration of the `3 × 3` 4-color
firefly cellular automaton remains unsynchronized at tick `33`. -/
theorem check_nonSync33 : nonSync33 = 0 := by rfl

/-- Kernel verification: the initial configurations of the `3 × 3` 4-color
firefly cellular automaton that are not yet synchronized at tick `32` are
precisely the eight indices in `worstMask`. -/
theorem check_nonSync32 : nonSync32 = worstMask := by rfl

theorem sync33_all (g : Grid 3 3 4) : Synchronized (orbit g 33) := by
  have hlt := idxOfGrid_lt g
  have hm := iterPlanes_match 33 hlt (initPlanes_match g)
  have hzero := congrArg (fun n => n.testBit (idxOfGrid g)) check_nonSync33
  unfold nonSync33 at hzero
  rw [Nat.testBit_xor, testBit_allMask hlt, Nat.zero_testBit] at hzero
  have heq : (eqMask (iterPlanes 33 initPlanes)).testBit (idxOfGrid g) = true := by
    cases h : (eqMask (iterPlanes 33 initPlanes)).testBit (idxOfGrid g)
    · rw [h] at hzero; cases hzero
    · rfl
  exact (eqMask_testBit_iff hlt hm).mp heq

theorem not_sync32_iff_mem_worstGrids (g : Grid 3 3 4) :
    ¬ Synchronized (orbit g 32) ↔ g ∈ worstGrids := by
  have hlt := idxOfGrid_lt g
  have hm := iterPlanes_match 32 hlt (initPlanes_match g)
  have hbit := congrArg (fun n => n.testBit (idxOfGrid g)) check_nonSync32
  unfold nonSync32 at hbit
  rw [Nat.testBit_xor, testBit_allMask hlt, testBit_worstMask] at hbit
  rw [mem_worstGrids_iff_code, ← eqMask_testBit_iff hlt hm]
  cases h : (eqMask (iterPlanes 32 initPlanes)).testBit (idxOfGrid g) <;>
    simp [h] at hbit ⊢ <;> exact hbit

theorem syncTime_33_iff_mem_worstGrids (g : Grid 3 3 4) :
    SyncTime g 33 ↔ g ∈ worstGrids := by
  constructor
  · intro h
    exact (not_sync32_iff_mem_worstGrids g).mp (h.2 32 (by omega))
  · intro hg
    exact syncTime_of_not_sync_prev (by omega) (sync33_all g)
      ((not_sync32_iff_mem_worstGrids g).mpr hg)

/-- **Theorem 2 (`3 × 3`, `k = 4` complete synchronization and exact worst case).**
On the `3 × 3` grid with `k = 4` colors and free boundaries, every one of the
`262,144` initial configurations synchronizes within `33` ticks, and the
configurations taking exact time `33` are precisely the eight rotations and
reflections of `102 / 313 / 323`. -/
theorem sync_3x3_k4 :
    (∀ g : Grid 3 3 4, Synchronized (orbit g 33)) ∧
    (∀ g : Grid 3 3 4, SyncTime g 33 ↔ isDihedralOfSeed g) :=
  ⟨sync33_all, fun g =>
    (syncTime_33_iff_mem_worstGrids g).trans (mem_worstGrids_iff_dihedral g)⟩

theorem sync_3x3_k4_uniform (g : Grid 3 3 4) {t : Nat} (ht : t ≥ 33) :
    Synchronized (orbit g t) :=
  synchronized_orbit_mono (sync33_all g) ht

/-! ## Section 4: Corollary for `3 × 3` grids -/

/-- **Corollary.** For every `k ≥ 3`, every initial configuration on the
`3 × 3` grid with free boundaries eventually synchronizes under the `k`-color
firefly cellular automaton if and only if `k = 4`. -/
theorem all_sync_3x3_iff {k : Nat} [NeZero k] (hk : k ≥ 3) :
    (∀ g : Grid 3 3 k, EventuallySynchronizes g) ↔ k = 4 := by
  constructor
  · intro hall
    by_cases hk4 : k = 4
    · exact hk4
    · rcases nonSync_period_k_add_one (m := 3) (n := 3) hk hk4 (by omega) (by omega) with
        ⟨g, _, hns⟩
      exact absurd (hall g) hns
  · rintro rfl g
    exact ⟨33, sync33_all g⟩

/-! ## The first simultaneous flash -/

/-- At synchronisation all eight slowest starts have the same phase. -/
theorem worst_state (g : Grid 3 3 4) (h : SyncTime g 33) :
    orbit g 33 = fun _ _ => 2 := by
  have hw : worstMask.testBit (idxOfGrid g) = true := by
    rw [testBit_worstMask]
    exact decide_eq_true ((mem_worstGrids_iff_code g).mp
      ((syncTime_33_iff_mem_worstGrids g).mp h))
  have lo : (iterPlanes 33 initPlanes).lo0 &&& worstMask = 0 := by rfl
  have hi : (iterPlanes 33 initPlanes).hi0 &&& worstMask = worstMask := by rfl
  have a := congrArg (fun n : Nat => n.testBit (idxOfGrid g)) lo
  have b := congrArg (fun n : Nat => n.testBit (idxOfGrid g)) hi
  have hm := (iterPlanes_match 33 (idxOfGrid_lt g) (initPlanes_match g)).1
  simp only [Nat.testBit_and, hw, Bool.and_true, Nat.zero_testBit, hm.1, hm.2] at a b
  have h00 : orbit g 33 0 0 = 2 := fin4_eq_of_testBits a b
  obtain ⟨x, hx⟩ := h.1
  funext i j
  exact (hx i j).trans ((hx 0 0).symm.trans h00)

/-- The last grids to synchronise first flash together three ticks later. -/
theorem worst_flash (g : Grid 3 3 4) (h : SyncTime g 33) : FirstFlash g 36 := by
  have ht (d : Nat) (i j : Fin 3) :
      (orbit g (33 + d) i j).val = (2 + d) % 4 := by
    rw [orbit_add, worst_state g h, orbit_const]
    rfl
  constructor
  · exact fun i j => ht 3 i j
  intro s hs hf
  by_cases hlt : s < 33
  · exact h.2 s hlt ⟨1, fun i j => Fin.ext (hf i j)⟩
  have hb : (orbit g s 0 0).val = 1 := hf 0 0
  have hv := ht (s - 33) 0 0
  rw [show 33 + (s - 33) = s by omega, hb] at hv
  omega

/-- Once the clocks agree they flash together within three more ticks. -/
theorem flash_by (g : Grid 3 3 4) {s : Nat} (h : Synchronized (orbit g s)) :
    ∃ t ≤ s + 3, Flash g t := by
  obtain ⟨x, hx⟩ := h
  have heq : orbit g s = fun _ _ => x := by funext r c; exact hx r c
  let d := (5 - x.val) % 4
  refine ⟨s + d, by unfold d; omega, ?_⟩
  intro i j
  rw [orbit_add, heq, orbit_const]
  change (x.val + d) % 4 = 1
  unfold d
  have := x.isLt
  omega

theorem first_flash_36_iff (g : Grid 3 3 4) :
    FirstFlash g 36 ↔ isDihedralOfSeed g := by
  rw [← sync_3x3_k4.2 g]
  refine ⟨fun h => syncTime_of_not_sync_prev (by decide) (sync33_all g) ?_, worst_flash g⟩
  intro h32
  obtain ⟨t, ht, hf⟩ := flash_by g h32
  exact h.2 t (by omega) hf

theorem result : Claim := by
  have hseed : isDihedralOfSeed worstSeed := ⟨0, false, rfl⟩
  exact ⟨fun _ _ _ _ => nonSync_period_k_add_one, fun _ _ => all_sync_3x3_iff,
    fun g => ⟨sync33_all g, sync_3x3_k4.2 g, flash_by g (sync33_all g),
      first_flash_36_iff g, worst_state g⟩,
    (sync_3x3_k4.2 worstSeed).mpr hseed, (first_flash_36_iff worstSeed).mpr hseed⟩

end Firefly

#print axioms Firefly.nonSync_period_k_add_one
#print axioms Firefly.sync_3x3_k4
#print axioms Firefly.all_sync_3x3_iff
#print axioms Firefly.first_flash_36_iff
#print axioms Firefly.result
