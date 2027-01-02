-- STATEMENT ONLY · Release 49
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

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
