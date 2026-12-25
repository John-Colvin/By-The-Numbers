-- STATEMENT ONLY · Release 41
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

/-
Random-cluster bunkbed inequality at q = 2^a + 2^b

For every finite graph — and more generally every finite multi-hypergraph
(hyperedges of any size, repeats allowed) — and every q = 2^a + 2^b with
integers a, b ≥ 0 (q = 2, 3, 4, 5, 6, 8, 9, 10, 12, …; smallest integer
q ≥ 2 not covered: 7), the random-cluster bunkbed inequality
P(s₀ ↔ t₀) ≥ P(s₀ ↔ t₁) holds for all edge and post probabilities.
It holds even conditionally on the set of open posts and the number of
open copies of each edge, with an exact criterion for strict inequality.

---

For a finite multi-hypergraph H = (V, E, inc), where inc(e) ⊆ V may have
any size and distinct e ∈ E may share the same vertex set (graphs are the
case |inc(e)| = 2), its bunkbed has vertex set V × {0, 1}, one vertical
post joining (v, 0) and (v, 1) for each v ∈ V, and two horizontal copies
of each hyperedge e ∈ E (one on each layer). An open copy of e joins all
vertices of inc(e) on its layer. Horizontal copies of e share a common
parameter p_e ∈ [0, 1], which may vary with e; vertical post parameters
p_v ∈ [0, 1] are arbitrary. Write v_i = (v, i) and k(A) for the number of
connected components of configuration A (counting isolated vertices).

In contrast to bond percolation (q = 1), where the bunkbed conjecture fails
for hypergraphs (Hollom 2024) and graphs (Gladkov–Pak–Zimin 2024), we prove
that for every q = 2^a + 2^b (a, b ≥ 0) the unnormalised signed
Fortuin–Kasteleyn sum ∑ q^{k(A)} (1[s₀ ↔ t₀] − 1[s₀ ↔ t₁]) is nonnegative
inside every fixed-data class (P, m) prescribing the open posts P ⊆ V and
the number m(e) ∈ {0, 1, 2} of open copies of each hyperedge e ∈ E. The
file derives the inequality for all product parameters p_e, p_v ∈ [0, 1]
(fixed posts are p_v ∈ {0, 1}) and its specialization to simple graphs. Any
mixture over classes (P, m) follows by nonnegative combination.

Contract every hyperedge with m(e) = 2, delete each contracted vertex that
contains a vertex of P, and join two surviving contracted vertices whenever
some hyperedge with m(e) = 1 meets both. The class sum is strictly positive
exactly when the images of s and t survive and lie in one component of this
reduced graph. For interior parameters p_e, p_v ∈ (0, 1), strictness is
equivalent to base connectivity of s and t.

Prior work:
- A. Ayyer, S. Linusson and M. Ravichandran, The bunkbed problem and the
  random cluster model, Problem 1.4. https://arxiv.org/abs/2509.18788
- N. Gladkov, I. Pak and A. Zimin, The bunkbed conjecture is false, §8.5,
  https://arxiv.org/abs/2410.02545. Footnote 3 of the revised version
  records A. Sokal's prediction of validity for integer q ≥ 2:
  https://www.math.ucla.edu/~pak/papers/BunkBed4.pdf
- L. Hollom, The bunkbed conjecture is not robust to generalisation.
  https://arxiv.org/abs/2406.01790
- O. Häggström, Probability on bunkbed graphs, FPSAC 2003 (q = 2).
- Counterexamples at noninteger q via flow polynomials (unrefereed
  preprints): Anonymous, Flow-polynomial obstructions to the random-cluster
  bunkbed inequality, https://doi.org/10.5281/zenodo.23063182; Anonymous,
  How large must a flow obstruction be near three?,
  https://doi.org/10.5281/zenodo.25349269

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace PottsBunkbed

/-- A bunkbed percolation configuration on vertex set `V` and hyperedge index set `E`:
    vertical post states `V → Bool` and horizontal copy states `E → Bool × Bool`
    (`.1` = layer `false`, `.2` = layer `true`). -/
abbrev Config (V E : Type*) : Type _ :=
  (V → Bool) × (E → Bool × Bool)

/-- Connectivity graph on `V × Bool` induced by a multi-hypergraph `inc : E → Finset V`
    and configuration `A`. Two distinct vertices are adjacent if joined by an open vertical
    post or if they lie in the same layer and share an open horizontal hyperedge. -/
def subGraph {V E : Type*} [Fintype E] (inc : E → Finset V) (A : Config V E) :
    SimpleGraph (V × Bool) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ A.1 x.1 = true) ∨
    (x.2 = y.2 ∧ x.1 ≠ y.1 ∧ ∃ e : E, x.1 ∈ inc e ∧ y.1 ∈ inc e ∧
      (if x.2 then (A.2 e).2 else (A.2 e).1) = true)
  symm := ⟨by
    rintro ⟨u, b₁⟩ ⟨v, b₂⟩ h
    rcases h with ⟨huv, hb, hv⟩ | ⟨hb, hne, e, hu, hv, he⟩
    · left; exact ⟨huv.symm, hb.symm, huv ▸ hv⟩
    · right; exact ⟨hb.symm, hne.symm, e, hv, hu, hb ▸ he⟩⟩
  loopless := ⟨by
    rintro ⟨u, b⟩ h
    rcases h with ⟨_, hb, _⟩ | ⟨_, hne, _⟩
    · exact hb rfl
    · exact hne rfl⟩

/-- Base connectivity graph of the multi-hypergraph `inc : E → Finset V`. -/
def baseGraph {V E : Type*} (inc : E → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, u ∈ inc e ∧ v ∈ inc e
  symm := ⟨by rintro u v ⟨hne, e, hu, hv⟩; exact ⟨hne.symm, e, hv, hu⟩⟩
  loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩

/-- Number of connected components of a finite simple graph, counting isolated vertices. -/
noncomputable def compCount {W : Type*} [Fintype W] (H : SimpleGraph W) : ℕ :=
  haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  Fintype.card H.ConnectedComponent

/-- Number of open copies (`0`, `1`, or `2`) in a horizontal hyperedge state. -/
def copyCount (p : Bool × Bool) : ℕ :=
  (if p.1 then 1 else 0) + (if p.2 then 1 else 0)

/-- Number of open copies as an element of `Fin 3`. -/
def copyCountFin (p : Bool × Bool) : Fin 3 :=
  ⟨copyCount p, by
    rcases p with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [copyCount]⟩

/-- Set of vertices whose vertical post is open in `A`. -/
def openPosts {V E : Type*} [Fintype V] (A : Config V E) : Finset V :=
  Finset.univ.filter fun v => A.1 v = true

/-- Number of open horizontal copies of each hyperedge in `A`. -/
def edgeCopies {V E : Type*} (A : Config V E) : E → Fin 3 :=
  fun e => copyCountFin (A.2 e)

/-- Fixed-data class of configurations with open posts `P` and copy counts `m`. -/
def classConfigs {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (P : Finset V) (m : E → Fin 3) : Finset (Config V E) :=
  Finset.univ.filter fun A => openPosts A = P ∧ edgeCopies A = m

/-- Signed connectivity indicator `1[s₀ ↔ t₀] - 1[s₀ ↔ t₁]` in `subGraph inc A`. -/
noncomputable def signedInd {V E : Type*} [Fintype E]
    (inc : E → Finset V) (A : Config V E) (s t : V) : ℤ :=
  open scoped Classical in
  (if (subGraph inc A).Reachable (s, false) (t, false) then (1 : ℤ) else 0) -
  (if (subGraph inc A).Reachable (s, false) (t, true) then (1 : ℤ) else 0)

/-- Unnormalised integer signed Fortuin–Kasteleyn sum over a fixed-data class `(P, m)`. -/
noncomputable def signedClassSum {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (q : ℕ) : ℤ :=
  ∑ A ∈ classConfigs P m, (q : ℤ) ^ compCount (subGraph inc A) * signedInd inc A s t

/-- Product bond-percolation weight of configuration `A`. -/
def configWeight {V E : Type*} [Fintype V] [Fintype E]
    (pHoriz : E → ℝ) (pVert : V → ℝ) (A : Config V E) : ℝ :=
  (∏ v : V, if A.1 v then pVert v else 1 - pVert v) *
  (∏ e : E,
    (if (A.2 e).1 then pHoriz e else 1 - pHoriz e) *
    (if (A.2 e).2 then pHoriz e else 1 - pHoriz e))

/-- Unnormalised real random-cluster bunkbed numerator
    `∑_A configWeight(A) · q^{k(A)} · (1[s₀ ↔ t₀] - 1[s₀ ↔ t₁])`.
    Dividing by the partition function `Z = ∑_A configWeight(A) · q^{k(A)} ≥ 1`
    (for `q ≥ 1` and parameters in `[0, 1]`) gives `ℙ(s₀ ↔ t₀) - ℙ(s₀ ↔ t₁)`. -/
noncomputable def signedRCSum {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (pHoriz : E → ℝ) (pVert : V → ℝ) (s t : V) (q : ℕ) : ℝ :=
  ∑ A : Config V E,
    configWeight pHoriz pVert A * ((q : ℝ) ^ compCount (subGraph inc A)) *
      (signedInd inc A s t : ℝ)

/-- Subgraph of `V` induced by double (`m e = 2`) hyperedges. -/
def doubleGraph {V E : Type*} (inc : E → Finset V) (m : E → Fin 3) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, m e = 2 ∧ u ∈ inc e ∧ v ∈ inc e
  symm := ⟨by rintro u v ⟨hne, e, hm, hu, hv⟩; exact ⟨hne.symm, e, hm, hv, hu⟩⟩
  loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩

/-- Contracted vertex type obtained by quotienting `V` by `m e = 2` components. -/
abbrev Comp {V E : Type*} (inc : E → Finset V) (m : E → Fin 3) : Type _ :=
  (doubleGraph inc m).ConnectedComponent

/-- Projection of a base vertex to its `m e = 2` component. -/
def compOf {V E : Type*} (inc : E → Finset V) (m : E → Fin 3) (v : V) : Comp inc m :=
  (doubleGraph inc m).connectedComponentMk v

/-- A contracted vertex is marked if it intersects the open-post set `P`. -/
def isMarked {V E : Type*} (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    (C : Comp inc m) : Prop :=
  ∃ v ∈ P, compOf inc m v = C

/-- Reduced graph on `Comp inc m`: retain `m e = 1` hyperedges between distinct unmarked
    components. -/
def reducedGraph {V E : Type*} (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) :
    SimpleGraph (Comp inc m) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ¬isMarked inc P m C₁ ∧ ¬isMarked inc P m C₂ ∧
    ∃ e : E, m e = 1 ∧ (∃ u ∈ inc e, compOf inc m u = C₁) ∧
      (∃ v ∈ inc e, compOf inc m v = C₂)
  symm := ⟨by
    rintro C₁ C₂ ⟨hne, h1, h2, e, hm, hu, hv⟩
    exact ⟨hne.symm, h2, h1, e, hm, hv, hu⟩⟩
  loopless := ⟨by rintro C ⟨hne, _⟩; exact hne rfl⟩

/-- Exact survival-and-connectivity predicate for the images of `s` and `t` in the reduced graph. -/
def survivesAndConnected {V E : Type*} (inc : E → Finset V)
    (P : Finset V) (m : E → Fin 3) (s t : V) : Prop :=
  ¬isMarked inc P m (compOf inc m s) ∧ ¬isMarked inc P m (compOf inc m t) ∧
  (reducedGraph inc P m).Reachable (compOf inc m s) (compOf inc m t)

/-- Incidence map viewing a finite simple graph `G` as a 2-uniform hypergraph. -/
def graphInc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) : Finset V :=
  e.1.toFinset

/-- Class-level nonnegativity and exact strictness for every finite multi-hypergraph at
    `q = 2^a + 2^b`. -/
def ClassClaim : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (a b : ℕ),
    0 ≤ signedClassSum inc P m s t (2 ^ a + 2 ^ b) ∧
    (0 < signedClassSum inc P m s t (2 ^ a + 2 ^ b) ↔ survivesAndConnected inc P m s t)

/-- Full inhomogeneous random-cluster bunkbed inequality and exact interior strictness for
    every finite multi-hypergraph at `q = 2^a + 2^b`. -/
def HypergraphClaim : Prop :=
  (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (pHoriz : E → ℝ) (pVert : V → ℝ),
    (∀ e, 0 ≤ pHoriz e ∧ pHoriz e ≤ 1) →
    (∀ v, 0 ≤ pVert v ∧ pVert v ≤ 1) →
    ∀ (s t : V) (a b : ℕ),
      0 ≤ signedRCSum inc pHoriz pVert s t (2 ^ a + 2 ^ b)) ∧
  (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (pHoriz : E → ℝ) (pVert : V → ℝ),
    (∀ e, 0 < pHoriz e ∧ pHoriz e < 1) →
    (∀ v, 0 < pVert v ∧ pVert v < 1) →
    ∀ (s t : V) (a b : ℕ),
      0 < signedRCSum inc pHoriz pVert s t (2 ^ a + 2 ^ b) ↔ (baseGraph inc).Reachable s t)

/-- Specialization to finite simple graphs at `q = 2^a + 2^b`
    (covering `q = 2, 3, 4, 5, 6, 8, 9, 10, 12, …`). -/
def SimpleGraphClaim : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pHoriz : G.edgeFinset → ℝ) (pVert : V → ℝ),
    (∀ e, 0 ≤ pHoriz e ∧ pHoriz e ≤ 1) →
    (∀ v, 0 ≤ pVert v ∧ pVert v ≤ 1) →
    ∀ (s t : V) (a b : ℕ),
      0 ≤ signedRCSum (graphInc G) pHoriz pVert s t (2 ^ a + 2 ^ b)) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pHoriz : G.edgeFinset → ℝ) (pVert : V → ℝ),
    (∀ e, 0 < pHoriz e ∧ pHoriz e < 1) →
    (∀ v, 0 < pVert v ∧ pVert v < 1) →
    ∀ (s t : V) (a b : ℕ),
      0 < signedRCSum (graphInc G) pHoriz pVert s t (2 ^ a + 2 ^ b) ↔ G.Reachable s t)

end PottsBunkbed
