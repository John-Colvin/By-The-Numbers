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

/-! ## Proofs -/

namespace PottsBunkbed

section ModelWeights

/-- Common bond-percolation weight of every configuration in `classConfigs P m`. -/
private def classWeight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (pHoriz : E → ℝ) (pVert : V → ℝ) (P : Finset V) (m : E → Fin 3) : ℝ :=
  (∏ v : V, if v ∈ P then pVert v else 1 - pVert v) *
  (∏ e : E,
    match m e with
    | 0 => (1 - pHoriz e) * (1 - pHoriz e)
    | 1 => pHoriz e * (1 - pHoriz e)
    | 2 => pHoriz e * pHoriz e)

private lemma configWeight_eq_classWeight {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (pHoriz : E → ℝ) (pVert : V → ℝ)
    (P : Finset V) (m : E → Fin 3) {A : Config V E}
    (hA : A ∈ classConfigs P m) :
    configWeight pHoriz pVert A = classWeight pHoriz pVert P m := by
  simp only [classConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  rcases hA with ⟨hP, hm⟩
  unfold configWeight classWeight
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    have hv : (A.1 v = true) ↔ v ∈ P := by
      rw [← hP]; simp [openPosts]
    by_cases hmem : v ∈ P
    · simp [hmem, hv.mpr hmem]
    · have hfalse : A.1 v = false := by
        cases h : A.1 v
        · rfl
        · exact absurd (hv.mp h) hmem
      simp [hmem, hfalse]
  · apply Finset.prod_congr rfl
    intro e _
    have he : copyCountFin (A.2 e) = m e := congrFun hm e
    rw [← he]
    rcases A.2 e with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [copyCountFin, copyCount, mul_comm]

private lemma classWeight_nonneg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (pHoriz : E → ℝ) (pVert : V → ℝ)
    (hpH : ∀ e, 0 ≤ pHoriz e ∧ pHoriz e ≤ 1)
    (hpV : ∀ v, 0 ≤ pVert v ∧ pVert v ≤ 1)
    (P : Finset V) (m : E → Fin 3) :
    0 ≤ classWeight pHoriz pVert P m := by
  unfold classWeight
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro v _
    split_ifs
    · exact (hpV v).1
    · linarith [(hpV v).2]
  · apply Finset.prod_nonneg
    intro e _
    have h0 : 0 ≤ pHoriz e := (hpH e).1
    have h1 : 0 ≤ 1 - pHoriz e := by linarith [(hpH e).2]
    cases hm : m e with
    | mk val isLt =>
      match val, isLt with
      | 0, _ => exact mul_nonneg h1 h1
      | 1, _ => exact mul_nonneg h0 h1
      | 2, _ => exact mul_nonneg h0 h0

private lemma classWeight_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (pHoriz : E → ℝ) (pVert : V → ℝ)
    (hpH : ∀ e, 0 < pHoriz e ∧ pHoriz e < 1)
    (hpV : ∀ v, 0 < pVert v ∧ pVert v < 1)
    (P : Finset V) (m : E → Fin 3) :
    0 < classWeight pHoriz pVert P m := by
  unfold classWeight
  apply mul_pos
  · apply Finset.prod_pos
    intro v _
    split_ifs
    · exact (hpV v).1
    · linarith [(hpV v).2]
  · apply Finset.prod_pos
    intro e _
    have h0 : 0 < pHoriz e := (hpH e).1
    have h1 : 0 < 1 - pHoriz e := by linarith [(hpH e).2]
    cases hm : m e with
    | mk val isLt =>
      match val, isLt with
      | 0, _ => exact mul_pos h1 h1
      | 1, _ => exact mul_pos h0 h1
      | 2, _ => exact mul_pos h0 h0

private lemma signedRCSum_eq_sum_classes {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (pHoriz : E → ℝ) (pVert : V → ℝ) (s t : V) (q : ℕ) :
    signedRCSum inc pHoriz pVert s t q =
      ∑ P : Finset V, ∑ m : E → Fin 3,
        classWeight pHoriz pVert P m * (signedClassSum inc P m s t q : ℝ) := by
  unfold signedRCSum
  let key : Config V E → Finset V × (E → Fin 3) := fun A => (openPosts A, edgeCopies A)
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Finset V × (E → Fin 3)))) (g := key)
    (f := fun A => configWeight pHoriz pVert A * ((q : ℝ) ^ compCount (subGraph inc A)) *
      (signedInd inc A s t : ℝ))
    (fun _ _ => Finset.mem_univ _)
  rw [← hpart]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro m _
  have hfilt : (Finset.univ.filter fun A : Config V E => key A = (P, m)) = classConfigs P m := by
    ext A; simp [key, classConfigs, Prod.ext_iff]
  rw [hfilt, signedClassSum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  rw [configWeight_eq_classWeight pHoriz pVert P m hA]
  ring

end ModelWeights

section BinaryCharacters

/-- Binary vector space `𝔽₂^r` represented as `Fin r → Bool`. -/
private abbrev Vec (r : ℕ) : Type := Fin r → Bool

private def vecZero (r : ℕ) : Vec r := fun _ => false

private def vecXor {r : ℕ} (x y : Vec r) : Vec r := fun i => xor (x i) (y i)

@[simp]
private lemma vecXor_self {r : ℕ} (x : Vec r) : vecXor x x = vecZero r := by
  funext i; simp [vecXor, vecZero]

@[simp]
private lemma vecXor_zero_left {r : ℕ} (x : Vec r) : vecXor (vecZero r) x = x := by
  funext i; simp [vecXor, vecZero]

@[simp]
private lemma vecXor_zero_right {r : ℕ} (x : Vec r) : vecXor x (vecZero r) = x := by
  funext i; simp [vecXor, vecZero]

private lemma vecXor_comm {r : ℕ} (x y : Vec r) : vecXor x y = vecXor y x := by
  funext i; dsimp only [vecXor]; cases x i <;> cases y i <;> rfl

private lemma vecXor_assoc {r : ℕ} (x y z : Vec r) :
    vecXor (vecXor x y) z = vecXor x (vecXor y z) := by
  funext i; dsimp only [vecXor]; cases x i <;> cases y i <;> cases z i <;> rfl

@[simp]
private lemma vecXor_cancel_left {r : ℕ} (x y : Vec r) : vecXor x (vecXor x y) = y := by
  funext i; dsimp only [vecXor]; cases x i <;> cases y i <;> rfl

@[simp]
private lemma vecXor_eq_zero_iff {r : ℕ} (x y : Vec r) : vecXor x y = vecZero r ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp [vecXor, vecZero, hx, hy] at hi ⊢
  · rintro rfl; exact vecXor_self x

private local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
private local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Fold XOR of a family of binary vectors over a finite set. -/
private def finsetXor {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → Vec r) : Vec r :=
  fun i => s.fold xor false (fun j => f j i)

@[simp]
private lemma finsetXor_empty {ι : Type*} {r : ℕ} (f : ι → Vec r) :
    finsetXor (∅ : Finset ι) f = vecZero r := by
  funext i; simp [finsetXor, vecZero]

private lemma finsetXor_insert {ι : Type*} [DecidableEq ι] {r : ℕ}
    {a : ι} {s : Finset ι} (ha : a ∉ s) (f : ι → Vec r) :
    finsetXor (insert a s) f = vecXor (f a) (finsetXor s f) := by
  funext i
  simp [finsetXor, vecXor, Finset.fold_insert ha]

private lemma finsetXor_zero {ι : Type*} {r : ℕ} (s : Finset ι) :
    finsetXor s (fun _ => vecZero r) = vecZero r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact finsetXor_empty _
  | insert a s ha ih => rw [finsetXor_insert ha, ih, vecXor_zero_left]

/-- Binary character `χ z x = (-1)^{z · x}` on `Vec r`. -/
private def chi {r : ℕ} (z x : Vec r) : ℤ :=
  ∏ i : Fin r, if z i && x i then (-1 : ℤ) else 1

@[simp]
private lemma chi_zero_left {r : ℕ} (x : Vec r) : chi (vecZero r) x = 1 := by
  simp [chi, vecZero]

@[simp]
private lemma chi_zero_right {r : ℕ} (z : Vec r) : chi z (vecZero r) = 1 := by
  simp [chi, vecZero]

private lemma chi_symm {r : ℕ} (z x : Vec r) : chi z x = chi x z := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> cases x i <;> rfl

private lemma chi_mul_index {r : ℕ} (z₁ z₂ x : Vec r) :
    chi z₁ x * chi z₂ x = chi (vecXor z₁ z₂) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [vecXor]
  have haux : ∀ a b c : Bool,
      (if a && c then (-1 : ℤ) else 1) * (if b && c then (-1 : ℤ) else 1) =
        if (xor a b) && c then (-1 : ℤ) else 1 := by decide
  exact haux (z₁ i) (z₂ i) (x i)

private lemma chi_xor_arg {r : ℕ} (z x y : Vec r) :
    chi z (vecXor x y) = chi z x * chi z y := by
  rw [chi_symm, ← chi_mul_index, chi_symm x z, chi_symm y z]

private lemma chi_finsetXor {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → Vec r) (x : Vec r) :
    chi (finsetXor s f) x = ∏ j ∈ s, chi (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finsetXor_insert ha, ← chi_mul_index, Finset.prod_insert ha, ih]

@[simp]
private lemma chi_self_mul {r : ℕ} (z x : Vec r) : chi z x * chi z x = 1 := by
  rw [chi_mul_index, vecXor_self, chi_zero_left]

private lemma chi_eq_one_or_neg_one {r : ℕ} (z x : Vec r) : chi z x = 1 ∨ chi z x = -1 := by
  have h : chi z x * chi z x = 1 := chi_self_mul z x
  have h2 : (chi z x - 1) * (chi z x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h1 | h1
  · left; linarith
  · right; linarith

private lemma sum_chi_eq {r : ℕ} (z : Vec r) :
    ∑ x : Vec r, chi z x = if z = vecZero r then (2 : ℤ) ^ r else 0 := by
  by_cases hz : z = vecZero r
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have hex : ∃ i : Fin r, z i = true := by
      by_contra hall
      push Not at hall
      apply hz
      funext i
      cases hzi : z i
      · rfl
      · exact absurd hzi (hall i)
    obtain ⟨i, hi⟩ := hex
    let g : Vec r → Vec r := fun x => Function.update x i (!x i)
    refine Finset.sum_involution (fun x _ => g x) ?_ ?_ ?_ ?_
    · intro x _
      have hchi : chi z (g x) = -chi z x := by
        unfold chi
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ
              (fun j => if z j && x j then (-1 : ℤ) else 1) (Finset.mem_univ i)]
        have hrest :
            ∏ j ∈ Finset.univ.erase i, (if z j && g x j then (-1 : ℤ) else 1) =
            ∏ j ∈ Finset.univ.erase i, (if z j && x j then (-1 : ℤ) else 1) := by
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [g, Function.update_of_ne hji]
        rw [hrest]
        have hflip :
            (if z i && g x i then (-1 : ℤ) else 1) = -(if z i && x i then (-1 : ℤ) else 1) := by
          simp only [g, Function.update_self, hi, Bool.true_and]
          cases x i <;> decide
        rw [hflip, neg_mul]
      rw [hchi, add_neg_cancel]
    · intro x _ _ hgx
      have hxi := congrFun hgx i
      simp only [g, Function.update_self] at hxi
      cases h : x i <;> simp [h] at hxi
    · intro x _; exact Finset.mem_univ _
    · intro x _
      funext j
      by_cases hji : j = i
      · subst hji; simp [g]
      · simp [g, Function.update_of_ne hji]

private lemma chi_orthogonality {r : ℕ} (x y : Vec r) :
    ∑ z : Vec r, chi z x * chi z y = if x = y then (2 : ℤ) ^ r else 0 := by
  have h : (∑ z : Vec r, chi z x * chi z y) = ∑ z : Vec r, chi (vecXor x y) z := by
    apply Finset.sum_congr rfl
    intro z _
    rw [chi_symm z x, chi_symm z y, chi_mul_index]
  rw [h, sum_chi_eq]
  simp [vecXor_eq_zero_iff]

private def walshCoeff {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (f : (∀ v : V, Vec (r v)) → ℤ) (z : ∀ v : V, Vec (r v)) : ℤ :=
  ∑ x : (∀ v : V, Vec (r v)), f x * ∏ v : V, chi (z v) (x v)

private def WalshNonneg {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (f : (∀ v : V, Vec (r v)) → ℤ) : Prop :=
  ∀ z : (∀ v : V, Vec (r v)), 0 ≤ walshCoeff f z

private lemma prod_chi_orthogonality {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (x y : ∀ v : V, Vec (r v)) :
    ∑ z : (∀ v : V, Vec (r v)),
      (∏ v : V, chi (z v) (x v)) * (∏ v : V, chi (z v) (y v)) =
    if x = y then (2 : ℤ) ^ (∑ v : V, r v) else 0 := by
  have h1 :
      (∑ z : (∀ v : V, Vec (r v)),
        (∏ v : V, chi (z v) (x v)) * (∏ v : V, chi (z v) (y v))) =
      ∏ v : V, ∑ zv : Vec (r v), chi zv (x v) * chi zv (y v) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.prod_mul_distrib]
  rw [h1]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have : ∏ v : V, (∑ zv : Vec (r v), chi zv (x v) * chi zv (x v)) =
        ∏ v : V, (2 : ℤ) ^ (r v) := by
      apply Finset.prod_congr rfl
      intro v _
      simp
    rw [this, Finset.prod_pow_eq_pow_sum]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ v : V, x v ≠ y v := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨v₀, hv₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ v₀)
    simp [chi_orthogonality, hv₀]

private lemma sum_prod_chi_eq {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (z : ∀ v : V, Vec (r v)) :
    ∑ x : (∀ v : V, Vec (r v)), ∏ v : V, chi (z v) (x v) =
    if z = (fun v => vecZero (r v)) then (2 : ℤ) ^ (∑ v : V, r v) else 0 := by
  have h1 :
      (∑ x : (∀ v : V, Vec (r v)), ∏ v : V, chi (z v) (x v)) =
      ∏ v : V, ∑ xv : Vec (r v), chi (z v) xv := (Fintype.prod_sum _).symm
  rw [h1]
  by_cases hz : z = (fun v => vecZero (r v))
  · subst hz; simp [Finset.prod_pow_eq_pow_sum]
  · simp only [hz, ↓reduceIte]
    have hex : ∃ v : V, z v ≠ vecZero (r v) := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    obtain ⟨v₀, hv₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ v₀)
    simp [sum_chi_eq, hv₀]

private lemma walsh_inversion {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (f : (∀ v : V, Vec (r v)) → ℤ) (x : ∀ v : V, Vec (r v)) :
    (2 : ℤ) ^ (∑ v : V, r v) * f x =
      ∑ z : (∀ v : V, Vec (r v)), walshCoeff f z * ∏ v : V, chi (z v) (x v) := by
  have hswap :
      (∑ z : (∀ v : V, Vec (r v)), walshCoeff f z * ∏ v : V, chi (z v) (x v)) =
      ∑ y : (∀ v : V, Vec (r v)), f y *
        ∑ z : (∀ v : V, Vec (r v)),
          (∏ v : V, chi (z v) (y v)) * (∏ v : V, chi (z v) (x v)) := by
    simp only [walshCoeff, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum]
  rw [hswap]
  simp only [prod_chi_orthogonality, mul_ite, mul_zero, mul_comm]
  simp

private lemma walshNonneg_const {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    {c : ℤ} (hc : 0 ≤ c) :
    WalshNonneg (fun (_ : ∀ v : V, Vec (r v)) => c) := by
  intro z
  unfold walshCoeff
  rw [← Finset.mul_sum, sum_prod_chi_eq]
  split_ifs
  · exact mul_nonneg hc (pow_nonneg (by norm_num) _)
  · simp

private lemma walshNonneg_add {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    {f g : (∀ v : V, Vec (r v)) → ℤ}
    (hf : WalshNonneg f) (hg : WalshNonneg g) :
    WalshNonneg (fun x => f x + g x) := by
  intro z
  have h : walshCoeff (fun x => f x + g x) z = walshCoeff f z + walshCoeff g z := by
    unfold walshCoeff
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h]; exact add_nonneg (hf z) (hg z)

private lemma walshNonneg_sum {V ι : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (s : Finset ι) (f : ι → (∀ v : V, Vec (r v)) → ℤ)
    (hf : ∀ i ∈ s, WalshNonneg (f i)) :
    WalshNonneg (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using walshNonneg_const (V := V) (r := r) (le_refl (0 : ℤ))
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact walshNonneg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma walshNonneg_smul {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    {c : ℤ} (hc : 0 ≤ c) {f : (∀ v : V, Vec (r v)) → ℤ} (hf : WalshNonneg f) :
    WalshNonneg (fun x => c * f x) := by
  intro z
  have h : walshCoeff (fun x => c * f x) z = c * walshCoeff f z := by
    unfold walshCoeff; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [h]; exact mul_nonneg hc (hf z)

private lemma walshNonneg_mul {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    {f g : (∀ v : V, Vec (r v)) → ℤ}
    (hf : WalshNonneg f) (hg : WalshNonneg g) :
    WalshNonneg (fun x => f x * g x) := by
  intro w
  set R : ℕ := ∑ v : V, r v
  have hpos : (0 : ℤ) < (2 : ℤ) ^ R * (2 : ℤ) ^ R := by positivity
  suffices h : 0 ≤ ((2 : ℤ) ^ R * (2 : ℤ) ^ R) * walshCoeff (fun x => f x * g x) w by
    exact nonneg_of_mul_nonneg_right h hpos
  have hexpand :
      ((2 : ℤ) ^ R * (2 : ℤ) ^ R) * walshCoeff (fun x => f x * g x) w =
      ∑ z₁ : (∀ v : V, Vec (r v)), ∑ z₂ : (∀ v : V, Vec (r v)),
        walshCoeff f z₁ * walshCoeff g z₂ *
          ∑ x : (∀ v : V, Vec (r v)),
            ∏ v : V, chi (vecXor (vecXor (z₁ v) (z₂ v)) (w v)) (x v) := by
    conv_lhs => unfold walshCoeff
    rw [Finset.mul_sum]
    have hstep :
        ∀ x : (∀ v : V, Vec (r v)),
          ((2 : ℤ) ^ R * (2 : ℤ) ^ R) * (f x * g x * ∏ v : V, chi (w v) (x v)) =
          ∑ z₁ : (∀ v : V, Vec (r v)), ∑ z₂ : (∀ v : V, Vec (r v)),
            walshCoeff f z₁ * walshCoeff g z₂ *
              ∏ v : V, chi (vecXor (vecXor (z₁ v) (z₂ v)) (w v)) (x v) := by
      intro x
      have hfg : ((2 : ℤ) ^ R * (2 : ℤ) ^ R) * (f x * g x * ∏ v : V, chi (w v) (x v)) =
          ((2 : ℤ) ^ R * f x) * ((2 : ℤ) ^ R * g x) * ∏ v : V, chi (w v) (x v) := by ring
      rw [hfg, walsh_inversion f x, walsh_inversion g x]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z₁ _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z₂ _
      have hchi :
          (∏ v : V, chi (z₁ v) (x v)) * (∏ v : V, chi (z₂ v) (x v)) *
            (∏ v : V, chi (w v) (x v)) =
          ∏ v : V, chi (vecXor (vecXor (z₁ v) (z₂ v)) (w v)) (x v) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro v _
        rw [chi_mul_index, chi_mul_index]
      rw [← hchi]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z₂ _
    rw [← Finset.mul_sum]
  rw [hexpand]
  apply Finset.sum_nonneg; intro z₁ _
  apply Finset.sum_nonneg; intro z₂ _
  apply mul_nonneg (mul_nonneg (hf z₁) (hg z₂))
  rw [sum_prod_chi_eq]
  split_ifs
  · exact pow_nonneg (by norm_num) _
  · rfl

private lemma walshNonneg_prod {V ι : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (s : Finset ι) (f : ι → (∀ v : V, Vec (r v)) → ℤ)
    (hf : ∀ i ∈ s, WalshNonneg (f i)) :
    WalshNonneg (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using walshNonneg_const (V := V) (r := r) (by norm_num : (0 : ℤ) ≤ 1)
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) =
        (fun x => f a x * ∏ i ∈ s, f i x) := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact walshNonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma walshNonneg_single_char {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    (u : V) (α : Vec (r u)) :
    WalshNonneg (fun x : (∀ v : V, Vec (r v)) => chi α (x u)) := by
  intro z
  unfold walshCoeff
  let α' : ∀ v : V, Vec (r v) := fun v =>
    if h : v = u then h ▸ α else vecZero (r v)
  have hterm :
      ∀ x : (∀ v : V, Vec (r v)),
        chi α (x u) * ∏ v : V, chi (z v) (x v) =
        ∏ v : V, chi (vecXor (α' v) (z v)) (x v) := by
    intro x
    have halpha : chi α (x u) = ∏ v : V, chi (α' v) (x v) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun v => chi (α' v) (x v)) (Finset.mem_univ u)]
      have hrest : ∏ v ∈ Finset.univ.erase u, chi (α' v) (x v) = 1 := by
        apply Finset.prod_eq_one; intro v hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        simp [α', hvu]
      rw [hrest, mul_one]; simp [α']
    rw [halpha, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro v _
    exact chi_mul_index (α' v) (z v) (x v)
  simp_rw [hterm]
  rw [sum_prod_chi_eq]
  split_ifs
  · exact pow_nonneg (by norm_num) _
  · rfl

private lemma walshNonneg_sum_nonneg {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}
    {f : (∀ v : V, Vec (r v)) → ℤ} (hf : WalshNonneg f) :
    0 ≤ ∑ x : (∀ v : V, Vec (r v)), f x := by
  have h := hf (fun v => vecZero (r v))
  simpa [walshCoeff] using h

end BinaryCharacters

section ColourIdentity

private def indEq {α : Type*} [DecidableEq α] (a b : α) : ℤ :=
  if a = b then 1 else 0

private lemma indEq_comm {α : Type*} [DecidableEq α] (a b : α) : indEq a b = indEq b a := by
  unfold indEq
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h; simp [h, h']

private def constOn {V α : Type*} [DecidableEq α] (S : Finset V) (f : V → α) : ℤ :=
  if ∀ u ∈ S, ∀ v ∈ S, f u = f v then 1 else 0

private def edgeE {Q : Type*} [DecidableEq Q] (c d : Q × Q) : ℤ :=
  indEq c.1 d.1 + indEq c.2 d.2

private def edgeB {Q : Type*} [DecidableEq Q] (c d : Q × Q) : ℤ :=
  indEq c d

private def edgeL {Q : Type*} [DecidableEq Q] (c d : Q × Q) : ℤ :=
  edgeE c d - indEq c.1 d.2 - indEq c.2 d.1

private def hyperE {V Q : Type*} [DecidableEq Q] (S : Finset V) (c : V → Q × Q) : ℤ :=
  constOn S (fun v => (c v).1) + constOn S (fun v => (c v).2)

private def hyperB {V Q : Type*} [DecidableEq Q] (S : Finset V) (c : V → Q × Q) : ℤ :=
  constOn S c

private def hyperK {V Q : Type*} [DecidableEq Q] (m : Fin 3) (S : Finset V) (c : V → Q × Q) : ℤ :=
  match m with
  | 0 => 1
  | 1 => hyperE S c
  | 2 => hyperB S c

private def postInd {Q : Type*} [DecidableEq Q] (c : Q × Q) : ℤ :=
  indEq c.1 c.2

private lemma edgeL_comm {Q : Type*} [DecidableEq Q] (c d : Q × Q) : edgeL c d = edgeL d c := by
  unfold edgeL edgeE
  rw [indEq_comm c.1 d.1, indEq_comm c.2 d.2, indEq_comm c.1 d.2, indEq_comm c.2 d.1]
  ring

private lemma edgeL_zero_left {Q : Type*} [DecidableEq Q] (c d : Q × Q) (hc : c.1 = c.2) :
    edgeL c d = 0 := by
  unfold edgeL edgeE; rw [hc]; ring

private lemma edgeL_zero_right {Q : Type*} [DecidableEq Q] (c d : Q × Q) (hd : d.1 = d.2) :
    edgeL c d = 0 := by
  rw [edgeL_comm, edgeL_zero_left d c hd]

private lemma edgeL_swap_left {Q : Type*} [DecidableEq Q] (c d : Q × Q) :
    edgeL (c.2, c.1) d = -edgeL c d := by
  unfold edgeL edgeE; ring

private lemma constOn_pair_eq_mul {V Q : Type*} [DecidableEq Q]
    (S : Finset V) (c : V → Q × Q) :
    constOn S (fun v => (c v).1) * constOn S (fun v => (c v).2) = constOn S c := by
  unfold constOn
  by_cases h1 : ∀ u ∈ S, ∀ v ∈ S, (c u).1 = (c v).1 <;>
    by_cases h2 : ∀ u ∈ S, ∀ v ∈ S, (c u).2 = (c v).2
  · have h : ∀ u ∈ S, ∀ v ∈ S, c u = c v :=
      fun u hu v hv => Prod.ext (h1 u hu v hv) (h2 u hu v hv)
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h, mul_one]
  · have h : ¬∀ u ∈ S, ∀ v ∈ S, c u = c v :=
      fun hc => h2 fun u hu v hv => congrArg Prod.snd (hc u hu v hv)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h, mul_zero]
  · have h : ¬∀ u ∈ S, ∀ v ∈ S, c u = c v :=
      fun hc => h1 fun u hu v hv => congrArg Prod.fst (hc u hu v hv)
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h, zero_mul]
  · have h : ¬∀ u ∈ S, ∀ v ∈ S, c u = c v :=
      fun hc => h1 fun u hu v hv => congrArg Prod.fst (hc u hu v hv)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h, zero_mul]

private lemma hyperE_swap_all {V Q : Type*} [DecidableEq Q]
    (S : Finset V) (c : V → Q × Q) :
    hyperE S (fun v => ((c v).2, (c v).1)) = hyperE S c := by
  unfold hyperE; ring

private lemma hyperB_swap_all {V Q : Type*} [DecidableEq Q]
    (S : Finset V) (c : V → Q × Q) :
    hyperB S (fun v => ((c v).2, (c v).1)) = hyperB S c := by
  unfold hyperB
  rw [← constOn_pair_eq_mul, ← constOn_pair_eq_mul]
  dsimp only
  ring

private def colourIntegrand {V E Q : Type*} [Fintype V] [Fintype E] [DecidableEq Q]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (c : V → Q × Q) : ℤ :=
  edgeL (c s) (c t) * (∏ v ∈ P, postInd (c v)) *
    (∏ e : E, hyperK (m e) (inc e) c)

private def colourSum {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V)
    (Q : Type*) [Fintype Q] [DecidableEq Q] : ℤ :=
  ∑ c : V → Q × Q, colourIntegrand inc P m s t c

private noncomputable def properInd {W : Type*} (H : SimpleGraph W)
    {Q : Type*} [DecidableEq Q] (c : W → Q) : ℤ :=
  open scoped Classical in
  if ∀ x y : W, H.Adj x y → c x = c y then 1 else 0

private lemma walk_const_of_adj_const {W Q : Type*} {H : SimpleGraph W} {c : W → Q}
    (hc : ∀ x y : W, H.Adj x y → c x = c y) {x y : W} (w : H.Walk x y) :
    c x = c y := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hc _ _ hadj).trans ih

private def properColourEquiv {W Q : Type*} (H : SimpleGraph W) :
    {c : W → Q // ∀ x y : W, H.Adj x y → c x = c y} ≃ (H.ConnectedComponent → Q) where
  toFun c := SimpleGraph.ConnectedComponent.lift c.1
    (fun _ _ h _ => walk_const_of_adj_const c.2 h)
  invFun f := ⟨fun w => f (H.connectedComponentMk w),
    fun _ _ h => congrArg f (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
  left_inv c := by apply Subtype.ext; funext w; rfl
  right_inv f := by funext C; refine C.ind fun _ => rfl

private theorem sum_proper_colourings {W Q : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [Fintype Q] [DecidableEq Q] :
    ∑ c : W → Q, properInd H c = (Fintype.card Q : ℤ) ^ compCount H := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsum : (∑ c : W → Q, properInd H c) =
      ((Finset.univ.filter fun c : W → Q => ∀ x y, H.Adj x y → c x = c y).card : ℤ) := by
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro c _
    simp only [properInd]; split_ifs <;> rfl
  rw [hsum, compCount]
  have hcard :
      (Finset.univ.filter fun c : W → Q => ∀ x y, H.Adj x y → c x = c y).card =
      Fintype.card {c : W → Q // ∀ x y, H.Adj x y → c x = c y} :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr (properColourEquiv H), Fintype.card_fun]
  push_cast
  congr 2

private lemma card_fun_eq_at_mul {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] [DecidableEq Q] {a b : α} (hab : a ≠ b) :
    Fintype.card Q * Fintype.card {f : α → Q // f a = f b} = Fintype.card Q ^ Fintype.card α := by
  let e : {f : α → Q // f a = f b} ≃ ({x : α // x ≠ b} → Q) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x => if hx : x = b then g ⟨a, hab⟩ else g ⟨x, hx⟩, by simp [hab]⟩
      left_inv := fun f => by
        apply Subtype.ext; funext x
        by_cases hx : x = b
        · subst hx; simp [f.2]
        · simp [hx]
      right_inv := fun g => by funext ⟨x, hx⟩; simp [hx] }
  rw [Fintype.card_congr e, Fintype.card_fun, mul_comm, ← pow_succ]
  congr 1
  have hcompl := Fintype.card_subtype_compl (fun x : α => x = b)
  rw [Fintype.card_subtype_eq] at hcompl
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨b⟩
  change Fintype.card {x : α // x ≠ b} = Fintype.card α - 1 at hcompl
  omega

private theorem sum_pair_eq_sub {W Q : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [Fintype Q] [DecidableEq Q] (x y : W) :
    open scoped Classical in
    ∑ c : W → Q, ((Fintype.card Q : ℤ) * (if c x = c y then 1 else 0) - 1) * properInd H c =
      ((Fintype.card Q : ℤ) - 1) * (Fintype.card Q : ℤ) ^ compCount H *
        (if H.Reachable x y then 1 else 0) := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsplit :
      (∑ c : W → Q, ((Fintype.card Q : ℤ) * (if c x = c y then 1 else 0) - 1) * properInd H c) =
      (Fintype.card Q : ℤ) *
        (∑ c : W → Q, (if c x = c y then (1 : ℤ) else 0) * properInd H c) -
      (∑ c : W → Q, properInd H c) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _; ring
  rw [hsplit, sum_proper_colourings H]
  have hpair_card :
      (∑ c : W → Q, (if c x = c y then (1 : ℤ) else 0) * properInd H c) =
      (Fintype.card {f : H.ConnectedComponent → Q //
          f (H.connectedComponentMk x) = f (H.connectedComponentMk y)} : ℤ) := by
    have h1 :
        (∑ c : W → Q, (if c x = c y then (1 : ℤ) else 0) * properInd H c) =
        ((Finset.univ.filter fun c : W → Q =>
            (∀ u v, H.Adj u v → c u = c v) ∧ c x = c y).card : ℤ) := by
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro c _
      unfold properInd
      by_cases h1 : ∀ u v, H.Adj u v → c u = c v <;> by_cases h2 : c x = c y <;> simp [h1, h2]
    rw [h1]
    have h2 :
        (Finset.univ.filter fun c : W → Q =>
            (∀ u v, H.Adj u v → c u = c v) ∧ c x = c y).card =
        Fintype.card {c : {c : W → Q // ∀ u v, H.Adj u v → c u = c v} // c.1 x = c.1 y} := by
      rw [← Fintype.card_subtype]
      let e : {c : W → Q // (∀ u v, H.Adj u v → c u = c v) ∧ c x = c y} ≃
          {c : {c : W → Q // ∀ u v, H.Adj u v → c u = c v} // c.1 x = c.1 y} :=
        { toFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩
          invFun := fun c => ⟨c.1.1, ⟨c.1.2, c.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.card_congr e
    rw [h2]
    let e2 : {c : {c : W → Q // ∀ u v, H.Adj u v → c u = c v} // c.1 x = c.1 y} ≃
        {f : H.ConnectedComponent → Q //
          f (H.connectedComponentMk x) = f (H.connectedComponentMk y)} :=
      { toFun := fun c => ⟨properColourEquiv H c.1, by simpa [properColourEquiv] using c.2⟩
        invFun := fun f => ⟨(properColourEquiv H).symm f.1, by simpa [properColourEquiv] using f.2⟩
        left_inv := fun c => by apply Subtype.ext; exact (properColourEquiv H).left_inv c.1
        right_inv := fun f => by apply Subtype.ext; exact (properColourEquiv H).right_inv f.1 }
    rw [Fintype.card_congr e2]
  rw [hpair_card]
  by_cases hreach : H.Reachable x y
  · simp only [hreach, ↓reduceIte, mul_one]
    have hmk : H.connectedComponentMk x = H.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.sound hreach
    have hfull :
        Fintype.card {f : H.ConnectedComponent → Q //
          f (H.connectedComponentMk x) = f (H.connectedComponentMk y)} =
        Fintype.card Q ^ compCount H := by
      have : Fintype.card {f : H.ConnectedComponent → Q //
            f (H.connectedComponentMk x) = f (H.connectedComponentMk y)} =
          Fintype.card (H.ConnectedComponent → Q) := by
        apply Fintype.card_congr
        exact
          { toFun := fun f => f.1
            invFun := fun f => ⟨f, by rw [hmk]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [this, Fintype.card_fun, compCount]
    rw [hfull]; push_cast; ring
  · simp only [hreach, ↓reduceIte, mul_zero]
    have hne : H.connectedComponentMk x ≠ H.connectedComponentMk y :=
      fun h => hreach (SimpleGraph.ConnectedComponent.exact h)
    have hmul :
        Fintype.card Q *
          Fintype.card {f : H.ConnectedComponent → Q //
            f (H.connectedComponentMk x) = f (H.connectedComponentMk y)} =
        Fintype.card Q ^ compCount H := by
      rw [compCount]
      convert card_fun_eq_at_mul (Q := Q) hne using 2
    have hmulZ :
        (Fintype.card Q : ℤ) *
          (Fintype.card {f : H.ConnectedComponent → Q //
            f (H.connectedComponentMk x) = f (H.connectedComponentMk y)} : ℤ) =
        (Fintype.card Q : ℤ) ^ compCount H := by exact_mod_cast hmul
    rw [hmulZ, sub_self]

private def flipConfig {V E : Type*} (A : Config V E) : Config V E :=
  (A.1, fun e => ((A.2 e).2, (A.2 e).1))

private lemma flipConfig_mem_class {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (P : Finset V) (m : E → Fin 3) {A : Config V E}
    (hA : A ∈ classConfigs P m) : flipConfig A ∈ classConfigs P m := by
  simp only [classConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  refine ⟨hA.1, ?_⟩
  funext e
  have he := congrFun hA.2 e
  rw [← he]
  unfold edgeCopies flipConfig copyCountFin copyCount
  simp [add_comm]

private lemma flipConfig_involutive {V E : Type*} (A : Config V E) :
    flipConfig (flipConfig A) = A := by
  rcases A with ⟨a1, a2⟩; rfl

private def flipGraphIso {V E : Type*} [Fintype E] (inc : E → Finset V) (A : Config V E) :
    subGraph inc A ≃g subGraph inc (flipConfig A) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by rcases p with ⟨v, b⟩; cases b <;> rfl
  right_inv p := by rcases p with ⟨v, b⟩; cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨u, b₁⟩ ⟨v, b₂⟩
    simp only [subGraph, flipConfig, Equiv.coe_fn_mk]
    cases b₁ <;> cases b₂ <;> simp

private lemma compCount_flipConfig {V E : Type*} [Fintype V] [Fintype E]
    (inc : E → Finset V) (A : Config V E) :
    compCount (subGraph inc (flipConfig A)) = compCount (subGraph inc A) := by
  classical
  unfold compCount
  let iso := flipGraphIso inc A
  let e : (subGraph inc A).ConnectedComponent ≃
      (subGraph inc (flipConfig A)).ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map iso.toHom
      invFun := SimpleGraph.ConnectedComponent.map iso.symm.toHom
      left_inv := fun C => C.ind fun x => by simp [SimpleGraph.ConnectedComponent.map_mk]
      right_inv := fun C => C.ind fun x => by simp [SimpleGraph.ConnectedComponent.map_mk] }
  convert (Fintype.card_congr e).symm

private lemma reachable_flipConfig {V E : Type*} [Fintype E]
    (inc : E → Finset V) (A : Config V E) (u v : V) (b₁ b₂ : Bool) :
    (subGraph inc (flipConfig A)).Reachable (u, !b₁) (v, !b₂) ↔
      (subGraph inc A).Reachable (u, b₁) (v, b₂) :=
  (flipGraphIso inc A).reachable_iff (u := (u, b₁)) (v := (v, b₂))

private lemma sum_classConfigs_properInd {V E Q : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq Q]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (c : V → Q × Q) :
    ∑ A ∈ classConfigs P m,
      properInd (subGraph inc A) (fun p => if p.2 then (c p.1).2 else (c p.1).1) =
      (∏ v ∈ P, postInd (c v)) * (∏ e : E, hyperK (m e) (inc e) c) := by
  classical
  let postState : V → Bool := fun v => decide (v ∈ P)
  let allowed : E → Finset (Bool × Bool) := fun e =>
    Finset.univ.filter fun p => copyCountFin p = m e
  let edgeInd (e : E) (p : Bool × Bool) : ℤ :=
    (if p.1 then constOn (inc e) (fun v => (c v).1) else 1) *
    (if p.2 then constOn (inc e) (fun v => (c v).2) else 1)
  have hsum_edge : ∀ e : E, ∑ p ∈ allowed e, edgeInd e p = hyperK (m e) (inc e) c := by
    intro e
    have haux : ∀ k : Fin 3,
        ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = k),
          edgeInd e p = hyperK k (inc e) c := by
      intro k
      fin_cases k
      · change ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = 0),
          edgeInd e p = hyperK 0 (inc e) c
        have hs : Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = 0) =
            {(false, false)} := by decide
        rw [hs]; simp [edgeInd, hyperK]
      · change ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = 1),
          edgeInd e p = hyperK 1 (inc e) c
        have hs : Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = 1) =
            {(true, false), (false, true)} := by decide
        rw [hs, Finset.sum_pair (by decide)]; simp [edgeInd, hyperK, hyperE]
      · change ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = 2),
          edgeInd e p = hyperK 2 (inc e) c
        have hs : Finset.univ.filter (fun p : Bool × Bool => copyCountFin p = 2) =
            {(true, true)} := by decide
        rw [hs]
        simp only [Finset.sum_singleton, edgeInd, ↓reduceIte, hyperK, hyperB]
        exact constOn_pair_eq_mul (inc e) c
    exact haux (m e)
  have hbij :
      ∑ A ∈ classConfigs P m,
        properInd (subGraph inc A) (fun p => if p.2 then (c p.1).2 else (c p.1).1) =
      ∑ f ∈ Fintype.piFinset allowed,
        (∏ v ∈ P, postInd (c v)) * (∏ e : E, edgeInd e (f e)) := by
    apply Finset.sum_bij (fun A _ => A.2)
    · intro A hA
      simp only [classConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      simp only [Fintype.mem_piFinset, allowed, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e; exact congrFun hA.2 e
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [classConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
      apply Prod.ext
      · funext v
        have h1 : (A₁.1 v = true) ↔ v ∈ P := by rw [← hA₁.1]; simp [openPosts]
        have h2 : (A₂.1 v = true) ↔ v ∈ P := by rw [← hA₂.1]; simp [openPosts]
        cases b1 : A₁.1 v <;> cases b2 : A₂.1 v <;> simp_all
      · exact heq
    · intro f hf
      refine ⟨(postState, f), ?_, rfl⟩
      simp only [classConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · ext v; simp [openPosts, postState]
      · funext e
        simp only [Fintype.mem_piFinset, allowed, Finset.mem_filter,
          Finset.mem_univ, true_and] at hf
        exact hf e
    · intro A hA
      simp only [classConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hpost : ∀ v, (A.1 v = true) ↔ v ∈ P := by
        intro v; rw [← hA.1]; simp [openPosts]
      have hprod_post : (∏ v ∈ P, postInd (c v)) =
          if ∀ v ∈ P, (c v).1 = (c v).2 then 1 else 0 := by
        by_cases hp : ∀ v ∈ P, (c v).1 = (c v).2
        · rw [ite_eq_left hp]
          apply Finset.prod_eq_one; intro v hv; simp [postInd, indEq, hp v hv]
        · rw [ite_eq_right hp]
          push Not at hp
          obtain ⟨v, hv, hne⟩ := hp
          apply Finset.prod_eq_zero hv; simp [postInd, indEq, hne]
      have hprod_edge : (∏ e : E, edgeInd e (A.2 e)) =
          if ∀ e : E,
            ((A.2 e).1 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).1 = (c v).1) ∧
            ((A.2 e).2 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).2 = (c v).2) then 1 else 0 := by
        by_cases he : ∀ e : E,
            ((A.2 e).1 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).1 = (c v).1) ∧
            ((A.2 e).2 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).2 = (c v).2)
        · rw [ite_eq_left he]
          apply Finset.prod_eq_one; intro e _
          rcases he e with ⟨h1, h2⟩
          simp only [edgeInd, constOn]
          cases b1 : (A.2 e).1 <;> cases b2 : (A.2 e).2
          · simp
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact ite_eq_left (h2 b2)
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; exact ite_eq_left (h1 b1)
          · simp only [↓reduceIte]; rw [ite_eq_left (h1 b1), ite_eq_left (h2 b2), mul_one]
        · rw [ite_eq_right he]
          push Not at he
          obtain ⟨e, hh⟩ := he
          apply Finset.prod_eq_zero (Finset.mem_univ e)
          simp only [edgeInd, constOn]
          by_cases h1 : (A.2 e).1 = true
          · by_cases hc1 : ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).1 = (c v).1
            · have ⟨h2, hc2⟩ := hh (fun _ => hc1)
              have hc2' : ¬∀ u ∈ inc e, ∀ v ∈ inc e, (c u).2 = (c v).2 := by
                push Not; exact hc2
              simp [h1, h2, hc2']
            · simp [h1, hc1]
          · have ⟨h2, hc2⟩ := hh (fun h => absurd h h1)
            have hc2' : ¬∀ u ∈ inc e, ∀ v ∈ inc e, (c u).2 = (c v).2 := by
              push Not; exact hc2
            simp [h2, hc2']
      rw [hprod_post, hprod_edge]
      unfold properInd
      have hiff :
          (∀ x y : V × Bool, (subGraph inc A).Adj x y →
            (if x.2 then (c x.1).2 else (c x.1).1) = (if y.2 then (c y.1).2 else (c y.1).1)) ↔
          ((∀ v ∈ P, (c v).1 = (c v).2) ∧
           (∀ e : E,
             ((A.2 e).1 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).1 = (c v).1) ∧
             ((A.2 e).2 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).2 = (c v).2))) := by
        constructor
        · intro hall
          refine ⟨?_, ?_⟩
          · intro v hv
            have hadj : (subGraph inc A).Adj (v, false) (v, true) := by
              left; exact ⟨rfl, Bool.false_ne_true, (hpost v).mpr hv⟩
            simpa using hall (v, false) (v, true) hadj
          · intro e
            refine ⟨?_, ?_⟩
            · intro h1 u hu v hv
              by_cases huv : u = v
              · subst huv; rfl
              · have hadj : (subGraph inc A).Adj (u, false) (v, false) := by
                  right; exact ⟨rfl, huv, e, hu, hv, by simpa using h1⟩
                simpa using hall (u, false) (v, false) hadj
            · intro h2 u hu v hv
              by_cases huv : u = v
              · subst huv; rfl
              · have hadj : (subGraph inc A).Adj (u, true) (v, true) := by
                  right; exact ⟨rfl, huv, e, hu, hv, by simpa using h2⟩
                simpa using hall (u, true) (v, true) hadj
        · rintro ⟨hp, he⟩ ⟨u, b1⟩ ⟨v, b2⟩ hadj
          rcases hadj with ⟨huv, hb, hv⟩ | ⟨hb, _, e, hu, hv, hh⟩
          · subst huv
            have hc := hp u ((hpost u).mp hv)
            cases b1 <;> cases b2 <;> simp_all
          · subst hb
            rcases he e with ⟨h1, h2⟩
            cases b1
            · simpa using h1 (by simpa using hh) u hu v hv
            · simpa using h2 (by simpa using hh) u hu v hv
      by_cases hcond1 : ∀ v ∈ P, (c v).1 = (c v).2 <;>
        by_cases hcond2 : ∀ e : E,
          ((A.2 e).1 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).1 = (c v).1) ∧
          ((A.2 e).2 = true → ∀ u ∈ inc e, ∀ v ∈ inc e, (c u).2 = (c v).2)
      · rw [ite_eq_left hcond1, ite_eq_left hcond2, mul_one, ite_eq_left (hiff.mpr ⟨hcond1, hcond2⟩)]
      · rw [ite_eq_left hcond1, ite_eq_right hcond2, mul_zero, ite_eq_right (fun h => hcond2 (hiff.mp h).2)]
      · rw [ite_eq_right hcond1, ite_eq_left hcond2, zero_mul, ite_eq_right (fun h => hcond1 (hiff.mp h).1)]
      · rw [ite_eq_right hcond1, ite_eq_right hcond2, zero_mul, ite_eq_right (fun h => hcond1 (hiff.mp h).1)]
  rw [hbij, ← Finset.mul_sum]
  congr 1
  have hpi :
      ∑ f ∈ Fintype.piFinset allowed, ∏ e : E, edgeInd e (f e) =
      ∑ f : (∀ e : E, allowed e), ∏ e : E, edgeInd e (f e).1 := by
    apply Finset.sum_bij (fun f hf e => ⟨f e, (Fintype.mem_piFinset.mp hf) e⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h; funext e; exact congrArg Subtype.val (congrFun h e)
    · intro f _; exact ⟨fun e => (f e).1, Fintype.mem_piFinset.mpr fun e => (f e).2, rfl⟩
    · intro _ _; rfl
  rw [hpi, ← Fintype.prod_sum (fun e (p : allowed e) => edgeInd e p.1)]
  apply Finset.prod_congr rfl
  intro e _
  rw [Finset.sum_coe_sort (allowed e)]
  exact hsum_edge e

private theorem colour_sum_identity {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V)
    (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (Fintype.card Q : ℤ) * colourSum inc P m s t Q =
      2 * ((Fintype.card Q : ℤ) - 1) * signedClassSum inc P m s t (Fintype.card Q) := by
  classical
  set q : ℤ := (Fintype.card Q : ℤ)
  have hflip_sum :
      (∑ A ∈ classConfigs P m,
        q ^ compCount (subGraph inc A) *
          ((if (subGraph inc A).Reachable (s, true) (t, true) then (1 : ℤ) else 0) -
           (if (subGraph inc A).Reachable (s, true) (t, false) then (1 : ℤ) else 0))) =
      signedClassSum inc P m s t (Fintype.card Q) := by
    unfold signedClassSum signedInd
    apply Finset.sum_bij (fun A _ => flipConfig A)
    · intro A hA; exact flipConfig_mem_class P m hA
    · intro A₁ _ A₂ _ h
      calc A₁ = flipConfig (flipConfig A₁) := (flipConfig_involutive A₁).symm
        _ = flipConfig (flipConfig A₂) := by rw [h]
        _ = A₂ := flipConfig_involutive A₂
    · intro A hA
      exact ⟨flipConfig A, flipConfig_mem_class P m hA, flipConfig_involutive A⟩
    · intro A _
      rw [compCount_flipConfig]
      have h1 := reachable_flipConfig inc A s t true true
      have h2 := reachable_flipConfig inc A s t true false
      simp only [Bool.not_true, Bool.not_false] at h1 h2
      rw [h1, h2]
  have hrhs :
      2 * (q - 1) * signedClassSum inc P m s t (Fintype.card Q) =
      ∑ A ∈ classConfigs P m,
        ((q - 1) * q ^ compCount (subGraph inc A) *
          ((if (subGraph inc A).Reachable (s, false) (t, false) then (1 : ℤ) else 0) +
           (if (subGraph inc A).Reachable (s, true) (t, true) then (1 : ℤ) else 0) -
           (if (subGraph inc A).Reachable (s, false) (t, true) then (1 : ℤ) else 0) -
           (if (subGraph inc A).Reachable (s, true) (t, false) then (1 : ℤ) else 0))) := by
    have h2 : 2 * signedClassSum inc P m s t (Fintype.card Q) =
        ∑ A ∈ classConfigs P m,
          q ^ compCount (subGraph inc A) *
            ((if (subGraph inc A).Reachable (s, false) (t, false) then (1 : ℤ) else 0) +
             (if (subGraph inc A).Reachable (s, true) (t, true) then (1 : ℤ) else 0) -
             (if (subGraph inc A).Reachable (s, false) (t, true) then (1 : ℤ) else 0) -
             (if (subGraph inc A).Reachable (s, true) (t, false) then (1 : ℤ) else 0)) := by
      have hadd :
          signedClassSum inc P m s t (Fintype.card Q) +
          (∑ A ∈ classConfigs P m,
            q ^ compCount (subGraph inc A) *
              ((if (subGraph inc A).Reachable (s, true) (t, true) then (1 : ℤ) else 0) -
               (if (subGraph inc A).Reachable (s, true) (t, false) then (1 : ℤ) else 0))) =
          signedClassSum inc P m s t (Fintype.card Q) +
          signedClassSum inc P m s t (Fintype.card Q) :=
        congrArg (signedClassSum inc P m s t (Fintype.card Q) + ·) hflip_sum
      have hleft :
          signedClassSum inc P m s t (Fintype.card Q) +
          signedClassSum inc P m s t (Fintype.card Q) =
          2 * signedClassSum inc P m s t (Fintype.card Q) := by ring
      rw [hleft] at hadd
      rw [← hadd, signedClassSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro A _; unfold signedInd; ring
    calc 2 * (q - 1) * signedClassSum inc P m s t (Fintype.card Q)
        = (q - 1) * (2 * signedClassSum inc P m s t (Fintype.card Q)) := by ring
      _ = _ := by
          rw [h2, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro A _; ring
  rw [hrhs]
  have hperA : ∀ A ∈ classConfigs P m,
      (q - 1) * q ^ compCount (subGraph inc A) *
        ((if (subGraph inc A).Reachable (s, false) (t, false) then (1 : ℤ) else 0) +
         (if (subGraph inc A).Reachable (s, true) (t, true) then (1 : ℤ) else 0) -
         (if (subGraph inc A).Reachable (s, false) (t, true) then (1 : ℤ) else 0) -
         (if (subGraph inc A).Reachable (s, true) (t, false) then (1 : ℤ) else 0)) =
      q * ∑ c : V × Bool → Q,
        edgeL (c (s, false), c (s, true)) (c (t, false), c (t, true)) *
          properInd (subGraph inc A) c := by
    intro A _
    have h00 := sum_pair_eq_sub (subGraph inc A) (Q := Q) (s, false) (t, false)
    have h11 := sum_pair_eq_sub (subGraph inc A) (Q := Q) (s, true) (t, true)
    have h01 := sum_pair_eq_sub (subGraph inc A) (Q := Q) (s, false) (t, true)
    have h10 := sum_pair_eq_sub (subGraph inc A) (Q := Q) (s, true) (t, false)
    have hcomb :
        (q - 1) * q ^ compCount (subGraph inc A) *
          ((if (subGraph inc A).Reachable (s, false) (t, false) then (1 : ℤ) else 0) +
           (if (subGraph inc A).Reachable (s, true) (t, true) then (1 : ℤ) else 0) -
           (if (subGraph inc A).Reachable (s, false) (t, true) then (1 : ℤ) else 0) -
           (if (subGraph inc A).Reachable (s, true) (t, false) then (1 : ℤ) else 0)) =
        (∑ c : V × Bool → Q, (q * (if c (s, false) = c (t, false) then 1 else 0) - 1) *
            properInd (subGraph inc A) c) +
        (∑ c : V × Bool → Q, (q * (if c (s, true) = c (t, true) then 1 else 0) - 1) *
            properInd (subGraph inc A) c) -
        (∑ c : V × Bool → Q, (q * (if c (s, false) = c (t, true) then 1 else 0) - 1) *
            properInd (subGraph inc A) c) -
        (∑ c : V × Bool → Q, (q * (if c (s, true) = c (t, false) then 1 else 0) - 1) *
            properInd (subGraph inc A) c) := by
      rw [h00, h11, h01, h10]; ring
    rw [hcomb, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _; unfold edgeL edgeE indEq; ring
  rw [Finset.sum_congr rfl hperA, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  let eCol : (V → Q × Q) ≃ (V × Bool → Q) :=
    { toFun := fun c p => if p.2 then (c p.1).2 else (c p.1).1
      invFun := fun f v => (f (v, false), f (v, true))
      left_inv := fun _ => rfl
      right_inv := fun f => by funext ⟨v, b⟩; cases b <;> rfl }
  unfold colourSum colourIntegrand
  rw [← eCol.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  simp only [eCol, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.mul_sum, sum_classConfigs_properInd inc P m c, mul_assoc]

end ColourIdentity

section TwoBlockCells

private abbrev Col (a b : ℕ) : Type := Vec a ⊕ Vec b

private lemma card_Col (a b : ℕ) : Fintype.card (Col a b) = 2 ^ a + 2 ^ b := by
  simp [Col]

private abbrev Cell (a b : ℕ) : Type := Vec a ⊕ Vec b ⊕ Unit

private def cellDim {a b : ℕ} : Cell a b → ℕ
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr ()) => a + b + 1

private def packMixed {a b : ℕ} (x₀ : Vec a) (x₁ : Vec b) (ε : Bool) : Vec (a + b + 1) :=
  fun i =>
    if h0 : i.val < a then x₀ ⟨i.val, h0⟩
    else if h1 : i.val < a + b then x₁ ⟨i.val - a, by omega⟩
    else ε

private def unpack0 {a b : ℕ} (x : Vec (a + b + 1)) : Vec a :=
  fun i => x ⟨i.val, by omega⟩

private def unpack1 {a b : ℕ} (x : Vec (a + b + 1)) : Vec b :=
  fun i => x ⟨a + i.val, by omega⟩

private def unpackEps {a b : ℕ} (x : Vec (a + b + 1)) : Bool :=
  x ⟨a + b, by omega⟩

@[simp]
private lemma unpack0_packMixed {a b : ℕ} (x₀ : Vec a) (x₁ : Vec b) (ε : Bool) :
    unpack0 (packMixed x₀ x₁ ε) = x₀ := by
  funext ⟨i, hi⟩; simp [unpack0, packMixed, hi]

@[simp]
private lemma unpack1_packMixed {a b : ℕ} (x₀ : Vec a) (x₁ : Vec b) (ε : Bool) :
    unpack1 (packMixed x₀ x₁ ε) = x₁ := by
  funext ⟨i, hi⟩
  simp only [unpack1, packMixed]
  have h1 : ¬(a + i < a) := by omega
  have h2 : a + i < a + b := by omega
  simp only [h1, ↓reduceDIte, h2]
  congr 1; apply Fin.ext; dsimp; omega

@[simp]
private lemma unpackEps_packMixed {a b : ℕ} (x₀ : Vec a) (x₁ : Vec b) (ε : Bool) :
    unpackEps (packMixed x₀ x₁ ε) = ε := by
  simp only [unpackEps, packMixed]
  have h1 : ¬(a + b < a) := by omega
  simp [h1]

@[simp]
private lemma packMixed_unpack {a b : ℕ} (x : Vec (a + b + 1)) :
    packMixed (unpack0 x) (unpack1 x) (unpackEps x) = x := by
  funext ⟨i, hi⟩
  unfold packMixed unpack0 unpack1 unpackEps
  by_cases h0 : i < a
  · simp [h0]
  · by_cases h1 : i < a + b
    · simp only [h0, ↓reduceDIte, h1]; congr 1; apply Fin.ext; dsimp; omega
    · simp only [h0, ↓reduceDIte, h1]; congr 1; apply Fin.ext; dsimp; omega

private lemma chi_packMixed {a b : ℕ} (z₀ : Vec a) (z₁ : Vec b) (s : Bool)
    (x₀ : Vec a) (x₁ : Vec b) (ε : Bool) :
    chi (packMixed z₀ z₁ s) (packMixed x₀ x₁ ε) =
      chi z₀ x₀ * chi z₁ x₁ * (if s && ε then (-1 : ℤ) else 1) := by
  unfold chi
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_add]
  congr 1
  · congr 1
    · apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _; simp [packMixed, hi]
    · apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
      have h1 : ¬(a + i < a) := by omega
      have h2 : a + i < a + b := by omega
      have hsub : a + i - a = i := by omega
      simp [packMixed, h1, h2, hsub]
  · have h1 : ¬(a + b < a) := by omega
    simp [packMixed, h1]

private def cellToPair {a b : ℕ} : (γ : Cell a b) → Vec (cellDim γ) → Col a b × Col a b
  | .inl h, x => (.inl x, .inl (vecXor x h))
  | .inr (.inl h), x => (.inr (vecXor x h), .inr x)
  | .inr (.inr ()), x =>
      if unpackEps x then (.inr (unpack1 x), .inl (unpack0 x))
      else (.inl (unpack0 x), .inr (unpack1 x))

private def pairToCell {a b : ℕ} : Col a b × Col a b → Σ γ : Cell a b, Vec (cellDim γ)
  | (.inl x, .inl y) => ⟨.inl (vecXor x y), x⟩
  | (.inr x, .inr y) => ⟨.inr (.inl (vecXor y x)), y⟩
  | (.inl x₀, .inr x₁) => ⟨.inr (.inr ()), packMixed x₀ x₁ false⟩
  | (.inr x₁, .inl x₀) => ⟨.inr (.inr ()), packMixed x₀ x₁ true⟩

private def cellEquiv (a b : ℕ) : (Σ γ : Cell a b, Vec (cellDim γ)) ≃ Col a b × Col a b where
  toFun p := cellToPair p.1 p.2
  invFun := pairToCell
  left_inv := by
    rintro ⟨γ, x⟩
    rcases γ with h | h | u
    · dsimp only [cellDim] at x
      simp only [cellToPair, pairToCell]
      apply Sigma.ext (congrArg Sum.inl (vecXor_cancel_left x h))
      exact HEq.rfl
    · dsimp only [cellDim] at x
      simp only [cellToPair, pairToCell]
      apply Sigma.ext (congrArg (fun k => Sum.inr (Sum.inl k)) (vecXor_cancel_left x h))
      exact HEq.rfl
    · cases u
      dsimp only [cellDim] at x
      dsimp only [cellToPair]
      rw [← packMixed_unpack x]
      generalize unpack0 x = x₀
      generalize unpack1 x = x₁
      generalize unpackEps x = ε
      cases ε <;> simp [pairToCell]
  right_inv := by
    rintro ⟨c₁, c₂⟩
    rcases c₁ with x | x <;> rcases c₂ with y | y <;> simp [pairToCell, cellToPair]

private def ext0 {a b : ℕ} (z : Vec a) : Col a b → ℤ
  | .inl x => chi z x
  | .inr _ => 0

private def ext1 {a b : ℕ} (z : Vec b) : Col a b → ℤ
  | .inl _ => 0
  | .inr x => chi z x

private def S0 {a b : ℕ} (z : Vec a) (c : Col a b × Col a b) : ℤ := ext0 z c.1 + ext0 z c.2
private def D0 {a b : ℕ} (z : Vec a) (c : Col a b × Col a b) : ℤ := ext0 z c.1 - ext0 z c.2
private def S1 {a b : ℕ} (z : Vec b) (c : Col a b × Col a b) : ℤ := ext1 z c.1 + ext1 z c.2
private def D1 {a b : ℕ} (z : Vec b) (c : Col a b × Col a b) : ℤ := ext1 z c.2 - ext1 z c.1

private def coeffS0 {a b : ℕ} (z : Vec a) : Cell a b → ℤ
  | .inl h => 1 + chi z h
  | .inr (.inl _) => 0
  | .inr (.inr ()) => 1

private def coeffD0 {a b : ℕ} (z : Vec a) : Cell a b → ℤ
  | .inl h => 1 - chi z h
  | .inr (.inl _) => 0
  | .inr (.inr ()) => 1

private def coeffS1 {a b : ℕ} (z : Vec b) : Cell a b → ℤ
  | .inl _ => 0
  | .inr (.inl h) => 1 + chi z h
  | .inr (.inr ()) => 1

private def coeffD1 {a b : ℕ} (z : Vec b) : Cell a b → ℤ
  | .inl _ => 0
  | .inr (.inl h) => 1 - chi z h
  | .inr (.inr ()) => 1

private def freqS0 {a b : ℕ} (z : Vec a) : (γ : Cell a b) → Vec (cellDim γ)
  | .inl _ => z
  | .inr (.inl _) => vecZero b
  | .inr (.inr ()) => packMixed z (vecZero b) false

private def freqD0 {a b : ℕ} (z : Vec a) : (γ : Cell a b) → Vec (cellDim γ)
  | .inl _ => z
  | .inr (.inl _) => vecZero b
  | .inr (.inr ()) => packMixed z (vecZero b) true

private def freqS1 {a b : ℕ} (z : Vec b) : (γ : Cell a b) → Vec (cellDim γ)
  | .inl _ => vecZero a
  | .inr (.inl _) => z
  | .inr (.inr ()) => packMixed (vecZero a) z false

private def freqD1 {a b : ℕ} (z : Vec b) : (γ : Cell a b) → Vec (cellDim γ)
  | .inl _ => vecZero a
  | .inr (.inl _) => z
  | .inr (.inr ()) => packMixed (vecZero a) z true

private lemma coeffS0_nonneg {a b : ℕ} (z : Vec a) (γ : Cell a b) : 0 ≤ coeffS0 z γ := by
  rcases γ with h | h | ⟨⟩
  · rcases chi_eq_one_or_neg_one z h with hc | hc <;> simp [coeffS0, hc]
  · simp [coeffS0]
  · simp [coeffS0]

private lemma coeffD0_nonneg {a b : ℕ} (z : Vec a) (γ : Cell a b) : 0 ≤ coeffD0 z γ := by
  rcases γ with h | h | ⟨⟩
  · rcases chi_eq_one_or_neg_one z h with hc | hc <;> simp [coeffD0, hc]
  · simp [coeffD0]
  · simp [coeffD0]

private lemma coeffS1_nonneg {a b : ℕ} (z : Vec b) (γ : Cell a b) : 0 ≤ coeffS1 z γ := by
  rcases γ with h | h | ⟨⟩
  · simp [coeffS1]
  · rcases chi_eq_one_or_neg_one z h with hc | hc <;> simp [coeffS1, hc]
  · simp [coeffS1]

private lemma coeffD1_nonneg {a b : ℕ} (z : Vec b) (γ : Cell a b) : 0 ≤ coeffD1 z γ := by
  rcases γ with h | h | ⟨⟩
  · simp [coeffD1]
  · rcases chi_eq_one_or_neg_one z h with hc | hc <;> simp [coeffD1, hc]
  · simp [coeffD1]

private lemma S0_cellToPair {a b : ℕ} (z : Vec a) (γ : Cell a b) (x : Vec (cellDim γ)) :
    S0 z (cellToPair γ x) = coeffS0 z γ * chi (freqS0 z γ) x := by
  rcases γ with h | h | u
  · dsimp only [cellDim] at x
    change ext0 z (Sum.inl x) + ext0 z (Sum.inl (vecXor x h)) = (1 + chi z h) * chi z x
    dsimp only [ext0]; rw [chi_xor_arg]; ring
  · simp [S0, cellToPair, ext0, coeffS0, freqS0]
  · cases u; dsimp only [cellDim] at x
    rw [← packMixed_unpack x]
    generalize unpack0 x = x₀; generalize unpack1 x = x₁; generalize unpackEps x = ε
    cases ε <;> simp [S0, cellToPair, coeffS0, freqS0, ext0, cellDim, chi_packMixed]

private lemma D0_cellToPair {a b : ℕ} (z : Vec a) (γ : Cell a b) (x : Vec (cellDim γ)) :
    D0 z (cellToPair γ x) = coeffD0 z γ * chi (freqD0 z γ) x := by
  rcases γ with h | h | u
  · dsimp only [cellDim] at x
    change ext0 z (Sum.inl x) - ext0 z (Sum.inl (vecXor x h)) = (1 - chi z h) * chi z x
    dsimp only [ext0]; rw [chi_xor_arg]; ring
  · simp [D0, cellToPair, ext0, coeffD0, freqD0]
  · cases u; dsimp only [cellDim] at x
    rw [← packMixed_unpack x]
    generalize unpack0 x = x₀; generalize unpack1 x = x₁; generalize unpackEps x = ε
    cases ε <;> simp [D0, cellToPair, coeffD0, freqD0, ext0, cellDim, chi_packMixed]

private lemma S1_cellToPair {a b : ℕ} (z : Vec b) (γ : Cell a b) (x : Vec (cellDim γ)) :
    S1 z (cellToPair γ x) = coeffS1 z γ * chi (freqS1 z γ) x := by
  rcases γ with h | h | u
  · simp [S1, cellToPair, ext1, coeffS1, freqS1]
  · dsimp only [cellDim] at x
    change ext1 z (Sum.inr (vecXor x h)) + ext1 z (Sum.inr x) = (1 + chi z h) * chi z x
    dsimp only [ext1]; rw [chi_xor_arg]; ring
  · cases u; dsimp only [cellDim] at x
    rw [← packMixed_unpack x]
    generalize unpack0 x = x₀; generalize unpack1 x = x₁; generalize unpackEps x = ε
    cases ε <;> simp [S1, cellToPair, coeffS1, freqS1, ext1, cellDim, chi_packMixed]

private lemma D1_cellToPair {a b : ℕ} (z : Vec b) (γ : Cell a b) (x : Vec (cellDim γ)) :
    D1 z (cellToPair γ x) = coeffD1 z γ * chi (freqD1 z γ) x := by
  rcases γ with h | h | u
  · simp [D1, cellToPair, ext1, coeffD1, freqD1]
  · dsimp only [cellDim] at x
    change ext1 z (Sum.inr x) - ext1 z (Sum.inr (vecXor x h)) = (1 - chi z h) * chi z x
    dsimp only [ext1]; rw [chi_xor_arg]; ring
  · cases u; dsimp only [cellDim] at x
    rw [← packMixed_unpack x]
    generalize unpack0 x = x₀; generalize unpack1 x = x₁; generalize unpackEps x = ε
    cases ε <;> simp [D1, cellToPair, coeffD1, freqD1, ext1, cellDim, chi_packMixed]

private lemma walshNonneg_S0_at {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (z : Vec a) (v : V) :
    WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) => S0 z (cellToPair (γ v) (x v))) := by
  have h : (fun x : (∀ w : V, Vec (cellDim (γ w))) => S0 z (cellToPair (γ v) (x v))) =
      (fun x => coeffS0 z (γ v) * chi (freqS0 z (γ v)) (x v)) := by
    funext x; exact S0_cellToPair z (γ v) (x v)
  rw [h]
  exact walshNonneg_smul (coeffS0_nonneg z (γ v)) (walshNonneg_single_char v _)

private lemma walshNonneg_D0_at {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (z : Vec a) (v : V) :
    WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) => D0 z (cellToPair (γ v) (x v))) := by
  have h : (fun x : (∀ w : V, Vec (cellDim (γ w))) => D0 z (cellToPair (γ v) (x v))) =
      (fun x => coeffD0 z (γ v) * chi (freqD0 z (γ v)) (x v)) := by
    funext x; exact D0_cellToPair z (γ v) (x v)
  rw [h]
  exact walshNonneg_smul (coeffD0_nonneg z (γ v)) (walshNonneg_single_char v _)

private lemma walshNonneg_S1_at {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (z : Vec b) (v : V) :
    WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) => S1 z (cellToPair (γ v) (x v))) := by
  have h : (fun x : (∀ w : V, Vec (cellDim (γ w))) => S1 z (cellToPair (γ v) (x v))) =
      (fun x => coeffS1 z (γ v) * chi (freqS1 z (γ v)) (x v)) := by
    funext x; exact S1_cellToPair z (γ v) (x v)
  rw [h]
  exact walshNonneg_smul (coeffS1_nonneg z (γ v)) (walshNonneg_single_char v _)

private lemma walshNonneg_D1_at {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (z : Vec b) (v : V) :
    WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) => D1 z (cellToPair (γ v) (x v))) := by
  have h : (fun x : (∀ w : V, Vec (cellDim (γ w))) => D1 z (cellToPair (γ v) (x v))) =
      (fun x => coeffD1 z (γ v) * chi (freqD1 z (γ v)) (x v)) := by
    funext x; exact D1_cellToPair z (γ v) (x v)
  rw [h]
  exact walshNonneg_smul (coeffD1_nonneg z (γ v)) (walshNonneg_single_char v _)

private lemma ext_orthogonality {a b : ℕ} (x y : Col a b) :
    (2 : ℤ) ^ b * (∑ z : Vec a, ext0 z x * ext0 z y) +
    (2 : ℤ) ^ a * (∑ z : Vec b, ext1 z x * ext1 z y) =
      (2 : ℤ) ^ (a + b) * indEq x y := by
  rcases x with x0 | x1 <;> rcases y with y0 | y1
  · simp only [ext0, ext1, mul_zero, Finset.sum_const_zero, add_zero, chi_orthogonality,
      indEq, Sum.inl.injEq]
    split_ifs <;> simp [pow_add, mul_comm]
  · simp [ext0, ext1, indEq]
  · simp [ext0, ext1, indEq]
  · simp only [ext0, ext1, mul_zero, Finset.sum_const_zero, zero_add, chi_orthogonality,
      indEq, Sum.inr.injEq]
    split_ifs <;> simp [pow_add, mul_comm]

private theorem edgeL_expansion {a b : ℕ} (c d : Col a b × Col a b) :
    (2 : ℤ) ^ (a + b) * edgeL c d =
      (2 : ℤ) ^ b * (∑ z : Vec a, D0 z c * D0 z d) +
      (2 : ℤ) ^ a * (∑ z : Vec b, D1 z c * D1 z d) := by
  have h11 := ext_orthogonality c.1 d.1
  have h22 := ext_orthogonality c.2 d.2
  have h12 := ext_orthogonality c.1 d.2
  have h21 := ext_orthogonality c.2 d.1
  have h0sum :
      (∑ z : Vec a, D0 z c * D0 z d) =
      (∑ z : Vec a, ext0 z c.1 * ext0 z d.1) +
      (∑ z : Vec a, ext0 z c.2 * ext0 z d.2) -
      (∑ z : Vec a, ext0 z c.1 * ext0 z d.2) -
      (∑ z : Vec a, ext0 z c.2 * ext0 z d.1) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro z _; unfold D0; ring
  have h1sum :
      (∑ z : Vec b, D1 z c * D1 z d) =
      (∑ z : Vec b, ext1 z c.1 * ext1 z d.1) +
      (∑ z : Vec b, ext1 z c.2 * ext1 z d.2) -
      (∑ z : Vec b, ext1 z c.1 * ext1 z d.2) -
      (∑ z : Vec b, ext1 z c.2 * ext1 z d.1) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro z _; unfold D1; ring
  rw [h0sum, h1sum]; unfold edgeL edgeE; linarith

/-- Generalised even-subset binomial expansion:
    `∏_{v ∈ S} (f v + g v) + ∏_{v ∈ S} (f v - g v) = ∑_{I ⊆ S} (1 + (-1)^|I|) (∏_I g) (∏_{S \ I} f)`. -/
private lemma prod_add_add_prod_sub {V : Type*} [DecidableEq V]
    (S : Finset V) (f g : V → ℤ) :
    (∏ v ∈ S, (f v + g v)) + (∏ v ∈ S, (f v - g v)) =
      ∑ I ∈ S.powerset, (1 + (-1 : ℤ) ^ I.card) * (∏ v ∈ I, g v) * (∏ v ∈ S \ I, f v) := by
  have h1 : ∏ v ∈ S, (f v + g v) =
      ∑ I ∈ S.powerset, (∏ v ∈ I, g v) * (∏ v ∈ S \ I, f v) := by
    have hcomm : ∏ v ∈ S, (f v + g v) = ∏ v ∈ S, (g v + f v) :=
      Finset.prod_congr rfl fun v _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
  have h2 : ∏ v ∈ S, (f v - g v) =
      ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * (∏ v ∈ I, g v) * (∏ v ∈ S \ I, f v) := by
    have hsub : ∏ v ∈ S, (f v - g v) = ∏ v ∈ S, (-g v + f v) :=
      Finset.prod_congr rfl fun v _ => by ring
    rw [hsub, Finset.prod_add]
    apply Finset.sum_congr rfl; intro I _
    rw [Finset.prod_neg]
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro I _; ring

private lemma one_add_neg_one_pow_nonneg (k : ℕ) : (0 : ℤ) ≤ 1 + (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, pow_mul]; norm_num
  · rw [pow_add, pow_mul]; norm_num

/-- Block-0 constancy indicator on a nonempty set `S`. -/
private def constOn0 {V : Type*} {a b : ℕ} (S : Finset V) (f : V → Col a b) : ℤ :=
  open scoped Classical in
  if ∃ x : Vec a, ∀ v ∈ S, f v = .inl x then 1 else 0

/-- Block-1 constancy indicator on a nonempty set `S`. -/
private def constOn1 {V : Type*} {a b : ℕ} (S : Finset V) (f : V → Col a b) : ℤ :=
  open scoped Classical in
  if ∃ y : Vec b, ∀ v ∈ S, f v = .inr y then 1 else 0

private lemma constOn_eq_constOn0_add_constOn1 {V : Type*} {a b : ℕ}
    {S : Finset V} (hS : S.Nonempty) (f : V → Col a b) :
    constOn S f = constOn0 S f + constOn1 S f := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  unfold constOn constOn0 constOn1
  by_cases hconst : ∀ u ∈ S, ∀ v ∈ S, f u = f v
  · rw [ite_eq_left hconst]
    cases hf0 : f v₀ with
    | inl x =>
      have h0 : ∃ x' : Vec a, ∀ v ∈ S, f v = .inl x' :=
        ⟨x, fun v hv => (hconst v hv v₀ hv₀).trans hf0⟩
      have h1 : ¬∃ y : Vec b, ∀ v ∈ S, f v = .inr y := by
        rintro ⟨y, hy⟩; have := (hy v₀ hv₀).symm.trans hf0; cases this
      rw [ite_eq_left h0, ite_eq_right h1]; ring
    | inr y =>
      have h0 : ¬∃ x : Vec a, ∀ v ∈ S, f v = .inl x := by
        rintro ⟨x, hx⟩; have := (hx v₀ hv₀).symm.trans hf0; cases this
      have h1 : ∃ y' : Vec b, ∀ v ∈ S, f v = .inr y' :=
        ⟨y, fun v hv => (hconst v hv v₀ hv₀).trans hf0⟩
      rw [ite_eq_right h0, ite_eq_left h1]; ring
  · rw [ite_eq_right hconst]
    have h0 : ¬∃ x : Vec a, ∀ v ∈ S, f v = .inl x := by
      rintro ⟨x, hx⟩; exact hconst fun u hu v hv => (hx u hu).trans (hx v hv).symm
    have h1 : ¬∃ y : Vec b, ∀ v ∈ S, f v = .inr y := by
      rintro ⟨y, hy⟩; exact hconst fun u hu v hv => (hy u hu).trans (hy v hv).symm
    rw [ite_eq_right h0, ite_eq_right h1]; ring

/-- Extend a frequency assignment on `S.erase v₀` to all of `V` by putting the XOR at `v₀`. -/
private def completeFreq {V : Type*} [DecidableEq V] {r : ℕ}
    (S : Finset V) (v₀ : V) (z : ↥(S.erase v₀) → Vec r) (v : V) : Vec r :=
  if hv : v ∈ S.erase v₀ then z ⟨v, hv⟩
  else if v = v₀ then finsetXor (S.erase v₀).attach z
  else vecZero r

/-- Multi-vertex character orthogonality for block 0. -/
private lemma sum_ext0_prod_eq {V : Type*} [DecidableEq V] {a b : ℕ}
    (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) (f : V → Col a b) :
    ∑ z : (↥(S.erase v₀) → Vec a),
      ∏ v ∈ S, ext0 (completeFreq S v₀ z v) (f v) =
    (2 : ℤ) ^ (a * (S.card - 1)) * constOn0 S f := by
  classical
  have hsplit : ∀ z : (↥(S.erase v₀) → Vec a),
      ∏ v ∈ S, ext0 (completeFreq S v₀ z v) (f v) =
      ext0 (finsetXor (S.erase v₀).attach z) (f v₀) *
        ∏ v : ↥(S.erase v₀), ext0 (z v) (f v.1) := by
    intro z
    rw [← Finset.mul_prod_erase S _ hv₀]
    congr 1
    · have hnot : v₀ ∉ S.erase v₀ := Finset.notMem_erase v₀ S
      simp [completeFreq, hnot]
    · rw [← Finset.prod_coe_sort (S.erase v₀)]
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _; simp [completeFreq, hv]
  simp_rw [hsplit]
  by_cases hall : ∀ v ∈ S, ∃ x : Vec a, f v = .inl x
  · choose x hx using hall
    have hterm : ∀ z : (↥(S.erase v₀) → Vec a),
        ext0 (finsetXor (S.erase v₀).attach z) (f v₀) *
          ∏ v : ↥(S.erase v₀), ext0 (z v) (f v.1) =
        ∏ v : ↥(S.erase v₀), (chi (z v) (x v₀ hv₀) * chi (z v) (x v.1 (Finset.mem_of_mem_erase v.2))) := by
      intro z
      rw [hx v₀ hv₀]
      change chi (finsetXor (S.erase v₀).attach z) (x v₀ hv₀) *
          ∏ v : ↥(S.erase v₀), ext0 (z v) (f v.1) = _
      rw [chi_finsetXor]
      have hatt : ∏ j ∈ (S.erase v₀).attach, chi (z j) (x v₀ hv₀) =
          ∏ v : ↥(S.erase v₀), chi (z v) (x v₀ hv₀) := by
        rw [Finset.prod_coe_sort_eq_attach]
      rw [hatt, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _
      rw [hx v (Finset.mem_of_mem_erase hv)]; rfl
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (v : ↥(S.erase v₀)) (zv : Vec a) =>
        chi zv (x v₀ hv₀) * chi zv (x v.1 (Finset.mem_of_mem_erase v.2)))).symm]
    have hcard : Fintype.card ↥(S.erase v₀) = S.card - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hv₀]
    by_cases heq : ∀ v ∈ S, f v = .inl (x v₀ hv₀)
    · have hconst : constOn0 S f = 1 := by
        unfold constOn0; exact ite_eq_left ⟨x v₀ hv₀, heq⟩
      rw [hconst, mul_one]
      have hprod : ∏ v : ↥(S.erase v₀),
          (∑ zv : Vec a, chi zv (x v₀ hv₀) * chi zv (x v.1 (Finset.mem_of_mem_erase v.2))) =
          ∏ _v : ↥(S.erase v₀), (2 : ℤ) ^ a := by
        apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _
        have hxv : x v (Finset.mem_of_mem_erase hv) = x v₀ hv₀ := by
          have := (hx v (Finset.mem_of_mem_erase hv)).symm.trans
            (heq v (Finset.mem_of_mem_erase hv))
          exact Sum.inl.inj this
        rw [hxv, chi_orthogonality]; simp
      rw [hprod, Finset.prod_const, Finset.card_univ, hcard, ← pow_mul]
    · have hconst : constOn0 S f = 0 := by
        unfold constOn0
        refine ite_eq_right ?_
        rintro ⟨x', hx'⟩
        have hxeq : x' = x v₀ hv₀ := Sum.inl.inj ((hx' v₀ hv₀).symm.trans (hx v₀ hv₀))
        subst hxeq
        exact heq hx'
      rw [hconst, mul_zero]
      push Not at heq
      obtain ⟨v₁, hv₁S, hv₁ne⟩ := heq
      have hv₁ne0 : v₁ ≠ v₀ := fun h => hv₁ne (h ▸ hx v₀ hv₀)
      have hv₁er : v₁ ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨hv₁ne0, hv₁S⟩
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨v₁, hv₁er⟩)
      have hne : x v₀ hv₀ ≠ x v₁ hv₁S := by
        intro h; apply hv₁ne; rw [hx v₁ hv₁S, h]
      rw [chi_orthogonality]; simp [hne]
  · have hconst : constOn0 S f = 0 := by
      unfold constOn0
      refine ite_eq_right ?_
      rintro ⟨x', hx'⟩; exact hall fun v hv => ⟨x', hx' v hv⟩
    rw [hconst, mul_zero]
    push Not at hall
    obtain ⟨v₁, hv₁S, hv₁r⟩ := hall
    cases hfv₁ : f v₁ with
    | inl x => exact absurd hfv₁ (hv₁r x)
    | inr y =>
      apply Finset.sum_eq_zero; intro z _
      by_cases h10 : v₁ = v₀
      · subst h10; rw [hfv₁]; simp [ext0]
      · have hv₁er : v₁ ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨h10, hv₁S⟩
        have h0 : ∏ v : ↥(S.erase v₀), ext0 (z v) (f v.1) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨v₁, hv₁er⟩)
          rw [hfv₁]; rfl
        rw [h0, mul_zero]

/-- Multi-vertex character orthogonality for block 1. -/
private lemma sum_ext1_prod_eq {V : Type*} [DecidableEq V] {a b : ℕ}
    (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) (f : V → Col a b) :
    ∑ z : (↥(S.erase v₀) → Vec b),
      ∏ v ∈ S, ext1 (completeFreq S v₀ z v) (f v) =
    (2 : ℤ) ^ (b * (S.card - 1)) * constOn1 S f := by
  classical
  have hsplit : ∀ z : (↥(S.erase v₀) → Vec b),
      ∏ v ∈ S, ext1 (completeFreq S v₀ z v) (f v) =
      ext1 (finsetXor (S.erase v₀).attach z) (f v₀) *
        ∏ v : ↥(S.erase v₀), ext1 (z v) (f v.1) := by
    intro z
    rw [← Finset.mul_prod_erase S _ hv₀]
    congr 1
    · have hnot : v₀ ∉ S.erase v₀ := Finset.notMem_erase v₀ S
      simp [completeFreq, hnot]
    · rw [← Finset.prod_coe_sort (S.erase v₀)]
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _; simp [completeFreq, hv]
  simp_rw [hsplit]
  by_cases hall : ∀ v ∈ S, ∃ y : Vec b, f v = .inr y
  · choose y hy using hall
    have hterm : ∀ z : (↥(S.erase v₀) → Vec b),
        ext1 (finsetXor (S.erase v₀).attach z) (f v₀) *
          ∏ v : ↥(S.erase v₀), ext1 (z v) (f v.1) =
        ∏ v : ↥(S.erase v₀), (chi (z v) (y v₀ hv₀) * chi (z v) (y v.1 (Finset.mem_of_mem_erase v.2))) := by
      intro z
      rw [hy v₀ hv₀]
      change chi (finsetXor (S.erase v₀).attach z) (y v₀ hv₀) *
          ∏ v : ↥(S.erase v₀), ext1 (z v) (f v.1) = _
      rw [chi_finsetXor]
      have hatt : ∏ j ∈ (S.erase v₀).attach, chi (z j) (y v₀ hv₀) =
          ∏ v : ↥(S.erase v₀), chi (z v) (y v₀ hv₀) := by
        rw [Finset.prod_coe_sort_eq_attach]
      rw [hatt, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _
      rw [hy v (Finset.mem_of_mem_erase hv)]; rfl
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (v : ↥(S.erase v₀)) (zv : Vec b) =>
        chi zv (y v₀ hv₀) * chi zv (y v.1 (Finset.mem_of_mem_erase v.2)))).symm]
    have hcard : Fintype.card ↥(S.erase v₀) = S.card - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hv₀]
    by_cases heq : ∀ v ∈ S, f v = .inr (y v₀ hv₀)
    · have hconst : constOn1 S f = 1 := by
        unfold constOn1; exact ite_eq_left ⟨y v₀ hv₀, heq⟩
      rw [hconst, mul_one]
      have hprod : ∏ v : ↥(S.erase v₀),
          (∑ zv : Vec b, chi zv (y v₀ hv₀) * chi zv (y v.1 (Finset.mem_of_mem_erase v.2))) =
          ∏ _v : ↥(S.erase v₀), (2 : ℤ) ^ b := by
        apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _
        have hyv : y v (Finset.mem_of_mem_erase hv) = y v₀ hv₀ := by
          have := (hy v (Finset.mem_of_mem_erase hv)).symm.trans
            (heq v (Finset.mem_of_mem_erase hv))
          exact Sum.inr.inj this
        rw [hyv, chi_orthogonality]; simp
      rw [hprod, Finset.prod_const, Finset.card_univ, hcard, ← pow_mul]
    · have hconst : constOn1 S f = 0 := by
        unfold constOn1
        refine ite_eq_right ?_
        rintro ⟨y', hy'⟩
        have hyeq : y' = y v₀ hv₀ := Sum.inr.inj ((hy' v₀ hv₀).symm.trans (hy v₀ hv₀))
        subst hyeq
        exact heq hy'
      rw [hconst, mul_zero]
      push Not at heq
      obtain ⟨v₁, hv₁S, hv₁ne⟩ := heq
      have hv₁ne0 : v₁ ≠ v₀ := fun h => hv₁ne (h ▸ hy v₀ hv₀)
      have hv₁er : v₁ ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨hv₁ne0, hv₁S⟩
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨v₁, hv₁er⟩)
      have hne : y v₀ hv₀ ≠ y v₁ hv₁S := by
        intro h; apply hv₁ne; rw [hy v₁ hv₁S, h]
      rw [chi_orthogonality]; simp [hne]
  · have hconst : constOn1 S f = 0 := by
      unfold constOn1
      refine ite_eq_right ?_
      rintro ⟨y', hy'⟩; exact hall fun v hv => ⟨y', hy' v hv⟩
    rw [hconst, mul_zero]
    push Not at hall
    obtain ⟨v₁, hv₁S, hv₁l⟩ := hall
    cases hfv₁ : f v₁ with
    | inr y => exact absurd hfv₁ (hv₁l y)
    | inl x =>
      apply Finset.sum_eq_zero; intro z _
      by_cases h10 : v₁ = v₀
      · subst h10; rw [hfv₁]; simp [ext1]
      · have hv₁er : v₁ ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨h10, hv₁S⟩
        have h0 : ∏ v : ↥(S.erase v₀), ext1 (z v) (f v.1) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨v₁, hv₁er⟩)
          rw [hfv₁]; rfl
        rw [h0, mul_zero]

/-- Cleared-denominator character expansion of the one-copy hyperedge kernel `hyperE S`
    for any nonempty `S : Finset V`. -/
private theorem hyperE_expansion {V : Type*} [DecidableEq V] {a b : ℕ}
    (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) (c : V → Col a b × Col a b) :
    (2 : ℤ) ^ S.card * (2 : ℤ) ^ ((a + b) * (S.card - 1)) * hyperE S c =
      (2 : ℤ) ^ (b * (S.card - 1)) *
        (∑ z : (↥(S.erase v₀) → Vec a), ∑ I ∈ S.powerset,
          (1 + (-1 : ℤ) ^ I.card) *
            (∏ v ∈ I, D0 (completeFreq S v₀ z v) (c v)) *
            (∏ v ∈ S \ I, S0 (completeFreq S v₀ z v) (c v))) +
      (2 : ℤ) ^ (a * (S.card - 1)) *
        (∑ z : (↥(S.erase v₀) → Vec b), ∑ I ∈ S.powerset,
          (1 + (-1 : ℤ) ^ I.card) *
            (∏ v ∈ I, D1 (completeFreq S v₀ z v) (c v)) *
            (∏ v ∈ S \ I, S1 (completeFreq S v₀ z v) (c v))) := by
  have h0in : ∀ z : (↥(S.erase v₀) → Vec a),
      ∑ I ∈ S.powerset,
        (1 + (-1 : ℤ) ^ I.card) *
          (∏ v ∈ I, D0 (completeFreq S v₀ z v) (c v)) *
          (∏ v ∈ S \ I, S0 (completeFreq S v₀ z v) (c v)) =
      (2 : ℤ) ^ S.card *
        ((∏ v ∈ S, ext0 (completeFreq S v₀ z v) (c v).1) +
         (∏ v ∈ S, ext0 (completeFreq S v₀ z v) (c v).2)) := by
    intro z
    rw [← prod_add_add_prod_sub]
    have hp1 : ∏ v ∈ S, (S0 (completeFreq S v₀ z v) (c v) + D0 (completeFreq S v₀ z v) (c v)) =
        (2 : ℤ) ^ S.card * ∏ v ∈ S, ext0 (completeFreq S v₀ z v) (c v).1 := by
      have : ∀ v ∈ S, S0 (completeFreq S v₀ z v) (c v) + D0 (completeFreq S v₀ z v) (c v) =
          2 * ext0 (completeFreq S v₀ z v) (c v).1 := fun v _ => by unfold S0 D0; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    have hp2 : ∏ v ∈ S, (S0 (completeFreq S v₀ z v) (c v) - D0 (completeFreq S v₀ z v) (c v)) =
        (2 : ℤ) ^ S.card * ∏ v ∈ S, ext0 (completeFreq S v₀ z v) (c v).2 := by
      have : ∀ v ∈ S, S0 (completeFreq S v₀ z v) (c v) - D0 (completeFreq S v₀ z v) (c v) =
          2 * ext0 (completeFreq S v₀ z v) (c v).2 := fun v _ => by unfold S0 D0; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hp1, hp2, mul_add]
  have h1in : ∀ z : (↥(S.erase v₀) → Vec b),
      ∑ I ∈ S.powerset,
        (1 + (-1 : ℤ) ^ I.card) *
          (∏ v ∈ I, D1 (completeFreq S v₀ z v) (c v)) *
          (∏ v ∈ S \ I, S1 (completeFreq S v₀ z v) (c v)) =
      (2 : ℤ) ^ S.card *
        ((∏ v ∈ S, ext1 (completeFreq S v₀ z v) (c v).2) +
         (∏ v ∈ S, ext1 (completeFreq S v₀ z v) (c v).1)) := by
    intro z
    rw [← prod_add_add_prod_sub]
    have hp1 : ∏ v ∈ S, (S1 (completeFreq S v₀ z v) (c v) + D1 (completeFreq S v₀ z v) (c v)) =
        (2 : ℤ) ^ S.card * ∏ v ∈ S, ext1 (completeFreq S v₀ z v) (c v).2 := by
      have : ∀ v ∈ S, S1 (completeFreq S v₀ z v) (c v) + D1 (completeFreq S v₀ z v) (c v) =
          2 * ext1 (completeFreq S v₀ z v) (c v).2 := fun v _ => by unfold S1 D1; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    have hp2 : ∏ v ∈ S, (S1 (completeFreq S v₀ z v) (c v) - D1 (completeFreq S v₀ z v) (c v)) =
        (2 : ℤ) ^ S.card * ∏ v ∈ S, ext1 (completeFreq S v₀ z v) (c v).1 := by
      have : ∀ v ∈ S, S1 (completeFreq S v₀ z v) (c v) - D1 (completeFreq S v₀ z v) (c v) =
          2 * ext1 (completeFreq S v₀ z v) (c v).1 := fun v _ => by unfold S1 D1; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hp1, hp2, mul_add]
  simp_rw [h0in, h1in]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_ext0_prod_eq S hv₀ (fun v => (c v).1), sum_ext0_prod_eq S hv₀ (fun v => (c v).2),
      sum_ext1_prod_eq S hv₀ (fun v => (c v).2), sum_ext1_prod_eq S hv₀ (fun v => (c v).1)]
  have hpow : (2 : ℤ) ^ ((a + b) * (S.card - 1)) =
      (2 : ℤ) ^ (a * (S.card - 1)) * (2 : ℤ) ^ (b * (S.card - 1)) := by
    rw [add_mul, pow_add]
  unfold hyperE
  rw [constOn_eq_constOn0_add_constOn1 ⟨v₀, hv₀⟩ (fun v => (c v).1),
      constOn_eq_constOn0_add_constOn1 ⟨v₀, hv₀⟩ (fun v => (c v).2), hpow]
  ring

private theorem edgeB_cellToPair {a b : ℕ} (γ₁ γ₂ : Cell a b)
    (x : Vec (cellDim γ₁)) (y : Vec (cellDim γ₂)) :
    (2 : ℤ) ^ (cellDim γ₁) * edgeB (cellToPair γ₁ x) (cellToPair γ₂ y) =
      if h : γ₁ = γ₂ then
        ∑ z : Vec (cellDim γ₁), chi z x * chi z (h ▸ y)
      else 0 := by
  by_cases h : γ₁ = γ₂
  · subst h
    simp only [↓reduceDIte, chi_orthogonality, edgeB, indEq]
    have hinj : cellToPair γ₁ x = cellToPair γ₁ y ↔ x = y := by
      constructor
      · intro heq
        have hsig : (⟨γ₁, x⟩ : Σ γ : Cell a b, Vec (cellDim γ)) = ⟨γ₁, y⟩ :=
          (cellEquiv a b).injective heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      · rintro rfl; rfl
    simp [hinj]
  · simp only [h, ↓reduceDIte, edgeB, indEq]
    have hne : cellToPair γ₁ x ≠ cellToPair γ₂ y := by
      intro heq
      have hsig : (⟨γ₁, x⟩ : Σ γ : Cell a b, Vec (cellDim γ)) = ⟨γ₂, y⟩ :=
        (cellEquiv a b).injective heq
      exact h (congrArg Sigma.fst hsig)
    simp [hne]

private def postCellInd {a b : ℕ} : Cell a b → ℤ
  | .inl h => if h = vecZero a then 1 else 0
  | .inr (.inl h) => if h = vecZero b then 1 else 0
  | .inr (.inr ()) => 0

private lemma postInd_cellToPair {a b : ℕ} (γ : Cell a b) (x : Vec (cellDim γ)) :
    postInd (cellToPair γ x) = postCellInd γ := by
  rcases γ with h | h | ⟨⟩
  · dsimp only [cellDim] at x
    dsimp only [postInd, indEq, cellToPair, postCellInd]
    have hiff : (Sum.inl x : Col a b) = .inl (vecXor x h) ↔ h = vecZero a := by
      simp only [Sum.inl.injEq]
      constructor
      · intro heq
        have := congrArg (vecXor x) heq
        rw [vecXor_self, vecXor_cancel_left] at this; exact this.symm
      · rintro rfl; simp
    by_cases h0 : h = vecZero a
    · rw [ite_eq_left h0, ite_eq_left (hiff.mpr h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun heq => h0 (hiff.mp heq))]
  · dsimp only [cellDim] at x
    dsimp only [postInd, indEq, cellToPair, postCellInd]
    have hiff : (Sum.inr (vecXor x h) : Col a b) = .inr x ↔ h = vecZero b := by
      simp only [Sum.inr.injEq]
      constructor
      · intro heq
        have := congrArg (vecXor x) heq
        rw [vecXor_self, vecXor_cancel_left] at this; exact this
      · rintro rfl; simp
    by_cases h0 : h = vecZero b
    · rw [ite_eq_left h0, ite_eq_left (hiff.mpr h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun heq => h0 (hiff.mp heq))]
  · dsimp only [postInd, indEq, cellToPair, postCellInd]
    cases hε : unpackEps x <;> simp

private lemma postCellInd_nonneg {a b : ℕ} (γ : Cell a b) : 0 ≤ postCellInd γ := by
  rcases γ with h | h | ⟨⟩
  · dsimp only [postCellInd]; split_ifs <;> norm_num
  · dsimp only [postCellInd]; split_ifs <;> norm_num
  · simp [postCellInd]

private def cellColourSum {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) {a b : ℕ}
    (γ : V → Cell a b) : ℤ :=
  ∑ x : (∀ v : V, Vec (cellDim (γ v))),
    colourIntegrand inc P m s t (fun v => cellToPair (γ v) (x v))

private lemma colourSum_eq_sum_cells {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (a b : ℕ) :
    colourSum inc P m s t (Col a b) =
      ∑ γ : V → Cell a b, cellColourSum inc P m s t γ := by
  unfold colourSum cellColourSum
  let e : (Σ γ : V → Cell a b, ∀ v : V, Vec (cellDim (γ v))) ≃ (V → Col a b × Col a b) :=
    { toFun := fun p v => cellToPair (p.1 v) (p.2 v)
      invFun := fun c => ⟨fun v => (pairToCell (c v)).1, fun v => (pairToCell (c v)).2⟩
      left_inv := fun ⟨γ, x⟩ => by
        have hpt : ∀ v, pairToCell (cellToPair (γ v) (x v)) = ⟨γ v, x v⟩ :=
          fun v => (cellEquiv a b).left_inv ⟨γ v, x v⟩
        have hfst : (fun v => (pairToCell (cellToPair (γ v) (x v))).1) = γ :=
          funext fun v => congrArg Sigma.fst (hpt v)
        dsimp only
        refine Sigma.ext hfst ?_
        apply Function.hfunext rfl
        intro v₁ v₂ hv
        have hveq : v₁ = v₂ := eq_of_heq hv
        subst hveq
        exact (Sigma.mk.inj_iff.mp (hpt v₁)).2
      right_inv := fun c => by funext v; exact (cellEquiv a b).right_inv (c v) }
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

private lemma walshNonneg_edgeL_cell {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (s t : V) :
    WalshNonneg (fun x : (∀ v : V, Vec (cellDim (γ v))) =>
      (2 : ℤ) ^ (a + b) * edgeL (cellToPair (γ s) (x s)) (cellToPair (γ t) (x t))) := by
  have heq :
      (fun x : (∀ v : V, Vec (cellDim (γ v))) =>
        (2 : ℤ) ^ (a + b) * edgeL (cellToPair (γ s) (x s)) (cellToPair (γ t) (x t))) =
      (fun x =>
        (2 : ℤ) ^ b * (∑ z : Vec a,
          D0 z (cellToPair (γ s) (x s)) * D0 z (cellToPair (γ t) (x t))) +
        (2 : ℤ) ^ a * (∑ z : Vec b,
          D1 z (cellToPair (γ s) (x s)) * D1 z (cellToPair (γ t) (x t)))) := by
    funext x; exact edgeL_expansion _ _
  rw [heq]
  apply walshNonneg_add
  · apply walshNonneg_smul (pow_nonneg (by norm_num) _)
    apply walshNonneg_sum; intro z _
    exact walshNonneg_mul (walshNonneg_D0_at γ z s) (walshNonneg_D0_at γ z t)
  · apply walshNonneg_smul (pow_nonneg (by norm_num) _)
    apply walshNonneg_sum; intro z _
    exact walshNonneg_mul (walshNonneg_D1_at γ z s) (walshNonneg_D1_at γ z t)

private lemma cellDim_le {a b : ℕ} (γ : Cell a b) : cellDim γ ≤ a + b + 1 := by
  rcases γ with _ | _ | ⟨⟩ <;> simp [cellDim] <;> omega

private def castVec {a b : ℕ} {γ₁ γ₂ : Cell a b} (h : γ₁ = γ₂)
    (z : Vec (cellDim γ₁)) : Vec (cellDim γ₂) :=
  h ▸ z

private lemma chi_cell_cast {a b : ℕ} {γ₁ γ₂ : Cell a b} (h : γ₁ = γ₂)
    (z : Vec (cellDim γ₁)) (y : Vec (cellDim γ₂)) :
    chi z (h ▸ y) = chi (castVec h z) y := by
  cases h; rfl

private lemma walshNonneg_edgeB_cell {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (u v : V) :
    WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
      (2 : ℤ) ^ (a + b + 1) * edgeB (cellToPair (γ u) (x u)) (cellToPair (γ v) (x v))) := by
  have hd : cellDim (γ u) ≤ a + b + 1 := cellDim_le (γ u)
  have hpow : (2 : ℤ) ^ (a + b + 1) = (2 : ℤ) ^ (a + b + 1 - cellDim (γ u)) *
      (2 : ℤ) ^ (cellDim (γ u)) := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  by_cases h : γ u = γ v
  · have hfun :
        (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
          (2 : ℤ) ^ (a + b + 1) * edgeB (cellToPair (γ u) (x u)) (cellToPair (γ v) (x v))) =
        (fun x => (2 : ℤ) ^ (a + b + 1 - cellDim (γ u)) *
          ∑ z : Vec (cellDim (γ u)), chi z (x u) * chi (castVec h z) (x v)) := by
      funext x
      rw [hpow, mul_assoc, edgeB_cellToPair, dite_eq_left h]
      congr 1; apply Finset.sum_congr rfl; intro z _; rw [chi_cell_cast h]
    rw [hfun]
    apply walshNonneg_smul (pow_nonneg (by norm_num) _)
    apply walshNonneg_sum; intro z _
    exact walshNonneg_mul
      (walshNonneg_single_char (r := fun w => cellDim (γ w)) u z)
      (walshNonneg_single_char (r := fun w => cellDim (γ w)) v (castVec h z))
  · have hfun :
        (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
          (2 : ℤ) ^ (a + b + 1) * edgeB (cellToPair (γ u) (x u)) (cellToPair (γ v) (x v))) =
        (fun _ => 0) := by
      funext x
      rw [hpow, mul_assoc, edgeB_cellToPair, dite_eq_right h, mul_zero]
    rw [hfun]
    exact walshNonneg_const (le_refl (0 : ℤ))

/-- Positive integer scaling factor making `hyperK m S` lie in `WalshNonneg`. -/
private def hyperScale {V : Type*} (a b : ℕ) (m : Fin 3) (S : Finset V) : ℤ :=
  match m with
  | 0 => 1
  | 1 => (2 : ℤ) ^ S.card * (2 : ℤ) ^ ((a + b) * (S.card - 1))
  | 2 => ((2 : ℤ) ^ (a + b + 1)) ^ S.card

private lemma hyperScale_pos {V : Type*} (a b : ℕ) (m : Fin 3) (S : Finset V) :
    0 < hyperScale a b m S := by
  fin_cases m <;> unfold hyperScale <;> positivity

private lemma walshNonneg_hyperK_cell {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (γ : V → Cell a b) (m : Fin 3) (S : Finset V) :
    WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
      hyperScale a b m S * hyperK m S (fun w => cellToPair (γ w) (x w))) := by
  fin_cases m
  · simpa [hyperScale, hyperK] using
      walshNonneg_const (V := V) (r := fun w => cellDim (γ w)) (by norm_num : (0 : ℤ) ≤ 1)
  · change WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
      hyperScale a b 1 S * hyperK 1 S (fun w => cellToPair (γ w) (x w)))
    by_cases hS : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hS
      have heq :
          (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
            hyperScale a b 1 S * hyperK 1 S (fun w => cellToPair (γ w) (x w))) =
          (fun x =>
            (2 : ℤ) ^ (b * (S.card - 1)) *
              (∑ z : (↥(S.erase v₀) → Vec a), ∑ I ∈ S.powerset,
                (1 + (-1 : ℤ) ^ I.card) *
                  (∏ v ∈ I, D0 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))) *
                  (∏ v ∈ S \ I, S0 (completeFreq S v₀ z v) (cellToPair (γ v) (x v)))) +
            (2 : ℤ) ^ (a * (S.card - 1)) *
              (∑ z : (↥(S.erase v₀) → Vec b), ∑ I ∈ S.powerset,
                (1 + (-1 : ℤ) ^ I.card) *
                  (∏ v ∈ I, D1 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))) *
                  (∏ v ∈ S \ I, S1 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))))) := by
        funext x; exact hyperE_expansion S hv₀ (fun w => cellToPair (γ w) (x w))
      rw [heq]
      apply walshNonneg_add
      · apply walshNonneg_smul (pow_nonneg (by norm_num) _)
        apply walshNonneg_sum; intro z _
        apply walshNonneg_sum; intro I _
        have hassoc : (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
            (1 + (-1 : ℤ) ^ I.card) *
              (∏ v ∈ I, D0 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))) *
              (∏ v ∈ S \ I, S0 (completeFreq S v₀ z v) (cellToPair (γ v) (x v)))) =
            (fun x => (1 + (-1 : ℤ) ^ I.card) *
              ((∏ v ∈ I, D0 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))) *
               (∏ v ∈ S \ I, S0 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))))) := by
          funext x; ring
        rw [hassoc]
        exact walshNonneg_smul (one_add_neg_one_pow_nonneg I.card)
          (walshNonneg_mul
            (walshNonneg_prod I _ fun v _ => walshNonneg_D0_at γ _ v)
            (walshNonneg_prod (S \ I) _ fun v _ => walshNonneg_S0_at γ _ v))
      · apply walshNonneg_smul (pow_nonneg (by norm_num) _)
        apply walshNonneg_sum; intro z _
        apply walshNonneg_sum; intro I _
        have hassoc : (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
            (1 + (-1 : ℤ) ^ I.card) *
              (∏ v ∈ I, D1 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))) *
              (∏ v ∈ S \ I, S1 (completeFreq S v₀ z v) (cellToPair (γ v) (x v)))) =
            (fun x => (1 + (-1 : ℤ) ^ I.card) *
              ((∏ v ∈ I, D1 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))) *
               (∏ v ∈ S \ I, S1 (completeFreq S v₀ z v) (cellToPair (γ v) (x v))))) := by
          funext x; ring
        rw [hassoc]
        exact walshNonneg_smul (one_add_neg_one_pow_nonneg I.card)
          (walshNonneg_mul
            (walshNonneg_prod I _ fun v _ => walshNonneg_D1_at γ _ v)
            (walshNonneg_prod (S \ I) _ fun v _ => walshNonneg_S1_at γ _ v))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simpa [hyperScale, hyperK, hyperE, constOn] using
        walshNonneg_const (V := V) (r := fun w => cellDim (γ w)) (by norm_num : (0 : ℤ) ≤ 2)
  · change WalshNonneg (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
      hyperScale a b 2 S * hyperK 2 S (fun w => cellToPair (γ w) (x w)))
    by_cases hS : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hS
      have hprod_eq : ∀ x : (∀ w : V, Vec (cellDim (γ w))),
          hyperB S (fun w => cellToPair (γ w) (x w)) =
          ∏ v ∈ S, edgeB (cellToPair (γ v₀) (x v₀)) (cellToPair (γ v) (x v)) := by
        intro x
        unfold hyperB constOn edgeB indEq
        by_cases hconst : ∀ u ∈ S, ∀ v ∈ S,
            cellToPair (γ u) (x u) = cellToPair (γ v) (x v)
        · rw [ite_eq_left hconst]
          symm; apply Finset.prod_eq_one; intro v hv
          exact ite_eq_left (hconst v₀ hv₀ v hv)
        · rw [ite_eq_right hconst]
          have hne : ∃ v ∈ S, cellToPair (γ v₀) (x v₀) ≠ cellToPair (γ v) (x v) := by
            by_contra hall; push Not at hall
            exact hconst fun u hu v hv => (hall u hu).symm.trans (hall v hv)
          obtain ⟨v, hv, hneq⟩ := hne
          symm; apply Finset.prod_eq_zero hv; exact ite_eq_right hneq
      have heq :
          (fun x : (∀ w : V, Vec (cellDim (γ w))) =>
            hyperScale a b 2 S * hyperK 2 S (fun w => cellToPair (γ w) (x w))) =
          (fun x => ∏ v ∈ S,
            ((2 : ℤ) ^ (a + b + 1) * edgeB (cellToPair (γ v₀) (x v₀)) (cellToPair (γ v) (x v)))) := by
        funext x
        change ((2 : ℤ) ^ (a + b + 1)) ^ S.card * hyperB S (fun w => cellToPair (γ w) (x w)) = _
        rw [hprod_eq x, Finset.prod_mul_distrib, Finset.prod_const]
      rw [heq]
      exact walshNonneg_prod S _ fun v _ => walshNonneg_edgeB_cell γ v₀ v
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simpa [hyperScale, hyperK, hyperB, constOn] using
        walshNonneg_const (V := V) (r := fun w => cellDim (γ w)) (by norm_num : (0 : ℤ) ≤ 1)

private lemma cellColourSum_nonneg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) {a b : ℕ}
    (γ : V → Cell a b) :
    0 ≤ cellColourSum inc P m s t γ := by
  set scale : ℤ := (2 : ℤ) ^ (a + b) * ∏ e : E, hyperScale a b (m e) (inc e)
  have hscale_pos : 0 < scale := by
    apply mul_pos (by positivity)
    exact Finset.prod_pos fun e _ => hyperScale_pos a b (m e) (inc e)
  suffices h : 0 ≤ scale * cellColourSum inc P m s t γ from
    nonneg_of_mul_nonneg_right h hscale_pos
  unfold cellColourSum
  rw [Finset.mul_sum]
  have hrewrite :
      (fun x : (∀ v : V, Vec (cellDim (γ v))) =>
        scale * colourIntegrand inc P m s t (fun v => cellToPair (γ v) (x v))) =
      (fun x =>
        (∏ v ∈ P, postCellInd (γ v)) *
        (((2 : ℤ) ^ (a + b) * edgeL (cellToPair (γ s) (x s)) (cellToPair (γ t) (x t))) *
         (∏ e : E, hyperScale a b (m e) (inc e) *
            hyperK (m e) (inc e) (fun v => cellToPair (γ v) (x v))))) := by
    funext x
    unfold colourIntegrand
    have hpost : ∏ v ∈ P, postInd (cellToPair (γ v) (x v)) = ∏ v ∈ P, postCellInd (γ v) :=
      Finset.prod_congr rfl fun v _ => postInd_cellToPair (γ v) (x v)
    rw [hpost, Finset.prod_mul_distrib]
    dsimp only [scale]; ring
  have hwn : WalshNonneg (fun x : (∀ v : V, Vec (cellDim (γ v))) =>
      scale * colourIntegrand inc P m s t (fun v => cellToPair (γ v) (x v))) := by
    rw [hrewrite]
    apply walshNonneg_smul (Finset.prod_nonneg fun v _ => postCellInd_nonneg (γ v))
    exact walshNonneg_mul (walshNonneg_edgeL_cell γ s t)
      (walshNonneg_prod Finset.univ _ fun e _ => walshNonneg_hyperK_cell γ (m e) (inc e))
  exact walshNonneg_sum_nonneg hwn

private theorem potts_bunkbed_class_nonneg {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (a b : ℕ) :
    0 ≤ signedClassSum inc P m s t (2 ^ a + 2 ^ b) := by
  have hcol : 0 ≤ colourSum inc P m s t (Col a b) := by
    rw [colourSum_eq_sum_cells]
    exact Finset.sum_nonneg fun γ _ => cellColourSum_nonneg inc P m s t γ
  have hid := colour_sum_identity inc P m s t (Col a b)
  rw [card_Col] at hid
  have hq_nonneg : (0 : ℤ) ≤ (2 ^ a + 2 ^ b : ℕ) := Nat.cast_nonneg _
  have hq1_pos : (0 : ℤ) < 2 * (((2 ^ a + 2 ^ b : ℕ) : ℤ) - 1) := by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  have hrhs : 0 ≤ 2 * (((2 ^ a + 2 ^ b : ℕ) : ℤ) - 1) *
      signedClassSum inc P m s t (2 ^ a + 2 ^ b) := by
    rw [← hid]; exact mul_nonneg hq_nonneg hcol
  exact nonneg_of_mul_nonneg_right hrhs hq1_pos

end TwoBlockCells

section Strictness

private lemma unmarked_of_reachable {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} (h1 : ¬isMarked inc P m C₁)
    (hreach : (reducedGraph inc P m).Reachable C₁ C₂) :
    ¬isMarked inc P m C₂ := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact h1
  | cons hadj _ ih => exact ih hadj.2.2.1

private def rigidFactor {V E Q : Type*} [Fintype E] [DecidableEq Q]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (c : V → Q × Q) : ℤ :=
  (∏ v ∈ P, postInd (c v)) *
  (∏ e : E, if m e = 2 then hyperB (inc e) c else 1)

private lemma double_eq_of_rigidFactor_ne_zero {V E Q : Type*} [Fintype E] [DecidableEq Q]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (c : V → Q × Q)
    (hr : rigidFactor inc P m c ≠ 0)
    {u v : V} (hreach : (doubleGraph inc m).Reachable u v) : c u = c v := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases hadj with ⟨_, e, hm, ha, hb⟩
    have hprod_ne : (∏ e' : E, if m e' = 2 then hyperB (inc e') c else 1) ≠ 0 :=
      right_ne_zero_of_mul hr
    have he_ne : (if m e = 2 then hyperB (inc e) c else 1) ≠ 0 :=
      fun hz => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ e) hz)
    have hB : hyperB (inc e) c ≠ 0 := by simpa [hm] using he_ne
    have hab : c a = c b := by
      unfold hyperB constOn at hB
      by_cases hc : ∀ x ∈ inc e, ∀ y ∈ inc e, c x = c y
      · exact hc a ha b hb
      · exact absurd (ite_eq_right hc) hB
    exact hab.trans ih

private lemma eq_layers_of_marked {V E Q : Type*} [Fintype E] [DecidableEq Q]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (c : V → Q × Q)
    (hr : rigidFactor inc P m c ≠ 0)
    {u : V} (hmark : isMarked inc P m (compOf inc m u)) : (c u).1 = (c u).2 := by
  obtain ⟨w, hwP, hcomp⟩ := hmark
  have hreach : (doubleGraph inc m).Reachable w u := SimpleGraph.ConnectedComponent.exact hcomp
  have hcw : c w = c u := double_eq_of_rigidFactor_ne_zero inc P m c hr hreach
  have hp_ne : (∏ v ∈ P, postInd (c v)) ≠ 0 := left_ne_zero_of_mul hr
  have hw_ne : postInd (c w) ≠ 0 := fun hz => hp_ne (Finset.prod_eq_zero hwP hz)
  have hweq : (c w).1 = (c w).2 := by
    by_contra hne; exact hw_ne (by simp [postInd, indEq, hne])
  rw [← hcw]; exact hweq

private lemma colourIntegrand_eq_rigid_mul {V E Q : Type*} [Fintype V] [Fintype E] [DecidableEq Q]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (c : V → Q × Q) :
    colourIntegrand inc P m s t c =
      edgeL (c s) (c t) * rigidFactor inc P m c *
      (∏ e : E, if m e = 1 then hyperE (inc e) c else 1) := by
  unfold colourIntegrand rigidFactor
  have hsplit :
      (∏ e : E, hyperK (m e) (inc e) c) =
      (∏ e : E, if m e = 2 then hyperB (inc e) c else 1) *
      (∏ e : E, if m e = 1 then hyperE (inc e) c else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    have haux : ∀ k : Fin 3, hyperK k (inc e) c =
        (if k = 2 then hyperB (inc e) c else 1) * (if k = 1 then hyperE (inc e) c else 1) := by
      intro k; fin_cases k <;> simp [hyperK]
    exact haux (m e)
  rw [hsplit]; ring

/-- Necessity direction of class strictness. -/
private lemma class_pos_imp_survives {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (a b : ℕ)
    (hpos : 0 < signedClassSum inc P m s t (2 ^ a + 2 ^ b)) :
    survivesAndConnected inc P m s t := by
  classical
  have hcol_pos : 0 < colourSum inc P m s t (Col a b) := by
    have hid := colour_sum_identity inc P m s t (Col a b)
    rw [card_Col] at hid
    have hq1 : (0 : ℤ) < 2 * (((2 ^ a + 2 ^ b : ℕ) : ℤ) - 1) := by
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    have hrhs : 0 < ((2 ^ a + 2 ^ b : ℕ) : ℤ) * colourSum inc P m s t (Col a b) := by
      rw [hid]; exact mul_pos hq1 hpos
    exact pos_of_mul_pos_right hrhs (by positivity)
  have hns : ¬isMarked inc P m (compOf inc m s) := by
    intro hs
    have hzero : colourSum inc P m s t (Col a b) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      rw [colourIntegrand_eq_rigid_mul]
      by_cases hr : rigidFactor inc P m c = 0
      · simp [hr]
      · simp [edgeL_zero_left (c s) (c t) (eq_layers_of_marked inc P m c hr hs)]
    linarith
  have hnt : ¬isMarked inc P m (compOf inc m t) := by
    intro ht
    have hzero : colourSum inc P m s t (Col a b) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      rw [colourIntegrand_eq_rigid_mul]
      by_cases hr : rigidFactor inc P m c = 0
      · simp [hr]
      · simp [edgeL_zero_right (c s) (c t) (eq_layers_of_marked inc P m c hr ht)]
    linarith
  refine ⟨hns, hnt, ?_⟩
  by_contra hnr
  let inS (v : V) : Prop := (reducedGraph inc P m).Reachable (compOf inc m s) (compOf inc m v)
  let swapOnS (c : V → Col a b × Col a b) : V → Col a b × Col a b :=
    fun v => if inS v then ((c v).2, (c v).1) else c v
  have hinv : ∀ c, swapOnS (swapOnS c) = c := by
    intro c; funext v; by_cases hv : inS v <;> simp [swapOnS, hv]
  have hrigid_eq : ∀ c, rigidFactor inc P m (swapOnS c) = rigidFactor inc P m c := by
    intro c
    unfold rigidFactor
    congr 1
    · apply Finset.prod_congr rfl; intro v hv
      have hm : isMarked inc P m (compOf inc m v) := ⟨v, hv, rfl⟩
      have hn : ¬inS v := fun h => unmarked_of_reachable inc P m hns h hm
      simp [swapOnS, hn]
    · apply Finset.prod_congr rfl; intro e _
      by_cases hm : m e = 2
      · simp only [hm, ↓reduceIte]
        by_cases hne : (inc e).Nonempty
        · obtain ⟨u₀, hu₀⟩ := hne
          have hsame : ∀ v ∈ inc e, inS v ↔ inS u₀ := by
            intro v hv
            have hcomp : compOf inc m v = compOf inc m u₀ := by
              by_cases hvu : v = u₀
              · subst hvu; rfl
              · exact SimpleGraph.ConnectedComponent.sound
                  (SimpleGraph.Adj.reachable ⟨hvu, e, hm, hv, hu₀⟩)
            simp [inS, hcomp]
          by_cases hu : inS u₀
          · have hcongr : ∀ v ∈ inc e, swapOnS c v = ((c v).2, (c v).1) :=
              fun v hv => by simp [swapOnS, (hsame v hv).mpr hu]
            have h1 : hyperB (inc e) (swapOnS c) =
                hyperB (inc e) (fun v => ((c v).2, (c v).1)) := by
              unfold hyperB constOn
              have hiff : (∀ u ∈ inc e, ∀ v ∈ inc e, swapOnS c u = swapOnS c v) ↔
                  (∀ u ∈ inc e, ∀ v ∈ inc e, ((c u).2, (c u).1) = ((c v).2, (c v).1)) := by
                constructor <;> intro h u hu' v hv'
                · rw [← hcongr u hu', ← hcongr v hv']; exact h u hu' v hv'
                · rw [hcongr u hu', hcongr v hv']; exact h u hu' v hv'
              simp [hiff]
            rw [h1, hyperB_swap_all]
          · have hcongr : ∀ v ∈ inc e, swapOnS c v = c v :=
              fun v hv => by simp [swapOnS, show ¬inS v from fun h => hu ((hsame v hv).mp h)]
            unfold hyperB constOn
            have hiff : (∀ u ∈ inc e, ∀ v ∈ inc e, swapOnS c u = swapOnS c v) ↔
                (∀ u ∈ inc e, ∀ v ∈ inc e, c u = c v) := by
              constructor <;> intro h u hu' v hv'
              · rw [← hcongr u hu', ← hcongr v hv']; exact h u hu' v hv'
              · rw [hcongr u hu', hcongr v hv']; exact h u hu' v hv'
            simp [hiff]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne, hyperB, constOn]
      · simp [hm]
  have hneg : ∀ c, colourIntegrand inc P m s t (swapOnS c) = -colourIntegrand inc P m s t c := by
    intro c
    rw [colourIntegrand_eq_rigid_mul, colourIntegrand_eq_rigid_mul, hrigid_eq]
    by_cases hr : rigidFactor inc P m c = 0
    · simp [hr]
    · have hsing :
          (∏ e : E, if m e = 1 then hyperE (inc e) (swapOnS c) else 1) =
          (∏ e : E, if m e = 1 then hyperE (inc e) c else 1) := by
        apply Finset.prod_congr rfl; intro e _
        by_cases hm : m e = 1
        · simp only [hm, ↓reduceIte]
          by_cases hex : ∃ u ∈ inc e, inS u
          · obtain ⟨u, hu, huS⟩ := hex
            have hcongr : ∀ v ∈ inc e, swapOnS c v = ((c v).2, (c v).1) := by
              intro v hv
              by_cases hvS : inS v
              · simp [swapOnS, hvS]
              · have hmv : isMarked inc P m (compOf inc m v) := by
                  by_contra hnmv
                  apply hvS
                  have hne : compOf inc m u ≠ compOf inc m v :=
                    fun heq => hvS (by simp [inS, ← heq, huS])
                  have hnmu : ¬isMarked inc P m (compOf inc m u) :=
                    unmarked_of_reachable inc P m hns huS
                  have hadj : (reducedGraph inc P m).Adj (compOf inc m u) (compOf inc m v) :=
                    ⟨hne, hnmu, hnmv, e, hm, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
                  exact huS.trans hadj.reachable
                have hlay := eq_layers_of_marked inc P m c hr hmv
                simp only [swapOnS, hvS, ↓reduceIte]
                exact Prod.ext hlay hlay.symm
            have h1 : hyperE (inc e) (swapOnS c) =
                hyperE (inc e) (fun v => ((c v).2, (c v).1)) := by
              unfold hyperE constOn
              have hiff1 : (∀ x ∈ inc e, ∀ y ∈ inc e, (swapOnS c x).1 = (swapOnS c y).1) ↔
                  (∀ x ∈ inc e, ∀ y ∈ inc e, (c x).2 = (c y).2) := by
                constructor <;> intro h x hx y hy
                · have := h x hx y hy; rw [hcongr x hx, hcongr y hy] at this; exact this
                · rw [hcongr x hx, hcongr y hy]; exact h x hx y hy
              have hiff2 : (∀ x ∈ inc e, ∀ y ∈ inc e, (swapOnS c x).2 = (swapOnS c y).2) ↔
                  (∀ x ∈ inc e, ∀ y ∈ inc e, (c x).1 = (c y).1) := by
                constructor <;> intro h x hx y hy
                · have := h x hx y hy; rw [hcongr x hx, hcongr y hy] at this; exact this
                · rw [hcongr x hx, hcongr y hy]; exact h x hx y hy
              congr 1
              · by_cases h : ∀ x ∈ inc e, ∀ y ∈ inc e, (c x).2 = (c y).2
                · rw [ite_eq_left (hiff1.mpr h), ite_eq_left h]
                · rw [ite_eq_right (fun h' => h (hiff1.mp h')), ite_eq_right h]
              · by_cases h : ∀ x ∈ inc e, ∀ y ∈ inc e, (c x).1 = (c y).1
                · rw [ite_eq_left (hiff2.mpr h), ite_eq_left h]
                · rw [ite_eq_right (fun h' => h (hiff2.mp h')), ite_eq_right h]
            rw [h1, hyperE_swap_all]
          · push Not at hex
            have hcongr : ∀ v ∈ inc e, swapOnS c v = c v :=
              fun v hv => by simp [swapOnS, hex v hv]
            unfold hyperE constOn
            have hiff1 : (∀ x ∈ inc e, ∀ y ∈ inc e, (swapOnS c x).1 = (swapOnS c y).1) ↔
                (∀ x ∈ inc e, ∀ y ∈ inc e, (c x).1 = (c y).1) := by
              constructor <;> intro h x hx y hy
              · have := h x hx y hy; rw [hcongr x hx, hcongr y hy] at this; exact this
              · rw [hcongr x hx, hcongr y hy]; exact h x hx y hy
            have hiff2 : (∀ x ∈ inc e, ∀ y ∈ inc e, (swapOnS c x).2 = (swapOnS c y).2) ↔
                (∀ x ∈ inc e, ∀ y ∈ inc e, (c x).2 = (c y).2) := by
              constructor <;> intro h x hx y hy
              · have := h x hx y hy; rw [hcongr x hx, hcongr y hy] at this; exact this
              · rw [hcongr x hx, hcongr y hy]; exact h x hx y hy
            congr 1
            · by_cases h : ∀ x ∈ inc e, ∀ y ∈ inc e, (c x).1 = (c y).1
              · rw [ite_eq_left (hiff1.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun h' => h (hiff1.mp h')), ite_eq_right h]
            · by_cases h : ∀ x ∈ inc e, ∀ y ∈ inc e, (c x).2 = (c y).2
              · rw [ite_eq_left (hiff2.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun h' => h (hiff2.mp h')), ite_eq_right h]
        · simp [hm]
      rw [hsing]
      have hs_in : inS s := SimpleGraph.Reachable.refl _
      have ht_out : ¬inS t := hnr
      simp only [swapOnS, hs_in, ht_out, ↓reduceIte, edgeL_swap_left]
      ring
  have hswap_sum : colourSum inc P m s t (Col a b) = -colourSum inc P m s t (Col a b) := by
    unfold colourSum
    conv_lhs =>
      rw [show (∑ c : V → Col a b × Col a b, colourIntegrand inc P m s t c) =
          ∑ c : V → Col a b × Col a b, colourIntegrand inc P m s t (swapOnS c) by
        apply Finset.sum_equiv
          { toFun := swapOnS, invFun := swapOnS, left_inv := hinv, right_inv := hinv }
        · intro _; simp
        · intro c _; exact congrArg (colourIntegrand inc P m s t) (hinv c).symm]
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- A walk is shortest if no walk between the same endpoints has strictly smaller length. -/
private def IsShortestWalk {α : Type*} {G : SimpleGraph α} {u v : α} (w : G.Walk u v) : Prop :=
  ∀ w' : G.Walk u v, w.length ≤ w'.length

private lemma exists_shortest_walk {α : Type*} {G : SimpleGraph α} {u v : α}
    (h : G.Reachable u v) : ∃ w : G.Walk u v, IsShortestWalk w := by
  classical
  have hex : ∃ n : ℕ, ∃ w : G.Walk u v, w.length = n := by
    obtain ⟨w⟩ := h; exact ⟨w.length, w, rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  refine ⟨w, fun w' => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨w', rfl⟩

private lemma shortest_tail {α : Type*} {G : SimpleGraph α} {a b c : α}
    (h : G.Adj a b) (w' : G.Walk b c) (hs : IsShortestWalk (SimpleGraph.Walk.cons h w')) :
    IsShortestWalk w' := by
  intro w2
  have hle := hs (SimpleGraph.Walk.cons h w2)
  simp only [SimpleGraph.Walk.length_cons] at hle
  omega

private lemma shortest_head_not_mem_tail {α : Type*} {G : SimpleGraph α} {a b c : α}
    (h : G.Adj a b) (w' : G.Walk b c) (hs : IsShortestWalk (SimpleGraph.Walk.cons h w')) :
    a ∉ w'.support := by
  classical
  intro ha
  have hle := hs (w'.dropUntil a ha)
  have hlt : (w'.dropUntil a ha).length ≤ w'.length := SimpleGraph.Walk.length_dropUntil_le_length w' ha
  simp only [SimpleGraph.Walk.length_cons] at hle
  omega

private lemma walk_length_pos_of_ne {α : Type*} {G : SimpleGraph α} {u v : α}
    (w : G.Walk u v) (hne : u ≠ v) : 0 < w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

private lemma shortest_no_shortcut {α : Type*} {G : SimpleGraph α} {a b c : α}
    (h : G.Adj a b) (w' : G.Walk b c) (hs : IsShortestWalk (SimpleGraph.Walk.cons h w'))
    {d : α} (hd : d ∈ w'.support) (hdb : d ≠ b) : ¬G.Adj a d := by
  classical
  intro had
  have htake_pos : 0 < (w'.takeUntil d hd).length :=
    walk_length_pos_of_ne (w'.takeUntil d hd) hdb.symm
  have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec w' hd)
  rw [SimpleGraph.Walk.length_append] at hsum
  have hle := hs (SimpleGraph.Walk.cons had (w'.dropUntil d hd))
  simp only [SimpleGraph.Walk.length_cons] at hle
  omega

/-- Choose a single `m e = 1` hyperedge and two vertices in it realising a reduced-graph edge. -/
private noncomputable def chooseEdgeData {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} (h : (reducedGraph inc P m).Adj C₁ C₂) :
    {d : E × V × V // m d.1 = 1 ∧ d.2.1 ∈ inc d.1 ∧ d.2.2 ∈ inc d.1 ∧
      compOf inc m d.2.1 = C₁ ∧ compOf inc m d.2.2 = C₂} :=
  let e := Classical.choose h.2.2.2
  let he := Classical.choose_spec h.2.2.2
  let u := Classical.choose he.2.1
  let hu := Classical.choose_spec he.2.1
  let v := Classical.choose he.2.2
  let hv := Classical.choose_spec he.2.2
  ⟨(e, u, v), he.1, hu.1, hv.1, hu.2, hv.2⟩

/-- Lift a shortest walk in `reducedGraph` to a list of `(e, u, v)` hyperedge steps. -/
private noncomputable def walkLiftList {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} : (reducedGraph inc P m).Walk C₁ C₂ → List (E × V × V)
  | .nil => []
  | .cons h w' => (chooseEdgeData inc P m h).1 :: walkLiftList inc P m w'

private lemma walkLiftList_props {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} (w : (reducedGraph inc P m).Walk C₁ C₂)
    {d : E × V × V} (hd : d ∈ walkLiftList inc P m w) :
    m d.1 = 1 ∧ d.2.1 ∈ inc d.1 ∧ d.2.2 ∈ inc d.1 ∧
    compOf inc m d.2.1 ∈ w.support ∧ compOf inc m d.2.2 ∈ w.support ∧
    compOf inc m d.2.1 ≠ compOf inc m d.2.2 := by
  induction w with
  | nil => simp [walkLiftList] at hd
  | @cons a b c h w' ih =>
    simp only [walkLiftList, List.mem_cons] at hd
    rcases hd with rfl | htail
    · have hp := (chooseEdgeData inc P m h).2
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_, ?_⟩
      · rw [hp.2.2.2.1]; simp
      · rw [hp.2.2.2.2]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')
      · rw [hp.2.2.2.1, hp.2.2.2.2]; exact h.1
    · rcases ih htail with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4, List.mem_cons_of_mem _ h5, h6⟩

private lemma walkLiftList_second_ne_start {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} (w : (reducedGraph inc P m).Walk C₁ C₂)
    (hs : IsShortestWalk w)
    {d : E × V × V} (hd : d ∈ walkLiftList inc P m w) :
    compOf inc m d.2.2 ≠ C₁ := by
  induction w with
  | nil => simp [walkLiftList] at hd
  | @cons a b c h w' ih =>
    simp only [walkLiftList, List.mem_cons] at hd
    rcases hd with rfl | htail
    · have hp := (chooseEdgeData inc P m h).2
      rw [hp.2.2.2.2]; exact h.1.symm
    · have hmem := (walkLiftList_props inc P m w' htail).2.2.2.2.1
      intro heq
      rw [heq] at hmem
      exact shortest_head_not_mem_tail h w' hs hmem

private lemma walkLiftList_nodup_edges {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} (w : (reducedGraph inc P m).Walk C₁ C₂)
    (hs : IsShortestWalk w) :
    ((walkLiftList inc P m w).map Prod.fst).Nodup := by
  classical
  induction w with
  | nil => simp [walkLiftList]
  | @cons a b c h w' ih =>
    have hs' := shortest_tail h w' hs
    simp only [walkLiftList, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hs'⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨d, hd, hde⟩ := hmem
    have hp0 := (chooseEdgeData inc P m h).2
    have hpd := walkLiftList_props inc P m w' hd
    have hd2_ne_b : compOf inc m d.2.2 ≠ b := walkLiftList_second_ne_start inc P m w' hs' hd
    have hd2_ne_a : compOf inc m d.2.2 ≠ a := fun heq =>
      shortest_head_not_mem_tail h w' hs (heq ▸ hpd.2.2.2.2.1)
    have hnm_a : ¬isMarked inc P m a := h.2.1
    have hnm_d2 : ¬isMarked inc P m (compOf inc m d.2.2) :=
      unmarked_of_reachable inc P m h.2.2.1 (w'.takeUntil _ hpd.2.2.2.2.1).reachable
    have hadj : (reducedGraph inc P m).Adj a (compOf inc m d.2.2) :=
      ⟨hd2_ne_a.symm, hnm_a, hnm_d2, d.1, hpd.1,
        ⟨(chooseEdgeData inc P m h).1.2.1, hde ▸ hp0.2.1, hp0.2.2.2.1⟩,
        ⟨d.2.2, hpd.2.2.1, rfl⟩⟩
    exact shortest_no_shortcut h w' hs hpd.2.2.2.2.1 hd2_ne_b hadj

private lemma walkLiftList_prod_sign {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3)
    {C₁ C₂ : Comp inc m} (w : (reducedGraph inc P m).Walk C₁ C₂)
    (f : Comp inc m → ℤ) (hf : ∀ C, f C * f C = 1) :
    ((walkLiftList inc P m w).map fun d =>
        f (compOf inc m d.2.1) * f (compOf inc m d.2.2)).prod = f C₁ * f C₂ := by
  induction w with
  | nil => simp [walkLiftList, hf]
  | @cons a b c h w' ih =>
    simp only [walkLiftList, List.map_cons, List.prod_cons, ih]
    have hp := (chooseEdgeData inc P m h).2
    rw [hp.2.2.2.1, hp.2.2.2.2]
    calc (f a * f b) * (f b * f c) = f a * (f b * f b) * f c := by ring
      _ = f a * 1 * f c := by rw [hf b]
      _ = f a * f c := by ring

/-- Sufficiency direction of class strictness for multi-hypergraphs. -/
private lemma survives_imp_class_pos {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (a b : ℕ)
    (hsurv : survivesAndConnected inc P m s t) :
    0 < signedClassSum inc P m s t (2 ^ a + 2 ^ b) := by
  classical
  let _ : Fintype (Comp inc m) := Fintype.ofFinite _
  rcases hsurv with ⟨hns, _, hreach⟩
  obtain ⟨w, hshort⟩ := exists_shortest_walk hreach
  let liftL := walkLiftList inc P m w
  have hnodup : (liftL.map Prod.fst).Nodup := walkLiftList_nodup_edges inc P m w hshort
  let pathEdges : Finset E := (liftL.map Prod.fst).toFinset
  let singles : Finset E := Finset.univ.filter fun e => m e = 1
  let nonEmptySingles : Finset E := singles.filter fun e => (inc e).Nonempty
  -- Cell assignment: mixed along `w`, class-0 `h = 0` elsewhere.
  let γ₀ : Comp inc m → Cell a b :=
    fun C => if C ∈ w.support then .inr (.inr ()) else .inl (vecZero a)
  let γV : V → Cell a b := fun v => γ₀ (compOf inc m v)
  suffices hcol : 0 < cellColourSum inc P m s t γV by
    have hsum : cellColourSum inc P m s t γV ≤ colourSum inc P m s t (Col a b) := by
      rw [colourSum_eq_sum_cells]
      exact Finset.single_le_sum (fun γ _ => cellColourSum_nonneg inc P m s t γ) (Finset.mem_univ γV)
    have hcol_pos : 0 < colourSum inc P m s t (Col a b) := lt_of_lt_of_le hcol hsum
    have hid := colour_sum_identity inc P m s t (Col a b)
    rw [card_Col] at hid
    have hq_pos : (0 : ℤ) < (2 ^ a + 2 ^ b : ℕ) := by positivity
    have hq1_pos : (0 : ℤ) < 2 * (((2 ^ a + 2 ^ b : ℕ) : ℤ) - 1) := by
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    have hrhs : 0 < 2 * (((2 ^ a + 2 ^ b : ℕ) : ℤ) - 1) *
        signedClassSum inc P m s t (2 ^ a + 2 ^ b) := by
      rw [← hid]; exact mul_pos hq_pos hcol_pos
    exact pos_of_mul_pos_right hrhs (le_of_lt hq1_pos)
  -- Helper pair map on `Comp inc m`.
  let pairC (y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C))) (C : Comp inc m) : Col a b × Col a b :=
    cellToPair (γ₀ C) (y C)
  let reducedIntegrand (y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C))) : ℤ :=
    edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
      ∏ e ∈ singles, hyperE (inc e) (fun v => pairC y (compOf inc m v))
  have hcollapse : cellColourSum inc P m s t γV =
      ∑ y : (∀ C : Comp inc m, Vec (cellDim (γ₀ C))), reducedIntegrand y := by
    unfold cellColourSum
    let embed (y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C))) : ∀ v : V, Vec (cellDim (γV v)) :=
      fun v => y (compOf inc m v)
    have hembed_inj : Function.Injective embed := by
      intro y₁ y₂ h; funext C; refine C.ind fun v => congrFun h v
    have hvanish : ∀ x : (∀ v : V, Vec (cellDim (γV v))),
        x ∉ Finset.univ.image embed →
        colourIntegrand inc P m s t (fun v => cellToPair (γV v) (x v)) = 0 := by
      intro x hx
      rw [colourIntegrand_eq_rigid_mul]
      have hr : rigidFactor inc P m (fun v => cellToPair (γV v) (x v)) = 0 := by
        by_contra hne
        apply hx
        rw [Finset.mem_image]
        have hconst : ∀ u v : V, (doubleGraph inc m).Reachable u v →
            cellToPair (γV u) (x u) = cellToPair (γV v) (x v) :=
          fun u v h => double_eq_of_rigidFactor_ne_zero inc P m _ hne h
        have hconst_x : ∀ u v : V, compOf inc m u = compOf inc m v → HEq (x u) (x v) := by
          intro u v hcomp
          have hr' : (doubleGraph inc m).Reachable u v := SimpleGraph.ConnectedComponent.exact hcomp
          have hsig : (⟨γV u, x u⟩ : Σ γ : Cell a b, Vec (cellDim γ)) = ⟨γV v, x v⟩ :=
            (cellEquiv a b).injective (hconst u v hr')
          exact (Sigma.mk.inj_iff.mp hsig).2
        let rep (C : Comp inc m) : V := Classical.choose C.exists_rep
        have hrep_eq : ∀ C : Comp inc m, compOf inc m (rep C) = C :=
          fun C => Classical.choose_spec C.exists_rep
        let y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C)) := fun C =>
          cast (congrArg (fun C' => Vec (cellDim (γ₀ C'))) (hrep_eq C)) (x (rep C))
        refine ⟨y, Finset.mem_univ _, ?_⟩
        funext v
        apply eq_of_heq
        have h1 : HEq (y (compOf inc m v)) (x (rep (compOf inc m v))) := cast_heq _ _
        have h2 : HEq (x (rep (compOf inc m v))) (x v) :=
          hconst_x (rep (compOf inc m v)) v (hrep_eq (compOf inc m v))
        exact h1.trans h2
      simp [hr]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))
          (fun x _ hx => hvanish x hx)]
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => hembed_inj h)]
    apply Finset.sum_congr rfl; intro y _
    rw [colourIntegrand_eq_rigid_mul]
    have hpost : ∏ v ∈ P, postInd (pairC y (compOf inc m v)) = 1 := by
      apply Finset.prod_eq_one; intro v hv
      have hm : isMarked inc P m (compOf inc m v) := ⟨v, hv, rfl⟩
      have hnot : compOf inc m v ∉ w.support :=
        fun hmem => unmarked_of_reachable inc P m hns (w.takeUntil _ hmem).reachable hm
      rw [postInd_cellToPair]; simp [γ₀, hnot, postCellInd]
    have hdouble :
        ∏ e : E, (if m e = 2 then hyperB (inc e) (fun v => pairC y (compOf inc m v)) else 1) = 1 := by
      apply Finset.prod_eq_one; intro e _
      by_cases hm : m e = 2
      · simp only [hm, ↓reduceIte]
        unfold hyperB constOn
        refine ite_eq_left fun u hu v hv => ?_
        by_cases huv : u = v
        · subst huv; rfl
        · have hc : compOf inc m u = compOf inc m v :=
            SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨huv, e, hm, hu, hv⟩)
          dsimp only; rw [hc]
      · simp [hm]
    have hsing :
        ∏ e : E, (if m e = 1 then hyperE (inc e) (fun v => pairC y (compOf inc m v)) else 1) =
        ∏ e ∈ singles, hyperE (inc e) (fun v => pairC y (compOf inc m v)) := by
      rw [← Finset.prod_filter]
    change edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
        ((∏ v ∈ P, postInd (pairC y (compOf inc m v))) *
         (∏ e : E, if m e = 2 then hyperB (inc e) (fun v => pairC y (compOf inc m v)) else 1)) *
        (∏ e : E, if m e = 1 then hyperE (inc e) (fun v => pairC y (compOf inc m v)) else 1) =
      reducedIntegrand y
    rw [hpost, hdouble, hsing]; simp [reducedIntegrand]
  rw [hcollapse]
  -- Split off empty single hyperedges (each contributes constant factor `2 > 0`).
  have hsing_split : ∀ y,
      ∏ e ∈ singles, hyperE (inc e) (fun v => pairC y (compOf inc m v)) =
      (2 : ℤ) ^ (singles \ nonEmptySingles).card *
        ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v)) := by
    intro y
    have hsub : nonEmptySingles ⊆ singles := Finset.filter_subset _ _
    have hunion : singles = (singles \ nonEmptySingles) ∪ nonEmptySingles :=
      (Finset.sdiff_union_of_subset hsub).symm
    conv_lhs => rw [hunion]
    rw [Finset.prod_union disjoint_sdiff_self_left]
    congr 1
    have hempty : ∀ e ∈ singles \ nonEmptySingles,
        hyperE (inc e) (fun v => pairC y (compOf inc m v)) = 2 := by
      intro e he
      have ⟨hs1, hne⟩ := Finset.mem_sdiff.mp he
      have hne' : ¬(inc e).Nonempty := fun h => hne (Finset.mem_filter.mpr ⟨hs1, h⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp hne']; simp [hyperE, constOn]
    rw [Finset.prod_congr rfl hempty, Finset.prod_const]
  -- Scale and expand `L` and every nonempty single hyperedge `e ∈ nonEmptySingles`.
  let baseVert (e : nonEmptySingles) : V :=
    Classical.choose (Finset.mem_filter.mp e.2).2
  have baseVert_mem : ∀ e : nonEmptySingles, baseVert e ∈ inc e.1 :=
    fun e => Classical.choose_spec (Finset.mem_filter.mp e.2).2
  set scale : ℤ := (2 : ℤ) ^ (a + b) *
    ∏ e : nonEmptySingles, hyperScale a b 1 (inc e.1)
  have hscale_pos : 0 < scale :=
    mul_pos (by positivity) (Finset.prod_pos fun e _ => hyperScale_pos a b 1 (inc e.1))
  have h2pow_pos : (0 : ℤ) < (2 : ℤ) ^ (singles \ nonEmptySingles).card := by positivity
  suffices hscaled :
      0 < scale * ∑ y : (∀ C : Comp inc m, Vec (cellDim (γ₀ C))),
        edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
        ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v)) by
    have hmul :
        (2 : ℤ) ^ (singles \ nonEmptySingles).card *
          (scale * ∑ y, edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
            ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v))) =
        scale * ∑ y, reducedIntegrand y := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      unfold reducedIntegrand; rw [hsing_split y]; ring
    have htot : 0 < scale * ∑ y, reducedIntegrand y := by
      rw [← hmul]; exact mul_pos h2pow_pos hscaled
    exact pos_of_mul_pos_right htot (le_of_lt hscale_pos)
  -- Define index types for each summand of `L` and each `e ∈ nonEmptySingles`.
  let IdxE (e : nonEmptySingles) : Type _ :=
    ((↥((inc e.1).erase (baseVert e)) → Vec a) × ↥(inc e.1).powerset) ⊕
    ((↥((inc e.1).erase (baseVert e)) → Vec b) × ↥(inc e.1).powerset)
  let termL (i : Vec a ⊕ Vec b) (y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C))) : ℤ :=
    match i with
    | .inl z => (2 : ℤ) ^ b * (D0 z (pairC y (compOf inc m s)) * D0 z (pairC y (compOf inc m t)))
    | .inr z => (2 : ℤ) ^ a * (D1 z (pairC y (compOf inc m s)) * D1 z (pairC y (compOf inc m t)))
  let termE (e : nonEmptySingles) (j : IdxE e)
      (y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C))) : ℤ :=
    match j with
    | .inl (z, I) =>
        (2 : ℤ) ^ (b * ((inc e.1).card - 1)) * (1 + (-1 : ℤ) ^ I.1.card) *
          (∏ v ∈ I.1, D0 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v))) *
          (∏ v ∈ inc e.1 \ I.1,
            S0 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v)))
    | .inr (z, I) =>
        (2 : ℤ) ^ (a * ((inc e.1).card - 1)) * (1 + (-1 : ℤ) ^ I.1.card) *
          (∏ v ∈ I.1, D1 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v))) *
          (∏ v ∈ inc e.1 \ I.1,
            S1 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v)))
  have hsumL : ∀ y, ∑ i : Vec a ⊕ Vec b, termL i y =
      (2 : ℤ) ^ (a + b) * edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) := by
    intro y
    rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (edgeL_expansion _ _).symm
  have hsumE : ∀ (e : nonEmptySingles) y, ∑ j : IdxE e, termE e j y =
      hyperScale a b 1 (inc e.1) * hyperE (inc e.1) (fun v => pairC y (compOf inc m v)) := by
    intro e y
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h0 :
        (∑ z : (↥((inc e.1).erase (baseVert e)) → Vec a), ∑ I : ↥(inc e.1).powerset,
          termE e (.inl (z, I)) y) =
        (2 : ℤ) ^ (b * ((inc e.1).card - 1)) *
          (∑ z : (↥((inc e.1).erase (baseVert e)) → Vec a), ∑ I ∈ (inc e.1).powerset,
            (1 + (-1 : ℤ) ^ I.card) *
              (∏ v ∈ I, D0 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v))) *
              (∏ v ∈ inc e.1 \ I,
                S0 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (inc e.1).powerset]
      apply Finset.sum_congr rfl; intro I _; dsimp only [termE]; ring
    have h1 :
        (∑ z : (↥((inc e.1).erase (baseVert e)) → Vec b), ∑ I : ↥(inc e.1).powerset,
          termE e (.inr (z, I)) y) =
        (2 : ℤ) ^ (a * ((inc e.1).card - 1)) *
          (∑ z : (↥((inc e.1).erase (baseVert e)) → Vec b), ∑ I ∈ (inc e.1).powerset,
            (1 + (-1 : ℤ) ^ I.card) *
              (∏ v ∈ I, D1 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v))) *
              (∏ v ∈ inc e.1 \ I,
                S1 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (inc e.1).powerset]
      apply Finset.sum_congr rfl; intro I _; dsimp only [termE]; ring
    rw [h0, h1]
    exact (hyperE_expansion (inc e.1) (baseVert_mem e) (fun v => pairC y (compOf inc m v))).symm
  have hwnL : ∀ i, WalshNonneg (termL i) := by
    rintro (z | z)
    · apply walshNonneg_smul (pow_nonneg (by norm_num) _)
      exact walshNonneg_mul (walshNonneg_D0_at γ₀ z (compOf inc m s))
        (walshNonneg_D0_at γ₀ z (compOf inc m t))
    · apply walshNonneg_smul (pow_nonneg (by norm_num) _)
      exact walshNonneg_mul (walshNonneg_D1_at γ₀ z (compOf inc m s))
        (walshNonneg_D1_at γ₀ z (compOf inc m t))
  have hwnE : ∀ e j, WalshNonneg (termE e j) := by
    intro e j
    rcases j with ⟨z, I⟩ | ⟨z, I⟩
    · have hassoc : termE e (.inl (z, I)) = fun y =>
          ((2 : ℤ) ^ (b * ((inc e.1).card - 1)) * (1 + (-1 : ℤ) ^ I.1.card)) *
          ((∏ v ∈ I.1, D0 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v))) *
           (∏ v ∈ inc e.1 \ I.1,
              S0 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v)))) := by
        funext y; dsimp only [termE]; ring
      rw [hassoc]
      exact walshNonneg_smul (mul_nonneg (pow_nonneg (by norm_num) _) (one_add_neg_one_pow_nonneg _))
        (walshNonneg_mul
          (walshNonneg_prod I.1 _ fun v _ => walshNonneg_D0_at γ₀ _ (compOf inc m v))
          (walshNonneg_prod (inc e.1 \ I.1) _ fun v _ => walshNonneg_S0_at γ₀ _ (compOf inc m v)))
    · have hassoc : termE e (.inr (z, I)) = fun y =>
          ((2 : ℤ) ^ (a * ((inc e.1).card - 1)) * (1 + (-1 : ℤ) ^ I.1.card)) *
          ((∏ v ∈ I.1, D1 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v))) *
           (∏ v ∈ inc e.1 \ I.1,
              S1 (completeFreq (inc e.1) (baseVert e) z v) (pairC y (compOf inc m v)))) := by
        funext y; dsimp only [termE]; ring
      rw [hassoc]
      exact walshNonneg_smul (mul_nonneg (pow_nonneg (by norm_num) _) (one_add_neg_one_pow_nonneg _))
        (walshNonneg_mul
          (walshNonneg_prod I.1 _ fun v _ => walshNonneg_D1_at γ₀ _ (compOf inc m v))
          (walshNonneg_prod (inc e.1 \ I.1) _ fun v _ => walshNonneg_S1_at γ₀ _ (compOf inc m v)))
  -- Rewrite the scaled sum over `(i, σ)`.
  let termAll (pidx : (Vec a ⊕ Vec b) × (∀ e : nonEmptySingles, IdxE e))
      (y : ∀ C : Comp inc m, Vec (cellDim (γ₀ C))) : ℤ :=
    termL pidx.1 y * ∏ e : nonEmptySingles, termE e (pidx.2 e) y
  have hexpand_sum :
      scale * ∑ y : (∀ C : Comp inc m, Vec (cellDim (γ₀ C))),
        edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
        ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v)) =
      ∑ pidx : (Vec a ⊕ Vec b) × (∀ e : nonEmptySingles, IdxE e), ∑ y, termAll pidx y := by
    rw [Finset.mul_sum]
    have hpt : ∀ y,
        scale * (edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
          ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v))) =
        ∑ pidx : (Vec a ⊕ Vec b) × (∀ e : nonEmptySingles, IdxE e), termAll pidx y := by
      intro y
      have hprod_eq :
          (∏ e : nonEmptySingles, hyperScale a b 1 (inc e.1)) *
            ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v)) =
          ∏ e : nonEmptySingles,
            (hyperScale a b 1 (inc e.1) * hyperE (inc e.1) (fun v => pairC y (compOf inc m v))) := by
        rw [← Finset.prod_coe_sort nonEmptySingles
              (fun e => hyperE (inc e) (fun v => pairC y (compOf inc m v))),
            ← Finset.prod_mul_distrib]
      calc scale * (edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t)) *
              ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v)))
          = ((2 : ℤ) ^ (a + b) * edgeL (pairC y (compOf inc m s)) (pairC y (compOf inc m t))) *
            ((∏ e : nonEmptySingles, hyperScale a b 1 (inc e.1)) *
              ∏ e ∈ nonEmptySingles, hyperE (inc e) (fun v => pairC y (compOf inc m v))) := by
              dsimp only [scale]; ring
        _ = (∑ i : Vec a ⊕ Vec b, termL i y) *
            ∏ e : nonEmptySingles, (∑ j : IdxE e, termE e j y) := by
              rw [hsumL, hprod_eq]
              congr 1
              apply Finset.prod_congr rfl; intro e _; exact (hsumE e y).symm
        _ = (∑ i : Vec a ⊕ Vec b, termL i y) *
            ∑ σ : (∀ e : nonEmptySingles, IdxE e), ∏ e : nonEmptySingles, termE e (σ e) y := by
              rw [Fintype.prod_sum]
        _ = ∑ i : Vec a ⊕ Vec b, ∑ σ : (∀ e : nonEmptySingles, IdxE e),
            termL i y * ∏ e : nonEmptySingles, termE e (σ e) y := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        _ = ∑ pidx : (Vec a ⊕ Vec b) × (∀ e : nonEmptySingles, IdxE e), termAll pidx y := by
              rw [Fintype.sum_prod_type]
    simp_rw [hpt]
    rw [Finset.sum_comm]
  rw [hexpand_sum]
  -- Construct the witness `(i₀, σ₀)`: `z = 0` everywhere, `I = {u, v}` on path hyperedges, `∅` elsewhere.
  have hpath_sub : pathEdges ⊆ nonEmptySingles := by
    intro e he
    simp only [pathEdges, List.mem_toFinset, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hpd := walkLiftList_props inc P m w hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd.1⟩, ⟨d.2.1, hpd.2.1⟩⟩
  let pickPair (e : E) (he : e ∈ pathEdges) :
      {uv : V × V // (e, uv) ∈ liftL} :=
    have hex : ∃ d ∈ liftL, d.1 = e := by
      simpa [pathEdges, List.mem_toFinset, List.mem_map] using he
    let d := Classical.choose hex
    have hd : d ∈ liftL ∧ d.1 = e := Classical.choose_spec hex
    ⟨d.2, by
      have hpair : (e, d.2) = d := by
        cases hde : d with
        | mk e' uv =>
          rw [hde] at hd
          exact congrArg (fun x => (x, uv)) hd.2.symm
      rw [hpair]; exact hd.1⟩
  let i₀ : Vec a ⊕ Vec b := .inl (vecZero a)
  let σ₀ : ∀ e : nonEmptySingles, IdxE e := fun e =>
    if he : e.1 ∈ pathEdges then
      let uv := (pickPair e.1 he).1
      have hpd := walkLiftList_props inc P m w (pickPair e.1 he).2
      .inl (fun _ => vecZero a, ⟨{uv.1, uv.2},
        Finset.mem_powerset.mpr (by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl; exact hpd.2.1; exact hpd.2.2.1)⟩)
    else
      .inl (fun _ => vecZero a, ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
  have hnonneg_all : ∀ pidx ∈ (Finset.univ : Finset ((Vec a ⊕ Vec b) × (∀ e : nonEmptySingles, IdxE e))),
      0 ≤ ∑ y, termAll pidx y := by
    intro pidx _
    apply walshNonneg_sum_nonneg
    exact walshNonneg_mul (hwnL pidx.1) (walshNonneg_prod Finset.univ _ fun e _ => hwnE _ _)
  have hle : ∑ y, termAll (i₀, σ₀) y ≤
      ∑ pidx : (Vec a ⊕ Vec b) × (∀ e : nonEmptySingles, IdxE e), ∑ y, termAll pidx y :=
    Finset.single_le_sum hnonneg_all (Finset.mem_univ (i₀, σ₀))
  suffices hwit : 0 < ∑ y, termAll (i₀, σ₀) y from lt_of_lt_of_le hwit hle
  -- Show `termAll (i₀, σ₀) y > 0` for EVERY `y`.
  have hpos_pt : ∀ y : (∀ C : Comp inc m, Vec (cellDim (γ₀ C))), 0 < termAll (i₀, σ₀) y := by
    intro y
    let epsSign (C : Comp inc m) : ℤ := D0 (vecZero a) (pairC y C)
    have hD0_sq : ∀ C ∈ w.support, epsSign C * epsSign C = 1 := by
      intro C hC
      dsimp only [epsSign, pairC]
      rw [D0_cellToPair]
      have hγ : γ₀ C = .inr (.inr ()) := ite_eq_left hC
      have hc1 : coeffD0 (vecZero a) (γ₀ C) = 1 := by rw [hγ]; rfl
      rw [hc1, one_mul]; exact chi_self_mul _ _
    have hS0_pos : ∀ C : Comp inc m, 0 < S0 (vecZero a) (pairC y C) := by
      intro C
      dsimp only [pairC]
      rw [S0_cellToPair]
      by_cases hC : C ∈ w.support
      · have hγ : γ₀ C = .inr (.inr ()) := ite_eq_left hC
        have hc1 : coeffS0 (vecZero a) (γ₀ C) = 1 := by rw [hγ]; rfl
        have hch : chi (freqS0 (vecZero a) (γ₀ C)) (y C) = 1 := by
          have hz : ∀ (γ : Cell a b), γ = .inr (.inr ()) →
              ∀ v : Vec (cellDim γ), chi (freqS0 (vecZero a) γ) v = 1 := by
            intro γ h v; subst h; dsimp only [cellDim] at v
            rw [← packMixed_unpack v]
            generalize unpack0 v = x₀; generalize unpack1 v = x₁; generalize unpackEps v = ε
            simp [freqS0, cellDim, chi_packMixed]
          exact hz (γ₀ C) hγ (y C)
        rw [hc1, hch]; norm_num
      · have hγ : γ₀ C = .inl (vecZero a) := ite_eq_right hC
        have hc2 : coeffS0 (vecZero a) (γ₀ C) = 2 := by rw [hγ]; simp [coeffS0]
        have hch : chi (freqS0 (vecZero a) (γ₀ C)) (y C) = 1 := by
          have hz : ∀ (γ : Cell a b), γ = .inl (vecZero a) →
              ∀ v : Vec (cellDim γ), chi (freqS0 (vecZero a) γ) v = 1 := by
            intro γ h v; subst h; dsimp only [cellDim] at v; exact chi_zero_left v
          exact hz (γ₀ C) hγ (y C)
        rw [hc2, hch]; norm_num
    let fullSign (C : Comp inc m) : ℤ := if C ∈ w.support then epsSign C else 1
    have hfull_sq : ∀ C, fullSign C * fullSign C = 1 := by
      intro C; by_cases hC : C ∈ w.support <;> simp [fullSign, hC, hD0_sq]
    have hcf0 : ∀ (e : nonEmptySingles) (v : V),
        completeFreq (inc e.1) (baseVert e) (fun _ => vecZero a) v = vecZero a := by
      intro e v
      unfold completeFreq
      split_ifs
      · rfl
      · exact finsetXor_zero _
      · rfl
    -- Factor each `termE e (σ₀ e) y` into its telescoping sign part (for `e ∈ pathEdges`) and positive part.
    let signPart (e : E) : ℤ :=
      if he : e ∈ pathEdges then
        let uv := (pickPair e he).1
        fullSign (compOf inc m uv.1) * fullSign (compOf inc m uv.2)
      else 1
    let posPart (e : nonEmptySingles) : ℤ :=
      if he : e.1 ∈ pathEdges then
        let uv := (pickPair e.1 he).1
        (2 : ℤ) ^ (b * ((inc e.1).card - 1)) * 2 *
          ∏ v ∈ inc e.1 \ {uv.1, uv.2}, S0 (vecZero a) (pairC y (compOf inc m v))
      else
        (2 : ℤ) ^ (b * ((inc e.1).card - 1)) * 2 *
          ∏ v ∈ inc e.1, S0 (vecZero a) (pairC y (compOf inc m v))
    have hposPart_pos : ∀ e : nonEmptySingles, 0 < posPart e := by
      intro e
      dsimp only [posPart]
      split_ifs
      · exact mul_pos (mul_pos (by positivity) (by norm_num))
          (Finset.prod_pos fun v _ => hS0_pos _)
      · exact mul_pos (mul_pos (by positivity) (by norm_num))
          (Finset.prod_pos fun v _ => hS0_pos _)
    have htermE_eq : ∀ e : nonEmptySingles,
        termE e (σ₀ e) y = signPart e.1 * posPart e := by
      intro e
      by_cases he : e.1 ∈ pathEdges
      · dsimp only [σ₀, signPart, posPart]
        rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
        dsimp only [termE]
        set uv := (pickPair e.1 he).1
        have hpd := walkLiftList_props inc P m w (pickPair e.1 he).2
        have hu_mem : compOf inc m uv.1 ∈ w.support := hpd.2.2.2.1
        have hv_mem : compOf inc m uv.2 ∈ w.support := hpd.2.2.2.2.1
        have huv_ne : uv.1 ≠ uv.2 := fun h => hpd.2.2.2.2.2 (congrArg (compOf inc m) h)
        have hcard2 : ({uv.1, uv.2} : Finset V).card = 2 := Finset.card_pair huv_ne
        have h12 : (1 + (-1 : ℤ) ^ ({uv.1, uv.2} : Finset V).card) = 2 := by
          rw [hcard2]; norm_num
        have hDprod :
            ∏ v ∈ ({uv.1, uv.2} : Finset V),
              D0 (completeFreq (inc e.1) (baseVert e) (fun _ => vecZero a) v)
                (pairC y (compOf inc m v)) =
            fullSign (compOf inc m uv.1) * fullSign (compOf inc m uv.2) := by
          rw [Finset.prod_pair huv_ne, hcf0, hcf0]
          simp [fullSign, hu_mem, hv_mem, epsSign]
        have hSprod :
            ∏ v ∈ inc e.1 \ {uv.1, uv.2},
              S0 (completeFreq (inc e.1) (baseVert e) (fun _ => vecZero a) v)
                (pairC y (compOf inc m v)) =
            ∏ v ∈ inc e.1 \ {uv.1, uv.2}, S0 (vecZero a) (pairC y (compOf inc m v)) :=
          Finset.prod_congr rfl fun v _ => by rw [hcf0]
        rw [h12, hDprod, hSprod]; ring
      · dsimp only [σ₀, signPart, posPart]
        rw [dite_eq_right he, dite_eq_right he, dite_eq_right he]
        dsimp only [termE]
        have hSprod :
            ∏ v ∈ inc e.1 \ ∅,
              S0 (completeFreq (inc e.1) (baseVert e) (fun _ => vecZero a) v)
                (pairC y (compOf inc m v)) =
            ∏ v ∈ inc e.1, S0 (vecZero a) (pairC y (compOf inc m v)) := by
          rw [Finset.sdiff_empty]
          exact Finset.prod_congr rfl fun v _ => by rw [hcf0]
        rw [hSprod]; norm_num
    -- Compute `∏ e : nonEmptySingles, signPart e.1` via `walkLiftList_prod_sign`.
    have hsign_prod :
        ∏ e : nonEmptySingles, signPart e.1 =
        fullSign (compOf inc m s) * fullSign (compOf inc m t) := by
      rw [Finset.prod_coe_sort nonEmptySingles signPart]
      rw [← Finset.prod_subset hpath_sub (fun e _ hnot => by simp [signPart, hnot])]
      have hlist_prod :
          ∏ e ∈ pathEdges, signPart e =
          (liftL.map fun d => fullSign (compOf inc m d.2.1) * fullSign (compOf inc m d.2.2)).prod := by
        have hto : ∏ e ∈ pathEdges, signPart e = ((liftL.map Prod.fst).map signPart).prod := by
          dsimp only [pathEdges]
          exact List.prod_toFinset signPart hnodup
        rw [hto, List.map_map]
        congr 1
        apply List.map_congr_left
        intro d hd
        have hmem : d.1 ∈ pathEdges :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
        dsimp only [Function.comp_apply, signPart]
        rw [dite_eq_left hmem]
        have huniq : ∀ {L : List (E × V × V)}, (L.map Prod.fst).Nodup →
            ∀ {x y : E × V × V}, x ∈ L → y ∈ L → x.1 = y.1 → x = y := by
          intro L hL x y hx hy hxy
          induction L with
          | nil => cases hx
          | cons a t ih =>
            simp only [List.map_cons, List.nodup_cons] at hL
            simp only [List.mem_cons] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · rfl
            · exact absurd (List.mem_map.mpr ⟨y, hy, hxy.symm⟩) hL.1
            · exact absurd (List.mem_map.mpr ⟨x, hx, hxy⟩) hL.1
            · exact ih hL.2 hx hy
        have hpair_eq : (d.1, (pickPair d.1 hmem).1) = d :=
          huniq hnodup (pickPair d.1 hmem).2 hd rfl
        have h2 := congrArg Prod.snd hpair_eq
        dsimp only at h2
        rw [h2]
      rw [hlist_prod]
      exact walkLiftList_prod_sign inc P m w fullSign hfull_sq
    have hs_mem : compOf inc m s ∈ w.support := SimpleGraph.Walk.start_mem_support w
    have ht_mem : compOf inc m t ∈ w.support := SimpleGraph.Walk.end_mem_support w
    have hLval : termL i₀ y =
        (2 : ℤ) ^ b * (fullSign (compOf inc m s) * fullSign (compOf inc m t)) := by
      simp [termL, i₀, fullSign, hs_mem, ht_mem, epsSign]
    unfold termAll
    rw [hLval, Finset.prod_congr rfl (fun e _ => htermE_eq e), Finset.prod_mul_distrib, hsign_prod]
    have htele :
        (fullSign (compOf inc m s) * fullSign (compOf inc m t)) *
        (fullSign (compOf inc m s) * fullSign (compOf inc m t)) = 1 := by
      calc (fullSign (compOf inc m s) * fullSign (compOf inc m t)) *
            (fullSign (compOf inc m s) * fullSign (compOf inc m t))
          = (fullSign (compOf inc m s) * fullSign (compOf inc m s)) *
            (fullSign (compOf inc m t) * fullSign (compOf inc m t)) := by ring
        _ = 1 * 1 := by rw [hfull_sq, hfull_sq]
        _ = 1 := one_mul 1
    have hrearr :
        (2 : ℤ) ^ b * (fullSign (compOf inc m s) * fullSign (compOf inc m t)) *
          ((fullSign (compOf inc m s) * fullSign (compOf inc m t)) *
            ∏ e : nonEmptySingles, posPart e) =
        (2 : ℤ) ^ b *
          ((fullSign (compOf inc m s) * fullSign (compOf inc m t)) *
           (fullSign (compOf inc m s) * fullSign (compOf inc m t))) *
          ∏ e : nonEmptySingles, posPart e := by ring
    rw [hrearr, htele, mul_one]
    exact mul_pos (by positivity) (Finset.prod_pos fun e _ => hposPart_pos e)
  have hne : (Finset.univ : Finset (∀ C : Comp inc m, Vec (cellDim (γ₀ C)))).Nonempty :=
    ⟨fun C => vecZero (cellDim (γ₀ C)), Finset.mem_univ _⟩
  exact Finset.sum_pos (fun y _ => hpos_pt y) hne

private theorem potts_bunkbed_class_pos_iff {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) (s t : V) (a b : ℕ) :
    0 < signedClassSum inc P m s t (2 ^ a + 2 ^ b) ↔ survivesAndConnected inc P m s t :=
  ⟨class_pos_imp_survives inc P m s t a b, survives_imp_class_pos inc P m s t a b⟩

private lemma reachable_of_survives {V E : Type*}
    (inc : E → Finset V) (P : Finset V) (m : E → Fin 3) {s t : V}
    (hsurv : survivesAndConnected inc P m s t) : (baseGraph inc).Reachable s t := by
  have hdbl : ∀ {u v : V}, (doubleGraph inc m).Reachable u v → (baseGraph inc).Reachable u v := by
    intro u v h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      rcases hadj with ⟨hne, e, _, hu, hv⟩
      exact (show (baseGraph inc).Adj _ _ from ⟨hne, e, hu, hv⟩).reachable.trans ih
  have hred : ∀ {C₁ C₂ : Comp inc m}, (reducedGraph inc P m).Reachable C₁ C₂ →
      ∀ u v : V, compOf inc m u = C₁ → compOf inc m v = C₂ → (baseGraph inc).Reachable u v := by
    intro C₁ C₂ hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil =>
      intro u v hu hv
      exact hdbl (SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm))
    | @cons A B _ hadj _ ih =>
      rcases hadj with ⟨hne, _, _, e, _, ⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩
      intro u v hu hv
      have hux : (baseGraph inc).Reachable u x :=
        hdbl (SimpleGraph.ConnectedComponent.exact (hu.trans hxC.symm))
      have hxy : (baseGraph inc).Reachable x y := by
        have hneq : x ≠ y := fun h => hne (hxC.symm.trans ((congrArg (compOf inc m) h).trans hyC))
        exact SimpleGraph.Adj.reachable ⟨hneq, e, hx, hy⟩
      exact hux.trans (hxy.trans (ih y v hyC hv))
  exact hred hsurv.2.2 s t rfl rfl

private theorem potts_bunkbed_ineq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (pHoriz : E → ℝ) (pVert : V → ℝ)
    (hpH : ∀ e, 0 ≤ pHoriz e ∧ pHoriz e ≤ 1)
    (hpV : ∀ v, 0 ≤ pVert v ∧ pVert v ≤ 1)
    (s t : V) (a b : ℕ) :
    0 ≤ signedRCSum inc pHoriz pVert s t (2 ^ a + 2 ^ b) := by
  rw [signedRCSum_eq_sum_classes]
  apply Finset.sum_nonneg; intro P _
  apply Finset.sum_nonneg; intro m _
  apply mul_nonneg (classWeight_nonneg pHoriz pVert hpH hpV P m)
  exact_mod_cast potts_bunkbed_class_nonneg inc P m s t a b

private theorem potts_bunkbed_strict_iff {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (pHoriz : E → ℝ) (pVert : V → ℝ)
    (hpH : ∀ e, 0 < pHoriz e ∧ pHoriz e < 1)
    (hpV : ∀ v, 0 < pVert v ∧ pVert v < 1)
    (s t : V) (a b : ℕ) :
    0 < signedRCSum inc pHoriz pVert s t (2 ^ a + 2 ^ b) ↔ (baseGraph inc).Reachable s t := by
  have hpH' : ∀ e, 0 ≤ pHoriz e ∧ pHoriz e ≤ 1 := fun e => ⟨(hpH e).1.le, (hpH e).2.le⟩
  have hpV' : ∀ v, 0 ≤ pVert v ∧ pVert v ≤ 1 := fun v => ⟨(hpV v).1.le, (hpV v).2.le⟩
  constructor
  · intro hpos
    by_contra hnr
    have hzero : signedRCSum inc pHoriz pVert s t (2 ^ a + 2 ^ b) = 0 := by
      rw [signedRCSum_eq_sum_classes]
      apply Finset.sum_eq_zero; intro P _
      apply Finset.sum_eq_zero; intro m _
      have hns : ¬survivesAndConnected inc P m s t := fun hs => hnr (reachable_of_survives inc P m hs)
      have hle0 : signedClassSum inc P m s t (2 ^ a + 2 ^ b) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hns ((potts_bunkbed_class_pos_iff inc P m s t a b).mp hgt)
      have heq0 : signedClassSum inc P m s t (2 ^ a + 2 ^ b) = 0 :=
        le_antisymm hle0 (potts_bunkbed_class_nonneg inc P m s t a b)
      simp [heq0]
    linarith
  · intro hreach
    rw [signedRCSum_eq_sum_classes]
    let m₁ : E → Fin 3 := fun _ => 1
    have hsurv : survivesAndConnected inc ∅ m₁ s t := by
      refine ⟨by simp [isMarked], by simp [isMarked], ?_⟩
      obtain ⟨w⟩ := hreach
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hG _ ih =>
        rcases hG with ⟨huv, e, hu, hv⟩
        have hne : compOf inc m₁ u ≠ compOf inc m₁ v := by
          intro heq
          have hr : (doubleGraph inc m₁).Reachable u v := SimpleGraph.ConnectedComponent.exact heq
          obtain ⟨wd⟩ := hr
          cases wd with
          | nil => exact huv rfl
          | cons hd _ => rcases hd with ⟨_, _, hm, _, _⟩; exact absurd hm (by decide)
        have hadj : (reducedGraph inc ∅ m₁).Adj (compOf inc m₁ u) (compOf inc m₁ v) :=
          ⟨hne, by simp [isMarked], by simp [isMarked], e, rfl, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
        exact hadj.reachable.trans ih
    have hterm_pos : 0 < classWeight pHoriz pVert ∅ m₁ *
        (signedClassSum inc ∅ m₁ s t (2 ^ a + 2 ^ b) : ℝ) := by
      apply mul_pos (classWeight_pos pHoriz pVert hpH hpV ∅ m₁)
      exact_mod_cast (potts_bunkbed_class_pos_iff inc ∅ m₁ s t a b).mpr hsurv
    have hnonneg_P : ∀ P ∈ (Finset.univ : Finset (Finset V)),
        0 ≤ ∑ m : E → Fin 3,
          classWeight pHoriz pVert P m * (signedClassSum inc P m s t (2 ^ a + 2 ^ b) : ℝ) := by
      intro P _
      apply Finset.sum_nonneg; intro m _
      exact mul_nonneg (classWeight_nonneg pHoriz pVert hpH' hpV' P m)
        (by exact_mod_cast potts_bunkbed_class_nonneg inc P m s t a b)
    have hnonneg_m : ∀ m ∈ (Finset.univ : Finset (E → Fin 3)),
        0 ≤ classWeight pHoriz pVert ∅ m * (signedClassSum inc ∅ m s t (2 ^ a + 2 ^ b) : ℝ) := by
      intro m _
      exact mul_nonneg (classWeight_nonneg pHoriz pVert hpH' hpV' ∅ m)
        (by exact_mod_cast potts_bunkbed_class_nonneg inc ∅ m s t a b)
    have hle1 : classWeight pHoriz pVert ∅ m₁ *
        (signedClassSum inc ∅ m₁ s t (2 ^ a + 2 ^ b) : ℝ) ≤
        ∑ m : E → Fin 3,
          classWeight pHoriz pVert ∅ m * (signedClassSum inc ∅ m s t (2 ^ a + 2 ^ b) : ℝ) :=
      Finset.single_le_sum hnonneg_m (Finset.mem_univ m₁)
    have hle2 : ∑ m : E → Fin 3,
          classWeight pHoriz pVert ∅ m * (signedClassSum inc ∅ m s t (2 ^ a + 2 ^ b) : ℝ) ≤
        ∑ P : Finset V, ∑ m : E → Fin 3,
          classWeight pHoriz pVert P m * (signedClassSum inc P m s t (2 ^ a + 2 ^ b) : ℝ) :=
      Finset.single_le_sum hnonneg_P (Finset.mem_univ ∅)
    exact lt_of_lt_of_le hterm_pos (hle1.trans hle2)

private lemma baseGraph_graphInc_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    baseGraph (graphInc G) = G := by
  ext u v
  simp only [baseGraph, graphInc]
  constructor
  · rintro ⟨hne, ⟨e, he⟩, hu, hv⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeFinset.mp he
      rw [Sym2.mem_toFinset] at hu hv
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact absurd rfl hne
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hne
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩, ?_, ?_⟩
    · rw [Sym2.mem_toFinset]; exact Sym2.mem_mk_left u v
    · rw [Sym2.mem_toFinset]; exact Sym2.mem_mk_right u v

end Strictness

/-- Class-level nonnegativity and exact strictness for every finite multi-hypergraph at `q = 2^a + 2^b`. -/
theorem class_result : ClassClaim :=
  fun inc P m s t a b =>
    ⟨potts_bunkbed_class_nonneg inc P m s t a b, potts_bunkbed_class_pos_iff inc P m s t a b⟩

/-- Inhomogeneous random-cluster bunkbed inequality and exact interior strictness for every
    finite multi-hypergraph at `q = 2^a + 2^b`. -/
theorem hypergraph_result : HypergraphClaim :=
  ⟨fun inc pH pV hpH hpV s t a b => potts_bunkbed_ineq inc pH pV hpH hpV s t a b,
   fun inc pH pV hpH hpV s t a b => potts_bunkbed_strict_iff inc pH pV hpH hpV s t a b⟩

/-- Direct specialization to finite simple graphs at `q = 2^a + 2^b`. -/
theorem simple_graph_result : SimpleGraphClaim :=
  ⟨fun G _ pH pV hpH hpV s t a b => potts_bunkbed_ineq (graphInc G) pH pV hpH hpV s t a b,
   fun G _ pH pV hpH hpV s t a b => by
     rw [potts_bunkbed_strict_iff (graphInc G) pH pV hpH hpV s t a b, baseGraph_graphInc_eq G]⟩

#print axioms class_result
#print axioms hypergraph_result
#print axioms simple_graph_result

end PottsBunkbed
