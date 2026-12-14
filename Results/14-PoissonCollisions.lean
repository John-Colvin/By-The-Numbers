/-
Poisson collisions in random integer compositions

Choose a nonnegative integer solution to x₁ + … + xₙ = m uniformly at random.

As n → ∞, if m/n³ → c > 0, the number of equal pairs converges in distribution to Poisson(1/(4c)).

The probability that all entries are distinct tends to exp(−1/(4c)).

---

Count one pair for each i < j with xᵢ = xⱼ. For example, three entries
of the same value contribute three pairs. Order matters when sampling.

Czabarka, Marsili and Székely established the cubic threshold for distinct
parts in positive compositions. Adding one to every entry converts our
sample to a positive composition of m + n. See §3 of
https://arxiv.org/abs/1209.5764

For related equal-value events under independent geometric sampling see
Bevan and Threlfall, On the evolution of random integer compositions,
Proposition 4.27. Here we fix the sum exactly.
https://arxiv.org/abs/2309.06287

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

open Filter Topology
namespace CompositionCollisions

/-- Ordered weak compositions of m into n parts. -/
def NaturalShell (n m : ℕ) := {w : Fin n → ℕ // ∑ i, w i = m}

noncomputable def naturalShellSymEquiv (n m : ℕ) : Sym (Fin n) m ≃ NaturalShell n m :=
  Sym.equivNatSumOfFintype (Fin n) m

noncomputable instance naturalShellFintype (n m : ℕ) : Fintype (NaturalShell n m) :=
  Fintype.ofEquiv _ (naturalShellSymEquiv n m)

/-- Uniform finite-shell expectation, as a real-linear map. -/
noncomputable def shellAverage (n s : ℕ) : (NaturalShell n s → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ w : NaturalShell n s, f w) / Fintype.card (NaturalShell n s)
  map_add' f g := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

/-- Probability under the uniform law on the finite sample space. -/
noncomputable def shellProb (n m : ℕ) (P : NaturalShell n m → Prop) : ℝ :=
  shellAverage n m (fun w => @ite ℝ (P w) (Classical.propDecidable _) 1 0)

/-- Unordered pairs of distinct indices in `Fin n`, canonically oriented as `i < j`. -/
abbrev OrderedPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Count unordered pairs of positions whose entries coincide. -/
noncomputable def equalPairCount {n m : ℕ} (w : NaturalShell n m) : ℕ :=
  Fintype.card {p : OrderedPair n // w.1 p.1.1 = w.1 p.1.2}

/-- Point probabilities of the limiting Poisson law and the distinctness limit. -/
def Claim : Prop :=
  ∀ n m : ℕ → ℕ, ∀ c : ℝ, 0 < c → Tendsto n atTop atTop →
    Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c) →
    (∀ k : ℕ, Tendsto (fun t => shellProb (n t) (m t) (fun w => equalPairCount w = k))
      atTop (𝓝 (Real.exp (-(1 / (4 * c))) * (1 / (4 * c)) ^ k / (k.factorial : ℝ)))) ∧
    Tendsto (fun t => shellProb (n t) (m t) (fun w => Function.Injective w.1))
      atTop (𝓝 (Real.exp (-(1 / (4 * c)))))

end CompositionCollisions

/-! ## Proofs -/

namespace CompositionCollisions
set_option maxHeartbeats 2000000

theorem natural_shell_card (n s : ℕ) :
    Fintype.card (NaturalShell n s) = (n + s - 1).choose s := by
  classical
  rw [← Fintype.card_congr (naturalShellSymEquiv n s)]
  simpa using (Sym.card_sym_eq_choose (α := Fin n) s)

/-- Stars-and-bars count of weak compositions of `m` into `n` parts. -/
def compCard (n m : ℕ) : ℕ :=
  Nat.choose (n + m - 1) (n - 1)

theorem compCard_eq_choose_right {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    compCard n m = Nat.choose (n + m - 1) m := by
  unfold compCard
  have hle : m ≤ n + m - 1 := by omega
  have hsub : n + m - 1 - m = n - 1 := by omega
  rw [← hsub, Nat.choose_symm hle]

theorem compCard_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < compCard n m := by
  unfold compCard
  exact Nat.choose_pos (by omega)

theorem card_naturalShell_eq_compCard {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Fintype.card (NaturalShell n m) = compCard n m := by
  rw [natural_shell_card, compCard_eq_choose_right hn]

theorem shellProb_congr {n m : ℕ} {P Q : NaturalShell n m → Prop}
    (h : ∀ w, P w ↔ Q w) : shellProb n m P = shellProb n m Q := by
  classical
  unfold shellProb
  congr 1; funext w
  by_cases hp : P w
  · simp [hp, (h w).mp hp]
  · simp [hp, mt (h w).mpr hp]

theorem shellProb_eq_card_div {n m : ℕ} (P : NaturalShell n m → Prop)
    [DecidablePred P] :
    shellProb n m P =
      (Fintype.card {w : NaturalShell n m // P w} : ℝ) /
        (Fintype.card (NaturalShell n m) : ℝ) := by
  classical
  unfold shellProb shellAverage
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have hcongr : (∑ w : NaturalShell n m,
      (if P w then (1 : ℝ) else 0)) =
      (Fintype.card {w : NaturalShell n m // P w} : ℝ) := by
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [← hcongr]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hw : P w <;> simp [hw]

theorem shellProb_nonneg (n m : ℕ) (P : NaturalShell n m → Prop) :
    0 ≤ shellProb n m P := by
  classical
  rw [shellProb_eq_card_div]
  positivity

theorem shellProb_mono {n m : ℕ} {P Q : NaturalShell n m → Prop}
    (h : ∀ w, P w → Q w) : shellProb n m P ≤ shellProb n m Q := by
  classical
  unfold shellProb shellAverage
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  by_cases hp : P w
  · simp [hp, h w hp]
  · simp [hp]; split <;> norm_num

theorem shellAverage_mono_local {n m : ℕ} {f g : NaturalShell n m → ℝ}
    (h : ∀ w, f w ≤ g w) : shellAverage n m f ≤ shellAverage n m g := by
  unfold shellAverage
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

/-- A weak composition `w` is constant on every block of a family `blocks`. -/
def ConstantOnBlocks {n m : ℕ} (blocks : Finset (Finset (Fin n)))
    (w : NaturalShell n m) : Prop :=
  ∀ B ∈ blocks, ∀ i ∈ B, ∀ j ∈ B, w.1 i = w.1 j

instance instDecidableConstantOnBlocks {n m : ℕ} (blocks : Finset (Finset (Fin n)))
    (w : NaturalShell n m) : Decidable (ConstantOnBlocks blocks w) := by
  unfold ConstantOnBlocks
  infer_instance

/-- **General equality-graph rank bound:** for any partition of a subset `V ⊆ Fin n`
    (`V.card < n`) into `c = blocks.card` nonempty pairwise disjoint blocks of rank
    `l = V.card - c`, at most `compCard (n - l) m` compositions in `NaturalShell n m`
    are constant on every block. -/
theorem card_constantOnBlocks_le_compCard {n m : ℕ}
    (blocks : Finset (Finset (Fin n)))
    (hdisj : (blocks : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hne : ∀ B ∈ blocks, B.Nonempty)
    (hv : (blocks.biUnion id).card < n) :
    Fintype.card {w : NaturalShell n m // ConstantOnBlocks blocks w} ≤
      compCard (n - ((blocks.biUnion id).card - blocks.card)) m := by
  classical
  set V : Finset (Fin n) := blocks.biUnion id
  set l : ℕ := V.card - blocks.card
  -- Pick a free sink coordinate `i0 ∉ V`.
  have hVne : V ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i0, hi0V⟩ : ∃ i0 : Fin n, i0 ∉ V := by
    by_contra hall
    push Not at hall
    exact hVne (Finset.eq_univ_iff_forall.mpr hall)
  -- Choose one representative per block.
  let rep : Finset (Fin n) → Fin n := fun B => if h : B.Nonempty then h.choose else i0
  have hrep_mem : ∀ B ∈ blocks, rep B ∈ B := by
    intro B hB
    simp only [rep, hne B hB, ↓reduceDIte]
    exact (hne B hB).choose_spec
  have hrep_inj : Set.InjOn rep (blocks : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne_B
    have hd : Disjoint B₁ B₂ := hdisj hB₁ hB₂ hne_B
    exact Finset.disjoint_left.mp hd (hrep_mem B₁ hB₁) (heq ▸ hrep_mem B₂ hB₂)
  set R : Finset (Fin n) := blocks.image rep
  have hR_card : R.card = blocks.card := Finset.card_image_of_injOn hrep_inj
  have hR_sub_V : R ⊆ V := by
    intro x hx
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨B, hB, hrep_mem B hB⟩
  set D : Finset (Fin n) := V \ R
  have hD_card : D.card = l := by
    rw [Finset.card_sdiff_of_subset hR_sub_V, hR_card]
  have hD_sub_V : D ⊆ V := Finset.sdiff_subset
  set U : Finset (Fin n) := Finset.univ \ D
  have hU_card : U.card = n - l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
      Fintype.card_fin, hD_card]
  have hi0_not_D : i0 ∉ D := fun h => hi0V (hD_sub_V h)
  have hi0U : i0 ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i0, hi0_not_D⟩
  -- Injection into compositions on `U` with total `m`: dump the sum over `D` into `i0`.
  let Target := {u : {x : Fin n // x ∈ U} → ℕ // ∑ x, u x = m}
  let φ : {w : NaturalShell n m // ConstantOnBlocks blocks w} → Target :=
    fun w =>
      ⟨fun x => if x.1 = i0 then w.1.1 i0 + ∑ i ∈ D, w.1.1 i else w.1.1 x.1, by
        have hsplit : (∑ x : {x : Fin n // x ∈ U},
            (if x.1 = i0 then w.1.1 i0 + ∑ i ∈ D, w.1.1 i else w.1.1 x.1)) =
            (∑ x ∈ U, w.1.1 x) + ∑ i ∈ D, w.1.1 i := by
          rw [← Finset.sum_subtype U (fun _ => Iff.rfl)
            (fun x => if x = i0 then w.1.1 i0 + ∑ i ∈ D, w.1.1 i else w.1.1 x)]
          have hadd : ∀ x ∈ U,
              (if x = i0 then w.1.1 i0 + ∑ i ∈ D, w.1.1 i else w.1.1 x) =
                w.1.1 x + (if x = i0 then ∑ i ∈ D, w.1.1 i else 0) := by
            intro x _
            by_cases hx : x = i0 <;> simp [hx]
          rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
          simp [hi0U]
        rw [hsplit]
        have hpart : (∑ x ∈ U, w.1.1 x) + ∑ i ∈ D, w.1.1 i = ∑ i : Fin n, w.1.1 i := by
          rw [add_comm]
          exact Finset.sum_add_sum_compl D w.1.1
        rw [hpart, w.1.2]⟩
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ hEq
    have hu : ∀ x : {x : Fin n // x ∈ U}, (φ w₁).1 x = (φ w₂).1 x :=
      congrFun (congrArg Subtype.val hEq)
    have hU_ne : ∀ x ∈ U, x ≠ i0 → w₁.1.1 x = w₂.1.1 x := by
      intro x hxU hxne
      have h := hu ⟨x, hxU⟩
      simpa only [φ, hxne, ↓reduceIte] using h
    have hV_eq : ∀ i ∈ V, w₁.1.1 i = w₂.1.1 i := by
      intro i hiV
      obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hiV
      have hrep_in_R : rep B ∈ R := Finset.mem_image.mpr ⟨B, hB, rfl⟩
      have hrep_in_U : rep B ∈ U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hrep_in_R⟩
      have hrep_ne : rep B ≠ i0 := by
        intro h
        exact hi0V (h ▸ hR_sub_V hrep_in_R)
      calc
        w₁.1.1 i = w₁.1.1 (rep B) := w₁.2 B hB i hiB (rep B) (hrep_mem B hB)
        _ = w₂.1.1 (rep B) := hU_ne (rep B) hrep_in_U hrep_ne
        _ = w₂.1.1 i := (w₂.2 B hB i hiB (rep B) (hrep_mem B hB)).symm
    have hD_sum : (∑ i ∈ D, w₁.1.1 i) = ∑ i ∈ D, w₂.1.1 i :=
      Finset.sum_congr rfl (fun i hi => hV_eq i (hD_sub_V hi))
    have hi0_eq : w₁.1.1 i0 = w₂.1.1 i0 := by
      have h := hu ⟨i0, hi0U⟩
      simp only [φ, ↓reduceIte, hD_sum] at h
      omega
    apply Subtype.ext; apply Subtype.ext; funext i
    by_cases hiV : i ∈ V
    · exact hV_eq i hiV
    · by_cases hi0 : i = i0
      · exact hi0 ▸ hi0_eq
      · have hiU : i ∈ U :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => hiV (hD_sub_V h)⟩
        exact hU_ne i hiU hi0
  -- Identify `Target` with `NaturalShell (n - l) m`.
  have hcardU : Fintype.card {x : Fin n // x ∈ U} = n - l := by
    rw [Fintype.card_coe]; exact hU_card
  let eU : {x : Fin n // x ∈ U} ≃ Fin (n - l) := Fintype.equivFinOfCardEq hcardU
  let eT : Target ≃ NaturalShell (n - l) m :=
    { toFun := fun u => ⟨fun j => u.1 (eU.symm j), by
        rw [Fintype.sum_equiv eU.symm _ _ (fun _ => rfl)]; exact u.2⟩
      invFun := fun u => ⟨fun x => u.1 (eU x), by
        rw [Fintype.sum_equiv eU _ _ (fun _ => rfl)]; exact u.2⟩
      left_inv := fun u => by
        apply Subtype.ext; funext x; simp
      right_inv := fun u => by
        apply Subtype.ext; funext j; simp }
  have hnl_pos : 1 ≤ n - l := by
    have : l ≤ V.card := Nat.sub_le _ _
    omega
  have : Fintype Target := Fintype.ofEquiv (NaturalShell (n - l) m) eT.symm
  calc
    Fintype.card {w : NaturalShell n m // ConstantOnBlocks blocks w}
      ≤ Fintype.card Target := Fintype.card_le_of_injective φ hφ_inj
    _ = Fintype.card (NaturalShell (n - l) m) := Fintype.card_congr eT
    _ = compCard (n - l) m := card_naturalShell_eq_compCard hnl_pos m

theorem compCard_sub_one_mul {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (n + m - 1) * compCard (n - 1) m = compCard n m * (n - 1) := by
  unfold compCard
  have h := Nat.add_one_mul_choose_eq (n + m - 2) (n - 2)
  have h1 : n + m - 2 + 1 = n + m - 1 := by omega
  have h2 : n - 1 + m - 1 = n + m - 2 := by omega
  have h3 : n - 1 - 1 = n - 2 := by omega
  have h4 : n - 2 + 1 = n - 1 := by omega
  rw [h1, h4] at h
  rw [h2, h3]
  exact h

theorem compCard_sub_one_div {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (compCard (n - 1) m : ℝ) / (compCard n m : ℝ) =
      ((n - 1 : ℕ) : ℝ) / ((n + m - 1 : ℕ) : ℝ) := by
  have hc_pos : (0 : ℝ) < (compCard n m : ℝ) := by exact_mod_cast compCard_pos (by omega) m
  have hd_pos : (0 : ℝ) < ((n + m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + m - 1 by omega)
  have hmul : (((n + m - 1 : ℕ) : ℝ)) * (compCard (n - 1) m : ℝ) =
      (compCard n m : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast compCard_sub_one_mul hn m
  rw [div_eq_div_iff (ne_of_gt hc_pos) (ne_of_gt hd_pos)]
  linarith

theorem compCard_add_one_mul {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (k + m) * compCard k m = compCard k (m + 1) * (m + 1) := by
  rw [compCard_eq_choose_right hk m, compCard_eq_choose_right hk (m + 1)]
  have h := Nat.add_one_mul_choose_eq (k + m - 1) m
  have h1 : k + m - 1 + 1 = k + m := by omega
  have h2 : k + (m + 1) - 1 = k + m := by omega
  rw [h1] at h
  rw [h2]
  exact h

theorem compCard_add_one_div {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (compCard k (m + 1) : ℝ) / (compCard k m : ℝ) =
      ((k + m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have hc_pos : (0 : ℝ) < (compCard k m : ℝ) := by exact_mod_cast compCard_pos hk m
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((k + m : ℕ) : ℝ) * (compCard k m : ℝ) =
      (compCard k (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast compCard_add_one_mul hk m
  rw [div_eq_div_iff (ne_of_gt hc_pos) (ne_of_gt hm_pos)]
  linarith

/-- Exact telescoping product for `compCard (n - l) m / compCard n m` (`l < n`). -/
theorem compCard_sub_div_compCard_eq_prod {n l : ℕ} (hl : l < n) (m : ℕ) :
    (compCard (n - l) m : ℝ) / (compCard n m : ℝ) =
      ∏ i ∈ Finset.range l, ((n - 1 - i : ℕ) : ℝ) / ((n + m - 1 - i : ℕ) : ℝ) := by
  induction l with
  | zero =>
    have hc0 : (compCard n m : ℝ) ≠ 0 := by exact_mod_cast (compCard_pos (by omega) m).ne'
    simp [div_self hc0]
  | succ l ih =>
    have hl' : l < n := by omega
    have hnl2 : 2 ≤ n - l := by omega
    have hc_nl : (compCard (n - l) m : ℝ) ≠ 0 := by
      exact_mod_cast (compCard_pos (by omega) m).ne'
    have hstep : (compCard (n - (l + 1)) m : ℝ) / (compCard (n - l) m : ℝ) =
        ((n - 1 - l : ℕ) : ℝ) / ((n + m - 1 - l : ℕ) : ℝ) := by
      have hsub1 : n - (l + 1) = n - l - 1 := by omega
      have hsub2 : n - l - 1 = n - 1 - l := by omega
      have hsub3 : n - l + m - 1 = n + m - 1 - l := by omega
      rw [hsub1, compCard_sub_one_div hnl2 m, hsub2, hsub3]
    rw [Finset.prod_range_succ, ← ih hl', ← hstep]
    field_simp [hc_nl]

/-- Exact telescoping product for `compCard k (m + j) / compCard k m` (`1 ≤ k`). -/
theorem compCard_add_div_compCard_eq_prod {k : ℕ} (hk : 1 ≤ k) (m j : ℕ) :
    (compCard k (m + j) : ℝ) / (compCard k m : ℝ) =
      ∏ i ∈ Finset.range j, ((k + m + i : ℕ) : ℝ) / ((m + 1 + i : ℕ) : ℝ) := by
  induction j with
  | zero =>
    have hc0 : (compCard k m : ℝ) ≠ 0 := by exact_mod_cast (compCard_pos hk m).ne'
    simp [div_self hc0]
  | succ j ih =>
    have hc_mj : (compCard k (m + j) : ℝ) ≠ 0 := by
      exact_mod_cast (compCard_pos hk (m + j)).ne'
    have hstep : (compCard k (m + (j + 1)) : ℝ) / (compCard k (m + j) : ℝ) =
        ((k + m + j : ℕ) : ℝ) / ((m + 1 + j : ℕ) : ℝ) := by
      have h1 : m + (j + 1) = (m + j) + 1 := by omega
      have h2 : k + (m + j) = k + m + j := by omega
      have h3 : (m + j) + 1 = m + 1 + j := by omega
      rw [h1, compCard_add_one_div hk (m + j), h2, h3]
    rw [Finset.prod_range_succ, ← ih, ← hstep]
    field_simp [hc_mj]

/-- Sharp ratio bound: `compCard (n - l) m / compCard n m ≤ ((n - 1) / (n + m - 1))^l`. -/
theorem compCard_sub_div_compCard_le_pow {n l : ℕ} (hl : l < n) (m : ℕ) :
    (compCard (n - l) m : ℝ) / (compCard n m : ℝ) ≤
      (((n - 1 : ℕ) : ℝ) / ((n + m - 1 : ℕ) : ℝ)) ^ l := by
  rw [compCard_sub_div_compCard_eq_prod hl m]
  calc
    (∏ i ∈ Finset.range l, ((n - 1 - i : ℕ) : ℝ) / ((n + m - 1 - i : ℕ) : ℝ))
      ≤ ∏ _i ∈ Finset.range l, (((n - 1 : ℕ) : ℝ) / ((n + m - 1 : ℕ) : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i hi => ?_)
        have hi' : i < l := Finset.mem_range.mp hi
        have hd1 : (0 : ℝ) < ((n + m - 1 - i : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n + m - 1 - i by omega)
        have hd2 : (0 : ℝ) < ((n + m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n + m - 1 by omega)
        rw [div_le_div_iff₀ hd1 hd2]
        have hnat : (n - 1 - i) * (n + m - 1) ≤ (n - 1) * (n + m - 1 - i) := by
          have hle1 : i ≤ n - 1 := by omega
          have hle2 : i ≤ n + m - 1 := by omega
          have h1 : 1 ≤ n := by omega
          have h2 : 1 ≤ n + m := by omega
          zify [hle1, hle2, h1, h2]
          nlinarith
        exact_mod_cast hnat
    _ = (((n - 1 : ℕ) : ℝ) / ((n + m - 1 : ℕ) : ℝ)) ^ l := by
        rw [Finset.prod_const, Finset.card_range]

/-- Monotone `p`-bound: `compCard (n - l) m / compCard n m ≤ (n / (n + m))^l` for `l < n`. -/
theorem compCard_sub_div_compCard_le_p_pow {n l : ℕ} (hl : l < n) (m : ℕ) :
    (compCard (n - l) m : ℝ) / (compCard n m : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have hc0 : (compCard n m : ℝ) ≠ 0 := by exact_mod_cast (compCard_pos (by omega) m).ne'
    simp [div_self hc0]
  · refine le_trans (compCard_sub_div_compCard_le_pow hl m) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ l
    have hd1 : (0 : ℝ) < ((n + m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n + m - 1 by omega)
    have hd2 : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [div_le_div_iff₀ hd1 hd2]
    have hnat : (n - 1) * (n + m) ≤ n * (n + m - 1) := by
      have h1 : 1 ≤ n := by omega
      have h2 : 1 ≤ n + m := by omega
      zify [h1, h2]
      nlinarith
    exact_mod_cast hnat

/-- Probability form of the general equality-graph rank bound. -/
theorem shellProb_constantOnBlocks_le {n m : ℕ}
    (blocks : Finset (Finset (Fin n)))
    (hdisj : (blocks : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hne : ∀ B ∈ blocks, B.Nonempty)
    (hv : (blocks.biUnion id).card < n) :
    shellProb n m (ConstantOnBlocks blocks) ≤
      (compCard (n - ((blocks.biUnion id).card - blocks.card)) m : ℝ) /
        (compCard n m : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  rw [shellProb_eq_card_div, card_naturalShell_eq_compCard hn1 m]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast card_constantOnBlocks_le_compCard blocks hdisj hne hv)
    (by positivity)

theorem card_orderedPairs_of_finset {n : ℕ} (S : Finset (Fin n)) :
    ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 < p.2)).card = S.card.choose 2 := by
  classical
  set A := (S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 < p.2)
  set B := (S ×ˢ S).filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    exact lt_asymm h1 h2
  have hunion : A ∪ B = S.offDiag := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · exact ⟨ha, hb, ne_of_lt hlt⟩
      · exact ⟨ha, hb, ne_of_gt hlt⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨⟨ha, hb⟩, hlt⟩
      · right; exact ⟨⟨ha, hb⟩, hgt⟩
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have h2A : 2 * A.card = S.card * (S.card - 1) := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← hcardAB, Finset.offDiag_card] at h
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
      cases S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [Nat.choose_two_right]
  omega

/-- `Y(w) = 0` iff all entries of `w` are pairwise distinct (`Function.Injective w.1`). -/
theorem equalPairCount_eq_zero_iff_injective {n m : ℕ} (w : NaturalShell n m) :
    equalPairCount w = 0 ↔ Function.Injective w.1 := by
  classical
  rw [equalPairCount, Fintype.card_eq_zero_iff]
  constructor
  · intro ⟨hempty⟩ i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hempty ⟨⟨(i, j), hlt⟩, hij⟩
    · exact hempty ⟨⟨(j, i), hgt⟩, hij.symm⟩
  · intro hinj
    refine ⟨fun ⟨⟨⟨i, j⟩, hlt⟩, hij⟩ => ?_⟩
    exact ne_of_lt hlt (hinj hij)

/-- Exact expansion of the `j`-th falling factorial of `Y(w)` as a sum over `j`-tuples of
    distinct ordered pairs. -/
theorem sum_equalPairCount_descFactorial (n m j : ℕ) :
    (∑ w : NaturalShell n m, (equalPairCount w).descFactorial j) =
      ∑ e : Fin j ↪ OrderedPair n,
        Fintype.card {w : NaturalShell n m // ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2} := by
  classical
  have hw : ∀ w : NaturalShell n m,
      (equalPairCount w).descFactorial j =
        ∑ e : Fin j ↪ OrderedPair n,
          if ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2 then (1 : ℕ) else 0 := by
    intro w
    have hce := Fintype.card_embedding_eq (α := Fin j)
      (β := {p : OrderedPair n // w.1 p.1.1 = w.1 p.1.2})
    rw [Fintype.card_fin] at hce
    rw [equalPairCount, ← hce]
    have hcard : Fintype.card (Fin j ↪ {p : OrderedPair n // w.1 p.1.1 = w.1 p.1.2}) =
        Fintype.card {e : Fin j ↪ OrderedPair n // ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2} :=
      Fintype.card_congr
        { toFun := fun f => ⟨⟨fun r => (f r).1, fun r₁ r₂ h => f.injective (Subtype.ext h)⟩,
            fun r => (f r).2⟩
          invFun := fun g => ⟨fun r => ⟨g.1 r, g.2 r⟩,
            fun r₁ r₂ h => g.1.injective (congrArg Subtype.val h)⟩
          left_inv := fun _ => by apply Function.Embedding.ext; intro r; exact Subtype.ext rfl
          right_inv := fun _ => by apply Subtype.ext; apply Function.Embedding.ext; intro r; rfl }
    rw [hcard, Fintype.card_subtype, Finset.sum_boole]
    simp
  simp_rw [hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_boole, Fintype.card_subtype]
  simp

theorem shellAverage_equalPairCount_descFactorial (n m j : ℕ) :
    shellAverage n m (fun w => ((equalPairCount w).descFactorial j : ℝ)) =
      ∑ e : Fin j ↪ OrderedPair n,
        shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2) := by
  classical
  unfold shellAverage
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ w : NaturalShell n m, ((equalPairCount w).descFactorial j : ℝ)) =
      ∑ e : Fin j ↪ OrderedPair n,
        (Fintype.card {w : NaturalShell n m //
          ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2} : ℝ) := by
    exact_mod_cast sum_equalPairCount_descFactorial n m j
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [shellProb_eq_card_div]

/-- Reachability equivalence relation generated by a finite set of ordered pairs `E`. -/
def edgeReach {n : ℕ} (E : Finset (OrderedPair n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun a b => ∃ p ∈ E, (p.1.1 = a ∧ p.1.2 = b) ∨ (p.1.1 = b ∧ p.1.2 = a))

theorem edgeReach_equiv {n : ℕ} (E : Finset (OrderedPair n)) :
    Equivalence (edgeReach E) :=
  Relation.EqvGen.is_equivalence _

theorem edgeReach_eq_of_eq {n m : ℕ} {E : Finset (OrderedPair n)} {w : NaturalShell n m}
    (hw : ∀ p ∈ E, w.1 p.1.1 = w.1 p.1.2) {a b : Fin n} (hab : edgeReach E a b) :
    w.1 a = w.1 b := by
  induction hab with
  | rel x y h =>
    obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact hw p hp
    · exact (hw p hp).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Vertices incident to a finite set of ordered pairs `E`. -/
def edgeVerts {n : ℕ} (E : Finset (OrderedPair n)) : Finset (Fin n) :=
  E.biUnion (fun p => {p.1.1, p.1.2})

/-- Connected components of `edgeReach E` restricted to a vertex set `V`. -/
noncomputable def edgeBlocks {n : ℕ} (V : Finset (Fin n)) (E : Finset (OrderedPair n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact V.image (fun x => V.filter (fun y => edgeReach E x y))

theorem edgeBlocks_nonempty {n : ℕ} (V : Finset (Fin n)) (E : Finset (OrderedPair n)) :
    ∀ B ∈ edgeBlocks V E, B.Nonempty := by
  classical
  intro B hB
  simp only [edgeBlocks, Finset.mem_image] at hB
  obtain ⟨x, hxV, rfl⟩ := hB
  exact ⟨x, Finset.mem_filter.mpr ⟨hxV, (edgeReach_equiv E).refl x⟩⟩

theorem edgeBlocks_disjoint {n : ℕ} (V : Finset (Fin n)) (E : Finset (OrderedPair n)) :
    ((edgeBlocks V E : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  intro B₁ hB₁ B₂ hB₂ hne
  simp only [Finset.mem_coe, edgeBlocks, Finset.mem_image] at hB₁ hB₂
  obtain ⟨x₁, hx₁, rfl⟩ := hB₁
  obtain ⟨x₂, hx₂, rfl⟩ := hB₂
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  have r₁ : edgeReach E x₁ y := (Finset.mem_filter.mp hy₁).2
  have r₂ : edgeReach E x₂ y := (Finset.mem_filter.mp hy₂).2
  have r₁₂ : edgeReach E x₁ x₂ :=
    (edgeReach_equiv E).trans r₁ ((edgeReach_equiv E).symm r₂)
  apply hne
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hz, h⟩ => ⟨hz, (edgeReach_equiv E).trans ((edgeReach_equiv E).symm r₁₂) h⟩,
    fun ⟨hz, h⟩ => ⟨hz, (edgeReach_equiv E).trans r₁₂ h⟩⟩

theorem edgeBlocks_biUnion {n : ℕ} (V : Finset (Fin n)) (E : Finset (OrderedPair n)) :
    (edgeBlocks V E).biUnion id = V := by
  classical
  ext y
  simp only [Finset.mem_biUnion, edgeBlocks, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨B, ⟨x, _, rfl⟩, hyB⟩
    exact (Finset.mem_filter.mp hyB).1
  · intro hyV
    exact ⟨V.filter (fun z => edgeReach E y z), ⟨y, hyV, rfl⟩,
      Finset.mem_filter.mpr ⟨hyV, (edgeReach_equiv E).refl y⟩⟩

theorem constantOnBlocks_edgeBlocks {n m : ℕ} (V : Finset (Fin n))
    (E : Finset (OrderedPair n)) {w : NaturalShell n m}
    (hw : ∀ p ∈ E, w.1 p.1.1 = w.1 p.1.2) :
    ConstantOnBlocks (edgeBlocks V E) w := by
  classical
  intro B hB i hi j hj
  simp only [edgeBlocks, Finset.mem_image] at hB
  obtain ⟨x, _, rfl⟩ := hB
  have ri : edgeReach E x i := (Finset.mem_filter.mp hi).2
  have rj : edgeReach E x j := (Finset.mem_filter.mp hj).2
  exact (edgeReach_eq_of_eq hw ri).symm.trans (edgeReach_eq_of_eq hw rj)

private theorem edgeReach_insert_iff {n : ℕ} (E : Finset (OrderedPair n)) (p : OrderedPair n)
    (x y : Fin n) :
    edgeReach (insert p E) x y ↔
      edgeReach E x y ∨
        (edgeReach E x p.1.1 ∧ edgeReach E p.1.2 y) ∨
        (edgeReach E x p.1.2 ∧ edgeReach E p.1.1 y) := by
  set a := p.1.1
  set b := p.1.2
  have heqE := edgeReach_equiv E
  have heqI := edgeReach_equiv (insert p E)
  have hsub : ∀ u v, edgeReach E u v → edgeReach (insert p E) u v := by
    intro u v huv
    induction huv with
    | rel s t h =>
      obtain ⟨q, hq, hst⟩ := h
      exact Relation.EqvGen.rel s t ⟨q, Finset.mem_insert_of_mem hq, hst⟩
    | refl s => exact heqI.refl s
    | symm _ _ _ ih => exact heqI.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact heqI.trans ih₁ ih₂
  have hpab : edgeReach (insert p E) a b :=
    Relation.EqvGen.rel a b ⟨p, Finset.mem_insert_self p E, Or.inl ⟨rfl, rfl⟩⟩
  constructor
  · intro h
    induction h with
    | rel s t hst =>
      obtain ⟨q, hq, hcases⟩ := hst
      rcases Finset.mem_insert.mp hq with rfl | hqE
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨heqE.refl _, heqE.refl _⟩)
        · exact Or.inr (Or.inr ⟨heqE.refl _, heqE.refl _⟩)
      · exact Or.inl (Relation.EqvGen.rel s t ⟨q, hqE, hcases⟩)
    | refl s => exact Or.inl (heqE.refl s)
    | symm s t _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (heqE.symm h)
      · exact Or.inr (Or.inr ⟨heqE.symm h2, heqE.symm h1⟩)
      · exact Or.inr (Or.inl ⟨heqE.symm h2, heqE.symm h1⟩)
    | trans s t u _ _ ih₁ ih₂ =>
      rcases ih₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
        rcases ih₂ with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
      · exact Or.inl (heqE.trans h1 h2)
      · exact Or.inr (Or.inl ⟨heqE.trans h1 h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨heqE.trans h1 h2b, h2a⟩)
      · exact Or.inr (Or.inl ⟨h1a, heqE.trans h1b h2⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
      · exact Or.inl (heqE.trans h1a h2a)
      · exact Or.inr (Or.inr ⟨h1b, heqE.trans h1a h2⟩)
      · exact Or.inl (heqE.trans h1b h2b)
      · exact Or.inr (Or.inr ⟨h1b, h2a⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hsub x y h
    · exact heqI.trans (heqI.trans (hsub x a h1) hpab) (hsub b y h2)
    · exact heqI.trans (heqI.trans (hsub x b h1) (heqI.symm hpab)) (hsub a y h2)

private theorem edgeReach_empty_iff {n : ℕ} (x y : Fin n) :
    edgeReach ∅ x y ↔ x = y := by
  constructor
  · intro hr
    induction hr with
    | rel _ _ h => obtain ⟨_, hp, _⟩ := h; exact absurd hp (Finset.notMem_empty _)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl; exact (edgeReach_equiv ∅).refl x

/-- Adding one edge merges at most two connected components, so rank `|V| - c ≤ |E|`. -/
theorem edgeRank_le_card {n : ℕ} (V : Finset (Fin n)) (E : Finset (OrderedPair n)) :
    V.card - (edgeBlocks V E).card ≤ E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have hEq : edgeBlocks V ∅ = V.image (fun x => ({x} : Finset (Fin n))) := by
      unfold edgeBlocks
      refine Finset.image_congr (fun x hx => ?_)
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, edgeReach_empty_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hx, h.symm⟩⟩
    have hcard : (edgeBlocks V ∅).card = V.card := by
      rw [hEq, Finset.card_image_of_injective _ Finset.singleton_injective]
    omega
  | @insert p E hpE ih =>
    -- Every block of `insert p E` either equals an existing block of `E` or is `C_a ∪ C_b`.
    set Ca := V.filter (fun y => edgeReach E p.1.1 y)
    set Cb := V.filter (fun y => edgeReach E p.1.2 y)
    have hsub : edgeBlocks V E ⊆ insert Ca (insert Cb (edgeBlocks V (insert p E))) := by
      intro B hB
      simp only [edgeBlocks, Finset.mem_image] at hB
      obtain ⟨x, hxV, rfl⟩ := hB
      simp only [Finset.mem_insert]
      by_cases hxa : edgeReach E x p.1.1
      · left
        ext y; simp only [Ca, Finset.mem_filter]
        exact ⟨fun ⟨hy, hxy⟩ =>
          ⟨hy, (edgeReach_equiv E).trans ((edgeReach_equiv E).symm hxa) hxy⟩,
          fun ⟨hy, hay⟩ => ⟨hy, (edgeReach_equiv E).trans hxa hay⟩⟩
      · by_cases hxb : edgeReach E x p.1.2
        · right; left
          ext y; simp only [Cb, Finset.mem_filter]
          exact ⟨fun ⟨hy, hxy⟩ =>
            ⟨hy, (edgeReach_equiv E).trans ((edgeReach_equiv E).symm hxb) hxy⟩,
            fun ⟨hy, hby⟩ => ⟨hy, (edgeReach_equiv E).trans hxb hby⟩⟩
        · right; right
          simp only [edgeBlocks, Finset.mem_image]
          refine ⟨x, hxV, ?_⟩
          ext y; simp only [Finset.mem_filter, edgeReach_insert_iff]
          constructor
          · rintro ⟨hy, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact ⟨hy, h⟩
            · exact absurd h1 hxa
            · exact absurd h1 hxb
          · rintro ⟨hy, h⟩; exact ⟨hy, Or.inl h⟩
    -- Even sharper: if `B` is `Ca` or `Cb` and `B ∈ edgeBlocks V E`, then `Ca ∪ Cb` is in
    -- `edgeBlocks V (insert p E)`, so `(edgeBlocks V E).card ≤ (edgeBlocks V (insert p E)).card+1`.
    have hcard_le : (edgeBlocks V E).card ≤ (edgeBlocks V (insert p E)).card + 1 := by
      by_cases hCa : Ca ∈ edgeBlocks V E
      · have hCab : Ca ∪ Cb ∈ edgeBlocks V (insert p E) := by
          simp only [edgeBlocks, Finset.mem_image] at hCa ⊢
          obtain ⟨x, hxV, hxEq⟩ := hCa
          refine ⟨x, hxV, ?_⟩
          have hxa : edgeReach E x p.1.1 := by
            have hmem : x ∈ Ca := by
              rw [← hxEq]; exact Finset.mem_filter.mpr ⟨hxV, (edgeReach_equiv E).refl x⟩
            exact (edgeReach_equiv E).symm (Finset.mem_filter.mp hmem).2
          ext y
          simp only [Finset.mem_filter, Finset.mem_union, Ca, Cb, edgeReach_insert_iff]
          constructor
          · rintro ⟨hy, h | ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · left; exact ⟨hy, (edgeReach_equiv E).trans ((edgeReach_equiv E).symm hxa) h⟩
            · right; exact ⟨hy, h2⟩
            · left; exact ⟨hy, h2⟩
          · rintro (⟨hy, h1⟩ | ⟨hy, h2⟩)
            · exact ⟨hy, Or.inl ((edgeReach_equiv E).trans hxa h1)⟩
            · exact ⟨hy, Or.inr (Or.inl ⟨hxa, h2⟩)⟩
        have hsub' : edgeBlocks V E \ {Ca} ⊆ insert Cb (edgeBlocks V (insert p E)) := by
          intro B hB
          obtain ⟨hBE, hBne⟩ := Finset.mem_sdiff.mp hB
          have hmem := hsub hBE
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hBne ⊢
          rcases hmem with rfl | h | h
          · exact absurd rfl hBne
          · exact Or.inl h
          · exact Or.inr h
        have h1 : (edgeBlocks V E).card - 1 ≤ (insert Cb (edgeBlocks V (insert p E))).card := by
          have := Finset.card_le_card hsub'
          rwa [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hCa),
            Finset.card_singleton] at this
        by_cases hCb : Cb ∈ edgeBlocks V E
        · -- Actually `Ca ∪ Cb` is already counted in `edgeBlocks V (insert p E)`, so
          -- `edgeBlocks V E \ {Ca, Cb} ⊆ edgeBlocks V (insert p E) \ {Ca ∪ Cb}`!
          have hsub2 : edgeBlocks V E \ {Ca, Cb} ⊆ edgeBlocks V (insert p E) \ {Ca ∪ Cb} := by
            intro B hB
            obtain ⟨hBE, hBnot⟩ := Finset.mem_sdiff.mp hB
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hBnot
            have hBI : B ∈ edgeBlocks V (insert p E) := by
              have hmem := hsub hBE
              simp only [Finset.mem_insert] at hmem
              rcases hmem with rfl | rfl | h
              · exact absurd rfl hBnot.1
              · exact absurd rfl hBnot.2
              · exact h
            refine Finset.mem_sdiff.mpr ⟨hBI, ?_⟩
            intro hEq
            simp only [Finset.mem_singleton] at hEq
            have hdisj_B : Disjoint B Ca :=
              edgeBlocks_disjoint V E hBE hCa hBnot.1
            obtain ⟨x, hxCa⟩ := edgeBlocks_nonempty V E Ca hCa
            have hxB : x ∈ B := hEq ▸ Finset.mem_union_left Cb hxCa
            exact Finset.disjoint_left.mp hdisj_B hxB hxCa
          have hle2 := Finset.card_le_card hsub2
          have hcard_rhs : (edgeBlocks V (insert p E) \ {Ca ∪ Cb}).card =
              (edgeBlocks V (insert p E)).card - 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hCab),
              Finset.card_singleton]
          have hcard_lhs : (edgeBlocks V E).card - 2 ≤ (edgeBlocks V E \ {Ca, Cb}).card := by
            have h1' : (edgeBlocks V E \ {Ca, Cb}).card + ({Ca, Cb} : Finset _).card ≥
                (edgeBlocks V E).card := by
              have := Finset.card_sdiff_add_card_inter (edgeBlocks V E) {Ca, Cb}
              have hinter : (edgeBlocks V E ∩ {Ca, Cb}).card ≤ ({Ca, Cb} : Finset _).card :=
                Finset.card_le_card Finset.inter_subset_right
              omega
            have hpair : ({Ca, Cb} : Finset _).card ≤ 2 := Finset.card_le_two
            omega
          have hposI : 1 ≤ (edgeBlocks V (insert p E)).card :=
            Finset.card_pos.mpr ⟨Ca ∪ Cb, hCab⟩
          omega
        · have hsub2 : edgeBlocks V E \ {Ca} ⊆ edgeBlocks V (insert p E) := by
            intro B hB
            obtain ⟨hBE, hBnot⟩ := Finset.mem_sdiff.mp hB
            simp only [Finset.mem_singleton] at hBnot
            have hmem := hsub hBE
            simp only [Finset.mem_insert] at hmem
            rcases hmem with rfl | rfl | h
            · exact absurd rfl hBnot
            · exact absurd hBE hCb
            · exact h
          have hle2 := Finset.card_le_card hsub2
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hCa),
            Finset.card_singleton] at hle2
          omega
      · have hsub2 : edgeBlocks V E ⊆ insert Cb (edgeBlocks V (insert p E)) := by
          intro B hB
          have hmem := hsub hB
          simp only [Finset.mem_insert] at hmem ⊢
          rcases hmem with rfl | h | h
          · exact absurd hB hCa
          · exact Or.inl h
          · exact Or.inr h
        have hle2 := Finset.card_le_card hsub2
        have hle3 : (insert Cb (edgeBlocks V (insert p E))).card ≤
            (edgeBlocks V (insert p E)).card + 1 := Finset.card_insert_le _ _
        omega
    rw [Finset.card_insert_of_notMem hpE]
    omega

/-- Every connected component of `edgeVerts E` has size at least 2. -/
theorem two_le_card_edgeBlocks {n : ℕ} (E : Finset (OrderedPair n)) :
    ∀ B ∈ edgeBlocks (edgeVerts E) E, 2 ≤ B.card := by
  classical
  intro B hB
  simp only [edgeBlocks, Finset.mem_image] at hB
  obtain ⟨x, hxV, rfl⟩ := hB
  obtain ⟨p, hpE, hxp⟩ := Finset.mem_biUnion.mp hxV
  have hsub : ({p.1.1, p.1.2} : Finset (Fin n)) ⊆
      (edgeVerts E).filter (fun y => edgeReach E x y) := by
    intro y hy
    have hp1V : p.1.1 ∈ edgeVerts E :=
      Finset.mem_biUnion.mpr ⟨p, hpE, by simp⟩
    have hp2V : p.1.2 ∈ edgeVerts E :=
      Finset.mem_biUnion.mpr ⟨p, hpE, by simp⟩
    have hr12 : edgeReach E p.1.1 p.1.2 :=
      Relation.EqvGen.rel _ _ ⟨p, hpE, Or.inl ⟨rfl, rfl⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxp hy
    simp only [Finset.mem_filter]
    rcases hxp with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨hp1V, (edgeReach_equiv E).refl _⟩
    · exact ⟨hp2V, hr12⟩
    · exact ⟨hp1V, (edgeReach_equiv E).symm hr12⟩
    · exact ⟨hp2V, (edgeReach_equiv E).refl _⟩
  calc
    2 = ({p.1.1, p.1.2} : Finset (Fin n)).card := (Finset.card_pair (ne_of_lt p.2)).symm
    _ ≤ ((edgeVerts E).filter (fun y => edgeReach E x y)).card := Finset.card_le_card hsub

/-- For any overlapping edge set (`|V(E)| < 2 |E|`), `|V(E)| + 1 ≤ 2 * rank(E)`. -/
theorem edgeVerts_add_one_le_two_mul_rank_of_lt {n : ℕ} (E : Finset (OrderedPair n))
    (hlt : (edgeVerts E).card < 2 * E.card) :
    (edgeVerts E).card + 1 ≤ 2 * ((edgeVerts E).card - (edgeBlocks (edgeVerts E) E).card) := by
  classical
  have hsum : (edgeVerts E).card =
      ∑ B ∈ edgeBlocks (edgeVerts E) E, B.card := by
    conv_lhs => rw [← edgeBlocks_biUnion (edgeVerts E) E]
    exact Finset.card_biUnion (fun B₁ h₁ B₂ h₂ hne => edgeBlocks_disjoint _ _ h₁ h₂ hne)
  have hex3 : ∃ B₀ ∈ edgeBlocks (edgeVerts E) E, 3 ≤ B₀.card := by
    by_contra hno
    push Not at hno
    have hall2 : ∀ B ∈ edgeBlocks (edgeVerts E) E, B.card = 2 := by
      intro B hB
      have hge2 := two_le_card_edgeBlocks E B hB
      have hlt3 := hno B hB
      omega
    -- Every edge `p ∈ E` maps injectively to its 2-element block `{p.1.1, p.1.2}`.
    have hinj : E.card ≤ (edgeBlocks (edgeVerts E) E).card := by
      refine Finset.card_le_card_of_injOn (fun p => ({p.1.1, p.1.2} : Finset (Fin n))) ?_ ?_
      · intro p hpE
        have hp1V : p.1.1 ∈ edgeVerts E := Finset.mem_biUnion.mpr ⟨p, hpE, by simp⟩
        have hp2V : p.1.2 ∈ edgeVerts E := Finset.mem_biUnion.mpr ⟨p, hpE, by simp⟩
        set B := (edgeVerts E).filter (fun y => edgeReach E p.1.1 y)
        have hBmem : B ∈ edgeBlocks (edgeVerts E) E := by
          unfold edgeBlocks; exact Finset.mem_image.mpr ⟨p.1.1, hp1V, rfl⟩
        have hsub : ({p.1.1, p.1.2} : Finset (Fin n)) ⊆ B := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [B, Finset.mem_filter]
          rcases hy with rfl | rfl
          · exact ⟨hp1V, (edgeReach_equiv E).refl _⟩
          · exact ⟨hp2V, Relation.EqvGen.rel _ _ ⟨p, hpE, Or.inl ⟨rfl, rfl⟩⟩⟩
        have heqB : ({p.1.1, p.1.2} : Finset (Fin n)) = B :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [hall2 B hBmem, Finset.card_pair (ne_of_lt p.2)])
        have hmemB : ({p.1.1, p.1.2} : Finset (Fin n)) ∈ edgeBlocks (edgeVerts E) E := by
          rw [heqB]; exact hBmem
        exact Finset.mem_coe.mpr hmemB
      · intro p₁ _ p₂ _ heq
        dsimp only at heq
        have h1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
        have h2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        apply Subtype.ext; apply Prod.ext
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (ne_of_lt p₁.2)
          · exact h1
          · exact absurd (lt_trans (h1 ▸ p₁.2) (h2 ▸ p₂.2)) (lt_irrefl _)
          · exact absurd (h1.trans h2.symm) (ne_of_lt p₁.2)
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (ne_of_lt p₁.2)
          · exact h2
          · exact absurd (lt_trans (h1 ▸ p₁.2) (h2 ▸ p₂.2)) (lt_irrefl _)
          · exact absurd (h1.trans h2.symm) (ne_of_lt p₁.2)
    have hV2 : (edgeVerts E).card = 2 * (edgeBlocks (edgeVerts E) E).card := by
      rw [hsum, Finset.sum_congr rfl (fun B hB => hall2 B hB), Finset.sum_const, smul_eq_mul,
        mul_comm]
    omega
  obtain ⟨B₀, hB₀, hB₀3⟩ := hex3
  have hge : 2 * (edgeBlocks (edgeVerts E) E).card + 1 ≤ (edgeVerts E).card := by
    rw [hsum, ← Finset.add_sum_erase _ _ hB₀]
    have hrest : 2 * ((edgeBlocks (edgeVerts E) E).erase B₀).card ≤
        ∑ B ∈ (edgeBlocks (edgeVerts E) E).erase B₀, B.card := by
      calc
        2 * ((edgeBlocks (edgeVerts E) E).erase B₀).card
          = ∑ _B ∈ (edgeBlocks (edgeVerts E) E).erase B₀, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ B ∈ (edgeBlocks (edgeVerts E) E).erase B₀, B.card :=
          Finset.sum_le_sum (fun B hB =>
            two_le_card_edgeBlocks E B (Finset.mem_of_mem_erase hB))
    have herase : ((edgeBlocks (edgeVerts E) E).erase B₀).card + 1 =
        (edgeBlocks (edgeVerts E) E).card := Finset.card_erase_add_one hB₀
    omega
  omega

/-- Counting embeddings `e : Fin j ↪ OrderedPair n` with prescribed vertex-set cardinality `v`. -/
theorem card_embeddings_with_verts_card_le (n j v : ℕ) :
    Fintype.card {e : Fin j ↪ OrderedPair n //
        (edgeVerts (Finset.univ.map e)).card = v} ≤
      n ^ v * (v ^ 2) ^ j := by
  classical
  have hpow : Fintype.card {e : Fin j ↪ OrderedPair n //
      (edgeVerts (Finset.univ.map e)).card = v} ≤
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
        Fintype.card {e : Fin j ↪ OrderedPair n // edgeVerts (Finset.univ.map e) = V} := by
    have heq : Fintype.card {e : Fin j ↪ OrderedPair n //
        (edgeVerts (Finset.univ.map e)).card = v} =
        Fintype.card (Σ V : {V : Finset (Fin n) //
            V ∈ (Finset.univ : Finset (Fin n)).powersetCard v},
          {e : Fin j ↪ OrderedPair n // edgeVerts (Finset.univ.map e) = V.1}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨e, he⟩ =>
            ⟨⟨edgeVerts (Finset.univ.map e),
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩⟩, ⟨e, rfl⟩⟩
          invFun := fun ⟨⟨V, hV⟩, ⟨e, he⟩⟩ =>
            ⟨e, he.symm ▸ (Finset.mem_powersetCard.mp hV).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨V, hV⟩, ⟨e, he⟩⟩ => by
            cases he; rfl }
    rw [heq, Fintype.card_sigma]
    rw [Finset.sum_subtype ((Finset.univ : Finset (Fin n)).powersetCard v)
      (fun _ => Iff.rfl)
      (fun V => Fintype.card {e : Fin j ↪ OrderedPair n // edgeVerts (Finset.univ.map e) = V})]
  have hfib : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v,
      Fintype.card {e : Fin j ↪ OrderedPair n // edgeVerts (Finset.univ.map e) = V} ≤
        (v ^ 2) ^ j := by
    intro V hV
    have hVcard : V.card = v := (Finset.mem_powersetCard.mp hV).2
    let f : {e : Fin j ↪ OrderedPair n // edgeVerts (Finset.univ.map e) = V} →
        (Fin j → {x : Fin n // x ∈ V} × {x : Fin n // x ∈ V}) :=
      fun ⟨e, he⟩ r =>
        have hmem : e r ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩
        (⟨(e r).1.1, he ▸ Finset.mem_biUnion.mpr ⟨e r, hmem, by simp⟩⟩,
         ⟨(e r).1.2, he ▸ Finset.mem_biUnion.mpr ⟨e r, hmem, by simp⟩⟩)
    have hfinj : Function.Injective f := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      apply Subtype.ext; apply Function.Embedding.ext; intro r
      have hr := congrFun hEq r
      apply Subtype.ext; apply Prod.ext
      · exact congrArg (fun p => p.1.1) hr
      · exact congrArg (fun p => p.2.1) hr
    calc
      Fintype.card {e : Fin j ↪ OrderedPair n // edgeVerts (Finset.univ.map e) = V}
        ≤ Fintype.card (Fin j → {x : Fin n // x ∈ V} × {x : Fin n // x ∈ V}) :=
          Fintype.card_le_of_injective f hfinj
      _ = (V.card * V.card) ^ j := by
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      _ = (v ^ 2) ^ j := by rw [hVcard, sq]
  calc
    Fintype.card {e : Fin j ↪ OrderedPair n // (edgeVerts (Finset.univ.map e)).card = v}
      ≤ ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard v, (v ^ 2) ^ j :=
        le_trans hpow (Finset.sum_le_sum hfib)
    _ = (n.choose v) * (v ^ 2) ^ j := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ n ^ v * (v ^ 2) ^ j := by
        refine Nat.mul_le_mul_right _ ?_
        have h1 : n.choose v ≤ v.factorial * n.choose v :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos v)
        have h2 : v.factorial * n.choose v = n.descFactorial v :=
          (Nat.descFactorial_eq_factorial_mul_choose n v).symm
        exact le_trans h1 (h2 ▸ Nat.descFactorial_le_pow n v)

/-- Compositions in `NaturalShell n m` satisfying the `j` fixed disjoint pair equalities
    `w (2 r) = w (2 r + 1)` for `r < j` (whenever `2 r + 1 < n`). -/
def FixedDisjointPairs (n j m : ℕ) :=
  {w : NaturalShell n m //
    ∀ (r : Fin j) (hr : 2 * r.1 + 1 < n),
      w.1 ⟨2 * r.1, by omega⟩ = w.1 ⟨2 * r.1 + 1, hr⟩}

noncomputable instance fixedDisjointPairsFintype (n j m : ℕ) :
    Fintype (FixedDisjointPairs n j m) := by
  classical
  unfold FixedDisjointPairs
  infer_instance

/-- Count `a_m = disjointPairCount n j m` of weak compositions satisfying `j` fixed
    disjoint pair equalities. -/
noncomputable def disjointPairCount (n j m : ℕ) : ℕ :=
  Fintype.card (FixedDisjointPairs n j m)

/-- **Exact disjoint-pair binomial identity:** for `2 j < n`,
    `∑_{r=0}^{min j m} binom(j, r) * disjointPairCount n j (m - r) = compCard (n - j) m`. -/
theorem sum_choose_mul_disjointPairCount {n j : ℕ} (hj : 2 * j < n) (m : ℕ) :
    (∑ r ∈ Finset.range (min j m + 1), Nat.choose j r * disjointPairCount n j (m - r)) =
      compCard (n - j) m := by
  classical
  -- Direct parity-splitting bijection:
  -- `NaturalShell (n - j) m ≃ Σ S : OddIdx, FixedDisjointPairs n j (m - S.1.card)`.
  let OddIdx := {S : Finset (Fin j) // S.card ≤ m}
  let RHS := Σ S : OddIdx, FixedDisjointPairs n j (m - S.1.card)
  -- Helper to split a sum over `Fin (n - j)` into the first `j` and remaining `n - 2j` entries.
  have hsum_split_nj : ∀ (f : Fin (n - j) → ℕ),
      (∑ i : Fin (n - j), f i) =
        (∑ r : Fin j, f ⟨r.1, by omega⟩) +
        (∑ t : Fin (n - 2 * j), f ⟨j + t.1, by omega⟩) := by
    intro f
    have h1 : (∑ i : Fin (n - j), f i) =
        ∑ k ∈ Finset.range (n - j), if h : k < n - j then f ⟨k, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    have h2 : (∑ r : Fin j, f ⟨r.1, by omega⟩) =
        ∑ k ∈ Finset.range j, if h : k < n - j then f ⟨k, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun r _ => by simp [show r.1 < n - j by omega])
    have h3 : (∑ t : Fin (n - 2 * j), f ⟨j + t.1, by omega⟩) =
        ∑ t ∈ Finset.range (n - 2 * j), if h : j + t < n - j then f ⟨j + t, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun t _ => by simp [show j + t.1 < n - j by omega])
    rw [h1, h2, h3]
    have hsplit : n - j = j + (n - 2 * j) := by omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add]
  -- Helper to split a sum over `Fin n` into `j` pairs `(2r, 2r+1)` and `n - 2j` free entries.
  have hsum_split_n : ∀ (g : Fin n → ℕ),
      (∑ i : Fin n, g i) =
        (∑ r : Fin j, (g ⟨2 * r.1, by omega⟩ + g ⟨2 * r.1 + 1, by omega⟩)) +
        (∑ t : Fin (n - 2 * j), g ⟨2 * j + t.1, by omega⟩) := by
    intro g
    have h1 : (∑ i : Fin n, g i) =
        ∑ k ∈ Finset.range n, if h : k < n then g ⟨k, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    have h3 : (∑ t : Fin (n - 2 * j), g ⟨2 * j + t.1, by omega⟩) =
        ∑ t ∈ Finset.range (n - 2 * j), if h : 2 * j + t < n then g ⟨2 * j + t, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun t _ => by simp [show 2 * j + t.1 < n by omega])
    have hpairs : ∀ k : ℕ, k ≤ j →
        (∑ i ∈ Finset.range (2 * k), if h : i < n then g ⟨i, h⟩ else 0) =
          ∑ r ∈ Finset.range k,
            if h : 2 * r + 1 < n then g ⟨2 * r, by omega⟩ + g ⟨2 * r + 1, h⟩ else 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          ih (by omega)]
        have hlt1 : 2 * k < n := by omega
        have hlt2 : 2 * k + 1 < n := by omega
        simp [hlt1, hlt2, add_assoc]
    have h2 : (∑ r : Fin j, (g ⟨2 * r.1, by omega⟩ + g ⟨2 * r.1 + 1, by omega⟩)) =
        ∑ r ∈ Finset.range j,
          if h : 2 * r + 1 < n then g ⟨2 * r, by omega⟩ + g ⟨2 * r + 1, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun r _ => by simp [show 2 * r.1 + 1 < n by omega])
    rw [h1, h2, h3]
    have hsplit : n = 2 * j + (n - 2 * j) := by omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add, hpairs j le_rfl]
  -- Forward map `NaturalShell (n - j) m → RHS`.
  let toRHS : NaturalShell (n - j) m → RHS := fun u =>
    let S : Finset (Fin j) := Finset.univ.filter (fun r : Fin j => u.1 ⟨r.1, by omega⟩ % 2 = 1)
    have hScard_eq : S.card = ∑ r : Fin j, u.1 ⟨r.1, by omega⟩ % 2 := by
      have h1 : (∑ r : Fin j, u.1 ⟨r.1, by omega⟩ % 2) =
          ∑ r : Fin j, if u.1 ⟨r.1, by omega⟩ % 2 = 1 then 1 else 0 := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hlt : u.1 ⟨r.1, by omega⟩ % 2 < 2 := Nat.mod_lt _ (by omega)
        split_ifs <;> omega
      rw [h1, Finset.sum_boole]
      simp [S]
    have hS_le : S.card ≤ m := by
      rw [hScard_eq]
      calc
        (∑ r : Fin j, u.1 ⟨r.1, by omega⟩ % 2)
          ≤ ∑ r : Fin j, u.1 ⟨r.1, by omega⟩ :=
            Finset.sum_le_sum (fun r _ => Nat.mod_le _ 2)
        _ ≤ (∑ r : Fin j, u.1 ⟨r.1, by omega⟩) +
              (∑ t : Fin (n - 2 * j), u.1 ⟨j + t.1, by omega⟩) := Nat.le_add_right _ _
        _ = m := by rw [← hsum_split_nj u.1, u.2]
    let wfun : Fin n → ℕ := fun i =>
      if h : i.1 < 2 * j then u.1 ⟨i.1 / 2, by omega⟩ / 2
      else u.1 ⟨i.1 - j, by omega⟩
    have hwsum : (∑ i : Fin n, wfun i) = m - S.card := by
      rw [hsum_split_n wfun]
      have hpairs : (∑ r : Fin j, (wfun ⟨2 * r.1, by omega⟩ + wfun ⟨2 * r.1 + 1, by omega⟩)) =
          ∑ r : Fin j, 2 * (u.1 ⟨r.1, by omega⟩ / 2) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have h1 : 2 * r.1 < 2 * j := by omega
        have h2 : 2 * r.1 + 1 < 2 * j := by omega
        have hd1 : (2 * r.1) / 2 = r.1 := by omega
        have hd2 : (2 * r.1 + 1) / 2 = r.1 := by omega
        simp only [wfun, h1, h2, ↓reduceDIte, hd1, hd2]
        omega
      have hfree : (∑ t : Fin (n - 2 * j), wfun ⟨2 * j + t.1, by omega⟩) =
          ∑ t : Fin (n - 2 * j), u.1 ⟨j + t.1, by omega⟩ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have hge : ¬ (2 * j + t.1 < 2 * j) := by omega
        have hsub : 2 * j + t.1 - j = j + t.1 := by omega
        simp only [wfun, hge, ↓reduceDIte, hsub]
      rw [hpairs, hfree]
      have htot : (∑ r : Fin j, 2 * (u.1 ⟨r.1, by omega⟩ / 2)) +
          (∑ t : Fin (n - 2 * j), u.1 ⟨j + t.1, by omega⟩) + S.card = m := by
        rw [hScard_eq]
        have hcomb : (∑ r : Fin j, 2 * (u.1 ⟨r.1, by omega⟩ / 2)) +
            (∑ r : Fin j, u.1 ⟨r.1, by omega⟩ % 2) =
            ∑ r : Fin j, u.1 ⟨r.1, by omega⟩ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Nat.div_add_mod _ 2)
        have hu := u.2
        rw [hsum_split_nj u.1] at hu
        omega
      omega
    have hweq : ∀ (r : Fin j) (hr : 2 * r.1 + 1 < n),
        wfun ⟨2 * r.1, by omega⟩ = wfun ⟨2 * r.1 + 1, hr⟩ := by
      intro r _
      have h1 : 2 * r.1 < 2 * j := by omega
      have h2 : 2 * r.1 + 1 < 2 * j := by omega
      have hd1 : (2 * r.1) / 2 = r.1 := by omega
      have hd2 : (2 * r.1 + 1) / 2 = r.1 := by omega
      simp only [wfun, h1, h2, ↓reduceDIte, hd1, hd2]
    ⟨⟨S, hS_le⟩, ⟨⟨wfun, hwsum⟩, hweq⟩⟩
  -- Inverse map `RHS → NaturalShell (n - j) m`.
  let fromRHS : RHS → NaturalShell (n - j) m := fun ⟨⟨S, hS_le⟩, ⟨w, hweq⟩⟩ =>
    let ufun : Fin (n - j) → ℕ := fun i =>
      if h : i.1 < j then
        2 * w.1 ⟨2 * i.1, by omega⟩ + if (⟨i.1, h⟩ : Fin j) ∈ S then 1 else 0
      else w.1 ⟨i.1 + j, by omega⟩
    have husum : (∑ i : Fin (n - j), ufun i) = m := by
      rw [hsum_split_nj ufun]
      have h1 : (∑ r : Fin j, ufun ⟨r.1, by omega⟩) =
          (∑ r : Fin j, (w.1 ⟨2 * r.1, by omega⟩ + w.1 ⟨2 * r.1 + 1, by omega⟩)) + S.card := by
        have hite : (∑ r : Fin j, if r ∈ S then (1 : ℕ) else 0) = S.card := by
          rw [Finset.sum_boole]; simp
        calc
          (∑ r : Fin j, ufun ⟨r.1, by omega⟩)
            = ∑ r : Fin j, ((w.1 ⟨2 * r.1, by omega⟩ + w.1 ⟨2 * r.1 + 1, by omega⟩) +
                if r ∈ S then 1 else 0) := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              have hrj : r.1 < j := r.2
              have hpeq := hweq r (by omega)
              simp only [ufun, hrj, ↓reduceDIte, Fin.eta]
              omega
          _ = (∑ r : Fin j, (w.1 ⟨2 * r.1, by omega⟩ + w.1 ⟨2 * r.1 + 1, by omega⟩)) + S.card := by
              rw [Finset.sum_add_distrib, hite]
      have h2 : (∑ t : Fin (n - 2 * j), ufun ⟨j + t.1, by omega⟩) =
          ∑ t : Fin (n - 2 * j), w.1 ⟨2 * j + t.1, by omega⟩ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have hge : ¬ (j + t.1 < j) := by omega
        have hadd : j + t.1 + j = 2 * j + t.1 := by omega
        simp only [ufun, hge, ↓reduceDIte, hadd]
      rw [h1, h2, add_right_comm]
      have hw2 : (∑ r : Fin j, (w.1 ⟨2 * r.1, by omega⟩ + w.1 ⟨2 * r.1 + 1, by omega⟩)) +
          (∑ t : Fin (n - 2 * j), w.1 ⟨2 * j + t.1, by omega⟩) = m - S.card := by
        rw [← hsum_split_n w.1]; exact w.2
      rw [hw2, Nat.sub_add_cancel hS_le]
    ⟨ufun, husum⟩
  have hleft : Function.LeftInverse fromRHS toRHS := by
    intro u
    apply Subtype.ext; funext i
    by_cases hi : i.1 < j
    · have h2i : 2 * i.1 < 2 * j := by omega
      have hd : (2 * i.1) / 2 = i.1 := by omega
      have hi_eta : (⟨i.1, by omega⟩ : Fin (n - j)) = i := Fin.ext rfl
      simp only [fromRHS, toRHS, hi, h2i, ↓reduceDIte, hd, hi_eta, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hlt : u.1 i % 2 < 2 := Nat.mod_lt _ (by omega)
      have hdm := Nat.div_add_mod (u.1 i) 2
      split_ifs with hmod <;> omega
    · have h2i : ¬ (i.1 + j < 2 * j) := by omega
      have hsub : i.1 + j - j = i.1 := by omega
      simp only [fromRHS, toRHS, hi, h2i, ↓reduceDIte, hsub]
  have hright : Function.RightInverse fromRHS toRHS := by
    rintro ⟨⟨S, hS_le⟩, ⟨w, hweq⟩⟩
    have hSeq : Finset.univ.filter (fun r : Fin j => (fromRHS ⟨⟨S, hS_le⟩, ⟨w, hweq⟩⟩).1
        ⟨r.1, by omega⟩ % 2 = 1) = S := by
      ext r
      simp only [fromRHS, Finset.mem_filter, Finset.mem_univ, true_and, r.2, ↓reduceDIte, Fin.eta]
      by_cases hrS : r ∈ S <;> simp [hrS]
    have hfun : ∀ i : Fin n, (toRHS (fromRHS ⟨⟨S, hS_le⟩, ⟨w, hweq⟩⟩)).2.1.1 i = w.1 i := by
      intro i
      by_cases hi : i.1 < 2 * j
      · have hdiv : i.1 / 2 < j := by omega
        simp only [toRHS, fromRHS, hi, hdiv, ↓reduceDIte]
        have hquo : (2 * w.1 ⟨2 * (i.1 / 2), by omega⟩ +
            if (⟨i.1 / 2, hdiv⟩ : Fin j) ∈ S then 1 else 0) / 2 =
            w.1 ⟨2 * (i.1 / 2), by omega⟩ := by
          split_ifs <;> omega
        rw [hquo]
        rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact congrArg w.1 (Fin.ext (by dsimp; omega))
        · have hklt : k < j := by omega
          have hpeq := hweq ⟨k, hklt⟩ (by omega)
          have h1 : (⟨2 * (i.1 / 2), by omega⟩ : Fin n) = ⟨2 * k, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have h2 : (⟨2 * k + 1, by omega⟩ : Fin n) = i := by
            apply Fin.ext; dsimp; omega
          rw [h1, hpeq, h2]
      · have hge : ¬ (i.1 - j < j) := by omega
        simp only [toRHS, fromRHS, hi, hge, ↓reduceDIte]
        exact congrArg w.1 (Fin.ext (by dsimp; omega))
    rcases hpair : toRHS (fromRHS ⟨⟨S, hS_le⟩, ⟨w, hweq⟩⟩) with ⟨S', w'⟩
    have hS' : S' = ⟨S, hS_le⟩ := by
      have : S' = (toRHS (fromRHS ⟨⟨S, hS_le⟩, ⟨w, hweq⟩⟩)).1 := by rw [hpair]
      rw [this]; exact Subtype.ext hSeq
    subst hS'
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Subtype.ext; apply Subtype.ext; funext i
    have hi := hfun i
    rw [hpair] at hi
    exact hi
  let eEquiv : NaturalShell (n - j) m ≃ RHS :=
    { toFun := toRHS, invFun := fromRHS, left_inv := hleft, right_inv := hright }
  have hcard : compCard (n - j) m =
      ∑ S : OddIdx, disjointPairCount n j (m - S.1.card) := by
    rw [← card_naturalShell_eq_compCard (by omega : 1 ≤ n - j) m,
      Fintype.card_congr eEquiv, Fintype.card_sigma]
    rfl
  rw [hcard]
  -- Group `OddIdx` by cardinality `r ∈ Finset.range (min j m + 1)`.
  have hodd_sum : (∑ S : OddIdx, disjointPairCount n j (m - S.1.card)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin j))).filter (fun S => S.card ≤ m),
        disjointPairCount n j (m - S.card) := by
    exact (Finset.sum_subtype
      ((Finset.univ : Finset (Finset (Fin j))).filter (fun S => S.card ≤ m))
      (fun S => by simp)
      (fun S => disjointPairCount n j (m - S.card))).symm
  rw [hodd_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin j))).filter (fun S => S.card ≤ m))
    (t := Finset.range (min j m + 1))
    (g := fun S : Finset (Fin j) => S.card)
    (fun S hS => by
      have hle_m : S.card ≤ m := (Finset.mem_filter.mp hS).2
      have hle_j : S.card ≤ j := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ S
      exact Finset.mem_range.mpr (by omega))]
  symm
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr_le : r ≤ min j m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfib_eq : ((Finset.univ : Finset (Finset (Fin j))).filter (fun S => S.card ≤ m)).filter
      (fun S => S.card = r) = (Finset.univ : Finset (Fin j)).powersetCard r := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · exact fun ⟨_, h⟩ => h
    · intro h; exact ⟨by omega, h⟩
  rw [hfib_eq]
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin j)).powersetCard r, disjointPairCount n j (m - S.card))
      = ∑ _S ∈ (Finset.univ : Finset (Fin j)).powersetCard r, disjointPairCount n j (m - r) :=
        Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
    _ = Nat.choose j r * disjointPairCount n j (m - r) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

/-- Monotonicity of `disjointPairCount n j m` in `m` whenever `2 j < n`. -/
theorem disjointPairCount_mono_step {n j : ℕ} (hj : 2 * j < n) (m : ℕ) :
    disjointPairCount n j m ≤ disjointPairCount n j (m + 1) := by
  classical
  -- Add 1 to the free coordinate `⟨2 * j, hj⟩`.
  let φ : FixedDisjointPairs n j m → FixedDisjointPairs n j (m + 1) := fun w =>
    let f : Fin n → ℕ := fun i => if i = ⟨2 * j, hj⟩ then w.1.1 i + 1 else w.1.1 i
    have hsum : (∑ i : Fin n, f i) = m + 1 := by
      have h1 : ∀ i : Fin n, f i = w.1.1 i + if i = ⟨2 * j, hj⟩ then 1 else 0 := by
        intro i; by_cases hi : i = ⟨2 * j, hj⟩ <;> simp [f, hi]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, w.1.2]
      simp
    have heq : ∀ (r : Fin j) (hr : 2 * r.1 + 1 < n),
        f ⟨2 * r.1, by omega⟩ = f ⟨2 * r.1 + 1, hr⟩ := by
      intro r hr
      have hne1 : (⟨2 * r.1, by omega⟩ : Fin n) ≠ ⟨2 * j, hj⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨2 * r.1 + 1, hr⟩ : Fin n) ≠ ⟨2 * j, hj⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [f, hne1, hne2, ↓reduceIte]
      exact w.2 r hr
    ⟨⟨f, hsum⟩, heq⟩
  have hinj : Function.Injective φ := by
    intro w₁ w₂ hEq
    have hf : ∀ i : Fin n, (φ w₁).1.1 i = (φ w₂).1.1 i :=
      congrFun (congrArg (fun x => x.1.1) hEq)
    apply Subtype.ext; apply Subtype.ext; funext i
    have h := hf i
    by_cases hi : i = ⟨2 * j, hj⟩
    · subst hi; simp only [φ, ↓reduceIte] at h; omega
    · simpa only [φ, hi, ↓reduceIte] using h
  exact Fintype.card_le_of_injective φ hinj

theorem disjointPairCount_mono {n j : ℕ} (hj : 2 * j < n) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    disjointPairCount n j m₁ ≤ disjointPairCount n j m₂ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (disjointPairCount_mono_step hj _)

/-- **Two-sided squeeze (lower bound):** for `2 j < n`,
    `compCard (n - j) m ≤ 2 ^ j * disjointPairCount n j m`. -/
theorem compCard_le_two_pow_mul_disjointPairCount {n j : ℕ} (hj : 2 * j < n) (m : ℕ) :
    compCard (n - j) m ≤ 2 ^ j * disjointPairCount n j m := by
  rw [← sum_choose_mul_disjointPairCount hj m]
  calc
    (∑ r ∈ Finset.range (min j m + 1), Nat.choose j r * disjointPairCount n j (m - r))
      ≤ ∑ r ∈ Finset.range (min j m + 1), Nat.choose j r * disjointPairCount n j m :=
        Finset.sum_le_sum (fun r _ =>
          Nat.mul_le_mul_left _ (disjointPairCount_mono hj (Nat.sub_le m r)))
    _ ≤ ∑ r ∈ Finset.range (j + 1), Nat.choose j r * disjointPairCount n j m :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ r ∈ Finset.range (j + 1), Nat.choose j r) * disjointPairCount n j m :=
        (Finset.sum_mul _ _ _).symm
    _ = 2 ^ j * disjointPairCount n j m := by rw [Nat.sum_range_choose]

/-- **Two-sided squeeze (upper bound):** for `2 j < n`,
    `2 ^ j * disjointPairCount n j m ≤ compCard (n - j) (m + j)`. -/
theorem two_pow_mul_disjointPairCount_le_compCard {n j : ℕ} (hj : 2 * j < n) (m : ℕ) :
    2 ^ j * disjointPairCount n j m ≤ compCard (n - j) (m + j) := by
  have hmin : min j (m + j) = j := Nat.min_eq_left (Nat.le_add_left j m)
  rw [← sum_choose_mul_disjointPairCount hj (m + j), hmin]
  calc
    2 ^ j * disjointPairCount n j m
      = (∑ r ∈ Finset.range (j + 1), Nat.choose j r) * disjointPairCount n j m := by
        rw [Nat.sum_range_choose]
    _ = ∑ r ∈ Finset.range (j + 1), Nat.choose j r * disjointPairCount n j m :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ r ∈ Finset.range (j + 1), Nat.choose j r * disjointPairCount n j (m + j - r) :=
        Finset.sum_le_sum (fun r hr =>
          Nat.mul_le_mul_left _ (disjointPairCount_mono hj
            (by have := Finset.mem_range.mp hr; omega)))

/-- A `j`-tuple of distinct ordered pairs is vertex-disjoint iff it touches all `2 j` endpoints. -/
def IsDisjointPairTuple {n j : ℕ} (e : Fin j ↪ OrderedPair n) : Prop :=
  (edgeVerts (Finset.univ.map e)).card = 2 * j

instance instDecidableIsDisjointPairTuple {n j : ℕ} (e : Fin j ↪ OrderedPair n) :
    Decidable (IsDisjointPairTuple e) := by
  unfold IsDisjointPairTuple
  infer_instance

/-- Every disjoint `j`-tuple of ordered pairs induces the same composition count as the
    `j` fixed disjoint pairs `(2r, 2r+1)`. -/
theorem card_shell_satisfying_disjointTuple_eq {n j m : ℕ} (hj : 2 * j ≤ n)
    (e : Fin j ↪ OrderedPair n) (he : IsDisjointPairTuple e) :
    Fintype.card {w : NaturalShell n m // ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2} =
      disjointPairCount n j m := by
  classical
  -- Map `Fin (2 * j)` onto the `2 * j` endpoints of `e`.
  let g : Fin (2 * j) → Fin n := fun k =>
    if k.1 % 2 = 0 then (e ⟨k.1 / 2, by omega⟩).1.1 else (e ⟨k.1 / 2, by omega⟩).1.2
  have himg : Finset.univ.image g = edgeVerts (Finset.univ.map e) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, edgeVerts, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨e ⟨k.1 / 2, by omega⟩, ⟨⟨k.1 / 2, by omega⟩, rfl⟩, ?_⟩
      by_cases hpar : k.1 % 2 = 0
      · left; simp [g, hpar]
      · right; simp [g, hpar]
    · rintro ⟨_, ⟨r, rfl⟩, rfl | rfl⟩
      · refine ⟨⟨2 * r.1, by omega⟩, ?_⟩
        have hpar : (2 * r.1) % 2 = 0 := by omega
        have hdiv : (2 * r.1) / 2 = r.1 := by omega
        simp [g, hpar, hdiv]
      · refine ⟨⟨2 * r.1 + 1, by omega⟩, ?_⟩
        have hpar : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
        have hdiv : (2 * r.1 + 1) / 2 = r.1 := by omega
        simp only [g, hpar, ↓reduceIte, hdiv, Fin.eta]
  have hginj : Function.Injective g := by
    have hcard : (Finset.univ.image g).card = (Finset.univ : Finset (Fin (2 * j))).card := by
      rw [himg, he, Finset.card_univ, Fintype.card_fin]
    have hinjOn := Finset.card_image_iff.mp hcard
    intro a b hab
    exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  -- Extend `g` to a permutation `σ : Equiv.Perm (Fin n)` with `σ ⟨k, _⟩ = g ⟨k, _⟩` for `k < 2 j`.
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < 2 * j)
  let S₂ : Finset (Fin n) := Finset.univ.image g
  have hS₁_card : S₁.card = 2 * j := by
    let emb : Fin (2 * j) ↪ Fin n :=
      ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hj⟩,
        fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    have heq : S₁ = (Finset.univ : Finset (Fin (2 * j))).map emb := by
      ext i
      simp only [S₁, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS₂_card : S₂.card = 2 * j := by
    change (Finset.univ.image g).card = 2 * j
    rw [himg, he]
  let e₁ : {i : Fin n // i ∈ S₁} ≃ {i : Fin n // i ∈ S₂} :=
    Equiv.ofBijective
      (fun i => ⟨g ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩)
      (by
        constructor
        · intro a b hab
          have hgab := hginj (congrArg Subtype.val hab)
          have hval : a.1.1 = b.1.1 := congrArg (Fin.val : Fin (2 * j) → ℕ) hgab
          exact Subtype.ext (Fin.ext hval)
        · intro y
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp y.2
          refine ⟨⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩, ?_⟩
          exact Subtype.ext hk)
  have hcompl_card : Fintype.card {i : Fin n // i ∉ S₁} = Fintype.card {i : Fin n // i ∉ S₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, hS₁_card, hS₂_card]
  let e₂ : {i : Fin n // i ∉ S₁} ≃ {i : Fin n // i ∉ S₂} :=
    Fintype.equivOfCardEq hcompl_card
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  have hσ : ∀ (k : Fin (2 * j)), σ ⟨k.1, by omega⟩ = g k := by
    intro k
    have hkS₁ : (⟨k.1, by omega⟩ : Fin n) ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
    simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hkS₁,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  -- Transport compositions via `σ`.
  let equivW : {w : NaturalShell n m // ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2} ≃
      FixedDisjointPairs n j m :=
    { toFun := fun w =>
        ⟨⟨fun i => w.1.1 (σ i), by
          rw [Equiv.sum_comp σ w.1.1]; exact w.1.2⟩, fun r hr => by
            have h1 := hσ ⟨2 * r.1, by omega⟩
            have h2 := hσ ⟨2 * r.1 + 1, by omega⟩
            have hg1 : g ⟨2 * r.1, by omega⟩ = (e r).1.1 := by
              have hp : (2 * r.1) % 2 = 0 := by omega
              have hd : (2 * r.1) / 2 = r.1 := by omega
              simp [g, hp, hd]
            have hg2 : g ⟨2 * r.1 + 1, by omega⟩ = (e r).1.2 := by
              have hp : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
              have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
              simp only [g, hp, ↓reduceIte, hd, Fin.eta]
            change w.1.1 (σ ⟨2 * r.1, by omega⟩) = w.1.1 (σ ⟨2 * r.1 + 1, hr⟩)
            rw [h1, h2, hg1, hg2]
            exact w.2 r⟩
      invFun := fun u =>
        ⟨⟨fun i => u.1.1 (σ.symm i), by
          rw [Equiv.sum_comp σ.symm u.1.1]; exact u.1.2⟩, fun r => by
            have h1 := hσ ⟨2 * r.1, by omega⟩
            have h2 := hσ ⟨2 * r.1 + 1, by omega⟩
            have hg1 : g ⟨2 * r.1, by omega⟩ = (e r).1.1 := by
              have hp : (2 * r.1) % 2 = 0 := by omega
              have hd : (2 * r.1) / 2 = r.1 := by omega
              simp only [g, hp, ↓reduceIte, hd, Fin.eta]
            have hg2 : g ⟨2 * r.1 + 1, by omega⟩ = (e r).1.2 := by
              have hp : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
              have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
              simp only [g, hp, ↓reduceIte, hd, Fin.eta]
            have hs1 : σ.symm (e r).1.1 = ⟨2 * r.1, by omega⟩ := by
              rw [← hg1, ← h1, Equiv.symm_apply_apply]
            have hs2 : σ.symm (e r).1.2 = ⟨2 * r.1 + 1, by omega⟩ := by
              rw [← hg2, ← h2, Equiv.symm_apply_apply]
            change u.1.1 (σ.symm (e r).1.1) = u.1.1 (σ.symm (e r).1.2)
            rw [hs1, hs2]
            exact u.2 r (by omega)⟩
      left_inv := fun w => by
        apply Subtype.ext; apply Subtype.ext; funext i; simp
      right_inv := fun u => by
        apply Subtype.ext; apply Subtype.ext; funext i; simp }
  exact Fintype.card_congr equivW

/-- Forward data map for `card_disjointPairTuples`: orient each pair `(f(2r), f(2r+1))`. -/
private def embPairAt {n j : ℕ} (f : Fin (2 * j) ↪ Fin n) (r : Fin j) : OrderedPair n :=
  if h : f ⟨2 * r.1, by omega⟩ < f ⟨2 * r.1 + 1, by omega⟩ then
    ⟨(f ⟨2 * r.1, by omega⟩, f ⟨2 * r.1 + 1, by omega⟩), h⟩
  else
    ⟨(f ⟨2 * r.1 + 1, by omega⟩, f ⟨2 * r.1, by omega⟩),
      lt_of_le_of_ne (not_lt.mp h) (fun heq => by
        have hv := congrArg Fin.val (f.injective heq)
        dsimp at hv; omega)⟩

private def embBitsAt {n j : ℕ} (f : Fin (2 * j) ↪ Fin n) (r : Fin j) : Bool :=
  decide (f ⟨2 * r.1 + 1, by omega⟩ < f ⟨2 * r.1, by omega⟩)

/-- Inverse data map for `card_disjointPairTuples`: unorient a disjoint pair tuple by `bits`. -/
private def tupleToFun {n j : ℕ} (e : Fin j ↪ OrderedPair n) (bits : Fin j → Bool)
    (k : Fin (2 * j)) : Fin n :=
  let r : Fin j := ⟨k.1 / 2, by omega⟩
  if k.1 % 2 = 0 then
    if bits r then (e r).1.2 else (e r).1.1
  else
    if bits r then (e r).1.1 else (e r).1.2

private theorem embPairAt_injective {n j : ℕ} (f : Fin (2 * j) ↪ Fin n) :
    Function.Injective (embPairAt f) := by
  intro r₁ r₂ heq
  have hset : ∀ r : Fin j, ({(embPairAt f r).1.1, (embPairAt f r).1.2} : Finset (Fin n)) =
      {f ⟨2 * r.1, by omega⟩, f ⟨2 * r.1 + 1, by omega⟩} := by
    intro r
    unfold embPairAt
    split_ifs
    · rfl
    · exact Finset.pair_comm _ _
  have hmem : f ⟨2 * r₁.1, by omega⟩ ∈
      ({f ⟨2 * r₂.1, by omega⟩, f ⟨2 * r₂.1 + 1, by omega⟩} : Finset (Fin n)) := by
    rw [← hset r₂, ← heq, hset r₁]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;> {
    have hv := congrArg Fin.val (f.injective h)
    dsimp at hv; apply Fin.ext; omega
  }

private theorem embPairAt_isDisjoint {n j : ℕ} (f : Fin (2 * j) ↪ Fin n) :
    IsDisjointPairTuple ⟨embPairAt f, embPairAt_injective f⟩ := by
  classical
  unfold IsDisjointPairTuple
  have himg : edgeVerts (Finset.univ.map ⟨embPairAt f, embPairAt_injective f⟩) =
      Finset.univ.image f := by
    ext x
    simp only [edgeVerts, Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, hx⟩
      unfold embPairAt at hx
      split_ifs at hx
      · rcases hx with rfl | rfl
        · exact ⟨⟨2 * r.1, by omega⟩, rfl⟩
        · exact ⟨⟨2 * r.1 + 1, by omega⟩, rfl⟩
      · rcases hx with rfl | rfl
        · exact ⟨⟨2 * r.1 + 1, by omega⟩, rfl⟩
        · exact ⟨⟨2 * r.1, by omega⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨embPairAt f ⟨k.1 / 2, by omega⟩, ⟨⟨k.1 / 2, by omega⟩, rfl⟩, ?_⟩
      unfold embPairAt
      rcases Nat.even_or_odd k.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * j)) = k := by
          apply Fin.ext; dsimp; omega
        split_ifs <;> simp [h1]
      · have h2 : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin (2 * j)) = k := by
          apply Fin.ext; dsimp; omega
        split_ifs <;> simp [h2]
  rw [himg, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]

private theorem tupleToFun_injective {n j : ℕ} {e : Fin j ↪ OrderedPair n}
    (he : IsDisjointPairTuple e) (bits : Fin j → Bool) :
    Function.Injective (tupleToFun e bits) := by
  classical
  have himg : Finset.univ.image (tupleToFun e bits) = edgeVerts (Finset.univ.map e) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, edgeVerts, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨e ⟨k.1 / 2, by omega⟩, ⟨⟨k.1 / 2, by omega⟩, rfl⟩, ?_⟩
      unfold tupleToFun
      dsimp only
      split_ifs <;> simp
    · rintro ⟨_, ⟨r, rfl⟩, rfl | rfl⟩
      · cases hbr : bits r
        · refine ⟨⟨2 * r.1, by omega⟩, ?_⟩
          have hp : (2 * r.1) % 2 = 0 := by omega
          have hd : (2 * r.1) / 2 = r.1 := by omega
          unfold tupleToFun
          simp only [hp, ↓reduceIte, hd, Fin.eta, hbr, Bool.false_eq_true]
        · refine ⟨⟨2 * r.1 + 1, by omega⟩, ?_⟩
          have hp : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
          have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
          unfold tupleToFun
          simp only [hp, ↓reduceIte, hd, Fin.eta, hbr]
      · cases hbr : bits r
        · refine ⟨⟨2 * r.1 + 1, by omega⟩, ?_⟩
          have hp : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
          have hd : (2 * r.1 + 1) / 2 = r.1 := by omega
          unfold tupleToFun
          simp only [hp, ↓reduceIte, hd, Fin.eta, hbr, Bool.false_eq_true]
        · refine ⟨⟨2 * r.1, by omega⟩, ?_⟩
          have hp : (2 * r.1) % 2 = 0 := by omega
          have hd : (2 * r.1) / 2 = r.1 := by omega
          unfold tupleToFun
          simp only [hp, ↓reduceIte, hd, Fin.eta, hbr]
  have hcard : (Finset.univ.image (tupleToFun e bits)).card =
      (Finset.univ : Finset (Fin (2 * j))).card := by
    rw [himg, he, Finset.card_univ, Fintype.card_fin]
  have hinjOn := Finset.card_image_iff.mp hcard
  intro a b hab
  exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab

private theorem tupleToFun_even {n j : ℕ} (e : Fin j ↪ OrderedPair n) (bits : Fin j → Bool)
    (r : Fin j) :
    tupleToFun e bits ⟨2 * r.1, by omega⟩ = if bits r then (e r).1.2 else (e r).1.1 := by
  unfold tupleToFun
  have hp : (2 * r.1) % 2 = 0 := by omega
  have hd : (⟨(2 * r.1) / 2, by omega⟩ : Fin j) = r := Fin.ext (by dsimp; omega)
  simp only [hp, ↓reduceIte, hd]

private theorem tupleToFun_odd {n j : ℕ} (e : Fin j ↪ OrderedPair n) (bits : Fin j → Bool)
    (r : Fin j) :
    tupleToFun e bits ⟨2 * r.1 + 1, by omega⟩ = if bits r then (e r).1.1 else (e r).1.2 := by
  unfold tupleToFun
  have hp : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
  have hd : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin j) = r := Fin.ext (by dsimp; omega)
  simp only [hp, ↓reduceIte, hd]

/-- Exact count of disjoint `j`-tuples of ordered pairs:
    `#{disjoint e : Fin j ↪ OrderedPair n} * 2^j = (n)_{2j}`. -/
theorem card_disjointPairTuples (n j : ℕ) :
    Fintype.card {e : Fin j ↪ OrderedPair n // IsDisjointPairTuple e} * 2 ^ j =
      n.descFactorial (2 * j) := by
  classical
  let equivT : (Fin (2 * j) ↪ Fin n) ≃
      {e : Fin j ↪ OrderedPair n // IsDisjointPairTuple e} × (Fin j → Bool) :=
    { toFun := fun f =>
        (⟨⟨embPairAt f, embPairAt_injective f⟩, embPairAt_isDisjoint f⟩, embBitsAt f)
      invFun := fun ⟨⟨e, he⟩, bits⟩ => ⟨tupleToFun e bits, tupleToFun_injective he bits⟩
      left_inv := fun f => by
        apply Function.Embedding.ext; intro k
        change tupleToFun ⟨embPairAt f, embPairAt_injective f⟩ (embBitsAt f) k = f k
        set r : Fin j := ⟨k.1 / 2, by omega⟩
        set a : Fin n := f ⟨2 * r.1, by omega⟩
        set b : Fin n := f ⟨2 * r.1 + 1, by omega⟩
        have hne : a ≠ b := by
          intro h; have hv := congrArg Fin.val (f.injective h); dsimp at hv; omega
        rcases Nat.even_or_odd k.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hk : k = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          rw [hk, tupleToFun_even]
          change (if embBitsAt f r then (embPairAt f r).1.2 else (embPairAt f r).1.1) = a
          unfold embBitsAt embPairAt
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : f ⟨2 * r.1, by omega⟩ < f ⟨2 * r.1 + 1, by omega⟩ := hlt
            have hnot : ¬ (f ⟨2 * r.1 + 1, by omega⟩ < f ⟨2 * r.1, by omega⟩) :=
              not_lt.mpr (le_of_lt hlt')
            simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hlt', ↓reduceDIte, a]
          · have hgt' : f ⟨2 * r.1 + 1, by omega⟩ < f ⟨2 * r.1, by omega⟩ := hgt
            have hnot : ¬ (f ⟨2 * r.1, by omega⟩ < f ⟨2 * r.1 + 1, by omega⟩) :=
              not_lt.mpr (le_of_lt hgt')
            simp only [decide_eq_true hgt', ↓reduceIte, hnot, ↓reduceDIte, a]
        · have hk : k = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          rw [hk, tupleToFun_odd]
          change (if embBitsAt f r then (embPairAt f r).1.1 else (embPairAt f r).1.2) = b
          unfold embBitsAt embPairAt
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : f ⟨2 * r.1, by omega⟩ < f ⟨2 * r.1 + 1, by omega⟩ := hlt
            have hnot : ¬ (f ⟨2 * r.1 + 1, by omega⟩ < f ⟨2 * r.1, by omega⟩) :=
              not_lt.mpr (le_of_lt hlt')
            simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hlt', ↓reduceDIte, b]
          · have hgt' : f ⟨2 * r.1 + 1, by omega⟩ < f ⟨2 * r.1, by omega⟩ := hgt
            have hnot : ¬ (f ⟨2 * r.1, by omega⟩ < f ⟨2 * r.1 + 1, by omega⟩) :=
              not_lt.mpr (le_of_lt hgt')
            simp only [decide_eq_true hgt', ↓reduceIte, hnot, ↓reduceDIte, b]
      right_inv := fun ⟨⟨e, he⟩, bits⟩ => by
        apply Prod.ext
        · apply Subtype.ext; apply Function.Embedding.ext; intro r
          change embPairAt ⟨tupleToFun e bits, tupleToFun_injective he bits⟩ r = e r
          apply Subtype.ext
          unfold embPairAt
          have hev : (⟨tupleToFun e bits, tupleToFun_injective he bits⟩ : Fin (2 * j) ↪ Fin n)
              ⟨2 * r.1, by omega⟩ = if bits r then (e r).1.2 else (e r).1.1 :=
            tupleToFun_even e bits r
          have hod : (⟨tupleToFun e bits, tupleToFun_injective he bits⟩ : Fin (2 * j) ↪ Fin n)
              ⟨2 * r.1 + 1, by omega⟩ = if bits r then (e r).1.1 else (e r).1.2 :=
            tupleToFun_odd e bits r
          have hlt : (e r).1.1 < (e r).1.2 := (e r).2
          have hnot : ¬ ((e r).1.2 < (e r).1.1) := not_lt.mpr (le_of_lt hlt)
          by_cases hbr : bits r = true
          · simp only [hbr, ↓reduceIte] at hev hod
            simp only [hev, hod, hnot, ↓reduceDIte]
          · have hbf : bits r = false := Bool.eq_false_iff.mpr hbr
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hev hod
            simp only [hev, hod, hlt, ↓reduceDIte]
        · funext r
          change embBitsAt ⟨tupleToFun e bits, tupleToFun_injective he bits⟩ r = bits r
          unfold embBitsAt
          have hev : (⟨tupleToFun e bits, tupleToFun_injective he bits⟩ : Fin (2 * j) ↪ Fin n)
              ⟨2 * r.1, by omega⟩ = if bits r then (e r).1.2 else (e r).1.1 :=
            tupleToFun_even e bits r
          have hod : (⟨tupleToFun e bits, tupleToFun_injective he bits⟩ : Fin (2 * j) ↪ Fin n)
              ⟨2 * r.1 + 1, by omega⟩ = if bits r then (e r).1.1 else (e r).1.2 :=
            tupleToFun_odd e bits r
          have hlt : (e r).1.1 < (e r).1.2 := (e r).2
          have hnot : ¬ ((e r).1.2 < (e r).1.1) := not_lt.mpr (le_of_lt hlt)
          by_cases hbr : bits r = true
          · simp only [hbr, ↓reduceIte] at hev hod ⊢
            rw [hev, hod]
            exact decide_eq_true hlt
          · have hbf : bits r = false := Bool.eq_false_iff.mpr hbr
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hev hod ⊢
            rw [hev, hod]
            exact decide_eq_false hnot }
  have hcard := Fintype.card_congr equivT
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard.symm

/-- `(n_t)_k / n_t^k → 1` as `n_t → ∞` for every fixed `k`. -/
theorem tendsto_descFactorial_div_pow (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (k : ℕ) :
    Tendsto (fun t => ((n t).descFactorial k : ℝ) / (n t : ℝ) ^ k) atTop (𝓝 1) := by
  have hn_real : Tendsto (fun t => (n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hprod : Tendsto (fun t => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n t : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range k) (fun i _ => ?_)
    have hdiv : Tendsto (fun t => (i : ℝ) / (n t : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hn_real)
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (k + 1)] with t hnt
  have hn_pos : (0 : ℝ) < (n t : ℝ) := by exact_mod_cast (show 0 < n t by omega)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [show (n t : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n t : ℝ) from by
    rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' : i ≤ n t := by have := Finset.mem_range.mp hi; omega
  rw [Nat.cast_sub hi']
  field_simp [ne_of_gt hn_pos]

/-- `n^(2j) * compCard (n - j) m / compCard n m → (1 / c)^j` along `m / n^3 → c > 0`. -/
theorem tendsto_compCard_sub_div_compCard_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun t => (n t : ℝ) ^ (2 * j) *
        ((compCard (n t - j) (m t) : ℝ) / (compCard (n t) (m t) : ℝ)))
      atTop (𝓝 ((1 / c) ^ j)) := by
  have hn_real : Tendsto (fun t => (n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hinv_n : Tendsto (fun t => (1 : ℝ) / (n t : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hn_real
  have hinv_n2 : Tendsto (fun t => (1 : ℝ) / (n t : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t => (n t : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn_real
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
  have hinv_n3 : Tendsto (fun t => (1 : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 0) := by
    have hcb : Tendsto (fun t => (n t : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hn_real
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hcb
  have hprod : Tendsto (fun t => ∏ i ∈ Finset.range j,
      (1 - ((1 + i : ℕ) : ℝ) * (1 / (n t : ℝ))) /
        (1 / (n t : ℝ) ^ 2 + (m t : ℝ) / (n t : ℝ) ^ 3 -
          ((1 + i : ℕ) : ℝ) * (1 / (n t : ℝ) ^ 3)))
      atTop (𝓝 (∏ _i ∈ Finset.range j, (1 / c))) := by
    refine tendsto_finsetProd (Finset.range j) (fun i _ => ?_)
    have hnum : Tendsto (fun t => 1 - ((1 + i : ℕ) : ℝ) * (1 / (n t : ℝ))) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hinv_n.const_mul ((1 + i : ℕ) : ℝ))
    have hden : Tendsto (fun t =>
        1 / (n t : ℝ) ^ 2 + (m t : ℝ) / (n t : ℝ) ^ 3 -
          ((1 + i : ℕ) : ℝ) * (1 / (n t : ℝ) ^ 3)) atTop (𝓝 c) := by
      simpa only [zero_add, mul_zero, sub_zero] using
        (hinv_n2.add hmc).sub (hinv_n3.const_mul ((1 + i : ℕ) : ℝ))
    exact hnum.div hden (ne_of_gt hc)
  rw [Finset.prod_const, Finset.card_range] at hprod
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (j + 1)] with t hnt
  have hj_lt : j < n t := by omega
  have hn_pos : (0 : ℝ) < (n t : ℝ) := by exact_mod_cast (show 0 < n t by omega)
  rw [compCard_sub_div_compCard_eq_prod hj_lt (m t)]
  rw [show (n t : ℝ) ^ (2 * j) = ∏ _i ∈ Finset.range j, (n t : ℝ) ^ 2 from by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' : i < j := Finset.mem_range.mp hi
  have hle1 : 1 + i ≤ n t := by omega
  have hle2 : 1 + i ≤ n t + m t := by omega
  have hc1 : ((n t - 1 - i : ℕ) : ℝ) = (n t : ℝ) - ((1 + i : ℕ) : ℝ) := by
    have : n t - 1 - i = n t - (1 + i) := by omega
    rw [this, Nat.cast_sub hle1]
  have hc2 : ((n t + m t - 1 - i : ℕ) : ℝ) = (n t : ℝ) + (m t : ℝ) - ((1 + i : ℕ) : ℝ) := by
    have : n t + m t - 1 - i = (n t + m t) - (1 + i) := by omega
    rw [this, Nat.cast_sub hle2, Nat.cast_add]
  rw [hc1, hc2]
  have hden_pos : (0 : ℝ) < (n t : ℝ) + (m t : ℝ) - ((1 + i : ℕ) : ℝ) := by
    rw [← hc2]; exact_mod_cast (show 0 < n t + m t - 1 - i by omega)
  field_simp [ne_of_gt hn_pos, ne_of_gt hden_pos]

/-- `compCard (n - j) (m + j) / compCard (n - j) m → 1` along `m / n^3 → c > 0`. -/
theorem tendsto_compCard_shift_ratio_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun t => (compCard (n t - j) (m t + j) : ℝ) / (compCard (n t - j) (m t) : ℝ))
      atTop (𝓝 1) := by
  have hn_real : Tendsto (fun t => (n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hinv_n2 : Tendsto (fun t => (1 : ℝ) / (n t : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t => (n t : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn_real
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
  have hinv_n3 : Tendsto (fun t => (1 : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 0) := by
    have hcb : Tendsto (fun t => (n t : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hn_real
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hcb
  have hprod : Tendsto (fun t => ∏ i ∈ Finset.range j,
      (1 / (n t : ℝ) ^ 2 + (m t : ℝ) / (n t : ℝ) ^ 3 +
        ((i : ℝ) - (j : ℝ)) * (1 / (n t : ℝ) ^ 3)) /
        ((m t : ℝ) / (n t : ℝ) ^ 3 + ((1 + i : ℕ) : ℝ) * (1 / (n t : ℝ) ^ 3)))
      atTop (𝓝 (∏ _i ∈ Finset.range j, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range j) (fun i _ => ?_)
    have hnum : Tendsto (fun t =>
        1 / (n t : ℝ) ^ 2 + (m t : ℝ) / (n t : ℝ) ^ 3 +
          ((i : ℝ) - (j : ℝ)) * (1 / (n t : ℝ) ^ 3)) atTop (𝓝 c) := by
      simpa only [zero_add, mul_zero, add_zero] using
        (hinv_n2.add hmc).add (hinv_n3.const_mul ((i : ℝ) - (j : ℝ)))
    have hden : Tendsto (fun t =>
        (m t : ℝ) / (n t : ℝ) ^ 3 + ((1 + i : ℕ) : ℝ) * (1 / (n t : ℝ) ^ 3)) atTop (𝓝 c) := by
      simpa only [mul_zero, add_zero] using hmc.add (hinv_n3.const_mul ((1 + i : ℕ) : ℝ))
    have hd := hnum.div hden (ne_of_gt hc)
    rwa [div_self (ne_of_gt hc)] at hd
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (j + 1)] with t hnt
  have hnj : 1 ≤ n t - j := by omega
  have hn_pos : (0 : ℝ) < (n t : ℝ) := by exact_mod_cast (show 0 < n t by omega)
  rw [compCard_add_div_compCard_eq_prod hnj (m t) j]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hle : j ≤ n t := by omega
  have hnum_cast : ((n t - j + m t + i : ℕ) : ℝ) = (n t : ℝ) - (j : ℝ) + (m t : ℝ) + (i : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle]
  have hden_cast : ((m t + 1 + i : ℕ) : ℝ) = (m t : ℝ) + ((1 + i : ℕ) : ℝ) := by
    push_cast; ring
  have hden_pos : (0 : ℝ) < (m t : ℝ) + ((1 + i : ℕ) : ℝ) := by positivity
  rw [hnum_cast, hden_cast]
  field_simp [ne_of_gt hn_pos, ne_of_gt hden_pos]
  ring

/-- Disjoint-pair contribution to `E[(Y)_j]` converges to `(1 / (4 c))^j`. -/
theorem tendsto_disjointPair_contribution_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun t =>
      ∑ e ∈ Finset.univ.filter (fun e : Fin j ↪ OrderedPair (n t) => IsDisjointPairTuple e),
        shellProb (n t) (m t) (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2))
      atTop (𝓝 ((1 / (4 * c)) ^ j)) := by
  classical
  have hlow := tendsto_compCard_sub_div_compCard_cubic n m hc hn hmc j
  have hshift := tendsto_compCard_shift_ratio_cubic n m hc hn hmc j
  have hhigh : Tendsto (fun t => (n t : ℝ) ^ (2 * j) *
      ((compCard (n t - j) (m t + j) : ℝ) / (compCard (n t) (m t) : ℝ)))
      atTop (𝓝 ((1 / c) ^ j)) := by
    have hmul := hlow.mul hshift
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hn.eventually_ge_atTop (j + 1)] with t hnt
    have hc_nj : (compCard (n t - j) (m t) : ℝ) ≠ 0 := by
      exact_mod_cast (compCard_pos (by omega) (m t)).ne'
    field_simp [hc_nj]
  -- Two-sided squeeze on `n^(2j) * 2^j * disjointPairCount / compCard`.
  have hmid : Tendsto (fun t => (n t : ℝ) ^ (2 * j) *
      ((2 : ℝ) ^ j * (disjointPairCount (n t) j (m t) : ℝ) / (compCard (n t) (m t) : ℝ)))
      atTop (𝓝 ((1 / c) ^ j)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [hn.eventually_ge_atTop (2 * j + 1)] with t hnt
      have hj : 2 * j < n t := by omega
      have hsq : (compCard (n t - j) (m t) : ℝ) ≤
          (2 : ℝ) ^ j * (disjointPairCount (n t) j (m t) : ℝ) := by
        exact_mod_cast compCard_le_two_pow_mul_disjointPairCount hj (m t)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
    · filter_upwards [hn.eventually_ge_atTop (2 * j + 1)] with t hnt
      have hj : 2 * j < n t := by omega
      have hsq : (2 : ℝ) ^ j * (disjointPairCount (n t) j (m t) : ℝ) ≤
          (compCard (n t - j) (m t + j) : ℝ) := by
        exact_mod_cast two_pow_mul_disjointPairCount_le_compCard hj (m t)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
  have hdesc := tendsto_descFactorial_div_pow n hn (2 * j)
  have hprod := (hdesc.mul hmid).div_const ((4 : ℝ) ^ j)
  have hlim : 1 * (1 / c) ^ j / (4 : ℝ) ^ j = (1 / (4 * c)) ^ j := by
    rw [one_mul, ← div_pow]
    congr 1; ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (2 * j + 1)] with t hnt
  have hj : 2 * j ≤ n t := by omega
  have hn1 : 1 ≤ n t := by omega
  have hn_pos : (0 : ℝ) < (n t : ℝ) := by exact_mod_cast hn1
  have hsum_eq : (∑ e ∈ Finset.univ.filter
      (fun e : Fin j ↪ OrderedPair (n t) => IsDisjointPairTuple e),
      shellProb (n t) (m t) (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2)) =
      (Fintype.card {e : Fin j ↪ OrderedPair (n t) // IsDisjointPairTuple e} : ℝ) *
        ((disjointPairCount (n t) j (m t) : ℝ) / (compCard (n t) (m t) : ℝ)) := by
    have hconst : ∀ e ∈ Finset.univ.filter
        (fun e : Fin j ↪ OrderedPair (n t) => IsDisjointPairTuple e),
        shellProb (n t) (m t) (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2) =
          (disjointPairCount (n t) j (m t) : ℝ) / (compCard (n t) (m t) : ℝ) := by
      intro e he
      rw [shellProb_eq_card_div, card_naturalShell_eq_compCard hn1 (m t),
        card_shell_satisfying_disjointTuple_eq hj e (Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  rw [hsum_eq]
  have hcard_disj : (Fintype.card {e : Fin j ↪ OrderedPair (n t) // IsDisjointPairTuple e} : ℝ) *
      (2 : ℝ) ^ j = ((n t).descFactorial (2 * j) : ℝ) := by
    exact_mod_cast card_disjointPairTuples (n t) j
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h4j : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h4j, ← hcard_disj]
  field_simp [ne_of_gt hn_pos, h2j]

/-- Quantitative `O_j(1 / n)` bound on the overlapping-pair contribution to `E[(Y)_j]`. -/
theorem overlappingPair_contribution_le {n m j : ℕ} (hj : 2 * j < n) (hm : 0 < m) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin j ↪ OrderedPair n => ¬ IsDisjointPairTuple e),
        shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2)) ≤
      (1 / (n : ℝ)) * (((2 * j) * ((2 * j) ^ 2) ^ j : ℕ) : ℝ) *
        ∑ l ∈ Finset.Icc 1 j, ((n : ℝ) ^ 3 / (m : ℝ)) ^ l := by
  classical
  have hV_le : ∀ e : Fin j ↪ OrderedPair n, (edgeVerts (Finset.univ.map e)).card ≤ 2 * j := by
    intro e
    unfold edgeVerts
    calc
      ((Finset.univ.map e).biUnion (fun p => ({p.1.1, p.1.2} : Finset (Fin n)))).card
        ≤ ∑ p ∈ Finset.univ.map e, ({p.1.1, p.1.2} : Finset (Fin n)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.univ.map e, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
      _ = 2 * j := by simp [mul_comm]
  set S : ℝ := ∑ l ∈ Finset.Icc 1 j, ((n : ℝ) ^ 3 / (m : ℝ)) ^ l
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  -- For every overlapping `e`, `v < 2 j` and `P(e) ≤ (1 / n) * S / n^v`.
  have hemb : ∀ e ∈ Finset.univ.filter (fun e : Fin j ↪ OrderedPair n => ¬ IsDisjointPairTuple e),
      shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2) ≤
        (1 / (n : ℝ)) * S / (n : ℝ) ^ (edgeVerts (Finset.univ.map e)).card := by
    intro e he
    have hnot : (edgeVerts (Finset.univ.map e)).card ≠ 2 * j := (Finset.mem_filter.mp he).2
    set E := Finset.univ.map e
    set V := edgeVerts E
    set blocks := edgeBlocks V E
    set l := V.card - blocks.card
    have hEcard : E.card = j := by simp [E]
    have hVlt2j : V.card < 2 * j := lt_of_le_of_ne (hV_le e) hnot
    have hVlt_n : V.card < n := lt_trans hVlt2j hj
    have hV2l : V.card + 1 ≤ 2 * l :=
      edgeVerts_add_one_le_two_mul_rank_of_lt E (by rw [hEcard]; exact hVlt2j)
    have hl_ge1 : 1 ≤ l := by omega
    have hl_le_j : l ≤ j := by
      have := edgeRank_le_card V E; rwa [hEcard] at this
    have hl_lt_n : l < n := lt_of_le_of_lt (Nat.sub_le _ _) hVlt_n
    have hprob1 : shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2) ≤
        shellProb n m (ConstantOnBlocks blocks) := by
      refine shellProb_mono (fun w hw => constantOnBlocks_edgeBlocks V E (fun p hpE => ?_))
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hpE
      exact hw r
    have hprob2 : shellProb n m (ConstantOnBlocks blocks) ≤ ((n : ℝ) / (m : ℝ)) ^ l := by
      have hbiU : blocks.biUnion id = V := edgeBlocks_biUnion V E
      have h1 := shellProb_constantOnBlocks_le (m := m) blocks
        (edgeBlocks_disjoint V E) (edgeBlocks_nonempty V E) (by rwa [hbiU])
      rw [hbiU] at h1
      have h2 := compCard_sub_div_compCard_le_p_pow hl_lt_n m
      have h3 : ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ l ≤ ((n : ℝ) / (m : ℝ)) ^ l :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (le_of_lt hn_pos) hm_pos (by linarith)) l
      exact le_trans h1 (le_trans h2 h3)
    have hterm_le_S : ((n : ℝ) ^ 3 / (m : ℝ)) ^ l ≤ S :=
      Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨hl_ge1, hl_le_j⟩)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ) ^ (V.card + 1) * ((n : ℝ) / (m : ℝ)) ^ l ≤ S := by
      calc
        (n : ℝ) ^ (V.card + 1) * ((n : ℝ) / (m : ℝ)) ^ l
          ≤ (n : ℝ) ^ (2 * l) * ((n : ℝ) / (m : ℝ)) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 hV2l) (by positivity)
        _ = ((n : ℝ) ^ 3 / (m : ℝ)) ^ l := by
            rw [pow_mul, ← mul_pow]; congr 1; ring
        _ ≤ S := hterm_le_S
    have hfinal : ((n : ℝ) / (m : ℝ)) ^ l ≤ (1 / (n : ℝ)) * S / (n : ℝ) ^ V.card := by
      rw [le_div_iff₀ (pow_pos hn_pos V.card), one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
      have : ((n : ℝ) / (m : ℝ)) ^ l * (n : ℝ) ^ V.card * (n : ℝ) =
          (n : ℝ) ^ (V.card + 1) * ((n : ℝ) / (m : ℝ)) ^ l := by
        rw [pow_succ]; ring
      linarith
    exact le_trans hprob1 (le_trans hprob2 hfinal)
  -- Fiber over `v ∈ Finset.range (2 * j)`.
  have hfib : (∑ e ∈ Finset.univ.filter
        (fun e : Fin j ↪ OrderedPair n => ¬ IsDisjointPairTuple e),
        shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2)) =
      ∑ v ∈ Finset.range (2 * j),
        ∑ e ∈ (Finset.univ.filter
            (fun e : Fin j ↪ OrderedPair n => ¬ IsDisjointPairTuple e)).filter
            (fun e => (edgeVerts (Finset.univ.map e)).card = v),
          shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun e : Fin j ↪ OrderedPair n => (edgeVerts (Finset.univ.map e)).card)
      (fun e he => Finset.mem_range.mpr
        (lt_of_le_of_ne (hV_le e) (Finset.mem_filter.mp he).2)) _
  rw [hfib]
  calc
    (∑ v ∈ Finset.range (2 * j),
        ∑ e ∈ (Finset.univ.filter
            (fun e : Fin j ↪ OrderedPair n => ¬ IsDisjointPairTuple e)).filter
            (fun e => (edgeVerts (Finset.univ.map e)).card = v),
          shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2))
      ≤ ∑ v ∈ Finset.range (2 * j),
          ((Fintype.card {e : Fin j ↪ OrderedPair n //
            (edgeVerts (Finset.univ.map e)).card = v} : ℝ) *
            ((1 / (n : ℝ)) * S / (n : ℝ) ^ v)) := by
        refine Finset.sum_le_sum (fun v _ => ?_)
        set F := (Finset.univ.filter
          (fun e : Fin j ↪ OrderedPair n => ¬ IsDisjointPairTuple e)).filter
          (fun e => (edgeVerts (Finset.univ.map e)).card = v)
        have hFsub : F ⊆ Finset.univ.filter
            (fun e : Fin j ↪ OrderedPair n => (edgeVerts (Finset.univ.map e)).card = v) := by
          intro e he; simp only [F, Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩
        calc
          (∑ e ∈ F, shellProb n m (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2))
            ≤ ∑ _e ∈ F, ((1 / (n : ℝ)) * S / (n : ℝ) ^ v) := by
              refine Finset.sum_le_sum (fun e he => ?_)
              have hmem := Finset.mem_filter.mp he
              simpa only [hmem.2] using hemb e hmem.1
          _ = (F.card : ℝ) * ((1 / (n : ℝ)) * S / (n : ℝ) ^ v) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card {e : Fin j ↪ OrderedPair n //
                (edgeVerts (Finset.univ.map e)).card = v} : ℝ) *
                ((1 / (n : ℝ)) * S / (n : ℝ) ^ v) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Fintype.card_subtype]
              exact_mod_cast Finset.card_le_card hFsub
    _ ≤ ∑ _v ∈ Finset.range (2 * j), ((((2 * j) ^ 2) ^ j : ℕ) : ℝ) * ((1 / (n : ℝ)) * S) := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hvlt : v < 2 * j := Finset.mem_range.mp hv
        have hcard_le : (Fintype.card {e : Fin j ↪ OrderedPair n //
            (edgeVerts (Finset.univ.map e)).card = v} : ℝ) ≤
            (n : ℝ) ^ v * ((((2 * j) ^ 2) ^ j : ℕ) : ℝ) := by
          have h1 := card_embeddings_with_verts_card_le n j v
          have h2 : n ^ v * (v ^ 2) ^ j ≤ n ^ v * ((2 * j) ^ 2) ^ j :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_of_lt hvlt) 2) j)
          exact_mod_cast le_trans h1 h2
        have hnv : (0 : ℝ) < (n : ℝ) ^ v := pow_pos hn_pos v
        calc
          (Fintype.card {e : Fin j ↪ OrderedPair n //
              (edgeVerts (Finset.univ.map e)).card = v} : ℝ) *
              ((1 / (n : ℝ)) * S / (n : ℝ) ^ v)
            ≤ ((n : ℝ) ^ v * ((((2 * j) ^ 2) ^ j : ℕ) : ℝ)) *
                ((1 / (n : ℝ)) * S / (n : ℝ) ^ v) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ((((2 * j) ^ 2) ^ j : ℕ) : ℝ) * ((1 / (n : ℝ)) * S) := by
              field_simp [ne_of_gt hnv]
    _ = (1 / (n : ℝ)) * (((2 * j) * ((2 * j) ^ 2) ^ j : ℕ) : ℝ) * S := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

/-- Overlapping-pair contribution to `E[(Y)_j]` vanishes at rate `O_j(1 / n)`. -/
theorem tendsto_overlappingPair_contribution_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun t =>
      ∑ e ∈ Finset.univ.filter
          (fun e : Fin j ↪ OrderedPair (n t) => ¬ IsDisjointPairTuple e),
        shellProb (n t) (m t) (fun w => ∀ r : Fin j, w.1 (e r).1.1 = w.1 (e r).1.2))
      atTop (𝓝 0) := by
  classical
  have hn_real : Tendsto (fun t => (n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hinv_n : Tendsto (fun t => (1 : ℝ) / (n t : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hn_real
  have hS_lim : Tendsto (fun t => ∑ l ∈ Finset.Icc 1 j, ((n t : ℝ) ^ 3 / (m t : ℝ)) ^ l)
      atTop (𝓝 (∑ l ∈ Finset.Icc 1 j, (1 / c) ^ l)) := by
    refine tendsto_finsetSum (Finset.Icc 1 j) (fun l _ => ?_)
    have hinv_mc : Tendsto (fun t => (n t : ℝ) ^ 3 / (m t : ℝ)) atTop (𝓝 (1 / c)) := by
      have h := hmc.inv₀ (ne_of_gt hc)
      simpa only [inv_div, one_div] using h
    exact hinv_mc.pow l
  have hupper : Tendsto (fun t =>
      (1 / (n t : ℝ)) * (((2 * j) * ((2 * j) ^ 2) ^ j : ℕ) : ℝ) *
        ∑ l ∈ Finset.Icc 1 j, ((n t : ℝ) ^ 3 / (m t : ℝ)) ^ l) atTop (𝓝 0) := by
    have h := (hinv_n.mul_const ((((2 * j) * ((2 * j) ^ 2) ^ j : ℕ) : ℝ))).mul hS_lim
    simpa only [zero_mul] using h
  refine squeeze_zero'
    (Eventually.of_forall fun t => Finset.sum_nonneg (fun _ _ => shellProb_nonneg _ _ _))
    ?_ hupper
  filter_upwards [hn.eventually_ge_atTop (2 * j + 1),
    hmc.eventually (Ioi_mem_nhds (half_lt_self hc))] with t hnt hmt_pos
  have hj : 2 * j < n t := by omega
  have hm_pos : 0 < m t := by
    by_contra h0
    have hm0 : m t = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_div] at hmt_pos
    linarith
  exact overlappingPair_contribution_le hj hm_pos

/-- **HEADLINE Factorial Moment Convergence:** along `n_t → ∞`, `m_t / n_t^3 → c ∈ (0, ∞)`,
    for EVERY `j : ℕ`, `E[(Y)_j] → (1 / (4 c))^j`. -/
theorem tendsto_equalPairCount_descFactorial_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun t => shellAverage (n t) (m t)
        (fun w => ((equalPairCount w).descFactorial j : ℝ)))
      atTop (𝓝 ((1 / (4 * c)) ^ j)) := by
  classical
  have hdisj := tendsto_disjointPair_contribution_cubic n m hc hn hmc j
  have hover := tendsto_overlappingPair_contribution_cubic n m hc hn hmc j
  have hsum := hdisj.add hover
  rw [add_zero] at hsum
  refine hsum.congr (fun t => ?_)
  rw [shellAverage_equalPairCount_descFactorial,
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : Fin j ↪ OrderedPair (n t) => IsDisjointPairTuple e)]

/-- Exact truncated alternating binomial sum: for `1 ≤ d`,
    `∑_{r=0}^N (-1)^r binom(d, r) = (-1)^N binom(d - 1, N)`. -/
theorem alternating_sum_choose {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1), (-1 : ℝ) ^ r * (d.choose r : ℝ)) =
      (-1 : ℝ) ^ N * ((d - 1).choose N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : d.choose (N + 1) = (d - 1).choose N + (d - 1).choose (N + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd]
      exact Nat.choose_succ_succ (d - 1) N
    rw [hpascal, Nat.cast_add]
    ring

/-- Exact factorial-to-binomial identity for all `y, k, r : ℕ`. -/
theorem descFactorial_div_factorial_eq_choose_mul (y k r : ℕ) :
    ((y.descFactorial (k + r) : ℝ) / ((k.factorial : ℝ) * (r.factorial : ℝ))) =
      (y.choose k : ℝ) * ((y - k).choose r : ℝ) := by
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [div_eq_iff (ne_of_gt (mul_pos hk_pos hr_pos))]
  have hnat :
      y.descFactorial (k + r) = y.choose k * (y - k).choose r * (k.factorial * r.factorial) := by
    by_cases hkr : k + r ≤ y
    · have h1 := Nat.descFactorial_eq_factorial_mul_choose y (k + r)
      have h2 := Nat.choose_mul (n := y) (Nat.le_add_right k r)
      have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k r)
      have hsub : k + r - k = r := by omega
      rw [hsub] at h2 h3
      calc
        y.descFactorial (k + r)
          = (k + r).factorial * y.choose (k + r) := h1
        _ = (k + r).choose k * k.factorial * r.factorial * y.choose (k + r) := by rw [← h3]
        _ = y.choose (k + r) * (k + r).choose k * (k.factorial * r.factorial) := by ring
        _ = y.choose k * (y - k).choose r * (k.factorial * r.factorial) := by rw [h2]
    · have h0 : y.descFactorial (k + r) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0]
      by_cases hk : k ≤ y
      · have hch0 : (y - k).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
      · have hch0 : y.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
  exact_mod_cast hnat

/-- Truncated inclusion-exclusion / Bonferroni polynomial of degree `k + N`. -/
noncomputable def bonferroniSum (k N y : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (N + 1),
    (-1 : ℝ) ^ r * ((y.descFactorial (k + r) : ℝ) / ((k.factorial : ℝ) * (r.factorial : ℝ)))

theorem bonferroniSum_eval (k N y : ℕ) :
    bonferroniSum k N y =
      if y < k then 0
      else if y = k then 1
      else (y.choose k : ℝ) * (-1 : ℝ) ^ N * ((y - k - 1).choose N : ℝ) := by
  unfold bonferroniSum
  simp_rw [descFactorial_div_factorial_eq_choose_mul]
  by_cases hlt : y < k
  · simp only [hlt, ↓reduceIte]
    have hch0 : y.choose k = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [hch0]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : y = k
    · subst heq
      simp only [↓reduceIte, Nat.choose_self, Nat.sub_self]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        have : (0 : ℕ).choose r = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)
        simp [this]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    · simp only [heq, ↓reduceIte]
      have hd : 1 ≤ y - k := by omega
      calc
        (∑ r ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ r * ((y.choose k : ℝ) * ((y - k).choose r : ℝ)))
          = (y.choose k : ℝ) *
              ∑ r ∈ Finset.range (N + 1), (-1 : ℝ) ^ r * ((y - k).choose r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
        _ = (y.choose k : ℝ) * ((-1 : ℝ) ^ N * ((y - k - 1).choose N : ℝ)) := by
            rw [alternating_sum_choose hd N]
        _ = (y.choose k : ℝ) * (-1 : ℝ) ^ N * ((y - k - 1).choose N : ℝ) := by ring

/-- Bonferroni lower bound (odd truncation `2 M + 1`). -/
theorem bonferroni_lower (k M y : ℕ) :
    bonferroniSum k (2 * M + 1) y ≤ if y = k then (1 : ℝ) else 0 := by
  rw [bonferroniSum_eval]
  by_cases hlt : y < k
  · have hne : y ≠ k := ne_of_lt hlt
    simp [hlt, hne]
  · by_cases heq : y = k
    · simp [heq]
    · simp only [hlt, heq, ↓reduceIte]
      have hneg : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg]
      have hnn : 0 ≤ (y.choose k : ℝ) * ((y - k - 1).choose (2 * M + 1) : ℝ) := by positivity
      linarith

/-- Bonferroni upper bound (even truncation `2 M`). -/
theorem bonferroni_upper (k M y : ℕ) :
    (if y = k then (1 : ℝ) else 0) ≤ bonferroniSum k (2 * M) y := by
  rw [bonferroniSum_eval]
  by_cases hlt : y < k
  · have hne : y ≠ k := ne_of_lt hlt
    simp [hlt, hne]
  · by_cases heq : y = k
    · simp [heq]
    · simp only [hlt, heq, ↓reduceIte]
      have hpos : (-1 : ℝ) ^ (2 * M) = 1 := by
        rw [pow_mul]; norm_num
      rw [hpos, mul_one]
      positivity

/-- Partial sums of `∑ x^r / r!` converge to `Real.exp x`. -/
theorem tendsto_exp_partial_sum (x : ℝ) :
    Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (N + 1), x ^ r / (r.factorial : ℝ))
      atTop (𝓝 (Real.exp x)) := by
  have hsum : HasSum (fun r : ℕ => x ^ r / (r.factorial : ℝ)) (Real.exp x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    simpa only [Real.exp_eq_exp_ℝ] using h
  exact (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- **HEADLINE Pointwise Poisson PMF Convergence:** along `n_t → ∞`, `m_t / n_t^3 → c ∈ (0, ∞)`,
    for EVERY `k : ℕ`, `P(Y = k) → exp(-1 / (4 c)) * (1 / (4 c))^k / k!`. -/
theorem tendsto_equalPairCount_pmf_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun t => shellProb (n t) (m t) (fun w => equalPairCount w = k))
      atTop (𝓝 (Real.exp (-(1 / (4 * c))) * (1 / (4 * c)) ^ k / (k.factorial : ℝ))) := by
  set μ : ℝ := 1 / (4 * c)
  have hfact := fun j => tendsto_equalPairCount_descFactorial_cubic n m hc hn hmc j
  have hbonf_lim : ∀ N : ℕ,
      Tendsto (fun t => shellAverage (n t) (m t) (fun w => bonferroniSum k N (equalPairCount w)))
        atTop (𝓝 ((μ ^ k / (k.factorial : ℝ)) *
          ∑ r ∈ Finset.range (N + 1), (-μ) ^ r / (r.factorial : ℝ))) := by
    intro N
    have hlin : ∀ t,
        shellAverage (n t) (m t) (fun w => bonferroniSum k N (equalPairCount w)) =
          ∑ r ∈ Finset.range (N + 1),
            ((-1 : ℝ) ^ r / ((k.factorial : ℝ) * (r.factorial : ℝ))) *
              shellAverage (n t) (m t)
                (fun w => ((equalPairCount w).descFactorial (k + r) : ℝ)) := by
      intro t
      have hfun : (fun w : NaturalShell (n t) (m t) => bonferroniSum k N (equalPairCount w)) =
          ∑ r ∈ Finset.range (N + 1),
            ((-1 : ℝ) ^ r / ((k.factorial : ℝ) * (r.factorial : ℝ))) •
              (fun w : NaturalShell (n t) (m t) =>
                ((equalPairCount w).descFactorial (k + r) : ℝ)) := by
        funext w
        simp only [bonferroniSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      rw [hfun, map_sum]
      refine Finset.sum_congr rfl (fun r _ => by rw [map_smul, smul_eq_mul])
    simp_rw [hlin]
    have hsum : Tendsto (fun t => ∑ r ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ r / ((k.factorial : ℝ) * (r.factorial : ℝ))) *
          shellAverage (n t) (m t)
            (fun w => ((equalPairCount w).descFactorial (k + r) : ℝ)))
        atTop (𝓝 (∑ r ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ r / ((k.factorial : ℝ) * (r.factorial : ℝ))) * μ ^ (k + r))) :=
      tendsto_finsetSum (Finset.range (N + 1)) (fun r _ => (hfact (k + r)).const_mul _)
    convert hsum using 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  -- Pick `M` large enough that both even/odd partial sums are within `ε / 2`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L : ℝ := Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)
  have hexp := (tendsto_exp_partial_sum (-μ)).const_mul (μ ^ k / (k.factorial : ℝ))
  have hL_eq : (μ ^ k / (k.factorial : ℝ)) * Real.exp (-μ) = L := by unfold L; ring
  rw [hL_eq] at hexp
  have hev_N : ∀ᶠ N in atTop,
      |(μ ^ k / (k.factorial : ℝ)) * (∑ r ∈ Finset.range (N + 1), (-μ) ^ r / (r.factorial : ℝ)) -
        L| < ε / 2 := by
    have := (Metric.tendsto_nhds.mp hexp) (ε / 2) (half_pos hε)
    simpa only [Real.dist_eq] using this
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_N
  set M : ℕ := M₀
  have hodd_close := hM₀ (2 * M + 1) (by omega)
  have heven_close := hM₀ (2 * M) (by omega)
  have hlo_ev := (Metric.tendsto_nhds.mp (hbonf_lim (2 * M + 1))) (ε / 2) (half_pos hε)
  have hhi_ev := (Metric.tendsto_nhds.mp (hbonf_lim (2 * M))) (ε / 2) (half_pos hε)
  filter_upwards [hlo_ev, hhi_ev] with t hlo hhi
  rw [Real.dist_eq] at hlo hhi ⊢
  have hle_lo : shellAverage (n t) (m t) (fun w => bonferroniSum k (2 * M + 1) (equalPairCount w)) ≤
      shellProb (n t) (m t) (fun w => equalPairCount w = k) := by
    unfold shellProb
    refine shellAverage_mono_local (fun w => ?_)
    by_cases hy : equalPairCount w = k <;>
      simpa [hy] using bonferroni_lower k M (equalPairCount w)
  have hle_hi : shellProb (n t) (m t) (fun w => equalPairCount w = k) ≤
      shellAverage (n t) (m t) (fun w => bonferroniSum k (2 * M) (equalPairCount w)) := by
    unfold shellProb
    refine shellAverage_mono_local (fun w => ?_)
    by_cases hy : equalPairCount w = k <;>
      simpa [hy] using bonferroni_upper k M (equalPairCount w)
  rw [abs_lt] at hodd_close heven_close hlo hhi ⊢
  constructor <;> linarith

/-- **HEADLINE All-Distinct Limit:** along `m_t / n_t^3 → c ∈ (0, ∞)`,
    `P(all entries distinct) = P(Y = 0) → exp(-1 / (4 c))`. -/
theorem tendsto_all_distinct_cubic (n m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hn : Tendsto n atTop atTop)
    (hmc : Tendsto (fun t => (m t : ℝ) / (n t : ℝ) ^ 3) atTop (𝓝 c)) :
    Tendsto (fun t => shellProb (n t) (m t) (fun w => Function.Injective w.1))
      atTop (𝓝 (Real.exp (-(1 / (4 * c))))) := by
  have h0 := tendsto_equalPairCount_pmf_cubic n m hc hn hmc 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h0
  refine h0.congr (fun t => ?_)
  exact shellProb_congr (fun w => equalPairCount_eq_zero_iff_injective w)

theorem poisson_collisions : Claim := by
  intro n m c hc hn hm
  exact ⟨tendsto_equalPairCount_pmf_cubic n m hc hn hm,
    tendsto_all_distinct_cubic n m hc hn hm⟩

#print axioms poisson_collisions
end CompositionCollisions
