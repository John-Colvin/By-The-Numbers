-- STATEMENT ONLY · Release 14
-- See the README for the proof release time and SHA-256.
-- https://github.com/John-Colvin/By-The-Numbers#results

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
