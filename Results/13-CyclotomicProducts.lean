/-
A negative answer to Bundschuh and Väänänen’s Problem 1.4 for every composite d.

---

For each divisor l > 1 of d, form the infinite product of the l-th
cyclotomic polynomial evaluated at z, z^d, z^(d²), … .
Multiplying these functions gives 1/(1-z) throughout the open unit disk.

For composite d, all these indices belong to the proposed family T_d.
The displayed relation therefore witnesses algebraic dependence over ℂ(z).

P. Bundschuh and K. Väänänen, Arithmetic properties of infinite products of
cyclotomic polynomials, Bull. Aust. Math. Soc. 93 (2016), p. 376.
https://doi.org/10.1017/S0004972715001550

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
@[expose] public section
open Polynomial Filter
open scoped Topology

namespace CyclotomicProducts

noncomputable def F (d l : ℕ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (cyclotomic l ℂ).eval (z ^ (d ^ j))

def Claim : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ z : ℂ, ‖z‖ < 1 →
    (1-z) * ∏ l ∈ d.divisors.erase 1, F d l z = 1

end CyclotomicProducts

/-! ## Proofs -/

namespace CyclotomicProducts

theorem relation : Claim := by
  intro d hd z hz
  have hd' : 1 < d := hd
  let x (j : ℕ) := z ^ (d ^ j)
  have hx : Tendsto x atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp
      (pow_right_strictMono₀ hd').tendsto_atTop
  have hp (l : ℕ) (hl : l ∈ d.divisors.erase 1) :
      HasProd (fun j => (cyclotomic l ℂ).eval (x j)) (F d l z) := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hl
    have hl' : 1 < l := by have := Nat.pos_of_mem_divisors hm; omega
    obtain ⟨Q,hQ⟩ := (X_dvd_iff (f := cyclotomic l ℂ - 1)).mpr
      (by simp [cyclotomic_coeff_zero ℂ hl'])
    have hs : Summable fun j => ‖x j‖ :=
      (summable_geometric_of_norm_lt_one (show ‖‖z‖‖ < 1 by simpa using hz)
        |>.comp_injective (pow_right_strictMono₀ hd').injective).congr
        (fun j => by simp [x])
    have ht : Summable fun j => ‖(cyclotomic l ℂ).eval (x j) - 1‖ := by
      apply (hs.mul_right (‖Q.eval 0‖ + 1)).of_norm_bounded_eventually_nat
      filter_upwards [(Q.continuous.tendsto 0 |>.comp hx).norm.eventually
        (gt_mem_nhds (lt_add_one ‖Q.eval 0‖))] with j hj
      change ‖Q.eval (x j)‖ < _ at hj
      have he := congrArg (Polynomial.eval (x j)) hQ
      simp only [eval_sub,eval_one,eval_mul,eval_X] at he
      rw [he,norm_norm,norm_mul]
      exact mul_le_mul_of_nonneg_left hj.le (norm_nonneg _)
    have h : Multipliable (fun j => (cyclotomic l ℂ).eval (x j)) := by
      simpa using multipliable_one_add_of_summable ht
    exact h.hasProd
  let g (j : ℕ) := ∏ l ∈ d.divisors.erase 1, (cyclotomic l ℂ).eval (x j)
  have hstep (j : ℕ) : g j * (1 - x j) = 1 - x (j+1) := by
    have he := congrArg (evalRingHom (x j)) (prod_cyclotomic_eq_geom_sum (by omega : 0 < d) ℂ)
    simp only [map_prod,map_sum,map_pow,coe_evalRingHom,eval_X] at he
    unfold g
    rw [he, geom_sum_mul_neg]
    simp [x,pow_succ,pow_mul]
  have htel (n : ℕ) : (1-z) * ∏ j ∈ Finset.range n, g j = 1 - x n := by
    induction n with
    | zero => simp [x]
    | succ n ih => rw [Finset.prod_range_succ,← mul_assoc,ih,mul_comm,hstep]
  have hlim := (hasProd_prod hp).tendsto_prod_nat.const_mul (1-z)
  have hright : Tendsto (fun n => 1 - x n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ))).sub hx
  exact tendsto_nhds_unique hlim (hright.congr' (Eventually.of_forall fun n => (htel n).symm))

#print axioms relation
end CyclotomicProducts
