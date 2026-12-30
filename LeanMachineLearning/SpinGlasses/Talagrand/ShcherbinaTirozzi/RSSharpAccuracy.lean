/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarksWeightedBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.GibbsVariance
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConfinementScaling
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import TauCeti.Analysis.Calculus.Deriv.Second

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavity
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavitySecondOrder
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapProductRate
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityMarked
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinAssembly
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

/-!
# The Shcherbina--Tirozzi model: Theorem 3.2.14

The replica-symmetric equations hold with accuracy `K/(N+1)` (Talagrand, *Spin Glasses*, Vol. I,
Theorem 3.2.14, Eq. (3.118)). The proof compares the averages at the two ends of the auxiliary
path to second order (Eqs. (3.119) and (3.120)), turns this into estimates of the terms of
Proposition 3.2.1, and integrates the derivative along the cavity path. The estimates are proved
for confinement in a bounded range, where the variance gap is uniform, and then rescaled.

## Main declarations

* `SpinGlasses.exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le`: Eq. (3.119).
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div`: the replaced terms
  of Proposition 3.2.1 at rate `1/(N+1)`.
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div`: Eq. (3.118), for
  any finite set of replicas.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_accuracy_div`: the replica-symmetric
  equations with accuracy `K/(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology RealInnerProductSpace SpinGlasses.DisorderNotation
  SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-! ### The marked average at the two ends -/

/-- At `v = 1` the auxiliary thermal variable drops out: the marked average is the average of the
cavity system with `M + 1` constraints, with the marks read on the last constraint. -/
theorem shcherbinaTirozziAuxCavityMarked_one {L : Type*} [Fintype L] {N M : ℕ} (κ h : ℝ)
    (r : ℝ≥0) (rBar t q ρ : ℝ) (u : ℝ → ℝ) (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) :
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 1 =
      ∫ d, ∫ σ, g σ * ∏ i, iteratedDeriv (e i) (fun x => Real.exp (u x))
            cfield[N, t, d.2.1, Fin.last M, σ i] /
          Real.exp (u cfield[N, t, d.2.1, Fin.last M, σ i])
        ∂(Measure.pi fun _ : L => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M + 1, r] := by
  simp only [shcherbinaTirozziAuxCavityMarked, shcherbinaTirozziAuxField_one]
  exact integral_pi_shcherbinaTirozziAuxCavity_one_disorder κ h r rBar t q ρ u fun d σ =>
    g σ * ∏ i, iteratedDeriv (e i) (fun x => Real.exp (u x)) cfield[N, t, d.2.1, Fin.last M, σ i] /
      Real.exp (u cfield[N, t, d.2.1, Fin.last M, σ i])

/-- **Lemma 3.2.7 for marked averages.** At `v = 0`, two marks of order one on distinct replicas
produce the factor `r / α`, and one mark of order two the factor `r̄ / α`, compared with the
average without marks. -/
theorem shcherbinaTirozziAuxCavityMarked_zero_identities {L : Type*} [Fintype L]
    [DecidableEq L] {N M : ℕ} {κ h : ℝ} (r : ℝ≥0) (rBar t q ρ α : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (hu₀ : ∀ x, u x ≤ 0)
    (g : (L → ℝ^(N + 1)) → ℝ) :
    (∀ l₁ l₂ : L, l₁ ≠ l₂ →
      α * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g
          (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) 0 =
        shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) *
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0) ∧
      ∀ l : L,
        α * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g
            (fun i => if i = l then 2 else 0) 0 =
          shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) *
            shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0 := by
  have hum : Measurable u := hu.continuous.measurable
  have hzero := (shcherbinaTirozziAuxCavityMarked_zero_order N M κ h r rBar t q ρ u g 0).trans
    (integral_shcherbinaTirozziAuxCavity_zero κ h r rBar t q ρ hum hu₀ g)
  refine ⟨fun l₁ l₂ hne => ?_, fun l => ?_⟩
  · refine Eq.trans ?_ ((integral_shcherbinaTirozziAuxCavity_zero_deriv_mul α κ h r rBar t q ρ hum
      hu₀ hne g).trans (congrArg (_ * ·) hzero.symm))
    simp only [shcherbinaTirozziAuxCavityMarked, prod_iteratedDeriv_one_exp_comp_div hu hne,
      mul_comm (g _)]
  · refine Eq.trans ?_ ((integral_shcherbinaTirozziAuxCavity_zero_deriv_two α κ h r rBar t q ρ hum
      hu₀ l g).trans (congrArg (_ * ·) hzero.symm))
    simp only [shcherbinaTirozziAuxCavityMarked, prod_iteratedDeriv_two_exp_comp_div hu hu',
      mul_comm (g _)]

/-! ### Equation (3.119) -/

/-- At `v = 0` the marks do not see the spins: they change the average of a spin observable at most
by the product of their bounds. -/
private theorem abs_shcherbinaTirozziAuxCavityMarked_zero_le {L : Type*} [Fintype L] {N M : ℕ}
    (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) {B : ℝ}
    (hB : ∀ i x, |iteratedDeriv (e i) (fun y => Real.exp (u y)) x| ≤ B * Real.exp (u x)) :
    |shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 0| ≤
      B ^ Fintype.card L *
        |shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0| := by
  have hb := abs_integral_shcherbinaTirozziAuxCavity_zero_mul_prod_le (N := N) (M := M)
    κ h r rBar t q ρ hu hu0
    (ψ := fun i x => iteratedDeriv (e i) (fun y => Real.exp (u y)) x / Real.exp (u x))
    (B := fun _ => B) (fun i x => by
      rw [abs_div, Real.abs_exp, div_le_iff₀ (Real.exp_pos _)]
      exact hB i x) g
  rwa [Finset.prod_const, Finset.card_univ,
    ← integral_shcherbinaTirozziAuxCavity_zero κ h r rBar t q ρ hu hu0 g,
    ← shcherbinaTirozziAuxCavityMarked_zero_order] at hb

/-- The average at `v = 0` of a product of last spins times the centered overlap, whose last term
carries the factor `t`, is of order `1/(N+1)` at the replica-symmetric parameters. -/
private theorem exists_abs_shcherbinaTirozziAuxCavity_zero_prod_last_mul_overlap_le
    (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (ρ q r rBar : ℝ) (a : I → J) (b c : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M + 1] →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      |shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
        (fun σ => (∏ z, σ (a z) (Fin.last N)) *
          (cavOverlap[N, t, σ b, σ c] - if b = c then ρ else q)) (fun _ => 0) 0| ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_c, hK_c, hcmp⟩ := exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_mul_overlap_le
    (R := J) I κ₀ h₀ D (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  obtain ⟨K_A, hK_A, hover⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_le J I κ₀ h₀ D hκ₀
  obtain ⟨K_s, hK_s, hsite⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_truncated_sub_le I κ₀ h₀ D
      (10 * D ^ 2) hκ₀
  refine ⟨K_c + (K_s + K_A), by positivity, fun N M κ h t u ρ q r rBar a b c hκ hh ht hM hN hconc
    hu0 huD hud huDk hρ hq hr hrBar => ?_⟩
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, ⟨-, hrr, hrR, hdiff⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1 hu2
    hD1 hD2 hρ hq hr hrBar
  have h01 := hcmp hκ hh r.toNNReal hrr hrR hdiff ht hM hN hconc hu0 huD hu1 hu2 hD1 hD2 a b c hρ
    hq rfl
  have h2 := hover N M κ h t u a b c hκ hh ht hM hN hconc hu0 huD hud huDk hρ hq hr hrBar
  have hs := hsite N M κ h t t (if b = c then ρ else q) rBar r.toNNReal u a b c hκ hh ht ht hrr hrR
    ((Nat.le_succ M).trans hM) hconc hu0 hu1 hu2 hD1 hD2
  have hone := shcherbinaTirozziAuxCavityMarked_one (N := N) (M := M) κ h r.toNNReal rBar t q ρ u
    (fun σ : J → ℝ^(N + 1) => (∏ z, σ (a z) (Fin.last N)) *
      (cavOverlap[N, t, σ b, σ c] - if b = c then ρ else q)) (fun _ => 0)
  simp only [iteratedDeriv_zero, div_self (Real.exp_pos _).ne', Finset.prod_const_one, mul_one]
    at hone
  rw [← hone] at hs
  have h1 := (abs_sub_abs_le_abs_sub _ _).trans hs
  have h0 := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le h01)
  rw [add_div, add_div]
  linarith

/-- **Eq. (3.119).** For a product of last spins and marks of total order at most two, the
marked auxiliary average changes by order `1/(N+1)` between `v = 0` and `v = 1`, at the
replica-symmetric parameters and for confinement in a bounded range. -/
theorem exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le
    (R I : Type) [Fintype R] [Fintype I] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R) (d : R → ℕ)
      {ρ q r rBar : ℝ} {J : ℝ → ℝ},
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) → (∑ i, d i ≤ 2) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M + 1] →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      J = shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
        (fun σ => ∏ z, σ (a z) (Fin.last N)) d →
      |J 1 - J 0| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_t, hK_t, htaylor⟩ :=
    exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le_of_confinement_le (R := R) I
      κ₀ κ₁ h₀ D (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  obtain ⟨K₀, hK₀, hzero⟩ :=
    exists_abs_shcherbinaTirozziAuxCavity_zero_prod_last_mul_overlap_le (Option (Option R)) I
      κ₀ h₀ D hκ₀
  obtain ⟨C_U, hC_U, hexp⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le 4 D
  have hC : 0 ≤ C_U ^ Fintype.card (Option (Option R)) := pow_nonneg (zero_le_one.trans hC_U) _
  refine ⟨K_t + Fintype.card R * (2 * Fintype.card R + 1) *
    (C_U ^ Fintype.card (Option (Option R)) * K₀), by positivity, ?_⟩
  intro N M κ h t u a d ρ q r rBar J hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk hd hρ hq hr hrBar hJ
  subst hJ
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨⟨hq0, -, -⟩, ⟨-, hrr, hrR, hdiff⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0
    huD hu1 hu2 hD1 hD2 hρ hq hr hrBar
  have hgap : 0 < ρ - q := (inv_pos.2 (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg ((abs_nonneg _).trans (hD1 0)) (by positivity)))).trans_le
      (inv_confinement_add_load_le_shcherbinaTirozzi_overlap_sub (N := N) (M := M + 1)
        (h := h) hκpos hM hu1 hu2 hu0 hD1 hD2 hρ hq)
  have hd2 (i : R) : d i ≤ 2 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans hd
  obtain ⟨-, hlim⟩ := hasDerivWithinAt_zero_shcherbinaTirozziAuxCavityMarked (R := R) (n := 2)
    (D := D) (N := N) (M := M) (h := h) hκpos r.toNNReal hrr ht.1 ht.2 hu0 hud huDk
    (f := fun σ => ∏ z, σ (a z) (Fin.last N)) (by fun_prop)
    (abs_prod_apply_le_prod_one_add_norm_pow · a) d hd2 hq0 hgap
  have h120 := htaylor hκ hκ₁ hh r.toNNReal hrr hrR hdiff ht hM hN hconc hu0 huD hud huDk a d hd hρ
    hq _ rfl hlim
  -- bound the derivative at zero
  have hterm (b c : Option (Option R)) := (abs_shcherbinaTirozziAuxCavityMarked_zero_le (N := N)
    (M := M) κ h r.toNNReal rBar t q ρ hu1.continuous.measurable hu0
    (fun σ => (∏ z, σ (some (some (a z))) (Fin.last N)) *
      (cavOverlap[N, t, σ b, σ c] - if b = c then ρ else q))
    (fun i => Option.elim' 0 (Option.elim' 0 d) i + (if i = b then 1 else 0) +
      (if i = c then 1 else 0))
    (fun i x => (hexp u hud huDk).2 _ (elim'_add_ite_add_ite_le hd2 b c i) x)).trans
    (mul_le_mul_of_nonneg_left (hzero N M κ h t u ρ q r rBar (fun z => some (some (a z))) b c hκ hh
      ht hM hN hconc hu0 huD hud huDk hρ hq hr hrBar) hC)
  have hsum := mul_abs_mul_sum_sum_le_of_mul_abs_le (replicaPairCoeff R) _ zero_le_one
    (one_half_pos (α := ℝ)).le fun b c => (one_mul _).trans_le (hterm b c)
  rw [one_mul, half_mul_sum_sum_abs_replicaPairCoeff] at hsum
  refine (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans h120)).trans
    ((add_le_add_right hsum _).trans_eq ?_)
  ring

/-! ### The terms of Proposition 3.2.1 -/

/-- The two replaced terms of Proposition 3.2.1, for a product of last spins, with an error of
order `1/(N+1)`. -/
theorem exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div
    (R I : Type) [Fintype R] [Fintype I] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M + 1] →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      (∀ l : R,
        |((M : ℝ) + 1) / ((N : ℝ) + 1) * (∫ d, ∫ σ, (∏ z, σ (a z) (Fin.last N)) *
              (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ l] +
                deriv u cfield[N, t, d.2.1, Fin.last M, σ l] ^ 2)
              ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, t, u, d])
              ∂cavLaw[N, M + 1, r.toNNReal]) -
          rBar * ∫ d, ∫ σ, ∏ z, σ (a z) (Fin.last N)
              ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, t, u, d])
              ∂cavLaw[N, M + 1, r.toNNReal]| ≤ K / ((N : ℝ) + 1)) ∧
      ∀ l₁ l₂ : R, l₁ ≠ l₂ →
        |((M : ℝ) + 1) / ((N : ℝ) + 1) * (∫ d, ∫ σ, (∏ z, σ (a z) (Fin.last N)) *
              (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
                deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂])
              ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, t, u, d])
              ∂cavLaw[N, M + 1, r.toNNReal]) -
          r * ∫ d, ∫ σ, ∏ z, σ (a z) (Fin.last N)
              ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, t, u, d])
              ∂cavLaw[N, M + 1, r.toNNReal]| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, h119⟩ :=
    exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le R I κ₀ κ₁ h₀ D hκ₀
  refine ⟨(10 + (30 * D ^ 2 + 10 * |D|)) * K₁, by positivity, ?_⟩
  intro N M κ h t u a ρ q r rBar hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk hρ hq hr hrBar
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, ⟨hcoe, hrr, hrR, hdiff⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1
    hu2 hD1 hD2 hρ hq hr hrBar
  have hr0 : 0 ≤ r := r.toNNReal.coe_nonneg.trans_eq hcoe
  rw [hcoe] at hrr hrR hdiff
  set α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1) with hαdef
  have hα : |α| ≤ 10 := by
    rw [hαdef, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast hM
  let g (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
  let J (e : R → ℕ) (v : ℝ) :=
    shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u g e v
  have hstep (e : R → ℕ) (he : ∑ i, e i ≤ 2) : |J e 1 - J e 0| ≤ K₁ / ((N : ℝ) + 1) :=
    h119 N M κ h t u a e hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk he hρ hq hr hrBar rfl
  -- an identity between the averages at `v = 0` holds at `v = 1` up to the two increments
  have hcombine (e : R → ℕ) (he : ∑ i, e i ≤ 2) {c : ℝ} (hc : |c| ≤ 30 * D ^ 2 + 10 * |D|)
      (hz : α * J e 0 = c * J (fun _ => 0) 0) : |α * J e 1 - c * J (fun _ => 0) 1| ≤
        (10 + (30 * D ^ 2 + 10 * |D|)) * K₁ / ((N : ℝ) + 1) :=
    (abs_mul_sub_mul_le_of_mul_eq_mul hz hα hc (hstep e he) (hstep _ (by simp))).trans_eq (by ring)
  have hone := shcherbinaTirozziAuxCavityMarked_one (N := N) (M := M) κ h r.toNNReal rBar t q ρ u g
  have hJ0 := hone fun _ => 0
  simp only [iteratedDeriv_zero, div_self (Real.exp_pos _).ne', Finset.prod_const_one, mul_one]
    at hJ0
  have hid := shcherbinaTirozziAuxCavityMarked_zero_identities (N := N) (M := M) (κ := κ)
    (h := h) r.toNNReal rBar t q ρ α hu1 hu2 hu0 g
  rw [← hr, ← hrBar] at hid
  refine ⟨fun l => ?_, fun l₁ l₂ hne => ?_⟩
  · have hJ := hone fun i => if i = l then 2 else 0
    simp only [prod_iteratedDeriv_two_exp_comp_div hu1 hu2] at hJ
    refine (congrArg₂ (fun x y => |α * x - rBar * y|) hJ hJ0).symm.trans_le
      (hcombine _ (by simp) (abs_le.2 ⟨?_, ?_⟩) (hid.2 l))
    · linarith only [hr0, hdiff, le_abs_self D, sq_nonneg D]
    · linarith only [hrr, hrR, abs_nonneg D, sq_nonneg D]
  · have hJ := hone fun i => if i = l₁ ∨ i = l₂ then 1 else 0
    simp only [prod_iteratedDeriv_one_exp_comp_div hu1 hne] at hJ
    refine (congrArg₂ (fun x y => |α * x - r * y|) hJ hJ0).symm.trans_le
      (hcombine _ ?_ (abs_le.2 ⟨?_, ?_⟩) (hid.1 l₁ l₂ hne))
    · rw [Fintype.sum_eq_add l₁ l₂ hne fun i hi => ite_eq_right (not_or.2 hi)]
      simp
    · linarith only [hr0, abs_nonneg D, sq_nonneg D]
    · linarith only [hrR, abs_nonneg D, sq_nonneg D]

/-! ### Theorem 3.2.14 -/

/-- The increment between `t = 0` and `t = 1` of the product of two last spins, read on any two
of finitely many replicas, is of order `1/(N+1)`. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_eight_le
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M + 1] →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 0, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, hone⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div (Option R) (Fin 2 ⊕ Fin 2)
      κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K₂, hK₂, htwo⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div (Option (Option R))
      (Fin 2 ⊕ Fin 2) κ₀ κ₁ h₀ D hκ₀
  refine ⟨((Fintype.card R : ℝ) + 1) * K₁ + 3 * ((Fintype.card R : ℝ) + 1) ^ 2 * K₂, by positivity,
    ?_⟩
  intro N M κ h u b ρ q r rBar hκ hκ₁ hh hM hN hconc hu0 huD hud huDk hρ hq hr hrBar
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, ⟨hcoe, hrr, -⟩, -⟩ := hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1 hu2 hD1
    hD2 hρ hq hr hrBar
  have hfm : Measurable fun σ : R → ℝ^(N + 1) => σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N) := by
    fun_prop
  have hfb (σ : R → ℝ^(N + 1)) := abs_prod_apply_le_prod_one_add_norm_pow (j := Fin.last N) σ b
  simp only [Fin.prod_univ_two] at hfb
  refine (norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    (continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (R := R)
      (h := h) hκpos r.toNNReal hrr hu0 hu1 hD1 hfm hfb) (fun t ht => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
  have ht' := Ioo_subset_Icc_self ht
  -- the two square factors and the pair of factors are read as two more last spins
  obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_constraint_estimates
    (R_rep := R) (N := N) (M := M) (h := h) (E₁ := K₁ / ((N : ℝ) + 1)) (E₂ := K₂ / ((N : ℝ) + 1))
    hκpos (r.toNNReal.coe_nonneg.trans_eq hcoe) (hrr.trans_eq hcoe) ht.1 ht.2 hu0 hu1 hu2 hD1 hD2
    hfm hfb
    (fun o => by
      simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_two] using
        (hone N M κ h t u (Sum.elim (fun z => some (b z)) ![o, o]) hκ hκ₁ hh ht' hM hN hconc hu0
          huD hud huDk hρ hq hr hrBar).1 o)
    (fun x y hxy => by
      simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (htwo N M κ h t u (Sum.elim (fun z => some (some (b z))) ![x, y]) hκ hκ₁ hh ht' hM hN hconc
          hu0 huD hud huDk hρ hq hr hrBar).2 x y hxy)
  exact ⟨d, hd, hdb.trans_eq (by ring)⟩

/-- The increment between `t = 0` and `t = 1` of a product of two last spins is of order
`1/(N+1)`, for confinement in a bounded range, any number of spins and any number of
constraints. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_le
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M] →
      r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d])
            ∂cavLaw[N, M, r.toNNReal]) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 0, u, d])
            ∂cavLaw[N, M, r.toNNReal]| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_eight_le R κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K_m, hK_m, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (Fin 2) κ₀ h₀ D (10 * D ^ 2) hκ₀
  have hK0 : 0 ≤ max K₁ (16 * (1 + K_m)) := hK₁.trans (le_max_left _ _)
  refine ⟨max K₁ (16 * (1 + K_m)), hK0, ?_⟩
  intro N M κ h u b ρ q r rBar hκ hκ₁ hh hM hconc hu0 huD hud huDk hρ hq hr hrBar
  have hn : 0 < (N : ℝ) + 1 := by positivity
  rcases M with _ | M
  · rw [integral_apply_shcherbinaTirozziCavity_sub_eq_zero_of_no_constraint (N := N) κ h u
      (show r.toNNReal = 0 by simp [hr, shcherbinaTirozziR])
      (show rBar = 0 by simp [hrBar, shcherbinaTirozziRBar]) 1 0
      fun μ => ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
        ∂(Measure.pi fun _ : R => μ), abs_zero]
    exact div_nonneg hK0 hn.le
  by_cases hN : 8 ≤ N + 1
  · exact (h₁ N M κ h u b (r := r) (rBar := rBar) hκ hκ₁ hh hM hN hconc hu0 huD hud huDk hρ hq
      (by rwa [← Nat.cast_add_one M]) (by rwa [← Nat.cast_add_one M])).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)
  -- for fewer than eight spins both averages are bounded
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨-, -, -, hr0, hrR, hrr, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu0
    (neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD) hu1 hu2 hD1 hD2 hρ hq hr hrBar
  rw [← Real.coe_toNNReal r hr0] at hrR hrr
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |∫ d, ∫ σ : R → ℝ^(N + 1), ∏ z, σ (b z) (Fin.last N)
        ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, s, u, d])
        ∂cavLaw[N, M + 1, r.toNNReal]| ≤ 1 + K_m :=
    (abs_integral_shcherbinaTirozziCavity_le_sqrt_integral_sq (N := N) (M := M + 1) (h := h)
      (hκ₀.trans_le hκ) r.toNNReal hrr hs hu0 hu1 hD1
      (f := fun σ : R → ℝ^(N + 1) => ∏ z, σ (b z) (Fin.last N)) (by fun_prop)
      (abs_prod_apply_le_prod_one_add_norm_pow · b)).trans
        ((Real.sqrt_le_sqrt (hmom (J := R) N M κ h s rBar r.toNNReal u D b hκ hh hs hrr hrR
          (by omega) hconc hu0 hu1 hu2 hD1 hD2)).trans
            (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩))
  simp only [Fin.prod_univ_two] at hbound
  refine (abs_sub _ _).trans ((add_le_add (hbound 1 (right_mem_Icc.2 zero_le_one))
    (hbound 0 (left_mem_Icc.2 zero_le_one))).trans ?_)
  rw [le_div_iff₀ hn]
  have hN8 : (N : ℝ) + 1 ≤ 8 := by exact_mod_cast (show N + 1 ≤ 8 by omega)
  refine le_trans ?_ (le_max_right K₁ _)
  nlinarith

/-- Rescaling the spins by `√κ` replaces the potential `u` by `y ↦ u (y / √κ)` and the field `h` by
`h / √κ`. The hypotheses on `u` and `h` are kept, with constants depending only on a lower bound
for `κ`. -/
private theorem potential_div_sqrt_bounds {κ₀ κ h₀ h D : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    (hh : |h| ≤ h₀) {u : ℝ → ℝ} (hconc : ConcaveOn ℝ univ u) (huD : -D ≤ u 0)
    (hud : ∀ j < 4, Differentiable ℝ (iteratedDeriv j u))
    (huDk : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) :
    |h / Real.sqrt κ| ≤ h₀ * max 1 κ₀⁻¹ ∧ ConcaveOn ℝ univ (fun y => u (y / Real.sqrt κ)) ∧
      -(|D| * max 1 κ₀⁻¹ ^ 4) ≤ u (0 / Real.sqrt κ) ∧
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j fun y => u (y / Real.sqrt κ))) ∧
      ∀ j, 1 ≤ j → j ≤ 4 → ∀ x,
        |iteratedDeriv j (fun y => u (y / Real.sqrt κ)) x| ≤ |D| * max 1 κ₀⁻¹ ^ 4 := by
  have ha0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 (hκ₀.trans_le hκ)
  have hL1 : 1 ≤ max 1 κ₀⁻¹ := le_max_left _ _
  have haL : (Real.sqrt κ)⁻¹ ≤ max 1 κ₀⁻¹ := by
    refine (inv_anti₀ (Real.sqrt_pos.2 hκ₀) (Real.sqrt_le_sqrt hκ)).trans ?_
    rcases le_total 1 κ₀ with h1 | h1
    · exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h1)).trans hL1
    · refine (inv_anti₀ hκ₀ ?_).trans (le_max_right _ _)
      exact (Real.le_sqrt hκ₀.le hκ₀.le).2 (by nlinarith)
  have hiter (j : ℕ) : iteratedDeriv j (fun y => u (y / Real.sqrt κ)) =
      fun y => (Real.sqrt κ)⁻¹ ^ j * iteratedDeriv j u ((Real.sqrt κ)⁻¹ * y) := by
    simp only [div_eq_inv_mul]
    exact TauCeti.iteratedDeriv_comp_mul_left _ _ _
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j h1 hj x => ?_⟩
  · rw [abs_div, abs_of_pos ha0, div_eq_mul_inv]
    exact mul_le_mul hh haL (inv_nonneg.2 ha0.le) ((abs_nonneg h).trans hh)
  · simp only [div_eq_inv_mul]
    exact hconc.comp_linearMap ((Real.sqrt κ)⁻¹ • LinearMap.id (R := ℝ) (M := ℝ))
  · rw [zero_div]
    exact (neg_le_neg ((le_abs_self D).trans
      (le_mul_of_one_le_right (abs_nonneg D) (one_le_pow₀ hL1)))).trans huD
  · rw [hiter]
    exact ((hud j hj).comp (differentiable_id.const_mul (Real.sqrt κ)⁻¹)).const_mul _
  · have e : |iteratedDeriv j (fun y => u (y / Real.sqrt κ)) x| =
        (Real.sqrt κ)⁻¹ ^ j * |iteratedDeriv j u ((Real.sqrt κ)⁻¹ * x)| := by
      rw [congrFun (hiter j) x, abs_mul, abs_pow, abs_of_pos (inv_pos.2 ha0)]
    rw [e, mul_comm |D|]
    exact mul_le_mul ((pow_le_pow_left₀ (inv_nonneg.2 ha0.le) haL j).trans
      (pow_le_pow_right₀ hL1 hj)) ((huDk j h1 hj _).trans (le_abs_self D)) (abs_nonneg _)
        (pow_nonneg (zero_le_one.trans hL1) 4)

/-- Rescaling the spins by `√κ` produces a model with confinement one, and divides the parameters
`r, r̄` of (3.69) by `κ`. -/
private theorem shcherbinaTirozzi_rsParameters_div_confinement {N M : ℕ} {κ h α : ℝ} (hκ : 0 < κ)
    {u : ℝ → ℝ} {ρ q r rBar ρ' q' : ℝ}
    (hρ : ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M])
    (hq : q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
      ∂law[N + 1, M])
    (hr : r = shcherbinaTirozziR u α q (Real.sqrt (ρ - q)))
    (hrBar : rBar = shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)))
    (hρ' : ρ' = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2
      ∂gibbs[1, h / Real.sqrt κ, fun _ y => u (y / Real.sqrt κ), d] ∂law[N + 1, M])
    (hq' : q' = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i
      ∂gibbs[1, h / Real.sqrt κ, fun _ y => u (y / Real.sqrt κ), d]) ^ 2 ∂law[N + 1, M]) :
    r / κ = shcherbinaTirozziR (fun y => u (y / Real.sqrt κ)) α q' (Real.sqrt (ρ' - q')) ∧
      rBar / κ =
        shcherbinaTirozziRBar (fun y => u (y / Real.sqrt κ)) α q' (Real.sqrt (ρ' - q')) := by
  have ha0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hoverlap := shcherbinaTirozzi_overlaps_confinement_one (N := N + 1) (M := M) (κ := κ)
    (h := h) (u := fun _ => u) hκ law[N + 1, M]
  simp only [Nat.cast_add_one] at hoverlap
  obtain ⟨hρ1, hq1⟩ := hoverlap
  rw [← hρ, ← hρ'] at hρ1
  rw [← hq, ← hq'] at hq1
  have h1 := shcherbinaTirozziR_comp_inv_mul u α q (Real.sqrt (ρ - q)) ha0.ne'
  have h2 := shcherbinaTirozziRBar_comp_inv_mul u α q (Real.sqrt (ρ - q)) ha0.ne'
  rw [inv_pow, Real.sq_sqrt hκ.le] at h1 h2
  have hc : Real.sqrt (ρ' - q') = Real.sqrt κ * Real.sqrt (ρ - q) := by
    rw [hρ1, hq1, ← mul_sub, Real.sqrt_mul hκ.le]
  rw [hc, hq1, hr, hrBar]
  simp only [div_eq_inv_mul]
  exact ⟨h1.symm, h2.symm⟩

/-- **Talagrand, Theorem 3.2.14, Eq. (3.118).** Along the cavity path at the replica-symmetric
parameters, the product of the last spins of two replicas (equal or distinct) changes by at
most `K/(N+1)` between `t = 0` and `t = 1`, where `K` depends only on the replica index set and
on `κ₀, h₀, D`. -/
theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M] →
      r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d])
            ∂cavLaw[N, M, r.toNNReal]) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 0, u, d])
            ∂cavLaw[N, M, r.toNNReal]| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hone⟩ := exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_le R
    1 1 (h₀ * max 1 κ₀⁻¹) (|D| * max 1 κ₀⁻¹ ^ 4) one_pos
  refine ⟨K / κ₀, div_nonneg hK hκ₀.le, ?_⟩
  intro N M κ h u b ρ q r rBar hκ hh hM hconc hu0 huD hud huDk hρ hq hr hrBar
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨hh', hconc', huD', hud', huDk'⟩ := potential_div_sqrt_bounds hκ₀ hκ hh hconc huD hud huDk
  obtain ⟨hr', hrBar'⟩ :=
    shcherbinaTirozzi_rsParameters_div_confinement hκpos hρ hq hr hrBar rfl rfl
  have hinc := hone N M 1 (h / Real.sqrt κ) (fun y => u (y / Real.sqrt κ)) b le_rfl le_rfl hh'
    hM hconc' (fun _ => hu0 _) huD' hud' huDk' rfl rfl hr' hrBar'
  have hnn : (r / κ).toNNReal = r.toNNReal / ⟨κ, hκpos.le⟩ := by
    rw [Real.toNNReal_div' hκpos.le]
    congr 1
    exact Real.toNNReal_of_nonneg hκpos.le
  rw [hnn] at hinc
  have hscale (t : ℝ) :=
    integral_integral_pi_shcherbinaTirozziCavityGibbs_confinement_one (N := N) (M := M) (h := h)
      (rBar := rBar) (t := t) hκpos r.toNNReal (u := fun _ => u) law[N + 1, M]
      (fun σ : R → ℝ^(N + 1) => σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)) (fun σ => by
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hκpos.le])
  -- from the rescaled increment to the original one
  have hfinal {A B A' B' : ℝ} (hA : A' = κ * A) (hB : B' = κ * B)
      (h : |A' - B'| ≤ K / ((N : ℝ) + 1)) : |A - B| ≤ K / κ₀ / ((N : ℝ) + 1) := by
    simp only [hA, hB, ← mul_sub, abs_mul, abs_of_pos hκpos] at h
    rw [div_right_comm, le_div_iff₀ hκ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hκ (abs_nonneg _)).trans h
  exact hfinal (hscale 1) (hscale 0) hinc

/-- **The replica-symmetric equations with accuracy `K/(N+1)`** (the consequence of Talagrand,
Theorem 3.2.14): the quenched overlaps satisfy Eqs. (3.69), (3.76), (3.77) up to `K/(N+1)`. -/
theorem exists_shcherbinaTirozzi_rsEquations_accuracy_div (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M] →
      r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      0 < 2 * κ + r - rBar ∧
        |ρ - ((2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2)| ≤ K / ((N : ℝ) + 1) ∧
        |q - (r + h ^ 2) / (2 * κ + r - rBar) ^ 2| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, h⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div (Fin 2) κ₀ h₀ D hκ₀
  refine ⟨K, hK, ?_⟩
  intro N M κ h' u ρ q r rBar hκ hh hM hconc hu0 huD hud huDk hρ hq hr hrBar
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  exact abs_sub_rsEquations_le_of_cavity_increment_le (hκ₀.trans_le hκ) hM hconc hu0 hu1 hu2 hD1 hD2
    (by positivity) hρ hq hr hrBar fun _ _ _ i j =>
      h N M κ h' u ![i, j] hκ hh hM hconc hu0 huD hud huDk hρ hq hr hrBar

end SpinGlasses
