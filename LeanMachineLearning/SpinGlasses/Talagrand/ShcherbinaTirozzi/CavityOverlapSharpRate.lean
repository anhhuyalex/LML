/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.NestedSqAdd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGronwall
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityLastSpinMoments
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinAssembly
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapRate
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Sharp overlap stability along the Shcherbina--Tirozzi cavity path

At the physical replica-symmetric parameters, both cavity overlap means are within
`K / (N + 1)` of their values at time one (Talagrand, Lemma 3.2.11, Eq. (3.112)).
The fourth moment of an overlap gives a second-moment bound for its product with two
last spins. The cavity derivative estimate then gives the sharp rate by the mean value
theorem. The first rate covers small systems, and the zero-row path is constant.

## Main declarations

* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le`: the fourth
  moment of an overlap about its mean at time one is of order `1/(N+1)²`.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le`: the second
  moment of a product of last spins times a centered overlap is of order `1/(N+1)`.
* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le`: the
  derivative of the average of such a product along the cavity path is of order `1/(N+1)`.
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_rsParameters`:
  Lemma 3.2.11, Eq. (3.112).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace SpinGlasses.DisorderNotation
  SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-- The fourth moment of the overlap about its mean at cavity time one is of order
the squared inverse system size, uniformly along the auxiliary cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j : J) (c : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c →
      |c| ≤ C →
      (∀ w : AuxDis[N, M], MemLp
        (fun σ : J → ℝ^(N + 1) × ℝ => ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
      Integrable (fun w => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨B, hB, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le κ₀ h₀ D R R_diff hκ₀
  obtain ⟨L, hL, htransport⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_pow_four_le (R_rep := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  let U := L * ((B * 2) ^ 2 + 1)
  refine ⟨U, by dsimp only [U]; positivity, ?_⟩
  intro N M κ h t v q ρ rBar r u i j c hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD hmean hc
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  let F (σ : J → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c
  let n : ℝ := (N : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hinv : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hFLp (w : AuxDis[N, M]) : MemLp F 4 (Measure.pi fun _ : J => G w) := by
    have hp : AEStronglyMeasurable (fun p : ℝ^(N + 1) × ℝ => p.1) (G w) :=
      measurable_fst.aestronglyMeasurable
    have h := memLp_bilin_sub_pi_of_integrable_exp_sq_norm (G w) (n⁻¹ • innerSL ℝ)
      hp (show 0 < κ⁻¹ + 1 by positivity) (hstate.2.1 w) hp hp
      (fun _ => le_rfl) (fun _ => le_rfl) c i j 4
    simpa only [F, n, Nat.cast_ofNat, smul_apply, smul_eq_mul, innerSL_apply_apply ℝ] using h
  have hm := (hmom i j N (M + 1) 2 κ h t rBar r u hκ hh ht hrr hrR hdiff hM hN
    hu hu0 huD hu1 hu2 hD hD₂ (fun _ _ => rfl) hmean).2
  obtain ⟨hFi, hFb⟩ := htransport N M κ h t v q ρ rBar r u i j c hκ hh ht.1 ht.2 hv
    hq0 hqρ hρQ hrr hrR hdiff (Nat.le_succ M |>.trans hM) hu hu0 hu1 hu2 hD hD₂ huD hc
  have hFour :
      ∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r] ≤ U / n ^ 2 := by
    refine hFb.trans ?_
    calc
      _ ≤ L * ((B * 2 / n) ^ 2 + n⁻¹ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hm ?_) hL.le
        exact pow_le_pow_of_le_one (by positivity) hinv (by decide)
      _ = _ := by
        dsimp only [U]
        rw [div_pow, inv_pow]
        simp only [div_eq_mul_inv]
        ring
  exact ⟨hFLp, hFi, hFour⟩

/-- The truncated overlap about the full overlap mean at cavity time one has the same
fourth-moment rate as the full overlap along the auxiliary cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sub_one_pow_four_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j : J) (c : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c →
      |c| ≤ C →
      (∀ w : AuxDis[N, M], MemLp
        (fun σ : J → ℝ^(N + 1) × ℝ => cavOverlap[N, t, (σ i).1, (σ j).1] - c) 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
      Integrable (fun w => ∫ σ, (cavOverlap[N, t, (σ i).1, (σ j).1] - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (cavOverlap[N, t, (σ i).1, (σ j).1] - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨U, hU, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  obtain ⟨B, hB, hlast⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_pow_four_le (Fin 2) κ₀ h₀ D R hκ₀
  refine ⟨8 * (U + B), by positivity, fun N M κ h t v q ρ rBar r u i j c hκ hh ht hv hq0 hqρ hρQ hrr
    hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD hmean hc => ?_⟩
  let Z (σ : J → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c
  let Y (σ : J → ℝ^(N + 1) × ℝ) := (σ i).1 (Fin.last N) * (σ j).1 (Fin.last N)
  let a := (t - 1) * ((N : ℝ) + 1)⁻¹
  obtain ⟨hULp, hUi, hUb⟩ := hmoment N M κ h t v q ρ rBar r u i j c hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD hmean hc
  obtain ⟨hYLp, hYi, hYb⟩ := hlast N M κ h t v q ρ rBar r u D ![i, j] hκ hh ht hv hrr hrR
    (Nat.le_succ M |>.trans hM) hu hu0 hu1 hu2 hD hD₂
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hYLp hYi hYb
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have hF (σ : J → ℝ^(N + 1) × ℝ) : cavOverlap[N, t, (σ i).1, (σ j).1] - c = Z σ + a * Y σ := by
    dsimp only [Z, a, Y]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc (n := N)]
    simp_rw [mul_comm ((σ j).1 _) ((σ i).1 _)]
    ring
  have hELp := fun w => (hYLp w).const_mul a
  have h4 (x : ℝ) : ‖x‖ ^ 4 = x ^ 4 := (show Even 4 by decide).pow_abs x
  have hs := integral_integral_norm_add_pow_le (P := auxLaw[N, M, r]) (p := 4)
    (μ := fun w => Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
    (X := fun _ => Z) (Y := fun _ σ => a * Y σ)
    (hstate.2.2 (fun σ => ‖Z σ + a * Y σ‖ ^ 4) (by fun_prop)).aestronglyMeasurable
    (fun w => (hULp w).aestronglyMeasurable) (fun w => (hELp w).aestronglyMeasurable)
    (fun w => (hULp w).integrable_norm_pow (p := 4) (by decide))
    (fun w => (hELp w).integrable_norm_pow (p := 4) (by decide)) (by simpa only [h4] using hUi)
    (by simpa only [h4, Y, mul_pow, integral_const_mul] using hYi.const_mul (a ^ 4))
  simp only [h4, mul_pow, integral_const_mul] at hs
  have ha : a ^ 4 ≤ (((N : ℝ) + 1) ^ 2)⁻¹ := by
    have ht1 : (t - 1) ^ 4 ≤ 1 :=
      (h4 _).symm.trans_le (pow_le_one₀ (norm_nonneg _) (abs_le.2 ⟨by linarith [ht.1],
        by linarith [ht.2]⟩))
    rw [mul_pow, ← inv_pow]
    exact (mul_le_of_le_one_left (by positivity) ht1).trans
      (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg N))) (by decide))
  simp only [hF]
  refine ⟨fun w => (hULp w).add (hELp w), hs.1, hs.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add hUb (mul_le_mul ha hYb (integral_nonneg fun _ =>
    integral_nonneg fun _ => by positivity) (by positivity))) (by positivity)).trans_eq ?_
  ring

/-- The unmarked product of two truncated deviations and an observable is controlled
by the observable's second moment times the inverse system size. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_abs_mul_truncated_overlap_mul_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j k l : J) (c₁ c₂ : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c₁ →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ k, σ l⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c₂ →
      |c₁| ≤ C → |c₂| ≤ C →
      ∀ {F : (J → ℝ^(N + 1) × ℝ) → ℝ}, Measurable F →
      (∀ w : AuxDis[N, M], MemLp F 2
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) →
      Integrable (fun w => ∫ σ, F σ ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] →
      Integrable (fun w => ∫ σ, |F σ * (cavOverlap[N, t, (σ i).1, (σ j).1] - c₁) *
          (cavOverlap[N, t, (σ k).1, (σ l).1] - c₂)|
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, |F σ * (cavOverlap[N, t, (σ i).1, (σ j).1] - c₁) *
          (cavOverlap[N, t, (σ k).1, (σ l).1] - c₂)|
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤
        K / ((N : ℝ) + 1) * Real.sqrt (∫ w, ∫ σ, F σ ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r]) := by
  obtain ⟨K, hK, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro N M κ h t v q ρ rBar r u i j k l c₁ c₂ hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD hm₁ hm₂ hc₁ hc₂ F hF hFLp hFi
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  let U (a b : J) (c : ℝ) (σ : J → ℝ^(N + 1) × ℝ) := cavOverlap[N, t, (σ a).1, (σ b).1] - c
  have hargs := fun a b c => hmoment N M κ h t v q ρ rBar r u a b c hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD
  obtain ⟨hULp, hUi, hUb⟩ := hargs i j c₁ hm₁ hc₁
  obtain ⟨hVLp, hVi, hVb⟩ := hargs k l c₂ hm₂ hc₂
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have hUm (a b : J) (c : ℝ) : Measurable (U a b c) := by
    dsimp only [U]
    fun_prop
  let τ (w : AuxDis[N, M]) := Measure.pi fun _ : J => G w
  have hFm : Measurable (fun σ => |F σ * U i j c₁ σ * U k l c₂ σ|) :=
    continuous_abs.measurable.comp ((hF.mul (hUm i j c₁)).mul (hUm k l c₂))
  have hprod := integral_integral_abs_mul_mul_le_of_memLp (μ := τ)
    (F := fun _ => F) (U := fun _ => U i j c₁) (V := fun _ => U k l c₂)
    hFLp hULp hVLp
    (hstate.2.2 _ (((hUm i j c₁).mul (hUm k l c₂)).pow_const 2)).aestronglyMeasurable
    (hstate.2.2 _ hFm).aestronglyMeasurable hFi hUi hVi
  let n : ℝ := (N : ℝ) + 1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hb : 0 ≤ K / n ^ 2 := by positivity
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul (Real.sqrt_le_sqrt hUb) (Real.sqrt_le_sqrt hVb) (by positivity) (by positivity)))
    (by positivity)).trans_eq ?_
  rw [Real.mul_self_sqrt hb, Real.sqrt_div hK.le, Real.sqrt_sq hn.le, mul_comm]

/-- The square of a family of last spins times a centered overlap, both read on replicas chosen by
the injection `e`, times two more last spins, has mean of order `1/(N+1)` along the auxiliary path
if the overlap is centered at its mean at time one on the cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (J I L : Type*) [Fintype J] [Fintype I] [Fintype L] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {e : L → J} (a : I → L) (i j : L) (o₁ o₂ : J), Function.Injective e →
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      ∀ m : ℝ, |m| ≤ C →
      (∫ d, ∫ σ : L → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : L => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = m →
      Integrable (fun w => ∫ σ : J → ℝ^(N + 1) × ℝ,
          ((∏ z, (σ (e (a z))).1 (Fin.last N)) *
              (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
            ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ : J → ℝ^(N + 1) × ℝ,
          ((∏ z, (σ (e (a z))).1 (Fin.last N)) *
              (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
            ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₄, hK₄, hprod⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_mul_prod_last_sq_le (I ⊕ Fin 2) κ₀ h₀ D R hκ₀
  obtain ⟨K₂, hK₂, hover⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  refine ⟨K₄ * √K₂, by positivity, ?_⟩
  intro N M κ h t v q ρ rBar r u e a i j o₁ o₂ he hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hconc hu0 hu1 hu2 hD hD₂ huD m hm hmean
  have hκpos := hκ₀.trans_le hκ
  have hmean : (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ (e i), σ (e j)⟫
      ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
      ∂cavLaw[N, M + 1, r]) = m := by
    refine (integral_congr_ae (ae_of_all _ fun d => ?_)).trans hmean
    have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := d.1) hκpos hrr le_rfl
      (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
    exact integral_pi_comp_injective _ he
      (fun σ : L → ℝ^(N + 1) => ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫) (by fun_prop)
  obtain ⟨hXLp, hXi, hXb⟩ := hover N M κ h t v q ρ rBar r u (e i) (e j) m hκ hh ht hv hq0 hqρ hρQ
    hrr hrR hdiff hM hN hconc hu0 hu1 hu2 hD hD₂ huD hmean hm
  have h := hprod N M κ h t v q ρ rBar r u D (Sum.elim (e ∘ a) ![o₁, o₂])
    (F := fun σ => ((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) hκ hh ht hv hrr hrR
    (Nat.le_succ M |>.trans hM) hconc hu0 hu1 hu2 hD hD₂ (by fun_prop) hXLp hXi
  have hF (σ : J → ℝ^(N + 1) × ℝ) : (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
      ∏ z, (σ (Sum.elim (e ∘ a) ![o₁, o₂] z)).1 (Fin.last N) =
        (∏ z, (σ (e (a z))).1 (Fin.last N)) *
          (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
          ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N)) := by
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply]
    ring
  simp only [hF] at h
  refine ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXb) hK₄.le).trans_eq ?_)⟩
  rw [Real.sqrt_div hK₂.le, Real.sqrt_sq (by positivity), mul_div_assoc]

/-- **The derivative along the path.** At the replica-symmetric parameters, the average of a
product of last spins times a centered overlap has a derivative of order `1/(N+1)` in `t`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le
    (R I : Type) [Fintype R] [Fintype I] (κ₀ h₀ D Q B_r B_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ r rBar : ℝ) (u : ℝ → ℝ) (a : I → R) (i j : R)
      [Decidable (i = j)],
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Ioo (0 : ℝ) 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q → M + 1 ≤ 10 * (N + 1) →
      8 ≤ N + 1 → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ k < 4, Differentiable ℝ (iteratedDeriv k u)) →
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k u x| ≤ D) →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      (r.toNNReal : ℝ) = r → rBar ≤ r.toNNReal → (r.toNNReal : ℝ) ≤ B_r →
      (r.toNNReal : ℝ) - rBar ≤ B_diff →
      (∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
        ∂(cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d]) ∂cavLaw[N, M + 1, r.toNNReal]) = ρ →
      (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r.toNNReal]) = q →
      ∃ d', HasDerivAt (fun s => ∫ d, ∫ σ : R → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) *
            (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q)
          ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, s, u, d])
          ∂cavLaw[N, M + 1, r.toNNReal]) d' t ∧ |d'| ≤ K / ((N : ℝ) + 1) := by
  let _ : LinearOrder R := LinearOrder.lift' _ (Fintype.equivFin R).injective
  obtain ⟨K_d, hK_d, hderiv⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := R)
      κ₀ h₀ D Q B_r B_diff hκ₀
  obtain ⟨K₁, hK₁, haux₁⟩ := exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (Option R) I R κ₀ h₀ D Q B_r B_diff Q hκ₀
  obtain ⟨K₂, hK₂, haux₂⟩ := exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (Option (Option R)) I R κ₀ h₀ D Q B_r B_diff Q hκ₀
  obtain ⟨E, hE, hErr⟩ := exists_shcherbinaTirozziCavity_error_le κ₀ h₀ D B_r B_diff hκ₀
  refine ⟨K_d * Real.sqrt (max K₁ K₂) * E, by positivity, fun N M κ h t q ρ r rBar u a i j _ hκ hh
    ht hq0 hqρ hρQ hM hN hconc hu0 huD hud huDk hr hrBar hcoe hrr hrR hdiff hρ hq => ?_⟩
  obtain ⟨⟨hu1, hu2, hu3, hu4⟩, hD1, hD2, hD3, hD4⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have ht' := Ioo_subset_Icc_self ht
  have hm : |if i = j then ρ else q| ≤ Q := abs_ite_le_of_nonneg hq0 hqρ hρQ
  have hmean := integral_shcherbinaTirozziCavity_overlap_eq_ite (N := N) (M := M + 1) (h := h)
    hκpos hrr le_rfl hu1.continuous.measurable hu0 i j
  rw [hρ, hq] at hmean
  have hA (K' : ℝ) (hK' : K' ≤ max K₁ K₂) : K' / ((N : ℝ) + 1) ≤
      Real.sqrt (max K₁ K₂ / ((N : ℝ) + 1)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    gcongr
  subst hr hrBar
  obtain ⟨d, hd, hdb⟩ := hderiv N M κ h t q ρ _ _ u
    (f := fun σ => (∏ z, σ (a z) (Fin.last N)) *
      (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q))
    hκ hh ht.1 ht.2 hq0 hqρ hρQ
    ((Nat.le_succ M).trans hM) hconc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD (by fun_prop)
    (fun σ => abs_mul_le_mul_prod_one_add_norm_pow (abs_prod_apply_le_prod_one_add_norm_pow σ a)
      (abs_scaled_inner_sub_le_prod_one_add_norm (X := id) (fun _ => le_rfl) _ _ i j σ))
    (Real.sqrt_nonneg (max K₁ K₂ / ((N : ℝ) + 1))) rfl rfl (hcoe.symm.trans_le hrR)
    (by rwa [hcoe] at hdiff) (fun o v hv => by
      have h' := haux₁ N M κ h t v q ρ _ _ u a i j o o (Option.some_injective R) hκ hh ht'
        (Ioo_subset_Icc_self hv) hq0 hqρ hρQ hrr hrR hdiff hM hN hconc hu0 hu1 hu2 hD1 hD2 huD _
        hm hmean
      simp only [← pow_two] at h'
      exact ⟨h'.1, h'.2.trans (hA K₁ (le_max_left _ _))⟩)
    (fun b c v hv => by
      have h' := haux₂ N M κ h t v q ρ _ _ u a i j b c
        ((Option.some_injective _).comp (Option.some_injective R)) hκ hh ht'
        (Ioo_subset_Icc_self hv) hq0 hqρ hρQ hrr hrR hdiff hM hN hconc hu0 hu1 hu2 hD1 hD2 huD _
        hm hmean
      exact ⟨h'.1, h'.2.trans (hA K₂ (le_max_right _ _))⟩)
  refine ⟨d, hd, hdb.trans ((mul_le_mul_of_nonneg_left (hErr N (M + 1) κ h t q ρ _ _ u hκ hh ht'
    hrr hrR hdiff hM (by omega) hconc hu0 (neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD)
    hu1 hu2 hD1 hD2 hρ hq) (by positivity)).trans_eq ?_)⟩
  rw [Real.sqrt_div (by positivity), mul_div_assoc' K_d, div_mul_div_comm,
    Real.mul_self_sqrt hn.le]

/-- **Eq. (3.112) for `M + 1` constraints and at least eight spins:** the mean value theorem with
the derivative bound of order `1/(N+1)`. -/
private theorem exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_eight_le
    (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ k < 4, Differentiable ℝ (iteratedDeriv k u)) →
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M + 1] →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / (N + 1)) q (Real.sqrt (ρ - q)) →
      |(∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, t, u, d]
          ∂cavLaw[N, M + 1, r.toNNReal]) - ρ| ≤ K / ((N : ℝ) + 1) ∧
      |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, t, u, d])
        ∂cavLaw[N, M + 1, r.toNNReal]) - q| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K, hK, hder⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le (Fin 2) (Fin 0)
      κ₀ h₀ D Q (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  refine ⟨K, hK, fun N M κ h t u ρ q r rBar hκ hh ht hM hN hconc hu0 huD hu hD hρ hq hr hrBar =>
    ?_⟩
  obtain ⟨⟨hu1, hu2, -⟩, hD₁, hD₂, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hu hD
  obtain ⟨⟨hq0, hqρ, hρQ⟩, ⟨hcoe, hrr, hrR, hdiff⟩, hρ1, hq1⟩ :=
    hphys N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1 hu2 hD₁ hD₂ hρ hq hr hrBar
  have hκpos := hκ₀.trans_le hκ
  have hum := hu1.continuous.measurable
  have key (i j : Fin 2) := by
    have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
      (continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (h := h)
        hκpos r.toNNReal hrr hu0 hu1 hD₁ (f := fun σ : Fin 2 → ℝ^(N + 1) =>
          ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q) (by fun_prop)
        (abs_scaled_inner_sub_le_prod_one_add_norm (X := id) (fun _ => le_rfl) _ _ i j))
      (fun s hs => by
        obtain ⟨d, hd, hb⟩ := hder N M κ h s q ρ r rBar u Fin.elim0 i j hκ hh hs hq0 hqρ hρQ hM
          hN hconc hu0 huD hu hD hr hrBar hcoe hrr hrR hdiff hρ1 hq1
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hd
        exact ⟨d, hd, hb⟩)
      (x := 1) (y := t) ⟨zero_le_one, le_rfl⟩ ht
    have hc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :=
      (integral_shcherbinaTirozziCavity_overlap_sub (N := N) (M := M + 1) (h := h) hκpos
        r.toNNReal hrr hs hu0 hu1 hD₁ i j c).trans (congrArg (· - c)
          (integral_shcherbinaTirozziCavity_overlap_eq_ite hκpos hrr hs.2 hum hu0 i j))
    have hc1 := (hc ⟨zero_le_one, le_rfl⟩ (if i = j then ρ else q)).trans
      (sub_eq_zero.2 (by rw [hρ1, hq1]))
    rw [hc ht, hc1, sub_zero] at hmv
    exact hmv.trans (mul_le_of_le_one_right (by positivity)
      (abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩))
  exact ⟨by simpa only [ite_true, Real.norm_eq_abs] using key 0 0,
    by simpa only [show (0 : Fin 2) ≠ 1 by decide, ite_false, Real.norm_eq_abs] using key 0 1⟩

/-- **Talagrand, Lemma 3.2.11 (Eq. (3.112)).** At the physical replica-symmetric parameters,
both overlap means move by at most `K / (N + 1)` along the cavity path with `N + 1` spins.
The constant depends only on the lower confinement bound and the field and potential bounds. -/
theorem exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_rsParameters
    (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ k < 4, Differentiable ℝ (iteratedDeriv k u)) →
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k u x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M] →
      r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      |(∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, t, u, d]
          ∂cavLaw[N, M, r.toNNReal]) - ρ| ≤ K / ((N : ℝ) + 1) ∧
      |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r.toNNReal, rBar, t, u, d])
        ∂cavLaw[N, M, r.toNNReal]) - q| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₀, hK₀, hweak⟩ :=
    exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_of_rsParameters κ₀ h₀ D 10 hκ₀
  obtain ⟨K₁, hK₁, hlarge⟩ :=
    exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_eight_le κ₀ h₀ D hκ₀
  refine ⟨3 * K₀ + K₁, by positivity, fun N M κ h t u ρ q r rBar hκ hh ht hM hconc hu0 huD hu hD hρ
    hq hr hrBar => ?_⟩
  obtain ⟨⟨hu1, hu2, -⟩, hD₁, hD₂, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hu hD
  have hn0 : 0 < (N : ℝ) + 1 := by positivity
  have hρ1 := (integral_apply_shcherbinaTirozziCavity_one κ h r.toNNReal rBar (fun _ => u)
    (gaussianReal 0 r.toNNReal) law[N + 1, M] fun ν => ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂ν).trans
      hρ.symm
  have hq1 := (integral_integral_pi_overlap_shcherbinaTirozziCavity_one (hκ₀.trans_le hκ)
    (fun _ => hu1.continuous.measurable) (fun _ => hu0) (r := r.toNNReal) (rBar := rBar)
    (0 : Fin 2) 1 (gaussianReal 0 r.toNNReal) hρ hq).trans (ite_eq_right (by decide))
  by_cases hN : 8 ≤ N + 1
  swap
  · have hw := hweak N M κ h t (M / (N + 1)) q (Real.sqrt (ρ - q)) u hκ hh ht.1 ht.2
      (by positivity) (by rw [div_le_iff₀ hn0]; exact_mod_cast hM) hM hconc hu0
      (neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD₁ huD) hu1 hu2 hD₁ hD₂ hr hrBar
    rw [hρ1, hq1] at hw
    have hsize : (N : ℝ) + 1 ≤ 9 := by exact_mod_cast (show N + 1 ≤ 9 by omega)
    have hroot : Real.sqrt ((N : ℝ) + 1) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hbound : K₀ / Real.sqrt ((N : ℝ) + 1) ≤ (3 * K₀ + K₁) / ((N : ℝ) + 1) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hn0) hn0]
      have h1 := mul_le_mul_of_nonneg_left hroot (mul_nonneg hK₀.le (Real.sqrt_nonneg (N + 1)))
      rw [mul_assoc, Real.mul_self_sqrt hn0.le] at h1
      linarith only [h1, mul_nonneg hK₁.le (Real.sqrt_nonneg ((N : ℝ) + 1))]
    exact ⟨hw.1.trans hbound, hw.2.trans hbound⟩
  cases M with
  | zero =>
    have hav (F : Measure (ℝ^(N + 1)) → ℝ) :=
      (congrArg abs (integral_apply_shcherbinaTirozziCavity_sub_eq_zero_of_no_constraint κ h u
        (r := r.toNNReal) (rBar := rBar) (by simp [hr, shcherbinaTirozziR])
        (by simp [hrBar, shcherbinaTirozziRBar]) t 1 F)).trans_le
        (abs_zero.trans_le (by positivity : 0 ≤ (3 * K₀ + K₁) / ((N : ℝ) + 1)))
    have h1 := hav fun ν => ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂ν
    have h2 := hav fun ν => ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
      ∂(Measure.pi fun _ : Fin 2 => ν)
    rw [hρ1] at h1
    rw [hq1] at h2
    exact ⟨h1, h2⟩
  | succ M =>
    have hw := hlarge N M κ h t u (r := r) (rBar := rBar) hκ hh ht hM hN hconc hu0 huD hu hD hρ hq
      (by rwa [← Nat.cast_add_one]) (by rwa [← Nat.cast_add_one])
    have hbound := div_le_div_of_nonneg_right (le_add_of_nonneg_left (a := K₁)
      (by positivity : 0 ≤ 3 * K₀)) hn0.le
    exact ⟨hw.1.trans hbound, hw.2.trans hbound⟩

end SpinGlasses
