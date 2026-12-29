/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RidgeEnergyIntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintFieldIntegrationByParts
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.GradientBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDrift
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Replica-symmetric equations with one potential for each constraint

Integration by parts in the configuration and in the disorder shows that the mean overlaps
`ρ = 𝔼⟨R₁₁⟩` and `q = 𝔼⟨R₁₂⟩` satisfy the replica-symmetric equations up to an error `K / √N`,
uniformly in the potentials `u k` of the constraints. The equations are not assumed to have a
solution, and no exchangeability of the constraints is used.

## Main declarations

* `SpinGlasses.integral_externalField_shcherbinaTirozzi_eq`
* `SpinGlasses.exists_abs_rs_equations_shcherbinaTirozzi_le`
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- Integrability of the averages in the integration by parts in one coordinate of the external
field. -/
private theorem integrable_externalField_coord {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hum : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hR : Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d]) law[N, M])
    (i : Fin N) :
    Integrable (fun d : Dis[N, M] => d.2 i * ∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) law[N, M] ∧
      Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d]) law[N, M] ∧
      Integrable (fun d : Dis[N, M] => (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2) law[N, M] := by
  have hE := (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hum).neg
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  have hid (d : Dis[N, M]) : MemLp (fun σ : ℝ^N => σ) 2 gibbs[κ, h, u, d] :=
    memLp_id_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  have hc (d : Dis[N, M]) : MemLp (fun σ : ℝ^N => σ i) 2 gibbs[κ, h, u, d] :=
    (hid d).mono (by fun_prop) (ae_of_all _ fun σ => PiLp.norm_apply_le σ i)
  have m₁ : Measurable fun d : Dis[N, M] => ∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d] :=
    measurable_integral_tilted hE (by fun_prop)
  have m₂ : Measurable fun d : Dis[N, M] => ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d] :=
    measurable_integral_tilted hE (by fun_prop)
  have b₂ (d : Dis[N, M]) : ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d] ≤
      ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] :=
    integral_mono (hc d).integrable_sq (hid d).integrable_norm_pow' fun σ => by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le σ i) 2
  have b₁ (d : Dis[N, M]) : (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2 ≤
      ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d] := by
    have h1 := variance_nonneg (fun σ : ℝ^N => σ i) gibbs[κ, h, u, d]
    rw [variance_eq_sub (hc d)] at h1
    exact sub_nonneg.1 h1
  have n₂ (d : Dis[N, M]) : 0 ≤ ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d] :=
    integral_nonneg fun _ => sq_nonneg _
  have i₂ : Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d]) law[N, M] :=
    hR.mono' m₂.aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (n₂ d)]
      exact b₂ d)
  have i₁ : Integrable (fun d : Dis[N, M] => (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2) law[N, M] :=
    i₂.mono' (m₁.pow_const 2).aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact b₁ d)
  have ig : Integrable (fun d : Dis[N, M] => d.2 i ^ 2) law[N, M] :=
    Integrable.comp_snd (f := fun g : Fin N → ℝ => g i ^ 2) (integrable_comp_eval
      (μ := fun _ : Fin N => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x ^ 2)
      (memLp_id_gaussianReal 2).integrable_sq) _
  refine ⟨(ig.add i₁).mono' (((measurable_pi_apply i).comp measurable_snd).mul m₁
    ).aestronglyMeasurable (ae_of_all _ fun d => ?_), i₂, i₁⟩
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  linarith only [two_mul_le_add_sq |d.2 i| |∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]|, sq_abs (d.2 i),
    sq_abs (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]),
    mul_nonneg (abs_nonneg (d.2 i)) (abs_nonneg (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]))]

/-- **Gaussian integration by parts in one coordinate of the external field.** -/
private theorem integral_externalField_coord_mul_eq {N M : ℕ} {κ h D : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (hR : Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d]) law[N, M])
    (i : Fin N) :
    Integrable (fun d : Dis[N, M] => d.2 i * ∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) law[N, M] ∧
      Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d]) law[N, M] ∧
      Integrable (fun d : Dis[N, M] => (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2) law[N, M] ∧
      ∫ d : Dis[N, M], d.2 i * ∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d] ∂law[N, M] =
        ∫ d : Dis[N, M], h * (∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d]) -
          h * (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2 ∂law[N, M] := by
  obtain ⟨i₀, i₂, i₁⟩ := integrable_externalField_coord hκ
    (fun k => (hu k).continuous.measurable) hu0 hR i
  refine ⟨i₀, i₂, i₁, ?_⟩
  refine ((isStdGaussianCoord_gaussianReal.pi (μ := fun _ : Fin N => gaussianReal 0 1)
    (j := i)).prod_right (P := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1)) _ _ i₀ ((i₂.const_mul h).sub (i₁.const_mul h)) fun d => ?_
  have hd := hasDerivAt_integral_shcherbinaTirozziGibbs_line (h := h) hκ hu hu0 hD d.1 0
    (Function.update d.2 i 0) (Pi.single i 1) (F := fun σ : ℝ^N => σ i) (by fun_prop) (c := 1)
    (m := 1) (fun σ => by
      rw [one_mul, pow_one, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le σ i).trans (le_add_of_nonneg_left zero_le_one)) (d.2 i)
    (fun σ => h * σ i) (fun σ => by simp [Pi.single_apply])
  have hup (τ : ℝ) : (fun j => Function.update d.2 i 0 j + τ * (Pi.single i 1 : Fin N → ℝ) j) =
      Function.update d.2 i τ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [hup, Pi.zero_apply, mul_zero, add_zero, Function.update_eq_self,
    integral_const_mul] at hd
  refine hd.congr_deriv ?_
  have e1 : ∫ σ : ℝ^N, σ i * (h * σ i) ∂gibbs[κ, h, u, d] =
      h * ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d] := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  rw [e1]
  ring

/-- **Gaussian integration by parts in the external field:** `𝔼⟨g₀ · σ⟩ = h 𝔼⟨‖σ‖² - σ¹ · σ²⟩`. -/
theorem integral_externalField_shcherbinaTirozzi_eq {N M : ℕ} {κ h D : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (hR : Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d]) law[N, M]) :
    Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, ∑ i, d.2 i * σ i ∂gibbs[κ, h, u, d]) law[N, M] ∧
      Integrable (fun d : Dis[N, M] => ‖∫ σ : ℝ^N, σ ∂gibbs[κ, h, u, d]‖ ^ 2) law[N, M] ∧
      ∫ d : Dis[N, M], ∫ σ : ℝ^N, ∑ i, d.2 i * σ i ∂gibbs[κ, h, u, d] ∂law[N, M] =
        h * ((∫ d : Dis[N, M], ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M]) -
          ∫ d : Dis[N, M], ‖∫ σ : ℝ^N, σ ∂gibbs[κ, h, u, d]‖ ^ 2 ∂law[N, M]) := by
  have hum (k : Fin M) := (hu k).continuous.measurable
  have hid (d : Dis[N, M]) : MemLp (fun σ : ℝ^N => σ) 2 gibbs[κ, h, u, d] :=
    memLp_id_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  have hc (d : Dis[N, M]) (i : Fin N) : MemLp (fun σ : ℝ^N => σ i) 2 gibbs[κ, h, u, d] :=
    (hid d).mono (by fun_prop) (ae_of_all _ fun σ => PiLp.norm_apply_le σ i)
  have key (i : Fin N) := integral_externalField_coord_mul_eq hκ hu hu0 hD hR i
  have e₀ (d : Dis[N, M]) : ∫ σ : ℝ^N, ∑ i, d.2 i * σ i ∂gibbs[κ, h, u, d] =
      ∑ i, d.2 i * ∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d] := by
    rw [integral_finsetSum _ fun i _ => ((hc d i).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
  have e₁ (d : Dis[N, M]) : ‖∫ σ : ℝ^N, σ ∂gibbs[κ, h, u, d]‖ ^ 2 =
      ∑ i, (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      ((hid d).integrable one_le_two)).symm
  have e₂ (d : Dis[N, M]) : ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] =
      ∑ i, ∫ σ : ℝ^N, σ i ^ 2 ∂gibbs[κ, h, u, d] := by
    rw [← integral_finsetSum _ fun i _ => (hc d i).integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun σ => EuclideanSpace.real_norm_sq_eq σ)
  simp only [e₀, e₁, e₂]
  refine ⟨integrable_finsetSum _ fun i _ => (key i).1,
    integrable_finsetSum _ fun i _ => (key i).2.2.1, ?_⟩
  simp only [integral_finsetSum _ fun i _ => (key i).1, integral_finsetSum _ fun i _ => (key i).2.1,
    integral_finsetSum _ fun i _ => (key i).2.2.1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (key i).2.2.2.trans ?_
  rw [integral_sub ((key i).2.1.const_mul h) ((key i).2.2.1.const_mul h), integral_const_mul,
    integral_const_mul, mul_sub]

/-- **Integration by parts in the configuration** at fixed disorder, for one replica (`i₀ = 0`) and
for two replicas (`i₀ = 1`). -/
private theorem two_mul_integral_pair_overlap_eq {N M : ℕ} {κ h D : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (d : Dis[N, M]) (i₀ : Fin 2) :
    2 * κ * (if i₀ = 0 then ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] else
        ‖∫ σ : ℝ^N, σ ∂gibbs[κ, h, u, d]‖ ^ 2) =
      (if i₀ = 0 then (N : ℝ) else 0) +
        (∑ k, ∫ σ : Fin 2 → ℝ^N, ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i₀ i) *
            deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ 0 i)
          ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d])) +
        h * ∫ σ : ℝ^N, ∑ i, d.2 i * σ i ∂gibbs[κ, h, u, d] := by
  have hum (k : Fin M) := (hu k).continuous.measurable
  have hprob : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  have hid : MemLp (fun σ : ℝ^N => σ) 2 gibbs[κ, h, u, d] :=
    memLp_id_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  let v (k : Fin M) : ℝ^N := WithLp.toLp 2 fun i => (Real.sqrt N)⁻¹ * d.1 k i
  let a : ℝ^N := WithLp.toLp 2 fun i => h * d.2 i
  have hv (k : Fin M) (x : ℝ^N) : ⟪v k, x⟫ = (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * x i :=
    EuclideanSpace.inner_toLp_const_mul_eq _ _ _
  have ha (x : ℝ^N) : ⟪a, x⟫ = h * ∑ i, d.2 i * x i := EuclideanSpace.inner_toLp_const_mul_eq _ _ _
  have hG : gibbs[κ, h, u, d] = volume.tilted fun x : ℝ^N =>
      (∑ k, u k ⟪v k, x⟫) - κ * ‖x‖ ^ 2 + ⟪a, x⟫ := by
    congr 1
    funext x
    rw [neg_shcherbinaTirozziHamiltonian_eq]
    simp only [hv, a]
  have hvi (w : ℝ^N) : ∫ x, ⟪w, x⟫ ∂gibbs[κ, h, u, d] = ⟪w, ∫ x, x ∂gibbs[κ, h, u, d]⟫ :=
    integral_inner (hid.integrable one_le_two) w
  simp only [← hv, ← integral_const_mul h, ← ha]
  fin_cases i₀
  · have h1 := two_mul_integral_sq_norm_tilted_ridge_eq hκ hu hu0 hD v a hG
    have e (k : Fin M) : ∫ σ : Fin 2 → ℝ^N, ⟪v k, σ 0⟫ * deriv (u k) ⟪v k, σ 0⟫
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) =
        ∫ x, deriv (u k) ⟪v k, x⟫ * ⟪v k, x⟫ ∂gibbs[κ, h, u, d] := by
      rw [(measurePreserving_eval (fun _ : Fin 2 => gibbs[κ, h, u, d]) 0
        ).integral_comp_of_aestronglyMeasurable (g := fun x => ⟪v k, x⟫ * deriv (u k) ⟪v k, x⟫)
          ((by fun_prop : Measurable fun x : ℝ^N => ⟪v k, x⟫).mul
            ((measurable_deriv (u k)).comp (by fun_prop))).aestronglyMeasurable]
      simp only [mul_comm]
    rw [finrank_euclideanSpace_fin] at h1
    simpa only [Fin.zero_eta, ite_true, e] using h1
  · have h1 := two_mul_integral_inner_tilted_ridge_eq hκ hu hu0 hD v a
      (∫ x, x ∂gibbs[κ, h, u, d]) hG
    have e (k : Fin M) : ∫ σ : Fin 2 → ℝ^N, ⟪v k, σ 1⟫ * deriv (u k) ⟪v k, σ 0⟫
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) =
        ⟪v k, ∫ x, x ∂gibbs[κ, h, u, d]⟫ * ∫ x, deriv (u k) ⟪v k, x⟫ ∂gibbs[κ, h, u, d] := by
      rw [← hvi, ← integral_prod_mul]
      exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 => gibbs[κ, h, u, d])
        (show (1 : Fin 2) ≠ 0 by simp)).integral_comp_of_aestronglyMeasurable
          (g := fun p : ℝ^N × ℝ^N => ⟪v k, p.1⟫ * deriv (u k) ⟪v k, p.2⟫)
          ((by fun_prop : Measurable fun p : ℝ^N × ℝ^N => ⟪v k, p.1⟫).mul
            ((measurable_deriv (u k)).comp (by fun_prop))).aestronglyMeasurable
    have e' : ∫ x, ⟪x, ∫ x, x ∂gibbs[κ, h, u, d]⟫ ∂gibbs[κ, h, u, d] =
        ‖∫ x, x ∂gibbs[κ, h, u, d]‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hvi]
      exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    rw [e'] at h1
    simpa only [Fin.mk_one, one_ne_zero, ite_false, zero_add, e, hvi] using h1

/-- **The mean overlaps after integration by parts**, exactly: `2 κ ρ` (for `i₀ = 0`) and `2 κ q`
(for `i₀ = 1`) in terms of the fields of the constraints. -/
theorem two_mul_mean_overlap_shcherbinaTirozzi_eq {N M : ℕ} {κ h D ρ q : ℝ} (hN : 0 < N)
    (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, IsConstraintPotential D (u k))
    (hρ : ρ = selfOverlap[N, M, κ, h, u]) (hq : q = overlap[N, M, κ, h, u])
    {V : Dis[N, M] → ℝ} (hV : Integrable V law[N, M])
    (hVd : ∀ d : Dis[N, M], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (i₀ : Fin 2) :
    2 * κ * (if i₀ = 0 then ρ else q) =
      (if i₀ = 0 then 1 else 0) + h ^ 2 * (ρ - q) +
        (N : ℝ)⁻¹ * ∑ k, ∫ d : Dis[N, M], ∫ σ : Fin 2 → ℝ^N,
          ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i₀ i) *
            deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ 0 i)
          ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∂law[N, M] := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hum (k : Fin M) := (hu k).measurable
  have hu0 (k : Fin M) := (hu k).nonpos
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
  have hR : Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d]) law[N, M] := by
    have h1 := (abs_integral_replicas_overlap_mul_sub_le hκ hum hu0 hV hVd (0 : Fin 1) 0
      (χ := fun _ (_ : Fin 1 → ℝ^N) => 1) measurable_const (C := 1) (fun _ _ => by simp)).1
    refine (h1.const_mul (N : ℝ)).congr (ae_of_all _ fun d => ?_)
    simp only [mul_one, real_inner_self_eq_norm_sq, integral_const_mul]
    rw [mul_inv_cancel_left₀ hN0]
    exact (measurePreserving_eval (fun _ : Fin 1 => gibbs[κ, h, u, d]) 0
      ).integral_comp_of_aestronglyMeasurable (g := fun x : ℝ^N => ‖x‖ ^ 2) (by fun_prop)
  obtain ⟨i₁, i₂, e₁⟩ := integral_externalField_shcherbinaTirozzi_eq (h := h) hκ
    (fun k => (hu k).differentiable) hu0 (fun k => (hu k).abs_deriv_le) hR
  have hρ' : ∫ d : Dis[N, M], ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M] = N * ρ := by
    simp only [hρ, integral_const_mul]
    rw [mul_inv_cancel_left₀ hN0]
  have hq' : ∫ d : Dis[N, M], ‖∫ σ : ℝ^N, σ ∂gibbs[κ, h, u, d]‖ ^ 2 ∂law[N, M] = N * q := by
    simp only [hq, integral_const_mul]
    rw [mul_inv_cancel_left₀ hN0]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    have hid : MemLp (fun σ : ℝ^N => σ) 2 gibbs[κ, h, u, d] :=
      memLp_id_shcherbinaTirozziGibbs hκ hum hu0 d.1 d.2
    exact (integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ) (hid.integrable one_le_two)).symm
  have i₃ (k : Fin M) := integrable_integral_replicas_field_mul hκ hum hu0 hV hVd k i₀
    (χ := fun d (σ : Fin 2 → ℝ^N) => deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ 0 i))
    ((measurable_deriv (u k)).comp (by fun_prop)) fun d σ => (hu k).abs_deriv_le _
  have key := integral_congr_ae (μ := law[N, M]) (ae_of_all _ fun d : Dis[N, M] =>
    two_mul_integral_pair_overlap_eq (h := h) hκ (fun k => (hu k).differentiable) hu0
      (fun k => (hu k).abs_deriv_le) d i₀)
  have hs := integrable_finsetSum Finset.univ fun k _ => i₃ k
  have i₄ : Integrable (fun d : Dis[N, M] => (if i₀ = 0 then (N : ℝ) else 0) +
      ∑ k, ∫ σ : Fin 2 → ℝ^N, ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i₀ i) *
          deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ 0 i)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d])) law[N, M] :=
    (integrable_const _).add hs
  have e₂ : ∫ d : Dis[N, M], (if i₀ = 0 then ∫ σ : ℝ^N, ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] else
      ‖∫ σ : ℝ^N, σ ∂gibbs[κ, h, u, d]‖ ^ 2) ∂law[N, M] = N * if i₀ = 0 then ρ else q := by
    split <;> assumption
  simp only [integral_const_mul, e₂, integral_add i₄ (i₁.const_mul h),
    integral_const_add_of_isProbabilityMeasure _ _ _ hs, integral_finsetSum _ fun k _ => i₃ k, e₁,
    hρ', hq'] at key
  have e₃ : (if i₀ = 0 then (N : ℝ) else 0) = N * if i₀ = 0 then 1 else 0 := by
    split <;> simp only [mul_one, mul_zero]
  rw [e₃] at key
  refine mul_left_cancel₀ hN0 ?_
  rw [mul_add, mul_inv_cancel_left₀ hN0]
  linear_combination key

/-- **Approximate replica-symmetric equations with one potential for each constraint.** Let
`ρ = 𝔼⟨R₁₁⟩` and `q = 𝔼⟨R₁₂⟩`, and for the constraint `k` let `r k = 𝔼 a²` and `r̄ k = 𝔼 b`, where
`a` and `b` are the averages of `u k'` and `u k'' + u k'²` at `√q z + √(ρ - q) ξ` with respect to
the density `exp (u k)`. For `N ≥ N₀` and `M ≤ 10 N`, up to `K / √N`,
`2 κ ρ = 1 + h² (ρ - q) + N⁻¹ ∑ k, (ρ r̄ k - q r k)` and
`2 κ q = h² (ρ - q) + N⁻¹ ∑ k, (q r̄ k + ρ r k - 2 q r k)`. -/
theorem exists_abs_rs_equations_shcherbinaTirozzi_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M, κ, h, u] → q = overlap[N, M, κ, h, u] →
      ∀ r rBar : Fin M → ℝ,
      (∀ k, r k = ∫ z, ((∫ ξ, deriv (u k) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) *
          Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) ^ 2
        ∂(gaussianReal 0 1)) →
      (∀ k, rBar k = ∫ z, (∫ ξ, (deriv (deriv (u k)) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) +
          deriv (u k) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) ^ 2) *
          Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
        ∂(gaussianReal 0 1)) →
      |2 * κ * ρ - (1 + h ^ 2 * (ρ - q) + (N : ℝ)⁻¹ * ∑ k, (ρ * rBar k - q * r k))| ≤
          K / Real.sqrt N ∧
        |2 * κ * q - (h ^ 2 * (ρ - q) +
          (N : ℝ)⁻¹ * ∑ k, (q * rBar k + ρ * r k - 2 * (q * r k)))| ≤ K / Real.sqrt N := by
  obtain ⟨_, _, N₁, _, _, hN₁, h1⟩ := exists_integral_abs_overlap_sub_mean_le κ₀ h₀ D hκ₀
  obtain ⟨K, N₂, hK, hN₂, h2⟩ := exists_abs_integral_field_mul_deriv_sub_le κ₀ h₀ D hκ₀
  refine ⟨10 * K, max N₁ N₂, by positivity, hN₁.trans_le (le_max_left _ _),
    fun N M κ h u hN hκ hh hM hu ρ q hρ hq r rBar hr hrBar => ?_⟩
  obtain ⟨hNa, hNb⟩ : N₁ ≤ N ∧ N₂ ≤ N := by simpa only [max_le_iff] using hN
  have hN0 : 0 < N := hN₁.trans_le hNa
  obtain ⟨-, -, -, V, hVi, -, hVd⟩ := h1 N M κ h u hNa hκ hh hM hu ρ q hρ hq
  have key (i₀ : Fin 2) : |2 * κ * (if i₀ = 0 then ρ else q) - ((if i₀ = 0 then 1 else 0) +
      h ^ 2 * (ρ - q) + (N : ℝ)⁻¹ * ∑ k, ((if i₀ = 0 then ρ else q) * rBar k +
        (if i₀ = 1 then ρ else q) * r k - 2 * (q * r k)))| ≤ 10 * K / Real.sqrt N := by
    have hN0' : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    simp only [two_mul_mean_overlap_shcherbinaTirozzi_eq hN0 (hκ₀.trans_le hκ) hu hρ hq hVi hVd i₀,
      add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hN0']
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ => K / Real.sqrt N) fun k _ => ?_)) (by positivity)).trans ?_
    · cases M with
      | zero => exact k.elim0
      | succ M =>
        exact h2 N M κ h u k hNb hκ hh hM hu ρ q hρ hq (r k) (rBar k) (hr k) (hrBar k) i₀
    · rw [Fin.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [inv_mul_le_iff₀ (by exact_mod_cast hN0), mul_comm]
      exact_mod_cast hM
  have k0 := key 0
  have k1 := key 1
  have e (k : Fin M) : ρ * rBar k + q * r k - 2 * (q * r k) = ρ * rBar k - q * r k := by ring
  simp only [ite_true, zero_ne_one, one_ne_zero, ite_false, zero_add, e] at k0 k1
  exact ⟨k0, k1⟩

end SpinGlasses
