/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.AffineTiltedVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments
import LeanMachineLearning.ForMathlib.Analysis.Convex.IntegralInv
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDrift

/-!
# A lower bound on the Shcherbina--Tirozzi spin variance

At fixed disorder the variance of each spin is bounded below by the reciprocal of the
coordinate curvature bound. Averaging and using site symmetry gives a lower bound on the
physical gap between the self-overlap and the two-replica overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal SpinGlasses.DisorderNotation
  SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-- The directional variance bound for the coordinate of one spin with fixed disorder.
The bounds on the potential and its first two derivatives give the needed integrability.
The estimate requires neither concavity nor any assumption on the law of the disorder. -/
theorem inv_confinement_add_sum_sq_le_variance_shcherbinaTirozziGibbs
    {N M : ℕ} {κ h B D₁ D₂ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (hub : ∀ x, u x ≤ B)
    (h₁ : ∀ x, |deriv u x| ≤ D₁) (h₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) (i : Fin N) :
    (2 * κ + D₂ / (N : ℝ) * ∑ k, g k i ^ 2)⁻¹ ≤
      Var[(fun σ : ℝ^N => σ i);
        volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) g g₀ σ] := by
  let a (k : Fin M) : (ℝ^N) →L[ℝ] ℝ :=
    innerSL ℝ (WithLp.toLp 2 (fun j => (Real.sqrt N)⁻¹ * g k j))
  let b : (ℝ^N) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (fun j => h * g₀ j))
  let v : ℝ^N := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hl : EuclideanSpace.proj i v = 1 := by simp [v]
  have ha (k : Fin M) : a k v = (Real.sqrt N)⁻¹ * g k i := by
    simp [a, v, EuclideanSpace.inner_single_right]
  have he (σ : ℝ^N) : κ * ‖σ‖ ^ 2 - ∑ k, u (a k σ + 0) - b σ =
      shcherbinaTirozziHamiltonian κ h (fun _ => u) g g₀ σ := by
    have hfield (k : Fin M) : a k σ = (Real.sqrt N)⁻¹ * ∑ j, g k j * σ j :=
      EuclideanSpace.inner_toLp_const_mul_eq (Real.sqrt N)⁻¹ (g k) σ
    have hb : b σ = h * ∑ j, g₀ j * σ j := EuclideanSpace.inner_toLp_const_mul_eq h g₀ σ
    simp only [add_zero, hfield, hb, shcherbinaTirozziHamiltonian]
  have hs : ∑ k, (a k v) ^ 2 = (N : ℝ)⁻¹ * ∑ k, g k i ^ 2 := by
    simp only [ha, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Finset.mul_sum]
  have hb := sq_apply_le_variance_tilted_mul_of_affine_potential (μ₀ := volume)
    hκ (fun _ => hu) (fun _ => hu') (fun _ => hub) (fun _ => h₁) (fun _ => h₂) a (fun _ => 0) b
    (EuclideanSpace.proj i) v
  simp only [he, hl, hv, hs, one_pow, mul_one] at hb
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (h₂ 0)
  have hpos : 0 < 2 * κ + D₂ / (N : ℝ) * ∑ k, g k i ^ 2 := by positivity
  rw [← one_div, div_le_iff₀ hpos]
  simp only [div_eq_mul_inv, mul_assoc]
  exact hb

/-- The difference of the physical overlaps is at least the reciprocal of the Gaussian
average of the fixed-disorder curvature bound. -/
theorem inv_confinement_add_load_le_shcherbinaTirozzi_overlap_sub
    {N M : ℕ} {κ h D₁ D₂ : ℝ} (hκ : 0 < κ) (hM : M ≤ 10 * (N + 1))
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0)
    (h₁ : ∀ x, |deriv u x| ≤ D₁) (h₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {ρ q : ℝ}
    (hρ : ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M])
    (hq : q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
      ∂law[N + 1, M]) :
    (2 * κ + D₂ * (M / ((N : ℝ) + 1)))⁻¹ ≤ ρ - q := by
  let i := Fin.last N
  let X (σ : ℝ^(N + 1)) := σ i
  let G (d : Dis[N + 1, M]) := gibbs[κ, h, fun _ => u, d]
  have hum := hu.continuous.measurable
  have hprob (d) : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ (fun _ => hum) (fun _ => hu0) d.1 d.2
  have hcoord : Measurable X := by fun_prop
  have hSpin (d : Dis[N + 1, M]) : MemLp (fun σ : ℝ^(N + 1) => σ) 2 (G d) :=
    memLp_id_shcherbinaTirozziGibbs hκ (fun _ => hum) (fun _ => hu0) d.1 d.2
  have hX2 (d) : MemLp X 2 (G d) :=
    (hSpin d).mono hcoord.aestronglyMeasurable (ae_of_all _ fun σ => PiLp.norm_apply_le σ i)
  have hmeas (f : ℝ^(N + 1) → ℝ) (hf : Measurable f) : Measurable (fun d => ∫ σ, f σ ∂G d) :=
    measurable_integral_tilted (measurable_shcherbinaTirozziHamiltonian κ h fun _ => hum).neg hf
  -- the gap is the mean variance of one spin
  obtain ⟨D, -, hGrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu h₁
  obtain ⟨K, -, hK⟩ := exists_integral_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ |h| D hκ
  have hnorm := (hK (N + 1) M 1 κ h (fun _ => u) le_rfl le_rfl hM (by omega) (fun _ => hum)
    (fun _ => hu0) (fun _ => hGrow) G fun _ => rfl).1
  obtain ⟨hρ1, hq1⟩ := integral_shcherbinaTirozzi_overlaps_eq_last_spin (h := h) hκ (fun _ => hum)
    (fun _ => hu0) G (fun _ => rfl) _ rfl hnorm
  have hsq : Integrable (fun d => ∫ σ, X σ ^ 2 ∂G d) law[N + 1, M] :=
    hnorm.mono' (hmeas _ (hcoord.pow_const _)).aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      refine integral_mono (hX2 d).integrable_sq (hSpin d).norm.integrable_sq fun σ => ?_
      exact sq_le_sq.2 ((PiLp.norm_apply_le σ i).trans_eq (abs_norm σ).symm))
  obtain ⟨hVar, hGap⟩ := integral_integral_sq_sub_integral_sq_eq_integral_variance
    (ae_of_all _ hX2) (hmeas X hcoord).aestronglyMeasurable hsq
  -- the mean of the random load
  have hrow (k : Fin M) : MeasurePreserving (fun d : Dis[N + 1, M] => d.1 k i) law[N + 1, M]
      (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) i).comp
      ((measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) =>
        gaussianReal 0 1) k).comp measurePreserving_fst)
  have hint (k : Fin M) : Integrable (fun d : Dis[N + 1, M] => d.1 k i ^ 2) law[N + 1, M] :=
    ((memLp_id_gaussianReal 2).comp_measurePreserving (hrow k)).integrable_sq
  have hone (k : Fin M) : ∫ d : Dis[N + 1, M], d.1 k i ^ 2 ∂law[N + 1, M] = 1 :=
    ((hrow k).integral_comp_of_aestronglyMeasurable (g := fun z : ℝ => z ^ 2) (by fun_prop)).trans
      (by simpa using integral_pow_add_two_gaussianReal 0)
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (h₂ 0)
  obtain ⟨hi, hJ⟩ := inv_add_integral_le_integral_inv_add (a := 2 * κ)
    ((integrable_finsetSum Finset.univ fun k _ => hint k).const_mul (D₂ / ((N : ℝ) + 1)))
    (ae_of_all _ fun d => by positivity) (by positivity)
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hint k] at hJ
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at hJ
  rw [hρ.trans hρ1, hq.trans hq1, mul_div_left_comm, mul_comm (M : ℝ)]
  refine hJ.trans ((integral_mono hi hVar fun d => ?_).trans_eq hGap.symm)
  simpa only [Nat.cast_add_one] using
    inv_confinement_add_sum_sq_le_variance_shcherbinaTirozziGibbs hκ hu hu' hu0 h₁ h₂ d.1 d.2 i

end SpinGlasses
