/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The mean Gardner volume, and the constant in Talagrand's Theorem 8.4.1

The mean of the Gardner volume of independent standard Gaussian vectors is the product of the
Gaussian tails `P (z ≥ τ k)`. For one threshold `τ ≥ 0` and a positive load `α` below the critical
density, the Gardner formula is strictly smaller than the annealed value `α log P (z ≥ τ)`.

So the volume exceeds its typical size with a probability of at least about `P (z ≥ τ) ^ M`. For a
small load this is larger than `exp (-N / K)`, for any given `K`. Theorem 8.4.1 in the second volume
of Talagrand's book bounds the probability of a deviation `ε` by `exp (-N / K)` for large `N`, and
it says that `K` depends only on the threshold `τ` and on the bound `α₀` of the load. This file
proves that no such `K` exists. The constant must depend on `ε` too, as it does in
`SpinGlasses.exists_measureReal_gardnerVolume_notMem_Ico_le`.

## Main results

* `SpinGlasses.integral_gardnerVolume`: the mean of the Gardner volume.
* `SpinGlasses.gardnerFormula_lt_mul_log`: the formula is smaller than the annealed value.
* `SpinGlasses.prod_sub_le_measureReal_lt_gardnerVolume`: a lower bound for the probability of a
  large volume.
* `SpinGlasses.not_exists_forall_measureReal_exp_lt_gardnerVolume_le`: the constant in the theorem
  depends on `ε`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [Fintype ι]

/-- **The mean of the Gardner volume** of independent standard Gaussian vectors is the product of
the Gaussian tails at the thresholds. -/
theorem integral_gardnerVolume (τ : ι → ℝ) :
    ∫ g, gardnerVolume τ g ∂(Measure.pi fun _ : ι => stdGaussian E) =
      ∏ k, (gaussianReal 0 1).real (Ici (τ k)) := by
  have hm : MeasurableSet {p : (ι → E) × sphere (0 : E) 1 | ∀ k, τ k ≤ ⟪p.1 k, (p.2 : E)⟫} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have h1 := Measure.prod_apply (μ := Measure.pi fun _ : ι => stdGaussian E)
    (ν := uniformSphereMeasure E) hm
  rw [Measure.prod_apply_symm hm] at h1
  -- for a fixed point of the sphere the constraints are independent
  have h2 (u : sphere (0 : E) 1) : (Measure.pi fun _ : ι => stdGaussian E)
      ((fun g => (g, u)) ⁻¹' {p : (ι → E) × sphere (0 : E) 1 |
        ∀ k, τ k ≤ ⟪p.1 k, (p.2 : E)⟫}) = ∏ k, gaussianReal 0 1 (Ici (τ k)) := by
    have e : (fun g : ι → E => (g, u)) ⁻¹' {p : (ι → E) × sphere (0 : E) 1 |
        ∀ k, τ k ≤ ⟪p.1 k, (p.2 : E)⟫} =
        Set.pi univ fun k => (fun x : E => ⟪x, (u : E)⟫) ⁻¹' Ici (τ k) := by
      ext g
      simp
    have hu : ‖(u : E)‖₊ = 1 := NNReal.eq (by simp)
    rw [e, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Measure.map_apply (by fun_prop) measurableSet_Ici,
      TauCeti.Probability.map_inner_stdGaussian, hu, one_pow]
  simp only [h2, lintegral_const, measure_univ, mul_one] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun g => gardnerVolume_nonneg _ _)
    (measurable_gardnerVolume τ).aestronglyMeasurable]
  refine (congrArg ENNReal.toReal ((lintegral_congr fun g => ?_).trans h1.symm)).trans
    (ENNReal.toReal_prod _ _)
  rw [gardnerVolume_def, ofReal_measureReal]
  rfl

/-- **The Gardner volume is large with at least the annealed probability.** The probability that the
volume is larger than `b` is at least the mean volume minus `b`. -/
theorem prod_sub_le_measureReal_lt_gardnerVolume (τ : ι → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∏ k, (gaussianReal 0 1).real (Ici (τ k)) - b ≤
      (Measure.pi fun _ : ι => stdGaussian E).real {g | b < gardnerVolume τ g} := by
  rw [← integral_gardnerVolume (E := E) τ, sub_le_iff_le_add]
  exact integral_le_measureReal_lt_add (measurable_gardnerVolume τ).aemeasurable
    (.of_forall fun g => ⟨gardnerVolume_nonneg _ _, gardnerVolume_le_one _ _⟩) hb

/-- **The Gardner formula is smaller than the annealed value** at every positive load below the
critical density. -/
theorem gardnerFormula_lt_mul_log {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (hαc : α < gardnerCriticalDensity τ) :
    gardnerFormula α τ < α * Real.log ((gaussianReal 0 1).real (Ici τ)) := by
  have hd := hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero α 0 0 τ one_pos
  have hmills : 0 < mills (τ / Real.sqrt 1) :=
    div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (measureReal_gaussianReal_Ici_pos _)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd
  have hneg : -(α * mills (τ / Real.sqrt 1) ^ 2 / 1 + 0 ^ 2) / 2 < 0 := by
    have : 0 < α * mills (τ / Real.sqrt 1) ^ 2 := by positivity
    linarith only [this]
  obtain ⟨q, hq, hq0, hq1⟩ := ((hd.eventually_lt_const hneg).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  rw [slope_def_field, sub_zero, div_lt_iff₀ hq0, zero_mul] at hq
  rw [sub_neg] at hq
  have h := (isLeast_gardnerFormula hα.le hτ hαc).2 (mem_image_of_mem _ ⟨hq0.le, hq1⟩)
  simp only [shcherbinaTirozziHardFunctional_def] at hq
  simp only [Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, div_one, integral_const,
    probReal_univ, one_smul, zero_div, Real.log_one] at hq
  linarith only [h, hq]

/-- **The constant in Talagrand's Theorem 8.4.1 depends on `ε`.** For `τ ≥ 0` and `α₀ > 0` there are
no constants `C` and `K > 0` with the following property: for every `ε > 0`, all large `N` and all
`M ≤ α₀ N`, the probability that the Gardner volume is larger than
`exp (N (gardnerFormula (M / N) τ + ε))` is at most `C exp (-N / K)`. -/
theorem not_exists_forall_measureReal_exp_lt_gardnerVolume_le {τ α₀ : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : 0 < α₀) :
    ¬ ∃ C K : ℝ, 0 < K ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : ℕ, (M : ℝ) ≤ α₀ * N →
      (Measure.pi fun _ : Fin M => stdGaussian (EuclideanSpace ℝ (Fin N))).real
          {g | Real.exp (N * (gardnerFormula (M / N) τ + ε)) < gardnerVolume (fun _ => τ) g} ≤
        C * Real.exp (-N / K) := by
  rintro ⟨C, K, hK, h⟩
  have hγ0 : 0 < (gaussianReal 0 1).real (Ici τ) := measureReal_gaussianReal_Ici_pos τ
  set γ := (gaussianReal 0 1).real (Ici τ)
  -- a small load `1 / m`, for which the annealed value is larger than `-1 / K`
  have hlim : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨m, hm0, hmα, hmc, hmK⟩ := ((eventually_gt_atTop 0).and
    ((hlim.eventually_lt_const hα₀).and
      ((hlim.eventually_lt_const (gardnerCriticalDensity_pos τ)).and
        ((hlim.mul_const (Real.log γ)).eventually_const_lt
          (by rw [zero_mul]; exact neg_lt_zero.2 (inv_pos.2 hK)))))).exists
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hlt : gardnerFormula (m : ℝ)⁻¹ τ < (m : ℝ)⁻¹ * Real.log γ :=
    gardnerFormula_lt_mul_log (inv_pos.2 hm) hτ hmc
  obtain ⟨N₀, hN₀⟩ := h (((m : ℝ)⁻¹ * Real.log γ - gardnerFormula (m : ℝ)⁻¹ τ) / 2)
    (half_pos (sub_pos.2 hlt))
  -- for `M = j` and `N = j m` the annealed value is a sum of two terms that are smaller than it
  have key : ∀ᶠ j : ℕ in atTop, 1 ≤
      Real.exp (-((Real.log γ - m * gardnerFormula (m : ℝ)⁻¹ τ) / 2) * j) +
        C * Real.exp (-(m * K⁻¹ + Real.log γ) * j) := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N₀] with j hj hjN
    have : Nonempty (Fin (j * m)) := ⟨⟨0, Nat.mul_pos hj hm0⟩⟩
    have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have hP := (prod_sub_le_measureReal_lt_gardnerVolume (E := EuclideanSpace ℝ (Fin (j * m)))
      (fun _ : Fin j => τ) (Real.exp_pos _).le).trans
        (hN₀ (j * m) (hjN.trans (Nat.le_mul_of_pos_right j hm0)) j (by
          push_cast
          rw [inv_lt_iff_one_lt_mul₀ hm] at hmα
          nlinarith only [hmα, hj']))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_le_iff_le_add',
      Nat.cast_mul, div_mul_cancel_left₀ hj'.ne'] at hP
    rw [← Real.exp_natCast_mul_log hγ0] at hP
    have := mul_le_mul_of_nonneg_right hP (Real.exp_pos (-(j * Real.log γ))).le
    simp only [add_mul, mul_assoc C, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    convert this using 4 <;> field_simp <;> ring
  have hz (c : ℝ) (hc : 0 < c) : Tendsto (fun j : ℕ => Real.exp (-c * j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  rw [neg_lt_iff_pos_add', ← mul_pos_iff_of_pos_left hm] at hmK
  rw [lt_inv_mul_iff₀ hm, ← sub_pos] at hlt
  have hl := (hz _ (half_pos hlt)).add ((hz _ (by
    simpa [mul_add, hm.ne'] using hmK)).const_mul C)
  rw [mul_zero, add_zero] at hl
  exact absurd (ge_of_tendsto hl key) (not_le.2 zero_lt_one)

end SpinGlasses
