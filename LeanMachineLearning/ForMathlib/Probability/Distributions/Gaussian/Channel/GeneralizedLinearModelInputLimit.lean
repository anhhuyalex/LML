/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1

/-!
# The input of a generalized linear model is asymptotically Gaussian

The input of one observation of a generalized linear model is `s = n^(-1/2) ∑ i, u i * x i`, where
the `n` entries `u i` of a row of the design are standard Gaussian variables and the coordinates
`x i` of the signal are independent with the law `μ`. Given the signal, `s` is a Gaussian variable
with the variance `n⁻¹ ∑ i, x i ^ 2`, which converges to the second moment `ρ` of `μ`. So the mean
of every bounded measurable function of `s` converges to its mean for the variance `ρ`. Only the
second moment of the prior has to be finite, and `ρ = 0` is allowed.

## Main results

* `ProbabilityTheory.integral_comp_sum_mul_pi_gaussianReal`: the law of the input given the signal.
* `ProbabilityTheory.tendsto_integral_comp_sum_mul_gaussianReal`: the convergence of the means.

## References

* No source found for this form of the statement. It is the reason why the output channel of the
  replica-symmetric formula of a generalized linear model has a Gaussian input, see J. Barbier,
  F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase transitions in
  high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {K : ℝ}

/-- **Given the signal `x`, the input of a generalized linear model is a centered Gaussian
variable** with the variance `n⁻¹ ∑ i, x i ^ 2`. -/
theorem integral_comp_sum_mul_pi_gaussianReal {ι : Type*} [Fintype ι] (hF : Measurable F)
    (x : ι → ℝ) : ∫ u : ι → ℝ, F ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i)
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ z, F (√((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2) * z) ∂gaussianReal 0 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = fun i => (√(Fintype.card ι))⁻¹ * x i := ⟨_, rfl⟩
  have h1 (u : ι → ℝ) : (√(Fintype.card ι))⁻¹ * ∑ i, u i * x i = a ⬝ᵥ u := by
    rw [ha, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ((a ⬝ᵥ a).toNNReal : ℝ) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2 := by
    have h : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [Real.coe_toNNReal _ h, ha, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt (Nat.cast_nonneg _), sq]
  have h3 : Measurable fun u : ι → ℝ => a ⬝ᵥ u := by
    simp only [dotProduct]
    fun_prop
  simp only [h1]
  rw [← integral_map h3.aemeasurable hF.aestronglyMeasurable, map_dotProduct_pi_gaussianReal]
  rw [gaussianReal_zero_eq_map_sqrt_mul, h2, integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- **The input of a generalized linear model is asymptotically Gaussian.** Let the coordinates of
the signal be independent with the law `μ`, whose second moment `ρ` is finite, and let the entries
of the design be standard Gaussian. If the number `n` of coordinates tends to infinity, then the
mean of a bounded measurable function of the input `n^(-1/2) ∑ i, u i * x i` tends to its mean for a
centered Gaussian variable of variance `ρ`. -/
theorem tendsto_integral_comp_sum_mul_gaussianReal {T : Type*} {l : Filter T} {ι : T → Type*}
    [∀ i, Fintype (ι i)] (h2 : Integrable (fun x => x ^ 2) μ) (hF : Measurable F)
    (hK : ∀ s, |F s| ≤ K) (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => ∫ u : ι i → ℝ, ∫ x : ι i → ℝ, F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, u j * x j)
        ∂(Measure.pi fun _ => μ) ∂Measure.pi fun _ => gaussianReal 0 1) l
      (𝓝 (∫ z, F (√(∫ x, x ^ 2 ∂μ) * z) ∂gaussianReal 0 1)) := by
  have h3 (i : T) : Measurable fun p : (ι i → ℝ) × (ι i → ℝ) =>
      F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) := by fun_prop
  have h4 (i : T) := integral_integral_swap (μ := Measure.pi fun _ : ι i => gaussianReal 0 1)
    (ν := Measure.pi fun _ : ι i => μ)
    (f := fun u x => F ((√(Fintype.card (ι i)))⁻¹ * ∑ j, u j * x j))
    (.of_bound (h3 i).aestronglyMeasurable K (.of_forall fun p => hK _))
  simp only [h4, integral_comp_sum_mul_pi_gaussianReal hF]
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rcases hρ.eq_or_lt with h0 | h0
  · -- the prior is the point mass at zero
    have h5 : ∀ᵐ x ∂μ, x = 0 := ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h2).1
      h0.symm).mono fun x hx => pow_eq_zero_iff two_ne_zero |>.1 hx
    refine tendsto_const_nhds.congr fun i => ?_
    have h6 : ∀ᵐ x : ι i → ℝ ∂Measure.pi fun _ => μ, ∀ j, x j = 0 :=
      ae_all_iff.2 fun j => (measurePreserving_eval (fun _ => μ) j).quasiMeasurePreserving.ae h5
    rw [← h0, integral_congr_ae (h6.mono fun x hx => by simp only [hx]; rfl)]
    simp
  · have hH : ContinuousAt (fun s => ∫ z, F (√s * z) ∂gaussianReal 0 1) (∫ x, x ^ 2 ∂μ) := by
      have h := tendsto_integral_comp_add_mul_gaussianReal (a := fun _ => 0) (a₀ := 0)
        tendsto_const_nhds (continuous_sqrt.tendsto (∫ x, x ^ 2 ∂μ)) (sqrt_pos.2 h0).ne' hF hK
      simp only [zero_add] at h
      exact h
    have hHm : Measurable fun s => ∫ z, F (√s * z) ∂gaussianReal 0 1 :=
      (hF.comp (f := fun p : ℝ × ℝ => √p.1 * p.2) (by fun_prop)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    refine tendsto_integral_comp_of_tendsto_measureReal_le_dist (C := K) _
      (g := fun s => ∫ z, F (√s * z) ∂gaussianReal 0 1) hH (fun i =>
      (hHm.comp (f := fun x : ι i → ℝ => (Fintype.card (ι i) : ℝ)⁻¹ * ∑ j, x j ^ 2)
        (by fun_prop)).aestronglyMeasurable) (.of_forall fun i => .of_forall fun x => ?_)
      fun ε hε => ?_
    · exact (norm_integral_le_of_norm_le_const (.of_forall fun z => hK _)).trans_eq (by simp)
    · have h7 := (tendsto_integral_norm_inv_card_smul_sum_sub (ι := ι) h2 hcard).div_const ε
      rw [zero_div] at h7
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) h7
      rw [le_div_iff₀ hε, mul_comm]
      have h8 : Integrable (fun x : ι i → ℝ => ∑ j, x j ^ 2) (Measure.pi fun _ => μ) :=
        integrable_finsetSum _ fun j _ =>
          (measurePreserving_eval (fun _ => μ) j).integrable_comp_of_integrable h2
      exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((h8.const_mul _).sub (integrable_const _)).norm ε

end ProbabilityTheory
