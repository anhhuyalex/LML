/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# Bounded perturbations of measures in functional inequalities

Let `μ` and `ν` be probability measures with `ε μ ≤ ν ≤ δ μ` for constants `0 < ε` and `δ`. Variance
and entropy are infima over constants of integrals of nonnegative functions, so they grow at most by
the factor `δ` when `μ` is replaced by `ν`. The integral on the right side of a Poincaré or
logarithmic Sobolev inequality loses at most the factor `ε`. Both inequalities therefore pass from
`μ` to `ν`, with the constant multiplied by `δ / ε`.

If `ν` has density proportional to `exp W` with `W` in `[a, b]`, then `δ / ε = exp (b - a)`, because
the normalizing constant cancels. This is the perturbation theorem of Holley and Stroock.

## Main results

* `MeasureTheory.Measure.entropy_le_mul_entropy_of_le_smul`,
  `MeasureTheory.variance_le_mul_variance_of_le_smul`: entropy and variance under a change of
  measure.
* `MeasureTheory.Measure.entropy_le_div_mul_integral_of_smul_le_of_le_smul`,
  `MeasureTheory.variance_le_div_mul_integral_of_smul_le_of_le_smul`: the perturbation of a single
  bound, with an arbitrary nonnegative function on the right side.
* `MeasureTheory.Measure.PoincareInequality.of_smul_le_of_le_smul`,
  `MeasureTheory.Measure.LogSobolevInequality.of_smul_le_of_le_smul`: the two functional
  inequalities on a normed space.
* `MeasureTheory.Measure.PoincareInequality.tilted`,
  `MeasureTheory.Measure.LogSobolevInequality.tilted`: the Holley–Stroock theorem.
* `MeasureTheory.logSobolevInequality_tilted_volume_of_mem_Icc`: measures whose potential is
  quadratic up to a bounded function.

## References

* R. Holley and D. Stroock, *Logarithmic Sobolev inequalities and stochastic Ising models*, Journal
  of Statistical Physics 46 (1987).
* R. van Handel, *Probability in High Dimension*, Problem 3.20.
-/

open MeasureTheory Real
open scoped ENNReal NNReal

public section

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} {δ ε : ℝ≥0} {f g : α → ℝ}

/-- If `ν ≤ δ μ`, the integral of a nonnegative function under `ν` is at most `δ` times its integral
under `μ`. -/
theorem integral_le_mul_integral_of_le_smul (hν : ν ≤ δ • μ) (hf : 0 ≤ᵐ[μ] f)
    (hfi : Integrable f μ) : ∫ x, f x ∂ν ≤ δ * ∫ x, f x ∂μ := by
  have h := integral_mono_measure hν (Measure.ae_smul_measure hf δ) (hfi.smul_measure_nnreal)
  rwa [integral_smul_nnreal_measure] at h

/-- A function in `L^p(ν)` is in `L^p(μ)` if `ε μ ≤ ν` with `ε ≠ 0`. -/
theorem MemLp.of_smul_le {F : Type*} [SeminormedAddCommGroup F] {u : α → F} {p : ℝ≥0∞}
    (hu : MemLp u p ν) (hε : ε ≠ 0) (hμ : ε • μ ≤ ν) : MemLp u p μ := by
  have h := (hu.mono_measure hμ).smul_measure_nnreal (c := ε⁻¹)
  rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at h

/-- The quotient of the density bounds of a tilted measure does not depend on the normalization. -/
private theorem coe_toNNReal_div_coe_toNNReal {Z a b : ℝ} (hZ : 0 < Z) :
    ((exp b / Z).toNNReal : ℝ) / ((exp a / Z).toNNReal : ℝ) = exp (b - a) := by
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    div_div_div_cancel_right₀ hZ.ne', ← exp_sub]

/-- The step of the perturbation argument that replaces `μ` by `ν` on the right side of a bound. -/
private theorem mul_le_div_mul_integral_of_smul_le (hε : ε ≠ 0) (hμ : ε • μ ≤ ν) (hg : 0 ≤ᵐ[ν] g)
    (hgi : Integrable g ν) {a c : ℝ} (hc : 0 ≤ c) (h : a ≤ c * ∫ x, g x ∂μ) :
    δ * a ≤ c * δ / ε * ∫ x, g x ∂ν := by
  have hε' : (0 : ℝ) < ε := by positivity
  have h1 := integral_mono_measure hμ hg hgi
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h1
  calc δ * a ≤ δ * (c * ∫ x, g x ∂μ) := by gcongr
    _ = c * δ / ε * (ε * ∫ x, g x ∂μ) := by field_simp
    _ ≤ _ := by gcongr

/-- **Entropy under a change of measure**: if `ν ≤ δ μ` for probability measures `μ` and `ν`, then
`Ent_ν(f) ≤ δ Ent_μ(f)`. -/
theorem Measure.entropy_le_mul_entropy_of_le_smul [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν ≤ δ • μ) (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ)
    (hfl : Integrable (fun x ↦ f x * log (f x)) μ) : ν.entropy f ≤ δ * μ.entropy f := by
  have hac : ν ≪ μ := (Measure.absolutelyContinuous_of_le hν).trans
    Measure.smul_absolutelyContinuous
  have hfν : Integrable f ν := hfi.smul_measure_nnreal.mono_measure hν
  have hflν : Integrable (fun x ↦ f x * log (f x)) ν := hfl.smul_measure_nnreal.mono_measure hν
  rcases (integral_nonneg_of_ae hf).eq_or_lt with h0 | h0
  · have hz : f =ᵐ[μ] fun _ ↦ 0 := (integral_eq_zero_iff_of_nonneg_ae hf hfi).1 h0.symm
    simp [Measure.entropy_congr_ae ν (hac.ae_eq hz), Measure.entropy_congr_ae μ hz]
  set m := ∫ x, f x ∂μ
  have hi : Integrable (fun x ↦ f x * (log (f x) - log m) - (f x - m)) μ := by
    simp only [mul_sub]
    exact (hfl.sub (hfi.mul_const _)).sub (hfi.sub (integrable_const _))
  have hgap : 0 ≤ᵐ[μ] fun x ↦ f x * (log (f x) - log m) - (f x - m) := by
    filter_upwards [hf] with x hx
    have h := mul_log_sub_mul_log_ge h0 hx
    simp only [Pi.zero_apply]
    linarith
  calc ν.entropy f ≤ ∫ x, (f x * (log (f x) - log m) - (f x - m)) ∂ν :=
        ν.entropy_le_integral_mul_log_sub (integral_nonneg_of_ae (hac.ae_le hf)) hfν hflν h0
    _ ≤ δ * ∫ x, (f x * (log (f x) - log m) - (f x - m)) ∂μ :=
        integral_le_mul_integral_of_le_smul hν hgap hi
    _ = δ * μ.entropy f := by
        rw [μ.integral_mul_log_sub_eq_entropy_add hfi hfl]
        simp [m]

/-- **Variance under a change of measure**: if `ν ≤ δ μ` for a finite measure `μ` and a probability
measure `ν`, then `Var_ν(f) ≤ δ Var_μ(f)`. -/
theorem variance_le_mul_variance_of_le_smul [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν ≤ δ • μ) (hf : MemLp f 2 μ) :
    ProbabilityTheory.variance f ν ≤ δ * ProbabilityTheory.variance f μ := by
  have hm : MemLp f 2 ν := hf.smul_measure_nnreal.mono_measure hν
  refine (ProbabilityTheory.variance_le_integral_sub_const_sq hm.aestronglyMeasurable
    (∫ x, f x ∂μ)).trans ?_
  rw [ProbabilityTheory.variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
  exact integral_le_mul_integral_of_le_smul hν (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hf.sub (memLp_const _)).integrable_sq

/-- **Bounded perturbations of an entropy bound.** Let `ε μ ≤ ν ≤ δ μ` for probability measures `μ`
and `ν`. A bound `Ent_μ(f) ≤ c ∫ g dμ` with a nonnegative function `g` implies
`Ent_ν(f) ≤ (c δ / ε) ∫ g dν`. In a modified log-Sobolev inequality, `g = Γ(log f, f)`. -/
theorem Measure.entropy_le_div_mul_integral_of_smul_le_of_le_smul [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hε : ε ≠ 0) (hμ : ε • μ ≤ ν) (hν : ν ≤ δ • μ) (hf : 0 ≤ᵐ[μ] f)
    (hfi : Integrable f μ) (hfl : Integrable (fun x ↦ f x * log (f x)) μ) (hg : 0 ≤ᵐ[ν] g)
    (hgi : Integrable g ν) {c : ℝ} (hc : 0 ≤ c) (h : μ.entropy f ≤ c * ∫ x, g x ∂μ) :
    ν.entropy f ≤ c * δ / ε * ∫ x, g x ∂ν :=
  (Measure.entropy_le_mul_entropy_of_le_smul hν hf hfi hfl).trans
    (mul_le_div_mul_integral_of_smul_le hε hμ hg hgi hc h)

/-- **Bounded perturbations of a variance bound.** Let `ε μ ≤ ν ≤ δ μ` for probability measures `μ`
and `ν`. A bound `Var_μ(f) ≤ c ∫ g dμ` with a nonnegative function `g` implies
`Var_ν(f) ≤ (c δ / ε) ∫ g dν`. In a Poincaré inequality, `g = Γ(f, f)`. -/
theorem variance_le_div_mul_integral_of_smul_le_of_le_smul [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hε : ε ≠ 0) (hμ : ε • μ ≤ ν) (hν : ν ≤ δ • μ) (hf : MemLp f 2 μ)
    (hg : 0 ≤ᵐ[ν] g) (hgi : Integrable g ν) {c : ℝ} (hc : 0 ≤ c)
    (h : ProbabilityTheory.variance f μ ≤ c * ∫ x, g x ∂μ) :
    ProbabilityTheory.variance f ν ≤ c * δ / ε * ∫ x, g x ∂ν :=
  (variance_le_mul_variance_of_le_smul hν hf).trans
    (mul_le_div_mul_integral_of_smul_le hε hμ hg hgi hc h)

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ ν : Measure E} [IsProbabilityMeasure μ] {C : ℝ}

/-- **The Poincaré inequality is stable under bounded perturbations.** -/
theorem Measure.PoincareInequality.of_smul_le_of_le_smul [IsProbabilityMeasure ν]
    (h : μ.PoincareInequality C) (hC : 0 ≤ C) (hε : ε ≠ 0) (hμ : ε • μ ≤ ν) (hν : ν ≤ δ • μ) :
    ν.PoincareInequality (C * δ / ε) := by
  refine (Measure.PoincareInequality_def ν _).2 fun f hf hfL hdf ↦ ?_
  have hL {u : E → ℝ} (hu : MemLp u 2 ν) : MemLp u 2 μ := hu.of_smul_le hε hμ
  exact variance_le_div_mul_integral_of_smul_le_of_le_smul hε hμ hν (hL hfL)
    (ae_of_all _ fun _ ↦ sq_nonneg _) hdf.integrable_sq hC (h.apply f hf (hL hfL) (hL hdf))

/-- **The logarithmic Sobolev inequality is stable under bounded perturbations.** -/
theorem Measure.LogSobolevInequality.of_smul_le_of_le_smul [IsProbabilityMeasure ν]
    (h : μ.LogSobolevInequality C) (hC : 0 ≤ C) (hε : ε ≠ 0) (hμ : ε • μ ≤ ν) (hν : ν ≤ δ • μ) :
    ν.LogSobolevInequality (C * δ / ε) := by
  refine (Measure.LogSobolevInequality_def ν _).2 fun f hf hdf hf2 hfl ↦ ?_
  have hI {u : E → ℝ} (hu : Integrable u ν) : Integrable u μ :=
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hu).of_smul_le hε hμ)
  exact (Measure.entropy_le_div_mul_integral_of_smul_le_of_le_smul hε hμ hν
    (ae_of_all _ fun _ ↦ sq_nonneg _) (hI hf2) (hI hfl) (ae_of_all _ fun _ ↦ sq_nonneg _)
    hdf.integrable_sq (by positivity) (h.apply f hf (hdf.of_smul_le hε hμ) (hI hf2)
      (hI hfl))).trans_eq (by ring)

/-- **The Holley–Stroock perturbation theorem for the Poincaré inequality.** If the exponent `W`
has values in `[a, b]`, passing from `μ` to `μ.tilted W` changes the constant at most by the factor
`exp (b - a)`. -/
theorem Measure.PoincareInequality.tilted (h : μ.PoincareInequality C) (hC : 0 ≤ C) {W : E → ℝ}
    (hW : AEMeasurable W μ) {a b : ℝ} (hab : ∀ᵐ x ∂μ, W x ∈ Set.Icc a b) :
    (μ.tilted W).PoincareInequality (C * exp (b - a)) := by
  have hi := integrable_exp_of_ae_le hW (hab.mono fun x h ↦ h.2)
  have : IsProbabilityMeasure (μ.tilted W) := isProbabilityMeasure_tilted hi
  have hZ := integral_exp_pos hi
  have h' := h.of_smul_le_of_le_smul hC (by simpa using by positivity)
    (smul_le_tilted (hab.mono fun x h ↦ h.1)) (tilted_le_smul (hab.mono fun x h ↦ h.2))
  rwa [mul_div_assoc, coe_toNNReal_div_coe_toNNReal hZ] at h'

/-- **The Holley–Stroock perturbation theorem for the logarithmic Sobolev inequality.** If the
exponent `W` has values in `[a, b]`, passing from `μ` to `μ.tilted W` changes the constant at most
by the factor `exp (b - a)`. -/
theorem Measure.LogSobolevInequality.tilted (h : μ.LogSobolevInequality C) (hC : 0 ≤ C)
    {W : E → ℝ} (hW : AEMeasurable W μ) {a b : ℝ} (hab : ∀ᵐ x ∂μ, W x ∈ Set.Icc a b) :
    (μ.tilted W).LogSobolevInequality (C * exp (b - a)) := by
  have hi := integrable_exp_of_ae_le hW (hab.mono fun x h ↦ h.2)
  have : IsProbabilityMeasure (μ.tilted W) := isProbabilityMeasure_tilted hi
  have hZ := integral_exp_pos hi
  have h' := h.of_smul_le_of_le_smul hC (by simpa using by positivity)
    (smul_le_tilted (hab.mono fun x h ↦ h.1)) (tilted_le_smul (hab.mono fun x h ↦ h.2))
  rwa [mul_div_assoc, coe_toNNReal_div_coe_toNNReal hZ] at h'

end Normed

/-- **Measures close to a Gaussian law satisfy a logarithmic Sobolev inequality.** If the potential
`V` differs from the quadratic function `κ ‖x‖² / 2` by a function with values in `[a, b]`, the
probability measure with density proportional to `exp (-V)` satisfies the logarithmic Sobolev
inequality with constant `κ⁻¹ exp (b - a)`. -/
theorem logSobolevInequality_tilted_volume_of_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {κ : ℝ} (hκ : 0 < κ) {V : E → ℝ} (hV : AEMeasurable V) {a b : ℝ}
    (hab : ∀ᵐ x, V x - κ * ‖x‖ ^ 2 / 2 ∈ Set.Icc a b) :
    ((volume : Measure E).tilted fun x ↦ -V x).LogSobolevInequality (κ⁻¹ * exp (b - a)) := by
  have hG := ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_tilted_volume (E := E) hκ
  have h := (TauCeti.Probability.logSobolevInequality_stdGaussian E).map_smul (a := (√κ)⁻¹)
  have hG1 : IsProbabilityMeasure ((volume : Measure E).tilted fun x ↦ -(κ * ‖x‖ ^ 2 / 2)) := by
    rw [← hG]
    infer_instance
  rw [hG, inv_pow, sq_sqrt hκ.le, mul_one] at h
  have hi : Integrable (fun x : E ↦ exp (-(κ * ‖x‖ ^ 2 / 2))) := by
    by_contra hi
    exact IsProbabilityMeasure.ne_zero _ (tilted_of_not_integrable hi)
  have hac := tilted_absolutelyContinuous (volume : Measure E) fun x ↦ -(κ * ‖x‖ ^ 2 / 2)
  have hW : AEMeasurable (fun x : E ↦ κ * ‖x‖ ^ 2 / 2 - V x) :=
    AEMeasurable.sub (by fun_prop) hV
  have h' := h.tilted (by positivity) (hW.mono_ac hac) (a := -b) (b := -a)
    (hac.ae_le (hab.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩))
  rw [tilted_tilted hi, show -a - -b = b - a by ring] at h'
  convert h' using 3 with x
  simp only [Pi.add_apply]
  ring

end MeasureTheory
