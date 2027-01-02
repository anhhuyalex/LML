/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SupNormMean
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.RandomSums.Gaussian.Maximum
import TauCeti.Probability.RandomSums.Norm.Integral
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Comparison of sums of independent symmetric vectors

A sum of independent symmetric vectors has the same law as the sum with additional random signs.
Conditionally on the vectors, one can therefore use the contraction principle for random signs. This
file compares the norms in `Lᵖ` of two such sums, and of sums with random signs and with Gaussian
coefficients.

## Main results

* `ProbabilityTheory.iIndepFun.eLpNorm_sum_le_mul_of_symmetricLaw`: smaller symmetric summands give
  a smaller norm.
* `ProbabilityTheory.iIndepFun.mul_lawNorm_rademacherMeasure_le_eLpNorm_sum`,
  `ProbabilityTheory.iIndepFun.mul_eLpNorm_sum_smul_le_eLpNorm_sum_smul`: coefficients with mean
  absolute value at least `c` against random signs and against bounded coefficients.
* `ProbabilityTheory.lawNorm_gaussianReal_le_mul_lawNorm_rademacherMeasure`: Gaussian coefficients
  against random signs, with the factor `√(2 log n + 1)`.
* `ProbabilityTheory.lawNorm_one_gaussianReal_le_sqrt_two_mul_log_mul`: the same for the mean
  norm and `n ≥ 2`, with the factor `√(2 log n)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 11.12 to 11.15.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer (1991), Section 4.2.
-/

open MeasureTheory MeasureTheory.Measure TauCeti TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- A multiple of a vector by a symmetric variable is symmetric. -/
private theorem symmetricLaw_smul_const [MeasurableSpace E] [BorelSpace E] {X : Ω → ℝ}
    (hX : SymmetricLaw ℝ X μ) (v : E) : SymmetricLaw ℝ (fun ω ↦ X ω • v) μ :=
  symmetricLaw_iff.2 fun a ha ↦ by
    simpa only [Function.comp_def, smul_assoc] using
      (symmetricLaw_iff.1 hX a ha).comp (measurable_smul_const v)

/-- The norm of a sum with random signs is a measurable function of the vectors. -/
private theorem aestronglyMeasurable_lawNorm [SFinite μ] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (fun ω ↦ rademacherMeasure.lawNorm p fun i ↦ X i ω) μ := by
  simp only [lawNorm_def]
  exact (aestronglyMeasurable_sum_smul_prod (fun i (a : ι → ℝ) ↦ a i) X
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hX
    (μ := Measure.pi fun _ : ι ↦ rademacherMeasure)).eLpNorm_prod_left (p := p)

/-- **Comparison of independent symmetric vectors** (Boucheron, Lugosi and Massart, Exercises 11.12
and 11.13). Let the `X i` be independent and symmetric, and the same for the `Y i`. If almost
surely every `X i` is a multiple of `Y i` with a factor in `[-M, M]`, then the norm of `∑ i, X i`
in `Lᵖ` is at most `M` times the norm of `∑ i, Y i`. No joint independence is needed. -/
theorem iIndepFun.eLpNorm_sum_le_mul_of_symmetricLaw [MeasurableSpace E] [BorelSpace E]
    {X Y : ι → Ω → E} (hX : iIndepFun X μ) (hY : iIndepFun Y μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hYm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hXs : ∀ i, SymmetricLaw ℝ (X i) μ) (hYs : ∀ i, SymmetricLaw ℝ (Y i) μ) (hp : 1 ≤ p) {M : ℝ≥0}
    (h : ∀ i, ∀ᵐ ω ∂μ, ∃ a : ℝ, |a| ≤ M ∧ X i ω = a • Y i ω) :
    eLpNorm (fun ω ↦ ∑ i, X i ω) p μ ≤ M * eLpNorm (fun ω ↦ ∑ i, Y i ω) p μ := by
  rw [← hX.eLpNorm_lawNorm_eq_eLpNorm_sum hXm hXs isUnitLaw_rademacherMeasure.ae_norm_eq_one,
    ← hY.eLpNorm_lawNorm_eq_eLpNorm_sum hYm hYs isUnitLaw_rademacherMeasure.ae_norm_eq_one]
  have := hX.isProbabilityMeasure
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (aestronglyMeasurable_lawNorm hXm) ?_ p
  filter_upwards [ae_all_iff.2 h] with ω hω
  choose a ha hXY using hω
  simp only [eNorm_eq_self, hXY]
  exact lawNorm_smul_le_of_forall_norm_le isUnitLaw_rademacherMeasure.symmetricLaw hp ha
    fun i ↦ Y i ω

/-- The embedding in the completion does not change the norm in `Lᵖ` of a sum with coefficients. -/
private theorem eLpNorm_sum_smul_coe_completion {Y : ι → Ω → ℝ} (hY : ∀ i, AEMeasurable (Y i) μ)
    (v : ι → E) : eLpNorm (fun ω ↦ ∑ i, Y i ω • (v i : UniformSpace.Completion E)) p μ =
      eLpNorm (fun ω ↦ ∑ i, Y i ω • v i) p μ := by
  refine eLpNorm_congr_norm_ae (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (hY i).aestronglyMeasurable.smul_const _) (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (hY i).aestronglyMeasurable.smul_const _) (ae_of_all _ fun ω ↦ ?_)
  rw [← (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)).norm_map, _root_.map_sum]
  simp

/-- The comparison with random signs in a complete space. -/
private theorem iIndepFun.mul_lawNorm_rademacherMeasure_le_eLpNorm_sum_of_complete [CompleteSpace E]
    {Y : ι → Ω → ℝ}
    (hY : iIndepFun Y μ) (hYs : ∀ i, SymmetricLaw ℝ (Y i) μ) (hp : 1 ≤ p) {c : ℝ≥0}
    (hc : ∀ i, c ≤ ∫ ω, |Y i ω| ∂μ) (v : ι → E) :
    c * rademacherMeasure.lawNorm p v ≤ eLpNorm (fun ω ↦ ∑ i, Y i ω • v i) p μ := by
  have := hY.isProbabilityMeasure
  borelize E
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hi (i : ι) : Integrable (fun ω ↦ |Y i ω|) μ := .of_integral_ne_zero
    (((NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc0)).trans_le (hc i)).ne')
  have hYv : iIndepFun (fun i ω ↦ Y i ω • v i) μ :=
    hY.comp (fun i (c : ℝ) ↦ c • v i) fun i ↦ by fun_prop
  have hYvm (i : ι) : AEStronglyMeasurable (fun ω ↦ Y i ω • v i) μ :=
    (hYs i).aemeasurable.aestronglyMeasurable.smul_const _
  have hYvs (i : ι) : SymmetricLaw ℝ (fun ω ↦ Y i ω • v i) μ :=
    symmetricLaw_smul_const (hYs i) (v i)
  calc c * rademacherMeasure.lawNorm p v
      = rademacherMeasure.lawNorm p (fun i ↦ (c : ℝ) • v i) := by
        rw [← Pi.smul_def, lawNorm_smul, Real.eNorm_eq_ofReal c.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
    _ ≤ rademacherMeasure.lawNorm p (fun i ↦ ∫ ω, |Y i ω| • v i ∂μ) := by
        simp only [integral_smul_const]
        exact lawNorm_smul_mono (a := fun _ ↦ (c : ℝ)) (b := fun i ↦ ∫ ω, |Y i ω| ∂μ)
          isUnitLaw_rademacherMeasure.symmetricLaw hp (fun i ↦ by
            simpa [abs_of_nonneg (c.coe_nonneg.trans (hc i))] using hc i) v
    _ ≤ ∫⁻ ω, rademacherMeasure.lawNorm p (fun i ↦ |Y i ω| • v i) ∂μ :=
        lawNorm_integral_le_lintegral_lawNorm hp fun i ↦ (hi i).smul_const _
    _ ≤ ∫⁻ ω, rademacherMeasure.lawNorm p (fun i ↦ Y i ω • v i) ∂μ :=
        lintegral_mono fun ω ↦ lawNorm_smul_mono (a := fun i ↦ |Y i ω|) (b := fun i ↦ Y i ω)
          isUnitLaw_rademacherMeasure.symmetricLaw hp (fun i ↦ by simp) v
    _ = eLpNorm (fun ω ↦ rademacherMeasure.lawNorm p fun i ↦ Y i ω • v i) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_lawNorm hYvm)]
        simp only [eNorm_eq_self]
    _ ≤ eLpNorm (fun ω ↦ rademacherMeasure.lawNorm p fun i ↦ Y i ω • v i) p μ :=
        eLpNorm_le_eLpNorm_of_exponent_le hp
    _ = _ := hYv.eLpNorm_lawNorm_eq_eLpNorm_sum hYvm hYvs isUnitLaw_rademacherMeasure.ae_norm_eq_one

/-- **Random signs against independent symmetric coefficients** (Boucheron, Lugosi and Massart,
Exercise 11.14): if the `Y i` are independent and symmetric with `c ≤ 𝔼 |Y i|`, then `c` times the
norm in `Lᵖ` of the sum of the `v i` with random signs is at most the norm of `∑ i, Y i • v i`. -/
theorem iIndepFun.mul_lawNorm_rademacherMeasure_le_eLpNorm_sum {Y : ι → Ω → ℝ}
    (hY : iIndepFun Y μ) (hYs : ∀ i, SymmetricLaw ℝ (Y i) μ) (hp : 1 ≤ p) {c : ℝ≥0}
    (hc : ∀ i, c ≤ ∫ ω, |Y i ω| ∂μ) (v : ι → E) :
    c * rademacherMeasure.lawNorm p v ≤ eLpNorm (fun ω ↦ ∑ i, Y i ω • v i) p μ := by
  have h := hY.mul_lawNorm_rademacherMeasure_le_eLpNorm_sum_of_complete hYs hp hc
    fun i ↦ (v i : UniformSpace.Completion E)
  rw [eLpNorm_sum_smul_coe_completion fun i ↦ (hYs i).aemeasurable, lawNorm_def,
    eLpNorm_sum_smul_coe_completion fun i ↦ (measurable_pi_apply i).aemeasurable] at h
  rwa [lawNorm_def]

/-- **Sums with the signs of symmetric coefficients** (Boucheron, Lugosi and Massart,
Exercise 11.14): let the `X i` be independent and symmetric with `|X i| ≤ 1`, for example
`X i = sign (Y i)`, and let the `Y i` be independent and symmetric with `c ≤ 𝔼 |Y i|`. Then `c`
times the norm of `∑ i, X i • v i` in `Lᵖ` is at most the norm of `∑ i, Y i • v i`. -/
theorem iIndepFun.mul_eLpNorm_sum_smul_le_eLpNorm_sum_smul {X Y : ι → Ω → ℝ}
    (hX : iIndepFun X μ) (hXs : ∀ i, SymmetricLaw ℝ (X i) μ) (hX1 : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    (hY : iIndepFun Y μ) (hYs : ∀ i, SymmetricLaw ℝ (Y i) μ) (hp : 1 ≤ p) {c : ℝ≥0}
    (hc : ∀ i, c ≤ ∫ ω, |Y i ω| ∂μ) (v : ι → E) :
    c * eLpNorm (fun ω ↦ ∑ i, X i ω • v i) p μ ≤ eLpNorm (fun ω ↦ ∑ i, Y i ω • v i) p μ := by
  refine le_trans ?_ (hY.mul_lawNorm_rademacherMeasure_le_eLpNorm_sum hYs hp hc v)
  gcongr
  have := hX.isProbabilityMeasure
  borelize E
  have hXv : iIndepFun (fun i ω ↦ X i ω • v i) μ :=
    hX.comp (fun i (c : ℝ) ↦ c • v i) fun i ↦ by fun_prop
  rw [← hXv.eLpNorm_lawNorm_eq_eLpNorm_sum
    (fun i ↦ (hXs i).aemeasurable.aestronglyMeasurable.smul_const _)
    (fun i ↦ symmetricLaw_smul_const (hXs i) (v i))
    isUnitLaw_rademacherMeasure.ae_norm_eq_one]
  have hle : ∀ᵐ ω ∂μ, rademacherMeasure.lawNorm p (fun i ↦ X i ω • v i) ≤
      rademacherMeasure.lawNorm p v := by
    filter_upwards [ae_all_iff.2 hX1] with ω hω
    exact (lawNorm_smul_le_of_forall_norm_le (a := fun i ↦ X i ω) (M := 1)
      isUnitLaw_rademacherMeasure.symmetricLaw hp (fun i ↦ by simpa using hω i) v).trans_eq
        (by rw [ENNReal.coe_one, one_mul])
  refine (eLpNorm_le_of_ae_eNorm_bound (aestronglyMeasurable_lawNorm fun i ↦
    (hXs i).aemeasurable.aestronglyMeasurable.smul_const _)
    (hle.mono fun ω h ↦ by simpa only [eNorm_eq_self] using h)).trans_eq ?_
  rw [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one]

/-- **Gaussian sums against sums with random signs** (Boucheron, Lugosi and Massart, Exercise 11.15,
with a corrected constant): for `n` vectors and `1 ≤ p ≤ 2`, the norm in `Lᵖ` of the sum with
independent standard Gaussian coefficients is at most `√(2 log n + 1)` times the norm of the sum
with random signs. -/
theorem lawNorm_gaussianReal_le_mul_lawNorm_rademacherMeasure (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (v : ι → E) :
    (gaussianReal 0 1).lawNorm p v ≤
      ENNReal.ofReal √(2 * Real.log (Fintype.card ι) + 1) * rademacherMeasure.lawNorm p v := by
  classical
  have hν := isStandardGaussianLaw_gaussianReal
  have h := lawNorm_smul_le_eLpNorm_mul_lawNorm (p := p) hν.symmetricLaw
    isUnitLaw_rademacherMeasure.ae_norm_eq_one isUnitLaw_rademacherMeasure.symmetricLaw hp 1 v
  have h2 := hν.lawNorm_two_pi_single_le (ι := ι)
  rw [lawNorm_def] at h2
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single,
    RCLike.I_to_real, norm_zero, add_zero, div_div_eq_mul_div, div_one] at h2
  rw [one_smul] at h
  refine h.trans ?_
  gcongr
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp2).trans ?_
  rw [mul_comm 2]
  refine (eLpNorm_mono_ae ?_ (ae_of_all _ fun z ↦ ?_)).trans h2
  · exact (by fun_prop : Continuous fun z : ι → ℝ ↦
      WithLp.toLp ∞ (z * 1)).aestronglyMeasurable
  · simp [PiLp.norm_toLp]

/-- **Mean norms of Gaussian sums against sums with random signs** (Boucheron, Lugosi and Massart,
Exercise 11.15): for `n ≥ 2` vectors the mean norm of the sum with independent standard Gaussian
coefficients is at most `√(2 log n)` times the mean norm of the sum with random signs. -/
theorem lawNorm_one_gaussianReal_le_sqrt_two_mul_log_mul (hn : 2 ≤ Fintype.card ι) (v : ι → E) :
    (gaussianReal 0 1).lawNorm 1 v ≤
      ENNReal.ofReal √(2 * Real.log (Fintype.card ι)) * rademacherMeasure.lawNorm 1 v := by
  have h := lawNorm_smul_le_eLpNorm_mul_lawNorm (p := 1)
    isStandardGaussianLaw_gaussianReal.symmetricLaw isUnitLaw_rademacherMeasure.ae_norm_eq_one
    isUnitLaw_rademacherMeasure.symmetricLaw le_rfl 1 v
  rw [one_smul] at h
  refine h.trans ?_
  gcongr
  calc eLpNorm (fun z : ι → ℝ ↦ WithLp.toLp ∞ (z * 1)) 1 (Measure.pi fun _ ↦ gaussianReal 0 1)
      = eLpNorm (fun z : ι → ℝ ↦ ‖z‖) 1 (Measure.pi fun _ ↦ gaussianReal 0 1) :=
        eLpNorm_congr_norm_ae (by fun_prop : Continuous fun z : ι → ℝ ↦
          WithLp.toLp ∞ (z * 1)).aestronglyMeasurable continuous_norm.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by simp [PiLp.norm_toLp])
    _ = ENNReal.ofReal (∫ z : ι → ℝ, ‖z‖ ∂Measure.pi fun _ ↦ gaussianReal 0 1) := by
        rw [(integrable_norm_pi_gaussianReal ι).eLpNorm_one_eq_ofReal_integral_norm]
        simp only [norm_norm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (integral_norm_pi_gaussianReal_le_sqrt_two_mul_log hn)

/-- **One vector needs a positive constant**: the constant `√(2 log n)` of Boucheron, Lugosi and
Massart, Exercise 11.15, is `0` for `n = 1`, but the mean of `|Y|` is positive for a Gaussian
variable `Y`. -/
theorem exists_not_lawNorm_gaussianReal_le_sqrt_two_mul_log :
    ∃ v : Unit → ℝ, ¬ (gaussianReal 0 1).lawNorm 1 v ≤
      ENNReal.ofReal √(2 * Real.log (Fintype.card Unit)) * rademacherMeasure.lawNorm 1 v := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun z : Unit → ℝ ↦ ∑ i, z i • (1 : ℝ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    simpa using (measurable_pi_apply ()).aestronglyMeasurable
  simp only [Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero,
    ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at h
  rw [lawNorm_def, eLpNorm_eq_zero_iff one_ne_zero] at h
  have h0 : ∀ᵐ x ∂gaussianReal 0 1, x = 0 := by
    have hp := measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()
    rw [← hp.map_eq, ae_map_iff hp.aemeasurable (measurableSet_singleton 0)]
    filter_upwards [h] with z hz
    simpa using hz
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have h1 : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by simp [ae_iff]
  obtain ⟨x, hx, hx'⟩ := (h0.and h1).exists
  exact hx' hx

end ProbabilityTheory
