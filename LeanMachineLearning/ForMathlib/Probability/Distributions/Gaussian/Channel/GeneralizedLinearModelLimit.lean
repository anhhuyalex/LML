/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUniformBounds
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelAveragedError
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelEndValues
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannelLogBounded
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannelFreeEntropy

/-!
# The replica-symmetric formula for generalized linear models

A signal with independent coordinates of a bounded law is observed through a Gaussian design and a
regular output channel. If the number of observations divided by the number of coordinates of the
signal tends to `α`, then the free entropy per coordinate tends to the replica-symmetric formula.

The proof is the adaptive interpolation method. The interpolating model goes from the original model
to a product of scalar channels, and the variance of the known noise moves with the mean overlap.
The overlap concentrates after averaging over small perturbations, so that the derivative of the
free entropy is a product of the two slopes up to a small error.

The formula is proved for the model in which every coordinate of the signal is also observed through
a scalar Gaussian channel with the signal-to-noise ratio `γ ≥ 0`, uniformly for bounded `γ`. This
adds `γ` to the argument of the free entropy of the scalar channel. The original model is the case
`γ = 0`.

The number `α` may depend on the size of the model. So the theorem contains the statement that the
free entropy is close to the formula with the actual ratio of observations to coordinates, also if
this ratio does not converge.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.tendsto_glmSideFreeEntropy_sub`: the formula with a side
  channel, uniformly for bounded signal-to-noise ratios.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_glmFreeEntropy_sub`: the difference between the
  free entropy and the replica-symmetric formula tends to zero.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_glmFreeEntropy`: the limit for a converging
  ratio.
* `ProbabilityTheory.tendsto_glmFreeEntropy_nonlinearKernel`: the case of a nonlinear function of
  the input with Gaussian noise.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Theorem 1 and Eq. (152).
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

namespace IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {C m M : Y → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : ℝ}
  (hf : IsRegularOutputChannel ν f C m M)
include hf

/-- **Small changes of the variances at the ends of the interpolation.** The starting point
`(a₀, b₀)` in `[s, 2 s] ^ 2` and the additional noise of variance `3 s` change the free entropy per
coordinate by at most a constant times `s`, uniformly in the size. -/
private theorem exists_forall_abs_glm_shift_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A) {R : ℝ}
    (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧ ∀ (κ ι : Type*) [Fintype κ] [Fintype ι] [Nonempty ι],
      (Fintype.card κ : ℝ) ≤ A * Fintype.card ι → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ a₀ ∈ Icc s (2 * s),
      ∀ b₀ ∈ Icc s (2 * s), ∀ φ x r e : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 → 0 ≤ x → r ∈ Icc 0 R →
      0 ≤ e → |(Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f φ √(a₀ + x) √(b₀ + r)
          √(e + 3 * s - a₀) - (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f φ √x √r √e| ≤
        L * s := by
  obtain ⟨L, hL0, hL⟩ := hf.exists_forall_abs_glmSideFreeEntropy_sub_le hB hA
    (by positivity : 0 ≤ R + 2)
  refine ⟨7 * L, by positivity,
    fun κ ι _ _ _ hκ s hs a₀ ha₀ b₀ hb₀ φ x r e hφ hx hr he => ?_⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hs0 := hs.1
  have ha0 := hs0.le.trans ha₀.1
  have hb0 := hs0.le.trans hb₀.1
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
  refine (hL κ ι hκ φ hφ x (a₀ + x) r (b₀ + r) e (e + 3 * s - a₀) hx (by positivity)
    ⟨hr.1, hr.2.trans (by linarith)⟩ ⟨add_nonneg hb0 hr.1, by linarith [hb₀.2, hr.2, hs.2]⟩
    he (by linarith [ha₀.2])).trans (mul_le_mul_of_nonneg_left ?_ hn.le)
  have h3 : a₀ + x + (e + 3 * s - a₀) - (x + e) = 3 * s := by ring
  simp only [add_sub_cancel_right, h3, abs_of_nonneg ha0, abs_of_nonneg hb0,
    abs_of_pos (by positivity : 0 < 3 * s)]
  have h4 := mul_le_mul_of_nonneg_left (by linarith [ha₀.2, hb₀.2] : a₀ + b₀ + 3 * s ≤ 7 * s) hL0
  linarith

/-- **The free entropy per coordinate without a design** is the one of a product of scalar
channels. The total variance of the noise is `ρ`, and the part of variance `x` is known. -/
private theorem inv_mul_glmSideFreeEntropy_zero (κ ι : Type*) [Fintype κ] [Fintype ι] [Nonempty ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {ρ x r : ℝ} (hx : x ∈ Icc 0 ρ) (hr : 0 ≤ r) :
    (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f 0 √x √r √(ρ - x) =
      Fintype.card κ / Fintype.card ι * outputFreeEntropy ν f ρ x +
        scalarChannelFreeEntropy μ r := by
  have h := integral_integral_mul_log_glm_zero (κ := κ) (ι := ι) (ν := ν) hB
    hf.measurable_density hf.lower_pos hf.mem_Icc hf.integral_eq_one hf.integrable_upper
    hf.integrable_mul_log (c := √x) (σ := √(ρ - x)) (sqrt_nonneg r)
  simp only [← glmSideFreeEntropy_def, sq_sqrt hx.1, sq_sqrt (sub_nonneg.2 hx.2), sq_sqrt hr,
    add_sub_cancel] at h
  rw [h]
  field_simp

/-- **The generalized linear model without a side channel** is the case in which both noises and the
side channel have the strength zero. -/
theorem glmSideFreeEntropy_inv_sqrt_card (κ ι : Type*) [Fintype κ] [Fintype ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    glmSideFreeEntropy κ ι μ ν f (√(Fintype.card ι))⁻¹ 0 0 0 = glmFreeEntropy κ ι μ ν f := by
  rw [glmSideFreeEntropy_def]
  exact integral_integral_mul_log_glm_design hB hf.measurable_density
    (fun y => (hf.hasLogBoundedDerivs y).contDiff.continuous) hf.lower_pos hf.mem_Icc
    (integrable_glm_bounds hf.measurable_derivBound hf.measurable_upper hf.derivBound_nonneg
      (fun y => (hf.upper_pos y).le) hf.integrable_sq_mul).2.2.2

/-- **The ends of the interpolation.** For a small `s` the free entropy per coordinate at the time
`0` is close to the one of the original model, and at the time `1` it is close to the one of the
product of scalar channels, for all starting points in `[s, 2 s]`. -/
private theorem exists_forall_abs_glm_end_values_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A)
    {R Γ δ : ℝ} (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hδ : 0 < δ) : ∃ s > 0, ∀ (κ ι : Type*)
      [Fintype κ] [Fintype ι] [Nonempty ι], (Fintype.card κ : ℝ) ≤ A * Fintype.card ι → ∀ α : ℝ,
      |Fintype.card κ / Fintype.card ι - α| ≤ s → ∀ γ ∈ Icc 0 Γ, ∀ a₀ ∈ Icc s (2 * s),
      ∀ b₀ ∈ Icc s (2 * s),
      |(Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f √((1 - 0) / Fintype.card ι) √a₀
          √(γ + b₀) √((∫ x, x ^ 2 ∂μ) * 0 + 3 * s - a₀) -
        (Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f (√(Fintype.card ι))⁻¹ 0 √γ 0| ≤ δ ∧
      ∀ x ∈ Icc 0 (∫ x, x ^ 2 ∂μ), ∀ r ∈ Icc 0 R,
        |(Fintype.card ι : ℝ)⁻¹ * glmSideFreeEntropy κ ι μ ν f √((1 - 1) / Fintype.card ι)
            √(a₀ + x) √(γ + (b₀ + r)) √((∫ x, x ^ 2 ∂μ) * 1 + 3 * s - (a₀ + x)) -
          (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) x + scalarChannelFreeEntropy μ (γ + r))| ≤
            δ := by
  obtain ⟨L, hL0, hL⟩ := hf.exists_forall_abs_glm_shift_sub_le hB hA (add_nonneg hΓ hR)
  obtain ⟨W, hW0, hW⟩ := hf.exists_forall_abs_outputFreeEntropy_le (∫ x, x ^ 2 ∂μ)
  generalize ∫ x, x ^ 2 ∂μ = ρ at hW ⊢
  have hs : 0 < min 1 (δ / (L + W + 1)) := lt_min one_pos (by positivity)
  refine ⟨_, hs, fun κ ι _ _ _ hκ α hα γ hγ a₀ ha₀ b₀ hb₀ => ?_⟩
  have hs1 := min_le_left 1 (δ / (L + W + 1))
  have hsδ : (L + W + 1) * min 1 (δ / (L + W + 1)) ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  generalize min 1 (δ / (L + W + 1)) = s at hs hs1 hsδ hα ha₀ hb₀ ⊢
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hWs := mul_nonneg hW0 hs.le
  have hkey := hL κ ι hκ s ⟨hs, hs1⟩ a₀ ha₀ b₀ hb₀
  constructor
  · have h := hkey (√(Fintype.card ι))⁻¹ 0 γ 0
      (by rw [inv_pow, sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']) le_rfl
      ⟨hγ.1, hγ.2.trans (le_add_of_nonneg_right hR)⟩ le_rfl
    simp only [add_zero, sqrt_zero] at h
    simp only [sub_zero, one_div, sqrt_inv, mul_zero, add_comm γ]
    exact h.trans (by linarith)
  · intro x hx r hr
    have h := hkey 0 x (γ + r) (ρ - x) (by simp) hx.1
      ⟨add_nonneg hγ.1 hr.1, add_le_add hγ.2 hr.2⟩ (sub_nonneg.2 hx.2)
    rw [hf.inv_mul_glmSideFreeEntropy_zero κ ι hB hx (add_nonneg hγ.1 hr.1)] at h
    have h3 : |Fintype.card κ / Fintype.card ι * outputFreeEntropy ν f ρ x -
        α * outputFreeEntropy ν f ρ x| ≤ W * s := by
      rw [← sub_mul, abs_mul, mul_comm W s]
      exact mul_le_mul hα (hW x hx) (abs_nonneg _) hs.le
    have h4 : ρ * 1 + 3 * s - (a₀ + x) = ρ - x + 3 * s - a₀ := by ring
    simp only [h4, sub_self, zero_div, sqrt_zero, add_left_comm γ]
    refine (abs_sub_le _ _ _).trans ((add_le_add h ?_).trans (by linarith : L * s + W * s ≤ δ))
    rwa [add_sub_add_right_eq_sub]

/-- **The error function of the interpolation.** The derivative of the free entropy per coordinate
along the paths of the interpolation is `r * q / 2` up to an error `e s i θ`, where `q` is the mean
overlap. The integral of this error over the starting points tends to zero for every `s > 0`. -/
private theorem exists_glm_interpolation_error {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, DecidableEq (κ i)]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A) {R Γ : ℝ} (hR : 0 ≤ R)
    {γ : T → ℝ} (hγ : ∀ᶠ i in l, γ i ∈ Icc 0 Γ)
    (hκ : ∀ᶠ i in l, (Fintype.card (κ i) : ℝ) ≤ A * Fintype.card (ι i))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    ∃ e : ℝ → T → ℝ × ℝ × ℝ → ℝ, (∀ s i, Measurable (e s i)) ∧ (∀ s i θ, 0 ≤ e s i θ) ∧
      (∀ s > 0, ∀ᶠ i in l, ∀ θ ∈ adaptiveRegion s (∫ x, x ^ 2 ∂μ) R, ∀ r ∈ Icc 0 R,
        |(Fintype.card (ι i) : ℝ)⁻¹ * ∫ y : κ i → Y, ∫ g : (κ i × ι i) ⊕ κ i ⊕ ι i → ℝ,
          glmEntropyDeriv μ (glmProductLikelihood f y) (-(2 * (Fintype.card (ι i) : ℝ))⁻¹)
            (glmMeanOverlap (κ i) (ι i) μ ν f √((1 - θ.1) / Fintype.card (ι i)) √θ.2.1
              √(γ i + θ.2.2) √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1) / 2) (r / 2)
            ((∫ x, x ^ 2 ∂μ - glmMeanOverlap (κ i) (ι i) μ ν f √((1 - θ.1) / Fintype.card (ι i))
              √θ.2.1 √(γ i + θ.2.2) √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1)) / 2)
            (glmParam √((1 - θ.1) / Fintype.card (ι i)) √θ.2.1 √(γ i + θ.2.2)
              √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1) g)
            ∂(Measure.pi fun _ => gaussianReal 0 1) ∂(Measure.pi fun _ => ν) -
          1 / 2 * r * glmMeanOverlap (κ i) (ι i) μ ν f √((1 - θ.1) / Fintype.card (ι i)) √θ.2.1
            √(γ i + θ.2.2) √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1)| ≤ e s i θ) ∧
      ∀ s > 0, ∀ η > 0, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1,
        ∫⁻ p in Icc s (2 * s + t * ∫ x, x ^ 2 ∂μ) ×ˢ Icc s (2 * s + t * R),
          ENNReal.ofReal (e s i (t, p)) ≤ ENNReal.ofReal η := by
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  choose K hK0 hK using fun s : ℝ =>
    hf.exists_forall_abs_glm_deriv_sub_le hB hA (abs_nonneg (Γ + (2 * s + R))) R
  have hφ (i : T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (Fintype.card (ι i) : ℝ) * √((1 - t) / Fintype.card (ι i)) ^ 2 ≤ 1 := by
    rw [sq_sqrt (div_nonneg (sub_nonneg.2 ht.2) (Nat.cast_nonneg _)),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith [ht.1]
  refine ⟨fun s i θ => K s * (√(glmOverlapVariance (κ i) (ι i) μ ν f
      √((1 - θ.1) / Fintype.card (ι i)) √θ.2.1 √(γ i + θ.2.2)
        √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1)) + √((Fintype.card (ι i) : ℝ)⁻¹)),
    fun s i => ((((hf.measurable_glmOverlapVariance (κ i) (ι i) hB).comp
      (f := fun θ : ℝ × ℝ × ℝ => (√((1 - θ.1) / Fintype.card (ι i)), √θ.2.1, √(γ i + θ.2.2),
        √((∫ x, x ^ 2 ∂μ) * θ.1 + 3 * s - θ.2.1))) (by fun_prop)).sqrt).add_const _).const_mul _,
    fun s i θ => mul_nonneg (hK0 s) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),
    fun s hs => (hκ.and hγ).mono fun i hi θ hθ r hr =>
      hK s (κ i) (ι i) hi.1 _ _ _ _ r (hφ i hθ.1) ?_ hr,
    fun s hs η hη => ?_⟩
  · rw [sq_sqrt (add_nonneg hi.2.1 (hs.le.trans hθ.2.2.1))]
    exact (add_le_add hi.2.2 (hθ.2.2.2.trans
      (by linarith [mul_le_of_le_one_left hR hθ.1.2]))).trans (le_abs_self _)
  · obtain ⟨n₀, hn₀⟩ := hf.exists_forall_setLIntegral_glm_error_le hB hA hs Γ
      (2 * s + ∫ x, x ^ 2 ∂μ) (2 * s + R) (hK0 s) hη
    filter_upwards [hκ, hγ, hcard.eventually_ge_atTop n₀] with i hi hγi hn t ht
    refine (lintegral_mono_set (Set.prod_mono (Icc_subset_Icc_right ?_)
      (Icc_subset_Icc_right ?_))).trans (hn₀ (κ i) (ι i) hn hi _ (hφ i ht) _ hγi
        (fun a => √((∫ x, x ^ 2 ∂μ) * t + 3 * s - a)) (by fun_prop))
    · linarith [mul_le_of_le_one_left hρ ht.2]
    · linarith [mul_le_of_le_one_left hR ht.2]

/-- **The replica-symmetric formula for generalized linear models with a side channel.** Let the
output channel be regular and the prior bounded. Every coordinate of the signal is also observed
through a scalar Gaussian channel with the signal-to-noise ratio `γ i ∈ [0, Γ]`. If the number of
coordinates of the signal tends to infinity and the number of observations per coordinate minus
`α i ∈ [0, A]` tends to zero, then the difference between the free entropy per coordinate and the
replica-symmetric formula for `α i` and `γ i` tends to zero. Since `γ i` may depend on `i`, the
convergence is uniform in `γ ∈ [0, Γ]`. -/
theorem tendsto_glmSideFreeEntropy_sub {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {Γ : ℝ} {α γ : T → ℝ} (hα : ∀ᶠ i in l, α i ∈ Icc 0 A) (hγ : ∀ᶠ i in l, γ i ∈ Icc 0 Γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν f
      (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 - glmSideRSFreeEntropy μ ν f (α i) (γ i)) l (𝓝 0) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hA : 0 ≤ A := hα.exists.elim fun i hi => hi.1.trans hi.2
  have hΓ : 0 ≤ Γ := hγ.exists.elim fun i hi => hi.1.trans hi.2
  have hκ : ∀ᶠ i in l, (Fintype.card (κ i) : ℝ) ≤ (A + 1) * Fintype.card (ι i) := by
    filter_upwards [hα, hlim.eventually_le_const one_pos] with i h1 h2
    exact (div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 (by linarith [h1.2])
  have h2 : Integrable (fun x => x ^ 2) μ :=
    .of_bound (by fun_prop) (B ^ 2) (hB.mono fun x hx => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  obtain ⟨R, hR⟩ : ∃ R, R = A * ∫ y, C y ^ 2 * M y ∂ν := ⟨_, rfl⟩
  have hS := hf.integral_sq_mul_div_two_nonneg
  have hR0 : 0 ≤ R := hR ▸ mul_nonneg hA (by linarith)
  choose! a ha ha' using fun (x : ℝ) (hx : x ∈ Icc 0 (∫ x, x ^ 2 ∂μ)) =>
    hf.exists_supporting_slope_outputFreeEntropy hx
  obtain ⟨e, he, he0, herr, hη⟩ := hf.exists_glm_interpolation_error hB
    (by linarith : 0 ≤ A + 1) hR0 hγ hκ hcard
  have key := tendsto_sub_iSup_iInf_of_isAdaptiveInterpolation (l := l) (c := fun _ => 1 / 2)
    (F := fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν f
      (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0)
    (A := fun i x => α i * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) x) (a := fun i x => α i * a x)
    (B := fun i r => scalarChannelFreeEntropy μ (γ i + r)) hR0 (fun _ => by norm_num)
    (fun s hs => hγ.mono fun i hi => hf.isAdaptiveInterpolation_glm hB R hs hi.1) he he0 herr hη
    (fun δ hδ => by
      obtain ⟨s, hs, h⟩ := hf.exists_forall_abs_glm_end_values_sub_le hB
        (by linarith : 0 ≤ A + 1) hR0 hΓ hδ
      refine ⟨s, hs, ?_⟩
      filter_upwards [hκ, hγ, ((tendsto_zero_iff_abs_tendsto_zero _).1 hlim).eventually_le_const hs]
        with i hi hγi hi' a₀ ha₀ b₀ hb₀
      exact h (κ i) (ι i) hi (α i) hi' (γ i) hγi a₀ ha₀ b₀ hb₀)
    (hα.mono fun i hi x hx y hy => by
      linarith [mul_le_mul_of_nonneg_left (ha' x hx y hy) hi.1])
    (hα.mono fun i hi x hx => ⟨mul_nonneg hi.1 (ha x hx).1,
      (mul_le_mul hi.2 (ha x hx).2 (ha x hx).1 hA).trans_eq (by rw [hR]; ring)⟩)
    (hγ.mono fun i hi => LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simpa only [dist_add_left] using (lipschitzOnWith_scalarChannelFreeEntropy h2).dist_le_mul
        (γ i + x) (add_nonneg hi.1 hx.1) (γ i + y) (add_nonneg hi.1 hy.1))
  refine key.congr' ((hα.and hγ).mono fun i ⟨hi, hγi⟩ => ?_)
  beta_reduce
  rw [hf.glmSideRSFreeEntropy_eq_iSup_Icc h2 hi.1 hγi.1
    ((mul_le_mul_of_nonneg_right hi.2 (by linarith)).trans_eq hR.symm)]

/-- **The replica-symmetric formula for generalized linear models.** Let the output channel be
regular and the prior bounded. If the number of coordinates of the signal tends to infinity and the
number of observations per coordinate minus `α i ∈ [0, A]` tends to zero, then the difference
between the free entropy per coordinate and the replica-symmetric formula for `α i` tends to zero.
Both `α i = α` and the actual ratio are allowed. -/
theorem tendsto_glmFreeEntropy_sub {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {α : T → ℝ} (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ ν f -
      glmRSFreeEntropy μ ν f (α i)) l (𝓝 0) := by
  simpa only [sqrt_zero, hf.glmSideFreeEntropy_inv_sqrt_card _ _ hB, glmSideRSFreeEntropy_zero]
    using hf.tendsto_glmSideFreeEntropy_sub (Γ := 0) (γ := fun _ => 0) hB hα
      (.of_forall fun _ => ⟨le_rfl, le_rfl⟩) hlim hcard

/-- **The limit of the free entropy of a generalized linear model with a side channel.** Let the
output channel be regular and the prior bounded. Every coordinate of the signal is also observed
through a scalar Gaussian channel with the signal-to-noise ratio `γ ≥ 0`. If the number of
coordinates of the signal tends to infinity and the number of observations per coordinate tends to
`α`, then the free entropy per coordinate tends to the replica-symmetric formula. -/
theorem tendsto_glmSideFreeEntropy {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {α γ : ℝ} (hγ : 0 ≤ γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν f
      (√(Fintype.card (ι i)))⁻¹ 0 √γ 0) l (𝓝 (glmSideRSFreeEntropy μ ν f α γ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  refine tendsto_sub_nhds_zero_iff.1 (hf.tendsto_glmSideFreeEntropy_sub (A := α) (Γ := γ) hB
    (.of_forall fun _ => ⟨hα, le_rfl⟩) (.of_forall fun _ => ⟨hγ, le_rfl⟩) ?_ hcard)
  simpa using hlim.sub_const α

/-- **The limit of the free entropy of a generalized linear model.** Let the output channel be
regular and the prior bounded. If the number of coordinates of the signal tends to infinity and the
number of observations per coordinate tends to `α`, then the free entropy per coordinate tends to
the replica-symmetric formula. -/
theorem tendsto_glmFreeEntropy {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {α : ℝ} (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ ν f) l
      (𝓝 (glmRSFreeEntropy μ ν f α)) := by
  simpa only [sqrt_zero, hf.glmSideFreeEntropy_inv_sqrt_card _ _ hB, glmSideRSFreeEntropy_zero]
    using hf.tendsto_glmSideFreeEntropy hB le_rfl hlim hcard

end IsRegularOutputChannel

/-- **The replica-symmetric formula for a nonlinear output with Gaussian noise.** The observations
are `φ (s, a) + z`, where `s` is the normalized product of a row of the design with the signal, the
variable `a` has the law `P`, and `z` is standard Gaussian. The function `φ` is bounded, and its
first two derivatives in `s` are continuous and bounded. -/
theorem tendsto_glmFreeEntropy_nonlinearKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → Ω → ℝ}
    {B B₀ B' : ℝ} (hφ : Measurable (Function.uncurry φ)) (hB₀ : ∀ s a, |φ s a| ≤ B₀)
    (hc : ∀ a, ContDiff ℝ 2 fun s => φ s a) (h1 : ∀ s a, |deriv (fun s => φ s a) s| ≤ B')
    (h2 : ∀ s a, |deriv (deriv fun s => φ s a) s| ≤ B') {T : Type*} {l : Filter T}
    {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {α : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P φ)) l
        (𝓝 (glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P φ) α)) := by
  obtain ⟨C, m, M, hf⟩ := exists_isRegularOutputChannel_nonlinearKernel (P := P) hφ hB₀ hc h1 h2
  exact hf.tendsto_glmFreeEntropy hB hlim hcard

end ProbabilityTheory
