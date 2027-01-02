/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionSplit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# The free entropy of the output channel of a generalized linear model

A generalized linear model observes `Y` with the conditional density `f y S` given a Gaussian input
`S`, relative to a reference measure `ν`. After the interpolation of the replica method the input of
one output is `S = V + W` with independent Gaussian variables `V` and `W` of variances `q` and
`c - q`, where `V` is known. The free entropy of this channel is
`Ψ q = ∫ E[U y * log (U y)] dν(y)`, where `U y = E[f y (V + W) | V]`. This file proves that `Ψ` is
nondecreasing, convex and Lipschitz on `[0, c]`. The proofs of monotonicity and convexity compare
the information of independent parts of `S`, and use no regularity of the channel.

## Main results

* `ProbabilityTheory.outputFreeEntropy`: the function `Ψ`.
* `ProbabilityTheory.convexOn_outputFreeEntropy`, `ProbabilityTheory.monotoneOn_outputFreeEntropy`,
  `ProbabilityTheory.outputFreeEntropy_sub_le`: the three properties for a general channel.
* `ProbabilityTheory.nonlinearKernel`: the channel `Y = φ (S, A) + Z` with standard Gaussian noise
  `Z` and a random parameter `A`, relative to the law of `Z`.
* `ProbabilityTheory.exists_outputFreeEntropy_nonlinearKernel_bounds`: the three properties for
  this channel, if `φ` is bounded and Lipschitz in its first argument.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, arXiv:1708.03395, Propositions 18
  and 19. There the convexity is proved by two differentiations and an approximation.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {m M : Y → ℝ} {c : ℝ}

/-- The free entropy of a channel with density `f y s` at the output `y` for the input `s`, relative
to the measure `ν`. The input is centred Gaussian with variance `c`, and a part of it with variance
`q` is known. -/
noncomputable def outputFreeEntropy (ν : Measure Y) (f : Y → ℝ → ℝ) (c q : ℝ) : ℝ :=
  ∫ y, splitIntegral (fun x => x * log x) (f y) (gaussianReal 0 q.toNNReal)
    (gaussianReal 0 (c - q).toNNReal) ∂ν

theorem outputFreeEntropy_def (ν : Measure Y) (f : Y → ℝ → ℝ) (c q : ℝ) :
    outputFreeEntropy ν f c q = ∫ y, splitIntegral (fun x => x * log x) (f y)
      (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal) ∂ν := (rfl)

/-- The mean of `J (E[h (V + W) | V])` for two independent Gaussian variables `V` and `W`, in terms
of standard Gaussian variables. -/
theorem splitIntegral_gaussianReal_sq {J h : ℝ → ℝ} (hJ : Measurable J) (hh : Measurable h)
    (c σ : ℝ) :
    splitIntegral J h (gaussianReal 0 (c ^ 2).toNNReal) (gaussianReal 0 (σ ^ 2).toNNReal) =
      ∫ v, J (∫ w, h (c * v + σ * w) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have h1 (a : ℝ) : gaussianReal 0 (a ^ 2).toNNReal = (gaussianReal 0 1).map (a * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg a)
  have h2 (v : ℝ) : ∫ w, h (v + w) ∂(gaussianReal 0 1).map (σ * ·) =
      ∫ w, h (v + σ * w) ∂gaussianReal 0 1 :=
    integral_map (by fun_prop) (hh.comp (measurable_const_add v)).aestronglyMeasurable
  have h3 : Measurable fun v => ∫ w, h (v + σ * w) ∂gaussianReal 0 1 :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => h (p.1 + σ * p.2))
      (hh.comp (by fun_prop)).stronglyMeasurable).measurable
  rw [h1, h1]
  simp only [splitIntegral_def, h2]
  exact integral_map (by fun_prop) (hJ.comp h3).aestronglyMeasurable

/-- **The free entropy of the output channel for standard Gaussian variables.** The known part of
the input is `c * v`, and the hidden part is `σ * w`. -/
theorem outputFreeEntropy_add_sq {f : Y → ℝ → ℝ} (hfm : ∀ y, Measurable (f y)) (c σ : ℝ) :
    outputFreeEntropy ν f (c ^ 2 + σ ^ 2) (c ^ 2) =
      ∫ y, ∫ v, (∫ w, f y (c * v + σ * w) ∂gaussianReal 0 1) *
        log (∫ w, f y (c * v + σ * w) ∂gaussianReal 0 1) ∂gaussianReal 0 1 ∂ν := by
  simp only [outputFreeEntropy_def, add_sub_cancel_left,
    splitIntegral_gaussianReal_sq (J := fun x => x * log x) (by fun_prop) (hfm _)]

private theorem gaussianReal_zero_conv (s t : ℝ≥0) :
    gaussianReal 0 s ∗ gaussianReal 0 t = gaussianReal 0 (s + t) := by
  rw [gaussianReal_conv_gaussianReal, add_zero]

/-- **The free entropy of the output channel is convex in the variance of the known part.** -/
theorem convexOn_outputFreeEntropy (hf : ∀ y, Measurable (f y)) (hm : ∀ y, 0 ≤ m y)
    (hb : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hi : ∀ q ∈ Icc 0 c, Integrable (fun y => splitIntegral (fun x => x * log x) (f y)
      (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)) ν) :
    ConvexOn ℝ (Icc 0 c) (outputFreeEntropy ν f c) :=
  integral_convexOn_of_integrand_ae (convex_Icc 0 c) (.of_forall fun y =>
    convexOn_splitIntegral gaussianReal_zero_conv hasJointlyConvexBregman_mul_log (hf y)
      isCompact_Icc (convex_Icc _ _) (fun _ hx => (hm y).trans hx.1) (hb y)) fun q hq => hi q hq

/-- The free entropy of the output channel is nondecreasing in the variance of the known part. -/
theorem monotoneOn_outputFreeEntropy (hf : ∀ y, Measurable (f y)) (hm : ∀ y, 0 ≤ m y)
    (hb : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hi : ∀ q ∈ Icc 0 c, Integrable (fun y => splitIntegral (fun x => x * log x) (f y)
      (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)) ν) :
    MonotoneOn (outputFreeEntropy ν f c) (Icc 0 c) := fun x hx y hy hxy =>
  integral_mono (hi x hx) (hi y hy) fun z =>
    monotoneOn_splitIntegral gaussianReal_zero_conv (hf z) isCompact_Icc (hb z)
      (convexOn_mul_log.subset (fun _ h => (hm z).trans h.1) (convex_Icc _ _))
      continuous_mul_log.continuousOn hx hy hxy

/-- **The free entropy of the output channel is Lipschitz** if the densities are Lipschitz in the
input, with the constant `∫ L y ^ 2 / m y dν(y)`. -/
theorem outputFreeEntropy_sub_le {L : Y → ℝ≥0} (hf : ∀ y, LipschitzWith (L y) (f y))
    (hm : ∀ y, 0 < m y) (hb : ∀ y s, f y s ∈ Icc (m y) (M y))
    (hi : ∀ q ∈ Icc 0 c, Integrable (fun y => splitIntegral (fun x => x * log x) (f y)
      (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)) ν)
    (hL : Integrable (fun y => (L y : ℝ) ^ 2 / m y) ν) {x y : ℝ} (hx : x ∈ Icc 0 c)
    (hy : y ∈ Icc 0 c) (hxy : x ≤ y) :
    outputFreeEntropy ν f c y - outputFreeEntropy ν f c x ≤
      (∫ z, (L z : ℝ) ^ 2 / m z ∂ν) * (y - x) := by
  have hsq : MemLp id 2 (gaussianReal 0 (y - x).toNNReal) := memLp_id_gaussianReal 2
  have hvar : ∫ u, ‖u‖ ^ 2 ∂gaussianReal 0 (y - x).toNNReal = y - x := by
    have h := variance_id_gaussianReal (μ := 0) (v := (y - x).toNNReal)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp),
      Real.coe_toNNReal _ (sub_nonneg.2 hxy)] at h
    simpa using h
  rw [outputFreeEntropy_def, outputFreeEntropy_def, ← integral_sub (hi y hy) (hi x hx),
    ← integral_mul_const]
  refine integral_mono ((hi y hy).sub (hi x hx)) (hL.mul_const _) fun z => ?_
  have h := splitIntegral_mul_log_conv_sub_le (κ := gaussianReal 0 x.toNNReal)
    (δ := gaussianReal 0 (y - x).toNNReal) (ρ := gaussianReal 0 (c - y).toNNReal) (hf z) (hm z)
    (hb z) (by simpa using hsq.integrable_sq)
  simp only [gaussianReal_zero_conv] at h
  rw [hvar, ← toNNReal_add (sub_nonneg.2 hxy) (sub_nonneg.2 hy.2),
    ← toNNReal_add hx.1 (sub_nonneg.2 hxy)] at h
  simpa using h

/-! ### The channel `Y = φ (S, A) + Z` -/

section Nonlinear

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {φ : ℝ → A → ℝ} {B : ℝ}

/-- The density of `φ (s, A) + Z` relative to the law of the standard Gaussian variable `Z`, if `A`
has the law `P`. -/
noncomputable def nonlinearKernel (P : Measure A) (φ : ℝ → A → ℝ) (y s : ℝ) : ℝ :=
  ∫ a, exp (y * φ s a - φ s a ^ 2 / 2) ∂P

theorem nonlinearKernel_def (P : Measure A) (φ : ℝ → A → ℝ) (y s : ℝ) :
    nonlinearKernel P φ y s = ∫ a, exp (y * φ s a - φ s a ^ 2 / 2) ∂P := (rfl)

private theorem exponent_mem_Icc {y t : ℝ} (ht : |t| ≤ B) :
    y * t - t ^ 2 / 2 ∈ Icc (-(B * |y| + B ^ 2 / 2)) (B * |y|) := by
  have h1 : |y * t| ≤ B * |y| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg y)
  have h2 : t ^ 2 ≤ B ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
  exact ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2, sq_nonneg t]⟩

/-- The integrand in the definition of `nonlinearKernel` is integrable. -/
theorem integrable_nonlinearKernel (hφ : Measurable (Function.uncurry φ))
    (hB : ∀ s a, |φ s a| ≤ B) (y s : ℝ) :
    Integrable (fun a => exp (y * φ s a - φ s a ^ 2 / 2)) P := by
  have h : Measurable (φ s) := hφ.comp measurable_prodMk_left
  exact .of_mem_Icc _ _ (by fun_prop) (.of_forall fun a =>
    ⟨exp_le_exp.2 (exponent_mem_Icc (hB s a)).1, exp_le_exp.2 (exponent_mem_Icc (hB s a)).2⟩)

theorem nonlinearKernel_mem_Icc (hφ : Measurable (Function.uncurry φ)) (hB : ∀ s a, |φ s a| ≤ B)
    (y s : ℝ) : nonlinearKernel P φ y s ∈
      Icc (exp (-(B * |y| + B ^ 2 / 2))) (exp (B * |y|)) :=
  (convex_Icc _ _).integral_mem isClosed_Icc (.of_forall fun a =>
    ⟨exp_le_exp.2 (exponent_mem_Icc (hB s a)).1, exp_le_exp.2 (exponent_mem_Icc (hB s a)).2⟩)
    (integrable_nonlinearKernel hφ hB y s)

theorem measurable_nonlinearKernel (hφ : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry (nonlinearKernel P φ)) := by
  have h : Measurable fun p : (ℝ × ℝ) × A => φ p.1.2 p.2 :=
    hφ.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := P)
    (f := fun p : (ℝ × ℝ) × A => exp (p.1.1 * φ p.1.2 p.2 - φ p.1.2 p.2 ^ 2 / 2))
    (by fun_prop : Measurable _).stronglyMeasurable).measurable

theorem lipschitzWith_nonlinearKernel {L : ℝ≥0} (hφ : Measurable (Function.uncurry φ))
    (hB : ∀ s a, |φ s a| ≤ B) (hL : ∀ a, LipschitzWith L fun s => φ s a) (y : ℝ) :
    LipschitzWith (exp (B * |y|) * (L * (|y| + |B|))).toNNReal (nonlinearKernel P φ y) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h := integral_sub (integrable_nonlinearKernel (P := P) hφ hB y s)
    (integrable_nonlinearKernel hφ hB y t)
  rw [coe_toNNReal _ (by positivity), dist_eq_norm]
  simp only [nonlinearKernel_def, ← h]
  refine (norm_integral_le_of_norm_le_const (C := exp (B * |y|) * (L * (|y| + |B|)) * dist s t)
    (.of_forall fun a => ?_)).trans_eq (by simp)
  refine (abs_exp_sub_exp_le (exponent_mem_Icc (hB s a)).2 (exponent_mem_Icc (hB t a)).2).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have e : y * φ s a - φ s a ^ 2 / 2 - (y * φ t a - φ t a ^ 2 / 2) =
      (φ s a - φ t a) * (y - (φ s a + φ t a) / 2) := by ring
  have h1 : |y - (φ s a + φ t a) / 2| ≤ |y| + |B| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ((?_ : _ ≤ B).trans (le_abs_self B)))
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_add_le (φ s a) (φ t a), hB s a, hB t a]
  rw [e, abs_mul, mul_right_comm]
  exact mul_le_mul ((hL a).dist_le_mul s t) h1 (abs_nonneg _) (by positivity)

/-- The split integral of the kernel is integrable in the output. -/
theorem integrable_splitIntegral_nonlinearKernel (hφ : Measurable (Function.uncurry φ))
    (hB : ∀ s a, |φ s a| ≤ B) (κ ρ : Measure ℝ) [IsProbabilityMeasure κ]
    [IsProbabilityMeasure ρ] :
    Integrable (fun y => splitIntegral (fun x => x * log x) (nonlinearKernel P φ y) κ ρ)
      (gaussianReal 0 1) := by
  have hk := measurable_nonlinearKernel (P := P) hφ
  have hU : Measurable fun p : ℝ × ℝ => ∫ w, nonlinearKernel P φ p.1 (p.2 + w) ∂ρ :=
    (StronglyMeasurable.integral_prod_right' (ν := ρ)
      (f := fun p : (ℝ × ℝ) × ℝ => nonlinearKernel P φ p.1.1 (p.1.2 + p.2))
      (hk.comp (g := Function.uncurry (nonlinearKernel P φ))
        (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) (by fun_prop)).stronglyMeasurable
      ).measurable
  have hm : Measurable fun y =>
      splitIntegral (fun x => x * log x) (nonlinearKernel P φ y) κ ρ :=
    (StronglyMeasurable.integral_prod_right' (ν := κ) (f := fun p : ℝ × ℝ =>
      (∫ w, nonlinearKernel P φ p.1 (p.2 + w) ∂ρ) *
        log (∫ w, nonlinearKernel P φ p.1 (p.2 + w) ∂ρ))
      (hU.mul (measurable_log.comp hU)).stronglyMeasurable).measurable
  have hB0 : 0 ≤ B := by
    obtain ⟨a⟩ := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB 0 a)
  refine Integrable.mono' (g := fun y => exp (B * |y|) • (B * |y| + B ^ 2 / 2))
    (integrable_exp_mul_abs_smul_gaussianReal_of_norm_le_pow (C := B + B ^ 2 / 2) (k := 1)
      (by fun_prop) (.of_forall fun y => ?_) B) hm.aestronglyMeasurable (.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one]
    linarith [mul_nonneg (sq_nonneg B) (abs_nonneg y)]
  · refine (norm_integral_le_of_norm_le_const
      (C := exp (B * |y|) * (B * |y| + B ^ 2 / 2)) (.of_forall fun v => ?_)).trans_eq (by simp)
    have h := integral_comp_add_mem (ρ := ρ) (hk.comp measurable_prodMk_left) isCompact_Icc
      (convex_Icc _ _) (nonlinearKernel_mem_Icc (P := P) hφ hB y) v
    simp only [Function.comp_apply, Function.uncurry_apply_pair] at h
    have h0 := (exp_pos _).trans_le h.1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0]
    refine mul_le_mul h.2 (abs_le.2 ⟨(le_log_iff_exp_le h0).2 h.1, ?_⟩) (abs_nonneg _)
      (exp_pos _).le
    exact ((log_le_iff_le_exp h0).2 h.2).trans (by linarith [sq_nonneg B])

/-- **The free entropy of the output channel `Y = φ (S, A) + Z`** is convex, nondecreasing and
Lipschitz in the variance of the known part of the input. The Lipschitz constant does not depend on
the total variance `c`, the law of `A` is arbitrary, and `φ` is bounded and Lipschitz in the
input. -/
theorem exists_outputFreeEntropy_nonlinearKernel_bounds {L : ℝ≥0}
    (hφ : Measurable (Function.uncurry φ)) (hB : ∀ s a, |φ s a| ≤ B)
    (hL : ∀ a, LipschitzWith L fun s => φ s a) : ∃ K, 0 ≤ K ∧ ∀ c,
      ConvexOn ℝ (Icc 0 c) (outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ) c) ∧
      MonotoneOn (outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ) c) (Icc 0 c) ∧
      ∀ x ∈ Icc 0 c, ∀ y ∈ Icc 0 c, x ≤ y →
        outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ) c y -
          outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ) c x ≤ K * (y - x) := by
  have hf (y : ℝ) : Measurable (nonlinearKernel P φ y) :=
    (measurable_nonlinearKernel hφ).comp measurable_prodMk_left
  have hb := nonlinearKernel_mem_Icc (P := P) hφ hB
  have hm (y : ℝ) : 0 < exp (-(B * |y| + B ^ 2 / 2)) := exp_pos _
  have hLi : Integrable (fun y => ((exp (B * |y|) * (L * (|y| + |B|))).toNNReal : ℝ) ^ 2 /
      exp (-(B * |y| + B ^ 2 / 2))) (gaussianReal 0 1) := by
    refine (integrable_exp_mul_abs_smul_gaussianReal_of_norm_le_pow (m := 0) (v := 1)
      (g := fun y => exp (B ^ 2 / 2) * (L * (|y| + |B|)) ^ 2)
      (C := exp (B ^ 2 / 2) * (L * (1 + |B|)) ^ 2) (k := 2) (by fun_prop)
      (.of_forall fun y => ?_) (3 * B)).congr (.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, ← mul_pow]
      gcongr ?_ * ?_ ^ 2
      rw [mul_assoc]
      gcongr
      nlinarith [abs_nonneg y, abs_nonneg B, mul_nonneg (abs_nonneg y) (abs_nonneg B)]
    · dsimp only
      have h3 : exp (3 * B * |y|) = exp (B * |y|) ^ 3 := by
        rw [← exp_natCast_mul]
        push_cast
        ring_nf
      rw [coe_toNNReal _ (by positivity), exp_neg, div_inv_eq_mul, smul_eq_mul]
      simp only [h3, exp_add]
      ring
  refine ⟨∫ y, ((exp (B * |y|) * (L * (|y| + |B|))).toNNReal : ℝ) ^ 2 /
    exp (-(B * |y| + B ^ 2 / 2)) ∂gaussianReal 0 1,
    integral_nonneg fun y => div_nonneg (sq_nonneg _) (exp_pos _).le, fun c => ?_⟩
  have hi (q : ℝ) (_ : q ∈ Icc 0 c) := integrable_splitIntegral_nonlinearKernel (P := P) hφ hB
    (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)
  exact ⟨convexOn_outputFreeEntropy hf (fun y => (hm y).le) hb hi,
    monotoneOn_outputFreeEntropy hf (fun y => (hm y).le) hb hi,
    fun x hx y hy hxy =>
      outputFreeEntropy_sub_le (lipschitzWith_nonlinearKernel hφ hB hL) hm hb hi hLi hx hy hxy⟩

end Nonlinear

/-- **The free entropy of an output channel as a mean log-likelihood.** The observation `y` belongs
to the field `Z`. A second field `√q (√q Z + √(1 - q) X) + √(1 - q) W` has the covariance `q` with
`Z`. The mean over `Z`, `y` and `X` of the logarithm of the density averaged over `W` is the free
entropy of the channel at `q`. -/
theorem integral_integral_mul_log_integral_eq_outputFreeEntropy {C q : ℝ}
    [IsFiniteMeasure ν] {p : Y → ℝ → ℝ} (hpm : Measurable (Function.uncurry p))
    (hp0 : ∀ y s, 0 < p y s) (hC : ∀ y s, |log (p y s)| ≤ C) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∫ z, ∫ y, p y z * ∫ x, log (∫ w, p y (√q * (√q * z + √(1 - q) * x) + √(1 - q) * w)
      ∂gaussianReal 0 1) ∂gaussianReal 0 1 ∂ν ∂gaussianReal 0 1 = outputFreeEntropy ν p 1 q := by
  set γ := gaussianReal 0 1
  have hsq : √q ^ 2 + √(1 - q) ^ 2 = 1 := by
    rw [sq_sqrt hq.1, sq_sqrt (sub_nonneg.2 hq.2)]; ring
  obtain ⟨L, hL⟩ : ∃ L : Y → ℝ → ℝ, ∀ y v, log (∫ w, p y (√q * v + √(1 - q) * w) ∂γ) = L y v :=
    ⟨_, fun _ _ => rfl⟩
  have hpe (y : Y) (s : ℝ) : |p y s| ≤ exp C := by
    rw [abs_of_pos (hp0 y s), ← log_le_iff_le_exp (hp0 y s)]
    exact (le_abs_self _).trans (hC y s)
  have hLm : Measurable (Function.uncurry L) := by
    have h : Measurable fun x : (Y × ℝ) × ℝ => p x.1.1 (√q * x.1.2 + √(1 - q) * x.2) :=
      hpm.comp (f := fun x : (Y × ℝ) × ℝ => (x.1.1, √q * x.1.2 + √(1 - q) * x.2)) (by fun_prop)
    exact (funext fun x => (hL x.1 x.2).symm : Function.uncurry L = _) ▸
      (h.integral_prod_right' (ν := γ)).log
  have hLb (y : Y) (v : ℝ) : |L y v| ≤ C := by
    rw [← hL]
    have h := abs_log_integral_exp_le_of_ae_abs_le (μ := γ)
      (f := fun w => log (p y (√q * v + √(1 - q) * w)))
      (((hpm.of_uncurry_left (x := y)).comp (by fun_prop)).log).aemeasurable
      (.of_forall fun w => hC _ _)
    simpa only [exp_log (hp0 _ _)] using h
  have h1 := outputFreeEntropy_add_sq (ν := ν) (fun y => hpm.of_uncurry_left (x := y)) √q √(1 - q)
  rw [hsq, sq_sqrt hq.1] at h1
  rw [h1]
  have hKm : Measurable fun u : (ℝ × Y) × ℝ =>
      p u.1.2 u.1.1 * L u.1.2 (√q * u.1.1 + √(1 - q) * u.2) :=
    (hpm.comp (f := fun u : (ℝ × Y) × ℝ => (u.1.2, u.1.1)) (by fun_prop)).mul
      (hLm.comp (f := fun u : (ℝ × Y) × ℝ => (u.1.2, √q * u.1.1 + √(1 - q) * u.2)) (by fun_prop))
  have hKb (y : Y) (z v : ℝ) : ‖p y z * L y v‖ ≤ exp C * C := by
    rw [norm_mul]
    exact mul_le_mul (hpe _ _) (hLb _ _) (abs_nonneg _) (exp_pos _).le
  simp only [hL, ← integral_const_mul]
  rw [integral_integral_swap (.of_bound (hKm.integral_prod_right' (ν := γ)).aestronglyMeasurable
    (exp C * C) (.of_forall fun u => by
      exact (norm_integral_le_of_norm_le_const (μ := γ)
        (.of_forall fun x => hKb u.2 u.1 _)).trans_eq (by rw [probReal_univ, mul_one])))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hym : Measurable fun u : ℝ × ℝ => p y u.1 * L y u.2 :=
    ((hpm.of_uncurry_left (x := y)).comp measurable_fst).mul
      ((hLm.of_uncurry_left (x := y)).comp measurable_snd)
  have h2 := IsGaussian.integral_comp_prodMk_smul_add_smul_comm (μ := γ)
    (by simp [γ]) hsq hym.stronglyMeasurable
  simp only [smul_eq_mul] at h2
  have hi (c d : ℝ × ℝ → ℝ) (hc : Measurable c) (hd : Measurable d) :
      Integrable (fun u => p y (c u) * L y (d u)) (γ.prod γ) :=
    .of_bound (hym.comp (hc.prodMk hd)).aestronglyMeasurable _ (.of_forall fun u => hKb y _ _)
  rw [integral_prod _ (hi _ _ (by fun_prop) (by fun_prop)),
    integral_prod _ (hi _ _ (by fun_prop) (by fun_prop))] at h2
  refine h2.trans (integral_congr_ae (.of_forall fun v => ?_))
  simp only [integral_mul_const, ← hL, γ]

end ProbabilityTheory
