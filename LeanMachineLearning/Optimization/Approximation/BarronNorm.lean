/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.InfiniteWidth
import LeanMachineLearning.Optimization.Approximation.SignedMeasureSampling
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Barron norm and the Fourier representation theorem

This file formalizes Definition 3.1 and Theorem 3.1 from the deep learning theory notes
(Telgarsky 2021), following Barron (1993).

The central object is the **Barron norm** of a function f : ℝᵈ → ℝ:
```
‖f‖_Barron := ∫ ‖∇̂f(w)‖ dw  =  2π ∫ ‖w‖ · |f̂(w)| dw
```
where f̂ is the Fourier transform and ∇̂f(w) = 2πi·w·f̂(w) is the Fourier transform of ∇f.

Functions with finite Barron norm admit an *exact* infinite-width representation as a
superposition of threshold (or cosine) neurons with a measure whose mass is bounded by
`2 ‖f‖_Barron`.

## Notation

We write `𝓕 f` for the Fourier transform of f, using Mathlib's `VectorFourier.fourierIntegral`
with the convention `𝓕 f(w) = ∫ exp(-2πi ⟨w, x⟩) f(x) dx`.
The Barron norm uses the convention from Telgarsky (2021), which follows Barron (1993).

## Main definitions

* `fourierGradNorm f w` : the integrand `‖∇̂f(w)‖ = 2π‖w‖·|f̂(w)|`.
* `barronNorm f` : Definition 3.1 — `∫ ‖∇̂f(w)‖ dw`.
* `BarronClass C d` : the integrable functions with an integrable Barron integrand and Barron
  norm ≤ C.
* `thresholdDensity f` : the density of the signed measure on threshold neurons in Theorem 3.1.

## Main results

* `barronTheorem` : Theorem 3.1 — functions with finite Barron norm have an exact
  infinite-width threshold representation; the measure has mass ≤ 2·‖f‖_Barron.
* `integrable_fourierTransform_of_barronIntegrand` : f̂ is integrable if f and its Barron integrand
  are.
* `integrable_barronIntegrand_of_le` : a bound of f̂ by a power of `1 + ‖w‖` gives a finite Barron
  norm.
* `gaussian_barronNorm_bound` : the Barron norm of the density of the centred Gaussian with
  covariance `σ² I` is at most `√(2πd) / (2πσ²)^((d+1)/2)`.

-/

@[expose] public section

open MeasureTheory Real Complex VectorFourier

namespace Approximation.BarronNorm

variable {d : ℕ}

/-! ### Fourier transform setup -/



/-- The Fourier transform of f : ℝᵈ → ℝ.
`𝓕 f(w) = ∫ exp(-2πi ⟨w, x⟩) f(x) dx`. -/
noncomputable def fourierTransform
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(2 * π * Complex.I * ↑(inner ℝ w x))) * f x

/-- The magnitude of the Fourier transform. -/
noncomputable def fourierMagnitude
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖fourierTransform f w‖

/-- The defining formula of `fourierMagnitude`, for rewriting. -/
theorem fourierMagnitude_def (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fourierMagnitude f w =
      ‖fourierTransform f w‖ := rfl

/-- The phase angle θ(w) of f̂(w): the unique θ with f̂(w) = |f̂(w)| · exp(2πiθ). -/
noncomputable def fourierPhase
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Complex.arg (fourierTransform f w) / (2 * π)

/-- The defining formula of `fourierPhase`, for rewriting. -/
theorem fourierPhase_def (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fourierPhase f w =
      Complex.arg (fourierTransform f w) / (2 * π) := rfl

/-- `fourierTransform` is Mathlib's Fourier transform of the complex-valued function. -/
lemma fourierTransform_eq_fourier (f : (EuclideanSpace ℝ (Fin d)) → ℝ) :
    fourierTransform f = FourierTransform.fourier (fun x => (f x : ℂ)) := by
  ext w
  rw [fourierTransform, fourier_eq']
  congr 1 with x
  rw [smul_eq_mul, real_inner_comm]
  congr 2
  push_cast
  ring

/-- The Fourier transform of an integrable function is continuous. -/
lemma continuous_fourierTransform {f : (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Integrable f) :
    Continuous (fourierTransform f) := by
  rw [fourierTransform_eq_fourier]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hf.ofReal

lemma fourierTransform_neg_eq_conj
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fourierTransform f (-w) = star (fourierTransform f w) := by
  simp_rw [fourierTransform]
  have h_star :
      star (∫ (x : EuclideanSpace ℝ (Fin d)),
        cexp (-(2 * ↑π * I * ↑(inner ℝ w x))) * ↑(f x)) =
        (starRingEnd ℂ) (∫ (x : EuclideanSpace ℝ (Fin d)),
          cexp (-(2 * ↑π * I * ↑(inner ℝ w x))) * ↑(f x)) := rfl
  rw [h_star, ← integral_conj]
  congr 1
  ext x
  have h1 :
      (starRingEnd ℂ) (cexp (-(2 * ↑π * I * ↑(inner ℝ w x))) * ↑(f x)) =
        (starRingEnd ℂ) (cexp (-(2 * ↑π * I * ↑(inner ℝ w x)))) *
          (starRingEnd ℂ) (f x : ℂ) := by
    exact map_mul (starRingEnd ℂ) _ _
  rw [h1]
  have h2 :
      (starRingEnd ℂ) (cexp (-(2 * ↑π * I * ↑(inner ℝ w x)))) =
        cexp (2 * ↑π * I * ↑(inner ℝ w x)) := by
    rw [← Complex.exp_conj]
    congr 1
    have h2a : (starRingEnd ℂ) (2 : ℂ) = 2 := by apply Complex.ext <;> simp
    have h2b : (starRingEnd ℂ) (↑π : ℂ) = ↑π := Complex.conj_ofReal π
    have h2c : (starRingEnd ℂ) I = -I := Complex.conj_I
    have h2d : (starRingEnd ℂ) ↑(inner ℝ w x) = ↑(inner ℝ w x) :=
      Complex.conj_ofReal (inner ℝ w x)
    simp [map_neg, map_mul, h2a, h2b, h2c, h2d]
  have h3 : (starRingEnd ℂ) (f x : ℂ) = (f x : ℂ) := Complex.conj_ofReal (f x)
  rw [h2, h3]
  congr 2
  simp [inner_neg_left]

lemma fourierMagnitude_neg (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fourierMagnitude f (-w) = fourierMagnitude f w := by
  simp_rw [fourierMagnitude, fourierTransform_neg_eq_conj]
  simp

lemma sin_add_arg_star (b : ℝ) (z : ℂ) :
    Real.sin (b + Complex.arg (star z)) = Real.sin (b - Complex.arg z) := by
  change Real.sin (b + Complex.arg ((starRingEnd ℂ) z)) = Real.sin (b - Complex.arg z)
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h]
    rw [Real.sin_add_pi, Real.sin_sub_pi]
  · ring_nf

/-! ### Barron norm (Definition 3.1) -/

/-- The Barron norm integrand: ‖∇̂f(w)‖ = 2π·‖w‖·|f̂(w)|.
This follows from the Fourier derivative identity ∇̂f(w) = 2πi·w·f̂(w),
so ‖∇̂f(w)‖ = 2π·‖w‖·|f̂(w)|. -/
noncomputable def barronIntegrand
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * π * ‖w‖ * fourierMagnitude f w

/-- The defining formula of `barronIntegrand`, for rewriting. -/
theorem barronIntegrand_def (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    barronIntegrand f w =
      2 * π * ‖w‖ * fourierMagnitude f w := rfl

/-- **Definition 3.1** (Barron 1993; Telgarsky 2021).
The *Barron norm* of f : ℝᵈ → ℝ is
  `‖f‖_Barron := ∫ ‖∇̂f(w)‖ dw = 2π ∫ ‖w‖ · |f̂(w)| dw`.
The corresponding *Barron class with norm C* is
  `ℱ_C := {f : ℝᵈ → ℝ | ‖f‖_Barron ≤ C}`. -/
noncomputable def barronNorm (f : (EuclideanSpace ℝ (Fin d)) → ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d), barronIntegrand f w

/-- The Barron class: integrable functions with an integrable Barron integrand and Barron norm at
most `C`. The Fourier transform of such a function is integrable
(`integrable_fourierTransform_of_barronIntegrand`), so this is not a further condition. -/
def BarronClass (C : ℝ) (d : ℕ) : Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {f | Integrable f ∧ Integrable (barronIntegrand f) ∧ barronNorm f ≤ C}

/-- If `f` and its Barron integrand `2 π ‖w‖ |f̂(w)|` are integrable, then `f̂` is integrable. It is
continuous, hence integrable on the unit ball, and outside it `|f̂(w)| ≤ ‖w‖ |f̂(w)|`. -/
theorem integrable_fourierTransform_of_barronIntegrand {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : Integrable f) (h : Integrable (barronIntegrand f)) : Integrable (fourierTransform f) := by
  have hc := continuous_fourierTransform hf
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall 0 1), integrableOn_union]
  refine ⟨hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1), ?_⟩
  refine h.integrableOn.mono' hc.aestronglyMeasurable
    ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).2
      (.of_forall fun w hw => ?_))
  have hw : 1 < ‖w‖ := by simpa using hw
  rw [barronIntegrand, fourierMagnitude]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  nlinarith [Real.pi_gt_three]

/-- A sufficient condition for a finite Barron norm: `|f̂(w)| ≤ c (1 + ‖w‖) ^ (-r)` for some
`r > d + 1`. For `r = d + 1` and `d ≥ 1` the resulting bound of the integrand is not integrable. -/
theorem integrable_barronIntegrand_of_le {f : (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Integrable f)
    {c r : ℝ} (hr : d + 1 < r) (h : ∀ w, fourierMagnitude f w ≤ c * (1 + ‖w‖) ^ (-r)) :
    Integrable (barronIntegrand f) := by
  have hc : Continuous (barronIntegrand f) :=
    (continuous_const.mul continuous_norm).mul (continuous_fourierTransform hf).norm
  have hi : Integrable fun w : EuclideanSpace ℝ (Fin d) => (1 + ‖w‖) ^ (-(r - 1)) :=
    integrable_one_add_norm (by simp; linarith)
  refine (hi.const_mul (2 * π * c)).mono' hc.aestronglyMeasurable (.of_forall fun w => ?_)
  have h1 : 0 < 1 + ‖w‖ := by positivity
  have h2 := h w
  have h0 : 0 ≤ fourierMagnitude f w := norm_nonneg _
  rw [barronIntegrand, Real.norm_of_nonneg (by positivity),
    show -(r - 1) = -r + 1 by ring, Real.rpow_add h1, Real.rpow_one]
  calc 2 * π * ‖w‖ * fourierMagnitude f w
      ≤ 2 * π * (1 + ‖w‖) * (c * (1 + ‖w‖) ^ (-r)) := by gcongr; linarith
    _ = 2 * π * c * ((1 + ‖w‖) ^ (-r) * (1 + ‖w‖)) := by ring

/-- Barron norm is nonneg. -/
lemma barronNorm_nonneg (f : (EuclideanSpace ℝ (Fin d)) → ℝ) : 0 ≤ barronNorm f := by
  apply MeasureTheory.integral_nonneg
  intro w
  simp only [barronIntegrand, fourierMagnitude]
  positivity

/-! ### Barron representation (Theorem 3.1) -/

/-- The cosine bump function used in Barron's construction:
  `(cos(2π wᵀx + 2πθ) - cos(2πθ)) / (2π‖w‖)`.
This is Lipschitz in x (bounded by ‖x‖) and is the building block of the
infinite-width threshold representation. It makes sense on any real inner product space. -/
noncomputable def barronCosineBump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) (θ : ℝ) (x : E) : ℝ :=
  if ‖w‖ = 0 then 0
  else (Real.cos (2 * π * inner ℝ w x + 2 * π * θ) - Real.cos (2 * π * θ)) /
       (2 * π * ‖w‖)

/-- The defining formula of `barronCosineBump`, for rewriting. -/
theorem barronCosineBump_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) (θ : ℝ) (x : E) :
    barronCosineBump w θ x =
      if ‖w‖ = 0 then 0
    else (Real.cos (2 * π * inner ℝ w x + 2 * π * θ) - Real.cos (2 * π * θ)) /
         (2 * π * ‖w‖) := rfl


/-- The Barron cosine bump is bounded by ‖x‖ (pointwise), on any real inner product space. -/
lemma barronCosineBump_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) (θ : ℝ) (x : E) :
    |barronCosineBump w θ x| ≤ ‖x‖ := by
  simp only [barronCosineBump]
  split_ifs with hw
  · simp
  · rw [abs_div, div_le_iff₀ (by positivity)]
    -- Cosine is 1-Lipschitz, so |cos(a) - cos(b)| ≤ |a - b|; then apply Cauchy-Schwarz.
    calc |Real.cos (2 * π * inner ℝ w x + 2 * π * θ) - Real.cos (2 * π * θ)|
        ≤ |2 * π * inner ℝ w x + 2 * π * θ - 2 * π * θ| := by
          have h := LipschitzWith.dist_le_mul Real.lipschitzWith_cos
            (2 * π * inner ℝ w x + 2 * π * θ) (2 * π * θ)
          rw [Real.dist_eq, Real.dist_eq] at h; simpa using h
      _ = 2 * π * |inner ℝ w x| := by
          rw [show 2 * π * inner ℝ w x + 2 * π * θ - 2 * π * θ =
              (2 * π) * inner ℝ w x by ring,
              abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * π * (‖w‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w x) (le_of_lt Real.two_pi_pos)
      _ = ‖x‖ * (2 * π * ‖w‖) := by ring
      _ = ‖x‖ * |2 * π * ‖w‖| := by
          have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
          rw [abs_of_pos (mul_pos Real.two_pi_pos hw_pos)]

-- Helper for Fourier inversion
private lemma barron_fourier_inv {d : ℕ} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_cont : Continuous f)
    (hf_L1 : Integrable f volume)
    (hfhat_L1 : Integrable (fourierTransform f) volume) :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ↑(f x) = FourierTransformInv.fourierInv (fourierTransform f) x := by
  intro x
  have h_lift_cont : Continuous (fun x => (f x : ℂ)) := continuous_ofReal.comp hf_cont
  have h_lift_L1 : Integrable (fun x => (f x : ℂ)) volume := Integrable.ofReal hf_L1
  have hf_eq := fourierTransform_eq_fourier f
  have hfhat_L1' : Integrable (FourierTransform.fourier (fun x => (f x : ℂ))) volume := by
    rw [← hf_eq]
    exact hfhat_L1
  have h_inv_thm := Continuous.fourierInv_fourier_eq h_lift_cont h_lift_L1 hfhat_L1'
  have h_inv_eval :
      FourierTransformInv.fourierInv (FourierTransform.fourier (fun x => (f x : ℂ))) x =
        (fun x => (f x : ℂ)) x := by
    rw [h_inv_thm]
  rw [hf_eq]
  exact h_inv_eval.symm

-- Polar decomposition of the Fourier transform
private lemma fourierTransform_polar {d : ℕ}
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fourierTransform f w =
      (fourierMagnitude f w : ℂ) * cexp (2 * ↑π * I * ↑(fourierPhase f w)) := by
  have h_arg : (2 * ↑π * I * ↑(fourierPhase f w)) = ↑(Complex.arg (fourierTransform f w)) * I := by
    simp only [fourierPhase_def]
    calc (2 * ↑π * I * ↑(Complex.arg (fourierTransform f w) / (2 * π)))
      _ = (2 * ↑π * I * (↑(Complex.arg (fourierTransform f w)) / (2 * ↑π))) := by
        push_cast
        rfl
      _ = I * ↑(Complex.arg (fourierTransform f w)) * (2 * ↑π / (2 * ↑π)) := by ring
      _ = I * ↑(Complex.arg (fourierTransform f w)) := by
        rw [div_self, mul_one]
        exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne.symm)
      _ = ↑(Complex.arg (fourierTransform f w)) * I := mul_comm _ _
  rw [h_arg]
  simp only [fourierMagnitude_def]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

-- Integrability of the modulated Fourier transform difference
private lemma barron_diff_integrable {d : ℕ} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hfhat_L1 : Integrable (fourierTransform f) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun w ↦ (cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) * fourierTransform f w)
      volume := by
  have hnorm : ∀ w,
      ‖(cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) * fourierTransform f w‖ ≤
        2 * ‖fourierTransform f w‖ := by
    intro w
    rw [norm_mul, show
      2 * ↑π * I * ↑(inner ℝ w x) = ↑(2 * π * inner ℝ w x) * I by
        push_cast
        ring]
    exact mul_le_mul_of_nonneg_right (by
      calc
        ‖cexp (↑(2 * π * inner ℝ w x) * I) - 1‖ ≤
            ‖cexp (↑(2 * π * inner ℝ w x) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num) (norm_nonneg _)
  have h_bound : ∀ᵐ w ∂volume,
      ‖(cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) * fourierTransform f w‖ ≤
        ‖(2 : ℝ) • fourierTransform f w‖ := by
    filter_upwards [] with w
    calc
      ‖(cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) * fourierTransform f w‖ ≤
          2 * ‖fourierTransform f w‖ := hnorm w
      _ = ‖(2 : ℝ) • fourierTransform f w‖ := by rw [norm_smul, Real.norm_two]
  exact Integrable.mono (hfhat_L1.smul (2 : ℝ))
    (((Continuous.cexp
      (continuous_const.mul (continuous_ofReal.comp (continuous_id.inner continuous_const)))).sub
        continuous_const).aestronglyMeasurable.mul hfhat_L1.1)
    h_bound

-- Expresses the difference f(x) - f(0) as an integral over complex exponentials
private lemma barron_diff_exp {d : ℕ} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_cont : Continuous f)
    (hf_L1 : Integrable f volume)
    (hfhat_L1 : Integrable (fourierTransform f) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    (f x : ℂ) - (f 0 : ℂ) =
      ∫ w, (Complex.exp (2 * π * Complex.I * inner ℝ w x) - 1) *
        fourierTransform f w := by
  have h_inv : ∀ (x : EuclideanSpace ℝ (Fin d)),
      ↑(f x) = FourierTransformInv.fourierInv (fourierTransform f) x :=
    barron_fourier_inv hf_cont hf_L1 hfhat_L1
  rw [h_inv x, h_inv 0]
  have h_int_x :
      FourierTransformInv.fourierInv (fourierTransform f) x =
        ∫ w : EuclideanSpace ℝ (Fin d),
          Complex.exp (2 * π * Complex.I * (inner ℝ w x : ℝ)) *
            fourierTransform f w := by
    change VectorFourier.fourierIntegral _ _ _ _ _ = _
    apply integral_congr_ae
    filter_upwards [] with w
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, LinearMap.neg_apply,
      innerₗ_apply_apply, Complex.ofReal_mul,
      ofReal_ofNat, neg_neg, mul_eq_mul_right_iff]
    ring_nf; simp
  have h_int_0 :
      FourierTransformInv.fourierInv (fourierTransform f) 0 =
        ∫ w : EuclideanSpace ℝ (Fin d), fourierTransform f w := by
    change VectorFourier.fourierIntegral _ _ _ _ _ = _
    apply integral_congr_ae
    filter_upwards [] with w
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, LinearMap.neg_apply,
      innerₗ_apply_apply, inner_zero_right, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      Complex.ofReal_zero, neg_zero]
  rw [h_int_x, h_int_0, ← integral_sub]
  · apply integral_congr_ae
    filter_upwards [] with w
    ring_nf
  · have h_bound : ∀ᵐ w ∂volume,
        ‖cexp (2 * ↑π * I * ↑(inner ℝ w x)) * fourierTransform f w‖ ≤
          ‖fourierTransform f w‖ := by
      filter_upwards [] with w
      exact le_of_eq (by
        rw [norm_mul, show
          2 * ↑π * I * ↑(inner ℝ w x) = ↑(2 * π * inner ℝ w x) * I by
            push_cast
            ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    have h_exp_cont : Continuous (fun w : EuclideanSpace ℝ (Fin d) =>
        cexp (2 * ↑π * I * ↑(inner ℝ w x))) :=
      Continuous.cexp
        (continuous_const.mul
          (continuous_ofReal.comp (continuous_id.inner continuous_const)))
    exact Integrable.mono hfhat_L1
      (h_exp_cont.aestronglyMeasurable.mul hfhat_L1.1)
      h_bound
  · exact hfhat_L1

-- Takes the real part of the integral to rewrite the complex exponential in terms of cosines
private lemma barron_real_part {d : ℕ} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hfhat_L1 : Integrable (fourierTransform f) volume)
    (x : EuclideanSpace ℝ (Fin d))
    (h_diff_x :
      (f x : ℂ) - (f 0 : ℂ) =
        ∫ w, (Complex.exp (2 * π * Complex.I * inner ℝ w x) - 1) *
          fourierTransform f w) :
    f x - f 0 = ∫ w, barronCosineBump w (fourierPhase f w) x * barronIntegrand f w := by
  rw [show (f x - f 0 : ℝ) =
      (∫ (w : EuclideanSpace ℝ (Fin d)),
        (cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) * fourierTransform f w).re by
    rw [← h_diff_x]
    rfl]
  have h_integrable := barron_diff_integrable hfhat_L1 x
  have h_int_re :
      (∫ (w : EuclideanSpace ℝ (Fin d)),
        (cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) * fourierTransform f w).re =
          ∫ w, ((cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) *
            fourierTransform f w).re := (integral_re h_integrable).symm
  rw [h_int_re]
  apply integral_congr_ae
  filter_upwards [] with w
  -- Prove pointwise equality between the real part of the integrand and the Barron representation
  by_cases hw : ‖w‖ = 0
  · rw [show cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1 = 0 by
          rw [show inner ℝ w x = (0 : ℝ) by
            rw [norm_eq_zero.mp hw, inner_zero_left],
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self],
        zero_mul, Complex.zero_re]
    rw [barronCosineBump, ite_eq_left hw, zero_mul]
  · -- Step 1: Prove polar decomposition of the Fourier transform
    have h_polar := fourierTransform_polar f w
    -- Step 2: Simplify the real part of the integrand in the Fourier inversion formula
    have h_LHS :
        ((cexp (2 * ↑π * I * ↑(inner ℝ w x)) - 1) *
          ((fourierMagnitude f w : ℂ) *
            cexp (2 * ↑π * I * ↑(fourierPhase f w)))).re =
          fourierMagnitude f w *
            (Real.cos (2 * π * inner ℝ w x + 2 * π * fourierPhase f w) -
              Real.cos (2 * π * fourierPhase f w)) := by
      simp only [mul_re, sub_re, exp_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
        sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one, sub_self, Real.exp_zero,
        zero_add, one_mul, one_re, exp_im, sub_im, one_im]
      rw [Real.cos_add]
      ring
    -- Step 3: Simplify the product of the Barron cosine bump and the Barron integrand
    have h_RHS :
        (Real.cos (2 * π * inner ℝ w x + 2 * π * fourierPhase f w) -
          Real.cos (2 * π * fourierPhase f w)) / (2 * π * ‖w‖) *
          (2 * π * ‖w‖ * fourierMagnitude f w) =
            fourierMagnitude f w *
              (Real.cos (2 * π * inner ℝ w x + 2 * π * fourierPhase f w) -
                Real.cos (2 * π * fourierPhase f w)) := by
      have h_nonzero : 2 * π * ‖w‖ ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hw
      calc
        _ = (Real.cos (2 * π * inner ℝ w x + 2 * π * fourierPhase f w) -
              Real.cos (2 * π * fourierPhase f w)) / (2 * π * ‖w‖) *
              (2 * π * ‖w‖) * fourierMagnitude f w := by
          ring
        _ = (Real.cos (2 * π * inner ℝ w x + 2 * π * fourierPhase f w) -
              Real.cos (2 * π * fourierPhase f w)) * fourierMagnitude f w := by
          rw [div_mul_cancel₀ _ h_nonzero]
        _ = _ := by ring
    -- Conclude the main goal by substitution
    rw [h_polar]
    simp only [barronCosineBump_def, barronIntegrand_def]
    rw [ite_eq_right hw, h_LHS, h_RHS]

-- Reduces an integral against a threshold activation over [0, W] to an integral over [0, c]
private lemma setIntegral_thresholdActivation_eq_Icc {c W : ℝ}
    (hc_le : c ≤ W) (f : ℝ → ℝ) :
    (∫ b in Set.Icc (0 : ℝ) W, NeuralNetwork.threshold (c - b) * f b) =
    ∫ b in Set.Icc (0 : ℝ) c, f b := by
  -- Helper: NeuralNetwork.threshold(c - b) = (Set.Iic c).indicator 1 at b
  have h_thresh_indicator (b : ℝ) :
      NeuralNetwork.threshold (c - b) = (Set.Iic c).indicator (fun _ => (1 : ℝ)) b := by
    by_cases hb : b ≤ c
    · have h_nonneg : c - b ≥ 0 := by linarith
      simp [NeuralNetwork.threshold, Set.indicator, Set.mem_Iic, h_nonneg, hb]
    · have h_neg : ¬(c - b ≥ 0) := by linarith
      simp [NeuralNetwork.threshold, Set.indicator, Set.mem_Iic, h_neg, hb]
  -- Intersection lemma: when 0 ≤ c ≤ W, Icc 0 W ∩ Iic c = Icc 0 c
  have h_inter_pos :
      Set.Icc (0 : ℝ) W ∩ Set.Iic c = Set.Icc (0 : ℝ) c := by
    ext y; constructor
    · rintro ⟨⟨hy0, hyw⟩, hyc⟩; exact ⟨hy0, hyc⟩
    · rintro ⟨hy0, hyc⟩; exact ⟨⟨hy0, hyc.trans hc_le⟩, hyc⟩
  -- Step 1: replace NeuralNetwork.threshold with indicator
  have h_step1 : (∫ b in Set.Icc (0 : ℝ) W, NeuralNetwork.threshold (c - b) * f b) =
      (∫ b in Set.Icc (0 : ℝ) W, ((Set.Iic c).indicator (fun _ => (1 : ℝ)) b) * f b) := by
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro b _
    simp [h_thresh_indicator b]
  -- Step 2: move the constant 1 inside the indicator
  have h_step2 : (∫ b in Set.Icc (0 : ℝ) W, ((Set.Iic c).indicator (fun _ => (1 : ℝ)) b) * f b) =
      (∫ b in Set.Icc (0 : ℝ) W, (Set.Iic c).indicator (fun b' => f b') b) := by
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro b _
    simp [Set.indicator, mul_comm]
  -- Step 3: use setIntegral_indicator to convert to intersection integral
  have h_step3 : (∫ b in Set.Icc (0 : ℝ) W, (Set.Iic c).indicator (fun b' => f b') b) =
      ∫ b in Set.Icc (0 : ℝ) W ∩ Set.Iic c, f b := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iic]
  -- Step 4: intersection equals Icc 0 c
  rw [h_step1, h_step2, h_step3, h_inter_pos]

-- An integral against a threshold activation is zero if the threshold is non-positive
private lemma setIntegral_thresholdActivation_nonpos_eq_zero {c W : ℝ} (hc : c ≤ 0)
    (hW_nonneg : 0 ≤ W) (f : ℝ → ℝ) :
    (∫ b in Set.Icc (0 : ℝ) W, NeuralNetwork.threshold (c - b) * f b) = 0 := by
  by_cases hc0 : c = 0
  · -- c = 0: NeuralNetwork.threshold(-b) is 0 for b > 0, and {0} has measure zero
    have h_thresh_indicator (b : ℝ) :
        NeuralNetwork.threshold (-b) = (Set.Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) b := by
      by_cases hb : b ≤ 0
      · have h_nonneg : -b ≥ 0 := by linarith
        simp [NeuralNetwork.threshold, Set.indicator, Set.mem_Iic, h_nonneg, hb]
      · have h_neg : ¬(-b ≥ 0) := by linarith
        simp [NeuralNetwork.threshold, Set.indicator, Set.mem_Iic, h_neg, hb]
    have h_eq1 : (fun b => NeuralNetwork.threshold (-b) * f b)
        = (fun b => ((Set.Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) b) * f b) := by
      ext b
      rw [← h_thresh_indicator b]
    have h_eq2 : (fun b => ((Set.Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) b) * f b)
        = (fun b => (Set.Iic (0 : ℝ)).indicator (fun b' => f b') b) := by
      ext b; simp [Set.indicator, mul_comm]
    have h_inter : Set.Icc (0 : ℝ) W ∩ Set.Iic (0 : ℝ) = {(0 : ℝ)} := by
      ext x; constructor
      · rintro ⟨⟨hx0, -⟩, hx0'⟩
        exact Set.mem_singleton_iff.mpr (le_antisymm hx0' hx0)
      · rintro (rfl : x = 0)
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) W := ⟨le_rfl, hW_nonneg⟩
        have h0' : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := show (0 : ℝ) ≤ (0 : ℝ) from le_rfl
        exact ⟨h0, h0'⟩
    calc
      (∫ b in Set.Icc (0 : ℝ) W, NeuralNetwork.threshold (c - b) * f b)
      _ = (∫ b in Set.Icc (0 : ℝ) W, NeuralNetwork.threshold (0 - b) * f b) := by rw [hc0]
      _ = (∫ b in Set.Icc (0 : ℝ) W, NeuralNetwork.threshold (-b) * f b) := by simp
      _ = (∫ b in Set.Icc (0 : ℝ) W,
          ((Set.Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) b) * f b) := by
        rw [h_eq1]
      _ = (∫ b in Set.Icc (0 : ℝ) W,
          (Set.Iic (0 : ℝ)).indicator (fun b' => f b') b) := by
        rw [h_eq2]
      _ = ∫ b in Set.Icc (0 : ℝ) W ∩ Set.Iic (0 : ℝ), f b :=
        MeasureTheory.setIntegral_indicator measurableSet_Iic
      _ = ∫ b in {(0 : ℝ)}, f b := by rw [h_inter]
      _ = 0 := by simp
  · -- c < 0: then NeuralNetwork.threshold(c - b) = 0 for all b ≥ 0
    have h_ae : (fun b => NeuralNetwork.threshold (c - b) * f b)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) W)] fun _ => (0 : ℝ) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with b hb
      rcases hb with ⟨hb0, _hbw⟩
      have h_not_nonneg : ¬(c - b ≥ 0) := by
        have : c < 0 := lt_of_le_of_ne hc hc0
        linarith
      simp [NeuralNetwork.threshold, h_not_nonneg]
    rw [integral_congr_ae h_ae]
    simp

-- Evaluate the integral of the scaled sine wave over [0, c]
private lemma integral_sin_bump_ftc (c φ W : ℝ) (hW : W ≠ 0) (hc : 0 ≤ c) :
    ∫ b in Set.Icc (0 : ℝ) c, (-Real.sin (2 * π * b + φ) / W) =
    (Real.cos (2 * π * c + φ) - Real.cos φ) / (2 * π * W) := by
  have h_cont : Continuous (fun b : ℝ => -Real.sin (2 * π * b + φ) / W) := by
    refine (((Real.continuous_sin.comp ?_).neg).div_const W)
    exact (continuous_const.mul continuous_id).add continuous_const
  have h_intble : IntervalIntegrable (fun b : ℝ => -Real.sin (2 * π * b + φ) / W) volume 0 c :=
    h_cont.intervalIntegrable _ _
  have h_deriv : ∀ b ∈ Set.uIcc (0 : ℝ) c,
      HasDerivAt (fun t : ℝ => Real.cos (2 * π * t + φ) / (2 * π * W))
        (-Real.sin (2 * π * b + φ) / W) b := by
    intro b _
    -- Derivative of the inner affine function t ↦ 2πt + φ
    have h_inner_deriv : HasDerivAt (fun t : ℝ => 2 * π * t + φ) (2 * π) b := by
      simpa using ((hasDerivAt_id b).const_mul (2 * π)).add_const φ
    -- Chain rule: derivative of cos(2πt + φ)
    have h_cos_deriv : HasDerivAt (fun t : ℝ => Real.cos (2 * π * t + φ))
        ((-Real.sin (2 * π * b + φ)) * (2 * π)) b :=
      h_inner_deriv.cos
    -- Divide by constant (2πW)
    have h_div : HasDerivAt (fun t : ℝ => Real.cos (2 * π * t + φ) / (2 * π * W))
        (((-Real.sin (2 * π * b + φ)) * (2 * π)) / (2 * π * W)) b :=
      h_cos_deriv.div_const (2 * π * W)
    -- Simplify: ((-sin) * 2π) / (2πW) = -sin / W
    have h_simp : (((-Real.sin (2 * π * b + φ)) * (2 * π)) / (2 * π * W)) =
        (-Real.sin (2 * π * b + φ) / W) := by
      field_simp [show (2 * π : ℝ) ≠ 0 from by positivity, hW]
    exact h_div.congr_deriv h_simp
  calc
    ∫ b in Set.Icc (0 : ℝ) c, (-Real.sin (2 * π * b + φ) / W)
        = ∫ b in Set.Ioc (0 : ℝ) c, (-Real.sin (2 * π * b + φ) / W) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc' (volume_singleton (a := 0))]
    _ = ∫ b in (0 : ℝ)..c, (-Real.sin (2 * π * b + φ) / W) := by
          rw [← intervalIntegral.integral_of_le hc]
    _ = (Real.cos (2 * π * c + φ) / (2 * π * W)) -
        (Real.cos (2 * π * (0 : ℝ) + φ) / (2 * π * W)) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_intble]
    _ = (Real.cos (2 * π * c + φ) - Real.cos φ) / (2 * π * W) := by
      simp; ring

private lemma barronCosineBump_sin_repr_pos {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ ≤ 1) (hw0 : ‖w‖ ≠ 0) (ha_nonneg : 0 ≤ inner ℝ w x) :
    (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ w x - b) *
        (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
    (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ (-w) x - b) *
        (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) =
    barronCosineBump w θ x := by
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
  set a := inner ℝ w x with ha_def
  -- Cauchy-Schwarz: |a| ≤ ‖w‖ · ‖x‖ ≤ ‖w‖
  have ha_bound : |a| ≤ ‖w‖ := by
    calc
      |a| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖w‖ := mul_one _
  have ha_abs_range : -‖w‖ ≤ a ∧ a ≤ ‖w‖ := abs_le.mp ha_bound
  have ha_le_norm : a ≤ ‖w‖ := ha_abs_range.2
  have h_int1 : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (a - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) =
      ∫ b in Set.Icc (0 : ℝ) a, (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖) :=
    setIntegral_thresholdActivation_eq_Icc ha_le_norm _
  have h_inner_neg : inner ℝ (-w) x = -a := by rw [inner_neg_left, ha_def]
  have h_int2 : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ (-w) x - b) *
        (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) = 0 := by
    rw [h_inner_neg]
    exact setIntegral_thresholdActivation_nonpos_eq_zero (by linarith) (norm_nonneg _) _
  have h_ftc : ∫ b in Set.Icc (0 : ℝ) a, (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖) =
      (Real.cos (2 * π * a + 2 * π * θ) - Real.cos (2 * π * θ)) / (2 * π * ‖w‖) :=
    integral_sin_bump_ftc a (2 * π * θ) ‖w‖ hw0 ha_nonneg
  have hgoal : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ w x - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
      (∫ b in Set.Icc (0 : ℝ) ‖w‖,
        NeuralNetwork.threshold (inner ℝ (-w) x - b) * (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) =
      barronCosineBump w θ x := by
    calc
      (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ w x - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
        (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ (-w) x - b) * (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖))
      = (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (a - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
        (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ (-w) x - b) *
            (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) := by
        dsimp [a]
      _ = (∫ b in Set.Icc (0 : ℝ) a, (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) + (0 : ℝ) := by
        rw [h_int1, h_int2]
      _ = ∫ b in Set.Icc (0 : ℝ) a, (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖) := by simp
      _ = (Real.cos (2 * π * a + 2 * π * θ) - Real.cos (2 * π * θ)) / (2 * π * ‖w‖) := h_ftc
      _ = barronCosineBump w θ x := by
        rw [barronCosineBump, ite_eq_right hw0, ha_def]
  exact hgoal

private lemma barronCosineBump_sin_repr_neg {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ ≤ 1) (hw0 : ‖w‖ ≠ 0) (ha_neg : inner ℝ w x < 0) :
    (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ w x - b) *
        (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
    (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ (-w) x - b) *
        (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) =
    barronCosineBump w θ x := by
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
  set a := inner ℝ w x with ha_def
  -- Cauchy-Schwarz: |a| ≤ ‖w‖ · ‖x‖ ≤ ‖w‖
  have ha_bound : |a| ≤ ‖w‖ := by
    calc
      |a| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖w‖ := mul_one _
  have ha_abs_range : -‖w‖ ≤ a ∧ a ≤ ‖w‖ := abs_le.mp ha_bound
  have h_neg_a_nonneg : 0 ≤ -a := by linarith
  have h_neg_a_le_norm : -a ≤ ‖w‖ := by linarith
  have h_int1 : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (a - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) = 0 :=
    setIntegral_thresholdActivation_nonpos_eq_zero (by linarith) (norm_nonneg _) _
  have h_inner_neg : inner ℝ (-w) x = -a := by rw [inner_neg_left, ha_def]
  have h_int2 : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ (-w) x - b) * (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) =
      ∫ b in Set.Icc (0 : ℝ) (-a), (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖) := by
    rw [h_inner_neg]
    exact setIntegral_thresholdActivation_eq_Icc h_neg_a_le_norm _
  have h_ftc : ∫ b in Set.Icc (0 : ℝ) (-a), (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖) =
      (Real.cos (2 * π * a + 2 * π * θ) - Real.cos (2 * π * θ)) / (2 * π * ‖w‖) := by
    have h_ftc_raw := integral_sin_bump_ftc (-a) (-(2 * π * θ)) ‖w‖ hw0 h_neg_a_nonneg
    have h_eq_LHS :
        (fun b => -Real.sin (2 * π * b + -(2 * π * θ)) / ‖w‖) =
          (fun b => -Real.sin (2 * π * b - 2 * π * θ) / ‖w‖) := by
      rfl
    have h_eq_RHS :
        (Real.cos (2 * π * (-a) + -(2 * π * θ)) - Real.cos (-(2 * π * θ))) /
            (2 * π * ‖w‖) =
          (Real.cos (2 * π * a + 2 * π * θ) - Real.cos (2 * π * θ)) /
            (2 * π * ‖w‖) := by
      have h1 : 2 * π * (-a) + -(2 * π * θ) = -(2 * π * a + 2 * π * θ) := by ring
      rw [h1, Real.cos_neg, Real.cos_neg]
    rw [← h_eq_LHS, ← h_eq_RHS]
    exact h_ftc_raw
  have hgoal : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
      NeuralNetwork.threshold (inner ℝ w x - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
      (∫ b in Set.Icc (0 : ℝ) ‖w‖,
        NeuralNetwork.threshold (inner ℝ (-w) x - b) * (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) =
      barronCosineBump w θ x := by
    calc
      (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ w x - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
        (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ (-w) x - b) * (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖))
      = (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (a - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
        (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ (-w) x - b) *
            (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) := by
        dsimp [a]
      _ = (0 : ℝ) + (∫ b in Set.Icc (0 : ℝ) (-a), (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) := by
        rw [h_int1, h_int2]
      _ = ∫ b in Set.Icc (0 : ℝ) (-a), (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖) := by simp
      _ = (Real.cos (2 * π * a + 2 * π * θ) - Real.cos (2 * π * θ)) / (2 * π * ‖w‖) := h_ftc
      _ = barronCosineBump w θ x := by
        rw [barronCosineBump, ite_eq_right hw0, ha_def]
  exact hgoal

-- A cosine bump can also be represented as an integral against a threshold activation
-- using the fundamental theorem of calculus. This representation is independent of x
-- and is the basis for constructing the global signed measure.
private lemma barronCosineBump_sin_repr {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ ≤ 1) :
    barronCosineBump w θ x =
      (∫ b in Set.Icc (0 : ℝ) ‖w‖,
        NeuralNetwork.threshold (inner ℝ w x - b) *
          (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
      (∫ b in Set.Icc (0 : ℝ) ‖w‖,
        NeuralNetwork.threshold (inner ℝ (-w) x - b) *
          (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) := by
  by_cases hw0 : ‖w‖ = 0
  · -- Case ‖w‖ = 0: both sides are 0 (division by 0 yields 0, integrals over {0} are 0)
    have hbar : barronCosineBump w θ x = 0 := by
      simp only [barronCosineBump_def]
      rw [ite_eq_left hw0]
    have hRHS : (∫ b in Set.Icc (0 : ℝ) ‖w‖,
        NeuralNetwork.threshold (inner ℝ w x - b) * (-Real.sin (2 * π * b + 2 * π * θ) / ‖w‖)) +
        (∫ b in Set.Icc (0 : ℝ) ‖w‖,
          NeuralNetwork.threshold (inner ℝ (-w) x - b) *
            (-Real.sin (2 * π * b - 2 * π * θ) / ‖w‖)) = 0 := by
      rw [hw0]
      simp
    rw [hbar, hRHS]
  · -- Case ‖w‖ ≠ 0
    by_cases ha_nonneg : 0 ≤ inner ℝ w x
    · exact (barronCosineBump_sin_repr_pos w θ x hx hw0 ha_nonneg).symm
    · have ha_neg : inner ℝ w x < 0 := not_le.mp ha_nonneg
      exact (barronCosineBump_sin_repr_neg w θ x hx hw0 ha_neg).symm

/-! ### The density of the signed measure on threshold neurons -/

/-- The density, with respect to Lebesgue measure in the weight `w` and the bias `b`, of the signed
measure that represents `f - f 0` by threshold neurons:
`-4π sin(2πb + 2πθ(w)) |f̂(w)|` for `0 ≤ b ≤ ‖w‖`, and `0` for all other `b`. -/
noncomputable def thresholdDensity (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  if b ∈ Set.Icc (0 : ℝ) ‖w‖ then
    -4 * π * Real.sin (2 * π * b + 2 * π * fourierPhase f w) * fourierMagnitude f w
  else 0

/-- The defining formula of `thresholdDensity`, for rewriting. -/
theorem thresholdDensity_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : thresholdDensity f w b = if b ∈ Set.Icc (0 : ℝ) ‖w‖ then
      -4 * π * Real.sin (2 * π * b + 2 * π * fourierPhase f w) * fourierMagnitude f w else 0 := rfl

lemma measurable_thresholdDensity {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ => thresholdDensity f p.1 p.2 := by
  have hc := (continuous_fourierTransform hf).measurable
  have hphase : Measurable (fourierPhase f) := (Complex.measurable_arg.comp hc).div_const _
  have hmag : Measurable (fourierMagnitude f) := hc.norm
  simp only [thresholdDensity_def]
  exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.norm)) (by fun_prop) measurable_const

lemma abs_thresholdDensity_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : |thresholdDensity f w b| ≤
      (Set.Icc (0 : ℝ) ‖w‖).indicator (fun _ => 4 * π * fourierMagnitude f w) b := by
  have hmag : 0 ≤ fourierMagnitude f w := norm_nonneg _
  by_cases hb : b ∈ Set.Icc (0 : ℝ) ‖w‖
  · have hsin := Real.abs_sin_le_one (2 * π * b + 2 * π * fourierPhase f w)
    have hfactor : |-4 * π * Real.sin (2 * π * b + 2 * π * fourierPhase f w)| ≤ 4 * π := by
      rw [abs_mul, neg_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * π)]
      exact mul_le_of_le_one_right (by positivity) hsin
    simp only [thresholdDensity_def, ite_eq_left hb, Set.indicator_of_mem hb]
    exact (abs_mul _ _).trans_le (mul_le_mul hfactor (abs_of_nonneg hmag).le (abs_nonneg _)
      (by positivity))
  · rw [thresholdDensity_def, ite_eq_right hb, Set.indicator_of_notMem hb, abs_zero]

private lemma integrable_indicator_Icc_const (r c : ℝ) :
    Integrable ((Set.Icc (0 : ℝ) r).indicator fun _ => c) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

/-- For a fixed weight the density has mass at most twice the Barron integrand. -/
lemma integral_abs_thresholdDensity_le (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ b, |thresholdDensity f w b| ≤ 2 * barronIntegrand f w := by
  have hvol : volume.real (Set.Icc (0 : ℝ) ‖w‖) = ‖w‖ := by
    rw [Real.volume_real_Icc_of_le (norm_nonneg w), sub_zero]
  calc
    ∫ b, |thresholdDensity f w b|
        ≤ ∫ b, (Set.Icc (0 : ℝ) ‖w‖).indicator (fun _ => 4 * π * fourierMagnitude f w) b :=
          integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
            (integrable_indicator_Icc_const _ _) (.of_forall (abs_thresholdDensity_le f w))
    _ = ‖w‖ * (4 * π * fourierMagnitude f w) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, hvol, smul_eq_mul]
    _ = 2 * barronIntegrand f w := by
          rw [barronIntegrand_def]
          ring

lemma integrable_thresholdDensity {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f)
    (hbarron : Integrable (barronIntegrand f)) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) × ℝ => thresholdDensity f p.1 p.2 := by
  have hm := measurable_thresholdDensity hf
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun w => ?_, ?_⟩
  · exact (integrable_indicator_Icc_const _ _).mono'
      (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall (abs_thresholdDensity_le f w))
  · refine (hbarron.const_mul 2).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
      (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_abs_thresholdDensity_le f w

lemma integral_prod_abs_thresholdDensity_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hbarron : Integrable (barronIntegrand f)) :
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, |thresholdDensity f p.1 p.2| ≤ 2 * barronNorm f := by
  have hi := (integrable_thresholdDensity hf hbarron).abs
  calc
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, |thresholdDensity f p.1 p.2|
        = ∫ w, ∫ b, |thresholdDensity f w b| := integral_prod _ hi
    _ ≤ ∫ w, 2 * barronIntegrand f w :=
        integral_mono hi.integral_prod_left (hbarron.const_mul 2)
          (integral_abs_thresholdDensity_le f)
    _ = 2 * barronNorm f := integral_const_mul _ _

/-- The integral against the density for a fixed weight, as an integral over `[0, ‖w‖]`. -/
private lemma integral_thresholdDensity_mul (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (h : ℝ → ℝ) :
    ∫ b, thresholdDensity f w b * h b = ∫ b in Set.Icc (0 : ℝ) ‖w‖,
      -4 * π * Real.sin (2 * π * b + 2 * π * fourierPhase f w) * fourierMagnitude f w * h b := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun b => ?_)
  by_cases hb : b ∈ Set.Icc (0 : ℝ) ‖w‖
  · simp only [thresholdDensity_def, ite_eq_left hb, Set.indicator_of_mem hb]
  · simp only [thresholdDensity_def, ite_eq_right hb, Set.indicator_of_notMem hb, zero_mul]

/-- The cosine bump of the weight `w`, multiplied by the Barron integrand, is the mean of the
threshold representations with the weights `w` and `-w`. -/
private lemma barronCosineBump_mul_barronIntegrand (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    barronCosineBump w (fourierPhase f w) x * barronIntegrand f w =
      ((∫ b, thresholdDensity f w b * NeuralNetwork.threshold (inner ℝ w x - b)) +
        ∫ b, thresholdDensity f (-w) b * NeuralNetwork.threshold (inner ℝ (-w) x - b)) / 2 := by
  have hphase (b : ℝ) : Real.sin (2 * π * b + 2 * π * fourierPhase f (-w)) =
      Real.sin (2 * π * b - 2 * π * fourierPhase f w) := by
    have h (v) : 2 * π * fourierPhase f v = Complex.arg (fourierTransform f v) := by
      rw [fourierPhase_def, mul_div_cancel₀ _ (by positivity)]
    rw [h, h, fourierTransform_neg_eq_conj, sin_add_arg_star]
  simp only [integral_thresholdDensity_mul, hphase, fourierMagnitude_neg, norm_neg]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [barronIntegrand_def]
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [barronCosineBump_sin_repr w _ x hx, add_mul, add_div]
  congr 1
  all_goals
    rw [← integral_mul_const, ← integral_div]
    refine integral_congr_ae (.of_forall fun b => ?_)
    dsimp only
    rw [barronIntegrand_def]
    field_simp
    ring

private lemma measurable_threshold_inner_sub (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      NeuralNetwork.threshold (inner ℝ p.1 x - p.2) := by
  simp only [NeuralNetwork.threshold_def]
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
    measurable_const

private lemma norm_threshold_le_one (z : ℝ) : ‖NeuralNetwork.threshold z‖ ≤ 1 := by
  rw [NeuralNetwork.threshold_def]
  split_ifs <;> simp

/-- Representation of `f x - f 0` on the unit ball by threshold neurons. -/
lemma integral_thresholdDensity_mul_threshold {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf : Integrable f) (hbarron : Integrable (barronIntegrand f))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, thresholdDensity f p.1 p.2 *
      NeuralNetwork.threshold (inner ℝ p.1 x - p.2) = f x - f 0 := by
  have hfhat := integrable_fourierTransform_of_barronIntegrand hf hbarron
  have hi := (integrable_thresholdDensity hf hbarron).mul_bdd
    (measurable_threshold_inner_sub x).aestronglyMeasurable
    (.of_forall fun p => norm_threshold_le_one _)
  set A : EuclideanSpace ℝ (Fin d) → ℝ := fun w =>
    ∫ b, thresholdDensity f w b * NeuralNetwork.threshold (inner ℝ w x - b) with hA
  have hAi : Integrable A := hi.integral_prod_left
  calc
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, thresholdDensity f p.1 p.2 *
        NeuralNetwork.threshold (inner ℝ p.1 x - p.2) = ∫ w, A w := integral_prod _ hi
    _ = ∫ w, (A w + A (-w)) / 2 := by
        rw [integral_div, integral_add hAi hAi.comp_neg, integral_neg_eq_self]
        ring
    _ = ∫ w, barronCosineBump w (fourierPhase f w) x * barronIntegrand f w :=
        integral_congr_ae (.of_forall fun w => (barronCosineBump_mul_barronIntegrand f w hx).symm)
    _ = f x - f 0 := (barron_real_part hfhat x (barron_diff_exp hf_cont hf hfhat x)).symm

/-- Splitting off the last coordinate preserves the volume. -/
private lemma measurePreserving_weight_bias : MeasurePreserving (fun wb : Fin (d + 1) → ℝ =>
    ((EuclideanSpace.equiv (Fin d) ℝ).symm fun j => wb j.castSucc, wb (Fin.last d))) := by
  have h := (((PiLp.volume_preserving_toLp (Fin d)).prod (MeasurePreserving.id volume)).comp
    Measure.measurePreserving_swap).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d))
  convert h using 1
  funext wb
  simp only [Function.comp_apply, Prod.map, Prod.swap, id_eq, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply, Fin.removeNth_last]
  rfl

/-- An integrable density `D` on the weight space gives an infinite-width network with the signed
measure `D dw`: its mass is `∫ |D|` and its values are integrals against `D`. -/
lemma exists_infiniteWidthNetwork_of_density (σ : ℝ → ℝ) {p : ℕ} {D : (Fin p → ℝ) → ℝ}
    (hD : Measurable D) (hDi : Integrable D) :
    ∃ net : InfiniteWidth.InfiniteWidthNetwork σ p, net.mass σ = ∫ w, |D w| ∧
      ∀ (φ : (Fin p → ℝ) → ℝ) (c : ℝ), Measurable φ → (∀ w, ‖φ w‖ ≤ c) →
        net.eval σ φ = ∫ w, D w * φ w := by
  have hpos := isFiniteMeasure_withDensity_ofReal hDi.2
  have hneg := isFiniteMeasure_withDensity_ofReal hDi.neg.2
  let j : JordanDecomposition (Fin p → ℝ) :=
    { posPart := volume.withDensity fun w => ENNReal.ofReal (D w)
      negPart := volume.withDensity fun w => ENNReal.ofReal (-D w)
      posPart_finite := hpos
      negPart_finite := hneg
      mutuallySingular := withDensity_ofReal_mutuallySingular hD }
  refine ⟨⟨j.toSignedMeasure⟩, ?_, fun φ c hφ hc => ?_⟩
  · rw [InfiniteWidth.InfiniteWidthNetwork.mass, j.toJordanDecomposition_toSignedMeasure]
    exact Sampling.measureReal_withDensity_ofReal_add_neg hDi
  · rw [InfiniteWidth.InfiniteWidthNetwork.eval, j.toJordanDecomposition_toSignedMeasure]
    exact Sampling.integral_withDensity_ofReal_sub_neg hDi hφ.aestronglyMeasurable (.of_forall hc)

/-- **Theorem 3.1** (Based on Barron 1993; Telgarsky 2021).
If `∫ ‖∇̂f(w)‖ dw < ∞` and `f ∈ L¹` is continuous (then `f̂ ∈ L¹`), then for ‖x‖ ≤ 1:
```
f(x) - f(0) = ∫ [(cos(2πwᵀx+2πθ(w)) - cos(2πθ(w))) / (2π‖w‖)] · ‖∇̂f(w)‖ dw
```
and moreover f(x) - f(0) equals an integral against a signed measure on threshold neurons
whose mass is at most `2 · ‖f‖_Barron`.

The signed measure has the density `thresholdDensity f` with respect to Lebesgue measure in the
weight and the bias. -/
theorem barronTheorem
    {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_cont : Continuous f)
    (hf_L1 : Integrable f volume)
    (hbarron : Integrable (barronIntegrand f) volume) :
    ∃ (net : Approximation.InfiniteWidth.InfiniteWidthNetwork NeuralNetwork.threshold (d + 1)),
      Approximation.InfiniteWidth.InfiniteWidthNetwork.mass NeuralNetwork.threshold net ≤
        2 * barronNorm f ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
        f x - f 0 =
          Approximation.InfiniteWidth.InfiniteWidthNetwork.eval NeuralNetwork.threshold net
            (fun wb => NeuralNetwork.threshold
              (inner ℝ
                ((EuclideanSpace.equiv (Fin d) ℝ).symm
                  (fun (j : Fin d) => wb j.castSucc))
                x - wb (Fin.last d))) := by
  have hD := measurable_thresholdDensity hf_L1
  have hDi := integrable_thresholdDensity hf_L1 hbarron
  have hΦ := measurePreserving_weight_bias (d := d)
  have hint {F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hF : Measurable F) :
      ∫ wb : Fin (d + 1) → ℝ, F ((EuclideanSpace.equiv (Fin d) ℝ).symm fun j => wb j.castSucc,
        wb (Fin.last d)) = ∫ p, F p := by
    rw [← hΦ.map_eq, integral_map hΦ.aemeasurable hF.aestronglyMeasurable]
  obtain ⟨net, hmass, heval⟩ := exists_infiniteWidthNetwork_of_density NeuralNetwork.threshold
    (hD.comp hΦ.measurable) (hΦ.integrable_comp_of_integrable hDi)
  refine ⟨net, ?_, fun x hx => ?_⟩
  · exact hmass.trans_le ((hint (continuous_abs.measurable.comp hD)).trans_le
      (integral_prod_abs_thresholdDensity_le hf_L1 hbarron))
  · have hthr := measurable_threshold_inner_sub x
    have h := (hint (hD.mul hthr)).trans
      (integral_thresholdDensity_mul_threshold hf_cont hf_L1 hbarron hx)
    exact h.symm.trans (heval _ 1 (hthr.comp hΦ.measurable) fun _ => norm_threshold_le_one _).symm

/-! ### Barron norm examples -/

/-- The Gaussian `(2 π σ²) ^ (-d/2) exp (-‖x‖² / (2 σ²))`, whose Fourier transform is
`exp (-2 π² σ² ‖w‖²)`. The notes have the exponent `d/2` in the first factor, which is a
misprint. -/
noncomputable def gaussian (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))

/-- The Fourier transform of the Gaussian (Section 3.2 of the notes). -/
theorem fourierTransform_gaussian {σ : ℝ} (hσ : 0 < σ) (w : EuclideanSpace ℝ (Fin d)) :
    fourierTransform (gaussian σ) w = (Real.exp (-(2 * π ^ 2 * σ ^ 2 * ‖w‖ ^ 2)) : ℝ) := by
  have h := fourier_gaussian_innerProductSpace (b := ((1 / (2 * σ ^ 2) : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) w
  have hp : 0 < 2 * π * σ ^ 2 := by positivity
  have hb : (π : ℂ) / ((1 / (2 * σ ^ 2) : ℝ) : ℂ) = ((2 * π * σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hf : (fun x => (gaussian σ x : ℂ)) = fun x : EuclideanSpace ℝ (Fin d) =>
      (((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        cexp (-((1 / (2 * σ ^ 2) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    rw [gaussian, smul_eq_mul]
    push_cast
    congr 2
    ring
  rw [fourierTransform_eq_fourier, hf, fourier_eq']
  simp only [smul_comm _ (((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)]
  rw [integral_smul, ← fourier_eq', h, hb, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    show ((d : ℂ) / 2) = ((d / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hp.le,
    ← Complex.ofReal_mul, ← Real.rpow_add hp, show -(d : ℝ) / 2 + d / 2 = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp

/-- **The Barron norm of a Gaussian** (Section 3.2 of the notes; compare Barron 1993, Section IX,
example 4). It is at most `√(2 π d) / (2 π σ²) ^ ((d + 1) / 2)`, hence at most `√(2 π d)` if
`2 π σ² ≥ 1`. The bound in the notes is for `∫ ‖w‖ |f̂(w)| dw`, without the factor `2 π`. -/
theorem gaussian_barronNorm_bound {σ : ℝ} (hσ : 0 < σ) :
    barronNorm (gaussian σ (d := d)) ≤
      √(2 * π * d) / (2 * π * σ ^ 2) ^ ((d + 1 : ℝ) / 2) := by
  have hs : 0 < 4 * π ^ 2 * σ ^ 2 := by positivity
  have hsq : √(4 * π ^ 2 * σ ^ 2) = 2 * π * σ := by
    rw [show 4 * π ^ 2 * σ ^ 2 = (2 * π * σ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h := ProbabilityTheory.integral_map_inv_sqrt_smul_stdGaussian_eq_smul
    (E := EuclideanSpace ℝ (Fin d)) hs fun w => ‖w‖
  have hp : 0 < 2 * π * σ ^ 2 := by positivity
  rw [integral_map (by fun_prop) (by fun_prop), hsq, finrank_euclideanSpace_fin,
    show 4 * π ^ 2 * σ ^ 2 / (2 * π) = 2 * π * σ ^ 2 by field_simp; ring] at h
  simp only [norm_smul, integral_const_mul] at h
  have h2 := TauCeti.Probability.integral_norm_stdGaussian_le (EuclideanSpace ℝ (Fin d))
  have hB : barronNorm (gaussian σ (d := d)) =
      2 * π * ∫ z : EuclideanSpace ℝ (Fin d), rexp (-(4 * π ^ 2 * σ ^ 2 * ‖z‖ ^ 2 / 2)) • ‖z‖ := by
    rw [barronNorm, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [barronIntegrand, fourierMagnitude, fourierTransform_gaussian hσ, Complex.norm_real,
      Real.norm_eq_abs, Real.abs_exp, smul_eq_mul]
    rw [show 4 * π ^ 2 * σ ^ 2 * ‖w‖ ^ 2 / 2 = 2 * π ^ 2 * σ ^ 2 * ‖w‖ ^ 2 by ring]
    ring
  have hsP : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hB, add_div, Real.rpow_add hp, ← Real.sqrt_eq_rpow, hsP, Real.sqrt_mul (by positivity),
    le_div_iff₀ (by positivity)]
  rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_eq_iff (by positivity),
    smul_eq_mul] at h
  calc _ = √(2 * π) * ∫ x, ‖x‖ ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [h]; ring
    _ ≤ √(2 * π) * √d := by
        rw [finrank_euclideanSpace_fin] at h2
        exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)

end Approximation.BarronNorm

end
