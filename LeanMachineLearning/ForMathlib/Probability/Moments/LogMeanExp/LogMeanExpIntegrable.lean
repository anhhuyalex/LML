/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The log-mean-exponential of a variable with an integrable exponential

Let `X` and `exp X` be integrable. For a weight `t ∈ [0, 1]` the log-mean-exponential
`Λ_t(X) = t⁻¹ log 𝔼 exp (t X)` is finite, and it is between `𝔼 X` and `log 𝔼 exp X`. This file has
two results on the dependence on `X` that need no bound for `X`.

## Main results

* `ProbabilityTheory.integral_le_logMeanExp`, `ProbabilityTheory.logMeanExp_le_log_integral_exp`:
  the two bounds.
* `ProbabilityTheory.exp_logMeanExp_sub_le`: if `exp (X - Y) ≤ 1 + exp (b - t Y) R`, then
  `exp (Λ_t(X) - Λ_t(Y)) ≤ 1 + exp (b - t Λ_t(Y)) 𝔼 R`. The inequality has the same form before and
  after the step, so it can be used again if the log-mean-exponential is iterated.
* `ProbabilityTheory.logMeanExp_sub_le_exp_mul_integral`: if `X - Y ≤ exp (b - t X) R`, then
  `Λ_t(X) - Λ_t(Y) ≤ exp (b - t Λ_t(X)) 𝔼 R`, a second inequality of this kind.
* `ProbabilityTheory.tendsto_logMeanExp_of_dominated`: dominated convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {t : ℝ}

/-- If `exp X` is integrable for a finite measure, then so is `exp (t X)` for `t ∈ [0, 1]`. -/
theorem integrable_exp_mul_of_integrable_exp [IsFiniteMeasure μ]
    (he : Integrable (fun ω => Real.exp (X ω)) μ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => Real.exp (t * X ω)) μ :=
  integrable_exp_mul_of_le_of_le (a := 0) (b := 1) (by simp) (by simpa using he) ht.1 ht.2

variable [IsProbabilityMeasure μ]

/-- **The mean is a lower bound** of the log-mean-exponential for weights in `[0, 1]`. -/
theorem integral_le_logMeanExp (hX : Integrable X μ) (he : Integrable (fun ω => Real.exp (X ω)) μ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ ω, X ω ∂μ ≤ logMeanExp X μ t :=
  (logMeanExp_zero X μ).symm.trans_le (monotoneOn_logMeanExp hX
    (integrable_exp_mul_of_integrable_exp he ⟨le_rfl, zero_le_one⟩)
    (integrable_exp_mul_of_integrable_exp he ht) ht.1)

/-- **The value at the weight `1` is an upper bound** for weights in `[0, 1]`. -/
theorem logMeanExp_le_log_integral_exp (hX : Integrable X μ)
    (he : Integrable (fun ω => Real.exp (X ω)) μ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    logMeanExp X μ t ≤ Real.log (∫ ω, Real.exp (X ω) ∂μ) :=
  (monotoneOn_logMeanExp hX (integrable_exp_mul_of_integrable_exp he ht)
    (integrable_exp_mul_of_integrable_exp he ⟨zero_le_one, le_rfl⟩) ht.2).trans_eq
      (logMeanExp_one X μ)

/-- The pointwise step of `exp_logMeanExp_sub_le`: the tangent of `z ↦ z ^ t` at `w` bounds
`exp (t x)` when `exp (x - y) ≤ 1 + exp (b - t y) r`. -/
private theorem exp_mul_le_rpow_mul_add {t w x y b r : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hw : 0 < w)
    (h : Real.exp (x - y) ≤ 1 + Real.exp (b - t * y) * r) :
    Real.exp (t * x) ≤
      w ^ t * ((1 - t + t / w) * Real.exp (t * y) + t / w * Real.exp b * r) := by
  have ht0 := ht.1
  have h1 := rpow_one_add_le_one_add_mul_self
    (s := Real.exp (x - y) / w - 1) (by linarith [div_pos (Real.exp_pos (x - y)) hw]) ht.1 ht.2
  rw [add_sub_cancel, Real.div_rpow (Real.exp_pos _).le hw.le, ← Real.exp_mul,
    div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp (x - y) / w * Real.exp (t * y) ≤
      (Real.exp (t * y) + Real.exp b * r) / w := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h
      (Real.exp_pos _).le).trans_eq ?_) hw.le
    rw [Real.exp_sub]
    field_simp
  calc Real.exp (t * x) = Real.exp ((x - y) * t) * Real.exp (t * y) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ (1 + t * (Real.exp (x - y) / w - 1)) * w ^ t * Real.exp (t * y) := by gcongr
    _ = w ^ t * ((1 - t) * Real.exp (t * y) +
        t * (Real.exp (x - y) / w * Real.exp (t * y))) := by ring
    _ ≤ w ^ t * ((1 - t) * Real.exp (t * y) +
        t * ((Real.exp (t * y) + Real.exp b * r) / w)) := by gcongr
    _ = _ := by ring

/-- **One step for an exponential error.** Let `t ∈ [0, 1]` and `R ≥ 0`. If
`exp (X - Y) ≤ 1 + exp (b - t Y) R`, then `exp (Λ_t(X) - Λ_t(Y)) ≤ 1 + exp (b - t Λ_t(Y)) 𝔼 R`. -/
theorem exp_logMeanExp_sub_le (ht : t ∈ Set.Icc (0 : ℝ) 1) (hX : Integrable X μ)
    (hXe : Integrable (fun ω => Real.exp (t * X ω)) μ) (hY : Integrable Y μ)
    (hYe : Integrable (fun ω => Real.exp (t * Y ω)) μ) {R : Ω → ℝ} (hR : Integrable R μ)
    (hR0 : 0 ≤ᵐ[μ] R) {b : ℝ}
    (h : ∀ᵐ ω ∂μ, Real.exp (X ω - Y ω) ≤ 1 + Real.exp (b - t * Y ω) * R ω) :
    Real.exp (logMeanExp X μ t - logMeanExp Y μ t) ≤
      1 + Real.exp (b - t * logMeanExp Y μ t) * ∫ ω, R ω ∂μ := by
  have hI0 : 0 ≤ ∫ ω, R ω ∂μ := integral_nonneg_of_ae hR0
  set w := 1 + Real.exp (b - t * logMeanExp Y μ t) * ∫ ω, R ω ∂μ with hw
  have hw0 : 0 < w := by positivity
  rw [← Real.le_log_iff_exp_le hw0, sub_le_iff_le_add']
  rcases ht.1.eq_or_lt with rfl | ht0
  · -- the tangent of the logarithm at `w`
    simp only [zero_mul, sub_zero] at h hw
    have hb : Integrable (fun ω => Y ω + (Real.log w - 1) + (1 + Real.exp b * R ω) / w) μ :=
      (hY.add (integrable_const _)).add (((integrable_const _).add (hR.const_mul _)).div_const _)
    rw [logMeanExp_zero, logMeanExp_zero]
    refine (integral_mono_ae hX hb (h.mono fun ω hω => ?_)).trans_eq ?_
    · have h1 := Real.add_one_le_exp (X ω - Y ω - Real.log w)
      rw [Real.exp_sub, Real.exp_log hw0] at h1
      have h2 := div_le_div_of_nonneg_right hω hw0.le
      dsimp only
      linarith
    · rw [integral_add (f := fun ω => Y ω + (Real.log w - 1))
        (g := fun ω => (1 + Real.exp b * R ω) / w) (hY.add (integrable_const _))
        (((integrable_const _).add (hR.const_mul _)).div_const _), integral_add hY
        (integrable_const _), integral_div, integral_add (integrable_const _) (hR.const_mul _),
        integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul,
        ← hw, div_self hw0.ne']
      ring
  · -- the tangent of the power with the exponent `t` at `w`
    have hL : Real.exp (t * logMeanExp Y μ t) = ∫ ω, Real.exp (t * Y ω) ∂μ :=
      exp_mul_logMeanExp hYe
    have hb : Integrable (fun ω => w ^ t * ((1 - t + t / w) * Real.exp (t * Y ω) +
        t / w * Real.exp b * R ω)) μ :=
      ((hYe.const_mul _).add (hR.const_mul _)).const_mul _
    have key : ∫ ω, Real.exp (t * X ω) ∂μ ≤ w ^ t * Real.exp (t * logMeanExp Y μ t) := by
      refine (integral_mono_ae hXe hb
        (h.mono fun ω hω => exp_mul_le_rpow_mul_add ht hw0 hω)).trans_eq ?_
      rw [integral_const_mul, integral_add (hYe.const_mul _) (hR.const_mul _),
        integral_const_mul, integral_const_mul, ← hL]
      have e : Real.exp b * ∫ ω, R ω ∂μ = (w - 1) * Real.exp (t * logMeanExp Y μ t) := by
        rw [hw, Real.exp_sub]
        field_simp
        ring
      rw [mul_assoc (t / w), e]
      field_simp
      ring
    rw [logMeanExp_of_ne_zero ht0.ne' X, inv_mul_le_iff₀ ht0]
    refine (Real.log_le_log (integral_exp_pos hXe) key).trans_eq ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hw0]
    ring

/-- **One step for an error with a weight.** Let `t ≥ 0`. If `X - Y ≤ exp (b - t X) R`, then
`Λ_t(X) - Λ_t(Y) ≤ exp (b - t Λ_t(X)) 𝔼 R`. -/
theorem logMeanExp_sub_le_exp_mul_integral (ht : 0 ≤ t) (hX : t = 0 → Integrable X μ)
    (hXe : Integrable (fun ω => Real.exp (t * X ω)) μ) (hY : t = 0 → Integrable Y μ)
    (hYe : Integrable (fun ω => Real.exp (t * Y ω)) μ) {R : Ω → ℝ} (hR : Integrable R μ) {b : ℝ}
    (h : ∀ᵐ ω ∂μ, X ω - Y ω ≤ Real.exp (b - t * X ω) * R ω) :
    logMeanExp X μ t - logMeanExp Y μ t ≤
      Real.exp (b - t * logMeanExp X μ t) * ∫ ω, R ω ∂μ := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp only [zero_mul, sub_zero, logMeanExp_zero] at h ⊢
    rw [← integral_sub (hX rfl) (hY rfl), ← integral_const_mul]
    exact integral_mono_ae ((hX rfl).sub (hY rfl)) (hR.const_mul _) h
  have hL := exp_mul_logMeanExp hXe
  set c := Real.exp (b - t * logMeanExp X μ t) * ∫ ω, R ω ∂μ with hc
  -- the tangent of the exponential function at `-(t c)`
  have hb : Integrable (fun ω => Real.exp (-(t * c)) * ((1 + t * c) * Real.exp (t * X ω) -
      t * Real.exp b * R ω)) μ := ((hXe.const_mul _).sub (hR.const_mul _)).const_mul _
  have key : Real.exp (t * (logMeanExp X μ t - c)) ≤ ∫ ω, Real.exp (t * Y ω) ∂μ := by
    refine Eq.trans_le ?_ (integral_mono_ae hb hYe (h.mono fun ω hω => ?_))
    · rw [integral_const_mul, integral_sub (hXe.const_mul _) (hR.const_mul _), integral_const_mul,
        integral_const_mul, ← hL, mul_sub, sub_eq_neg_add, Real.exp_add, hc, Real.exp_sub]
      field_simp
      ring
    · have h1 := Real.add_one_le_exp (t * c - t * (X ω - Y ω))
      have h2 : Real.exp (t * Y ω) = Real.exp (-(t * c)) * (Real.exp (t * X ω) *
          Real.exp (t * c - t * (X ω - Y ω))) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h3 := mul_le_mul_of_nonneg_left hω (Real.exp_pos (t * X ω)).le
      rw [← mul_assoc, ← Real.exp_add, add_sub_cancel] at h3
      dsimp only
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (t * X ω)).le)
      linarith [mul_le_mul_of_nonneg_left h3 ht]
  rw [sub_le_comm, logMeanExp_of_ne_zero ht0.ne' Y, le_inv_mul_iff₀ ht0]
  exact (Real.le_log_iff_exp_le (integral_exp_pos hYe)).2 key

/-- **Dominated convergence for the log-mean-exponential.** -/
theorem tendsto_logMeanExp_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Ω → ℝ} (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ) {A B : Ω → ℝ}
    (hA : t = 0 → Integrable A μ) (hB : Integrable B μ)
    (hFA : ∀ᶠ i in l, ∀ᵐ ω ∂μ, |F i ω| ≤ A ω)
    (hFB : ∀ᶠ i in l, ∀ᵐ ω ∂μ, Real.exp (t * F i ω) ≤ B ω)
    (hXe : Integrable (fun ω => Real.exp (t * X ω)) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun i => F i ω) l (𝓝 (X ω))) :
    Tendsto (fun i => logMeanExp (F i) μ t) l (𝓝 (logMeanExp X μ t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [logMeanExp_zero]
    exact tendsto_integral_filter_of_dominated_convergence A hF hFA (hA rfl) h
  · simp only [logMeanExp_of_ne_zero ht]
    refine ((tendsto_integral_filter_of_dominated_convergence B
      (hF.mono fun i hi => Real.continuous_exp.comp_aestronglyMeasurable (hi.const_mul t))
      (hFB.mono fun i hi => hi.mono fun ω hω => ?_) hB (h.mono fun ω hω =>
        (Real.continuous_exp.tendsto _).comp (hω.const_mul t))).log
          (integral_exp_pos hXe).ne').const_mul _
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]

end ProbabilityTheory
