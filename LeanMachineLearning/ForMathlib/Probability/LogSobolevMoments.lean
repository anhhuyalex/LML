/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Integral.Entropy.Perturbation
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Moments from the logarithmic Sobolev inequality

A probability measure that satisfies the logarithmic Sobolev inequality with constant `C` satisfies
a whole hierarchy of Poincaré inequalities, `‖f - E f‖_q² ≤ C (q - 1) ‖∇f‖_q²` for all `q ≥ 2`. The
proof bounds the derivative of `p ↦ ‖f‖_p²`, which is an entropy, and integrates it from `2` to
`q`. This step is stated for a random variable `f = exp X` and an abstract length `W` of its
gradient, so that it also applies to discrete gradients
(`LeanMachineLearning.ForMathlib.Probability.MarkovChain.LogSobolevMoments`).

## Main results

* `ProbabilityTheory.lpNorm_exp_sq_le_of_entropy_le`: moments from entropy bounds.
* `MeasureTheory.Measure.PoincareInequality.memLp_two`: a smooth function with a square-integrable
  gradient is square-integrable.
* `MeasureTheory.Measure.LogSobolevInequality.memLp_two_and_variance_le`: the logarithmic Sobolev
  inequality implies the Poincaré inequality with the same constant, on every normed space.
* `MeasureTheory.Measure.LogSobolevInequality.memLp_and_lpNorm_sq_le`:
  `‖f‖_q² ≤ ‖f‖_2² + C (q - 2) ‖∇f‖_q²`.
* `MeasureTheory.Measure.LogSobolevInequality.memLp_and_lpNorm_sub_integral_sq_le`: the `L^q`
  Poincaré inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.5.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X W : Ω → ℝ} {q : ℝ}

/-- Hölder's inequality with the exponents `p / (p - 2)` and `p / 2`. -/
private theorem integral_exp_mul_sq_le [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 < p) (hpq : p ≤ q)
    (hX : AEMeasurable X μ) {B : ℝ} (hB : ∀ x, |X x| ≤ B) (hW0 : ∀ x, 0 ≤ W x)
    (hW : MemLp W (ENNReal.ofReal q) μ) :
    ∫ x, exp ((p - 2) * X x) * W x ^ 2 ∂μ ≤
      mgf X μ p ^ ((p - 2) / p) * lpNorm W (ENNReal.ofReal q) μ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hWp : MemLp W (ENNReal.ofReal p) μ := hW.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  have hconj : (p / (p - 2)).HolderConjugate (p / 2) := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_div (by linarith)).2 (by linarith), ?_⟩
    field_simp
    ring
  have hexp : MemLp (fun x => exp ((p - 2) * X x)) (ENNReal.ofReal (p / (p - 2))) μ := by
    refine MemLp.of_bound (by fun_prop) (exp ((p - 2) * B)) (ae_of_all _ fun x => ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB x)) (by linarith)
  have hsq : MemLp (fun x => W x ^ 2) (ENNReal.ofReal (p / 2)) μ := by
    have h1 := hWp.norm_rpow_div (q := 2) (by simp) (by simp)
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    refine h1.congr_norm (hWp.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => ?_)
    simp
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg hconj (ae_of_all _ fun x => (exp_pos _).le)
    (ae_of_all _ fun x => sq_nonneg _) hexp hsq).trans ?_
  have h1 (x : Ω) : exp ((p - 2) * X x) ^ (p / (p - 2)) = exp (p * X x) := by
    rw [← exp_mul]
    congr 1
    field_simp
  have h2 (x : Ω) : (W x ^ 2) ^ (p / 2) = ‖W x‖ ^ p := by
    rw [norm_of_nonneg (hW0 x), ← rpow_natCast, ← rpow_mul (hW0 x)]
    congr 1
    push_cast
    ring
  have h3 : (∫ x, ‖W x‖ ^ p ∂μ) ^ (1 / (p / 2)) = lpNorm W (ENNReal.ofReal p) μ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hWp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← rpow_natCast,
      ← rpow_mul (integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _)]
    congr 1
    push_cast
    ring
  simp only [h1, h2, h3]
  rw [one_div_div]
  have h4 : lpNorm W (ENNReal.ofReal p) μ ≤ lpNorm W (ENNReal.ofReal q) μ := by
    exact ENNReal.toReal_mono hW.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h4 2)
    (rpow_nonneg mgf_nonneg _)

private theorem lpNorm_exp_sq_eq_mgf_rpow {p : ℝ} (hp : 0 < p) (hX : AEMeasurable X μ) :
    lpNorm (fun x => exp (X x)) (ENNReal.ofReal p) μ ^ 2 = mgf X μ p ^ (2 / p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (by fun_prop), ENNReal.toReal_ofReal hp.le]
  simp only [norm_of_nonneg (exp_pos _).le, ← exp_mul, mgf, mul_comm p]
  rw [← rpow_natCast, ← rpow_mul (integral_nonneg fun x => (exp_pos _).le)]
  congr 1
  push_cast
  ring

/-- **Moments from entropy bounds.** Let `X` be a bounded random variable and `W ≥ 0`. If
`Ent (exp (p X)) ≤ C p² / 2 · E[exp ((p - 2) X) W²]` for `2 < p < q`, then `f = exp X` satisfies
`‖f‖_q² ≤ ‖f‖_2² + C (q - 2) ‖W‖_q²`. Here `W` plays the role of the norm of the gradient of `f`. -/
theorem lpNorm_exp_sq_le_of_entropy_le [IsProbabilityMeasure μ] (hq : 2 ≤ q) {C : ℝ} (hC : 0 ≤ C)
    (hX : AEMeasurable X μ) {B : ℝ} (hB : ∀ x, |X x| ≤ B) (hW0 : ∀ x, 0 ≤ W x)
    (hW : MemLp W (ENNReal.ofReal q) μ)
    (h : ∀ p ∈ Ioo 2 q, μ.entropy (fun x => exp (p * X x)) ≤
      C * p ^ 2 / 2 * ∫ x, exp ((p - 2) * X x) * W x ^ 2 ∂μ) :
    lpNorm (fun x => exp (X x)) (ENNReal.ofReal q) μ ^ 2 ≤
      lpNorm (fun x => exp (X x)) 2 μ ^ 2 +
        C * (q - 2) * lpNorm W (ENNReal.ofReal q) μ ^ 2 := by
  have hint (t : ℝ) : Integrable (fun x => exp (t * X x)) μ :=
    integrable_exp_mul_of_mem_Icc hX (ae_of_all _ fun x => abs_le.1 (hB x))
  have huniv (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
    rw [show integrableExpSet X μ = univ from eq_univ_of_forall hint, interior_univ]
    trivial
  have hmgf (t : ℝ) : 0 < mgf X μ t := mgf_pos (hint t)
  let G : ℝ → ℝ := fun p => exp (2 * (cgf X μ p / p))
  have hG {p : ℝ} (hp : 0 < p) : G p = mgf X μ p ^ (2 / p) := by
    simp only [G, cgf, rpow_def_of_pos (hmgf p)]
    congr 1
    ring
  have hnorm {p : ℝ} (hp : 0 < p) :
      lpNorm (fun x => exp (X x)) (ENNReal.ofReal p) μ ^ 2 = G p := by
    rw [hG hp, lpNorm_exp_sq_eq_mgf_rpow hp hX]
  have hderiv {p : ℝ} (hp : 0 < p) : HasDerivAt G
      (G p * (2 * (μ.entropy (fun x => exp (p * X x)) / mgf X μ p / p ^ 2))) p := by
    have h1 := (analyticAt_cgf (huniv p)).differentiableAt.hasDerivAt
    refine ((h1.div (hasDerivAt_id p) hp.ne').const_mul 2).exp.congr_deriv ?_
    rw [TauCeti.entropy_exp_mul_div_mgf_eq (huniv p)]
    simp only [G, id, mul_one, mul_comm p]
    rfl
  have hle : ∀ p ∈ Ioo 2 q, deriv G p ≤ C * lpNorm W (ENNReal.ofReal q) μ ^ 2 := by
    intro p hp
    have hp0 : 0 < p := by linarith [hp.1]
    have h1 := (h p hp).trans (mul_le_mul_of_nonneg_left
      (integral_exp_mul_sq_le hp.1 hp.2.le hX hB hW0 hW) (by positivity))
    have h2 : G p * mgf X μ p ^ ((p - 2) / p) = mgf X μ p := by
      have h3 : 2 / p + (p - 2) / p = 1 := by field_simp; ring
      rw [hG hp0, ← rpow_add (hmgf p), h3, rpow_one]
    rw [(hderiv hp0).deriv]
    calc _ = 2 / (mgf X μ p * p ^ 2) * G p * μ.entropy (fun x => exp (p * X x)) := by
          field_simp
      _ ≤ 2 / (mgf X μ p * p ^ 2) * G p * (C * p ^ 2 / 2 * (mgf X μ p ^ ((p - 2) / p) *
            lpNorm W (ENNReal.ofReal q) μ ^ 2)) := by
          have := hmgf p
          gcongr
      _ = (G p * mgf X μ p ^ ((p - 2) / p)) / mgf X μ p *
            (C * lpNorm W (ENNReal.ofReal q) μ ^ 2) := by
          have := (hmgf p).ne'
          field_simp
      _ = _ := by rw [h2, div_self (hmgf p).ne', one_mul]
  have hcont : ContinuousOn G (Icc 2 q) := fun p hp =>
    (hderiv (by linarith [hp.1])).continuousAt.continuousWithinAt
  have hmv := (convex_Icc 2 q).image_sub_le_mul_sub_of_deriv_le hcont (by
      rw [interior_Icc]
      exact fun p hp => (hderiv (by linarith [hp.1])).differentiableAt.differentiableWithinAt)
    (by rwa [interior_Icc]) 2 (left_mem_Icc.2 hq) q (right_mem_Icc.2 hq) hq
  rw [← hnorm two_pos, ← hnorm (by linarith), ENNReal.ofReal_ofNat] at hmv
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} {f : E → ℝ} {C : ℝ}

/-- The logarithmic Sobolev inequality for `exp (p X / 2)`, with `X` smooth and bounded. -/
private theorem entropy_exp_le_of_logSobolevInequality [IsProbabilityMeasure ν]
    (h : ν.LogSobolevInequality C) (hC : 0 ≤ C) {X W : E → ℝ}
    (hX : ContDiff ℝ ∞ X) {B : ℝ} (hB : ∀ x, |X x| ≤ B) (hW : MemLp W 2 ν)
    (hXW : ∀ x, ‖fderiv ℝ X x‖ ≤ exp (-X x) * W x) {p : ℝ} (hp : 0 ≤ p) :
    ν.entropy (fun x => exp (p * X x)) ≤
      C * p ^ 2 / 2 * ∫ x, exp ((p - 2) * X x) * W x ^ 2 ∂ν := by
  have hXm : Measurable X := hX.continuous.measurable
  have hb (t : ℝ) (x : E) : exp (t * X x) ≤ exp (|t| * B) :=
    exp_le_exp.2 ((le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t))))
  have hsq (x : E) : exp (p / 2 * X x) ^ 2 = exp (p * X x) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hg : ContDiff ℝ ∞ fun x => exp (p / 2 * X x) := by fun_prop
  have hgrad (x : E) : ‖fderiv ℝ (fun x => exp (p / 2 * X x)) x‖ ^ 2 ≤
      p ^ 2 / 4 * (exp ((p - 2) * X x) * W x ^ 2) := by
    have h1 := (((hX.differentiable (by simp)) x).hasFDerivAt.const_mul (p / 2)).exp
    simp only [h1.fderiv, norm_smul, norm_of_nonneg (exp_pos _).le,
      norm_of_nonneg (by positivity : 0 ≤ p / 2)]
    calc _ ≤ (exp (p / 2 * X x) * (p / 2 * (exp (-X x) * W x))) ^ 2 := by gcongr; exact hXW x
      _ = p ^ 2 / 4 * (exp (p / 2 * X x) ^ 2 * exp (-X x) ^ 2 * W x ^ 2) := by ring
      _ = _ := by
        rw [hsq, ← exp_natCast_mul, ← exp_add]
        congr 4
        push_cast
        ring
  have hint : Integrable (fun x => exp ((p - 2) * X x) * W x ^ 2) ν :=
    hW.integrable_sq.bdd_mul (by fun_prop) (ae_of_all _ fun x => by
      rw [norm_of_nonneg (exp_pos _).le]
      exact hb _ x)
  have hgm : AEStronglyMeasurable (fun x => ‖fderiv ℝ (fun x => exp (p / 2 * X x)) x‖) ν :=
    (hg.continuous_fderiv (by simp)).norm.aestronglyMeasurable
  have hg2 : Integrable (fun x => ‖fderiv ℝ (fun x => exp (p / 2 * X x)) x‖ ^ 2) ν :=
    (hint.const_mul (p ^ 2 / 4)).mono' (hgm.pow 2) (ae_of_all _ fun x => by
      rw [norm_of_nonneg (sq_nonneg _)]
      exact hgrad x)
  have hexp : Integrable (fun x => exp (p * X x)) ν :=
    integrable_exp_mul_of_mem_Icc hXm.aemeasurable (ae_of_all _ fun x => abs_le.1 (hB x))
  have h1 := (Measure.LogSobolevInequality_def ν C).1 h _ hg
    ((memLp_two_iff_integrable_sq hgm).2 hg2) (by simpa only [hsq]) (by
    simp only [hsq, log_exp]
    refine hexp.mul_bdd (c := |p| * B) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg p))
  simp only [hsq] at h1
  calc _ ≤ 2 * C * ∫ x, p ^ 2 / 4 * (exp ((p - 2) * X x) * W x ^ 2) ∂ν :=
        h1.trans (mul_le_mul_of_nonneg_left (integral_mono hg2 (hint.const_mul _) hgrad)
          (by positivity))
    _ = _ := by
      rw [integral_const_mul]
      ring

/-- The bound `‖f‖_q² ≤ ‖f‖_2² + C (q - 2) ‖∇f‖_q²` for bounded smooth functions. -/
private theorem lpNorm_sq_le_of_bounded [IsProbabilityMeasure ν]
    (h : ν.LogSobolevInequality C) (hC : 0 ≤ C) (hq : 2 ≤ q) (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hd : MemLp (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν) :
    lpNorm f (ENNReal.ofReal q) ν ^ 2 ≤ lpNorm f 2 ν ^ 2 +
      C * (q - 2) * lpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν ^ 2 := by
  have hfm : MemLp f 2 ν := .of_bound hf.continuous.aestronglyMeasurable M (ae_of_all _ hM)
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos (x : E) : 0 < f x ^ 2 + δ := by positivity
  let X : E → ℝ := fun x => 1 / 2 * log (f x ^ 2 + δ)
  have hX : ContDiff ℝ ∞ X :=
    contDiff_const.mul (((hf.pow 2).add contDiff_const).log fun x => (hpos x).ne')
  have hexp (x : E) : exp (X x) ^ 2 = f x ^ 2 + δ := by
    rw [← exp_natCast_mul, ← exp_log (hpos x)]
    congr 1
    simp only [X]
    push_cast
    ring
  have hfX (x : E) : |f x| ≤ exp (X x) :=
    abs_le_of_sq_le_sq (by rw [hexp]; linarith) (exp_pos _).le
  have hB (x : E) : |X x| ≤ 1 / 2 * max |log δ| |log (M ^ 2 + δ)| := by
    simp only [X, abs_mul, abs_of_pos (one_half_pos (α := ℝ))]
    have h1 : f x ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 (hM x)).1 (abs_le.1 (hM x)).2
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs
      (log_le_log hδ (by linarith [sq_nonneg (f x)])) (log_le_log (hpos x) (by linarith)))
      (by norm_num)
  have hXW (x : E) : ‖fderiv ℝ X x‖ ≤ exp (-X x) * ‖fderiv ℝ f x‖ := by
    have h1 := (((((hf.differentiable (by simp)) x).hasFDerivAt.pow 2).add_const δ).log
      (hpos x).ne').const_mul (1 / 2)
    have h2 : fderiv ℝ X x = (f x / exp (X x) ^ 2) • fderiv ℝ f x := by
      rw [h1.fderiv, hexp, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    simp only [h2, norm_smul, norm_div, norm_eq_abs, abs_of_nonneg (sq_nonneg (exp _)),
      exp_neg]
    gcongr
    rw [div_le_iff₀ (by positivity), sq, inv_mul_cancel_left₀ (exp_pos _).ne']
    exact hfX x
  have hmain := lpNorm_exp_sq_le_of_entropy_le hq hC hX.continuous.aemeasurable hB
    (fun x => norm_nonneg _) hd fun p hp => entropy_exp_le_of_logSobolevInequality h hC hX hB
      (hd.mono_exponent hq2) hXW (by linarith [hp.1])
  have hem : AEStronglyMeasurable (fun x => exp (X x)) ν :=
    (continuous_exp.comp hX.continuous).aestronglyMeasurable
  have h2 : lpNorm (fun x => exp (X x)) 2 ν ^ 2 = lpNorm f 2 ν ^ 2 + δ := by
    rw [sq_lpNorm_two_eq_integral_norm_sq hem, sq_lpNorm_two_eq_integral_norm_sq
      hfm.aestronglyMeasurable]
    simp only [norm_eq_abs, sq_abs, hexp]
    rw [integral_add hfm.integrable_sq (integrable_const δ)]
    simp
  have h3 : lpNorm f (ENNReal.ofReal q) ν ≤ lpNorm (fun x => exp (X x)) (ENNReal.ofReal q) ν :=
    lpNorm_mono_real (.of_bound hem _ (ae_of_all _ fun x => by
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 ((le_abs_self _).trans (hB x)))) hfX
  linarith [pow_le_pow_left₀ lpNorm_nonneg h3 2]

/-- Smooth bounded truncations `T n x = (n + 1) arctan (x / (n + 1))` of the identity. -/
private theorem exists_seq_contDiff_truncation : ∃ T : ℕ → ℝ → ℝ, ∀ n,
    ContDiff ℝ ∞ (T n) ∧ (∃ B, ∀ x, |T n x| ≤ B) ∧ (∀ x, ‖deriv (T n) x‖ ≤ 1) ∧
      (∀ x, |T n x| ≤ |x|) ∧ ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x) := by
  let T : ℕ → ℝ → ℝ := fun n x => (n + 1) * arctan (x / (n + 1))
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (T n) (1 / (1 + (x / (n + 1)) ^ 2)) x := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    refine (((hasDerivAt_id x).div_const (n + 1 : ℝ)).arctan.const_mul (n + 1 : ℝ)).congr_deriv ?_
    simp only [id]
    field_simp
  have hd1 (n : ℕ) (x : ℝ) : ‖deriv (T n) x‖ ≤ 1 := by
    rw [(hd n x).deriv, norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg (x / (n + 1))]) (by positivity)
  refine ⟨T, fun n => ⟨contDiff_const.mul (contDiff_arctan.comp (contDiff_id.div_const _)),
    ⟨(n + 1) * (π / 2), fun x => ?_⟩, hd1 n, fun x => ?_,
    fun x => ?_⟩⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le,
      (arctan_lt_pi_div_two _).le⟩) (by positivity)
  · simpa [T] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hd n y).differentiableAt) (fun y _ => hd1 n y) (mem_univ 0) (mem_univ x)
  · have h0 : HasDerivAt (fun t : ℝ => arctan (x * t)) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x).arctan
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 h0).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        .of_forall fun n => (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)⟩)
    refine h1.congr fun n => ?_
    simp [T, div_eq_mul_inv]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth function composed with a smooth function whose derivative is at most one has a smaller
gradient. -/
private theorem norm_fderiv_comp_le {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hT1 : ∀ x, ‖deriv T x‖ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (x : E) : ‖fderiv ℝ (fun x => T (f x)) x‖ ≤ ‖fderiv ℝ f x‖ := by
  have h1 := ((hT.differentiable (by simp)) (f x)).hasDerivAt.comp_hasFDerivAt x
    ((hf.differentiable (by simp)) x).hasFDerivAt
  rw [show fderiv ℝ (fun x => T (f x)) x = _ from h1.fderiv, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hT1 _)

/-- If the variance of bounded smooth functions is at most `C E ‖∇f‖²`, then every smooth function
with a square-integrable gradient is square-integrable and satisfies this bound. -/
private theorem memLp_two_and_variance_le_of_forall_bounded [IsProbabilityMeasure ν]
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → (∃ B, ∀ x, |g x| ≤ B) →
      MemLp (fun x => ‖fderiv ℝ g x‖) 2 ν → Var[g; ν] ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂ν)
    (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f) (hd : MemLp (fun x => ‖fderiv ℝ f x‖) 2 ν) :
    MemLp f 2 ν ∧ Var[f; ν] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν := by
  obtain ⟨T, hT⟩ := exists_seq_contDiff_truncation
  refine memLp_two_and_variance_le_of_ae_tendsto (l := atTop) (X := fun n x => T n (f x))
    (.of_forall fun n => ?_) (ae_of_all _ fun x => (hT 0).2.2.2.2 (f x))
  obtain ⟨hs, ⟨B, hB⟩, hT1, -, -⟩ := hT n
  have hc : ContDiff ℝ ∞ fun x => T n (f x) := hs.comp hf
  have hle (x : E) := norm_fderiv_comp_le hs hT1 hf x
  have hdm : MemLp (fun x => ‖fderiv ℝ (fun x => T n (f x)) x‖) 2 ν :=
    hd.mono (hc.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hle x)
  refine ⟨.of_bound hc.continuous.aestronglyMeasurable B (ae_of_all _ fun x => hB _),
    (h _ hc ⟨B, fun x => hB _⟩ hdm).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact integral_mono hdm.integrable_sq hd.integrable_sq
    fun x => pow_le_pow_left₀ (norm_nonneg _) (hle x) 2

/-- **A smooth function with a square-integrable gradient is square-integrable**, for a probability
measure that satisfies a Poincaré inequality. In the definition of the Poincaré inequality the
square integrability of the function is a hypothesis. -/
theorem _root_.MeasureTheory.Measure.PoincareInequality.memLp_two [IsProbabilityMeasure ν]
    (h : ν.PoincareInequality C) (hf : ContDiff ℝ ∞ f)
    (hd : MemLp (fun x => ‖fderiv ℝ f x‖) 2 ν) : MemLp f 2 ν :=
  (memLp_two_and_variance_le_of_forall_bounded (fun g hg ⟨B, hB⟩ hgd =>
    (Measure.PoincareInequality_def ν _).1 (h.mono (le_abs_self C)) g hg
      (.of_bound hg.continuous.aestronglyMeasurable B (ae_of_all _ hB)) hgd)
    (abs_nonneg C) hf hd).1

/-- **The logarithmic Sobolev inequality implies the Poincaré inequality** with the same constant,
for a probability measure on any normed space, and for every smooth function whose gradient is
square-integrable. That the function is square-integrable is a conclusion. -/
theorem _root_.MeasureTheory.Measure.LogSobolevInequality.memLp_two_and_variance_le
    [IsProbabilityMeasure ν] (h : ν.LogSobolevInequality C) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hd : MemLp (fun x => ‖fderiv ℝ f x‖) 2 ν) :
    MemLp f 2 ν ∧ Var[f; ν] ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν := by
  refine memLp_two_and_variance_le_of_forall_bounded (fun g hg ⟨B, hB⟩ hgd => ?_) hC hf hd
  have hg4 : MemLp g 4 ν := .of_bound hg.continuous.aestronglyMeasurable B (ae_of_all _ hB)
  refine le_of_mul_le_mul_left (le_of_tendsto (ν.tendsto_entropy_sq_affine_div_sq hg4)
    (eventually_nhdsWithin_of_forall fun t ht => ?_)) two_pos
  have hg1 : ContDiff ℝ ∞ fun x => 1 + t * g x := by fun_prop
  have hb (x : E) : |1 + t * g x| ≤ 1 + |t| * B :=
    (abs_add_le _ _).trans (by rw [abs_one, abs_mul]; gcongr; exact hB x)
  have hgrad (x : E) : ‖fderiv ℝ (fun x => 1 + t * g x) x‖ = |t| * ‖fderiv ℝ g x‖ := by
    rw [fderiv_const_add, fderiv_const_mul ((hg.differentiable (by simp)) x), norm_smul,
      norm_eq_abs]
  have hφ : Continuous fun s : ℝ => s ^ 2 * log (s ^ 2) :=
    Real.continuous_mul_log.comp (continuous_pow 2)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -(1 + |t| * B))
    (b := 1 + |t| * B)).exists_bound_of_continuousOn hφ.continuousOn
  have h1 := (Measure.LogSobolevInequality_def ν C).1 h _ hg1
    (by simpa only [hgrad] using hgd.const_mul |t|)
    (MemLp.of_bound hg1.continuous.aestronglyMeasurable _ (ae_of_all _ hb)).integrable_sq
    (.of_bound (hφ.comp hg1.continuous).aestronglyMeasurable K
      (ae_of_all _ fun x => hK _ (abs_le.1 (hb x))))
  simp only [hgrad, mul_pow, sq_abs, integral_const_mul] at h1
  rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
  linarith

/-- **Moments from the logarithmic Sobolev inequality.** If `μ` satisfies the logarithmic Sobolev
inequality with constant `C`, then every smooth `f ∈ L²` with `∇f ∈ L^q`, `q ≥ 2`, is in `L^q`, and
`‖f‖_q² ≤ ‖f‖_2² + C (q - 2) ‖∇f‖_q²`. -/
theorem _root_.MeasureTheory.Measure.LogSobolevInequality.memLp_and_lpNorm_sq_le
    [IsProbabilityMeasure ν] (h : ν.LogSobolevInequality C)
    (hC : 0 ≤ C) (hq : 2 ≤ q) (hf : ContDiff ℝ ∞ f) (hf2 : MemLp f 2 ν)
    (hd : MemLp (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν) :
    MemLp f (ENNReal.ofReal q) ν ∧ lpNorm f (ENNReal.ofReal q) ν ^ 2 ≤ lpNorm f 2 ν ^ 2 +
      C * (q - 2) * lpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν ^ 2 := by
  obtain ⟨T, hT⟩ := exists_seq_contDiff_truncation
  set K := lpNorm f 2 ν ^ 2 +
    C * (q - 2) * lpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν ^ 2 with hKdef
  have hK : 0 ≤ K := by
    have : 0 ≤ q - 2 := by linarith
    positivity
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using by linarith
  have hb (n : ℕ) : eLpNorm (fun x => T n (f x)) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal √K := by
    obtain ⟨hs, ⟨B, hB⟩, hT1, hle, -⟩ := hT n
    have hc : ContDiff ℝ ∞ fun x => T n (f x) := hs.comp hf
    have hm : MemLp (fun x => T n (f x)) (ENNReal.ofReal q) ν :=
      .of_bound hc.continuous.aestronglyMeasurable B (ae_of_all _ fun x => hB _)
    have hg (x : E) := norm_fderiv_comp_le hs hT1 hf x
    have h1 := lpNorm_sq_le_of_bounded h hC hq hc (fun x => hB _)
      (hd.mono (hc.continuous_fderiv (by simp)).norm.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa using hg x))
    rw [← ofReal_lpNorm hm]
    refine ENNReal.ofReal_le_ofReal (le_sqrt_of_sq_le (h1.trans ?_))
    have h2 : lpNorm (fun x => T n (f x)) 2 ν ≤ lpNorm f 2 ν := by
      rw [← lpNorm_fun_abs hf2.aestronglyMeasurable]
      exact lpNorm_mono_real hf2.abs fun x => hle _
    have h3 := lpNorm_mono_real hd (f := fun x => ‖fderiv ℝ (fun x => T n (f x)) x‖)
      fun x => by simpa using hg x
    have h4 : 0 ≤ C * (q - 2) := mul_nonneg hC (by linarith)
    exact add_le_add (pow_le_pow_left₀ lpNorm_nonneg h2 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h3 2) h4)
  have hlim := Lp.eLpNorm_le_of_ae_tendsto (.of_forall hb)
    (fun n => ((hT n).1.comp hf).continuous.aestronglyMeasurable) hf2.aestronglyMeasurable
    (ae_of_all _ fun x => (hT 0).2.2.2.2 (f x))
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero hq0).2 (hlim.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  exact (le_sqrt lpNorm_nonneg hK).1 (ENNReal.toReal_le_of_le_ofReal (sqrt_nonneg _) hlim)

/-- **The `L^q` Poincaré inequality.** If `μ` satisfies the logarithmic Sobolev inequality with
constant `C`, then every smooth `f` with `∇f ∈ L^q`, `q ≥ 2`, is in `L^q`, and
`‖f - E f‖_q² ≤ C (q - 1) ‖∇f‖_q²`. The integrability of `f` is a conclusion. -/
theorem _root_.MeasureTheory.Measure.LogSobolevInequality.memLp_and_lpNorm_sub_integral_sq_le
    [IsProbabilityMeasure ν] (h : ν.LogSobolevInequality C)
    (hC : 0 ≤ C) (hq : 2 ≤ q) (hf : ContDiff ℝ ∞ f)
    (hd : MemLp (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν) :
    MemLp f (ENNReal.ofReal q) ν ∧ lpNorm (fun x => f x - ∫ y, f y ∂ν) (ENNReal.ofReal q) ν ^ 2 ≤
      C * (q - 1) * lpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν ^ 2 := by
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hd2 := hd.mono_exponent hq2
  obtain ⟨hf2, hV⟩ := h.memLp_two_and_variance_le hC hf hd2
  have hg2 : MemLp (fun x => f x - ∫ y, f y ∂ν) 2 ν := hf2.sub (memLp_const _)
  have hvar : lpNorm (fun x => f x - ∫ y, f y ∂ν) 2 ν ^ 2 ≤
      C * lpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal q) ν ^ 2 := by
    rw [sq_lpNorm_two_eq_integral_norm_sq hg2.aestronglyMeasurable]
    simp only [norm_eq_abs, sq_abs]
    rw [← variance_eq_integral hf2.aemeasurable]
    refine hV.trans ?_
    rw [show ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν = lpNorm (fun x => ‖fderiv ℝ f x‖) 2 ν ^ 2 by
      rw [sq_lpNorm_two_eq_integral_norm_sq hd2.aestronglyMeasurable]; simp only [norm_norm]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (ENNReal.toReal_mono
      hd.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq2)) 2) hC
  obtain ⟨h1, h2⟩ := h.memLp_and_lpNorm_sq_le hC hq (hf.sub contDiff_const) hg2
    (by simpa only [fderiv_sub_const] using hd)
  simp only [fderiv_sub_const] at h2
  refine ⟨(h1.add (memLp_const (∫ y, f y ∂ν))).congr_norm
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => by simp), ?_⟩
  linarith

end ProbabilityTheory
