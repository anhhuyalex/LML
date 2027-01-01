/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothTruncation
import LeanMachineLearning.ForMathlib.Probability.Concentration.PoincareContDiffOne
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyExpBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.Linearization

/-!
# Exponential moments from exponential moments of the gradient

Herbst's argument bounds the exponential moments of a Lipschitz function under a measure `μ` that
satisfies a logarithmic Sobolev inequality. If the gradient of `f` is not bounded, but `‖∇f‖²` has
an exponential moment, then the duality formula for the entropy bounds `E[‖∇f‖² exp (s f)]`, and
with `C t² < 2 a` `log E exp (t (f - E f)) ≤ C t² / (2 a - C t²) log E exp (a ‖∇f‖²)`. For `C = 1`
and `a = t / θ` the factor is `t θ / (2 (1 - t θ / 2))`.

The existence of the exponential moment of `f` is part of the conclusion. For this the inequality is
proved first for bounded functions, and then applied to truncations of `f`.

## Main results

* `ProbabilityTheory.integrable_exp_and_cgf_le_of_ae_tendsto`: a bound for the cumulant generating
  function passes to a limit.
* `MeasureTheory.Measure.LogSobolevInequality.integrable_exp_and_cgf_le`: the bound for `C¹`
  functions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.16.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open Real (exp exp_pos)
open scoped ENNReal

namespace ProbabilityTheory

/-- **A bound for the cumulant generating function passes to a limit.** Let `X n → X` almost
everywhere with `|X n| ≤ |X|`, and let `X` be integrable. If
`log E exp (t X n) ≤ t E X n + B` for all `n`, then `exp (t X)` is integrable and `X` satisfies the
same bound. -/
theorem integrable_exp_and_cgf_le_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NeZero μ] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {t B : ℝ} (hX : Integrable X μ)
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hle : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ |X ω|)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (X ω)))
    (hi : ∀ n, Integrable (fun ω ↦ exp (t * Y n ω)) μ)
    (h : ∀ n, cgf (Y n) μ t ≤ t * ∫ ω, Y n ω ∂μ + B) :
    Integrable (fun ω ↦ exp (t * X ω)) μ ∧ cgf X μ t ≤ t * ∫ ω, X ω ∂μ + B := by
  have hmean : Tendsto (fun n ↦ ∫ ω, Y n ω ∂μ) atTop (𝓝 (∫ ω, X ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ hY hX.abs hle hlim
  have h0 (Z : Ω → ℝ) : 0 ≤ᵐ[μ] fun ω ↦ exp (t * Z ω) := .of_forall fun ω ↦ (exp_pos _).le
  have hF : ∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (exp (t * ∫ ω, X ω ∂μ + B)) := by
    calc _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (exp (t * Y n ω))) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun ω hω ↦
            (ENNReal.tendsto_ofReal (hω.const_mul t).rexp).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (exp (t * Y n ω)) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hi n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (exp (t * ∫ ω, Y n ω ∂μ + B))) atTop :=
          liminf_le_liminf (.of_forall fun n ↦ ?_)
      _ = _ := (ENNReal.tendsto_ofReal ((hmean.const_mul t).add_const B).rexp).liminf_eq
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (h0 _)]
    exact ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp (integral_exp_pos (hi n))).1 (h n))
  have hiX : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    ⟨(hX.aemeasurable.const_mul t).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (h0 X)).2 (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hiX, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiX (h0 X),
    ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at hF
  exact (Real.log_le_iff_le_exp (integral_exp_pos hiX)).2 hF

end ProbabilityTheory

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
  {f g V : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The exponential of a bounded function is integrable. -/
private theorem integrable_exp_mul_of_bounded {B : ℝ} (hg : Continuous g) (hB : ∀ x, |g x| ≤ B)
    (s : ℝ) : Integrable (fun x ↦ exp (s * g x)) μ := by
  refine .of_bound (by fun_prop : Continuous _).aestronglyMeasurable (exp (|s| * B))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  gcongr
  exact hB x

/-- The logarithmic Sobolev inequality for `exp (s g / 2)`, where `g` is bounded and `‖∇g‖²` has the
integrable majorant `V`. -/
private theorem LogSobolevInequality.entropy_exp_le_of_bounded (h : LogSobolevInequality μ C)
    (hC : 0 ≤ C) (hg : ContDiff ℝ 1 g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hV : Integrable V μ)
    (hgV : ∀ x, ‖fderiv ℝ g x‖ ^ 2 ≤ V x) (s : ℝ) :
    μ.entropy (fun x ↦ exp (s * g x)) ≤ s ^ 2 * ∫ x, C / 2 * V x * exp (s * g x) ∂μ := by
  have hgn := hg.continuous
  have hu2 (x : E) : exp (s / 2 * g x) ^ 2 = exp (s * g x) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hu : ContDiff ℝ 1 fun x ↦ exp (s / 2 * g x) := (contDiff_const.mul hg).exp
  have hdc := (hu.continuous_fderiv one_ne_zero).norm
  have hdu (x : E) : ‖fderiv ℝ (fun x ↦ exp (s / 2 * g x)) x‖ ^ 2 ≤
      s ^ 2 / 4 * (V x * exp (s * g x)) := by
    rw [((hg.differentiable one_ne_zero x).hasFDerivAt.const_mul _).exp.fderiv]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu2]
    calc _ = s ^ 2 / 4 * (‖fderiv ℝ g x‖ ^ 2 * exp (s * g x)) := by ring
      _ ≤ _ := by gcongr; exact hgV x
  have hw : Integrable (fun x ↦ V x * exp (s * g x)) μ := by
    refine hV.mul_bdd (c := exp (|s| * B)) (by fun_prop : Continuous _).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
    exact hB x
  have hdui : Integrable (fun x ↦ ‖fderiv ℝ (fun x ↦ exp (s / 2 * g x)) x‖ ^ 2) μ :=
    (hw.const_mul (s ^ 2 / 4)).mono' (hdc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdu x)
  have key := h.apply_of_contDiff_one hu
    ((memLp_two_iff_integrable_sq hu.continuous.aestronglyMeasurable).2
      (by simpa only [hu2] using integrable_exp_mul_of_bounded hgn hB s))
    ((memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).2 hdui)
  simp only [hu2] at key
  calc _ ≤ _ := key
    _ ≤ 2 * C * ∫ x, s ^ 2 / 4 * (V x * exp (s * g x)) ∂μ := by
        gcongr ?_ * ?_
        exact integral_mono hdui (hw.const_mul _) hdu
    _ = _ := by
        simp only [mul_assoc, integral_const_mul]
        ring

/-- The bound for the cumulant generating function of a bounded function. -/
private theorem LogSobolevInequality.cgf_le_of_bounded (h : LogSobolevInequality μ C) (hC : 0 < C)
    (hg : ContDiff ℝ 1 g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hV : Integrable V μ)
    (hgV : ∀ x, ‖fderiv ℝ g x‖ ^ 2 ≤ V x) {a t : ℝ} (ht : 0 < t) (hta : C * t ^ 2 < 2 * a)
    (ha : Integrable (fun x ↦ exp (a * V x)) μ) :
    cgf g μ t ≤ t * ∫ x, g x ∂μ + C * t ^ 2 / (2 * a - C * t ^ 2) * cgf V μ a := by
  have hac (x : E) : 2 * a / C * (C / 2 * V x) = a * V x := by field
  have h1 : t ^ 2 / (2 * a / C - t ^ 2) = C * t ^ 2 / (2 * a - C * t ^ 2) := by
    have : 2 * a / C - t ^ 2 ≠ 0 := by
      rw [ne_eq, sub_eq_zero, div_eq_iff hC.ne']
      linarith
    have : 2 * a - C * t ^ 2 ≠ 0 := by linarith
    field
  have key := cgf_le_of_entropy_le_integral_mul (V := fun x ↦ C / 2 * V x) (a := 2 * a / C)
    (.of_bound hg.continuous.aestronglyMeasurable B (.of_forall hB)) ht
    (integrable_exp_mul_of_bounded hg.continuous hB t) (by rwa [lt_div_iff₀' hC])
    (.of_forall fun x ↦ mul_nonneg (by positivity) ((sq_nonneg _).trans (hgV x)))
    (by simpa only [hac] using ha) fun s _ ↦ h.entropy_exp_le_of_bounded hC.le hg hB hV hgV s
  simpa only [cgf, mgf, hac, h1] using key

/-- **Exponential moments from exponential moments of the gradient.** Let `μ` satisfy the
logarithmic Sobolev inequality with constant `C`, let `f` be continuously differentiable with
`‖∇f‖² ≤ V`, and let `E exp (a V)` be finite. If `t > 0` and `C t² < 2 a`, then `exp (t f)` is
integrable and `log E exp (t f) ≤ t E f + C t² / (2 a - C t²) log E exp (a V)`. -/
theorem LogSobolevInequality.integrable_exp_and_cgf_le (h : LogSobolevInequality μ C) (hC : 0 < C)
    (hf : ContDiff ℝ 1 f) (hfV : ∀ x, ‖fderiv ℝ f x‖ ^ 2 ≤ V x) {a t : ℝ} (ht : 0 < t)
    (hta : C * t ^ 2 < 2 * a) (ha : Integrable (fun x ↦ exp (a * V x)) μ) :
    Integrable (fun x ↦ exp (t * f x)) μ ∧
      cgf f μ t ≤ t * ∫ x, f x ∂μ + C * t ^ 2 / (2 * a - C * t ^ 2) * cgf V μ a := by
  have ha0 : 0 < a := by linarith [mul_nonneg hC.le (sq_nonneg t)]
  have hV0 (x : E) : 0 ≤ V x := (sq_nonneg _).trans (hfV x)
  have hV : Integrable V μ := by
    refine (ha.const_mul a⁻¹).mono'
      (Real.aemeasurable_of_aemeasurable_exp_mul ha0.ne' ha.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hV0 x), ← div_eq_inv_mul, le_div_iff₀' ha0]
    linarith [Real.add_one_le_exp (a * V x)]
  have hdc := (hf.continuous_fderiv one_ne_zero).norm
  have hd2 : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ :=
    (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).2 (hV.mono'
      (hdc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hfV x))
  have hfi : Integrable f μ :=
    (h.poincareInequality.memLp_two_and_variance_le_of_contDiff_one hf hd2).1.integrable one_le_two
  obtain ⟨T, hT⟩ := Real.exists_seq_contDiff_truncation
  have hg (n : ℕ) : ContDiff ℝ 1 fun x ↦ T n (f x) := ((hT n).1.of_le (mod_cast le_top)).comp hf
  refine integrable_exp_and_cgf_le_of_ae_tendsto hfi
    (fun n ↦ (hg n).continuous.aestronglyMeasurable) (fun n ↦ .of_forall fun x ↦ (hT n).2.2.2.1 _)
    (.of_forall fun x ↦ (hT 0).2.2.2.2 _) (fun n ↦ ?_) fun n ↦ ?_
  · obtain ⟨-, ⟨B, hB⟩, -⟩ := hT n
    exact integrable_exp_mul_of_bounded (hg n).continuous (fun x ↦ hB _) t
  · obtain ⟨hs, ⟨B, hB⟩, hT1, -⟩ := hT n
    refine h.cgf_le_of_bounded hC (hg n) (fun x ↦ hB _) hV (fun x ↦ ?_) ht hta ha
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_comp_le (hs.differentiable (by simp)) hT1
      (hf.differentiable one_ne_zero) x) 2).trans (hfV x)

end MeasureTheory.Measure
