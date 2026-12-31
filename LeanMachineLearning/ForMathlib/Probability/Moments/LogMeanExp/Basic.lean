/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFQuotient
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The log-mean-exponential of a random variable

For a random variable `X` and a weight `t : ℝ`, the log-mean-exponential is
`t⁻¹ log 𝔼 exp (t X)` if `t ≠ 0`, and the mean `𝔼 X` if `t = 0`. It interpolates between the mean
and the essential supremum of `X`, and it is nondecreasing in `t`. It is the one-step operator of
the Parisi recursion, and minus the entropic risk measure of `-X`.

The case `t = 0` is the continuous extension: where the cumulant-generating function `cgf X μ` is
finite near `0`, the log-mean-exponential is its difference quotient at `0`. The definition with the
mean has the advantage that the statements below need no exponential moment at `t = 0`.

Most statements therefore have two hypotheses: `exp (t X)` is integrable, and `X` is integrable if
`t = 0`.

## Main declarations

* `ProbabilityTheory.logMeanExp`: the log-mean-exponential.
* `ProbabilityTheory.logMeanExp_le_logMeanExp`, `ProbabilityTheory.logMeanExp_add_const`,
  `ProbabilityTheory.abs_logMeanExp_sub_le`: it is monotone in `X`, commutes with the addition of
  constants, and is `1`-Lipschitz in the uniform norm.
* `ProbabilityTheory.monotoneOn_logMeanExp`, `ProbabilityTheory.continuousOn_logMeanExp`: it is
  nondecreasing and continuous in `t`.
* `ProbabilityTheory.logMeanExp_logMeanExp`: two steps with the same weight are one step for the
  product measure.
* `ProbabilityTheory.convexOn_logMeanExp`: it preserves convexity in a parameter, for `t ≥ 0`.
* `ProbabilityTheory.hasFDerivAt_logMeanExp_of_dominated`,
  `ProbabilityTheory.hasDerivAt_logMeanExp_of_dominated`: its derivative in a parameter is the mean
  of the derivative under the tilted measure `μ.tilted (t X)`, for every `t`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  {X Y : Ω → ℝ} {t : ℝ}

/-- **The log-mean-exponential** of a random variable `X` with the weight `t`: the number
`t⁻¹ log 𝔼 exp (t X)` if `t ≠ 0`, and the mean of `X` if `t = 0`. -/
noncomputable def logMeanExp (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  if t = 0 then ∫ ω, X ω ∂μ else t⁻¹ * cgf X μ t

@[simp]
theorem logMeanExp_zero (X : Ω → ℝ) (μ : Measure Ω) : logMeanExp X μ 0 = ∫ ω, X ω ∂μ := by
  simp [logMeanExp]

theorem logMeanExp_of_ne_zero (ht : t ≠ 0) (X : Ω → ℝ) (μ : Measure Ω) :
    logMeanExp X μ t = t⁻¹ * Real.log (∫ ω, Real.exp (t * X ω) ∂μ) := by
  simp [logMeanExp, ht, cgf, mgf]

theorem logMeanExp_one (X : Ω → ℝ) (μ : Measure Ω) :
    logMeanExp X μ 1 = Real.log (∫ ω, Real.exp (X ω) ∂μ) := by
  simp [logMeanExp_of_ne_zero one_ne_zero]

/-- The weight times the log-mean-exponential is the cumulant-generating function, also for the
weight `0`. -/
theorem mul_logMeanExp [IsZeroOrProbabilityMeasure μ] (X : Ω → ℝ) (t : ℝ) :
    t * logMeanExp X μ t = cgf X μ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simp [logMeanExp, ht]

theorem exp_mul_logMeanExp [IsProbabilityMeasure μ]
    (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    Real.exp (t * logMeanExp X μ t) = ∫ ω, Real.exp (t * X ω) ∂μ := by
  rw [mul_logMeanExp, exp_cgf hX, mgf]

/-- Where the cumulant-generating function is finite near `0`, the log-mean-exponential is its
difference quotient at `0`. -/
theorem logMeanExp_eq_dslope [IsProbabilityMeasure μ] (h : 0 ∈ interior (integrableExpSet X μ)) :
    logMeanExp X μ = dslope (cgf X μ) 0 := by
  ext t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [dslope_same, logMeanExp_zero, (hasDerivAt_cgf_zero h).deriv]
  · rw [dslope_of_ne _ ht, slope_def_field, cgf_zero, sub_zero, sub_zero, ← mul_logMeanExp,
      mul_div_cancel_left₀ _ ht]

theorem logMeanExp_congr_ae (h : X =ᵐ[μ] Y) (t : ℝ) : logMeanExp X μ t = logMeanExp Y μ t := by
  simp only [logMeanExp, integral_congr_ae h, cgf, mgf_congr h]

/-- Change of variables. -/
theorem logMeanExp_map {Z : Ω' → Ω} (hZ : AEMeasurable Z ν) (hX : AEStronglyMeasurable X (ν.map Z))
    (t : ℝ) : logMeanExp X (ν.map Z) t = logMeanExp (fun ω => X (Z ω)) ν t := by
  have h : AEStronglyMeasurable (fun ω => Real.exp (t * X ω)) (ν.map Z) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t)
  simp only [logMeanExp, integral_map hZ hX, cgf, mgf, integral_map hZ h]

@[simp]
theorem logMeanExp_const [IsProbabilityMeasure μ] (c t : ℝ) :
    logMeanExp (fun _ => c) μ t = c := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [logMeanExp, ite_eq_right ht, cgf_const, inv_mul_cancel_left₀ ht]

/-- **The log-mean-exponential commutes with the addition of constants.** -/
theorem logMeanExp_add_const [IsProbabilityMeasure μ] (h0 : t = 0 → Integrable X μ)
    (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) (c : ℝ) :
    logMeanExp (fun ω => X ω + c) μ t = logMeanExp X μ t + c := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [integral_add (h0 rfl) (integrable_const c)]
  · simp only [logMeanExp, ite_eq_right ht, cgf_add_const hX, mul_add, inv_mul_cancel_left₀ ht]

/-- **The log-mean-exponential is monotone,** for every real weight. -/
theorem logMeanExp_le_logMeanExp [NeZero μ] (h0X : t = 0 → Integrable X μ)
    (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) (h0Y : t = 0 → Integrable Y μ)
    (hY : Integrable (fun ω => Real.exp (t * Y ω)) μ) (h : X ≤ᵐ[μ] Y) :
    logMeanExp X μ t ≤ logMeanExp Y μ t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [logMeanExp_of_ne_zero ht.ne, logMeanExp_of_ne_zero ht.ne]
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (integral_exp_pos hY)
      (integral_mono_ae hY hX (h.mono fun ω hω =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hω ht.le)))) (inv_nonpos.2 ht.le)
  · simpa using integral_mono_ae (h0X rfl) (h0Y rfl) h
  · rw [logMeanExp_of_ne_zero ht.ne', logMeanExp_of_ne_zero ht.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_pos hX)
      (integral_mono_ae hX hY (h.mono fun ω hω =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht.le)))) (inv_nonneg.2 ht.le)

/-- A variable that is at most `c` has a log-mean-exponential at most `c`. -/
theorem logMeanExp_le_of_ae_le [IsProbabilityMeasure μ] (h0 : t = 0 → Integrable X μ)
    (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) {c : ℝ} (h : ∀ᵐ ω ∂μ, X ω ≤ c) :
    logMeanExp X μ t ≤ c :=
  (logMeanExp_le_logMeanExp h0 hX (fun _ => integrable_const c) (integrable_const _) h).trans_eq
    (logMeanExp_const c t)

/-- A variable that is at least `c` has a log-mean-exponential at least `c`. -/
theorem le_logMeanExp_of_ae_le [IsProbabilityMeasure μ] (h0 : t = 0 → Integrable X μ)
    (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) {c : ℝ} (h : ∀ᵐ ω ∂μ, c ≤ X ω) :
    c ≤ logMeanExp X μ t :=
  (logMeanExp_const c t).symm.trans_le
    (logMeanExp_le_logMeanExp (fun _ => integrable_const c) (integrable_const _) h0 hX h)

/-- **The log-mean-exponential preserves bounds,** for every measurable variable. -/
theorem abs_logMeanExp_le [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {C : ℝ}
    (h : ∀ᵐ ω ∂μ, |X ω| ≤ C) (t : ℝ) : |logMeanExp X μ t| ≤ C := by
  have h0 : Integrable X μ := .of_bound hX.aestronglyMeasurable C h
  have he : t ∈ integrableExpSet X μ := by
    rw [integrableExpSet_eq_univ_of_ae_abs_le hX h]; exact mem_univ t
  exact abs_le.2 ⟨le_logMeanExp_of_ae_le (fun _ => h0) he (h.mono fun ω hω => (abs_le.1 hω).1),
    logMeanExp_le_of_ae_le (fun _ => h0) he (h.mono fun ω hω => (abs_le.1 hω).2)⟩

/-- **The log-mean-exponential is `1`-Lipschitz in the uniform norm.** -/
theorem abs_logMeanExp_sub_le [IsProbabilityMeasure μ] (h0X : t = 0 → Integrable X μ)
    (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) (h0Y : t = 0 → Integrable Y μ)
    (hY : Integrable (fun ω => Real.exp (t * Y ω)) μ) {C : ℝ} (h : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ C) :
    |logMeanExp X μ t - logMeanExp Y μ t| ≤ C := by
  have key : ∀ {X Y : Ω → ℝ}, (t = 0 → Integrable X μ) →
      Integrable (fun ω => Real.exp (t * X ω)) μ → (t = 0 → Integrable Y μ) →
      Integrable (fun ω => Real.exp (t * Y ω)) μ → (∀ᵐ ω ∂μ, |X ω - Y ω| ≤ C) →
      logMeanExp X μ t - logMeanExp Y μ t ≤ C := fun {X Y} h0X hX h0Y hY h => by
    rw [sub_le_iff_le_add', ← logMeanExp_add_const h0Y hY]
    refine logMeanExp_le_logMeanExp h0X hX (fun h => (h0Y h).add (integrable_const C)) ?_
      (h.mono fun ω hω => by linarith [(abs_le.1 hω).2])
    simpa only [mul_add, Real.exp_add] using hY.mul_const (Real.exp (t * C))
  exact abs_sub_le_iff.2 ⟨key h0X hX h0Y hY h,
    key h0Y hY h0X hX (h.mono fun ω hω => by rwa [abs_sub_comm])⟩

/-! ### Dependence on the weight -/

/-- **The log-mean-exponential is nondecreasing in the weight.** -/
theorem monotoneOn_logMeanExp [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    MonotoneOn (logMeanExp X μ) (integrableExpSet X μ) := by
  have h0 : ∀ {t : ℝ}, t ∈ integrableExpSet X μ → t * logMeanExp X μ 0 ≤ t * logMeanExp X μ t :=
    fun ht => by rw [mul_logMeanExp, logMeanExp_zero]; exact mul_integral_le_cgf hX ht
  intro s hs t ht hst
  rcases eq_or_ne s 0 with rfl | hs0
  · rcases hst.eq_or_lt with rfl | hst'
    · exact le_rfl
    · exact le_of_mul_le_mul_left (h0 ht) hst'
  rcases eq_or_ne t 0 with rfl | ht0
  · exact (mul_le_mul_left_of_neg (hst.lt_of_ne hs0)).1 (h0 hs)
  have h := monotoneOn_inv_mul_cgf_sub_log_real X ⟨hs, hs0⟩ ⟨ht, ht0⟩ hst
  simpa [logMeanExp, hs0, ht0] using h

/-- The log-mean-exponential is continuous in the weight, also at the weight `0`. -/
theorem continuousOn_logMeanExp [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    ContinuousOn (logMeanExp X μ) (interior (integrableExpSet X μ)) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : 0 ∈ interior (integrableExpSet X μ)
  · rw [logMeanExp_eq_dslope h0]
    rcases eq_or_ne t 0 with rfl | ht0
    · exact continuousAt_dslope_same.2 (hasDerivAt_cgf_zero h0).differentiableAt
    · exact (continuousAt_dslope_of_ne ht0).2 (analyticAt_cgf ht).continuousAt
  · have ht0 : t ≠ 0 := fun h => h0 (h ▸ ht)
    exact ((continuousAt_inv₀ ht0).mul (analyticAt_cgf ht).continuousAt).congr
      ((eventually_ne_nhds ht0).mono fun s hs => by simp [logMeanExp, hs])

/-! ### Composition and convexity -/

/-- **Two steps with the same weight are one step** for the product of the two probability
measures. -/
theorem logMeanExp_logMeanExp [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : Ω × Ω' → ℝ}
    (h0 : t = 0 → Integrable F (μ.prod ν))
    (hF : Integrable (fun z => Real.exp (t * F z)) (μ.prod ν)) :
    logMeanExp (fun x => logMeanExp (fun y => F (x, y)) ν t) μ t = logMeanExp F (μ.prod ν) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using (integral_prod F (h0 rfl)).symm
  · have h : ∫ x, Real.exp (t * logMeanExp (fun y => F (x, y)) ν t) ∂μ =
        ∫ z, Real.exp (t * F z) ∂μ.prod ν :=
      (integral_congr_ae (hF.prod_right_ae.mono fun x hx => exp_mul_logMeanExp hx)).trans
        (integral_prod _ hF).symm
    rw [logMeanExp_of_ne_zero ht, logMeanExp_of_ne_zero ht, h]

/-- **The log-mean-exponential preserves convexity in a parameter,** for a nonnegative weight. -/
theorem convexOn_logMeanExp [NeZero μ] (ht : 0 ≤ t) {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} (hs : Convex ℝ s) {Φ : V → Ω → ℝ} (hΦ : ∀ ω, ConvexOn ℝ s fun v => Φ v ω)
    (h0 : t = 0 → ∀ v ∈ s, Integrable (Φ v) μ)
    (hi : ∀ v ∈ s, Integrable (fun ω => Real.exp (t * Φ v ω)) μ) :
    ConvexOn ℝ s fun v => logMeanExp (Φ v) μ t := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [logMeanExp_zero]
    refine ⟨hs, fun v hv w hw a b ha hb hab => ?_⟩
    have hv' := (h0 rfl v hv).const_mul a
    have hw' := (h0 rfl w hw).const_mul b
    calc ∫ ω, Φ (a • v + b • w) ω ∂μ ≤ ∫ ω, (a * Φ v ω + b * Φ w ω) ∂μ :=
          integral_mono (h0 rfl _ (hs hv hw ha hb hab)) (hv'.add hw') fun ω =>
            (hΦ ω).2 hv hw ha hb hab
      _ = a • ∫ ω, Φ v ω ∂μ + b • ∫ ω, Φ w ω ∂μ := by
          rw [integral_add hv' hw', integral_const_mul, integral_const_mul, smul_eq_mul,
            smul_eq_mul]
  · simp only [logMeanExp_of_ne_zero ht'.ne']
    exact (convexOn_log_integral_exp hs (Φ := fun v ω => t * Φ v ω)
      (fun ω => by simpa only [smul_eq_mul] using (hΦ ω).smul ht'.le) hi).smul (inv_nonneg.2 ht'.le)

/-! ### Derivatives -/

/-- **Fréchet derivative of the log-mean-exponential in a parameter.** If the variables `X p` have
the derivatives `X' p` in `p`, with `‖exp (t X p) • X' p‖` dominated by an integrable function near
`p₀`, then the derivative at `p₀` is the mean of `X' p₀` under the measure tilted by `t X p₀`. This
includes the weight `t = 0`, where the measure is not tilted. -/
theorem hasFDerivAt_logMeanExp_of_dominated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsProbabilityMeasure μ] {X : V → Ω → ℝ} {X' : V → Ω → V →L[ℝ] ℝ} {p₀ : V} {s : Set V}
    (hs : s ∈ 𝓝 p₀) (hm : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (X p) μ)
    (h0 : t = 0 → Integrable (X p₀) μ) (hi : Integrable (fun ω => Real.exp (t * X p₀ ω)) μ)
    (hm' : AEStronglyMeasurable (X' p₀) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (hdb : ∀ᵐ ω ∂μ, ∀ p ∈ s, ‖Real.exp (t * X p ω) • X' p ω‖ ≤ b ω)
    (hd : ∀ᵐ ω ∂μ, ∀ p ∈ s, HasFDerivAt (fun q => X q ω) (X' p ω) p) :
    HasFDerivAt (fun p => logMeanExp (X p) μ t)
      (∫ ω, X' p₀ ω ∂μ.tilted fun ω => t * X p₀ ω) p₀ := by
  have he : ∀ {p}, AEStronglyMeasurable (X p) μ →
      AEStronglyMeasurable (fun ω => Real.exp (t * X p ω)) μ := fun hp =>
    Real.continuous_exp.comp_aestronglyMeasurable (hp.const_mul t)
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [logMeanExp_zero, zero_mul, tilted_const]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hm (h0 rfl) hm'
      (by simpa using hdb) hb hd
  · have h := hasFDerivAt_log_integral_exp_of_dominated (E := fun p ω => t * X p ω)
      (E' := fun p ω => t • X' p ω) (b := fun ω => |t| * b ω) hs (hm.mono fun p hp => he hp) hi
      ((he hm.self_of_nhds).smul (hm'.const_smul t)) (hb.const_mul _)
      (hdb.mono fun ω hω p hp => by
        rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hω p hp) (abs_nonneg t))
      (hd.mono fun ω hω p hp => (hω p hp).const_mul t)
    simp only [logMeanExp_of_ne_zero ht]
    refine (h.const_mul t⁻¹).congr_fderiv ?_
    rw [integral_smul, inv_smul_smul₀ ht]

/-- **Derivative of the log-mean-exponential in a real parameter:** the mean of the derivative under
the tilted measure, for every weight. -/
theorem hasDerivAt_logMeanExp_of_dominated [IsProbabilityMeasure μ] {X X' : ℝ → Ω → ℝ} {r₀ : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 r₀) (hm : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (X r) μ)
    (h0 : t = 0 → Integrable (X r₀) μ) (hi : Integrable (fun ω => Real.exp (t * X r₀ ω)) μ)
    {b : Ω → ℝ} (hb : Integrable b μ)
    (hdb : ∀ᵐ ω ∂μ, ∀ r ∈ s, |X' r ω| * Real.exp (t * X r ω) ≤ b ω)
    (hd : ∀ᵐ ω ∂μ, ∀ r ∈ s, HasDerivAt (fun q => X q ω) (X' r ω) r) :
    HasDerivAt (fun r => logMeanExp (X r) μ t) (∫ ω, X' r₀ ω ∂μ.tilted fun ω => t * X r₀ ω) r₀ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [logMeanExp_zero, zero_mul, tilted_const]
    exact hasDerivAt_integral_of_dominated_loc_of_hasDerivAt hs hm (h0 rfl)
      (by simpa using hdb) hb hd
  · have he : ∀ {r}, AEStronglyMeasurable (X r) μ →
        AEStronglyMeasurable (fun ω => Real.exp (t * X r ω)) μ := fun hr =>
      Real.continuous_exp.comp_aestronglyMeasurable (hr.const_mul t)
    have h := hasDerivAt_log_integral_exp_of_dominated (E := fun r ω => t * X r ω)
      (E' := fun r ω => t * X' r ω) (b := fun ω => |t| * b ω) hs (hm.mono fun r hr => he hr) hi
      (hb.const_mul _)
      (hdb.mono fun ω hω r hr => by
        rw [mul_assoc, abs_mul, abs_mul, Real.abs_exp]
        exact mul_le_mul_of_nonneg_left (hω r hr) (abs_nonneg t))
      (hd.mono fun ω hω r hr => (hω r hr).const_mul t)
    simp only [logMeanExp_of_ne_zero ht]
    refine (h.const_mul t⁻¹).congr_deriv ?_
    rw [integral_const_mul, inv_mul_cancel_left₀ ht]

/-- **Directional derivative of the log-mean-exponential:** for a bounded variable `A`, the
derivative of `ε ↦ logMeanExp (X + ε A)` is the mean of `A` under the measure tilted by
`t (X + ε A)`. -/
theorem hasDerivAt_logMeanExp_add_mul [IsProbabilityMeasure μ] (hXm : AEStronglyMeasurable X μ)
    (h0 : t = 0 → Integrable X μ) (hX : Integrable (fun ω => Real.exp (t * X ω)) μ) {A : Ω → ℝ}
    (hA : AEStronglyMeasurable A μ) {C : ℝ} (hAC : ∀ᵐ ω ∂μ, |A ω| ≤ C) (ε : ℝ) :
    HasDerivAt (fun ε => logMeanExp (fun ω => X ω + ε * A ω) μ t)
      (∫ ω, A ω ∂μ.tilted fun ω => t * (X ω + ε * A ω)) ε := by
  obtain ⟨-, hω⟩ := hAC.exists
  have hm : ∀ ε : ℝ, AEStronglyMeasurable (fun ω => X ω + ε * A ω) μ := fun ε =>
    hXm.add (hA.const_mul ε)
  have hle : ∀ᵐ ω ∂μ, ∀ r ∈ Metric.ball ε 1,
      Real.exp (t * (X ω + r * A ω)) ≤ Real.exp (|t| * ((|ε| + 1) * C)) * Real.exp (t * X ω) := by
    filter_upwards [hAC] with ω hω r hr
    have hr' : |r| ≤ |ε| + 1 := by
      have := Metric.mem_ball.1 hr
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub r ε]
    rw [← Real.exp_add, Real.exp_le_exp, mul_add, add_comm]
    refine add_le_add ((le_abs_self _).trans ?_) le_rfl
    rw [abs_mul, abs_mul]
    gcongr
  refine hasDerivAt_logMeanExp_of_dominated (X' := fun _ => A)
    (b := fun ω => C * (Real.exp (|t| * ((|ε| + 1) * C)) * Real.exp (t * X ω)))
    (Metric.ball_mem_nhds ε one_pos) (.of_forall hm)
    (fun h => (h0 h).add ((Integrable.of_bound hA C hAC).const_mul ε)) ?_
    ((hX.const_mul _).const_mul C) ?_ (ae_of_all _ fun ω r _ => ?_)
  · refine (hX.const_mul (Real.exp (|t| * ((|ε| + 1) * C)))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable ((hm ε).const_mul t)) ?_
    filter_upwards [hle] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hω ε (Metric.mem_ball_self one_pos)
  · filter_upwards [hAC, hle] with ω h1 h2 r hr
    exact mul_le_mul h1 (h2 r hr) (Real.exp_pos _).le ((abs_nonneg _).trans h1)
  · simpa using ((hasDerivAt_id r).mul_const (A ω)).const_add (X ω)

/-- **The log-mean-exponential of a multiple:** the factor also multiplies the weight. -/
theorem logMeanExp_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (a t : ℝ) :
    logMeanExp (fun ω => a * X ω) μ t = a * logMeanExp X μ (a * t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp [integral_const_mul]
  · rw [logMeanExp_of_ne_zero ht, logMeanExp_of_ne_zero (mul_ne_zero ha ht), mul_inv, ← mul_assoc,
      mul_inv_cancel_left₀ ha]
    simp only [← mul_assoc, mul_comm t a]

end ProbabilityTheory
