/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronSteinThirdMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentLinearForms
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SmoothEnergyUniversality
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The lower tail of the mass of a random half-space

Let `G` be a probability measure on a set of unit vectors `a t` of `ℝ^n` whose coordinates are at
most `R / √n`, for example on the scaled discrete cube. Let `x` be a random vector with independent
coordinates of mean `0`, variance `1` and a bounded third absolute moment. If two independent
vectors of `G` rarely have an inner product larger than a number `c < 1`, then the mass
`Y = G {t | τ ≤ a t ⬝ᵥ x}` of a half-space is rarely very small: `P (Y ≤ exp (-l)) ≤ K l ^ (-3 / 2)`
for `K ≤ l ≤ n / K`.

For Gaussian coordinates a negative moment of `Y` is bounded, and the tail is exponential in `l`.
Here the mean of `F = log ∫ exp (h (a t ⬝ᵥ x)) dG` is compared with the Gaussian one, where `h` is a
smooth step of height `l` and width of order `√l`. This Lindeberg comparison has an error of order
`l ^ (3 / 2) / √n`, which is small compared with the mean `l / 2` of `F`. The third absolute central
moment of `F` is of order `l ^ (3 / 2)`. If `Y ≤ exp (-l)`, then `F ≤ log 2`, which is far from the
mean.

The bounds for Gaussian processes in `HalfspaceMassLowerBound.lean` and
`HalfspaceMassNegativeMoment.lean` do not follow from this one. They hold for every Gaussian process
and are exponential in `l`, and the proof below uses the second one for the Gaussian mean of `F`.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_halfspace_le`: the tail bound.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 8.5 and 9.9. Proposition
  9.9.6 is a stronger bound for random signs, with another proof.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace ProbabilityTheory

/-! ### The smooth step -/

/-- A smooth step from `0` on `(-∞, 1 / 2]` to `1` on `[1, ∞)` with three bounded derivatives. -/
theorem exists_step_hasDerivAt_abs_le : ∃ (B : ℝ) (χ χ₁ χ₂ χ₃ : ℝ → ℝ), 1 ≤ B ∧
    (∀ t, HasDerivAt χ (χ₁ t) t) ∧ (∀ t, HasDerivAt χ₁ (χ₂ t) t) ∧ (∀ t, HasDerivAt χ₂ (χ₃ t) t) ∧
    (∀ t, |χ₁ t| ≤ B) ∧ (∀ t, |χ₂ t| ≤ B) ∧ (∀ t, |χ₃ t| ≤ B) ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ 1 / 2, χ t = 0) ∧ ∀ t, 1 ≤ t → χ t = 1 := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1) with hχ
  have h4 : ContDiff ℝ 4 χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h3 : ContDiff ℝ 3 (deriv χ) := (contDiff_succ_iff_deriv (n := 3).1 h4).2.2
  have h0 (t : ℝ) (ht : t ≤ 1 / 2) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 (t : ℝ) (ht : 1 ≤ t) : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hc : HasCompactSupport (deriv χ) := by
    refine .intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · have e : χ =ᶠ[nhds t] fun _ => 0 :=
        Filter.Eventually.mono (Iio_mem_nhds (not_le.1 h)) fun y hy => h0 y (mem_Iio.1 hy).le
      rw [e.deriv_eq, deriv_const]
    · have e : χ =ᶠ[nhds t] fun _ => 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds (not_le.1 h)) fun y hy => h1 y (mem_Ioi.1 hy).le
      rw [e.deriv_eq, deriv_const]
  obtain ⟨D, hD⟩ := hc.exists_forall_hasDerivAt_abs_le h3
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous h3.continuous
  refine ⟨max 1 (max A D), χ, deriv χ, deriv (deriv χ), deriv (deriv (deriv χ)), le_max_left _ _,
    fun t => (h4.differentiable (by norm_num) t).hasDerivAt, fun t => (hD t).1.1,
    fun t => (hD t).1.2.1, fun t => (hA t).trans ?_, fun t => (hD t).2.1.trans ?_,
    fun t => (hD t).2.2.1.trans ?_, fun t => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, h0, h1⟩ <;> simp

/-- The step scaled to the height `s ^ 2 / p` and the width `s ≥ 1`, with the size of its
derivatives. The products of the derivatives of a total order `3` are at most of order `s ^ 3`. -/
theorem exists_forall_scaled_step_hasDerivAt {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℝ, 1 ≤ s → ∃ h h₁ h₂ h₃ : ℝ → ℝ,
      (∀ t, HasDerivAt h (h₁ t) t) ∧ (∀ t, HasDerivAt h₁ (h₂ t) t) ∧
      (∀ t, HasDerivAt h₂ (h₃ t) t) ∧ (∀ t, |h₁ t| ≤ B * s) ∧ (∀ t, |h₂ t| ≤ B * s) ∧
      (∀ t, |h₃ t| ≤ B * s) ∧ (∀ t, h t ∈ Icc 0 (s ^ 2 / p)) ∧ (∀ t ≤ s / 2, h t = 0) ∧
      ∀ t, s ≤ t → h t = s ^ 2 / p := by
  obtain ⟨B, χ, χ₁, χ₂, χ₃, hB, d1, d2, d3, b1, b2, b3, h01, h0, h1⟩ :=
    exists_step_hasDerivAt_abs_le
  refine ⟨B / p, (one_le_div hp).2 (hp1.trans hB), fun s hs => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hd {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) (A : ℝ) (t : ℝ) :
      HasDerivAt (fun y => A * v (y / s)) (A / s * v' (t / s)) t :=
    (((hv _).comp t ((hasDerivAt_id' t).div_const s)).const_mul A).congr_deriv (by ring)
  have hb {v : ℝ → ℝ} (hv : ∀ t, |v t| ≤ B) {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ s / p) (t : ℝ) :
      |A * v (t / s)| ≤ B / p * s := by
    rw [abs_mul, abs_of_nonneg hA0]
    refine (mul_le_mul hA (hv _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have e1 : s ^ 2 / p / s = s / p := by field_simp
  have e2 : s / p / s = 1 / p := by field_simp
  refine ⟨fun t => s ^ 2 / p * χ (t / s), fun t => s / p * χ₁ (t / s), fun t => 1 / p * χ₂ (t / s),
    fun t => 1 / p / s * χ₃ (t / s), fun t => e1 ▸ hd d1 _ t, fun t => e2 ▸ hd d2 _ t, hd d3 _,
    hb b1 (by positivity) le_rfl, hb b2 (by positivity) (by gcongr), hb b3 (by positivity) ?_,
    fun t => ⟨mul_nonneg (by positivity) (h01 _).1, mul_le_of_le_one_right (by positivity)
      (h01 _).2⟩, fun t ht => ?_, fun t ht => ?_⟩
  · exact (div_le_self (by positivity) hs).trans (by gcongr)
  · beta_reduce
    rw [h0 (t / s) ((div_le_iff₀ hs0).2 (by linarith)), mul_zero]
  · beta_reduce
    rw [h1 (t / s) ((one_le_div hs0).2 ht), mul_one]

/-! ### The exponential integral of a step -/

variable {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G] {A p β s : ℝ}
  {h : ℝ → ℝ} {v : T → ℝ}

/-- The logarithm of the exponential integral of a function with values in `[0, A]` is in
`[0, A]`. -/
private theorem log_integral_exp_mem_Icc (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 A)
    (hv : Measurable v) : Integrable (fun t => Real.exp (h (v t))) G ∧
      1 ≤ ∫ t, Real.exp (h (v t)) ∂G ∧ Real.log (∫ t, Real.exp (h (v t)) ∂G) ∈ Icc 0 A := by
  have hi : Integrable (fun t => Real.exp (h (v t))) G :=
    .of_bound (hh.comp hv).exp.aestronglyMeasurable (Real.exp A) (.of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (h0 _).2)
  have h1 : 1 ≤ ∫ t, Real.exp (h (v t)) ∂G := by
    simpa using integral_mono (integrable_const 1) hi fun t => Real.one_le_exp (h0 (v t)).1
  refine ⟨hi, h1, Real.log_nonneg h1, ?_⟩
  rw [Real.log_le_iff_le_exp (one_pos.trans_le h1)]
  simpa using integral_mono hi (integrable_const (Real.exp A)) fun t => Real.exp_le_exp.2 (h0 _).2

/-- **A small mass of the half-space gives a small exponential integral.** If `h` has values in
`[0, A]` and is `0` below `τ`, and the mass of `{τ ≤ v}` is at most `exp (-A)`, then
`log ∫ exp (h ∘ v) ≤ log 2`. -/
theorem log_integral_exp_le_log_two {τ : ℝ} (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 A)
    (hτ : ∀ y < τ, h y = 0) (hv : Measurable v) (hY : G.real {t | τ ≤ v t} ≤ Real.exp (-A)) :
    Real.log (∫ t, Real.exp (h (v t)) ∂G) ≤ Real.log 2 := by
  obtain ⟨hi, h1, -⟩ := log_integral_exp_mem_Icc (G := G) hh h0 hv
  have hm : MeasurableSet {t | τ ≤ v t} := measurableSet_le measurable_const hv
  refine Real.log_le_log (one_pos.trans_le h1) ?_
  have hj := (integrable_const (Real.exp A)).indicator (μ := G) hm
  refine (integral_mono hi ((integrable_const 1).add hj) fun t => ?_).trans ?_
  · by_cases ht : τ ≤ v t
    · rw [Pi.add_apply, indicator_of_mem (show t ∈ {t | τ ≤ v t} from ht)]
      exact (Real.exp_le_exp.2 (h0 _).2).trans (le_add_of_nonneg_left zero_le_one)
    · rw [Pi.add_apply, indicator_of_notMem (show t ∉ {t | τ ≤ v t} from ht), hτ _ (not_le.1 ht),
        Real.exp_zero, add_zero]
  · rw [integral_add' (integrable_const 1) hj, integral_indicator_const _ hm, integral_const,
      probReal_univ, one_smul, smul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hY (Real.exp_pos A).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith

/-- **A lower bound for the exponential integral.** If `h` has values in `[0, A]` and is `A` on
`[s, ∞)`, then `log ∫ exp (h ∘ v)` is at least `A + log (max β Y)`, where `Y` is the mass of
`{s ≤ v}` and `A ≤ -log β`. -/
theorem add_log_max_le_log_integral_exp (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 A)
    (hs : ∀ y, s ≤ y → h y = A) (hv : Measurable v) (hβ : 0 < β) (hA : A ≤ -Real.log β) :
    A + Real.log (max β (G.real {t | s ≤ v t})) ≤ Real.log (∫ t, Real.exp (h (v t)) ∂G) := by
  obtain ⟨hi, h1, h2, -⟩ := log_integral_exp_mem_Icc (G := G) hh h0 hv
  rcases le_total (G.real {t | s ≤ v t}) β with hY | hY
  · rw [max_eq_left hY]
    linarith
  rw [max_eq_right hY, ← Real.log_exp A, ← Real.log_mul (Real.exp_pos _).ne' (hβ.trans_le hY).ne']
  have hm : MeasurableSet {t | s ≤ v t} := measurableSet_le measurable_const hv
  refine Real.log_le_log (mul_pos (Real.exp_pos _) (hβ.trans_le hY)) ?_
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_mono ((integrable_const _).indicator hm) hi fun t => ?_
  refine indicator_le' (g := fun t => Real.exp (h (v t))) (fun t ht => ?_)
    (fun _ _ => (Real.exp_pos _).le) t
  exact (congrArg Real.exp (hs _ ht)).ge

/-- **The mean for a Gaussian process.** Let `u` be a Gaussian process of variance `1` for which
two independent indices of law `G` rarely have a covariance larger than `c < 1`. If `h` has values
in `[0, s ^ 2 / p]` and is `s ^ 2 / p` on `[s, ∞)`, then the mean of `log ∫ exp (h ∘ u)` is at least
`s ^ 2 / (2 p) - 3 / p`. -/
theorem IsGaussianProcess.le_integral_log_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u : T → Ω → ℝ} (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hp : (1 - c) ^ 2 = 1536 * p) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hcov : (G.prod G).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ β ^ 12)
    (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 (s ^ 2 / p)) (hs : ∀ y, s ≤ y → h y = s ^ 2 / p)
    (hA : s ^ 2 / p ≤ -Real.log β) :
    s ^ 2 / (2 * p) - 3 / p ≤ ∫ ω, Real.log (∫ t, Real.exp (h (u t ω)) ∂G) ∂P := by
  have := hu.isProbabilityMeasure
  have hp0 : 0 < p := by nlinarith [pow_pos (sub_pos.2 hc1) 2]
  have huω (ω : Ω) : Measurable fun t => u t ω := hum.comp measurable_prodMk_right
  set M : Ω → ℝ := fun ω => max β (G.real {t | s ≤ u t ω}) with hM
  have hMm : Measurable M := measurable_const.max (measurable_measureReal_setOf_le hum s)
  have hMβ (ω : Ω) : β ≤ M ω := le_max_left _ _
  have hM0 (ω : Ω) : 0 < M ω := hβ.trans_le (hMβ ω)
  have hM1 (ω : Ω) : M ω ≤ 1 := max_le hβ1 measureReal_le_one
  have hiL : Integrable (fun ω => Real.log (M ω)) P :=
    .of_bound hMm.log.aestronglyMeasurable (-Real.log β) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hM0 ω).le (hM1 ω))]
      exact neg_le_neg (Real.log_le_log hβ (hMβ ω)))
  have hiR : Integrable (fun ω => M ω ^ (-p)) P :=
    .of_bound (hMm.pow_const _).aestronglyMeasurable (β ^ (-p)) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM0 ω).le _)]
      exact Real.rpow_le_rpow_of_nonpos hβ (hMβ ω) (neg_nonpos.2 hp0.le))
  have hiF : Integrable (fun ω => Real.log (∫ t, Real.exp (h (u t ω)) ∂G)) P :=
    .of_bound (((hh.comp hum).exp.comp
      measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable)
      (s ^ 2 / p) (.of_forall fun ω => by
        obtain ⟨-, -, h2⟩ := log_integral_exp_mem_Icc (G := G) hh h0 (huω ω)
        rw [Real.norm_of_nonneg h2.1]
        exact h2.2)
  have hneg := hu.integral_max_measureReal_rpow_neg_le (τ := s) hum hu0 hu1 hβ hc0 hc1 hp hcov
  set K : ℝ := 2 * Real.exp (2 + s ^ 2 / 2) with hK
  have hK0 : 0 < K := by positivity
  have hlK : Real.log K ≤ 3 + s ^ 2 / 2 := by
    rw [hK, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hpt (ω : Ω) : -p * Real.log (M ω) ≤ M ω ^ (-p) / K + (Real.log K - 1) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hM0 ω) (-p)) hK0)
    rw [Real.log_div (Real.rpow_pos_of_pos (hM0 ω) _).ne' hK0.ne', Real.log_rpow (hM0 ω)] at h1
    linarith
  have h1 := integral_mono (hiL.const_mul (-p)) ((hiR.div_const K).add (integrable_const _)) hpt
  rw [integral_const_mul, integral_add' (hiR.div_const K) (integrable_const _), integral_div,
    integral_const, probReal_univ, one_smul] at h1
  have h2 := (div_le_one hK0).2 hneg
  have h3 := integral_mono ((integrable_const (s ^ 2 / p)).add hiL) hiF fun ω =>
    add_log_max_le_log_integral_exp (G := G) hh h0 hs (huω ω) hβ hA
  rw [integral_add' (integrable_const _) hiL, integral_const, probReal_univ, one_smul] at h3
  refine le_trans ?_ h3
  have h4 : -(3 + s ^ 2 / 2) / p ≤ ∫ ω, Real.log (M ω) ∂P := by
    rw [div_le_iff₀ hp0]
    linarith
  refine le_trans (le_of_eq ?_) (add_le_add_right h4 _)
  field_simp
  ring

/-! ### Rows with independent coordinates -/

variable {ι : Type*} [Fintype ι] {a : T → ι → ℝ} {D m δ : ℝ} {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- The logarithm of the exponential integral is measurable in the row. -/
private theorem measurable_log_integral_exp_dotProduct (ha : Measurable a) (hh : Measurable h) :
    Measurable fun x : ι → ℝ => Real.log (∫ t, Real.exp (h (a t ⬝ᵥ x)) ∂G) := by
  have h1 : Measurable fun z : (ι → ℝ) × T => a z.2 ⬝ᵥ z.1 :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (ha.comp measurable_snd)).mul
      ((measurable_pi_apply i).comp measurable_fst)
  exact (hh.comp h1).exp.stronglyMeasurable.integral_prod_right'.measurable.log

/-- **Universality for one row.** The mean of `log ∫ exp (h (a t ⬝ᵥ x)) dG` for a row `x` with
independent coordinates of mean `0`, variance `1` and third absolute moment at most `m` is close to
the mean for a Gaussian row. -/
theorem abs_integral_log_integral_exp_dotProduct_sub_gaussian_le (ha : Measurable a)
    (hδ : ∀ t i, |a t i| ≤ δ) (hμ : ∀ i, Integrable (fun x => |x| ^ 3) (μ i))
    (hμ1 : ∀ i, ∫ x, x ∂μ i = 0) (hμ2 : ∀ i, ∫ x, x ^ 2 ∂μ i = 1)
    (hμ3 : ∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) {h₁ h₂ h₃ : ℝ → ℝ} (d1 : ∀ t, HasDerivAt h (h₁ t) t)
    (d2 : ∀ t, HasDerivAt h₁ (h₂ t) t) (d3 : ∀ t, HasDerivAt h₂ (h₃ t) t) (hD : 1 ≤ D)
    (b1 : ∀ t, |h₁ t| ≤ D) (b2 : ∀ t, |h₂ t| ≤ D) (b3 : ∀ t, |h₃ t| ≤ D) (hδ0 : 0 ≤ δ) :
    |(∫ x, Real.log (∫ t, Real.exp (h (a t ⬝ᵥ x)) ∂G) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ t, Real.exp (h (a t ⬝ᵥ x)) ∂G) ∂Measure.pi fun _ : ι => gaussianReal 0 1| ≤
      Fintype.card ι * (13 / 6 * (D * δ) ^ 3 * (m + 2)) := by
  obtain ⟨g3, g3'⟩ := integrable_abs_pow_three_gaussianReal_and_le
  have hR (κ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (κ i)] :
      ∫ x, Real.log (∫ t, Real.exp (h (a t ⬝ᵥ x)) ∂G) ∂Measure.pi κ =
        ∫ x, Real.log (∫ t, Real.exp (0 + ∑ q : Unit, h (∑ i, a t i * x (q, i))) ∂G)
          ∂Measure.pi fun k : Unit × ι => κ k.2 := by
    rw [← (measurePreserving_piCongrLeft κ (Equiv.punitProd ι)).integral_comp']
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [zero_add, Finset.univ_unique, Finset.sum_singleton, dotProduct]
    rfl
  rw [hR μ, hR fun _ => gaussianReal 0 1]
  refine (abs_integral_log_integral_exp_comp_linear_sub_le (fun k => hμ k.2) (fun _ => g3)
    (fun k => by rw [hμ1, integral_id_gaussianReal]) (fun k => ?_) d1 d2 d3 b1 b2 b3
    measurable_const (B := 0) (fun _ => by simp) ha hδ).trans ?_
  · rw [hμ2]
    exact integral_sq_gaussianReal_zero_one.symm
  · refine (Finset.sum_le_card_nsmul _ _ (13 / 6 * (D * δ) ^ 3 * (m + 2)) fun k _ => ?_).trans_eq
      (by simp)
    have h2 : D ≤ D ^ 3 := le_self_pow₀ hD (by norm_num)
    have h3 : D * D ≤ D ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ hD (by norm_num)
    have h4 : (D + 6 * (D * D) + 6 * D ^ 3) / 6 ≤ 13 / 6 * D ^ 3 := by linarith
    have h5 : 0 ≤ ∫ x, |x| ^ 3 ∂μ k.2 := integral_nonneg fun x => by positivity
    have h6 : 0 ≤ ∫ x, |x| ^ 3 ∂gaussianReal 0 1 := integral_nonneg fun x => by positivity
    rw [mul_pow, ← mul_assoc (13 / 6 : ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h4 (pow_nonneg hδ0 3)) (add_le_add (hμ3 _) g3')
      (add_nonneg h5 h6) (by positivity)

/-- **Concentration for one row.** The third absolute central moment of
`log ∫ exp (h (a t ⬝ᵥ x)) dG` for a row `x` with independent coordinates. -/
theorem integral_abs_log_integral_exp_dotProduct_sub_pow_three_le (ha : Measurable a)
    (hδ : ∀ t i, |a t i| ≤ δ) (hμ : ∀ i, Integrable (fun x => |x| ^ 3) (μ i))
    (hμ2 : ∀ i, ∫ x, x ^ 2 ∂μ i = 1) (hμ3 : ∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) {h₁ : ℝ → ℝ}
    (d1 : ∀ t, HasDerivAt h (h₁ t) t) (b1 : ∀ t, |h₁ t| ≤ D) (h0 : ∀ y, h y ∈ Icc 0 A)
    (hδ0 : 0 ≤ δ) :
    ∫ x, |Real.log (∫ t, Real.exp (h (a t ⬝ᵥ x)) ∂G) -
      ∫ y, Real.log (∫ t, Real.exp (h (a t ⬝ᵥ y)) ∂G) ∂Measure.pi μ| ^ 3 ∂Measure.pi μ ≤
      (9 + 2 * m) * (D * δ * √(Fintype.card ι)) ^ 3 := by
  classical
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (b1 0)
  have hh : Measurable h :=
    (continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt).measurable
  have hv (x : ι → ℝ) : Measurable fun t => a t ⬝ᵥ x :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp ha).mul_const _
  have hF := measurable_log_integral_exp_dotProduct (G := G) ha hh
  have hL (y z : ℝ) : |h y - h z| ≤ D * |y - z| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (d1 t).hasDerivWithinAt) (fun t _ => b1 t) convex_univ (mem_univ z) (mem_univ y)
  have hm3 (i : ι) : MemLp (fun x => D * δ * |x|) 3 (μ i) := by
    refine MemLp.const_mul ?_ _
    rw [← integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)]
    simpa using hμ i
  refine (integral_abs_sub_integral_pow_three_le μ hF (.of_bound hF.aestronglyMeasurable A
    (.of_forall fun x => ?_)) (fun _ => 0) (D := fun _ x => D * δ * |x|) (fun i x => ?_)
    hm3).trans ?_
  · obtain ⟨-, -, h2⟩ := log_integral_exp_mem_Icc (G := G) hh h0 (hv x)
    rw [Real.norm_of_nonneg h2.1]
    exact h2.2
  · refine abs_log_integral_exp_sub_le (log_integral_exp_mem_Icc hh h0 (hv _)).1
      (log_integral_exp_mem_Icc hh h0 (hv _)).1 (.of_forall fun t => (hL _ _).trans ?_)
    have e : a t ⬝ᵥ x - a t ⬝ᵥ Function.update x i 0 = a t i * x i := by
      rw [← dotProduct_sub, dotProduct, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (by simp)]
      simp
    rw [e, abs_mul, mul_assoc]
    gcongr
    exact hδ t i
  · simp only [mul_pow _ |_|, integral_const_mul, sq_abs, hμ2, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_comm √_]
    have h1 : ∑ i, ∫ x, |x| ^ 3 ∂μ i ≤ √(Fintype.card ι) ^ 3 * m := by
      rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
      · simp
      have hm : 0 ≤ m := (integral_nonneg fun x => by positivity).trans (hμ3 i)
      refine (Finset.sum_le_card_nsmul Finset.univ _ m fun i _ => hμ3 i).trans ?_
      rw [Finset.card_univ, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hm
      calc (Fintype.card ι : ℝ) = √(Fintype.card ι) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.2 (mod_cast Fintype.card_pos_iff.2 ⟨i⟩))
          (by norm_num)
    rw [← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (D * δ) ^ 3)
    linear_combination 2 * h2

/-- **The mass of a half-space at one scale.** Let `s` be so large that a smooth step of height
`s ^ 2 / p` and width `s` is `0` below `τ`, and so small that the error of the Lindeberg comparison
is at most `s ^ 2 / (8 p)`. Then the mass of `{τ ≤ a t ⬝ᵥ x}` is at most `exp (-s ^ 2 / p)` with a
probability of order `s ^ (-3)`. -/
private theorem measureReal_halfspace_le_exp_neg_sq_div (ha : Measurable a)
    (ha1 : ∀ t, a t ⬝ᵥ a t = 1) (hδ : ∀ t i, |a t i| ≤ δ)
    (hμ : ∀ i, Integrable (fun x => |x| ^ 3) (μ i)) (hμ1 : ∀ i, ∫ x, x ∂μ i = 0)
    (hμ2 : ∀ i, ∫ x, x ^ 2 ∂μ i = 1) (hμ3 : ∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) {h₁ h₂ h₃ : ℝ → ℝ}
    (d1 : ∀ t, HasDerivAt h (h₁ t) t) (d2 : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (d3 : ∀ t, HasDerivAt h₂ (h₃ t) t) (hD : 1 ≤ D) (b1 : ∀ t, |h₁ t| ≤ D) (b2 : ∀ t, |h₂ t| ≤ D)
    (b3 : ∀ t, |h₃ t| ≤ D) (hδ0 : 0 ≤ δ) (h0 : ∀ y, h y ∈ Icc 0 (s ^ 2 / p)) {τ c : ℝ}
    (hτ : ∀ y < τ, h y = 0) (hs : ∀ y, s ≤ y → h y = s ^ 2 / p) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hp : (1 - c) ^ 2 = 1536 * p) (hβ : 0 < β)
    (hcov : (G.prod G).real {q | c < a q.1 ⬝ᵥ a q.2} ≤ β ^ 12) (hA : s ^ 2 / p ≤ -Real.log β)
    (hs24 : 24 ≤ s ^ 2)
    (herr : Fintype.card ι * (13 / 6 * (D * δ) ^ 3 * (m + 2)) ≤ s ^ 2 / p / 8) :
    (Measure.pi μ).real {x | G.real {t | τ ≤ a t ⬝ᵥ x} ≤ Real.exp (-(s ^ 2 / p))} ≤
      (9 + 2 * m) * (D * δ * √(Fintype.card ι)) ^ 3 / (s ^ 2 / p / 8) ^ 3 := by
  have hp0 : 0 < p := by nlinarith [pow_pos (sub_pos.2 hc1) 2]
  have hp1 : p ≤ 1 := by nlinarith
  have hA24 : 24 / p ≤ s ^ 2 / p := by gcongr
  have hA24' : 24 ≤ s ^ 2 / p := (le_div_self (by norm_num) hp0 hp1).trans hA24
  have hh : Measurable h :=
    (continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt).measurable
  have hum : Measurable fun z : T × (ι → ℝ) => a z.1 ⬝ᵥ z.2 :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (ha.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have hmean := (isGaussianProcess_dotProduct_pi_gaussianReal a).le_integral_log_integral_exp
    (G := G) hum (fun t => integral_dotProduct_pi_gaussianReal _)
    (fun t => by simp only [sq, integral_dotProduct_mul_dotProduct_pi_gaussianReal, ha1]) hc0 hc1 hp
    hβ (Real.log_nonpos_iff hβ.le |>.1 (by linarith))
    (by simpa only [integral_dotProduct_mul_dotProduct_pi_gaussianReal] using hcov) hh h0 hs hA
  have hcmp := (abs_le.1 (abs_integral_log_integral_exp_dotProduct_sub_gaussian_le (G := G) ha hδ hμ
    hμ1 hμ2 hμ3 d1 d2 d3 hD b1 b2 b3 hδ0)).1
  have h3 := integral_abs_log_integral_exp_dotProduct_sub_pow_three_le (G := G) ha hδ hμ hμ2 hμ3 d1
    b1 h0 hδ0
  set A : ℝ := s ^ 2 / p with hAdef
  set F : (ι → ℝ) → ℝ := fun x => Real.log (∫ t, Real.exp (h (a t ⬝ᵥ x)) ∂G) with hF
  set E : ℝ := ∫ x, F x ∂Measure.pi μ with hE
  have hE4 : A / 4 ≤ E := by
    have e1 : s ^ 2 / (2 * p) = A / 2 := by rw [hAdef]; ring
    have e2 : 3 / p ≤ A / 8 := by linarith [show 24 / p = 8 * (3 / p) by ring]
    linarith
  have hFm : Measurable F := measurable_log_integral_exp_dotProduct ha hh
  have hFi : Integrable (fun x => |F x - E| ^ 3) (Measure.pi μ) := by
    refine .of_bound (continuous_abs.measurable.comp (hFm.sub_const E) |>.pow_const
      3).aestronglyMeasurable ((A + |E|) ^ 3) (.of_forall fun x => ?_)
    obtain ⟨-, -, h2⟩ := log_integral_exp_mem_Icc (G := G) (v := fun t => a t ⬝ᵥ x) hh h0
      (hum.comp measurable_prodMk_right)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_of_nonneg h2.1]
    exact h2.2
  have hA8 : 0 < A / 8 := by linarith
  rw [le_div_iff₀' (pow_pos hA8 3)]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => by positivity) hFi
    ((A / 8) ^ 3)).trans h3)
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (by positivity)
  have h5 := log_integral_exp_le_log_two hh h0 hτ (hum.comp measurable_prodMk_right) hx
  refine pow_le_pow_left₀ hA8.le ?_ 3
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith [Real.log_two_lt_d9, show F x ≤ Real.log 2 from h5]

/-- The bound of order `s ^ 3 / l ^ 3` at the scale `s = √(p l)`, as a power of `l`. -/
private theorem mul_sqrt_pow_three_div_le {l C : ℝ} (hp1 : p ≤ 1) (hl : 0 < l) (hC : 0 ≤ C) :
    C * √(p * l) ^ 3 / l ^ 3 ≤ C * l ^ (-(3 / 2) : ℝ) := by
  have hq0 : 0 < √l := Real.sqrt_pos.2 hl
  have hq2 : √l ^ 2 = l := Real.sq_sqrt hl.le
  have e1 : l ^ (-(3 / 2) : ℝ) = (√l ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hl.le]
    norm_num
  calc C * √(p * l) ^ 3 / l ^ 3 ≤ C * √l ^ 3 / l ^ 3 := by
        gcongr
        exact mul_le_of_le_one_left hl.le hp1
    _ = C * l ^ (-(3 / 2) : ℝ) := by
        rw [e1]
        nth_rw 2 [← hq2]
        field_simp

/-- The scale `s = √(p l)` for large `l`. -/
private theorem sqrt_mul_scale {l τ : ℝ} (hp0 : 0 < p) (hl0 : 0 < l)
    (hl : (24 + 4 * τ ^ 2) / p ≤ l) : √(p * l) ^ 2 = p * l ∧ 1 ≤ √(p * l) ∧ τ ≤ √(p * l) / 2 ∧
      24 ≤ √(p * l) ^ 2 := by
  have h2 : √(p * l) ^ 2 = p * l := Real.sq_sqrt (mul_pos hp0 hl0).le
  have h0 : 0 < √(p * l) := Real.sqrt_pos.2 (mul_pos hp0 hl0)
  have h3 : 24 + 4 * τ ^ 2 ≤ √(p * l) ^ 2 := by rwa [h2, ← div_le_iff₀' hp0]
  exact ⟨h2, by nlinarith, by nlinarith [sq_nonneg τ], by nlinarith [sq_nonneg τ]⟩

/-- The error of the Lindeberg comparison at the scale `s = √(p l)` is at most `l / 8`, if `l` is at
most a small multiple of `n = r ^ 2`. -/
private theorem mul_sqrt_pow_three_div_le_div_eight {l C r : ℝ} (hp0 : 0 < p) (hl : 0 < l)
    (hr : 0 < r) (h : l * ((8 * C * p) ^ 2 * p) ≤ r ^ 2) :
    C * √(p * l) ^ 2 * √(p * l) / r ≤ l / 8 := by
  have h2 : √(p * l) ^ 2 = p * l := Real.sq_sqrt (mul_pos hp0 hl).le
  have e3 : 8 * C * p * √(p * l) ≤ r := by
    refine le_of_sq_le_sq ?_ hr.le
    rwa [mul_pow, h2, ← mul_assoc, mul_comm]
  rw [h2, div_le_iff₀ hr]
  linear_combination l / 8 * e3

/-- **The lower tail of the mass of a random half-space.** Let `τ`, `c < 1`, `ε > 0`, `R` and `m`
be given. There is a constant `K` with the following property. Let `G` be a probability measure on
unit vectors `a t` of `ℝ^n` with coordinates of size at most `R / √n`, and let two independent
vectors of law `G` have an inner product larger than `c` with probability at most `exp (-ε n)`. Let
the row `x` have independent coordinates of mean `0`, variance `1` and third absolute moment at most
`m`. Then `P (G {t | τ ≤ a t ⬝ᵥ x} ≤ exp (-l)) ≤ K l ^ (-3 / 2)` for `K ≤ l ≤ n / K`. -/
theorem exists_forall_measureReal_halfspace_le {c ε : ℝ} (τ R m : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : Type*} [MeasurableSpace T] {G : Measure T}
      [IsProbabilityMeasure G] {ι : Type*} [Fintype ι] {a : T → ι → ℝ} {μ : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (μ i)], Measurable a → (∀ t, a t ⬝ᵥ a t = 1) →
      (∀ t i, |a t i| ≤ R / √(Fintype.card ι)) →
      (∀ i, Integrable (fun x => |x| ^ 3) (μ i)) → (∀ i, ∫ x, x ∂μ i = 0) →
      (∀ i, ∫ x, x ^ 2 ∂μ i = 1) → (∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) →
      (G.prod G).real {q | c < a q.1 ⬝ᵥ a q.2} ≤ Real.exp (-(ε * Fintype.card ι)) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi μ).real {x | G.real {t | τ ≤ a t ⬝ᵥ x} ≤ Real.exp (-l)} ≤
          K * l ^ (-(3 / 2) : ℝ) := by
  set p : ℝ := (1 - c) ^ 2 / 1536 with hp
  have hp0 : 0 < p := div_pos (pow_pos (sub_pos.2 hc1) 2) (by norm_num)
  have hp1 : p ≤ 1 := by rw [hp]; nlinarith
  obtain ⟨B, hB, hstep⟩ := exists_forall_scaled_step_hasDerivAt hp0 hp1
  have hB0 : 0 < B := one_pos.trans_le hB
  set C₁ : ℝ := 13 / 6 * (B * |R|) ^ 3 * (|m| + 2) with hC₁
  set C₂ : ℝ := 512 * (9 + 2 * |m|) * (B * |R|) ^ 3 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨1 + C₂ + 12 / ε + (24 + 4 * τ ^ 2) / p + (8 * C₁ * p) ^ 2 * p, ?_, ?_⟩
  · have : 0 ≤ C₂ + 12 / ε + (24 + 4 * τ ^ 2) / p + (8 * C₁ * p) ^ 2 * p := by positivity
    linarith
  intro T _ G _ ι _ a μ _ ha ha1 hR hμ hμ1 hμ2 hμ3 hcov l hl
  set K : ℝ := 1 + C₂ + 12 / ε + (24 + 4 * τ ^ 2) / p + (8 * C₁ * p) ^ 2 * p with hK
  obtain ⟨q1, q2, q3⟩ : 0 ≤ 12 / ε ∧ 0 ≤ (24 + 4 * τ ^ 2) / p ∧ 0 ≤ (8 * C₁ * p) ^ 2 * p :=
    ⟨by positivity, by positivity, by positivity⟩
  have hK0 : 0 < K := by linarith
  have hl0 : 0 < l := hK0.trans_le hl.1
  have hln : l * K ≤ Fintype.card ι := (le_div_iff₀ hK0).1 hl.2
  set r : ℝ := √(Fintype.card ι) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ((mul_pos hl0 hK0).trans_le hln)
  have hr2 : r ^ 2 = Fintype.card ι := Real.sq_sqrt (Nat.cast_nonneg _)
  set s : ℝ := √(p * l) with hs
  obtain ⟨hs2, hs1, hτs, hs24⟩ := sqrt_mul_scale (τ := τ) hp0 hl0 (by linarith [hl.1])
  rw [← hs] at hs2 hs1 hτs hs24
  have hsp : s ^ 2 / p = l := by rw [hs2]; field_simp
  obtain ⟨h, h₁, h₂, h₃, d1, d2, d3, b1, b2, b3, h0, hz, hA⟩ := hstep s hs1
  have hBs : 1 ≤ B * s := one_le_mul_of_one_le_of_one_le hB hs1
  have key := measureReal_halfspace_le_exp_neg_sq_div (G := G) (β := Real.exp (-(ε * r ^ 2 / 12)))
    (δ := |R| / r) (m := |m|) ha ha1 (fun t i => (hR t i).trans (by gcongr; exact le_abs_self R)) hμ
    hμ1 hμ2 (fun i => (hμ3 i).trans (le_abs_self m)) d1 d2 d3 hBs b1 b2 b3 (by positivity) h0
    (fun y hy => hz y (hy.le.trans hτs)) hA hc0 hc1 (by rw [hp]; ring) (Real.exp_pos _)
    (hcov.trans_eq ?_) ?_ hs24 ?_
  · rw [hsp, ← hr] at key
    refine (key.trans ?_).trans (mul_le_mul_of_nonneg_right (by linarith : C₂ ≤ K) (by positivity))
    refine le_of_eq_of_le ?_ (mul_sqrt_pow_three_div_le hp1 hl0 hC₂0)
    rw [hC₂, ← hs]
    field_simp
    ring
  · rw [hr2, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  · rw [hsp, Real.log_exp, neg_neg, hr2, le_div_iff₀ (by norm_num), ← div_le_iff₀' hε,
      mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith) hl0.le).trans hln
  · have e4 : r ^ 2 * (13 / 6 * (B * s * (|R| / r)) ^ 3 * (|m| + 2)) = C₁ * s ^ 2 * s / r := by
      rw [hC₁]
      field_simp
    rw [hsp, ← hr2, e4]
    exact mul_sqrt_pow_three_div_le_div_eight hp0 hl0 hr0
      ((mul_le_mul_of_nonneg_left (by linarith) hl0.le).trans (hln.trans_eq hr2.symm))

end ProbabilityTheory
