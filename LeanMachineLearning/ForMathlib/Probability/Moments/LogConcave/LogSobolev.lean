/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.Herbst
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DescendingSlope
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.QuadraticInfConvolution

/-!
# The logarithmic Sobolev inequality for uniformly log-concave measures

Let `H` be `m`-strongly convex on a convex set `C` of a finite-dimensional normed space, `m > 0`,
and let `μ` be the probability measure with density proportional to `exp (-H)` on `C`. Then `μ`
satisfies the logarithmic Sobolev inequality with the constant `1 / m`, whatever the dimension and
the norm. No smoothness of `H` is needed.

The proof is that of Bobkov and Ledoux. For a Lipschitz `f` and `t > 0`, the Prékopa--Leindler
inequality gives `(∫ exp ((1 + t) f) dμ) ^ (1 / (1 + t)) ≤ ∫ exp f_t dμ` with the sup-convolution
`f_t z = ⨆ x, f x - m d(x, z)² / (2 t)`. To first order in `t`, the left side gains the entropy of
`exp f`, and the right side gains `(2 m)⁻¹ ∫ ‖∇f‖² exp f dμ`.

## Main results

* `MeasureTheory.klDiv_tilted_le_of_strongConvexOn`: the inequality for the density `exp f`, for
  Lipschitz `f` and any bound for the descending slope of `f`.
* `MeasureTheory.entropy_exp_le_of_strongConvexOn`: the same with real integrals.
* `MeasureTheory.logSobolevInequality_of_strongConvexOn`: the inequality for smooth functions.
* `MeasureTheory.integrable_and_hasSubgaussianMGF_of_strongConvexOn`: functions which are Lipschitz
  on `C` are sub-Gaussian, with the variance proxy `A² / m`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.19.
* S. G. Bobkov, M. Ledoux, *From Brunn-Minkowski to Brascamp-Lieb and to logarithmic Sobolev
  inequalities*, Geom. Funct. Anal. 10 (2000), 1028-1052.
-/

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter TauCeti
open scoped ENNReal NNReal Topology

public section

namespace MeasureTheory

section Expansion

variable {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {K κ : ℝ≥0} {t : ℝ}

/-- The increment of the sup-convolution of `f` at time `t`, written as an inf-convolution. -/
local notation "incr(" κ ", " f ", " t ", " x ")" =>
  -(⨅ y, (t * -f y + dist x y ^ 2 / (κ : ℝ≥0))) / t - f x

private theorem incr_nonneg (hf : LipschitzWith K f) (hκ : κ ≠ 0) (ht : 0 < t) (x : X) :
    0 ≤ incr(κ, f, t, x) := by
  rw [sub_nonneg, le_div_iff₀ ht]
  have hF : LipschitzWith K fun y ↦ -f y := hf.neg
  linarith [hF.iInf_add_sq_div_le hκ ht.le x]

private theorem incr_le (hf : LipschitzWith K f) (hκ : κ ≠ 0) (ht : 0 < t) (x : X) :
    incr(κ, f, t, x) ≤ κ * K ^ 2 / 4 * t := by
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  have hF : LipschitzWith K fun y ↦ -f y := hf.neg
  linarith [hF.mul_sub_le_iInf_add_sq_div hκ ht.le x]

private theorem eventually_incr_le (hf : LipschitzWith K f) (hκ : κ ≠ 0) {x : X} {G : ℝ}
    (hG : ∀ᶠ y in 𝓝 x, f y - f x ≤ G * dist x y) :
    ∀ᶠ t in 𝓝[>] 0, incr(κ, f, t, x) ≤ κ * G ^ 2 / 4 * t := by
  have hF : LipschitzWith K fun y ↦ -f y := hf.neg
  have h := (hF.eventually_mul_sub_le_iInf_add_sq_div hκ (x := x) (G := G)
    (hG.mono fun y hy ↦ by linarith)).filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  filter_upwards [h, self_mem_nhdsWithin] with t h1 (ht : 0 < t)
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  linarith

/-- The first order expansion of `(1 + t) (exp (b t) - 1) / t`. -/
private theorem tendsto_one_add_mul_exp_sub_one_div (b : ℝ) :
    Tendsto (fun t ↦ (1 + t) * ((exp (b * t) - 1) / t)) (𝓝[>] 0) (𝓝 b) := by
  have h1 : HasDerivAt (fun t ↦ exp (b * t)) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).exp
  have h2 := h1.tendsto_slope_zero_right
  have h3 : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t).tendsto' 0 1 (add_zero 1)).mono_left
      nhdsWithin_le_nhds
  simpa [div_eq_inv_mul] using h3.mul h2

private theorem exp_sub_one_div_le {b t z : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : z ≤ b * t) : (exp z - 1) / t ≤ b * exp b := by
  rw [div_le_iff₀ ht]
  have h1 : exp z ≤ exp (b * t) := exp_le_exp.2 hz
  have h2 : exp (b * t) ≤ exp b := exp_le_exp.2 (mul_le_of_le_one_right hb ht1)
  have h3 : exp (b * t) * exp (-(b * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith [add_one_le_exp (-(b * t)), exp_pos (b * t),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ b * t)]

/-- The limit of the right side: the upper bound for one point `x`. -/
private theorem limsup_ofReal_incr_le (hf : LipschitzWith K f) (hκ : κ ≠ 0) {x : X} {G : ℝ}
    (hG : ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x ≤ (G + ε) * dist x y) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[>] 0)) :
    limsup (fun n ↦ ENNReal.ofReal ((1 + t n) * ((exp incr(κ, f, t n, x) - 1) / t n))) atTop ≤
      ENNReal.ofReal (κ * G ^ 2 / 4) := by
  have hc : Continuous fun ε ↦ ENNReal.ofReal (κ * (G + ε) ^ 2 / 4) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hε := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [add_zero] at hε
  refine ge_of_tendsto hε (eventually_mem_nhdsWithin.mono fun ε hε' ↦ ?_)
  refine le_trans (limsup_le_limsup ?_) (ENNReal.tendsto_ofReal
    ((tendsto_one_add_mul_exp_sub_one_div (κ * (G + ε) ^ 2 / 4)).comp ht)).limsup_eq.le
  filter_upwards [ht.eventually (eventually_incr_le hf hκ (hG ε hε')),
    ht.eventually self_mem_nhdsWithin] with n hn (hn0 : 0 < t n)
  simp only [Function.comp_apply]
  gcongr

/-- The change of measure from `μ` to the tilted measure in an exponential integral. -/
private theorem lintegral_exp_add_eq_mul_lintegral_tilted {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NeZero μ] {f : Ω → ℝ} (hef : Integrable (fun x ↦ exp (f x)) μ)
    (h : Ω → ℝ) : ∫⁻ x, ENNReal.ofReal (exp (f x + h x)) ∂μ =
      ENNReal.ofReal (∫ x, exp (f x) ∂μ) * ∫⁻ x, ENNReal.ofReal (exp (h x)) ∂μ.tilted f := by
  have hM := integral_exp_pos hef
  rw [lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc]
  rw [← ENNReal.ofReal_mul hM.le, mul_div_cancel₀ _ hM.ne']

/-- The logarithm of the inequality at a fixed `t`. -/
private theorem sub_log_le_of_rpow_le {M B R a : ℝ} (hM : 0 < M) (hR : 0 < R) (ht : 0 < t)
    (hB : exp (t * a) ≤ B) (h : (M * B) ^ (1 / (1 + t)) ≤ M * R) :
    a - log M ≤ (1 + t) * ((R - 1) / t) := by
  have hB0 : 0 < B := (exp_pos _).trans_le hB
  have h1 : 1 / (1 + t) * log (M * B) ≤ log (M * R) :=
    (log_rpow (by positivity) _).symm.trans_le (log_le_log (by positivity) h)
  rw [log_mul hM.ne' hB0.ne', log_mul hM.ne' hR.ne', one_div, inv_mul_le_iff₀ (by positivity)] at h1
  have h2 : t * a ≤ log B := (le_log_iff_exp_le hB0).2 hB
  rw [← mul_div_assoc, le_div_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hR) (by positivity : 0 ≤ 1 + t)]

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The increments have bounded exponentials, so their exponential integrals are finite. -/
private theorem integrable_exp_incr (hf : LipschitzWith K f) (hκ : κ ≠ 0) (ht : 0 < t)
    (ν : Measure X) [IsFiniteMeasure ν] : Integrable (fun x ↦ exp incr(κ, f, t, x)) ν := by
  have hF : LipschitzWith K fun y ↦ -f y := hf.neg
  exact .of_mem_Icc 0 (exp (κ * K ^ 2 / 4 * t))
    (((hF.measurable_iInf_add_sq_div hκ ht.le).neg.div_const t).sub
      hf.continuous.measurable).exp.aemeasurable
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (incr_le hf hκ ht x)⟩)

variable (hf : LipschitzWith K f) (hκ : κ ≠ 0) (hef : Integrable (fun x ↦ exp (f x)) μ)
  (h : ∀ t : ℝ, 0 < t → (∫⁻ x, ENNReal.ofReal (exp ((1 + t) * f x)) ∂μ) ^ (1 / (1 + t)) ≤
    ∫⁻ x, ENNReal.ofReal (exp (-(⨅ y, (t * -f y + dist x y ^ 2 / κ)) / t)) ∂μ)

include hf hκ hef h

/-- The hypothesis, rewritten for the tilted measure. -/
private theorem rpow_le_mul_lintegral_incr (ht : 0 < t) :
    (ENNReal.ofReal (∫ x, exp (f x) ∂μ) *
        ∫⁻ x, ENNReal.ofReal (exp (t * f x)) ∂μ.tilted f) ^ (1 / (1 + t)) ≤
      ENNReal.ofReal (∫ x, exp (f x) ∂μ) *
        ENNReal.ofReal (∫ x, exp incr(κ, f, t, x) ∂μ.tilted f) := by
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_incr hf hκ ht _)
      (ae_of_all _ fun x ↦ (exp_pos _).le),
    ← lintegral_exp_add_eq_mul_lintegral_tilted hef,
    ← lintegral_exp_add_eq_mul_lintegral_tilted hef]
  simpa only [add_sub_cancel, one_add_mul] using h t ht

private theorem integrable_exp_mul_tilted (ht : 0 < t) :
    Integrable (fun x ↦ exp (t * f x)) (μ.tilted f) := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (hf.continuous.measurable.const_mul t).exp.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (exp_pos _).le)).1 fun htop ↦ ?_
  have hle := rpow_le_mul_lintegral_incr hf hκ hef h ht
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (integral_exp_pos hef)).ne',
    ENNReal.top_rpow_of_pos (by positivity), top_le_iff] at hle
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hle

private theorem integrable_tilted_self : Integrable f (μ.tilted f) := by
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have h1 := integrable_exp_mul_tilted hf hκ hef h one_pos
  have h2 : Integrable (fun x ↦ exp (-f x)) (μ.tilted f) := by
    rw [integrable_tilted_iff hef]
    simp [← exp_add]
  refine (h1.add h2).mono' hf.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [one_mul, Pi.add_apply, norm_eq_abs]
  exact abs_le.2 ⟨by linarith [add_one_le_exp (-f x), exp_pos (f x)],
    by linarith [add_one_le_exp (f x), exp_pos (-f x)]⟩

/-- The inequality at a fixed `t`: Jensen's inequality for the left side. -/
private theorem integral_sub_log_le_integral_incr (ht : 0 < t) :
    ∫ x, f x ∂μ.tilted f - log (∫ x, exp (f x) ∂μ) ≤
      ∫ x, (1 + t) * ((exp incr(κ, f, t, x) - 1) / t) ∂μ.tilted f := by
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have hM := integral_exp_pos hef
  have hfi := integrable_tilted_self hf hκ hef h
  have het := integrable_exp_mul_tilted hf hκ hef h ht
  have hi := integrable_exp_incr hf hκ ht (μ.tilted f)
  have hJ : exp (t * ∫ x, f x ∂μ.tilted f) ≤ ∫ x, exp (t * f x) ∂μ.tilted f := by
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (by simp)
      (hfi.const_mul t) het
  have hle := rpow_le_mul_lintegral_incr hf hκ hef h ht
  rw [← ofReal_integral_eq_lintegral_ofReal het (ae_of_all _ fun x ↦ (exp_pos _).le),
    ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hM.le,
    ENNReal.ofReal_rpow_of_pos (mul_pos hM (integral_exp_pos het))] at hle
  have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM.le (integral_exp_pos hi).le)).1 hle
  refine (sub_log_le_of_rpow_le hM (integral_exp_pos hi) ht hJ hle').trans_eq ?_
  rw [integral_const_mul, integral_div, integral_sub hi (integrable_const 1)]
  simp

/-- **From a family of exponential inequalities to a logarithmic Sobolev inequality**, on a metric
space: let `t → 0`, with the reverse Fatou lemma on the right side. -/
private theorem klDiv_tilted_le_of_forall_rpow_le {g : X → ℝ}
    (hg : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x ≤ (g x + ε) * dist x y) :
    klDiv (μ.tilted f) μ ≤ ∫⁻ x, ENNReal.ofReal (κ * g x ^ 2 / 4) ∂μ.tilted f := by
  have hF : LipschitzWith K fun y ↦ -f y := hf.neg
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have hfi := integrable_tilted_self hf hκ hef h
  have hfin : klDiv (μ.tilted f) μ ≠ ∞ := klDiv_tilted_left_ne_top hfi
  have hKL := toReal_klDiv_tilted_right hfi hef hfin
  rw [klDiv_self, ENNReal.toReal_zero] at hKL
  let t (n : ℕ) : ℝ := 1 / (n + 1)
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have ht : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ht0⟩
  let w (n : ℕ) (x : X) : ℝ := (1 + t n) * ((exp incr(κ, f, t n, x) - 1) / t n)
  have hw0 (n : ℕ) (x : X) : 0 ≤ w n x := mul_nonneg (by linarith [ht0 n])
    (div_nonneg (sub_nonneg.2 (one_le_exp (incr_nonneg hf hκ (ht0 n) x))) (ht0 n).le)
  have hwB (n : ℕ) (x : X) : w n x ≤ 2 * (κ * K ^ 2 / 4 * exp (κ * K ^ 2 / 4)) := by
    have h1 := exp_sub_one_div_le (by positivity) (ht0 n) (ht1 n) (incr_le hf hκ (ht0 n) x)
    exact mul_le_mul (by linarith [ht1 n]) h1
      (div_nonneg (sub_nonneg.2 (one_le_exp (incr_nonneg hf hκ (ht0 n) x))) (ht0 n).le)
      zero_le_two
  have hwm (n : ℕ) : Measurable (w n) := by
    have := hF.measurable_iInf_add_sq_div hκ (ht0 n).le
    have := hf.continuous.measurable
    fun_prop
  have hle (n : ℕ) : klDiv (μ.tilted f) μ ≤ ∫⁻ x, ENNReal.ofReal (w n x) ∂μ.tilted f := by
    have hwi : Integrable (w n) (μ.tilted f) := .of_mem_Icc 0 _ (hwm n).aemeasurable
      (ae_of_all _ fun x ↦ ⟨hw0 n x, hwB n x⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ (hw0 n)),
      ← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
      (integral_sub_log_le_integral_incr hf hκ hef h (ht0 n)))
    linarith
  have hg' : ∀ᵐ x ∂μ.tilted f, ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x ≤ (g x + ε) * dist x y :=
    (tilted_absolutelyContinuous μ f).ae_le hg
  calc klDiv (μ.tilted f) μ ≤ limsup (fun n ↦ ∫⁻ x, ENNReal.ofReal (w n x) ∂μ.tilted f) atTop :=
        le_limsup_of_frequently_le (.of_forall hle)
    _ ≤ ∫⁻ x, limsup (fun n ↦ ENNReal.ofReal (w n x)) atTop ∂μ.tilted f :=
        limsup_lintegral_le (fun _ ↦ ENNReal.ofReal (2 * (κ * K ^ 2 / 4 * exp (κ * K ^ 2 / 4))))
          (fun n ↦ (hwm n).ennreal_ofReal)
          (fun n ↦ ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hwB n x))
          (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
    _ ≤ _ := lintegral_mono_ae (hg'.mono fun x hx ↦ limsup_ofReal_incr_le hf hκ hx ht)

end Expansion

section StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E}
  {H : E → ℝ} {m : ℝ≥0}

/-- **The logarithmic Sobolev inequality for uniformly log-concave measures, for the density
`exp f`.** Let `H` be `m`-strongly convex on the convex set `C`, `m > 0`, and let `μ` be the
probability measure with density proportional to `exp (-H)` on `C`. If `f` is Lipschitz with
`exp f` integrable, and `f` increases near almost every `x` with slope at most `g x`, then the
measure `ν` with density proportional to `exp f` satisfies `D(ν ‖ μ) ≤ (2 m)⁻¹ ∫ g² dν`. -/
theorem klDiv_tilted_le_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ = (μ₀.restrict C).tilted fun x ↦ -H x) {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hef : Integrable (fun x ↦ exp (f x)) μ) {g : E → ℝ}
    (hg : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x ≤ (g x + ε) * dist x y) :
    klDiv (μ.tilted f) μ ≤ ((2 * m)⁻¹ : ℝ≥0) * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ.tilted f := by
  have hκ : (2 * m⁻¹ : ℝ≥0) ≠ 0 := by positivity
  have hF : LipschitzWith K fun y ↦ -f y := hf.neg
  refine (klDiv_tilted_le_of_forall_rpow_le hf hκ hef (fun t ht ↦ ?_) hg).trans_eq ?_
  · have h1t : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp; ring
    have key := lintegral_exp_rpow_mul_lintegral_exp_rpow_le_of_strongConvexOn (μ₀ := μ₀) hH
      (s := 1 / (1 + t)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
      (a := fun x ↦ (1 + t) * f x) (b := fun _ ↦ 0)
      (g := fun z ↦ -(⨅ y, (t * -f y + dist z y ^ 2 / (2 * m⁻¹ : ℝ≥0))) / t)
      ((hF.measurable_iInf_add_sq_div hκ ht.le).neg.div_const t) fun x y ↦ by
        have h1 := ciInf_le (hF.bddBelow_range_mul_add_sq_div hκ ht.le
          ((1 / (1 + t)) • x + (1 - 1 / (1 + t)) • y)) x
        have h2 : dist ((1 / (1 + t)) • x + (1 - 1 / (1 + t)) • y) x =
            t / (1 + t) * ‖x - y‖ := by
          rw [dist_eq_norm, ← h1t, ← norm_neg (x - y), ← norm_smul_of_nonneg (by
            rw [h1t]; positivity)]
          congr 1
          module
        rw [h2, h1t] at h1
        simp only [mul_zero, add_zero, h1t]
        rw [← sub_le_iff_le_add', le_div_iff₀ ht]
        refine le_trans (le_of_eq ?_) (neg_le_neg h1)
        push_cast
        field_simp
        ring
    simpa [← hμ] using key
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 1
    push_cast
    field_simp
    ring

/-- **The logarithmic Sobolev inequality in entropy form** for a uniformly log-concave probability
measure: `Ent_μ(exp f) ≤ (2 m)⁻¹ ∫ g² exp f dμ` for a Lipschitz `f` and a bound `g` for its
slope. -/
theorem entropy_exp_le_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ = (μ₀.restrict C).tilted fun x ↦ -H x) {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hef : Integrable (fun x ↦ exp (f x)) μ) {g : E → ℝ}
    (hg : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x ≤ (g x + ε) * dist x y)
    (hgi : Integrable (fun x ↦ g x ^ 2 * exp (f x)) μ) :
    μ.entropy (fun x ↦ exp (f x)) ≤ (2 * m : ℝ)⁻¹ * ∫ x, g x ^ 2 * exp (f x) ∂μ := by
  have hM := integral_exp_pos hef
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have hle := klDiv_tilted_le_of_strongConvexOn hH hm hμ hf hef hg
  have hgν : Integrable (fun x ↦ g x ^ 2) (μ.tilted f) := by
    rw [integrable_tilted_iff hef]
    simpa only [smul_eq_mul, mul_comm] using hgi
  rw [← ofReal_integral_eq_lintegral_ofReal hgν (ae_of_all _ fun x ↦ sq_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hle
  have hfin : klDiv (μ.tilted f) μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hfi : Integrable f (μ.tilted f) := by
    have h1 := ((klDiv_ne_top_iff.1 hfin).2.congr (llr_tilted_self hef)).add
      (integrable_const (log (∫ y, exp (f y) ∂μ)))
    exact h1.congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
  have hKL := toReal_klDiv_tilted_right hfi hef hfin
  rw [klDiv_self, ENNReal.toReal_zero] at hKL
  have hle' := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hI (u : E → ℝ) :
      ∫ x, u x ∂μ.tilted f = (∫ x, exp (f x) ∂μ)⁻¹ * ∫ x, u x * exp (f x) ∂μ := by
    rw [integral_tilted, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  rw [hI] at hKL hle'
  have h2 : (∫ x, exp (f x) ∂μ)⁻¹ * ∫ x, f x * exp (f x) ∂μ - log (∫ x, exp (f x) ∂μ) ≤
      (2 * m : ℝ)⁻¹ * ((∫ x, exp (f x) ∂μ)⁻¹ * ∫ x, g x ^ 2 * exp (f x) ∂μ) := by
    push_cast at hle'
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hM.le
  rw [Measure.entropy_def]
  simp only [log_exp, mul_comm (exp _)]
  refine le_trans (le_of_eq ?_) (h3.trans_eq ?_) <;> field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The weighted squared gradient of `log (φ ^ 2 + ε)` is at most `4 ‖∇φ‖²`. -/
private theorem sq_norm_smul_mul_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) (L : E →L[ℝ] ℝ) :
    ‖(2 * a / (a ^ 2 + ε)) • L‖ ^ 2 * (a ^ 2 + ε) ≤ 4 * ‖L‖ ^ 2 := by
  have hpos : 0 < a ^ 2 + ε := by positivity
  have h1 : ‖(2 * a / (a ^ 2 + ε)) • L‖ ^ 2 * (a ^ 2 + ε) =
      4 * ‖L‖ ^ 2 * (a ^ 2 / (a ^ 2 + ε)) := by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [h1]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one hpos).2 (le_add_of_nonneg_right hε.le))

/-- The inequality for compactly supported functions, with `φ ^ 2 + ε` in place of `φ ^ 2`. -/
private theorem entropy_sq_add_le_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ = (μ₀.restrict C).tilted fun x ↦ -H x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    μ.entropy (fun x ↦ φ x ^ 2 + ε) ≤ 2 * (m : ℝ)⁻¹ * ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hpos (x : E) : 0 < φ x ^ 2 + ε := by positivity
  have hexp (x : E) : exp (log (φ x ^ 2 + ε)) = φ x ^ 2 + ε := exp_log (hpos x)
  have hdf (x : E) : HasFDerivAt (fun x ↦ log (φ x ^ 2 + ε))
      ((2 * φ x / (φ x ^ 2 + ε)) • fderiv ℝ φ x) x := by
    have h1 := ((((hφ.differentiable one_ne_zero) x).hasFDerivAt.pow 2).add_const ε).log
      (hpos x).ne'
    refine h1.congr_fderiv ?_
    ext v
    simp
    ring
  have hcd : ContDiff ℝ 1 fun x ↦ log (φ x ^ 2 + ε) :=
    ((hφ.pow 2).add contDiff_const).log fun x ↦ (hpos x).ne'
  obtain ⟨K, hK⟩ := (hcd.sub (contDiff_const (c := log ε))).lipschitzWith_of_hasCompactSupport
    (hc.comp_left (g := fun a ↦ log (a ^ 2 + ε) - log ε) (by simp)) one_ne_zero
  have hf : LipschitzWith K fun x ↦ log (φ x ^ 2 + ε) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h := hK.dist_le_mul x y
    simp only [Function.comp_apply] at h
    rwa [dist_sub_right] at h
  have hD : Continuous fun x ↦ ‖fderiv ℝ φ x‖ := (hφ.continuous_fderiv one_ne_zero).norm
  have hi2 : Integrable (fun x ↦ φ x ^ 2) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).integrable_sq
  have hiD : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) μ :=
    (hD.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm).integrable_sq
  have hgi : Integrable (fun x ↦ ‖(2 * φ x / (φ x ^ 2 + ε)) • fderiv ℝ φ x‖ ^ 2 *
      exp (log (φ x ^ 2 + ε))) μ := by
    simp only [hexp]
    refine (hiD.const_mul 4).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x ↦ ?_)
    · have h1 := hφ.continuous
      have h2 := hφ.continuous_fderiv one_ne_zero
      fun_prop (disch := exact fun x ↦ (hpos x).ne')
    · rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le)]
      exact sq_norm_smul_mul_le _ hε _
  have key := entropy_exp_le_of_strongConvexOn hH hm hμ hf
    ((hi2.add (integrable_const ε)).congr (ae_of_all _ fun x ↦ (hexp x).symm))
    (g := fun x ↦ ‖(2 * φ x / (φ x ^ 2 + ε)) • fderiv ℝ φ x‖) (ae_of_all _ fun x δ hδ ↦ by
      filter_upwards [(hdf x).eventually_norm_sub_le hδ] with y hy
      rw [dist_eq_norm']
      exact (le_abs_self _).trans hy) hgi
  simp only [hexp] at key hgi
  refine key.trans ?_
  calc _ ≤ (2 * m : ℝ)⁻¹ * ∫ x, 4 * ‖fderiv ℝ φ x‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono hgi (hiD.const_mul 4)
          fun x ↦ sq_norm_smul_mul_le _ hε _) (by positivity)
    _ = _ := by
        rw [integral_const_mul]
        ring

/-- **The logarithmic Sobolev inequality for uniformly log-concave measures** (van Handel, Problem
3.19(d)). Let `H` be `m`-strongly convex on the convex set `C` of a finite-dimensional normed space,
`m > 0`. The measure `μ` with density proportional to `exp (-H)` on `C` satisfies
`Ent_μ(f²) ≤ (2 / m) ∫ ‖∇f‖² dμ` for every smooth `f` for which both sides are defined. -/
theorem logSobolevInequality_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0) :
    ((μ₀.restrict C).tilted fun x ↦ -H x).LogSobolevInequality (m : ℝ)⁻¹ := by
  set μ := (μ₀.restrict C).tilted fun x ↦ -H x with hμ
  rcases eq_zero_or_isProbabilityMeasure μ with h0 | hprob
  · exact (Measure.LogSobolevInequality_def _ _).2 fun f _ _ _ _ ↦ by
      simp [h0, Measure.entropy_def]
  refine Measure.logSobolevInequality_iff_forall_hasCompactSupport.2 fun φ hφ hc ↦ ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hlim := Measure.tendsto_entropy_of_dominated (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε x ↦ φ x ^ 2 + ε) (f := fun x ↦ φ x ^ 2) (fun _ ↦ M ^ 2 + 1)
    (.of_forall fun ε ↦ ((hφ.continuous.pow 2).add continuous_const).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ae_of_all _ fun x ↦ by
      simp only [Pi.zero_apply]; positivity)
    ((eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun _ h ↦ h).mono fun ε hε ↦ ae_of_all _ fun x ↦
      add_le_add (sq_le_sq' (abs_le.1 (hM x)).1 (abs_le.1 (hM x)).2) hε.2.le)
    (integrable_const _) (integrable_const _) (ae_of_all _ fun x ↦
      ((by fun_prop : Continuous fun ε ↦ φ x ^ 2 + ε).tendsto' 0 _ (add_zero _)).mono_left
        nhdsWithin_le_nhds)
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦
    entropy_sq_add_le_of_strongConvexOn hH hm hμ hφ1 hc hε)

/-- **Gaussian concentration for uniformly log-concave measures.** Let `H` be `m`-strongly convex on
the convex set `C`, `m > 0`, and let `μ` have density proportional to `exp (-H)` on `C`. A function
which is `A`-Lipschitz on `C` is integrable, and it is sub-Gaussian about its mean with variance
proxy `A² / m`. The norm is arbitrary. -/
theorem integrable_and_hasSubgaussianMGF_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0)
    {f : E → ℝ} {A : ℝ≥0} (hf : LipschitzOnWith A f C) {μ : Measure E}
    (hμ : μ = (μ₀.restrict C).tilted fun x ↦ -H x) :
    Integrable f μ ∧ HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (m⁻¹ * A ^ 2) μ := by
  have : IsZeroOrProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  rcases eq_zero_or_isProbabilityMeasure μ with h0 | hprob
  · rw [h0]
    exact ⟨integrable_zero_measure, ⟨by simp, by simp [mgf, exp_nonneg]⟩⟩
  have hS : μ.LogSobolevInequality (m : ℝ)⁻¹ := hμ ▸ logSobolevInequality_of_strongConvexOn hH hm
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have he : g =ᵐ[μ] f := by
    rw [hμ]
    exact (ae_mem_of_tilted_restrict (hH.1.nullMeasurableSet μ₀)).mono fun x hx ↦ (hfg hx).symm
  refine ⟨(hS.integrable_of_lipschitzWith hg).congr he, ?_⟩
  rw [← integral_congr_ae he]
  have key := (hS.hasSubgaussianMGF_of_lipschitzWith hg).congr (he.sub .rfl)
  rwa [← NNReal.coe_inv, Real.toNNReal_coe] at key

end StrongConvexOn

end MeasureTheory

end
