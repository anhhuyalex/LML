/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference
import LeanMachineLearning.ForMathlib.Probability.GartnerEllis
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.FieldLogPartition
public import TauCeti.Probability.LargeDeviations.ExponentialChebyshev
public import TauCeti.Probability.LargeDeviations.Weak
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Gärtner–Ellis theorem for a vector space of test functions

Let `X` be a topological space, and let `φ v`, for `v` in a real vector space `V`, be real functions
on `X` that depend linearly on `v` and induce the topology of `X`. Examples are a finite-dimensional
space with its linear functionals, and the probability measures on a topological space with the
integrals of the bounded continuous functions.

Let the measures `μ i` be exponentially tight at the inverse speed `ε i → 0`, and let the scaled
logarithmic moments `ε i * log ∫ exp (φ v / ε i) dμ i` converge to a real number `Λ v` for every
`v`. If `Λ` is differentiable along every line of `V`, then the measures satisfy the large deviation
principle with the good rate function `x ↦ sup_v (φ v x - Λ v)`.

The upper bound is the exponential Chebyshev inequality. For the lower bound, an open set contains a
neighbourhood that is given by finitely many of the functions, so the finite-dimensional theorem
applies to the law of these functions. A convex function on a finite-dimensional space that is
differentiable along lines is differentiable. The rate for finitely many functions is at most the
rate for all of them, so no theorem on projective limits is needed.

In contrast to Bryc's lemma (`TauCeti.Probability.IsExponentiallyTight.hasLDP_brycRate`), the test
functions are only a vector space, not all bounded continuous functions on `X`; the
differentiability of `Λ` makes up for it.

## Main results

* `ProbabilityTheory.hasLDP_iSup_ofReal_sub`: the large deviation principle.
* `ProbabilityTheory.isGoodRateFunction_iSup_ofReal_sub`: the rate function is good.
* `ProbabilityTheory.hasLDP_map_iSup_ofReal_sub`: the principle for finitely many test functions.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition, 1998,
  Theorem 2.3.6 and Corollary 4.6.14.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {φ : V →ₗ[ℝ] X → ℝ} {Λ : V → ℝ}

/-! ### Scaled logarithmic moments in `ℝ` and in `[-∞, ∞]` -/

omit [TopologicalSpace X] in
/-- If the exponential moment is finite and the measure is not zero, the logarithm of the moment in
`[-∞, ∞]` is the real one. -/
theorem log_lintegral_ofReal_exp {ν : Measure X} [NeZero ν] {f : X → ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) ν) :
    ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν) =
      (Real.log (∫ x, Real.exp (f x) ∂ν) : EReal) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hf)]

omit [TopologicalSpace X] in
/-- If the scaled logarithmic moments of a measurable function have a real limit in `[-∞, ∞]`, then
eventually the moment is finite and the measure is not zero. -/
theorem eventually_integrable_exp_and_ne_zero_of_tendsto (hpos : ∀ᶠ i in l, 0 < ε i) {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (h : Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l (𝓝 (c : EReal))) :
    ∀ᶠ i in l, Integrable (fun x => Real.exp (f x / ε i)) (μ i) ∧ μ i ≠ 0 := by
  filter_upwards [hpos, h.eventually_ne (EReal.coe_ne_top c), h.eventually_ne (EReal.coe_ne_bot c)]
    with i hi h1 h2
  have hi' : (0 : ℝ) < ε i := hi
  refine ⟨⟨by fun_prop, ?_⟩, fun h0 => h2 ?_⟩
  · refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
      (lt_top_iff_ne_top.2 fun h0 => h1 ?_)
    rw [h0, ENNReal.log_top, EReal.coe_mul_top_of_pos hi']
  · rw [h0, lintegral_zero_measure, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hi']

omit [TopologicalSpace X] in
/-- The scaled logarithmic moments also converge as real numbers. -/
theorem tendsto_mul_log_integral_exp_of_tendsto (hpos : ∀ᶠ i in l, 0 < ε i) {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (h : Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l (𝓝 (c : EReal))) :
    Tendsto (fun i => ε i * Real.log (∫ x, Real.exp (f x / ε i) ∂μ i)) l (𝓝 c) := by
  refine EReal.tendsto_coe.1 (h.congr' ?_)
  filter_upwards [eventually_integrable_exp_and_ne_zero_of_tendsto hpos hf h] with i hi
  have : NeZero (μ i) := ⟨hi.2⟩
  rw [log_lintegral_ofReal_exp hi.1, EReal.coe_mul]

/-! ### The limit is convex -/

omit [TopologicalSpace X] in
/-- The limit of the scaled logarithmic moments is convex on the test functions. -/
theorem convexOn_of_tendsto_log_lintegral_exp [l.NeBot] (hpos : ∀ᶠ i in l, 0 < ε i)
    (hφ : ∀ v, Measurable (φ v)) (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal))) :
    ConvexOn ℝ univ Λ := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  have hlim := fun v => tendsto_mul_log_integral_exp_of_tendsto hpos (hφ v) (hΛ v)
  refine le_of_tendsto_of_tendsto (hlim _) (((hlim v).const_smul a).add ((hlim w).const_smul b)) ?_
  filter_upwards [eventually_integrable_exp_and_ne_zero_of_tendsto hpos (hφ v) (hΛ v),
    eventually_integrable_exp_and_ne_zero_of_tendsto hpos (hφ w) (hΛ w)] with i hv hw
  have : NeZero (μ i) := ⟨hv.2⟩
  have h := (convexOn_log_integral_exp_setOf_integrable (μ := μ i)).2 hv.1 hw.1 ha hb hab
  have e : (a • (fun x => φ v x / ε i) + b • fun x => φ w x / ε i) =
      fun x => φ (a • v + b • w) x / ε i := by
    ext x
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e] at h
  refine (mul_le_mul_of_nonneg_left h (ε i).coe_nonneg).trans_eq ?_
  simp only [smul_eq_mul]
  ring

/-! ### The lower bound -/

omit [TopologicalSpace X] in
/-- **The lower bound for finitely many test functions.** Let `U` be an open set of `ℝ^J` and
`z ∈ U`. If `sup_t (∑ j, t j * z j - Λ (∑ j, t j • u j)) < b`, then eventually the vector of the
functions `φ (u j)` is in `U` with at least the mass `exp (- b / ε i)`. -/
theorem eventually_exp_le_measure_setOf_mem_of_tendsto_log_lintegral_exp {J : Type*} [Fintype J]
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i) (hφ : ∀ v, Measurable (φ v))
    (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal)))
    (hd : ∀ v w, DifferentiableAt ℝ (fun t : ℝ => Λ (v + t • w)) 0) (u : J → V)
    {U : Set (J → ℝ)} (hU : IsOpen U) {z : J → ℝ} (hz : z ∈ U) {b : ℝ}
    (hb : ⨆ t : J → ℝ, ((∑ j, t j * z j - Λ (∑ j, t j • u j) : ℝ) : EReal) < b) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-((ε i : ℝ)⁻¹ * b))) ≤
      μ i {x | (fun j => φ (u j) x) ∈ U} := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- the linear map from the dual of `ℝ^J` to the test functions
  set S : ((J → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] V :=
    ∑ j, (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).toLinearMap.smulRight (u j)
  have hS (t : (J → ℝ) →L[ℝ] ℝ) : S t = ∑ j, t (Pi.single j 1) • u j := by
    simp [S, LinearMap.sum_apply]
  have ht (t : (J → ℝ) →L[ℝ] ℝ) (y : J → ℝ) : t y = ∑ j, t (Pi.single j 1) * y j := by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
    simp [mul_comm]
  set T : X → J → ℝ := fun x j => φ (u j) x
  have hT : Measurable T := .of_eval fun j => hφ (u j)
  have hST (t : (J → ℝ) →L[ℝ] ℝ) (x : X) : t (T x) = φ (S t) x := by
    simp [ht t (T x), hS, map_sum, Finset.sum_apply, T]
  have ha : Tendsto (fun i => (ε i : ℝ)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 hε, hpos⟩)
  have hexp (t : (J → ℝ) →L[ℝ] ℝ) :=
    eventually_integrable_exp_and_ne_zero_of_tendsto hpos (hφ (S t)) (hΛ (S t))
  have hdiff : Differentiable ℝ fun t => Λ (S t) := fun t =>
    ((convexOn_of_tendsto_log_lintegral_exp hpos hφ hΛ).comp_linearMap S)
      |>.differentiableAt_of_forall_line univ_mem fun v => by simpa using hd (S t) (S v)
  have hmap (t : (J → ℝ) →L[ℝ] ℝ) (i : ι) : ∫ y, Real.exp ((ε i : ℝ)⁻¹ * t y) ∂(μ i).map T =
      ∫ x, Real.exp (φ (S t) x / ε i) ∂μ i := by
    rw [integral_map hT.aemeasurable (by fun_prop)]
    simp only [hST, div_eq_inv_mul]
  refine (eventually_exp_le_measure_isOpen_of_differentiable_cgf_dual (μ := fun i => (μ i).map T)
    ha ?_ (fun t => ?_) (fun t => ?_) hdiff hU hz (lt_of_le_of_lt (iSup_le fun t => ?_) hb)).mono
    fun i hi => hi.trans_eq (Measure.map_apply hT hU.measurableSet)
  · exact (hexp 0).mono fun i hi => (Measure.map_ne_zero_iff hT.aemeasurable).2 hi.2
  · refine (hexp t).mono fun i hi => (integrable_map_measure (by fun_prop) hT.aemeasurable).2 ?_
    simpa only [Function.comp_def, hST, div_eq_inv_mul] using hi.1
  · simpa only [cgf, mgf, hmap, inv_inv] using
      tendsto_mul_log_integral_exp_of_tendsto hpos (hφ (S t)) (hΛ (S t))
  · rw [ht, hS]
    exact le_iSup (fun t : J → ℝ => ((∑ j, t j * z j - Λ (∑ j, t j • u j) : ℝ) : EReal))
      fun j => t (Pi.single j 1)

/-- **The lower bound at a point:** if `sup_v (φ v x - Λ v) < b`, then eventually every
neighbourhood of `x` has at least the mass `exp (- b / ε i)`. -/
theorem eventually_exp_le_measure_isOpen_of_tendsto_log_lintegral_exp [OpensMeasurableSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i)
    (hφ : IsInducing fun x v => φ v x)
    (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal)))
    (hd : ∀ v w, DifferentiableAt ℝ (fun t : ℝ => Λ (v + t • w)) 0) {G : Set X} (hG : IsOpen G)
    {x : X} (hx : x ∈ G) {b : ℝ} (hb : ⨆ v, ((φ v x - Λ v : ℝ) : EReal) < b) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-((ε i : ℝ)⁻¹ * b))) ≤ μ i G := by
  obtain ⟨W, hW, rfl⟩ := hφ.isOpen_iff.1 hG
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hW _ hx
  refine (eventually_exp_le_measure_setOf_mem_of_tendsto_log_lintegral_exp (J := I) hε hpos
    (fun v => ((continuous_apply v).comp hφ.continuous).measurable) hΛ hd (fun v => (v : V))
    (isOpen_set_pi finite_univ fun v _ => (hu v v.prop).left) (fun v _ => (hu v v.prop).right)
    (lt_of_le_of_lt (iSup_le fun t => ?_) hb)).mono fun i hi =>
      hi.trans (measure_mono fun y hy => hsub fun v hv => hy ⟨v, hv⟩ (mem_univ _))
  refine le_iSup_of_le (∑ v : I, t v • (v : V)) (le_of_eq ?_)
  simp [map_sum, Finset.sum_apply]

/-! ### The rate function and the principle -/

omit [MeasurableSpace X] in
/-- The supremum of the truncated differences is lower semicontinuous. -/
theorem lowerSemicontinuous_iSup_ofReal_sub (hφ : ∀ v, Continuous (φ v)) (Λ : V → ℝ) :
    LowerSemicontinuous fun x => ⨆ v, ENNReal.ofReal (φ v x - Λ v) :=
  lowerSemicontinuous_iSup fun v =>
    (ENNReal.continuous_ofReal.comp ((hφ v).sub continuous_const)).lowerSemicontinuous

omit [TopologicalSpace X] [MeasurableSpace X] in
/-- If `Λ 0 ≤ 0`, the truncation at `0` does not change the supremum of `φ v x - Λ v`. -/
theorem coe_iSup_ofReal_sub (hΛ0 : Λ 0 ≤ 0) (x : X) :
    ((⨆ v, ENNReal.ofReal (φ v x - Λ v) : ℝ≥0∞) : EReal) =
      ⨆ v, ((φ v x - Λ v : ℝ) : EReal) := by
  have h0 : (0 : EReal) ≤ ⨆ v, ((φ v x - Λ v : ℝ) : EReal) :=
    le_iSup_of_le 0 (by simpa using hΛ0)
  refine le_antisymm ?_ (iSup_le fun v => ?_)
  · rw [← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact iSup_le fun v => EReal.toENNReal_le_toENNReal
      (le_iSup (fun v => ((φ v x - Λ v : ℝ) : EReal)) v)
  · refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (le_iSup (fun v => ENNReal.ofReal (φ v x - Λ v)) v))
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 (le_max_left _ _)

/-- **The weak large deviation principle for a vector space of test functions.** -/
theorem hasWeakLDP_iSup_ofReal_sub [OpensMeasurableSpace X] (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i) (hφ : IsInducing fun x v => φ v x) (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal)))
    (hd : ∀ v w, DifferentiableAt ℝ (fun t : ℝ => Λ (v + t • w)) 0) :
    HasWeakLDP l ε μ fun x => ⨆ v, ENNReal.ofReal (φ v x - Λ v) := by
  have hφc : ∀ v, Continuous (φ v) := fun v => (continuous_apply v).comp hφ.continuous
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨lowerSemicontinuous_iSup_ofReal_sub hφc Λ, by simp, by simp⟩
  refine ⟨lowerSemicontinuous_iSup_ofReal_sub hφc Λ, fun G hG => ?_, fun K hK => ?_⟩
  · simp only [EReal.coe_ennreal_iInf, coe_iSup_ofReal_sub hΛ0]
    rw [EReal.neg_le]
    refine le_iInf₂ fun x hx => le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨b, hb, hbc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    refine (EReal.neg_le.2 (le_liminf_of_le (by isBoundedDefault) ?_)).trans hbc.le
    filter_upwards [hpos, eventually_exp_le_measure_isOpen_of_tendsto_log_lintegral_exp hε hpos hφ
      hΛ hd hG hx hb] with i hi h
    have hi' : (ε i : ℝ) ≠ 0 := (NNReal.coe_pos.2 hi).ne'
    calc -(b : EReal) = ((ε i : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (-((ε i : ℝ)⁻¹ * b)))) := by
          simp only [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
            ← EReal.coe_neg, mul_neg, mul_inv_cancel_left₀ hi']
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.log_le_log_iff.2 h)
          (EReal.coe_nonneg.2 (ε i).coe_nonneg)
  · have h := limsup_coe_mul_log_measure_le_of_isCompact hε hpos (fun v => φ v)
      (fun v => (hφc v).lowerSemicontinuous) (fun v => (Λ v : EReal))
      (fun v => (hΛ v).limsup_eq.le) hK
    simpa only [EReal.coe_ennreal_iInf, coe_iSup_ofReal_sub hΛ0, EReal.coe_sub] using h

/-- **The Gärtner–Ellis theorem for a vector space of test functions.** Let the functions `φ v`
depend linearly on `v` and induce the topology of `X`. If the measures are exponentially tight, the
scaled logarithmic moments of every `φ v` converge to a real number `Λ v`, and `Λ` is
differentiable along lines, then the large deviation principle holds with the rate
`x ↦ sup_v (φ v x - Λ v)`. -/
theorem hasLDP_iSup_ofReal_sub [OpensMeasurableSpace X] (ht : IsExponentiallyTight l ε μ)
    (hε : Tendsto ε l (𝓝 0)) (hφ : IsInducing fun x v => φ v x) (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal)))
    (hd : ∀ v w, DifferentiableAt ℝ (fun t : ℝ => Λ (v + t • w)) 0) :
    HasLDP l ε μ fun x => ⨆ v, ENNReal.ofReal (φ v x - Λ v) :=
  (hasWeakLDP_iSup_ofReal_sub hε ht.eventually_pos hφ hΛ0 hΛ hd).hasLDP ht hε

/-- The rate function of `ProbabilityTheory.hasLDP_iSup_ofReal_sub` is good. -/
theorem isGoodRateFunction_iSup_ofReal_sub [OpensMeasurableSpace X] [l.NeBot]
    (ht : IsExponentiallyTight l ε μ) (hε : Tendsto ε l (𝓝 0))
    (hφ : IsInducing fun x v => φ v x) (hΛ0 : Λ 0 ≤ 0)
    (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal)))
    (hd : ∀ v w, DifferentiableAt ℝ (fun t : ℝ => Λ (v + t • w)) 0) :
    IsGoodRateFunction fun x => ⨆ v, ENNReal.ofReal (φ v x - Λ v) :=
  have : R1Space X := hφ.r1Space
  (hasWeakLDP_iSup_ofReal_sub hε ht.eventually_pos hφ hΛ0 hΛ hd).isGoodRateFunction ht

/-! ### Finitely many test functions -/

/-- **The large deviation principle for finitely many test functions:** if the measures are
exponentially tight, then the laws of the vector of the functions `φ (u j)`, for a finite family
`u`, satisfy the principle in `ℝ^J` with the rate `z ↦ sup_t (∑ j, t j * z j - Λ (∑ j, t j • u j))`.
The functions `φ v` need only be continuous. -/
theorem hasLDP_map_iSup_ofReal_sub [OpensMeasurableSpace X] {J : Type*} [Fintype J]
    (ht : IsExponentiallyTight l ε μ) (hε : Tendsto ε l (𝓝 0)) (hφ : ∀ v, Continuous (φ v))
    (hΛ0 : Λ 0 ≤ 0) (hΛ : ∀ v, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ v x / ε i)) ∂μ i)) l (𝓝 (Λ v : EReal)))
    (hd : ∀ v w, DifferentiableAt ℝ (fun t : ℝ => Λ (v + t • w)) 0) (u : J → V) :
    HasLDP l ε (fun i => (μ i).map fun x j => φ (u j) x) fun z : J → ℝ =>
      ⨆ t : J → ℝ, ENNReal.ofReal (∑ j, t j * z j - Λ (∑ j, t j • u j)) := by
  classical
  let ψ : (J → ℝ) →ₗ[ℝ] (J → ℝ) → ℝ :=
    { toFun t z := ∑ j, t j * z j
      map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_assoc] }
  have hψ : IsInducing fun (z t : J → ℝ) => ψ t z := by
    refine .of_comp (g := fun w : (J → ℝ) → ℝ => fun j => w (Pi.single j 1))
      (continuous_pi fun t => by simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop)
      (by fun_prop) ?_
    convert IsInducing.id (X := J → ℝ) with z
    ext j
    simp [ψ, Pi.single_apply]
  have hT : Continuous fun (x : X) (j : J) => φ (u j) x := continuous_pi fun j => hφ (u j)
  refine hasLDP_iSup_ofReal_sub (φ := ψ) (Λ := fun t => Λ (∑ j, t j • u j))
    (ht.map hT (.of_forall fun _ => hT.measurable.aemeasurable)) hε hψ (by simpa using hΛ0)
    (fun t => ?_) fun s t => ?_
  · refine (hΛ (∑ j, t j • u j)).congr fun i => ?_
    rw [lintegral_map (by simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop) hT.measurable]
    simp [ψ, map_sum, Finset.sum_apply]
  · have h := hd (∑ j, s j • u j) (∑ j, t j • u j)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum] using h

end ProbabilityTheory
