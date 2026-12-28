/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv

/-!
# Fluctuations of the derivative of a random convex function, averaged over the parameter

Let `t ↦ g t ω` be a random convex function on `(0, ∞)` whose values have variance at most `V` on
`[s - δ, 2 s + δ]`, and let `G t = E g t`. Without any bound on a second derivative, the variance
of the derivative is small **on average over `t ∈ [s, 2 s]`**:
`∫_s^{2s} E (g' t - G' t)² ≤ 4 δ (G' (2 s + δ) - G' (s - δ))² + 18 V s / δ²`.
This is the convexity step of the proofs of overlap concentration under a random perturbation.
For a pointwise statement under a second-derivative bound see
`ProbabilityTheory.DerivativeFluctuationData` (Talagrand, Lemma 4.5.2).

## Main results

* `ProbabilityTheory.integrable_deriv_of_convexOn`: the derivative of a random convex function
  with integrable values is integrable.
* `ProbabilityTheory.hasDerivAt_integral_of_convexOn`: the derivative of the mean of a random
  convex function is the mean of the derivative, on any open set.
* `ProbabilityTheory.intervalIntegral_integral_le_integral_sub`: the mean of a lower bound of the
  second derivative is controlled by the increment of the mean derivative.
* `ProbabilityTheory.intervalIntegral_integral_sq_deriv_sub_le`.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g g' : ℝ → Ω → ℝ}

/-- **The derivative of a random convex function is integrable** if its values are: at a point `t`
of an open set it lies between the slopes of the function over `[t - ε, t]` and `[t, t + ε]`. -/
theorem integrable_deriv_of_convexOn {s : Set ℝ} (hs : IsOpen s)
    (hconv : ∀ᵐ ω ∂μ, ConvexOn ℝ s fun t => g t ω)
    (hderiv : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (fun r => g r ω) (g' t ω) t)
    (hg : ∀ t ∈ s, Integrable (g t) μ) {t : ℝ} (ht : t ∈ s) : Integrable (g' t) μ := by
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds ht)
  rw [Real.closedBall_eq_Icc] at hεs
  have h1 : t - ε ∈ s := hεs ⟨le_rfl, by linarith⟩
  have h2 : t + ε ∈ s := hεs ⟨by linarith, le_rfl⟩
  have hsl {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
      Integrable (fun ω => slope (fun r => g r ω) a b) μ := by
    simp only [slope_def_field]
    exact ((hg b hb).sub (hg a ha)).div_const (b - a)
  refine ((hsl h1 ht).abs.add (hsl ht h2).abs).mono'
    (aestronglyMeasurable_of_hasDerivAt_param_of_eventually (G := fun ω r => g r ω)
      (hderiv.mono fun ω h => h t ht) ?_) ?_
  · filter_upwards [hs.mem_nhds ht] with r hr using (hg r hr).aestronglyMeasurable
  · filter_upwards [hconv, hderiv] with ω hc hd
    exact (abs_le_max_abs_abs (hc.slope_le_of_hasDerivAt h1 ht (by linarith) (hd t ht))
      (hc.le_slope_of_hasDerivAt ht h2 (by linarith) (hd t ht))).trans
        (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **Differentiating the mean of a random convex function**: if `g t` is integrable for every `t`
in an open set, then `t ↦ E (g t)` has derivative `E (g' t)` there. Convexity supplies the
domination: the derivative is monotone. -/
theorem hasDerivAt_integral_of_convexOn {s : Set ℝ} (hs : IsOpen s)
    (hconv : ∀ᵐ ω ∂μ, ConvexOn ℝ s fun t => g t ω)
    (hderiv : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (fun r => g r ω) (g' t ω) t)
    (hg : ∀ t ∈ s, Integrable (g t) μ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r => ∫ ω, g r ω ∂μ) (∫ ω, g' t ω ∂μ) t := by
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds ht)
  rw [Real.closedBall_eq_Icc] at hεs
  have h1 : t - ε ∈ s := hεs ⟨le_rfl, by linarith⟩
  have h2 : t + ε ∈ s := hεs ⟨by linarith, le_rfl⟩
  have hg' {r : ℝ} (hr : r ∈ s) := (integrable_deriv_of_convexOn hs hconv hderiv hg hr).abs
  refine hasDerivAt_integral_of_dominated_loc_of_hasDerivAt (μ := μ)
    (F := g) (F' := g') (s := Ioo (t - ε) (t + ε))
    (bound := fun ω => |g' (t - ε) ω| + |g' (t + ε) ω|)
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ (hg t ht) ?_ ((hg' h1).add (hg' h2)) ?_
  · filter_upwards [hs.mem_nhds ht] with r hr using (hg r hr).aestronglyMeasurable
  · filter_upwards [hconv, hderiv] with ω hc hd r hr
    have hmono : MonotoneOn (fun r => g' r ω) s :=
      (hc.monotoneOn_deriv fun r hr => (hd r hr).differentiableAt).congr fun r hr => (hd r hr).deriv
    have hr' := hεs (Ioo_subset_Icc_self hr)
    exact (abs_le_max_abs_abs (hmono h1 hr' hr.1.le) (hmono hr' h2 hr.2.le)).trans
      (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  · filter_upwards [hderiv] with ω hd r hr using hd r (hεs (Ioo_subset_Icc_self hr))

/-- The increments of length `2 δ` of a monotone function integrate to at most `2 δ` times its
total increment. -/
theorem _root_.MonotoneOn.intervalIntegral_sub_sub_le {f : ℝ → ℝ} {a b δ : ℝ}
    (hf : MonotoneOn f (Icc (a - δ) (b + δ))) (hab : a ≤ b) (hδ : 0 ≤ δ) :
    ∫ t in a..b, (f (t + δ) - f (t - δ)) ≤ 2 * δ * (f (b + δ) - f (a - δ)) := by
  have hi {c d : ℝ} (hc : c ∈ Icc (a - δ) (b + δ)) (hd : d ∈ Icc (a - δ) (b + δ)) :
      IntervalIntegrable f volume c d :=
    (hf.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  have m {c : ℝ} (h1 : a - δ ≤ c) (h2 : c ≤ b + δ) : c ∈ Icc (a - δ) (b + δ) := ⟨h1, h2⟩
  have hp : IntervalIntegrable (fun t => f (t + δ)) volume a b := by
    simpa using (hi (c := a + δ) (d := b + δ) (m (by linarith) (by linarith))
      (m (by linarith) le_rfl)).comp_add_right δ
  have hq : IntervalIntegrable (fun t => f (t - δ)) volume a b := by
    simpa using (hi (c := a - δ) (d := b - δ) (m le_rfl (by linarith))
      (m (by linarith) (by linarith))).comp_sub_right δ
  have hup : ∫ t in (b - δ)..(b + δ), f t ≤ ∫ _ in (b - δ)..(b + δ), f (b + δ) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hi (m (by linarith) (by linarith)) (m (by linarith) le_rfl)) intervalIntegrable_const
      fun t ht => hf (m (by linarith [ht.1]) ht.2) (m (by linarith) le_rfl) ht.2
  have hlo : ∫ _ in (a - δ)..(a + δ), f (a - δ) ≤ ∫ t in (a - δ)..(a + δ), f t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hi (m le_rfl (by linarith)) (m (by linarith) (by linarith)))
      fun t ht => hf (m le_rfl (by linarith)) (m ht.1 (by linarith [ht.2])) ht.1
  rw [intervalIntegral.integral_sub hp hq, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm
      (hi (m (by linarith) (by linarith)) (m (by linarith) le_rfl))
      (hi (m le_rfl (by linarith)) (m (by linarith) (by linarith)))
      (hi (m (by linarith) (by linarith)) (m le_rfl (by linarith)))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hup hlo
  rw [intervalIntegral.integral_symm (a - δ) (a + δ),
    intervalIntegral.integral_symm (b - δ) (b + δ)]
  have e1 : (b + δ - (b - δ)) * f (b + δ) = 2 * δ * f (b + δ) := by ring
  have e2 : (a + δ - (a - δ)) * f (a - δ) = 2 * δ * f (a - δ) := by ring
  linarith only [hup, hlo, e1, e2]

/-- `Var (X - Y) ≤ 2 Var X + 2 Var Y`. -/
theorem variance_fun_sub_le_two_mul [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) :
    Var[fun ω => X ω - Y ω; μ] ≤ 2 * Var[X; μ] + 2 * Var[Y; μ] := by
  have h1 := variance_fun_sub hX hY
  have h2 := variance_fun_add hX hY
  have h3 := variance_nonneg (fun ω => X ω + Y ω) μ
  linarith only [h1, h2, h3]

/-- A bounded measurable function is interval integrable. -/
theorem _root_.intervalIntegrable_of_measurable_of_abs_le {f : ℝ → ℝ} (hf : Measurable f)
    {a b M : ℝ} (hab : a ≤ b) (hb : ∀ t ∈ Ioc a b, |f t| ≤ M) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun' hf.aestronglyMeasurable ?_
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact hb t ht

/-- **The integral of a lower bound of the second derivative.** If `T t ω ≥ 0` is a lower bound of
the derivative of `t ↦ g' t ω` on `[a, b]`, dominated by an integrable function of `ω`, then the
integral over `t ∈ [a, b]` of the mean of `T t` is at most the increment of the mean of `g'`. -/
theorem intervalIntegral_integral_le_integral_sub {T : ℝ → Ω → ℝ} {D : Ω → ℝ} [SFinite μ]
    {a b : ℝ} (hab : a ≤ b) (hT : Measurable (Function.uncurry T))
    (h0 : ∀ t ∈ Icc a b, ∀ ω, 0 ≤ T t ω) (hD : ∀ t ∈ Icc a b, ∀ ω, T t ω ≤ D ω)
    (hDi : Integrable D μ) (ha : Integrable (g' a) μ) (hb : Integrable (g' b) μ)
    (hderiv : ∀ ω, ∀ t ∈ Icc a b, ∃ c, HasDerivAt (fun r => g' r ω) c t ∧ T t ω ≤ c) :
    ∫ t in a..b, ∫ ω, T t ω ∂μ ≤ (∫ ω, g' b ω ∂μ) - ∫ ω, g' a ω ∂μ := by
  have hint : Integrable (Function.uncurry T) ((volume.restrict (Ioc a b)).prod μ) := by
    refine (hDi.comp_snd _).mono' hT.aestronglyMeasurable ?_
    have h : ∀ᵐ q ∂(volume.restrict (Ioc a b)).prod μ, q.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h] with q hq
    rw [Function.uncurry_def, Real.norm_eq_abs, abs_of_nonneg (h0 _ (Ioc_subset_Icc_self hq) _)]
    exact hD _ (Ioc_subset_Icc_self hq) _
  rw [intervalIntegral.integral_of_le hab, integral_integral_swap hint, ← integral_sub hb ha]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => setIntegral_nonneg measurableSet_Ioc
    fun t ht => h0 t (Ioc_subset_Icc_self ht) ω) (hb.sub ha) ?_
  filter_upwards [hint.prod_left_ae] with ω hω
  choose! c h1 h2 using hderiv ω
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun t => g' t ω) (g' := c)
    hab (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    ((integrableOn_Icc_iff_integrableOn_Ioc).2 hω) fun t ht => h2 t (Ioo_subset_Icc_self ht)

variable [IsProbabilityMeasure μ]

/-- If `|x| ≤ Δ + (|a| + |b| + |c|) / δ` then `x² ≤ 2 Δ² + 6 (a² + b² + c²) / δ²`. -/
private theorem sq_le_of_abs_le_add_div {x Δ a b c δ : ℝ} (hδ : 0 < δ)
    (h : |x| ≤ Δ + (|a| + |b| + |c|) / δ) :
    x ^ 2 ≤ 2 * Δ ^ 2 + 6 / δ ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  refine h'.trans ?_
  have e : (|a| + |b| + |c|) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [← sq_abs a, ← sq_abs b, ← sq_abs c]
    nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|b| - |c|), sq_nonneg (|a| - |c|)]
  have e2 : ((|a| + |b| + |c|) / δ) ^ 2 ≤ 3 / δ ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [div_pow, div_mul_eq_mul_div]
    gcongr
  refine (add_sq_le (a := Δ) (b := (|a| + |b| + |c|) / δ)).trans ?_
  have e3 : (6 : ℝ) / δ ^ 2 = 2 * (3 / δ ^ 2) := by ring
  rw [e3]
  linarith only [e2]

/-- **The variance of the derivative at one point** is controlled by the increment of the mean
derivative and by the variances of the values at three points. -/
theorem integral_sq_deriv_sub_le
    (hconv : ∀ ω, ConvexOn ℝ (Ioi 0) fun t => g t ω)
    (hderiv : ∀ ω, ∀ t, 0 < t → HasDerivAt (fun r => g r ω) (g' t ω) t)
    (hg : ∀ t, 0 < t → MemLp (g t) 2 μ)
    {t δ V : ℝ} (hδ : 0 < δ) (ht : δ < t) (hV : ∀ r ∈ Icc (t - δ) (t + δ), Var[g r; μ] ≤ V) :
    ∫ ω, (g' t ω - ∫ ω', g' t ω' ∂μ) ^ 2 ∂μ ≤
      2 * ((∫ ω, g' (t + δ) ω ∂μ) - ∫ ω, g' (t - δ) ω ∂μ) ^ 2 + 18 * V / δ ^ 2 := by
  have h0 : (0 : ℝ) < t := hδ.trans ht
  have hm : (0 : ℝ) < t - δ := sub_pos.2 ht
  have hp : (0 : ℝ) < t + δ := by positivity
  have hi (r : ℝ) (hr : 0 < r) : Integrable (g r) μ := (hg r hr).integrable one_le_two
  have hG {r : ℝ} (hr : 0 < r) := hasDerivAt_integral_of_convexOn (μ := μ) isOpen_Ioi
    (.of_forall hconv) (.of_forall hderiv) hi (mem_Ioi.2 hr)
  have hGconv : ConvexOn ℝ (Ioi 0) fun r => ∫ ω, g r ω ∂μ := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hz : a • x + b • y ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← integral_const_mul,
      ← integral_const_mul,
      ← integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b)]
    exact integral_mono (hi _ hz) (((hi x hx).const_mul a).add ((hi y hy).const_mul b))
      fun ω => (hconv ω).2 hx hy ha hb hab
  set D : ℝ → Ω → ℝ := fun r ω => g r ω - ∫ ω', g r ω' ∂μ with hD
  have hD2 (r : ℝ) (hr : 0 < r) : Integrable (fun ω => D r ω ^ 2) μ :=
    ((hg r hr).sub (memLp_const _)).integrable_sq
  have hDV (r : ℝ) (hr : r ∈ Icc (t - δ) (t + δ)) : ∫ ω, D r ω ^ 2 ∂μ ≤ V := by
    have h := hV r hr
    rwa [variance_eq_integral (hg r (hm.trans_le hr.1)).aestronglyMeasurable.aemeasurable] at h
  set Δ := (∫ ω, g' (t + δ) ω ∂μ) - ∫ ω, g' (t - δ) ω ∂μ with hΔ
  have hpt (ω : Ω) : (g' t ω - ∫ ω', g' t ω' ∂μ) ^ 2 ≤
      2 * Δ ^ 2 + 6 / δ ^ 2 * (D (t + δ) ω ^ 2 + D (t - δ) ω ^ 2 + D t ω ^ 2) := by
    have h := (hconv ω).abs_deriv_sub_deriv_le hGconv hδ (mem_Ioi.2 hm) (mem_Ioi.2 hp)
      (hderiv ω t h0) (hG h0) (hG hm) (hG hp)
    exact sq_le_of_abs_le_add_div hδ h
  have hint : Integrable (fun ω => 2 * Δ ^ 2 +
      6 / δ ^ 2 * (D (t + δ) ω ^ 2 + D (t - δ) ω ^ 2 + D t ω ^ 2)) μ :=
    (integrable_const _).add ((((hD2 _ hp).add (hD2 _ hm)).add (hD2 _ h0)).const_mul _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint
    (ae_of_all _ hpt)).trans ?_
  have hsum : Integrable (fun ω => D (t + δ) ω ^ 2 + D (t - δ) ω ^ 2 + D t ω ^ 2) μ :=
    ((hD2 _ hp).add (hD2 _ hm)).add (hD2 _ h0)
  rw [integral_add (integrable_const (2 * Δ ^ 2)) (hsum.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_add (f := fun ω => D (t + δ) ω ^ 2 + D (t - δ) ω ^ 2)
      ((hD2 _ hp).add (hD2 _ hm)) (hD2 _ h0),
    integral_add (hD2 _ hp) (hD2 _ hm)]
  have h1 := hDV (t + δ) ⟨by linarith, le_rfl⟩
  have h2 := hDV (t - δ) ⟨le_rfl, by linarith⟩
  have h3 := hDV t ⟨by linarith, by linarith⟩
  have e : 18 * V / δ ^ 2 = 6 / δ ^ 2 * (V + V + V) := by ring
  rw [e]
  gcongr

/-- **Fluctuations of the derivative of a random convex function, averaged over the
parameter.** -/
theorem intervalIntegral_integral_sq_deriv_sub_le
    (hconv : ∀ ω, ConvexOn ℝ (Ioi 0) fun t => g t ω)
    (hderiv : ∀ ω, ∀ t, 0 < t → HasDerivAt (fun r => g r ω) (g' t ω) t)
    (hg : ∀ t, 0 < t → MemLp (g t) 2 μ)
    {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ < s)
    (hV : ∀ r ∈ Icc (s - δ) (2 * s + δ), Var[g r; μ] ≤ V) :
    ∫ t in s..2 * s, ∫ ω, (g' t ω - ∫ ω', g' t ω' ∂μ) ^ 2 ∂μ ≤
      4 * δ * ((∫ ω, g' (2 * s + δ) ω ∂μ) - ∫ ω, g' (s - δ) ω ∂μ) ^ 2 + 18 * V * s / δ ^ 2 := by
  have hs : 0 < s := by linarith
  have hg' {t : ℝ} (ht : 0 < t) : Integrable (g' t) μ :=
    integrable_deriv_of_convexOn isOpen_Ioi (.of_forall hconv) (.of_forall hderiv)
      (fun r hr => (hg r hr).integrable one_le_two) ht
  set G' : ℝ → ℝ := fun t => ∫ ω, g' t ω ∂μ with hG'
  have hV0 : 0 ≤ V := (variance_nonneg _ _).trans (hV s ⟨by linarith, by linarith⟩)
  have hsub : Icc (s - δ) (2 * s + δ) ⊆ Ioi (0 : ℝ) := fun _ hr => (sub_pos.2 hδs).trans_le hr.1
  have hmono : MonotoneOn G' (Icc (s - δ) (2 * s + δ)) := fun x hx y hy hxy =>
    integral_mono (hg' (hsub hx)) (hg' (hsub hy)) fun ω =>
      ((hconv ω).monotoneOn_deriv fun r hr => (hderiv ω r hr).differentiableAt).congr
        (fun r hr => (hderiv ω r hr).deriv) (hsub hx) (hsub hy) hxy
  set M := G' (2 * s + δ) - G' (s - δ) with hM
  have hl : s - δ ∈ Icc (s - δ) (2 * s + δ) := ⟨le_rfl, by linarith⟩
  have hr : 2 * s + δ ∈ Icc (s - δ) (2 * s + δ) := ⟨by linarith, le_rfl⟩
  have hM0 : 0 ≤ M := sub_nonneg.2 (hmono hl hr (by linarith))
  by_cases hint : IntervalIntegrable (fun t => ∫ ω, (g' t ω - G' t) ^ 2 ∂μ) volume s (2 * s)
  swap
  · rw [intervalIntegral.integral_undef hint]
    positivity
  have hΔm : IntervalIntegrable (fun t => G' (t + δ) - G' (t - δ)) volume s (2 * s) := by
    refine .sub ?_ ?_
    · have h : IntervalIntegrable G' volume (s + δ) (2 * s + δ) :=
        (hmono.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr)).intervalIntegrable
      simpa using h.comp_add_right δ
    · have h : IntervalIntegrable G' volume (s - δ) (2 * s - δ) :=
        (hmono.mono (uIcc_subset_Icc hl ⟨by linarith, by linarith⟩)).intervalIntegrable
      simpa using h.comp_sub_right δ
  have hbound (t : ℝ) (ht : t ∈ Icc s (2 * s)) : ∫ ω, (g' t ω - G' t) ^ 2 ∂μ ≤
      2 * M * (G' (t + δ) - G' (t - δ)) + 18 * V / δ ^ 2 := by
    have h1 : t - δ ∈ Icc (s - δ) (2 * s + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : t + δ ∈ Icc (s - δ) (2 * s + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (integral_sq_deriv_sub_le hconv hderiv hg hδ (by linarith [ht.1])
      fun r hr => hV r ⟨h1.1.trans hr.1, hr.2.trans h2.2⟩).trans ?_
    have h3 : 0 ≤ G' (t + δ) - G' (t - δ) := sub_nonneg.2 (hmono h1 h2 (by linarith))
    have h4 : G' (t + δ) - G' (t - δ) ≤ M := sub_le_sub (hmono h2 hr h2.2) (hmono hl h1 h1.1)
    have h5 : (G' (t + δ) - G' (t - δ)) ^ 2 ≤ M * (G' (t + δ) - G' (t - δ)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h4 h3
    change 2 * (G' (t + δ) - G' (t - δ)) ^ 2 + _ ≤ _
    linarith only [h5]
  refine (intervalIntegral.integral_mono_on (by linarith) hint
    ((hΔm.const_mul _).add intervalIntegrable_const) hbound).trans ?_
  rw [intervalIntegral.integral_add (hΔm.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hinc := MonotoneOn.intervalIntegral_sub_sub_le (f := G') (a := s) (b := 2 * s) (δ := δ)
    hmono (by linarith) hδ.le
  have h := mul_le_mul_of_nonneg_left hinc (show 0 ≤ 2 * M by positivity)
  have e1 : 2 * M * (2 * δ * M) = 4 * δ * M ^ 2 := by ring
  have e2 : (2 * s - s) * (18 * V / δ ^ 2) = 18 * V * s / δ ^ 2 := by ring
  rw [← hM] at h
  linarith only [h, e1, e2]

end ProbabilityTheory
