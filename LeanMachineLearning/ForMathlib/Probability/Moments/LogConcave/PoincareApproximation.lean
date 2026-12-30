/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Rademacher
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzCutoff
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DescendingSlope
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Poincare
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration

/-!
# The Brascamp--Lieb bound for locally Lipschitz functions

Cutting off a bounded truncation gives bounded global Lipschitz approximants. Dominated
convergence controls their squared descending slopes, and lower semicontinuity of extended
variance gives the bound for the original function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open scoped DescendingSlope

private theorem locallyLipschitz_of_eventually_nnnorm_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Differentiable ℝ f)
    (hbound : ∀ x : E, ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖₊ ≤ K) :
    LocallyLipschitz f := by
  intro x
  obtain ⟨K, hK⟩ := hbound x
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hK
  refine ⟨K, ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  exact (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le (fun y _ => hf y)
    (fun _ hy => hrK hy)

namespace MeasureTheory

local notation "truncate(" M ", " f ", " x ")" => max (-M) (min M (f x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]
  {C : Set E} {H : E → ℝ} {κ : ℝ}

private theorem eventually_truncate_eq {E : Type*} [TopologicalSpace E] {f : E → ℝ} {x : E}
    (hf : ContinuousAt f x) :
    ∀ᶠ n : ℕ in atTop, (fun y => truncate((n : ℝ), f, y)) =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_ge_atTop (⌈|f x| + 1⌉₊)] with n hn
  have hxn : |f x| + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  filter_upwards [hf.abs.eventually_lt continuousAt_const (lt_add_one _)] with y hy
  exact TauCeti.max_neg_min_eq_self_of_abs_le (hy.le.trans hxn)

private theorem tendsto_integral_slope_sq_of_cutoff_mul
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {G : Measure E} [IsFiniteMeasure G]
    {φ : ℕ → E → ℝ} (hφ : ∀ n, LipschitzWith 1 (φ n)) (hφc : ∀ n, HasCompactSupport (φ n))
    (hφ₁ : ∀ n x, φ n x ∈ Icc 0 1) (hφe : ∀ x, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 x] 1)
    {f g : E → ℝ} (hg : LocallyLipschitz g) {M : ℝ≥0} (hgM : ∀ x, |g x| ≤ M)
    (hslope : ∀ x, slope(g, x) ≤ slope(f, x))
    (hs : Integrable (fun x => slope(f, x) ^ 2) G) :
    Tendsto (fun n : ℕ => ∫ x, slope(fun y => φ n y * g y, x) ^ 2 ∂G) atTop
      (𝓝 (∫ x, slope(g, x) ^ 2 ∂G)) := by
  let F (n : ℕ) (x : E) := φ n x * g x
  have hF (n : ℕ) : ∃ K, LipschitzWith K (F n) :=
    hg.exists_lipschitzWith_smul (hφ n).locallyLipschitz (hφc n)
  have heq (x : E) : ∀ᶠ n : ℕ in atTop, F n =ᶠ[𝓝 x] g :=
    (hφe x).mono fun _ h => h.mono fun y hy => by simp [F, hy]
  have hslopeLim (x : E) : Tendsto (fun n => slope(F n, x) ^ 2) atTop (𝓝 (slope(g, x) ^ 2)) :=
    tendsto_const_nhds.congr' ((heq x).mono fun _ hn => congrArg (fun z : ℝ => z ^ 2)
      hn.limsup_max_sub_div_norm_eq.symm)
  have hSqBound (n : ℕ) (x : E) : ‖slope(F n, x) ^ 2‖ ≤
      2 * slope(f, x) ^ 2 + 2 * M ^ 2 := by
    obtain ⟨K, hK⟩ := hF n
    have hb := hg.limsup_max_sub_div_norm_mul_le_add (hφ n)
      (fun y => (hφ₁ n y).1) (fun y => (hφ₁ n y).2) hgM x
    have hle : slope(F n, x) ≤ slope(f, x) + M := hb.trans (add_le_add (hslope x) le_rfl)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hK.locallyLipschitz.limsup_max_sub_div_norm_nonneg x) hle 2).trans
      (by nlinarith [sq_nonneg (slope(f, x) - M)])
  exact tendsto_integral_of_dominated_convergence (μ := G)
    (fun x => 2 * slope(f, x) ^ 2 + 2 * M ^ 2)
    (fun n => by
      obtain ⟨K, hK⟩ := hF n
      exact (hK.measurable_limsup_max_sub_div_norm.pow_const 2).aestronglyMeasurable)
    ((hs.const_mul 2).add (integrable_const _))
    (fun n => ae_of_all _ (hSqBound n)) (ae_of_all _ hslopeLim)

/-- **Variance bounds pass to the limit.** If square-integrable functions converge almost everywhere
and their variances are at most `b n → b'`, then the limit has extended variance at most `b'`. -/
theorem evariance_le_ofReal_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {X : Ω → ℝ}
    {Y : ι → Ω → ℝ} {b : ι → ℝ} {b' : ℝ} (hY : ∀ n, MemLp (Y n) 2 μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) l (𝓝 (X x))) (hb : ∀ n, Var[Y n; μ] ≤ b n)
    (hb' : Tendsto b l (𝓝 b')) : evariance X μ ≤ ENNReal.ofReal b' := by
  refine (evariance_le_liminf_of_ae_tendsto (fun n => (hY n).aemeasurable) hlim).trans
    ((liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (ENNReal.tendsto_ofReal hb').liminf_eq)
  rw [← (hY n).ofReal_variance_eq]
  exact ENNReal.ofReal_le_ofReal (hb n)

private theorem evariance_le_integral_limsup_sq_of_midpoint_gap_truncate
    (hC : Convex ℝ C) (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hs : Integrable (fun x => slope(f, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x))
    (M : ℝ≥0) :
    evariance (fun x => truncate((M : ℝ), f, x)) ((μ₀.restrict C).tilted fun x => -H x) ≤
      ENNReal.ofReal ((2 * κ)⁻¹ *
        ∫ x, slope(f, x) ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x)) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  let g : E → ℝ := fun x => truncate((M : ℝ), f, x)
  obtain ⟨φ, hφ, hφc, hφ₁, hφe⟩ := exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one E
  let F (n : ℕ) (x : E) := φ n x * g x
  have hg : LocallyLipschitz g := (hf.const_min _).const_max _
  have hgM (x : E) : |g x| ≤ M := abs_max_neg_min_left_le M.coe_nonneg _
  have hFM (n : ℕ) (x : E) : ‖F n x‖ ≤ M := by
    rw [Real.norm_eq_abs, show F n x = φ n x * g x from rfl,
      abs_mul, abs_of_nonneg (hφ₁ n x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ₁ n x).2).trans (hgM x)
  have hFn (n : ℕ) : ∃ K, LipschitzWith K (F n) :=
    hg.exists_lipschitzWith_smul (hφ n).locallyLipschitz (hφc n)
  have hFmeas (n : ℕ) : Measurable (F n) := by
    obtain ⟨K, hK⟩ := hFn n
    exact hK.continuous.measurable
  have heq (x : E) : ∀ᶠ n : ℕ in atTop, F n =ᶠ[𝓝 x] g :=
    (hφe x).mono fun _ h => h.mono fun y hy => by simp [F, hy]
  have hFlim (x : E) : Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' ((heq x).mono fun _ hn => hn.eq_of_nhds.symm)
  have hbound (n : ℕ) : Integrable (fun x => slope(F n, x) ^ 2) G ∧
      Var[F n; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(F n, x) ^ 2 ∂G := by
    obtain ⟨K, hK⟩ := hFn n
    exact variance_le_integral_limsup_sq_of_midpoint_gap hC hmid hκ hK
      (ae_of_all _ (hFM n))
  have hSfin := tendsto_integral_slope_sq_of_cutoff_mul hφ hφc hφ₁ hφe hg hgM
    (hf.limsup_max_sub_div_norm_truncate_le (M : ℝ)) hs
  have hgl : evariance g G ≤ ENNReal.ofReal ((2 * κ)⁻¹ * ∫ x, slope(g, x) ^ 2 ∂G) :=
    evariance_le_ofReal_of_ae_tendsto (fun n => MemLp.of_bound (hFmeas n).aestronglyMeasurable _
      (ae_of_all _ (hFM n))) (ae_of_all _ hFlim) (fun n => (hbound n).2)
      (hSfin.const_mul (2 * κ)⁻¹)
  refine hgl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hs ?_
  exact ae_of_all _ fun x =>
    pow_le_pow_left₀ (hg.limsup_max_sub_div_norm_nonneg x)
      (hf.limsup_max_sub_div_norm_truncate_le _ x) 2

/-- **Brascamp--Lieb Poincaré inequality** for a locally Lipschitz function with square-integrable
descending slope (Talagrand, Vol. I, (3.157)).
If `exp (-H)` is not integrable on `C`, or `C` is a null set, the statement holds trivially, because
Mathlib's tilted measure is then zero. -/
theorem memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hs : Integrable (fun x => slope(f, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    MemLp f 2 ((μ₀.restrict C).tilted fun x => -H x) ∧
      Var[f; (μ₀.restrict C).tilted fun x => -H x] ≤
        (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  rcases eq_or_ne G 0 with h0 | h0
  · simp [h0]
  obtain ⟨hC0, hZ⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero h0
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  let g (n : ℕ) (x : E) := truncate((n : ℝ), f, x)
  have hgm (n : ℕ) : AEMeasurable (g n) G :=
    (measurable_const.max (measurable_const.min hf.continuous.measurable)).aemeasurable
  have hlim (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    exact (eventually_truncate_eq hf.continuous.continuousAt).mono
      fun _ he => he.eq_of_nhds.symm
  let B := (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G
  have hb (n : ℕ) : evariance (g n) G ≤ ENNReal.ofReal B :=
    evariance_le_integral_limsup_sq_of_midpoint_gap_truncate hC hZ hC0 hmid hκ hf hs n
  have h := (evariance_le_liminf_of_ae_tendsto hgm (ae_of_all _ hlim)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)
  have hin : MemLp f 2 G :=
    not_not.mp ((evariance_eq_top_iff hf.continuous.measurable.aestronglyMeasurable).not.mp
      (h.trans_lt ENNReal.ofReal_lt_top).ne)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  exact ⟨hin, by simpa only [variance, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h⟩

private theorem measurable_slope_of_locallyLipschitz
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : E → ℝ} (hf : LocallyLipschitz f) :
    Measurable (fun x => slope(f, x)) := by
  obtain ⟨φ, hφ, hφc, -, hφe⟩ := exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one E
  have hF (n : ℕ) : Measurable fun x => slope(fun y => φ n y * f y, x) := by
    obtain ⟨K, hK⟩ := hf.exists_lipschitzWith_smul (hφ n).locallyLipschitz (hφc n)
    exact hK.measurable_limsup_max_sub_div_norm
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun x => ?_)
  have heq : ∀ᶠ n in atTop, slope(fun y => φ n y * f y, x) = slope(f, x) := by
    filter_upwards [hφe x] with n hn
    have h : (fun y => φ n y * f y) =ᶠ[𝓝 x] f := hn.mono fun y hy => by simp [hy]
    exact h.limsup_max_sub_div_norm_eq
  exact tendsto_nhds_of_eventually_eq heq

/-- **Brascamp--Lieb Poincaré inequality** in terms of the derivative norm for a locally
Lipschitz function with square-integrable derivative (Talagrand, Vol. I, (3.157)).
If `exp (-H)` is not integrable on `C`, or `C` is a null set, the statement holds trivially, because
Mathlib's tilted measure is then zero. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    MemLp f 2 ((μ₀.restrict C).tilted fun x => -H x) ∧
      Var[f; (μ₀.restrict C).tilted fun x => -H x] ≤
        (2 * κ)⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  have hm : Measurable (fun x => slope(f, x) ^ 2) :=
    (measurable_slope_of_locallyLipschitz hf).pow_const 2
  have hD : ∀ᵐ x ∂G, DifferentiableAt ℝ f x := (tilted_absolutelyContinuous _ _).ae_le
    (ae_mono Measure.restrict_le_self (hf.locallyLipschitzOn.ae_differentiableAt_of_mem
      isOpen_univ |>.mono fun x hx => hx (mem_univ x)))
  have hle : ∀ᵐ x ∂G, slope(f, x) ^ 2 ≤ ‖fderiv ℝ f x‖ ^ 2 :=
    hD.mono fun x hx =>
      pow_le_pow_left₀ (hf.limsup_max_sub_div_norm_nonneg x)
        hx.hasFDerivAt.limsup_max_sub_div_norm_le 2
  have hs : Integrable (fun x => slope(f, x) ^ 2) G := hi.mono' hm.aestronglyMeasurable
    (hle.mono fun _ hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx)
  obtain ⟨hfL, hv⟩ := memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap
    hC hmid hκ hf hs
  exact ⟨hfL, hv.trans (mul_le_mul_of_nonneg_left
    (integral_mono_ae hs hi hle) (by positivity))⟩

/-- The derivative-norm bound for an everywhere differentiable function whose derivative is
locally bounded and square integrable. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {f : E → ℝ} (hf : Differentiable ℝ f)
    (hbound : ∀ x : E, ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖₊ ≤ K)
    (hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    MemLp f 2 ((μ₀.restrict C).tilted fun x => -H x) ∧
      Var[f; (μ₀.restrict C).tilted fun x => -H x] ≤
        (2 * κ)⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x) :=
  memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap hC
    hmid hκ (locallyLipschitz_of_eventually_nnnorm_fderiv_le hf hbound) hi

/-- **Brascamp--Lieb Poincaré inequality** for a function Lipschitz on the convex support of a
tilted law. Its values away from the support may be arbitrary. -/
theorem memLp_and_variance_le_integral_limsup_sq_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C)
    {G : Measure E} (hG : G = (μ₀.restrict C).tilted fun x => -H x) :
    MemLp f 2 G ∧ Integrable (fun x => slope(f, x) ^ 2) G ∧
      Var[f; G] ≤ (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂G := by
  subst hG
  set G := (μ₀.restrict C).tilted fun x => -H x
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hac : G ≪ μ₀.restrict C := tilted_absolutelyContinuous _ _
  have hfront : μ₀ (frontier C) = 0 := hC.addHaar_frontier μ₀
  have hI : ∀ᵐ x ∂G, x ∈ interior C := by
    have hnull : ∀ᵐ x ∂μ₀, x ∉ frontier C :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hfront)
    have hF : ∀ᵐ x ∂μ₀.restrict C, x ∉ frontier C := ae_mono Measure.restrict_le_self hnull
    filter_upwards [ae_mem_of_tilted_restrict (H := H) (hC.nullMeasurableSet μ₀), hac.ae_le hF]
      with x hx hxf
    by_contra hxu
    exact hxf ⟨subset_closure hx, hxu⟩
  have heq : f =ᵐ[G] g := hI.mono fun _ hx => hfg (interior_subset hx)
  have hseq : (fun x => slope(f, x) ^ 2) =ᵐ[G] fun x => slope(g, x) ^ 2 := by
    filter_upwards [hI] with x hx
    have hN : ∀ᶠ y in 𝓝 x, y ∈ C := mem_interior_iff_mem_nhds.mp hx
    have hnear : f =ᶠ[𝓝 x] g := hN.mono fun _ hy => hfg hy
    rw [hnear.limsup_max_sub_div_norm_eq]
  have hs : Integrable (fun x => slope(g, x) ^ 2) G :=
    hg.integrable_limsup_max_sub_div_norm_sq
  obtain ⟨hgL, hgv⟩ := memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap
    hC hmid hκ hg.locallyLipschitz hs
  refine ⟨hgL.ae_eq heq.symm, hs.congr hseq.symm, ?_⟩
  rw [variance_congr heq, integral_congr_ae hseq]
  exact hgv

/-- The Brascamp--Lieb Poincaré bound under `2 * κ`-strong convexity. -/
theorem memLp_and_variance_le_integral_limsup_sq_of_strongConvexOn
    (hH : StrongConvexOn C (2 * κ) H)
    (hκ : 0 < κ) {f : E → ℝ} (hf : LocallyLipschitz f)
    (hs : Integrable (fun x => slope(f, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x)) :
    MemLp f 2 ((μ₀.restrict C).tilted fun x => -H x) ∧
      Var[f; (μ₀.restrict C).tilted fun x => -H x] ≤
        (2 * κ)⁻¹ * ∫ x, slope(f, x) ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x) :=
  memLp_and_variance_le_integral_limsup_sq_of_midpoint_gap hH.1
    (fun _ hx _ hy => hH.midpoint_gap_le hx hy) hκ hf hs

end MeasureTheory
