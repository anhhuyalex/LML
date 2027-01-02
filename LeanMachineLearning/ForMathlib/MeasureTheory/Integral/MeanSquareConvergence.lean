/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Real.Sqrt

/-!
# Convergence of a moment to zero gives convergence of the means

Let `D n` be a function on a probability space `Ω n` that may depend on `n`. If a moment
`∫⁻ ‖D n‖ ^ p` with `p ≠ 0` tends to `0`, then so do `∫⁻ ‖D n‖` and `∫ D n`. The proof is Jensen's
inequality `(∫⁻ ‖D‖) ^ p ≤ ∫⁻ ‖D‖ ^ p`.

## Main declarations

* `MeasureTheory.tendsto_lintegral_zero_of_tendsto_lintegral_pow`: for functions with values in
  `[0, ∞]`.
* `MeasureTheory.tendsto_integral_zero_of_tendsto_lintegral_enorm_pow`: for functions with values
  in a normed space.
* `MeasureTheory.tendsto_integral_zero_of_lintegral_ofReal_sq`: the case of real functions and the
  second moment.
* `MeasureTheory.tendsto_lintegral_ofReal_abs_zero_of_tendsto_integral_sq`: the first absolute
  moments of square integrable functions.
* `MeasureTheory.tendsto_integral_of_tendsto_integral_norm_sub`: convergence in mean to a constant
  implies convergence of the means.
* `MeasureTheory.tendsto_integral_norm_of_tendsto_integral_norm_sub`: it also implies convergence of
  the mean norms.
* `MeasureTheory.tendsto_measureReal_le_abs_of_tendsto_integral_sq`: convergence in mean square
  implies convergence in measure.
* `MeasureTheory.tendsto_measure_le_abs_sub_of_tendsto_integral_sq`: the same for a moving
  centre `b i → a`.
* `MeasureTheory.tendsto_integral_sq_sub_of_tendsto_variance`: convergence of the means and
  variances tending to `0` imply convergence in mean square.
* `MeasureTheory.eq_of_tendsto_integral_norm_sub`: limits in mean are unique.
* `MeasureTheory.tendsto_measure_le_dist_of_forall_subseq`: a limit theorem along every subsequence
  where a bounded sequence of parameters converges gives an equivalent at finite index.
* `MeasureTheory.tendsto_integral_abs_sqrt_sub_sqrt`: convergence in mean to a constant passes to
  the square roots.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]

/-- If the `n`-th moments `∫⁻ (f i) ^ n` of nonnegative functions tend to `0` on probability spaces
that may vary with `i`, then the means `∫⁻ f i` tend to `0`. -/
theorem tendsto_lintegral_zero_of_tendsto_lintegral_pow {f : ∀ i, Ω i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (P i)) {n : ℕ} (hn : n ≠ 0)
    (h : Tendsto (fun i => ∫⁻ ω, f i ω ^ n ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, f i ω ∂P i) l (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hroot := (ENNReal.continuous_rpow_const (y := (n : ℝ)⁻¹)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hn')] at hroot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot (fun _ => zero_le)
    fun i => ?_
  rw [Function.comp_apply, ENNReal.le_rpow_inv_iff hn', ENNReal.rpow_natCast]
  exact pow_lintegral_le_lintegral_pow (hf i) hn

/-- If the `n`-th moments `∫⁻ ‖D i‖ ^ n` of functions with values in a normed space tend to `0` on
probability spaces that may vary with `i`, then the means `∫ D i` tend to `0`. -/
theorem tendsto_integral_zero_of_tendsto_lintegral_enorm_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ∀ i, Ω i → E} (hD : ∀ i, AEStronglyMeasurable (D i) (P i)) {n : ℕ}
    (hn : n ≠ 0) (h : Tendsto (fun i => ∫⁻ ω, ‖D i ω‖ₑ ^ n ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_zero_of_tendsto_lintegral_pow (fun i => (hD i).eNorm) hn h)
  refine squeeze_zero_norm (fun i => ?_) h1
  simpa only [Function.comp_apply, ofReal_norm] using norm_integral_le_lintegral_norm (D i)

/-- If the second moments `∫⁻ (D i)²` tend to `0` on probability spaces that may vary with `i`, then
the means `∫ D i` tend to `0`. -/
theorem tendsto_integral_zero_of_lintegral_ofReal_sq {D : ∀ i, Ω i → ℝ}
    (hD : ∀ i, AEMeasurable (D i) (P i))
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (D i ω ^ 2) ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 0) := by
  refine tendsto_integral_zero_of_tendsto_lintegral_enorm_pow
    (fun i => (hD i).aestronglyMeasurable) two_ne_zero ?_
  refine h.congr fun i => lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- If the second moments `∫ (D i)²` of square integrable functions tend to `0` on probability
spaces that may vary with `i`, then `∫⁻ |D i|` tends to `0`. -/
theorem tendsto_lintegral_ofReal_abs_zero_of_tendsto_integral_sq {D : ∀ i, Ω i → ℝ}
    (hD : ∀ i, MemLp (D i) 2 (P i))
    (h : Tendsto (fun i => ∫ ω, D i ω ^ 2 ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |D i ω| ∂P i) l (𝓝 0) := by
  refine tendsto_lintegral_zero_of_tendsto_lintegral_pow
    (fun i => (hD i).aestronglyMeasurable.aemeasurable.norm.ennreal_ofReal) two_ne_zero ?_
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal h).congr fun i => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hD i).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- If `D i` converges in mean to a constant `a`, then the integrals of `D i` converge to `a`. -/
theorem tendsto_integral_of_tendsto_integral_norm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : ∀ i, Ω i → E} {a : E}
    (hD : ∀ᶠ i in l, Integrable (D i) (P i))
    (h : Tendsto (fun i => ∫ ω, ‖D i ω - a‖ ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 a) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hD.mono fun i hi => ?_) h)
  refine le_of_eq_of_le ?_ (norm_integral_le_integral_norm _)
  rw [integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul]

/-- If `D i` converges in mean to a constant `a`, then the mean norms converge to `‖a‖`. -/
theorem tendsto_integral_norm_of_tendsto_integral_norm_sub {E : Type*}
    [NormedAddCommGroup E] {D : ∀ i, Ω i → E} {a : E} (hD : ∀ᶠ i in l, Integrable (D i) (P i))
    (h : Tendsto (fun i => ∫ ω, ‖D i ω - a‖ ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ‖D i ω‖ ∂P i) l (𝓝 ‖a‖) := by
  refine tendsto_integral_of_tendsto_integral_norm_sub (hD.mono fun i hi => hi.norm)
    (squeeze_zero' (.of_forall fun i => integral_nonneg fun _ => norm_nonneg _)
      (hD.mono fun i hi => ?_) h)
  exact integral_mono (hi.norm.sub (integrable_const _)).norm (hi.sub (integrable_const _)).norm
    fun ω => abs_norm_sub_norm_le _ _

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- **Markov's inequality in the limit:** if the means of `|D i|` tend to `0`, then the probability
of `|D i| ≥ ε` tends to `0`. -/
theorem tendsto_measureReal_le_abs_of_tendsto_integral_abs {D : ∀ i, Ω i → ℝ}
    (hD : ∀ᶠ i in l, Integrable (D i) (P i))
    (h : Tendsto (fun i => ∫ ω, |D i ω| ∂P i) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (P i).real {ω | ε ≤ |D i ω|}) l (𝓝 0) := by
  have hlim := h.const_mul ε⁻¹
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun i => measureReal_nonneg) (hD.mono fun i hi => ?_) hlim
  rw [le_inv_mul_iff₀ hε]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hi.abs ε

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- **Convergence in mean square implies convergence in measure**, for measures on spaces that may
vary with `i`. -/
theorem tendsto_measureReal_le_abs_of_tendsto_integral_sq {D : ∀ i, Ω i → ℝ}
    (hD : ∀ᶠ i in l, MemLp (D i) 2 (P i))
    (h : Tendsto (fun i => ∫ ω, D i ω ^ 2 ∂P i) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (P i).real {ω | ε ≤ |D i ω|}) l (𝓝 0) := by
  have h1 := tendsto_measureReal_le_abs_of_tendsto_integral_abs (D := fun i ω => D i ω ^ 2)
    (hD.mono fun i hi => hi.integrable_sq) (by simpa only [abs_sq] using h) (sq_pos_of_pos hε)
  simpa only [abs_sq, ← sq_abs (D _ _), sq_le_sq₀ hε.le (abs_nonneg _)] using h1

/-- If `X i` is close in mean square to a number `b i`, and `b i → a`, then `X i → a` in
probability, for probability spaces that may vary with `i`. -/
theorem tendsto_measure_le_abs_sub_of_tendsto_integral_sq {X : ∀ i, Ω i → ℝ} {b : ι → ℝ} {a : ℝ}
    (hX : ∀ i, MemLp (X i) 2 (P i)) (h : Tendsto (fun i => ∫ ω, (X i ω - b i) ^ 2 ∂P i) l (𝓝 0))
    (hb : Tendsto b l (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => P i {ω | ε ≤ |X i ω - a|}) l (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal (tendsto_measureReal_le_abs_of_tendsto_integral_sq
    (D := fun i ω => X i ω - b i) (.of_forall fun i => (hX i).sub (memLp_const _)) h (half_pos hε))
  rw [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.1 hb (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq] at hi
  rw [ofReal_measureReal]
  refine measure_mono fun ω (hω : ε ≤ |X i ω - a|) => ?_
  have h := hω.trans (abs_sub_le _ (b i) a)
  change ε / 2 ≤ |X i ω - b i|
  linarith

/-- If the second moments of square integrable functions tend to `0`, then so do the means of the
absolute values. -/
theorem tendsto_integral_abs_of_tendsto_integral_sq {D : ∀ i, Ω i → ℝ}
    (hD : ∀ᶠ i in l, MemLp (D i) 2 (P i))
    (h : Tendsto (fun i => ∫ ω, D i ω ^ 2 ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, |D i ω| ∂P i) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun i => integral_nonneg fun ω => abs_nonneg _)
    (hD.mono fun i hi => ?_) (by simpa using h.sqrt)
  exact Real.le_sqrt_of_sq_le (sq_integral_abs_le_integral_sq hi.integrable_sq)

/-- **Convergence of the means and of the variances.** If `D i` are square integrable on probability
spaces that may vary with `i`, their means tend to `c` and their variances to `0`, then
`𝔼 (D i - c) ^ 2 → 0`. -/
theorem tendsto_integral_sq_sub_of_tendsto_variance {D : ∀ i, Ω i → ℝ} {c : ℝ}
    (hD : ∀ᶠ i in l, MemLp (D i) 2 (P i)) (hm : Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 c))
    (hv : Tendsto (fun i => ProbabilityTheory.variance (D i) (P i)) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, (D i ω - c) ^ 2 ∂P i) l (𝓝 0) := by
  have h := hv.add ((hm.sub_const c).pow 2)
  simp only [sub_self, zero_pow two_ne_zero, add_zero] at h
  refine h.congr' (hD.mono fun i hi => ?_)
  beta_reduce
  rw [ProbabilityTheory.integral_sub_sq_eq_variance_add hi c]

/-- **Convergence of rescaled variables from a bound of the variance.** Let the variances of `D i`
be at most `v i`, let `r i ^ 2 * v i → 0`, and let the means of `r i * D i` tend to `c`. Then
`𝔼 (r i * D i - c) ^ 2 → 0`. For sums of `n` independent terms take `r = 1 / n` and `v = O(n)`. -/
theorem tendsto_integral_sq_mul_sub_of_variance_le {D : ∀ i, Ω i → ℝ} {r v : ι → ℝ} {c : ℝ}
    (hD : ∀ᶠ i in l, MemLp (D i) 2 (P i) ∧ ProbabilityTheory.variance (D i) (P i) ≤ v i)
    (hm : Tendsto (fun i => r i * ∫ ω, D i ω ∂P i) l (𝓝 c))
    (hv : Tendsto (fun i => r i ^ 2 * v i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, (r i * D i ω - c) ^ 2 ∂P i) l (𝓝 0) := by
  refine tendsto_integral_sq_sub_of_tendsto_variance (hD.mono fun i h => h.1.const_mul (r i))
    (by simpa only [integral_const_mul] using hm) (squeeze_zero' (.of_forall fun i =>
      ProbabilityTheory.variance_nonneg _ _) (hD.mono fun i h => ?_) hv)
  rw [ProbabilityTheory.variance_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

/-- **Limits in mean are unique,** also if the probability spaces vary: if the mean distances of
`X i` to `p` and to `q` tend to `0`, then `p = q`. -/
theorem eq_of_tendsto_integral_norm_sub {E : Type*} [NormedAddCommGroup E] [l.NeBot]
    {X : ∀ i, Ω i → E} (hX : ∀ᶠ i in l, Integrable (X i) (P i)) {p q : E}
    (hp : Tendsto (fun i => ∫ ω, ‖X i ω - p‖ ∂P i) l (𝓝 0))
    (hq : Tendsto (fun i => ∫ ω, ‖X i ω - q‖ ∂P i) l (𝓝 0)) : p = q := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto (add_zero (0 : ℝ) ▸ hp.add hq)
    (hX.mono fun i hX => ?_)))
  have h := integral_mono (μ := P i) (integrable_const ‖p - q‖)
    ((hX.sub (integrable_const p)).norm.add (hX.sub (integrable_const q)).norm) fun ω => by
      simpa [norm_sub_rev p] using norm_sub_le_norm_sub_add_norm_sub p (X i ω) q
  rwa [integral_const, probReal_univ, one_smul, integral_add' (hX.sub (integrable_const p)).norm
    (hX.sub (integrable_const q)).norm] at h

/-- **Convergence in mean and the square root.** If `D i` tends to the constant `a` in mean, on
probability spaces that may vary with `i`, then `√(D i)` tends to `√a` in mean, because
`(√t - √a)² ≤ |t - a|`. -/
theorem tendsto_integral_abs_sqrt_sub_sqrt {D : ∀ i, Ω i → ℝ} {a : ℝ}
    (hD : ∀ᶠ i in l, Integrable (D i) (P i))
    (h : Tendsto (fun i => ∫ ω, |D i ω - a| ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, |√(D i ω) - √a| ∂P i) l (𝓝 0) := by
  have key (t : ℝ) : (√t - √a) ^ 2 ≤ |t - a| := by
    rw [← sq_abs, ← Real.sq_sqrt (abs_nonneg (t - a))]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sqrt_sub_sqrt_le t a) 2
  have hm (i : ι) (hi : Integrable (D i) (P i)) :
      AEStronglyMeasurable (fun ω => √(D i ω) - √a) (P i) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1).sub aestronglyMeasurable_const
  have hs (i : ι) (hi : Integrable (D i) (P i)) :
      Integrable (fun ω => (√(D i ω) - √a) ^ 2) (P i) :=
    (hi.sub (integrable_const a)).abs.mono' ((hm i hi).pow 2) (.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_sq, Pi.sub_apply] using key (D i ω))
  refine tendsto_integral_abs_of_tendsto_integral_sq
    (hD.mono fun i hi => (memLp_two_iff_integrable_sq (hm i hi)).2 (hs i hi))
    (squeeze_zero' (.of_forall fun i => integral_nonneg fun ω => sq_nonneg _)
      (hD.mono fun i hi => integral_mono (hs i hi) (hi.sub (integrable_const a)).abs
        fun ω => key (D i ω)) h)

end MeasureTheory

namespace MeasureTheory

/-- **A deterministic equivalent from limit theorems.** Let `c k` be a bounded sequence of
parameters. Suppose that along every subsequence on which `c` tends to some `a`, the variables
`X k` tend to `g a` in probability, with `g` continuous. Then `dist (X k) (g (c k)) → 0` in
probability, so `c` need not converge. -/
theorem tendsto_measure_le_dist_of_forall_subseq {E F : Type*} [PseudoMetricSpace E]
    [ProperSpace E] [PseudoMetricSpace F] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → F} {c : ℕ → E} {g : E → F} (hg : Continuous g)
    (hc : Bornology.IsBounded (Set.range c))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ a, Tendsto (c ∘ φ) atTop (𝓝 a) → ∀ ε > (0 : ℝ),
      Tendsto (fun k => P (φ k) {ω | ε ≤ dist (X (φ k) ω) (g a)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => P k {ω | ε ≤ dist (X k ω) (g (c k))}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨a, -, ψ, hψ, ha⟩ :=
    tendsto_subseq_of_bounded hc (x := fun k => c (ns (ms k))) fun k => Set.mem_range_self _
  refine ⟨ms ∘ ψ, ?_⟩
  have hφ : StrictMono fun k => ns (ms (ψ k)) := hmono.comp hψ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h _ hφ a ha (ε / 2) (half_pos hε)) (Eventually.of_forall fun _ => zero_le) ?_
  have hga : Tendsto (fun k => g (c (ns (ms (ψ k))))) atTop (𝓝 (g a)) := (hg.tendsto a).comp ha
  filter_upwards [Metric.tendsto_nhds.1 hga (ε / 2) (half_pos hε)] with k hk
  refine measure_mono fun ω (hω : ε ≤ _) => ?_
  change ε / 2 ≤ dist _ (g a)
  have h3 := dist_triangle (X (ns (ms (ψ k))) ω) (g a) (g (c (ns (ms (ψ k)))))
  rw [dist_comm (g a)] at h3
  change ε ≤ dist (X (ns (ms (ψ k))) ω) (g (c (ns (ms (ψ k))))) at hω
  linarith

end MeasureTheory
