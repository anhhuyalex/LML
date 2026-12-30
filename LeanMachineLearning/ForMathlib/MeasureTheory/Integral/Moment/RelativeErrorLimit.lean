/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation

/-!
# Limits in mean from approximations with a small relative error

Let `Y i` and `X j i` be functions on probability spaces `Ω i` that may depend on `i`. Suppose that
for each index `j` the functions `X j i` converge in mean to a constant `p j` along `i`, and that
the mean distance of `Y i` and `X j i` is at most `δ j (𝔼 ‖X j i‖ + K)` with `δ j → 0`. Then the
numbers `p j` have a limit `q`, and `Y i` converges in mean to `q`.

The error is relative: no bound for `X j i` that is uniform in `j` is assumed, and the existence of
`q` is part of the conclusion. An example is a free energy at the inverse temperature `b`, compared
with the free energies at `s < b`, for which the limits are known.

## Main results

* `MeasureTheory.eventually_integral_norm_sub_le_of_integral_norm_sub_le`: the estimate for one `j`.
* `MeasureTheory.exists_tendsto_integral_norm_sub_of_integral_norm_sub_le`: the limit.
-/

public section

open Filter Topology

namespace MeasureTheory

variable {ι I E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [NormedAddCommGroup E]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {m : Filter I}
  {Y : ∀ i, Ω i → E}

/-- If `X i` converges in mean to `p` and the mean distance of `Y i` and `X i` is at most
`δ (𝔼 ‖X i‖ + K)`, then the mean distance of `Y i` to `p` is asymptotically at most
`δ (‖p‖ + K)`. -/
theorem eventually_integral_norm_sub_le_of_integral_norm_sub_le {X : ∀ i, Ω i → E} {p : E}
    {δ K η : ℝ} (hX : Tendsto (fun i => ∫ ω, ‖X i ω - p‖ ∂P i) l (𝓝 0))
    (h : ∀ᶠ i in l, Integrable (X i) (P i) ∧ Integrable (Y i) (P i) ∧
      ∫ ω, ‖Y i ω - X i ω‖ ∂P i ≤ δ * (∫ ω, ‖X i ω‖ ∂P i + K)) (hη : 0 < η) :
    ∀ᶠ i in l, Integrable (Y i) (P i) ∧ ∫ ω, ‖Y i ω - p‖ ∂P i ≤ δ * (‖p‖ + K) + η := by
  have h1 := (((tendsto_integral_norm_of_tendsto_integral_norm_sub (h.mono fun i hi => hi.1)
    hX).add_const K).const_mul (δ)).add hX
  rw [add_zero] at h1
  filter_upwards [h1.eventually_le_const (lt_add_of_pos_right _ hη), h] with i h2 h3
  obtain ⟨hXi, hYi, h4⟩ := h3
  refine ⟨hYi, le_trans ?_ ((add_le_add_left h4 _).trans h2)⟩
  have h5 := (hYi.sub hXi).norm
  have h6 := (hXi.sub (integrable_const (p))).norm
  refine (integral_mono (hYi.sub (integrable_const _)).norm (h5.add h6) fun ω => ?_).trans_eq
    (integral_add h5 h6)
  simpa using norm_sub_le_norm_sub_add_norm_sub (Y i ω) (X i ω) (p)

/-- **Limits in mean from approximations with a small relative error.** For every `j` let `X j i`
converge in mean to `p j` along `i`. Let the mean distance of `Y i` and `X j i` be at most `δ j (𝔼
‖X j i‖ + K)` for all large `i`, where `δ j → 0`. Then the numbers `p j` converge to a number `q`,
and `Y i` converges in mean to `q`. -/
theorem exists_tendsto_integral_norm_sub_of_integral_norm_sub_le [CompleteSpace E] [l.NeBot]
    [m.NeBot] {X : I → ∀ i, Ω i → E} {p : I → E} {δ : I → ℝ} {K : ℝ} (hδ : Tendsto δ m (𝓝 0))
    (hX : ∀ᶠ j in m, Tendsto (fun i => ∫ ω, ‖X j i ω - p j‖ ∂P i) l (𝓝 0))
    (h : ∀ᶠ j in m, ∀ᶠ i in l, Integrable (X j i) (P i) ∧ Integrable (Y i) (P i) ∧
      ∫ ω, ‖Y i ω - X j i ω‖ ∂P i ≤ δ j * (∫ ω, ‖X j i ω‖ ∂P i + K)) :
    ∃ q, Tendsto p m (𝓝 q) ∧ Tendsto (fun i => ∫ ω, ‖Y i ω - q‖ ∂P i) l (𝓝 0) := by
  -- the mean distance of `Y i` to `p j` is at most `r j` in the limit
  have hr : ∀ᶠ j in m, ∀ η > 0, ∀ᶠ i in l, Integrable (Y i) (P i) ∧
      ∫ ω, ‖Y i ω - p j‖ ∂P i ≤ δ j * (‖p j‖ + K) + η := by
    filter_upwards [hX, h] with j hj hj' η hη
    exact eventually_integral_norm_sub_le_of_integral_norm_sub_le hj hj' hη
  have hd {j j' : I} {a b : ℝ} (h1 : ∀ η > 0, ∀ᶠ i in l, Integrable (Y i) (P i) ∧
      ∫ ω, ‖Y i ω - p j‖ ∂P i ≤ a + η) (h2 : ∀ η > 0, ∀ᶠ i in l, Integrable (Y i) (P i) ∧
      ∫ ω, ‖Y i ω - p j'‖ ∂P i ≤ b + η) : ‖p j - p j'‖ ≤ a + b := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨i, ⟨hi, h3⟩, -, h4⟩ := ((h1 _ (half_pos hη)).and (h2 _ (half_pos hη))).exists
    have h5 := (hi.sub (integrable_const (p j))).norm
    have h6 := (hi.sub (integrable_const (p j'))).norm
    have h7 := integral_mono (integrable_const ‖p j - p j'‖) (h5.add h6) fun ω => by
      simpa [norm_sub_rev (p j)] using norm_sub_le_norm_sub_add_norm_sub (p j) (Y i ω) (p j')
    rw [Pi.add_def, integral_add h5 h6] at h7
    simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply] at h7
    linarith
  -- the numbers `p j` are bounded, so `r j` tends to zero
  have hr0 : Tendsto (fun j => δ j * (‖p j‖ + K)) m (𝓝 0) := by
    have hδ' : ∀ᶠ j in m, |δ j| ≤ 1 / 2 :=
      (tendsto_zero_iff_abs_tendsto_zero _).1 hδ |>.eventually_le_const (by norm_num)
    obtain ⟨j₀, hj₀⟩ := hr.exists
    refine hδ.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (a := 2 * (‖p j₀‖ + δ j₀ * (‖p j₀‖ + K) + |K|) + |K|) ?_)
    filter_upwards [hr, hδ'] with j hj hj'
    have h1 := hd hj hj₀
    have h2 := norm_sub_norm_le (p j) (p j₀)
    have h3 : δ j * (‖p j‖ + K) ≤ 1 / 2 * (‖p j‖ + |K|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
      exact (abs_add_le _ _).trans_eq (by rw [abs_norm])
    have h4 := abs_add_le ‖p j‖ K
    rw [abs_norm] at h4
    simp only [Function.comp_apply, Real.norm_eq_abs]
    linarith [abs_nonneg K]
  obtain ⟨q, hq⟩ : ∃ q, Tendsto p m (𝓝 q) := by
    refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff'.2
      (tendsto_uniformity_iff_dist_tendsto_zero.2 ?_))
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ((hr.prod_mk hr).mono fun z hz => ?_)
      (by simpa using (hr0.comp tendsto_fst).add (hr0.comp tendsto_snd))
    exact (dist_eq_norm _ _).trans_le (hd hz.1 hz.2)
  refine ⟨q, hq, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := (hr.and ((hr0.eventually_lt_const (by positivity : 0 < η / 3)).and
    ((tendsto_iff_norm_sub_tendsto_zero.1 hq).eventually_lt_const
      (by positivity : 0 < η / 3)))).exists
  filter_upwards [hj (η / 3) (by positivity)] with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h3 := integral_norm_sub_le_add_norm_sub (hi.1.sub (integrable_const (p j))) q
  linarith [hi.2]

end MeasureTheory
