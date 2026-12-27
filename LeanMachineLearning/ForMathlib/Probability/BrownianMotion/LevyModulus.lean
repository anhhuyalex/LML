/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import LeanMachineLearning.ForMathlib.Analysis.Normed.CoveringExponent
import LeanMachineLearning.ForMathlib.Probability.Moments.HolderModulusOfContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MaximumLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.BrownianMotion.NormalizedIncrements
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Lévy's modulus of continuity of Brownian motion

On a bounded time interval `[0, τ]`, the increment of a Brownian motion between two times at
distance `δ` is of order `√(δ log (2 τ / δ))`, for all pairs of times at once. The upper bound, with
a sub-Gaussian tail and almost surely, follows from the modulus of continuity of sub-Gaussian
processes on sets with a covering exponent; its constant is larger than the constant `√2` of Lévy's
theorem. The lower bound, with any constant below `√2`, comes from the maximum of the independent
increments over a grid.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.measure_exists_sqrt_lt_abs_sub_le`: the tail bound on
  countably many times, without continuity of the paths.
* `ProbabilityTheory.IsBrownianReal.measure_exists_sqrt_lt_abs_sub_le`: the tail bound for all
  times.
* `ProbabilityTheory.IsBrownianReal.ae_exists_forall_abs_sub_le`: the almost sure bound.
* `ProbabilityTheory.IsPreBrownianReal.ae_eventually_exists_mul_sqrt_le_sub`: the lower bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 5.37.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-- Two points of `[0, τ]` are at distance at most `τ`. -/
private theorem NNReal.dist_le_of_mem_Iic {τ t u : ℝ≥0} (ht : t ≤ τ) (hu : u ≤ τ) :
    dist t u ≤ τ := by
  rw [NNReal.dist_eq, abs_le]
  have h1 : (t : ℝ) ≤ τ := ht
  have h2 : (u : ℝ) ≤ τ := hu
  constructor <;> linarith [t.coe_nonneg, u.coe_nonneg]

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {τ x : ℝ≥0}

/-- **The modulus of continuity of pre-Brownian motion** on a countable set `s ⊆ [0, τ]` of times:
for `x ≥ 1`, with probability at least `1 - exp (-x²)`, all `t, u ∈ s` satisfy
`|B t - B u| ≤ √δ (360 (√(log (2 τ / δ)) + √2) + 6 x)` with `δ = |t - u|`. -/
theorem IsPreBrownianReal.measure_exists_sqrt_lt_abs_sub_le (hB : IsPreBrownianReal B P)
    (hτ : 0 < τ) (hx : 1 ≤ x) {s : Set ℝ≥0} (hs : s.Countable) (hsτ : s ⊆ Iic τ) :
    P {ω | ∃ t ∈ s, ∃ u ∈ s,
      √(dist t u) * (360 * (√(Real.log (2 * τ / dist t u)) + √2) + 6 * x) < |B t ω - B u ω|} ≤
        ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  have h (a b : ℝ≥0) :
      HasSubgaussianMGF (fun ω ↦ B a ω - B b ω) (nnDist a b ^ (2 * (1 / 2 : ℝ))) P := by
    convert (hB.hasLaw_sub a b).hasSubgaussianMGF using 1
    rw [mul_one_div_cancel two_ne_zero, NNReal.rpow_one]
    rfl
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_rpow_mul_sqrt_log_lt_sub_le
    (α := 1 / 2) (by norm_num) (by norm_num) zero_le_one (NNReal.hasCoveringExponent_Iic hτ)
    hs hsτ hx h)
  obtain ⟨t, ht, u, hu, hlt⟩ := hω
  have heq (t u : ℝ≥0) : dist t u ^ (1 / 2 : ℝ) *
      (360 * (√(Real.log ((2 * τ : ℝ≥0) * dist t u ^ (-1 : ℝ))) + √(1 / (1 / 2))) + 6 * x) =
        √(dist t u) * (360 * (√(Real.log (2 * τ / dist t u)) + √2) + 6 * x) := by
    simp only [← Real.sqrt_eq_rpow, Real.rpow_neg_one, one_div_one_div, NNReal.coe_mul,
      NNReal.coe_ofNat, ← div_eq_mul_inv]
  rcases le_total (B u ω) (B t ω) with hle | hle
  · exact ⟨t, ht, u, hu, by rwa [heq, ← abs_of_nonneg (sub_nonneg.2 hle)]⟩
  · refine ⟨u, hu, t, ht, ?_⟩
    rwa [heq, ← abs_of_nonneg (sub_nonneg.2 hle), abs_sub_comm, dist_comm]

/-- **Lévy's modulus of continuity of Brownian motion**, with a sub-Gaussian tail: for `x ≥ 1`, with
probability at least `1 - exp (-x²)`, all times `t, u ≤ τ` satisfy
`|B t - B u| ≤ √δ (360 (√(log (2 τ / δ)) + √2) + 6 x)` with `δ = |t - u|`. -/
theorem IsBrownianReal.measure_exists_sqrt_lt_abs_sub_le (hB : IsBrownianReal B P) (hτ : 0 < τ)
    (hx : 1 ≤ x) :
    P {ω | ∃ t ≤ τ, ∃ u ≤ τ,
      √(dist t u) * (360 * (√(Real.log (2 * τ / dist t u)) + √2) + 6 * x) < |B t ω - B u ω|} ≤
        ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  obtain ⟨s, hs, hsτ, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Iic τ)
  refine (measure_mono_ae ?_).trans
    (hB.toIsPreBrownianReal.measure_exists_sqrt_lt_abs_sub_le hτ hx hs hsτ)
  filter_upwards [hB.cont] with ω hcont hω
  by_contra hnot
  simp only [not_exists, not_and, not_lt] at hnot
  obtain ⟨t, ht, u, hu, hlt⟩ := hω
  have htu : dist t u ≠ 0 := fun h0 ↦ by
    rw [dist_eq_zero.1 h0] at hlt
    simp at hlt
  obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.1 (hdense ht)
  obtain ⟨b, hb, hbu⟩ := mem_closure_iff_seq_limit.1 (hdense hu)
  have hd : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 (dist t u)) := hat.dist hbu
  refine hlt.not_ge (le_of_tendsto_of_tendsto
    (((hcont.tendsto t).comp hat).sub ((hcont.tendsto u).comp hbu)).abs
    (hd.sqrt.mul ((((((tendsto_const_nhds.div hd htu).log ?_).sqrt).add_const _).const_mul
      _).add_const _)) (Eventually.of_forall fun n ↦ hnot _ (ha n) _ (hb n)))
  have : (τ : ℝ) ≠ 0 := by exact_mod_cast hτ.ne'
  positivity

/-- **Lévy's modulus of continuity, almost surely**: almost every path of a Brownian motion has a
constant `C` with `|B t - B u| ≤ C √(δ log (2 τ / δ))` for all times `t, u ≤ τ`, where
`δ = |t - u|`. -/
theorem IsBrownianReal.ae_exists_forall_abs_sub_le (hB : IsBrownianReal B P) (τ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ t ≤ τ, ∀ u ≤ τ,
      |B t ω - B u ω| ≤ C * √(dist t u * Real.log (2 * τ / dist t u)) := by
  rcases eq_zero_or_pos τ with rfl | hτ
  · refine ae_of_all _ fun ω ↦ ⟨0, fun t ht u hu ↦ ?_⟩
    rw [nonpos_iff_eq_zero.1 ht, nonpos_iff_eq_zero.1 hu]
    simp
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2))) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun n ↦
    (measure_mono fun ω hω ↦ ?_).trans (hB.measure_exists_sqrt_lt_abs_sub_le hτ
      (x := (n + 1 : ℕ)) (by simp))))
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  refine hω ⟨1080 + 12 * (n + 1 : ℕ), fun t ht u hu ↦ (hnot t ht u hu).trans ?_⟩
  rcases (dist_nonneg (x := t) (y := u)).eq_or_lt with h0 | h0
  · simp [← h0]
  have hτ' : (0 : ℝ) < τ := hτ
  set L := Real.log (2 * τ / dist t u)
  have hL : Real.log 2 ≤ L := by
    refine Real.log_le_log two_pos ((le_div_iff₀ h0).2 ?_)
    linarith [NNReal.dist_le_of_mem_Iic ht hu]
  have h1 : 1 ≤ 2 * √L := by
    have : (1 / 2 : ℝ) ≤ √L := Real.le_sqrt_of_sq_le (by linarith [Real.log_two_gt_d9])
    linarith
  have h2 : √2 ≤ 2 * √L := by
    rw [show (2 : ℝ) * √L = √(4 * L) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith [Real.log_two_gt_d9])
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (n + 1))
  rw [Real.sqrt_mul dist_nonneg, NNReal.coe_natCast]
  calc _ ≤ √(dist t u) * ((1080 + 12 * (n + 1 : ℕ)) * √L) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **The lower half of Lévy's theorem**: let `c < √2` and `τ > 0`. Almost surely, for every large
`N`, one of the `N` increments of a pre-Brownian motion between consecutive multiples of `τ / N`
up to `τ` is at least `c √((τ / N) log N)`. So the order of the modulus of continuity in
`IsBrownianReal.ae_exists_forall_abs_sub_le` is optimal. -/
theorem IsPreBrownianReal.ae_eventually_exists_mul_sqrt_le_sub (hB : IsPreBrownianReal B P)
    (hτ : 0 < τ) {c : ℝ} (hc : c < √2) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∃ i < N,
      c * √(τ / N * Real.log N) ≤ B ((i + 1 : ℕ) * (τ / N)) ω - B (i * (τ / N)) ω := by
  let t (N : ℕ) (i : Fin (N + 1)) : ℝ≥0 := (i : ℕ) * (τ / N)
  have hlaw : ∀ᶠ N : ℕ in atTop, HasLaw (TauCeti.normalizedBrownianIncrements B (t N))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine hB.hasLaw_normalizedBrownianIncrements fun i j hij ↦ ?_
    have hpos : 0 < τ / N := div_pos hτ (by exact_mod_cast hN)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hpos
  filter_upwards [ae_eventually_exists_le_of_hasLaw_pi_gaussianReal hlaw
    (fun b hb ↦ by simpa using summable_exp_neg_natCast_rpow hb) hc] with ω hω
  filter_upwards [hω, eventually_gt_atTop 0] with N ⟨i, hi⟩ hN
  refine ⟨i, i.isLt, ?_⟩
  have hpos : (0 : ℝ) < τ / N := div_pos hτ (by exact_mod_cast hN)
  have hstep : ((t N i.succ : ℝ≥0) : ℝ) - t N i.castSucc = τ / N := by
    simp only [t, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  rw [TauCeti.normalizedBrownianIncrements_apply, hstep, le_div_iff₀ (Real.sqrt_pos.2 hpos),
    Fintype.card_fin] at hi
  rw [Real.sqrt_mul hpos.le]
  calc _ = c * √(Real.log N) * √(τ / N) := by ring
    _ ≤ _ := hi

end ProbabilityTheory
