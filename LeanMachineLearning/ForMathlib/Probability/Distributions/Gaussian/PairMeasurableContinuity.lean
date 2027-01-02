/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.VarianceComparison
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Gaussian pairs and bounded measurable functions

Let `k` be a bounded measurable function and let `(Z, Z')` be a centred Gaussian pair. If both
variances stay away from zero, then `E[k Z * k Z']` depends continuously on the covariance matrix,
although `k` can jump. The reason is that `k` is close in the mean to a continuous function, and
the density of a Gaussian law of variance `v ≤ w` is at most `√(w / v)` times that of variance `w`.
So one approximation serves all variances between two positive numbers. The covariance matrix can be
singular.

## Main results

* `ProbabilityTheory.abs_integral_mul_multivariateGaussian_sub_le`: `E[k Z * k Z']` for two
  functions `k` that are close in the mean.
* `ProbabilityTheory.exists_continuous_forall_integral_abs_sub_gaussianReal_le`: the approximation.
* `ProbabilityTheory.continuous_integral_mul_multivariateGaussian_truncated`: continuity in the
  covariance for a fixed variance.
* `ProbabilityTheory.exists_pos_forall_abs_integral_mul_multivariateGaussian_sub_lt`: variances
  close to `ρ` can be replaced by `ρ`.
-/

public section

open MeasureTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

/-- **Products of two functions of Gaussian variables.** Let `k` and `k'` be measurable and bounded
by `K`. Then the means of `k Z * k Z'` and `k' Z * k' Z'` for two coordinates `Z` and `Z'` of a
centred Gaussian vector differ by at most `K * (E |k Z - k' Z| + E |k Z' - k' Z'|)`. -/
theorem abs_integral_mul_multivariateGaussian_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {k k' : ℝ → ℝ} (hk : Measurable k) (hk' : Measurable k')
    {K : ℝ} (hK : ∀ s, |k s| ≤ K) (hK' : ∀ s, |k' s| ≤ K) (i j : ι) :
    |∫ x, k (x i) * k (x j) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S -
      ∫ x, k' (x i) * k' (x j) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S| ≤
      K * (∫ z, |k z - k' z| ∂gaussianReal 0 (S i i).toNNReal +
        ∫ z, |k z - k' z| ∂gaussianReal 0 (S j j).toNNReal) := by
  have hm (r : ι) : Measurable fun x : EuclideanSpace ℝ ι => x r := by fun_prop
  have hd : Measurable fun z => |k z - k' z| := by fun_prop
  have hb (z : ℝ) : ‖|k z - k' z|‖ ≤ K + K := by
    rw [norm_abs_eq_norm]
    exact norm_sub_le_of_le (hK z) (hK' z)
  have hi (r : ι) : Integrable (fun x : EuclideanSpace ℝ ι => |k (x r) - k' (x r)|)
      (multivariateGaussian 0 S) :=
    .of_bound (hd.comp (hm r)).aestronglyMeasurable (K + K) (.of_forall fun x => hb _)
  have he (r : ι) : ∫ x : EuclideanSpace ℝ ι, |k (x r) - k' (x r)| ∂multivariateGaussian 0 S =
      ∫ z, |k z - k' z| ∂gaussianReal 0 (S r r).toNNReal :=
    (measurePreserving_eval_multivariateGaussian (μ := 0) hS
      (i := r)).integral_comp_of_aestronglyMeasurable hd.aestronglyMeasurable
  have hp {u : ℝ → ℝ} (hu : Measurable u) (huK : ∀ s, |u s| ≤ K) :
      Integrable (fun x : EuclideanSpace ℝ ι => u (x i) * u (x j)) (multivariateGaussian 0 S) :=
    .of_bound ((hu.comp (hm i)).mul (hu.comp (hm j))).aestronglyMeasurable (K * K)
      (.of_forall fun x => norm_mul_le_of_le (huK _) (huK _))
  rw [← integral_sub (hp hk hK) (hp hk' hK'), ← he, ← he, ← norm_eq_abs]
  rw [← integral_add (hi i) (hi j), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hi i).fun_add (hi j)).const_mul K) (.of_forall fun x => ?_)
  calc ‖k (x i) * k (x j) - k' (x i) * k' (x j)‖
      = |(k (x i) - k' (x i)) * k (x j) + k' (x i) * (k (x j) - k' (x j))| := by
        rw [norm_eq_abs]
        ring_nf
    _ ≤ |k (x i) - k' (x i)| * K + K * |k (x j) - k' (x j)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hK' _) (abs_nonneg _)
    _ = K * (|k (x i) - k' (x i)| + |k (x j) - k' (x j)|) := by ring

/-- **One continuous approximation for all variances in an interval.** Let `k` be measurable and
bounded by `K`, and let `0 < a ≤ b`. For every `ε > 0` there is a continuous function `k'` with the
same bound whose mean distance to `k` is at most `ε` under every centred Gaussian law with variance
in `[a, b]`. -/
theorem exists_continuous_forall_integral_abs_sub_gaussianReal_le {k : ℝ → ℝ} (hk : Measurable k)
    {K : ℝ} (hK : ∀ s, |k s| ≤ K) {a : ℝ≥0} (ha : a ≠ 0) (b : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k' : ℝ → ℝ, Continuous k' ∧ (∀ s, |k' s| ≤ K) ∧
      ∀ v ∈ Icc a b, ∫ z, |k z - k' z| ∂gaussianReal 0 v ≤ ε := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hc : 0 < √(b / a) + 1 := by positivity
  obtain ⟨u, hu, -⟩ := (Integrable.of_bound (μ := gaussianReal 0 b) hk.aestronglyMeasurable K
    (.of_forall hK)).exists_boundedContinuous_integral_sub_le (div_pos hε hc)
  have hu'c : Continuous fun s => max (-K) (min (u s) K) := by fun_prop
  have hu'K (s : ℝ) : |max (-K) (min (u s) K)| ≤ K :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hd : Measurable fun z => |k z - max (-K) (min (u z) K)| := by fun_prop
  have hi (v : ℝ≥0) : Integrable (fun z => |k z - max (-K) (min (u z) K)|) (gaussianReal 0 v) :=
    .of_bound hd.aestronglyMeasurable (K + K) (.of_forall fun z => by
      rw [norm_abs_eq_norm]
      exact norm_sub_le_of_le (hK z) (hu'K z))
  refine ⟨_, hu'c, hu'K, fun v hv => ?_⟩
  have hv0 : v ≠ 0 := (ha.bot_lt.trans_le hv.1).ne'
  have h1 : ∫ z, |k z - max (-K) (min (u z) K)| ∂gaussianReal 0 b ≤ ε / (√(b / a) + 1) := by
    refine (integral_mono (hi b) ((Integrable.of_bound hk.aestronglyMeasurable K
      (.of_forall hK)).sub (u.integrable _)).norm fun z => ?_).trans hu
    -- the truncation is a contraction that fixes `k z`
    have h2 := abs_le.1 (hK z)
    have h3 : max (-K) (min (k z) K) = k z := by rw [min_eq_left h2.2, max_eq_right h2.1]
    calc |k z - max (-K) (min (u z) K)|
        = |max (-K) (min (k z) K) - max (-K) (min (u z) K)| := by rw [h3]
      _ ≤ |k z - u z| := by grind
  calc ∫ z, |k z - max (-K) (min (u z) K)| ∂gaussianReal 0 v
      ≤ √(b / v) * ∫ z, |k z - max (-K) (min (u z) K)| ∂gaussianReal 0 b := by
        refine (integral_mono_measure (gaussianReal_le_smul_gaussianReal 0 hv0 hv.2)
          (.of_forall fun z => abs_nonneg _)
            ((hi b).smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (sqrt_nonneg _), smul_eq_mul]
    _ ≤ (√(b / a) + 1) * (ε / (√(b / a) + 1)) := by
        refine mul_le_mul ?_ h1 (integral_nonneg fun z => abs_nonneg _) hc.le
        refine (sqrt_le_sqrt ?_).trans (le_add_of_nonneg_right zero_le_one)
        have : (0 : ℝ) < a := by exact_mod_cast ha.bot_lt
        exact div_le_div_of_nonneg_left b.coe_nonneg this (by exact_mod_cast hv.1)
    _ = ε := mul_div_cancel₀ ε hc.ne'

open Matrix in
/-- **Continuity in the covariance.** The mean of `k Z * k Z'` for centred Gaussian variables of
variance `ρ` and a bounded measurable function `k` is a continuous function of their covariance,
which is truncated to `[-ρ, ρ]`. -/
theorem continuous_integral_mul_multivariateGaussian_truncated {k : ℝ → ℝ} (hk : Measurable k)
    {K : ℝ} (hK : ∀ s, |k s| ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Continuous fun t : ℝ => ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, max (-ρ) (min t ρ); max (-ρ) (min t ρ), ρ] := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · have h (t : ℝ) : max (-0) (min t 0) = (0 : ℝ) := by simp
    simp only [h, continuous_const]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨k', hk'c, hk'K, h⟩ := exists_continuous_forall_integral_abs_sub_gaussianReal_le hk hK
    (toNNReal_pos.2 hρ0).ne' ρ.toNNReal (show 0 < ε / (4 * (K + 1)) by positivity)
  refine ⟨_, continuous_integral_multivariateGaussian_truncated
    (F := fun x => k' (x 0) * k' (x 1)) (by fun_prop)
      (fun x => norm_mul_le_of_le (hk'K _) (hk'K _)) hρ, fun t => hεU ?_⟩
  have h1 := h _ ⟨le_rfl, le_rfl⟩
  have h2 := abs_integral_mul_multivariateGaussian_sub_le (posSemidef_of_truncated hρ t) hk
    hk'c.measurable hK hk'K 0 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h2
  refine (h2.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h1) hK0)).trans_lt ?_
  rw [← two_mul, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

open Matrix in
/-- **Gaussian pairs whose variances are almost `ρ > 0`.** For a bounded measurable function `k` the
mean of `k Z * k Z'` for a centred Gaussian pair with covariance matrix `S` is close to the mean for
the variances `ρ` and the same covariance, truncated to `[-ρ, ρ]`. The distance is small uniformly
in `S`, if both variances are close to `ρ`. -/
theorem exists_pos_forall_abs_integral_mul_multivariateGaussian_sub_lt {k : ℝ → ℝ}
    (hk : Measurable k) {K : ℝ} (hK : ∀ s, |k s| ≤ K) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef → |S 0 0 - ρ| + |S 1 1 - ρ| < δ →
      |∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S -
        ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ]| < ε := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  obtain ⟨k', hk'c, hk'K, h⟩ := exists_continuous_forall_integral_abs_sub_gaussianReal_le hk hK
    (toNNReal_pos.2 (half_pos hρ)).ne' (2 * ρ).toNNReal
      (show 0 < ε / (8 * (K + 1)) by positivity)
  obtain ⟨δ, hδ, h'⟩ := exists_pos_forall_abs_integral_multivariateGaussian_fin_two_sub_lt
    (F := fun x => k' (x 0) * k' (x 1)) (by fun_prop)
      (fun x => norm_mul_le_of_le (hk'K _) (hk'K _)) hρ.le (half_pos hε)
  refine ⟨min δ (ρ / 2), lt_min hδ (half_pos hρ), fun S hS hSδ => ?_⟩
  have h0 := hSδ.trans_le (min_le_right _ _)
  have hv {v : ℝ} (hv : |v - ρ| < ρ / 2) : v.toNNReal ∈ Icc (ρ / 2).toNNReal (2 * ρ).toNNReal :=
    ⟨toNNReal_le_toNNReal (by linarith [(abs_lt.1 hv).1]),
      toNNReal_le_toNNReal (by linarith [(abs_lt.1 hv).2])⟩
  have h00 := h _ (hv ((le_add_of_nonneg_right (abs_nonneg _)).trans_lt h0))
  have h11 := h _ (hv ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt h0))
  have hρρ := h _ (hv (v := ρ) (by rw [sub_self, abs_zero]; exact half_pos hρ))
  have h1 := (abs_integral_mul_multivariateGaussian_sub_le hS hk hk'c.measurable hK hk'K 0 1).trans
    (mul_le_mul_of_nonneg_left (add_le_add h00 h11) hK0)
  have h2 := abs_integral_mul_multivariateGaussian_sub_le
    (posSemidef_of_truncated hρ.le (S 0 1)) hk hk'c.measurable hK hk'K 0 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h2
  replace h2 := h2.trans (mul_le_mul_of_nonneg_left (add_le_add hρρ hρρ) hK0)
  have h3 : K * (ε / (8 * (K + 1)) + ε / (8 * (K + 1))) ≤ ε / 4 := by
    rw [← two_mul, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h4 := abs_lt.1 (h' S hS (hSδ.trans_le (min_le_left _ _)))
  have h5 := abs_le.1 (h1.trans h3)
  have h6 := abs_le.1 (h2.trans h3)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

open Matrix in
/-- **Gaussian pairs whose variances are almost `ρ`**, with the case `ρ = 0`. Here the variances
must vanish if `ρ = 0`, since `k` can jump at zero. -/
theorem exists_pos_forall_abs_integral_mul_multivariateGaussian_sub_lt_of_nonneg {k : ℝ → ℝ}
    (hk : Measurable k) {K : ℝ} (hK : ∀ s, |k s| ≤ K) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef → |S 0 0 - ρ| + |S 1 1 - ρ| < δ →
      (ρ = 0 → S 0 0 = 0 ∧ S 1 1 = 0) →
      |∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S -
        ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![ρ, max (-ρ) (min (S 0 1) ρ); max (-ρ) (min (S 0 1) ρ), ρ]| < ε := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · refine ⟨1, one_pos, fun S hS _ h => ?_⟩
    rwa [of_truncated_eq_self hS le_rfl (h rfl).1 (h rfl).2, sub_self, abs_zero]
  · obtain ⟨δ, hδ, h⟩ := exists_pos_forall_abs_integral_mul_multivariateGaussian_sub_lt hk hK hρ0 hε
    exact ⟨δ, hδ, fun S hS hSδ _ => h S hS hSδ⟩

end ProbabilityTheory
