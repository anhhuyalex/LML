/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The recursion of a monotone path as a function of the weights

A monotone path `q` on `(0, 1)` is the quantile function of a law on `[0, T]`. The recursion at `q`
can also be written with a fixed partition of the total variance `[0, T]`. Then the weight at the
time `t` is the value at `t` of the distribution function of the law, `|{u | q u ≤ t}|`. The weights
are a linear function of the law, while the path is not.

## Main results

* `SpinGlasses.parisiRecursion_eq_monotonePathRecursion`: the recursion with nondecreasing weights
  `ζ` and with the variances `τ (p + 1) - τ p` is the value of the path
  `u ↦ ∑ p, if ζ p ≤ u then τ (p + 1) - τ p else 0`.
* `SpinGlasses.IsMonotonePath.ae_measureReal_Iic_le_iff`: the distribution function is the inverse
  of the path.
* `SpinGlasses.IsMonotonePath.abs_parisiRecursion_measureReal_Iic_sub_le`,
  `SpinGlasses.IsMonotonePath.tendsto_parisiRecursion_measureReal_Iic`: the value at a monotone path
  is the limit of the recursions with `N` levels of the variance `T / N`, whose weights are the
  values of the distribution function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

namespace PathLaw

/-- The law of the path `q` at a uniform point of `(0, 1)`. -/
scoped notation "𝓛[" q "]" => Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))

end PathLaw

variable {f q : ℝ → ℝ} {K : ℝ≥0} {T : ℝ} {r : ℕ} {ζ ζ' τ : ℕ → ℝ}

/-- The path with the jumps `τ (p + 1) - τ p` at the points `ζ p` is a monotone path. -/
theorem isMonotonePath_sum_ite (hτ : MonotoneOn τ (Iic r)) (h0 : τ 0 = 0) (ζ : ℕ → ℝ) :
    IsMonotonePath (τ r) fun u =>
      ∑ p ∈ Finset.range r, if ζ p ≤ u then τ (p + 1) - τ p else 0 := by
  have h (p : ℕ) (hp : p ∈ Finset.range r) : 0 ≤ τ (p + 1) - τ p := by
    have hp := Finset.mem_range.1 hp
    exact sub_nonneg.2 (hτ hp.le (Nat.succ_le_of_lt hp) p.le_succ)
  refine ⟨fun u _ v _ huv => Finset.sum_le_sum fun p hp => ?_, fun u _ =>
    ⟨Finset.sum_nonneg fun p hp => ?_, (Finset.sum_le_sum fun p hp => ?_).trans_eq
      ((Finset.sum_range_sub τ r).trans (by rw [h0, sub_zero]))⟩⟩
  · have := h p hp
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h1.trans huv) h2, this, le_rfl]
  · split_ifs
    exacts [h p hp, le_rfl]
  · split_ifs
    exacts [le_rfl, h p hp]

/-- The recursion and the path for strictly increasing weights in `(0, 1)`. -/
private theorem parisiRecursion_eq_monotonePathRecursion_of_strictMonoOn (hf : LipschitzWith K f)
    (hζ : ∀ p < r, ζ p ∈ Ioo (0 : ℝ) 1) (hmono : StrictMonoOn ζ (Iio r))
    (hτ : MonotoneOn τ (Iic r)) (h0 : τ 0 = 0) :
    parisiRecursion f r ζ (fun p => √(τ (p + 1) - τ p)) 0 = monotonePathRecursion f (τ r) fun u =>
      ∑ p ∈ Finset.range r, if ζ p ≤ u then τ (p + 1) - τ p else 0 := by
  have hm := hf.continuous.measurable
  have hO := hf.isBigO_one_add_abs
  have hstep := isStepPath_cascade (fun p hp => (hζ p hp).1) (fun p hp => (hζ p hp).2) hmono hτ h0
  rw [← stepPathRecursion_cascade hm hO (fun p hp => (hζ p hp).1) (fun p hp => (hζ p hp).2) hmono hτ
    h0, ← monotonePathRecursion_stepPath hm hO hstep (by simp)]
  refine monotonePathRecursion_congr_ae hm hO (hstep.isMonotonePath (by simp))
    (isMonotonePath_sum_ite hτ h0 ζ) ((ae_restrict_mem measurableSet_Ioo).mono fun u _ => ?_)
  rw [stepPath_def, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, zero_add, Nat.sub_self, Nat.zero_sub, sub_self, ite_self, add_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ite_eq_right p.succ_ne_zero, ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.1 hp))]

/-- Two indicators of half-lines differ on an interval. -/
private theorem integral_abs_ite_sub_ite_le (a b : ℝ) :
    ∫ u in (0 : ℝ)..1, |(if a ≤ u then (1 : ℝ) else 0) - if b ≤ u then 1 else 0| ≤ |a - b| := by
  have h (u : ℝ) : |(if a ≤ u then (1 : ℝ) else 0) - if b ≤ u then 1 else 0| =
      (Ico (min a b) (max a b)).indicator 1 u := by
    simp only [indicator_apply, mem_Ico, inf_le_iff, lt_sup_iff, Pi.one_apply]
    split_ifs with h1 h2 h3 h3 h3 h3 <;> simp <;> grind
  simp only [h]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator_one measurableSet_Ico]
  rw [measureReal_restrict_apply measurableSet_Ico]
  refine (measureReal_mono inter_subset_left (by simp)).trans_eq ?_
  rw [Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs']

/-- The path depends on the weights in a Lipschitz way. -/
private theorem integral_abs_sum_ite_sub_le (hτ : MonotoneOn τ (Iic r)) (ζ ζ' : ℕ → ℝ) :
    ∫ u in (0 : ℝ)..1, |(∑ p ∈ Finset.range r, if ζ p ≤ u then τ (p + 1) - τ p else 0) -
      ∑ p ∈ Finset.range r, if ζ' p ≤ u then τ (p + 1) - τ p else 0| ≤
        ∑ p ∈ Finset.range r, (τ (p + 1) - τ p) * |ζ p - ζ' p| := by
  have hi (a : ℝ) : IntervalIntegrable (fun u => if a ≤ u then (1 : ℝ) else 0) volume 0 1 :=
    (show Monotone fun u : ℝ => if a ≤ u then (1 : ℝ) else 0 from fun u v huv => by
      dsimp only
      split_ifs with h1 h2
      exacts [le_rfl, absurd (h1.trans huv) h2, zero_le_one, le_rfl]).intervalIntegrable
  have h1 (ξ : ℕ → ℝ) (u : ℝ) : (∑ p ∈ Finset.range r, if ξ p ≤ u then τ (p + 1) - τ p else 0) =
      ∑ p ∈ Finset.range r, (τ (p + 1) - τ p) * if ξ p ≤ u then 1 else 0 := by simp
  simp only [h1, ← Finset.sum_sub_distrib, ← mul_sub]
  have h2 (p : ℕ) := ((hi (ζ p)).sub (hi (ζ' p))).const_mul (τ (p + 1) - τ p)
  have h3 := IntervalIntegrable.sum (Finset.range r) fun p _ => h2 p
  have h4 := IntervalIntegrable.sum (Finset.range r) fun p _ => (h2 p).abs
  simp only [Finset.sum_fn] at h3 h4
  calc _ ≤ ∫ u in (0 : ℝ)..1, ∑ p ∈ Finset.range r, |(τ (p + 1) - τ p) *
          ((if ζ p ≤ u then 1 else 0) - if ζ' p ≤ u then 1 else 0)| :=
        intervalIntegral.integral_mono_on zero_le_one h3.abs h4 fun u _ =>
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
        rw [intervalIntegral.integral_finsetSum fun p _ => (h2 p).abs]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp := Finset.mem_range.1 hp
        have h5 := sub_nonneg.2 (hτ hp.le (Nat.succ_le_of_lt hp) p.le_succ)
        simp only [abs_mul, abs_of_nonneg h5, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_abs_ite_sub_ite_le _ _) h5

/-- **The recursion with nondecreasing weights is the value of a monotone path.** The level `p` has
the weight `ζ p ∈ [0, 1]` and the variance `τ (p + 1) - τ p`. The path has the jump
`τ (p + 1) - τ p` at the point `ζ p`. Equal weights and the weights `0` and `1` are allowed. -/
theorem parisiRecursion_eq_monotonePathRecursion (hf : LipschitzWith K f)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (hmono : MonotoneOn ζ (Iio r))
    (hτ : MonotoneOn τ (Iic r)) (h0 : τ 0 = 0) :
    parisiRecursion f r ζ (fun p => √(τ (p + 1) - τ p)) 0 = monotonePathRecursion f (τ r) fun u =>
      ∑ p ∈ Finset.range r, if ζ p ≤ u then τ (p + 1) - τ p else 0 := by
  set ξ : ℝ → ℕ → ℝ := fun ε p => (1 - ε) * ζ p + ε * ((p + 1) / (r + 1)) with hξ
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hg (p : ℕ) (hp : p < r) : ((p : ℝ) + 1) / (r + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hr).2 (by exact_mod_cast Nat.succ_lt_succ hp)⟩
  have hξ1 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (p : ℕ) (hp : p < r) : ξ ε p ∈ Ioo (0 : ℝ) 1 := by
    have h1 := mul_nonneg (sub_nonneg.2 hε.2.le) (hζ p hp).1
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hε.2.le) (hζ p hp).2
    have h3 := mul_pos hε.1 (hg p hp).1
    have h4 := mul_lt_of_lt_one_right hε.1 (hg p hp).2
    exact ⟨by linarith, by linarith⟩
  have hξ2 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : StrictMonoOn (ξ ε) (Iio r) := fun a ha b hb hab =>
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hmono ha hb hab.le)
      (sub_nonneg.2 hε.2.le)) (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
        (by exact_mod_cast Nat.succ_lt_succ hab) hr) hε.1)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  have hsum : Tendsto (fun ε => (K : ℝ) ^ 2 / 2 * ∑ p ∈ Finset.range r,
      (τ (p + 1) - τ p) * |ξ ε p - ζ p|) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp [hξ]))
  have hl1 : Tendsto (fun ε => parisiRecursion f r (ξ ε) (fun p => √(τ (p + 1) - τ p)) 0) (𝓝[>] 0)
      (𝓝 (parisiRecursion f r ζ (fun p => √(τ (p + 1) - τ p)) 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hev.mono fun ε hε => (abs_parisiRecursion_sub_weight_le hf _
        (fun p hp => (hξ1 hε p hp).1.le) (fun p hp => (hζ p hp).1) 0).trans_eq
          (congrArg _ (Finset.sum_congr rfl fun p hp => ?_))) hsum)
    have hp := Finset.mem_range.1 hp
    rw [Real.sq_sqrt (sub_nonneg.2 (hτ hp.le (Nat.succ_le_of_lt hp) p.le_succ))]
  refine tendsto_nhds_unique hl1 (Tendsto.congr' (hev.mono fun ε hε =>
    (parisiRecursion_eq_monotonePathRecursion_of_strictMonoOn hf (hξ1 hε) (hξ2 hε) hτ h0).symm) ?_)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun ε => (abs_monotonePathRecursion_sub_le hf (isMonotonePath_sum_ite hτ h0 _)
      (isMonotonePath_sum_ite hτ h0 _)).trans
        (mul_le_mul_of_nonneg_left (integral_abs_sum_ite_sub_le hτ _ _) (by positivity))) hsum)

/-- The sum of the steps `d` over the points `p * d < y`, `p < N`, is `y` up to `d`. -/
private theorem abs_sum_ite_mul_lt_sub_le {d y : ℝ} (hd : 0 ≤ d) {N : ℕ} (hy : y ∈ Icc 0 (N * d)) :
    |(∑ p ∈ Finset.range N, if (p : ℝ) * d < y then d else 0) - y| ≤ d := by
  have h (N : ℕ) : min y (N * d) ≤ (∑ p ∈ Finset.range N, if (p : ℝ) * d < y then d else 0) ∧
      (∑ p ∈ Finset.range N, if (p : ℝ) * d < y then d else 0) ≤ min (y + d) (N * d) := by
    induction N with
    | zero => simp [hy.1, add_nonneg hy.1 hd]
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_one_mul]
      rcases lt_or_ge ((N : ℝ) * d) y with hN | hN
      · rw [min_eq_right hN.le] at ih
        rw [ite_eq_left hN]
        have := ih.2.trans (min_le_right _ _)
        exact ⟨(min_le_right _ _).trans (by linarith), le_min (by linarith) (by linarith)⟩
      · rw [min_eq_left hN] at ih
        rw [ite_eq_right hN.not_gt, add_zero]
        exact ⟨(min_le_left _ _).trans ih.1, ih.2.trans (min_le_min le_rfl (by linarith))⟩
  have h1 := h N
  rw [min_eq_left hy.2] at h1
  exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2.trans (min_le_left _ _)]⟩

/-- The distribution function of the law of a monotone path is the inverse of the path: at almost
every point `u` the value at `t` is at most `u` if and only if `t < q u`. -/
theorem IsMonotonePath.ae_measureReal_Iic_le_iff (hq : IsMonotonePath T q) (t : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      ((volume.restrict (Ioo (0 : ℝ) 1)).map q).real (Iic t) ≤ u ↔ t < q u := by
  have hwe : ((volume.restrict (Ioo (0 : ℝ) 1)).map q).real (Iic t) =
      volume.real (q ⁻¹' Iic t ∩ Ioo 0 1) := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hq.aemeasurable measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Ioo, measureReal_def]
  have hfin : volume (q ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume
    (((volume.restrict (Ioo (0 : ℝ) 1)).map q).real (Iic t)))] with u hu hu'
  rw [← not_iff_not, not_le, not_lt]
  refine ⟨fun h => ?_, fun h => lt_of_le_of_ne ?_ hu'⟩
  · by_contra hlt
    refine absurd h (not_lt.2 ?_)
    have hsub : q ⁻¹' Iic t ∩ Ioo 0 1 ⊆ Ioo 0 u := fun v hv => ⟨hv.2.1,
      lt_of_not_ge fun huv => hlt ((hq.monotoneOn hu hv.2 huv).trans hv.1)⟩
    rw [hwe]
    refine (measureReal_mono hsub (by simp)).trans_eq ?_
    rw [Real.volume_real_Ioo_of_le hu.1.le, sub_zero]
  · have hsub : Ioc 0 u ⊆ q ⁻¹' Iic t ∩ Ioo 0 1 := fun v hv =>
      ⟨(hq.monotoneOn ⟨hv.1, hv.2.trans_lt hu.2⟩ hu hv.2).trans h, hv.1, hv.2.trans_lt hu.2⟩
    rw [hwe]
    refine (le_of_eq ?_).trans (measureReal_mono hsub hfin)
    rw [Real.volume_real_Ioc_of_le hu.1.le, sub_zero]

/-- **The value at a monotone path is a function of the distribution function of its law,** with an
error bound. Divide the total variance `T` into `N` levels with the variance `T / N`, and give the
level that starts at the time `t` the weight `|{u ∈ (0, 1) | q u ≤ t}|`. The recursion with these
weights is the value at the path `q` up to `K² / 2 * (T / N)`. -/
theorem IsMonotonePath.abs_parisiRecursion_measureReal_Iic_sub_le (hq : IsMonotonePath T q)
    (hf : LipschitzWith K f) {N : ℕ} (hN : N ≠ 0) : |parisiRecursion f N
      (fun p => ((volume.restrict (Ioo (0 : ℝ) 1)).map q).real (Iic (p * (T / N))))
        (fun _ => √(T / N)) 0 - monotonePathRecursion f T q| ≤ K ^ 2 / 2 * (T / N) := by
  have hd : 0 ≤ T / N := div_nonneg hq.nonneg_total N.cast_nonneg
  have hNd : N * (T / N) = T := by field_simp
  have := hq.isProbabilityMeasure_map
  set w : ℕ → ℝ := fun p => ((volume.restrict (Ioo (0 : ℝ) 1)).map q).real (Iic (p * (T / N)))
  have hτ : Monotone fun p : ℕ => (p : ℝ) * (T / N) := fun a b hab =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hd
  have h := parisiRecursion_eq_monotonePathRecursion (r := N) (τ := fun p => p * (T / N)) (ζ := w)
    hf (fun p _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun a _ b _ hab => measureReal_mono (Iic_subset_Iic.2 (hτ hab))) (hτ.monotoneOn _) (by simp)
  have hP := isMonotonePath_sum_ite (r := N) (hτ.monotoneOn _) (by simp) w
  have hdiff (p : ℕ) : ((p + 1 : ℕ) : ℝ) * (T / N) - p * (T / N) = T / N := by push_cast; ring
  simp only [hdiff, hNd] at h hP
  rw [h]
  refine (abs_monotonePathRecursion_sub_le hf hq hP).trans (mul_le_mul_of_nonneg_left ?_
    (by positivity))
  refine (intervalIntegral.integral_mono_ae_restrict zero_le_one (hP.intervalIntegrable.sub
    hq.intervalIntegrable).abs (intervalIntegrable_const (c := T / N)) ?_).trans_eq (by simp)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_all_iff.2 fun p : ℕ => hq.ae_measureReal_Iic_le_iff (p * (T / N))] with u hu hiff
  simp only [w, hiff]
  exact abs_sum_ite_mul_lt_sub_le hd (by rw [hNd]; exact hq.mem_Icc u hu)

/-- The recursion whose weights are the values of the distribution function of the law of a monotone
path `q` converges to the value at the path, if the number `N` of the levels tends to infinity. -/
theorem IsMonotonePath.tendsto_parisiRecursion_measureReal_Iic (hq : IsMonotonePath T q)
    (hf : LipschitzWith K f) :
    Tendsto (fun N : ℕ => parisiRecursion f N
      (fun p => ((volume.restrict (Ioo (0 : ℝ) 1)).map q).real (Iic (p * (T / N))))
        (fun _ => √(T / N)) 0) atTop (𝓝 (monotonePathRecursion f T q)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ne_atTop 0).mono fun N hN =>
      hq.abs_parisiRecursion_measureReal_Iic_sub_le hf hN) ?_)
  simpa using (tendsto_const_div_atTop_nhds_zero_nat T).const_mul ((K : ℝ) ^ 2 / 2)

end SpinGlasses
