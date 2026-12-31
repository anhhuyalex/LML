/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelConcentration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel

/-!
# Overlap concentration in a large side channel, uniformly over the models

`SideChannelConcentration.lean` bounds the fluctuations of the overlap of a side channel with `n`
observations by an expression in `n`, the variance of the log-partition function and a parameter
`δ`. If this variance is at most `V * n`, then the choice `δ = s / 2 * n ^ (-1 / 3)` shows that the
variance of the overlap per observation tends to zero with a rate that depends on `V`, the bound of
the features and the interval of signal-to-noise ratios only. The results below state this for all
separable channels at once, so that they apply to families of models of any shape.

## Main results

* `ProbabilityTheory.exists_forall_intervalIntegral_sq_sideOverlap_le`: the interval `[s, 2 s]`.
* `ProbabilityTheory.exists_forall_lintegral_sqrt_sideOverlap_le`: the standard deviation on an
  interval `[s, T]`.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- The bound of `intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le` for `δ = s / 2 *
N ^ (-1 / 3)` and a variance of order `N` is of smaller order than `N ^ 2`. -/
private theorem tendsto_sideBound_div_sq {s B C V : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => 4 * (N * C + 8 * (s / 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) * (N * C) ^ 2 +
        36 * (2 * (V * N) + 5 * B ^ 2 * s * N) * s / (s / 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 +
        B ^ 2 * N / 2) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have h := (((h1.const_mul C).add (h3.const_mul (4 * s * C ^ 2))).add
    (h3.const_mul (144 * (2 * V + 5 * B ^ 2 * s) / s))).add (h1.const_mul (B ^ 2 / 2))
  have h' := h.const_mul 4
  simp only [mul_zero, add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := (rpow_pos_of_pos hN0 _).ne'
  have e3 : ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = (N : ℝ)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hN0.le,
      show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  set r := (N : ℝ) ^ (-(1 / 3 : ℝ)) with hrd
  have eN : (N : ℝ) = (r ^ 3)⁻¹ := by rw [e3, inv_inv]
  rw [eN]
  field_simp
  ring

/-- **Overlap concentration, uniformly over the models.** Fix a bound `B` of the features, a
constant `V` and an interval `[s, 2 s]`. If the log-partition function of a channel with `n` side
observations has variance at most `V * n` for the signal-to-noise ratios `t ∈ [s / 2, 3 s]` of the
side channel, then the variance of the overlap divided by `n ^ 2`, integrated over
`t ∈ [s, 2 s]`, is at most `η` as soon as `n` is large, for all priors, features and further
observations. -/
theorem exists_forall_intervalIntegral_sq_sideOverlap_le (B V : ℝ) {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (α K ι : Type*) [MeasurableSpace α] [StandardBorelSpace α]
      [Nonempty α] [Fintype K] [Fintype ι] (ν : Measure α) [IsProbabilityMeasure ν]
      (w : K → α → ℝ) (v : ι → α → ℝ) (b : K → ℝ), n₀ ≤ Fintype.card ι →
      (∀ k, Measurable (w k)) → (∀ j, Measurable (v j)) → (∀ k x, |w k x| ≤ B) →
      (∀ j x, |v j x| ≤ B) →
      (∀ t ∈ Icc (s / 2) (3 * s),
        Var[fun p => separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2;
          ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ V * Fintype.card ι) →
      ∫ t in s..2 * s, quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) (fun p x =>
        ((∑ j, v j p.1 * v j x) - quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
          fun p x => ∑ j, v j p.1 * v j x) ^ 2) ≤ η * (Fintype.card ι : ℝ) ^ 2 := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((tendsto_sideBound_div_sq (B := B)
    (C := 3 * B ^ 2 + 2 * B / √(s / 2)) (V := V) hs).eventually_le_const hη).and
      (eventually_gt_atTop 0))
  refine ⟨n₀, fun α K ι _ _ _ _ _ ν _ w v b hn hw hv hwb hvb hV => ?_⟩
  obtain ⟨h1, hN⟩ := hn₀ _ hn
  have hN' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hι : Nonempty ι := Fintype.card_pos_iff.1 hN
  have hB : 0 ≤ B := (abs_nonneg _).trans (hvb (Classical.arbitrary ι) (Classical.arbitrary α))
  set δ := s / 2 * (Fintype.card ι : ℝ) ^ (-(1 / 3 : ℝ)) with hδd
  have hδ : 0 < δ := mul_pos (by positivity) (rpow_pos_of_pos hN' _)
  have hδs : δ ≤ s / 2 := mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num))
  have h := intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le (ν := ν) (b := b) hw hv hB
    hwb hvb hδ hδs fun t ht => hV t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact h.trans ((div_le_iff₀ (by positivity)).1 h1)

section Interval

variable {α K ι : Type*} [MeasurableSpace α] [Fintype K] [Fintype ι]

/-- The posterior variance of the overlap `∑ j, v j ξ * v j x` of the side channel, relative to the
square of the number of side observations, at the signal-to-noise ratio `t`. -/
noncomputable def sideOverlapVariance (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ)
    (v : ι → α → ℝ) (t : ℝ) : ℝ :=
  quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) (fun p x =>
    ((∑ j, v j p.1 * v j x) - quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
      fun p x => ∑ j, v j p.1 * v j x) ^ 2) / (Fintype.card ι : ℝ) ^ 2

theorem sideOverlapVariance_def (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ)
    (t : ℝ) : sideOverlapVariance ν b w v t =
      quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) (fun p x =>
        ((∑ j, v j p.1 * v j x) - quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
          fun p x => ∑ j, v j p.1 * v j x) ^ 2) / (Fintype.card ι : ℝ) ^ 2 := (rfl)

theorem sideOverlapVariance_nonneg (ν : Measure α) (b : K → ℝ) (w : K → α → ℝ) (v : ι → α → ℝ)
    (t : ℝ) : 0 ≤ sideOverlapVariance ν b w v t := by
  rw [sideOverlapVariance_def, quenchedPosterior_def]
  exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

/-- The variance of the overlap is jointly continuous in the strengths of the other observations
and in the signal-to-noise ratio of the side channel. -/
theorem continuous_sideOverlapVariance {ν : Measure α} [IsProbabilityMeasure ν] {w : K → α → ℝ}
    {v : ι → α → ℝ} {B : ℝ} (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j))
    (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B) :
    Continuous fun y : (K → ℝ) × ℝ => sideOverlapVariance ν y.1 w v y.2 := by
  simp only [sideOverlapVariance_def]
  refine .div_const ((continuous_quenchedPosterior_sq_sub (ν := ν) (u := Sum.elim w v) (B := B)
    (f := fun ξ x => ∑ j, v j ξ * v j x) (M := ∑ _j : ι, B * B)
    (fun k => by cases k <;> simp [hw, hv]) (fun k x => by cases k <;> simp [hwb, hvb]) ?_
    fun ξ x => ?_).comp (f := fun y : (K → ℝ) × ℝ => Sum.elim y.1 fun _ : ι => √y.2) ?_) _
  · exact Finset.measurable_sum _ fun j _ =>
      ((hv j).comp measurable_fst).mul ((hv j).comp measurable_snd)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact abs_mul_le_mul_of_abs_le (hvb j ξ) (hvb j x)
  · refine continuous_pi fun k => ?_
    cases k
    · simp only [Sum.elim_inl]
      fun_prop
    · simp only [Sum.elim_inr]
      fun_prop

end Interval

/-- If the integral of `f ≥ 0` over `[s, 2 s]` is at most `η ^ 2 / s`, then the integral of `√f` is
at most `η`. -/
private theorem lintegral_sqrt_le_of_intervalIntegral_le {f : ℝ → ℝ} (hc : Continuous f)
    (h0 : ∀ t, 0 ≤ f t) {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (h : ∫ t in s..2 * s, f t ≤ η / s * η) :
    ∫⁻ t in Icc s (2 * s), ENNReal.ofReal (√(f t)) ≤ ENNReal.ofReal η := by
  have hγ : 0 < η / s := by positivity
  have hle (t : ℝ) : √(f t) ≤ (η / s + f t / (η / s)) / 2 := by
    have h1 := Real.sq_sqrt (h0 t)
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have h2 : η / s + f t / (η / s) - √(f t) * 2 = (η / s - √(f t)) ^ 2 / (η / s) := by
      rw [sub_sq, h1]
      field_simp
      ring
    rw [h2]
    positivity
  have hint : IntervalIntegrable (fun t => (η / s + f t / (η / s)) / 2)
      volume s (2 * s) := Continuous.intervalIntegrable (by fun_prop) _ _
  refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hle t)).trans ?_
  rw [← restrict_Ioc_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hint)
    (.of_forall fun t => (Real.sqrt_nonneg _).trans (hle t)),
    ← intervalIntegral.integral_of_le (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := intervalIntegral.integral_div (a := s) (b := 2 * s) (μ := volume) (η / s) f
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by simp) ((hc.div_const _).intervalIntegrable _ _), intervalIntegral.integral_const, h6]
  have h4 : (∫ t in s..2 * s, f t) / (η / s) ≤ η := (div_le_iff₀ hγ).2 (h.trans_eq (mul_comm _ _))
  have h5 : (2 * s - s) • (η / s) = η := by rw [smul_eq_mul]; field_simp; ring
  linarith

/-- The standard deviation version of `exists_forall_intervalIntegral_sq_sideOverlap_le` on the
interval `[s, 2 s]`. -/
private theorem exists_forall_lintegral_sqrt_sideOverlap_two_mul_le (B V : ℝ) {s η : ℝ}
    (hs : 0 < s) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (α K ι : Type*) [MeasurableSpace α]
      [StandardBorelSpace α] [Nonempty α] [Fintype K] [Fintype ι] (ν : Measure α)
      [IsProbabilityMeasure ν] (w : K → α → ℝ) (v : ι → α → ℝ) (b : K → ℝ),
      n₀ ≤ Fintype.card ι → (∀ k, Measurable (w k)) → (∀ j, Measurable (v j)) →
      (∀ k x, |w k x| ≤ B) → (∀ j x, |v j x| ≤ B) →
      (∀ t ∈ Icc (s / 2) (3 * s),
        Var[fun p => separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2;
          ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ V * Fintype.card ι) →
      ∫⁻ t in Icc s (2 * s), ENNReal.ofReal (√(sideOverlapVariance ν b w v t)) ≤
        ENNReal.ofReal η := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_intervalIntegral_sq_sideOverlap_le B V hs
    (show 0 < η / s * η by positivity)
  refine ⟨n₀ + 1, fun α K ι _ _ _ _ _ ν _ w v b hn hw hv hwb hvb hV => ?_⟩
  have h := hn₀ α K ι ν w v b (Nat.le_of_succ_le hn) hw hv hwb hvb hV
  have hn' : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.2 (Nat.lt_of_lt_of_le n₀.succ_pos hn)) 2
  refine lintegral_sqrt_le_of_intervalIntegral_le (f := fun t => sideOverlapVariance ν b w v t)
    ((continuous_sideOverlapVariance hw hv hwb hvb).comp (g := fun y : (K → ℝ) × ℝ =>
      sideOverlapVariance ν y.1 w v y.2) (f := fun t : ℝ => (b, t)) (by fun_prop))
    (sideOverlapVariance_nonneg ν b w v) hs hη ?_
  simp only [sideOverlapVariance_def, intervalIntegral.integral_div]
  exact (div_le_iff₀ hn').2 h

/-- The integral over `[s, 2 ^ m * s]` is at most the sum of the integrals over the intervals
`[2 ^ k * s, 2 ^ (k + 1) * s]`. -/
private theorem setLIntegral_Icc_two_pow_le (f : ℝ → ℝ≥0∞) (s : ℝ) (m : ℕ) :
    ∫⁻ t in Ioc s (2 ^ m * s), f t ≤
      ∑ k ∈ Finset.range m, ∫⁻ t in Icc (2 ^ k * s) (2 * (2 ^ k * s)), f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (lintegral_mono_set (t := Ioc s (2 ^ m * s) ∪ Icc (2 ^ m * s) (2 * (2 ^ m * s)))
      fun t ht => ?_).trans ((lintegral_union_le _ _ _).trans (add_le_add_left ih _))
    rcases le_total t (2 ^ m * s) with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2.trans_eq (by ring)⟩

/-- **Overlap concentration on an interval, uniformly over the models.** Fix a bound `B` of the
features, a function `V` and an interval `[s, T]` with `s > 0`. If the log-partition function of a
channel with `n` side observations has variance at most `V M * n` for signal-to-noise ratios
`t ∈ [0, M]` of the side channel, then the integral over `t ∈ [s, T]` of the standard deviation of
the overlap per observation is at most `η` as soon as `n` is large, for all priors, features and
further observations. -/
theorem exists_forall_lintegral_sqrt_sideOverlap_le (B : ℝ) (V : ℝ → ℝ) {s η : ℝ} (hs : 0 < s)
    (T : ℝ) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (α K ι : Type*) [MeasurableSpace α]
      [StandardBorelSpace α] [Nonempty α] [Fintype K] [Fintype ι] (ν : Measure α)
      [IsProbabilityMeasure ν] (w : K → α → ℝ) (v : ι → α → ℝ) (b : K → ℝ),
      n₀ ≤ Fintype.card ι → (∀ k, Measurable (w k)) → (∀ j, Measurable (v j)) →
      (∀ k x, |w k x| ≤ B) → (∀ j x, |v j x| ≤ B) →
      (∀ M, ∀ t ∈ Icc 0 M,
        Var[fun p => separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2;
          ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ V M * Fintype.card ι) →
      ∫⁻ t in Icc s T, ENNReal.ofReal (√(sideOverlapVariance ν b w v t)) ≤ ENNReal.ofReal η := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / s) one_lt_two
  have hs' (k : ℕ) : 0 < 2 ^ k * s := by positivity
  have hη' : 0 < η / (m + 1) := by positivity
  choose n₀ hn₀ using fun k : ℕ =>
    exists_forall_lintegral_sqrt_sideOverlap_two_mul_le B (V (3 * (2 ^ k * s))) (hs' k) hη'
  refine ⟨(Finset.range m).sup n₀, fun α K ι _ _ _ _ _ ν _ w v b hn hw hv hwb hvb hV => ?_⟩
  rw [← restrict_Ioc_eq_restrict_Icc]
  refine (lintegral_mono_set (Ioc_subset_Ioc_right ((div_lt_iff₀ hs).1 hm).le)).trans
    ((setLIntegral_Icc_two_pow_le _ s m).trans ((Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (η / (m + 1))) fun k hk => ?_).trans ?_))
  · exact hn₀ k α K ι ν w v b ((Finset.le_sup hk).trans hn) hw hv hwb hvb fun t ht =>
      hV _ t ⟨(half_pos (hs' k)).le.trans ht.1, ht.2⟩
  · rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

end ProbabilityTheory
