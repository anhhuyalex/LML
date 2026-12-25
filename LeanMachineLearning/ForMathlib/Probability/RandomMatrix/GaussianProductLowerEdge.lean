/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductEdge

/-!
# The lower spectral edge of a product of Gaussian matrices

Let `ρ` be a probability measure on `[0, ∞)` with bounded support solving the product equation of
`ProbabilityTheory.exists_measure_tendsto_eigenvalues_gaussianProduct`, with all width ratios
`c ℓ < 1`, and let `g B = (1 - 1 / B) ∏_ℓ (1 - c_ℓ B)`. The left edge of `ρ` is the supremum of
`g` over the `B > 1` with `c_ℓ B < 1`.

## Main results

* `ProbabilityTheory.measure_Iio_productEdge_eq_zero`: the edge is at least `g B`.
* `ProbabilityTheory.exists_productEdge_of_measure_Iio_eq_zero`: the edge is at most the supremum.
* `ProbabilityTheory.isGreatest_productEdge_lower`,
  `ProbabilityTheory.isGreatest_productEdge_equalWidth_lower`: the edge at the critical point of
  `g`, and the closed form (3.51), (3.52).

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equations (3.47), (3.51) and (3.52), derived there with
  replicas. The proofs here are not in the thesis.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace ProbabilityTheory

/-- To the left of the mass of `ρ`, the transform `x ↦ ∫ t / (x - t) ∂ρ` is bounded near `x`,
continuous and decreasing. -/
private lemma integral_div_sub_bounds_left {ρ : Measure ℝ} [IsFiniteMeasure ρ] {s R : ℝ}
    (hs : 0 ≤ s) (hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc s R) :
    ContinuousOn (fun x => ∫ t, t / (x - t) ∂ρ) (Set.Iio s)
      ∧ AntitoneOn (fun x => ∫ t, t / (x - t) ∂ρ) (Set.Iio s) := by
  have hle : ∀ x, x < s → ∀ᵐ t ∂ρ, ‖t / (x - t)‖ ≤ R / (s - x) := fun x hx => by
    filter_upwards [hsupp] with t ht
    have h1 : 0 < t - x := by linarith [ht.1]
    have h0 : 0 ≤ t := hs.trans ht.1
    rw [norm_div, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_sub_comm, abs_of_pos h1]
    exact div_le_div₀ (h0.trans ht.2) ht.2 (sub_pos.2 hx) (by linarith [ht.1])
  refine ⟨fun x (hx : x < s) => ?_, fun x (hx : x < s) y (hy : y < s) hxy => ?_⟩
  · obtain ⟨u, hxu, hus⟩ := exists_between hx
    refine (continuousAt_of_dominated (bound := fun _ => R / (s - u))
      (.of_forall fun y => (by fun_prop : Measurable fun t : ℝ => t / (y - t))
        |>.aestronglyMeasurable) ?_ (integrable_const _) ?_).continuousWithinAt
    · filter_upwards [gt_mem_nhds hxu] with y hy
      filter_upwards [hle y (hy.trans hus), hsupp] with t ht ht'
      exact ht.trans (div_le_div_of_nonneg_left (hs.trans (ht'.1.trans ht'.2)) (sub_pos.2 hus)
        (by linarith))
    · filter_upwards [hsupp] with t ht
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (show x - t ≠ 0 by linarith [ht.1])
  · have hi : ∀ w, w < s → Integrable (fun t => t / (w - t)) ρ := fun w hw =>
      .of_bound (by fun_prop : Measurable fun t : ℝ => t / (w - t)).aestronglyMeasurable
        _ (hle w hw)
    refine integral_mono_ae (hi y hy) (hi x hx) ?_
    filter_upwards [hsupp] with t ht
    have h1 : 0 < t - x := by linarith [ht.1]
    have h2 : 0 < t - y := by linarith [ht.1]
    change t / (y - t) ≤ t / (x - t)
    rw [← neg_sub t y, ← neg_sub t x, div_neg, div_neg]
    exact neg_le_neg (div_le_div_of_nonneg_left (hs.trans ht.1) h2 (by linarith))

/-- Off the support and to its left, the equation holds at `x`. -/
private lemma productEdge_eq_of_lt {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {s x : ℝ} (hsupp : ∀ᵐ t ∂ρ, s ≤ t) (hx : x < s) :
    (∫ t, t / (x - t) ∂ρ) ≠ 0 ∧ (1 + (∫ t, t / (x - t) ∂ρ)⁻¹)
      * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * ∫ t, t / (x - t) ∂ρ) = x := by
  refine productEdge_eq_of_dist_le h0 L hc h (sub_pos.2 hx) ?_
  filter_upwards [hsupp] with t ht
  exact le_trans (by linarith) (le_abs_self _)

/-- For `x < 0`, `∫ t / (x - t) ∂ρ` is at least `-ρ (0, ∞)` and within `-x / ∏ (1 - c ℓ)` of
`-1`. -/
private lemma integral_div_sub_bounds_near_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hc1 : ∀ ℓ < L, c ℓ < 1)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam) :
    ∀ x < 0, -(ρ.real (Set.Ioi 0)) ≤ ∫ t, t / (x - t) ∂ρ
      ∧ |(∫ t, t / (x - t) ∂ρ) + 1| ≤ -x / ∏ ℓ ∈ Finset.range L, (1 - c ℓ) := by
  intro x hx
  set K := ∏ ℓ ∈ Finset.range L, (1 - c ℓ) with hK
  have hK0 : 0 < K := Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hc1 ℓ (Finset.mem_range.1 hℓ))
  set A := ∫ t, t / (x - t) ∂ρ with hA
  have hpt : ∀ᵐ t ∂ρ, ‖t / (x - t)‖ ≤ (Set.Ioi 0).indicator (fun _ => (1 : ℝ)) t := by
    filter_upwards [h0] with t ht
    rcases ht.lt_or_eq with ht0 | rfl
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht0), norm_div,
        Real.norm_of_nonneg ht, Real.norm_eq_abs, abs_of_neg (by linarith)]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    · simp
  have hAle : |A| ≤ ρ.real (Set.Ioi 0) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const 1).indicator measurableSet_Ioi)
      hpt).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
  have hA1 : |A| ≤ 1 := hAle.trans measureReal_le_one
  have hA0 : A ≤ 0 := integral_nonpos_of_ae (by
    filter_upwards [h0] with t ht
    exact div_nonpos_of_nonneg_of_nonpos ht (by linarith))
  obtain ⟨hne, heq⟩ := productEdge_eq_of_lt h0 L hc h h0 hx
  rw [← hA] at hne heq
  refine ⟨neg_le_of_abs_le hAle, ?_⟩
  have hprod : K ≤ ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A) := by
    refine Finset.prod_le_prod₀ (fun ℓ hℓ => (sub_pos.2 (hc1 ℓ (Finset.mem_range.1 hℓ))).le)
      fun ℓ hℓ => ?_
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hA1) (hc ℓ (Finset.mem_range.1 hℓ))
    linarith
  set Q := ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A)
  have e : (A + 1) * Q = A * x := by
    rw [← heq]
    field_simp
  rw [le_div_iff₀ hK0]
  refine (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (hK0.trans_le hprod), ← abs_mul, e, abs_mul, abs_of_neg hx]
  exact mul_le_of_le_one_left (by linarith) hA1

/-- **No mass near zero** when every width ratio is below `1`. -/
private lemma exists_pos_measure_Iio_eq_zero_of_productEquation {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hc1 : ∀ ℓ < L, c ℓ < 1)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam) :
    Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] 0) (𝓝 (-1)) ∧ ρ (Set.Iic 0) = 0 := by
  set K := ∏ ℓ ∈ Finset.range L, (1 - c ℓ) with hK
  have hK0 : 0 < K := Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hc1 ℓ (Finset.mem_range.1 hℓ))
  have hbound := integral_div_sub_bounds_near_zero h0 L hc hc1 h
  rw [← hK] at hbound
  have hlim : Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] 0) (𝓝 (-1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun x : ℝ => -x / K) (𝓝[<] 0) (𝓝 0) := by
      have hc' : Continuous fun x : ℝ => -x / K := by fun_prop
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [sub_neg_eq_add]
    exact (hbound x hx).2
  refine ⟨hlim, ?_⟩
  have h1 : (1 : ℝ) ≤ ρ.real (Set.Ioi 0) := by
    have := le_of_tendsto (x := 𝓝[<] (0 : ℝ)) hlim.neg (b := ρ.real (Set.Ioi 0)) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      linarith [(hbound x hx).1])
    rwa [neg_neg] at this
  rw [← Set.compl_Ioi, prob_compl_eq_zero_iff measurableSet_Ioi]
  have h2 := le_antisymm measureReal_le_one h1
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h2

/-- The transform of the reflection of `t ρ(dt)`. -/
private lemma integral_inv_sub_map_neg_withDensity {ρ : Measure ℝ} (h0 : ∀ᵐ t ∂ρ, 0 ≤ t)
    (y : ℝ) : ∫ u, (y - u)⁻¹ ∂((ρ.withDensity fun t => ENNReal.ofReal t).map fun t => -t)
      = -∫ t, t / (-y - t) ∂ρ := by
  rw [integral_map (by fun_prop)
    (by fun_prop : Measurable fun u : ℝ => (y - u)⁻¹).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h0] with t ht
  rw [ENNReal.toReal_ofReal ht, smul_eq_mul, ← div_neg, neg_sub, sub_neg_eq_add,
    sub_neg_eq_add, add_comm, div_eq_mul_inv, add_comm]

/-- **The left edge of a measure through the edge function.** Let `ρ` live on `[s, R]` with
`ρ {0} = 0`, and let `A x = ∫ t / (x - t) ∂ρ` tend to `Q` at `s-`, where `-f (-A x) = -x`. If the
edge function has a nonzero derivative at `Q`, then `ρ` gives no mass to `(-∞, a)` for some
`a > s`. -/
private lemma exists_lt_measure_Iio_eq_zero_of_productEdge {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (h00 : ρ (Set.Iic 0) = 0) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {s R Q : ℝ} (hs : ρ (Set.Iio s) = 0) (hR : ρ (Set.Ioi R) = 0)
    (hQ : Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] s) (𝓝 Q)) (hQ0 : Q ≠ 0) {d : ℂ}
    (hd : d ≠ 0) (hderiv : HasStrictDerivAt
      (fun w : ℂ => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + (c ℓ : ℂ) * w)) d (Q : ℂ)) :
    ∃ a, s < a ∧ ρ (Set.Iio a) = 0 := by
  have hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc s R := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs, measure_eq_zero_iff_ae_notMem.1 hR]
      with t ht ht'
    exact ⟨not_lt.1 ht, not_lt.1 ht'⟩
  set ρt := ρ.withDensity fun t => ENNReal.ofReal t with hρt
  have : IsFiniteMeasure ρt := isFiniteMeasure_withDensity_ofReal
    (Integrable.of_bound (C := R) (by fun_prop) (by
      filter_upwards [h0, hsupp] with t ht ht'
      rw [Real.norm_of_nonneg ht]; exact ht'.2)).hasFiniteIntegral
  set ν := ρt.map (fun t => -t) with hν
  have hνt : ∀ y : ℝ, ∫ u, (y - u)⁻¹ ∂ν = -∫ t, t / (-y - t) ∂ρ :=
    integral_inv_sub_map_neg_withDensity h0
  set f : ℂ → ℂ := fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + (c ℓ : ℂ) * w) with hf
  set F : ℂ → ℂ := fun w => -f (-w) with hF
  have hFd : HasStrictDerivAt F d ((-Q : ℝ) : ℂ) := by
    have h1 : HasStrictDerivAt f d (-((-Q : ℝ) : ℂ)) := by
      rw [show -((-Q : ℝ) : ℂ) = (Q : ℂ) by push_cast; ring]
      exact hderiv
    exact ((h1.comp _ (hasStrictDerivAt_neg _)).neg).congr_deriv (by ring)
  have hFan : AnalyticAt ℂ F ((-Q : ℝ) : ℂ) := by
    have h1 : -((-Q : ℝ) : ℂ) ≠ 0 := by simpa using hQ0
    have h2 : AnalyticAt ℂ f (-((-Q : ℝ) : ℂ)) :=
      analyticAt_productEdge L (fun ℓ => (c ℓ : ℂ)) h1
    exact (h2.comp analyticAt_id.neg).neg
  have hνs : ν (Set.Ioi (-s)) = 0 := by
    rw [hν, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    refine withDensity_absolutelyContinuous _ _ (measure_mono_null (fun t ht => ?_) hs)
    exact neg_lt_neg_iff.1 ht
  obtain ⟨a, ha, hνa⟩ := exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero (ν := ν) (s := -s)
    (P := -Q) hνs hFan (by rwa [hFd.hasDerivAt.deriv])
    (.of_forall fun z => by simp [hF, hf, map_prod]) (by
      simpa only [hνt, Function.comp_def] using (hQ.comp (tendsto_neg_nhdsGT_neg (a := s))).neg) (by
      filter_upwards [self_mem_nhdsWithin] with y (hy : -s < y)
      have heq := (productEdge_eq_of_lt h0 L hc h (hsupp.mono fun _ ht => ht.1)
        (neg_lt.1 hy)).2
      have heq' := congrArg (fun r : ℝ => -(r : ℂ)) heq
      push_cast at heq'
      rw [hνt]
      simp only [hF, hf]
      push_cast
      rw [neg_neg]
      simpa using heq')
  refine ⟨-a, by linarith, ?_⟩
  rw [hν, Measure.map_apply (by fun_prop) measurableSet_Ioi, hρt,
    withDensity_apply_eq_zero (by fun_prop)] at hνa
  refine measure_mono_null (fun t (ht : t < -a) => ?_) (measure_union_null h00 hνa)
  rcases le_or_gt t 0 with ht0 | ht0
  · exact .inl ht0
  · exact .inr ⟨(ENNReal.ofReal_pos.2 ht0).ne', show a < -t by linarith⟩

/-- On `[-B, -1)`, if `f (-B)` exceeds `f Q`, the derivative of the edge function at `Q` is
negative. -/
private lemma productEdge_logDeriv_neg (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {B Q : ℝ} (hcB : ∀ ℓ < L, c ℓ * B < 1) (hQB : -B < Q) (hQ1 : Q < -1)
    (hlt : (1 + Q⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * Q)
      < (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B)) :
    (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * Q)) - (Q * (1 + Q))⁻¹ < 0 := by
  have hcpos : ∀ A : ℝ, -B ≤ A → ∀ ℓ < L, 0 < 1 + c ℓ * A := fun A hA ℓ hℓ => by
    have := mul_le_mul_of_nonneg_left hA (hc ℓ hℓ)
    have := hcB ℓ hℓ
    linarith
  by_contra hd
  have hf : ∀ A ∈ Set.Icc (-B) Q, HasDerivAt
      (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)) _ A := fun A hA =>
    (hasStrictDerivAt_productEdge L c (show A ≠ 0 by linarith [hA.2])
      (show 1 + A ≠ 0 by linarith [hA.2]) fun ℓ hℓ => (hcpos A hA.1 ℓ hℓ).ne').hasDerivAt
  have hmono : StrictMonoOn (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w))
      (Set.Icc (-B) Q) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun A hA => (hf A hA).continuousAt.continuousWithinAt) fun A hA => ?_
    rw [interior_Icc] at hA
    have hA1 : A < -1 := hA.2.trans hQ1
    rw [(hf A (Set.Ioo_subset_Icc_self hA)).deriv]
    have h1 : -1 < A⁻¹ := by
      rw [show (-1 : ℝ) = (-1 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv_of_neg (by norm_num) (by linarith)).2 hA1
    refine mul_pos (mul_pos (by linarith) (Finset.prod_pos fun ℓ hℓ =>
      hcpos A hA.1.le ℓ (Finset.mem_range.1 hℓ))) (pos_of_mul_neg_right ?_ (by linarith : A ≤ 0))
    refine (mul_logDeriv_productEdge_lt L hc hA.2 (by linarith) (by linarith)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (hcpos A hA.1.le)).trans_le ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (not_lt.1 hd)
  have := hmono (Set.left_mem_Icc.2 hQB.le) (Set.right_mem_Icc.2 hQB.le) hQB
  simp only [inv_neg, mul_neg, ← sub_eq_add_neg] at this
  exact (this.trans hlt).false

/-- Below the value `f (-B)`, the transform `∫ t / (x - t) ∂ρ` stays above `-B` and tends to a
limit `Q` at `s-` with `f Q = s`. -/
private lemma exists_tendsto_productEdge_left {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    (hA0 : Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] 0) (𝓝 (-1)))
    {s R B : ℝ} (hs0 : 0 < s) (hs : ρ (Set.Iio s) = 0) (hR : ρ (Set.Ioi R) = 0) (hB : 1 < B)
    (hlt : s < (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B)) :
    ∃ Q : ℝ, -B < Q ∧ Q ≤ -1 ∧ Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] s) (𝓝 Q)
      ∧ (1 + Q⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * Q) = s := by
  set p : ℝ → ℝ := fun x => ∫ t, t / (x - t) ∂ρ with hp
  have hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc s R := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs, measure_eq_zero_iff_ae_notMem.1 hR]
      with t ht ht'
    exact ⟨not_lt.1 ht, not_lt.1 ht'⟩
  obtain ⟨hcont, hanti⟩ := integral_div_sub_bounds_left hs0.le hsupp
  have hsol : ∀ x, x < s → (1 + (p x)⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * p x) = x :=
    fun x hx => (productEdge_eq_of_lt h0 L hc h (hsupp.mono fun _ ht => ht.1) hx).2
  have hp0 : p 0 = -1 := tendsto_nhds_unique
    ((hcont.continuousAt (Iio_mem_nhds hs0)).tendsto.mono_left nhdsWithin_le_nhds) hA0
  have hfB : (1 + (-B)⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * -B)
      = (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B) := by
    simp only [inv_neg, mul_neg, ← sub_eq_add_neg]
  have habove : ∀ x, 0 ≤ x → x < s → -B < p x := fun x hx0 hx => by
    by_contra hge
    obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' hx0
      (hcont.mono fun w hw => hw.2.trans_lt hx) ⟨not_lt.1 hge,
          by change -B ≤ p 0; rw [hp0]; linarith⟩
    have hzs := hz.2.trans_lt hx
    have := hsol z hzs
    change p z = -B at hpz
    rw [hpz, hfB] at this
    linarith
  have hbdd : BddBelow (p '' Set.Iio s) := by
    refine ⟨-B, Set.forall_mem_image.2 fun x (hx : x < s) => ?_⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · exact (habove x hx0 hx).le
    · exact (habove 0 le_rfl hs0).le.trans (hanti hx hs0 hx0.le)
  have hQ := hanti.tendsto_nhdsLT hbdd
  set Q := sInf (p '' Set.Iio s)
  have hQ1 : Q ≤ -1 := hp0 ▸ csInf_le hbdd ⟨0, hs0, rfl⟩
  have hQB : -B ≤ Q := by
    refine ge_of_tendsto hQ ?_
    filter_upwards [Ioo_mem_nhdsLT hs0] with x hx
    exact (habove x hx.1.le hx.2).le
  have hfQ : (1 + Q⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * Q) = s := by
    have hf : ContinuousAt (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)) Q :=
      (continuousAt_const.add (continuousAt_inv₀ (by linarith))).mul
        (by fun_prop : Continuous fun w => ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)).continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hQ)
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hsol x hx
  refine ⟨Q, hQB.lt_of_ne fun e => ?_, hQ1, hQ, hfQ⟩
  rw [← e, hfB] at hfQ
  linarith

/-- The mass of `ρ` cannot start below a value `f (-B)` of the edge function. -/
private lemma exists_lt_measure_Iio_eq_zero_of_productEdge_lt {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (h00 : ρ (Set.Iic 0) = 0) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    (hA0 : Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] 0) (𝓝 (-1)))
    {s R B : ℝ} (hs0 : 0 ≤ s) (hs : ρ (Set.Iio s) = 0) (hR : ρ (Set.Ioi R) = 0) (hB : 1 < B)
    (hcB : ∀ ℓ < L, c ℓ * B < 1)
    (hlt : s < (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B)) :
    ∃ a, s < a ∧ ρ (Set.Iio a) = 0 := by
  have hcpos : ∀ A : ℝ, -B ≤ A → ∀ ℓ < L, 0 < 1 + c ℓ * A := fun A hA ℓ hℓ => by
    have := mul_le_mul_of_nonneg_left hA (hc ℓ hℓ)
    have := hcB ℓ hℓ
    linarith
  obtain ⟨Q, hQB, hQ1, hQ, hfQ⟩ : ∃ Q : ℝ, -B < Q ∧ Q ≤ -1
      ∧ Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[<] s) (𝓝 Q)
      ∧ (1 + Q⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * Q) = s := by
    rcases hs0.lt_or_eq with hs0' | rfl
    · exact exists_tendsto_productEdge_left h0 L hc h hA0 hs0' hs hR hB hlt
    · exact ⟨-1, by linarith, le_rfl, hA0, by simp⟩
  have hQ0 : Q ≠ 0 := by linarith
  obtain ⟨d, hd, hderiv⟩ : ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt
      (fun w : ℂ => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + (c ℓ : ℂ) * w)) d (Q : ℂ) := by
    rcases hQ1.lt_or_eq with hQ1 | rfl
    · have hdr := productEdge_logDeriv_neg L hc hcB hQB hQ1 (hfQ ▸ hlt)
      have hf0 : (1 + Q⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * Q) ≠ 0 := by
        refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun ℓ hℓ =>
          (hcpos Q hQB.le ℓ (Finset.mem_range.1 hℓ)).ne')
        have : -1 < Q⁻¹ := by
          rw [show (-1 : ℝ) = (-1 : ℝ)⁻¹ by norm_num]
          exact (inv_lt_inv_of_neg (by norm_num) (by linarith)).2 hQ1
        linarith
      refine ⟨_, ?_, hasStrictDerivAt_productEdge L (fun ℓ => (c ℓ : ℂ)) (z := (Q : ℂ))
        (mod_cast hQ0) (mod_cast (show (1 + Q : ℝ) ≠ 0 by linarith))
        (fun ℓ hℓ => mod_cast (hcpos Q hQB.le ℓ hℓ).ne')⟩
      exact_mod_cast mul_ne_zero hf0 hdr.ne
    · have h1 := (hasStrictDerivAt_inv (x := (-1 : ℂ)) (by norm_num)).const_add 1
      have h2 : HasStrictDerivAt (fun w : ℂ => ∏ ℓ ∈ Finset.range L, (1 + (c ℓ : ℂ) * w)) _ (-1) :=
        HasStrictDerivAt.fun_finsetProd fun ℓ _ =>
          ((hasStrictDerivAt_id (-1 : ℂ)).const_mul (c ℓ : ℂ)).const_add 1
      refine ⟨-∏ ℓ ∈ Finset.range L, (1 - (c ℓ : ℂ)), neg_ne_zero.2
        (Finset.prod_ne_zero_iff.2 fun ℓ hℓ => ?_), ?_⟩
      · have := hcpos (-1) (by linarith) ℓ (Finset.mem_range.1 hℓ)
        exact_mod_cast (show (1 - c ℓ : ℝ) ≠ 0 by linarith)
      · push_cast
        refine (h1.mul h2).congr_deriv ?_
        simp [sub_eq_add_neg]
  exact exists_lt_measure_Iio_eq_zero_of_productEdge h0 h00 L hc h hs hR hQ hQ0 hd hderiv

/-- **The lower edge of the limit law**, thesis (3.52): if every width ratio is below `1`, then
`ρ` gives no mass below `f (-B)`, that is below `(1 - 1 / B) ∏ (1 - c ℓ * B)`, for any `B > 1`
with `c ℓ * B < 1`. -/
theorem measure_Iio_productEdge_eq_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) {B : ℝ} (hB : 1 < B) (hcB : ∀ ℓ < L, c ℓ * B < 1) :
    ρ (Set.Iio ((1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B))) = 0 := by
  set g := (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B) with hg
  have hc1 : ∀ ℓ < L, c ℓ < 1 := fun ℓ hℓ =>
    (le_mul_of_one_le_right (hc ℓ hℓ) hB.le).trans_lt (hcB ℓ hℓ)
  obtain ⟨hA0, h00⟩ := exists_pos_measure_Iio_eq_zero_of_productEquation h0 L hc hc1 h
  set S : Set ℝ := {x | 0 ≤ x ∧ ρ (Set.Iio x) = 0} with hS
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, measure_mono_null Set.Iio_subset_Iic_self h00⟩
  have hbdd : BddAbove S := by
    refine ⟨max R 0, fun x hx => not_lt.1 fun hlt => ?_⟩
    have : ρ Set.univ = 0 := measure_mono_null (fun t _ => ?_)
      (measure_union_null hx.2 (measure_mono_null (Set.Ioi_subset_Ioi (le_max_left R 0)) hR))
    · simp at this
    rcases lt_or_ge t x with ht | ht
    · exact .inl ht
    · exact .inr (hlt.trans_le ht)
  set s := sSup S with hs
  have hs0 : 0 ≤ s := le_csSup hbdd h0S
  have hsS : ρ (Set.Iio s) = 0 := by
    obtain ⟨u, hu, hus, huS⟩ := exists_seq_tendsto_sSup ⟨0, h0S⟩ hbdd
    refine measure_mono_null (fun t (ht : t < s) => ?_) (measure_iUnion_null fun n => (huS n).2)
    obtain ⟨n, hn⟩ := (hus.eventually_const_lt ht).exists
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  refine measure_mono_null (Set.Iio_subset_Iio (not_lt.1 fun hlt => ?_)) hsS
  obtain ⟨a, hsa, ha⟩ := exists_lt_measure_Iio_eq_zero_of_productEdge_lt h0 h00 L hc h hA0 hs0
    hsS hR hB hcB hlt
  exact hsa.not_ge (le_csSup hbdd ⟨hs0.trans hsa.le, ha⟩)

/-- **Before the support, a positive spectral argument is a value of the edge function.** If
every width ratio is below `1` and `ρ` gives no mass to `(-∞, x)`, then every `y ∈ (0, x)` is
`(1 - 1 / B) ∏ (1 - c ℓ * B)` for some `B > 1` with `c ℓ * B < 1`. Hence the lower edge of the
support is the supremum of this function, thesis (3.52). -/
theorem exists_productEdge_of_measure_Iio_eq_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (hc1 : ∀ ℓ < L, c ℓ < 1)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) {x y : ℝ} (hx : ρ (Set.Iio x) = 0) (hy0 : 0 < y)
    (hyx : y < x) :
    ∃ B : ℝ, 1 < B ∧ (∀ ℓ < L, c ℓ * B < 1)
      ∧ y = (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B) := by
  obtain ⟨hA0, -⟩ := exists_pos_measure_Iio_eq_zero_of_productEquation h0 L hc hc1 h
  set p : ℝ → ℝ := fun z => ∫ t, t / (z - t) ∂ρ with hp
  have hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc x R := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx, measure_eq_zero_iff_ae_notMem.1 hR]
      with t ht ht'
    exact ⟨not_lt.1 ht, not_lt.1 ht'⟩
  have hx0 : 0 < x := hy0.trans hyx
  obtain ⟨hcont, -⟩ := integral_div_sub_bounds_left hx0.le hsupp
  have hsol : ∀ z, z < x → p z ≠ 0 ∧ (1 + (p z)⁻¹)
      * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * p z) = z := fun z hz =>
    productEdge_eq_of_lt h0 L hc h (hsupp.mono fun _ ht => ht.1) hz
  have hp0 : p 0 = -1 := tendsto_nhds_unique
    ((hcont.continuousAt (Iio_mem_nhds hx0)).tendsto.mono_left nhdsWithin_le_nhds) hA0
  have hfac : ∀ ℓ < L, 0 < 1 + c ℓ * p y := fun ℓ hℓ => by
    by_contra hle
    have hg : ContinuousOn (fun z => 1 + c ℓ * p z) (Set.Icc 0 y) :=
      continuousOn_const.add (continuousOn_const.mul
        (hcont.mono fun z hz => hz.2.trans_lt hyx))
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hy0.le hg
      ⟨not_lt.1 hle, by rw [hp0]; linarith [hc1 ℓ hℓ]⟩
    have hz0 : 0 < z := hz.1.lt_of_ne fun e => by
      change 1 + c ℓ * p z = 0 at hgz
      rw [← e, hp0] at hgz; linarith [hc1 ℓ hℓ]
    have := (hsol z (hz.2.trans_lt hyx)).2
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hℓ) hgz, mul_zero] at this
    exact hz0.ne this
  obtain ⟨hne, heq⟩ := hsol y hyx
  have hneg : p y < 0 := lt_of_le_of_ne (integral_nonpos_of_ae (by
    filter_upwards [hsupp] with t ht
    exact div_nonpos_of_nonneg_of_nonpos (hx0.le.trans ht.1) (by linarith [ht.1]))) hne
  have h1 : 0 < 1 + (p y)⁻¹ := by
    refine pos_of_mul_pos_left (heq.symm ▸ hy0) (Finset.prod_nonneg fun ℓ hℓ => ?_)
    exact (hfac ℓ (Finset.mem_range.1 hℓ)).le
  have hlt : p y < -1 := by
    have h2 := mul_neg_of_neg_of_pos hneg h1
    rw [mul_add, mul_one, mul_inv_cancel₀ hne] at h2
    linarith
  refine ⟨-p y, by linarith, fun ℓ hℓ => by linarith [hfac ℓ hℓ], ?_⟩
  simp only [inv_neg, mul_neg, sub_neg_eq_add]
  exact heq.symm

/-- Below `-1` the derivative of the edge function is a positive multiple of its logarithmic
derivative. -/
private lemma exists_hasDerivAt_productEdge_of_lt_neg_one (L : ℕ) {c : ℕ → ℝ} {A : ℝ}
    (hA : A < -1) (hcA : ∀ ℓ < L, 0 < 1 + c ℓ * A) :
    ∃ K : ℝ, 0 < K ∧ HasDerivAt (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w))
      (K * ((∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * A)) - (A * (1 + A))⁻¹)) A := by
  have hinv : -1 < A⁻¹ := by
    rw [show (-1 : ℝ) = (-1 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv_of_neg (by norm_num) (by linarith)).2 hA
  exact ⟨_, mul_pos (by linarith) (Finset.prod_pos fun ℓ hℓ => hcA ℓ (Finset.mem_range.1 hℓ)),
    (hasStrictDerivAt_productEdge L c (show A ≠ 0 by linarith)
      (show 1 + A ≠ 0 by linarith) fun ℓ hℓ => (hcA ℓ hℓ).ne').hasDerivAt⟩

/-- The edge function increases up to a critical point `-B < -1` and decreases after it. -/
private lemma strictMonoOn_strictAntiOn_productEdge (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {a B b : ℝ} (hB : 1 < B) (hb : b < -1) (hcB : ∀ ℓ < L, 0 < 1 + c ℓ * -B)
    (hca : ∀ ℓ < L, 0 < 1 + c ℓ * a)
    (hd : (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * -B)) - (-B * (1 + -B))⁻¹ = 0) :
    StrictMonoOn (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)) (Set.Icc a (-B))
      ∧ StrictAntiOn (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w))
        (Set.Icc (-B) b) := by
  have hpos : ∀ A' A : ℝ, A' ≤ A → (∀ ℓ < L, 0 < 1 + c ℓ * A') → ∀ ℓ < L, 0 < 1 + c ℓ * A :=
    fun A' A h hA' ℓ hℓ => by
      have := mul_le_mul_of_nonneg_left h (hc ℓ hℓ)
      have := hA' ℓ hℓ
      linarith
  have hcont : ∀ x y : ℝ, y < -1 → (∀ ℓ < L, 0 < 1 + c ℓ * x) →
      ContinuousOn (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)) (Set.Icc x y) :=
    fun x y hy hx A hA => by
      obtain ⟨K, -, hK⟩ := exists_hasDerivAt_productEdge_of_lt_neg_one L (hA.2.trans_lt hy)
        (hpos x A hA.1 hx)
      exact hK.continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont a (-B) (by linarith) hca)
    fun A hA => ?_, strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont (-B) b hb hcB)
    fun A hA => ?_⟩
  · rw [interior_Icc] at hA
    have hA1 : A < -1 := by linarith [hA.2]
    have hcA := hpos a A hA.1.le hca
    obtain ⟨K, hK0, hK⟩ := exists_hasDerivAt_productEdge_of_lt_neg_one L hA1 hcA
    rw [hK.deriv]
    refine mul_pos hK0 (pos_of_mul_neg_right ?_ (by linarith : A ≤ 0))
    have := mul_logDeriv_productEdge_lt L hc (show A < -B from hA.2) (show A ≠ 0 by linarith)
      (show -B ≠ 0 by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hcA
    rwa [hd, mul_zero] at this
  · rw [interior_Icc] at hA
    have hA1 : A < -1 := hA.2.trans hb
    obtain ⟨K, hK0, hK⟩ := exists_hasDerivAt_productEdge_of_lt_neg_one L hA1
      (hpos (-B) A hA.1.le hcB)
    rw [hK.deriv]
    refine mul_neg_of_pos_of_neg hK0 (neg_of_mul_pos_right ?_ (by linarith : A ≤ 0))
    have := mul_logDeriv_productEdge_lt L hc (show -B < A from hA.1) (show -B ≠ 0 by linarith)
      (show A ≠ 0 by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hcB
    rwa [hd, mul_zero] at this

/-- At a critical point `-B` of the edge function, `g` is maximal. -/
private lemma productEdge_le_of_criticalPoint (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {B B' : ℝ} (hB : 1 < B) (hcB : ∀ ℓ < L, c ℓ * B < 1) (hB' : 1 < B')
    (hcB' : ∀ ℓ < L, c ℓ * B' < 1)
    (hcrit : ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * B) = (B * (B - 1))⁻¹) :
    (1 - B'⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B')
      ≤ (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B) := by
  have hd : (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * -B)) - (-B * (1 + -B))⁻¹ = 0 := by
    rw [show -B * (1 + -B) = B * (B - 1) by ring]
    simp only [mul_neg, ← sub_eq_add_neg]
    exact sub_eq_zero.2 hcrit
  have hfA : ∀ b : ℝ, (1 + (-b)⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * -b)
      = (1 - b⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * b) := fun b => by
    simp only [inv_neg, mul_neg, ← sub_eq_add_neg]
  have hpos : ∀ b : ℝ, (∀ ℓ < L, c ℓ * b < 1) → ∀ ℓ < L, 0 < 1 + c ℓ * -b :=
    fun b hb ℓ hℓ => by rw [mul_neg, ← sub_eq_add_neg]; exact sub_pos.2 (hb ℓ hℓ)
  obtain ⟨hmono, hanti⟩ := strictMonoOn_strictAntiOn_productEdge L hc (a := -B') (b := -B') hB
    (by linarith) (hpos B hcB) (hpos B' hcB') hd
  rw [← hfA, ← hfA]
  rcases lt_trichotomy B' B with h | rfl | h
  · exact (hanti (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
      (neg_lt_neg h)).le
  · exact le_rfl
  · exact (hmono (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
      (neg_lt_neg h)).le

/-- **The lower edge at the critical point**, thesis (3.47) and (3.48) for the minimum
eigenvalue: if every `c ℓ < 1` and `B > 1` solves `∑ c ℓ / (1 - c ℓ B) = 1 / (B (B - 1))` with
`c ℓ * B < 1`, the left edge of the limit law is `g B`. -/
theorem isGreatest_productEdge_lower {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) {B : ℝ} (hB : 1 < B) (hcB : ∀ ℓ < L, c ℓ * B < 1)
    (hcrit : ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * B) = (B * (B - 1))⁻¹) :
    IsGreatest {x | ρ (Set.Iio x) = 0}
      ((1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B)) := by
  have hc1 : ∀ ℓ < L, c ℓ < 1 := fun ℓ hℓ =>
    (le_mul_of_one_le_right (hc ℓ hℓ) hB.le).trans_lt (hcB ℓ hℓ)
  refine ⟨measure_Iio_productEdge_eq_zero h0 L hc h hR hB hcB, fun x hx => ?_⟩
  have hg : 0 < (1 - B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * B) :=
    mul_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hB))
      (Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hcB ℓ (Finset.mem_range.1 hℓ)))
  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hy0.trans hg.le
  obtain ⟨B', hB', hcB', rfl⟩ :=
    exists_productEdge_of_measure_Iio_eq_zero h0 L hc hc1 h hR hx hy0 hy
  exact productEdge_le_of_criticalPoint L hc hB hcB hB' hcB' hcrit

/-- **The lower edge for equal widths**, thesis (3.51) and (3.52): with `n₀ / n_ℓ → 1 / α`,
`α > 1`, for all `L ≥ 1` layers and `B = (√(4 L α + (L - 1)²) + (L - 1)) / (2 L)`, the left edge
is `(α - B) / (α + (L - 1) B) * (1 - B / α) ^ L`. -/
theorem isGreatest_productEdge_equalWidth_lower {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) {L : ℕ} (hL : L ≠ 0) {α B : ℝ} (hα : 1 < α)
    (hBdef : B = (√(4 * L * α + (L - 1) ^ 2) + (L - 1)) / (2 * L))
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, α⁻¹ * m < 1) →
      lam * m = (1 - m) * ∏ _ℓ ∈ Finset.range L, (1 - α⁻¹ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) :
    IsGreatest {x | ρ (Set.Iio x) = 0}
      ((α - B) / (α + (L - 1) * B) * (1 - B / α) ^ L) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hα0 : 0 < α := one_pos.trans hα
  have hsq : √(4 * L * α + (L - 1) ^ 2) ^ 2 = 4 * L * α + (L - 1) ^ 2 :=
    Real.sq_sqrt (by positivity)
  -- the quadratic equation (3.51) solves
  have hquad : L * B ^ 2 - (L - 1) * B - α = 0 := by
    have e : 2 * L * B - (L - 1) = √(4 * L * α + (L - 1) ^ 2) := by
      rw [hBdef]; field_simp; ring
    have := congrArg (· ^ 2) e
    simp only [hsq] at this
    refine mul_left_cancel₀ (show (4 * L : ℝ) ≠ 0 by positivity) ?_
    linear_combination this
  have hB0 : 0 < B := by
    rw [hBdef]
    have : 0 < √(4 * L * α + (L - 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
    exact div_pos (by linarith) (by positivity)
  have hB : 1 < B := by
    by_contra hle
    have h1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hB0.le) (sub_nonneg.2
      (not_lt.1 hle))
    nlinarith
  have hBα : B < α := by
    have hL0 : (0 : ℝ) < L := by linarith
    nlinarith [mul_pos (mul_pos hL0 hB0) (sub_pos.2 hB)]
  have hcB : ∀ ℓ < L, α⁻¹ * B < 1 := fun _ _ => by
    rwa [inv_mul_eq_div, div_lt_one hα0]
  have hden : α + (L - 1) * B = L * B ^ 2 := by linear_combination -hquad
  have e : (1 - B⁻¹) * ∏ _ℓ ∈ Finset.range L, (1 - α⁻¹ * B)
      = (α - B) / (α + (L - 1) * B) * (1 - B / α) ^ L := by
    rw [Finset.prod_const, Finset.card_range, inv_mul_eq_div, hden]
    congr 1
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hquad
  rw [← e]
  refine isGreatest_productEdge_lower h0 L (fun _ _ => (inv_pos.2 hα0).le) h hR hB hcB ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : α - B ≠ 0 := (sub_pos.2 hBα).ne'
  have h2 : B - 1 ≠ 0 := (sub_pos.2 hB).ne'
  field_simp
  linear_combination hquad

end ProbabilityTheory
