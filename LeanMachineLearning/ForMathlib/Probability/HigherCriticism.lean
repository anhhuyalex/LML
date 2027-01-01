/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Statistics.Samples.EmpiricalCdf
import LeanMachineLearning.ForMathlib.Probability.Concentration.NormalizedNestedDeviation
import LeanMachineLearning.ForMathlib.Topology.Order.CountableSubfamilySup
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The mean of the higher criticism statistic

For `n` independent uniform points with empirical distribution function `F_n`, the higher criticism
statistic is the supremum of `√n |F_n s - s| / √(s (1 - s))` over `s ∈ [1/√n, 1 - 1/√n]`. Its mean
is at most `6 + √(2 (1 + 12 b) L) + b L / 3` with `b = √(2 / √n)` and `L = log (2 (log₂ √n + 1))`,
so that the leading term is `√(2 log log n)`. The bound follows from the bound for normalized
deviations over nested sets and holds for every law and every interval of thresholds at which the
distribution function lies in `[a, 1 - a]`.

An additive term is necessary: for `n = 5` the mean is larger than `√(2 log log n)`.

## Main results

* `ProbabilityTheory.integrable_iSup_sqrt_mul_abs_empiricalCdf_sub_cdf_div_sqrt`,
  `ProbabilityTheory.integral_iSup_sqrt_mul_abs_empiricalCdf_sub_cdf_div_sqrt_le`: the normalized
  deviation of the empirical distribution function, for any law.
* `ProbabilityTheory.integral_iSup_higherCriticism_le`: the uniform law.
* `ProbabilityTheory.sqrt_two_mul_log_log_five_lt_integral_iSup_higherCriticism`: the mean is not at
  most `√(2 log log n)` for `n = 5`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.40.
-/

public section

open MeasureTheory Set TauCeti Real
open scoped NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {P : Measure ℝ} {a : ℝ}

/-- The normalized deviation of the empirical distribution function in terms of the intervals
`(-∞, t]`. -/
private lemma abs_sum_indicator_Iic_div_sqrt_eq [IsProbabilityMeasure P] (x : ι → ℝ) (t : ℝ) :
    |∑ i, ((Iic t).indicator 1 (x i) - P.real (Iic t))| /
        √(Fintype.card ι * (P.real (Iic t) * (1 - P.real (Iic t)))) =
      √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ i, ((Iic t).indicator 1 (x i) - P.real (Iic t)) =
      Fintype.card ι * (empiricalCdf x t - cdf P t) := by
    have h2 : empiricalCdf x t = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (Iic t).indicator 1 (x i) := by
      rw [empiricalCdf_eq_finiteMean, finiteMean_eq_inv_smul_sum, smul_eq_mul]
    rw [h2, cdf_eq_real, mul_sub, mul_inv_cancel_left₀ hn.ne']
    simp [Finset.sum_sub_distrib]
  rw [h1, ← cdf_eq_real, sqrt_mul hn.le]
  rw [abs_mul, abs_of_pos hn]
  nth_rw 1 [← mul_self_sqrt hn.le]
  rw [mul_assoc, mul_div_mul_left _ _ (sqrt_pos.2 hn).ne']

/-- The normalized deviation is bounded where the distribution function lies in `[a, 1 - a]`. -/
private lemma higherCriticism_le (ha : 0 < a) (x : ι → ℝ) {t : ℝ} (h : cdf P t ∈ Icc a (1 - a)) :
    √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t)) ≤
      √(Fintype.card ι) * 1 / √(a * a) := by
  have h1 := h.1
  have h2 : a ≤ 1 - cdf P t := by linarith only [h.2]
  have h3 : 0 ≤ cdf P t := cdf_nonneg P t
  gcongr
  exact Measure.abs_empiricalCdf_sub_cdf_le_one P x t

/-- Countably many thresholds determine the supremum, for all samples at once. -/
private lemma exists_countable_forall_iSup_higherCriticism_eq {T : Set ℝ} (hT : T.OrdConnected)
    (ha : 0 < a) (h : ∀ t ∈ T, cdf P t ∈ Icc a (1 - a)) :
    ∃ s : Set T, s.Countable ∧ ∀ x : ι → ℝ,
      ⨆ t : T, √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t)) =
      ⨆ t : s, √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t)) := by
  have : OrderTopology T := orderTopology_of_ordConnected
  obtain ⟨s, hs, hsup⟩ := exists_countable_forall_ciSup_eq_of_continuousWithinAt_Ioi T ℝ
  refine ⟨s, hs, fun x ↦ (hsup _ (fun t ↦ ?_) ⟨_, forall_mem_range.2 fun t ↦
    higherCriticism_le ha x (h t t.property)⟩).symm⟩
  have hval : ContinuousWithinAt (Subtype.val : T → ℝ) (Ioi t) t :=
    continuous_subtypeVal.continuousWithinAt
  have hmaps : MapsTo (Subtype.val : T → ℝ) (Ioi t) (Ici t.val) := fun r (hr : t < r) ↦
    Subtype.coe_le_coe.2 hr.le
  have hF := ((cdf P).right_continuous t.val).comp hval hmaps
  have hE := (continuousWithinAt_Ici_empiricalCdf x t.val).comp hval hmaps
  have ht := h t t.property
  have hpos : 0 < cdf P t * (1 - cdf P t) :=
    mul_pos (ha.trans_le ht.1) (by linarith only [ht.2, ha])
  exact (continuousWithinAt_const.mul (hE.sub hF).abs).div
    (hF.mul (continuousWithinAt_const.sub hF)).sqrt (sqrt_pos.2 hpos).ne'

/-- The largest normalized deviation of the empirical distribution function is integrable. -/
theorem integrable_iSup_sqrt_mul_abs_empiricalCdf_sub_cdf_div_sqrt [IsProbabilityMeasure P]
    {T : Set ℝ} (hT : T.OrdConnected) (ha : 0 < a) (h : ∀ t ∈ T, cdf P t ∈ Icc a (1 - a)) :
    Integrable (fun x : ι → ℝ ↦ ⨆ t : T,
      √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t)))
      (Measure.pi fun _ ↦ P) := by
  obtain ⟨s, hs, hsup⟩ := exists_countable_forall_iSup_higherCriticism_eq (ι := ι) hT ha h
  have : Countable s := hs.to_subtype
  have hm : Measurable fun x : ι → ℝ ↦ ⨆ t : T,
      √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t)) := by
    simp only [hsup]
    refine .iSup fun t ↦ ?_
    have h1 := measurable_empiricalCdf (κ := ι) t.val.val
    fun_prop
  refine .of_bound hm.aestronglyMeasurable (√(Fintype.card ι) * 1 / √(a * a))
    (.of_forall fun x ↦ ?_)
  rw [norm_of_nonneg (iSup_nonneg fun t ↦ by positivity)]
  exact Real.iSup_le (fun t ↦ higherCriticism_le ha x (h t t.property)) (by positivity)

/-- **The mean of the largest normalized deviation of the empirical distribution function.** Let `T`
be an interval of thresholds at which the distribution function `F` lies in `[a, 1 - a]`. If
`b² n a ≥ 2`, then `𝔼 sup_{t ∈ T} √n |F_n t - F t| / √(F t (1 - F t))` is at most
`6 + √(2 (1 + 12 b) L) + b L / 3`, where `L = log (2 (log₂ (1 / a) + 1))`. -/
theorem integral_iSup_sqrt_mul_abs_empiricalCdf_sub_cdf_div_sqrt_le [IsProbabilityMeasure P]
    {T : Set ℝ} (hT : T.OrdConnected) (ha : 0 < a) (h : ∀ t ∈ T, cdf P t ∈ Icc a (1 - a)) {b : ℝ}
    (hb : 0 < b) (hab : 2 ≤ b ^ 2 * (Fintype.card ι * a)) :
    ∫ x : ι → ℝ, ⨆ t : T,
        √(Fintype.card ι) * |empiricalCdf x t - cdf P t| / √(cdf P t * (1 - cdf P t))
        ∂Measure.pi (fun _ ↦ P) ≤
      6 + (√(2 * (1 + 12 * b) * log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1))) +
        b / 3 * log (2 * (Nat.log 2 ⌊a⁻¹⌋₊ + 1))) := by
  obtain ⟨s, hs, hsup⟩ := exists_countable_forall_iSup_higherCriticism_eq (ι := ι) hT ha h
  have : Countable s := hs.to_subtype
  lift b to ℝ≥0 using hb.le
  have h := integral_iSup_abs_sum_indicator_sub_div_sqrt_le_of_isChain (ι := ι) (P := P)
    (A := fun t : s ↦ Iic t.val.val) (fun _ ↦ measurableSet_Iic) ?_ ha
    (fun t ↦ by simpa only [cdf_eq_real] using h _ t.val.property) (NNReal.coe_pos.1 hb) hab
  · simpa only [abs_sum_indicator_Iic_div_sqrt_eq, hsup] using h
  · rintro _ ⟨t, rfl⟩ _ ⟨r, rfl⟩ -
    exact (le_total t.val.val r.val.val).imp Iic_subset_Iic.2 Iic_subset_Iic.2

/-- The distribution function of the uniform law on `[0, 1]`. -/
private lemma cdf_unit_mem {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a (1 - a)) :
    cdf (volume.restrict (Icc (0 : ℝ) 1)) t = t :=
  Probability.cdf_volume_restrict_Icc_zero_one
    ⟨ha.trans ht.1, ht.2.trans (sub_le_self _ ha)⟩

/-- **The mean of the higher criticism statistic** (Boucheron, Lugosi and Massart, Exercise 13.40,
with a correction). For `n` uniform points, `𝔼 sup √n |F_n s - s| / √(s (1 - s))` over
`s ∈ [1/√n, 1 - 1/√n]` is at most `6 + √(2 (1 + 12 b) L) + b L / 3`, where `b = √(2 / √n)` and
`L = log (2 (log₂ √n + 1))`. The book states the bound `√(2 log log n)`, which is false for `n = 5`
by `sqrt_two_mul_log_log_five_lt_integral_iSup_higherCriticism`. -/
theorem integral_iSup_higherCriticism_le {n : ℕ} (hn : 0 < n) :
    ∫ x : Fin n → ℝ, ⨆ s : Icc (√n)⁻¹ (1 - (√n)⁻¹),
        √n * |empiricalCdf x s - s| / √(s * (1 - s))
        ∂Measure.pi (fun _ ↦ volume.restrict (Icc 0 1)) ≤
      6 + (√(2 * (1 + 12 * √(2 / √n)) * log (2 * (Nat.log 2 ⌊√n⌋₊ + 1))) +
        √(2 / √n) / 3 * log (2 * (Nat.log 2 ⌊√n⌋₊ + 1))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (√n)⁻¹ := inv_pos.2 (sqrt_pos.2 hn')
  have h := integral_iSup_sqrt_mul_abs_empiricalCdf_sub_cdf_div_sqrt_le (ι := Fin n)
    (P := volume.restrict (Icc (0 : ℝ) 1)) ordConnected_Icc ha
    (fun t ht ↦ by rwa [cdf_unit_mem ha.le ht]) (b := √(2 / √n))
    (sqrt_pos.2 (by positivity)) ?_
  · have hc (s : Icc (√n)⁻¹ (1 - (√n)⁻¹)) := cdf_unit_mem ha.le s.property
    simpa only [hc, Fintype.card_fin, inv_inv] using h
  · rw [Fintype.card_fin, sq_sqrt (by positivity)]
    have h1 := mul_self_sqrt hn'.le
    have h2 := sqrt_pos.2 hn'
    refine le_of_eq ?_
    field_simp
    nlinarith only [h1]

section Counterexample

/-- The mean of the larger of the deviations at the thresholds `9/20` and `11/20`, as a finite sum
over the cells of five points. -/
private lemma counterexample_sum :
    (23 / 100 : ℚ) ≤ ∑ y : Fin 5 → Fin 3, (∏ i, ![9 / 20, 1 / 10, 9 / 20] (y i)) *
      max |(∑ i, if y i = 0 then 1 else 0) / 5 - 9 / 20|
        |(∑ i, if y i = 2 then 0 else 1) / 5 - 11 / 20| := by
  decide +kernel

private lemma sqrt_two_mul_log_log_five_lt_one : √(2 * log (log 5)) < 1 := by
  have h1 : log 5 < 13 / 8 := by
    have h2 : (5 : ℝ) ^ 8 < exp 1 ^ 13 :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 13)
    have h3 := log_lt_log (by norm_num) h2
    rw [log_pow, log_pow, log_exp] at h3
    norm_num at h3
    linarith only [h3]
  have h0 : 0 < log 5 := log_pos (by norm_num)
  have h4 : log (log 5) < 1 / 2 := by
    rw [log_lt_iff_lt_exp h0]
    have h5 := quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
    norm_num at h5 ⊢
    linarith only [h1, h5]
  rw [sqrt_lt' one_pos]
  linarith only [h4]

/-- The cell of a point among `(-∞, 9/20]`, `(9/20, 11/20]` and `(11/20, ∞)`. -/
private noncomputable def cell (x : ℝ) : Fin 3 :=
  if x ≤ 9 / 20 then 0 else if x ≤ 11 / 20 then 1 else 2

private lemma measurable_cell : Measurable cell :=
  .ite measurableSet_Iic measurable_const (.ite measurableSet_Iic measurable_const measurable_const)

/-- The law of the cell of a uniform point. -/
private lemma measureReal_map_cell (j : Fin 3) :
    ((volume.restrict (Icc (0 : ℝ) 1)).map cell).real {j} =
      (![9 / 20, 1 / 10, 9 / 20] j : ℚ) := by
  set P : Measure ℝ := volume.restrict (Icc 0 1)
  have hcdf (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : P.real (Iic t) = t := by
    rw [← cdf_eq_real]
    exact Probability.cdf_volume_restrict_Icc_zero_one ⟨h0, h1⟩
  rw [map_measureReal_apply measurable_cell (measurableSet_singleton j)]
  fin_cases j
  · have h1 : cell ⁻¹' {0} = Iic (9 / 20) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, cell]
      grind
    change P.real (cell ⁻¹' {0}) = ((9 / 20 : ℚ) : ℝ)
    rw [h1, hcdf _ (by norm_num) (by norm_num)]
    norm_num
  · have h1 : cell ⁻¹' {1} = Iic (11 / 20) \ Iic (9 / 20) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, cell]
      grind
    change P.real (cell ⁻¹' {1}) = ((1 / 10 : ℚ) : ℝ)
    rw [h1, measureReal_sdiff (Iic_subset_Iic.2 (by norm_num)) measurableSet_Iic,
      hcdf _ (by norm_num) (by norm_num), hcdf _ (by norm_num) (by norm_num)]
    norm_num
  · have h1 : cell ⁻¹' {2} = (Iic (11 / 20))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, cell]
      grind
    change P.real (cell ⁻¹' {2}) = ((9 / 20 : ℚ) : ℝ)
    rw [h1, probReal_compl_eq_one_sub measurableSet_Iic, hcdf _ (by norm_num) (by norm_num)]
    norm_num

/-- The expected larger deviation at the two thresholds. -/
private lemma le_integral_max_abs_empiricalCdf_sub :
    23 / 100 ≤ ∫ x : Fin 5 → ℝ, max |empiricalCdf x (9 / 20) - 9 / 20|
      |empiricalCdf x (11 / 20) - 11 / 20| ∂Measure.pi (fun _ ↦ volume.restrict (Icc 0 1)) := by
  set P : Measure ℝ := volume.restrict (Icc 0 1)
  let G (y : Fin 5 → Fin 3) : ℚ := max |(∑ i, if y i = 0 then 1 else 0) / 5 - 9 / 20|
    |(∑ i, if y i = 2 then 0 else 1) / 5 - 11 / 20|
  have hG (x : Fin 5 → ℝ) : max |empiricalCdf x (9 / 20) - 9 / 20|
      |empiricalCdf x (11 / 20) - 11 / 20| = G fun i ↦ cell (x i) := by
    have h1 : empiricalCdf x (9 / 20) = (∑ i, if cell (x i) = 0 then 1 else 0) / 5 := by
      rw [empiricalCdf_eq_card_filter_div, Finset.sum_boole, Fintype.card_fin]
      congr! 3 with i
      simp only [cell]
      grind
    have h2 : empiricalCdf x (11 / 20) = (∑ i, if cell (x i) = 2 then 0 else 1) / 5 := by
      rw [empiricalCdf_eq_card_filter_div, Finset.sum_ite, Fintype.card_fin]
      simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr! 3 with i
      simp only [cell]
      grind
    simp only [G, h1, h2]
    push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
    rfl
  have : IsProbabilityMeasure (P.map cell) :=
    (Measure.isProbabilityMeasure_map_iff measurable_cell.aemeasurable).2 inferInstance
  have hqm : Measurable fun (x : Fin 5 → ℝ) i ↦ cell (x i) :=
    .of_eval fun i ↦ measurable_cell.comp (measurable_pi_apply i)
  calc (23 / 100 : ℝ) = ((23 / 100 : ℚ) : ℝ) := by norm_num
    _ ≤ ((∑ y : Fin 5 → Fin 3, (∏ i, ![9 / 20, 1 / 10, 9 / 20] (y i)) * G y : ℚ) : ℝ) := by
        exact Rat.cast_le.2 counterexample_sum
    _ = ∫ y, (G y : ℝ) ∂Measure.pi fun _ : Fin 5 ↦ P.map cell := by
        rw [integral_fintype .of_finite]
        push_cast
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
        simp only [← measureReal_def, P, measureReal_map_cell]
    _ = _ := by
        rw [← Measure.pi_map_pi fun _ ↦ measurable_cell.aemeasurable,
          integral_map hqm.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
        simp only [hG]

/-- **The mean of the higher criticism statistic exceeds `√(2 log log n)`** for `n = 5`, which
contradicts the bound in Exercise 13.40 of Boucheron, Lugosi and Massart: the mean is larger than
`1`, and `√(2 log log 5) < 1`. The two thresholds `9/20` and `11/20` already give a mean above
`1`. -/
theorem sqrt_two_mul_log_log_five_lt_integral_iSup_higherCriticism :
    √(2 * log (log 5)) < ∫ x : Fin 5 → ℝ, ⨆ s : Icc (√5)⁻¹ (1 - (√5)⁻¹),
        √5 * |empiricalCdf x s - s| / √(s * (1 - s))
        ∂Measure.pi (fun _ ↦ volume.restrict (Icc 0 1)) := by
  have ha : (0 : ℝ) < (√5)⁻¹ := by positivity
  have ha1 : (√5)⁻¹ ≤ (9 / 20 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_sqrt_of_sq_le (by norm_num)
  have hc (s : Icc (√5)⁻¹ (1 - (√5)⁻¹ : ℝ)) := cdf_unit_mem ha.le s.property
  have hT (t) (ht : t ∈ Icc (√5)⁻¹ (1 - (√5)⁻¹ : ℝ)) :
      cdf (volume.restrict (Icc (0 : ℝ) 1)) t ∈ Icc (√5)⁻¹ (1 - (√5)⁻¹) := by
    rwa [cdf_unit_mem ha.le ht]
  have hi := integrable_iSup_sqrt_mul_abs_empiricalCdf_sub_cdf_div_sqrt (ι := Fin 5)
    ordConnected_Icc ha hT
  simp only [hc, Fintype.card_fin, Nat.cast_ofNat] at hi
  have hconst : 1 < √5 / √(99 / 400) * (23 / 100) := by
    rw [← sqrt_div (by norm_num), ← div_lt_iff₀ (by norm_num)]
    exact lt_sqrt_of_sq_lt (by norm_num)
  refine (sqrt_two_mul_log_log_five_lt_one.trans hconst).trans_le
    ((mul_le_mul_of_nonneg_left le_integral_max_abs_empiricalCdf_sub
    (by positivity)).trans ?_)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) hi (.of_forall fun x ↦ ?_)
  have hbd : BddAbove (range fun s : Icc (√5)⁻¹ (1 - (√5)⁻¹ : ℝ) ↦
      √5 * |empiricalCdf x s - s| / √(s * (1 - s))) := by
    refine ⟨√5 * 1 / √((√5)⁻¹ * (√5)⁻¹), forall_mem_range.2 fun s ↦ ?_⟩
    have h1 := higherCriticism_le ha x (hT s s.property)
    simpa only [hc, Fintype.card_fin, Nat.cast_ofNat] using h1
  have key (s : ℝ) (h1 : 9 / 20 ≤ s) (h2 : s ≤ 11 / 20) (h3 : s * (1 - s) = 99 / 400) :
      √5 / √(99 / 400) * |empiricalCdf x s - s| ≤ ⨆ s : Icc (√5)⁻¹ (1 - (√5)⁻¹ : ℝ),
        √5 * |empiricalCdf x s - s| / √(s * (1 - s)) := by
    have h4 := le_ciSup hbd ⟨s, ha1.trans h1, by linarith only [h2, ha1]⟩
    rwa [h3, mul_div_right_comm] at h4
  change √5 / √(99 / 400) * max _ _ ≤ _
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (key _ le_rfl (by norm_num) (by norm_num)) (key _ (by norm_num) le_rfl (by norm_num))
end Counterexample

end ProbabilityTheory
