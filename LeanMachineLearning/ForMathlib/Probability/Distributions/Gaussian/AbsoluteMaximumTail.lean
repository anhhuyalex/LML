/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Distributions.Gaussian.PositivePart

/-!
# The largest absolute value of standard Gaussian variables

Let `Z` be the largest absolute value of `n` standard Gaussian variables, and let `u` be the
quantile with `2 n (1 - Φ u) = 1`. Then `E Z ≤ u + 1 / u` and
`P (Z ≥ u + t) ≤ exp (-u t - t ^ 2 / 2)`. These bounds need no independence. They follow from the
comparison of the Gaussian tails at `u` and at `u + t`.

For independent variables the order `exp (-u t)` is sharp when `t` is of the order `1 / u`. So the
Bernstein type bound `exp (-t ^ 2 u ^ 2 / (2 (2 + t u / 3)))` for the deviations from the mean,
which is smaller than `exp (-u t)` for `u t > 12`, is false for large `n`.

## Main results

* `ProbabilityTheory.measureReal_pi_gaussianReal_exists_le_abs_sub_le`: the union bound.
* `ProbabilityTheory.one_sub_cdf_gaussianReal_add_le`,
  `ProbabilityTheory.mul_exp_le_one_sub_cdf_gaussianReal_add`: shifts of the Gaussian tail.
* `ProbabilityTheory.measureReal_le_iSup_abs_gaussian`,
  `ProbabilityTheory.one_sub_exp_le_measureReal_le_iSup_abs_gaussian`: the law of `Z` for
  independent variables and a lower bound for its tail.
* `ProbabilityTheory.measureReal_add_le_iSup_abs_le_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_iSup_abs_le_add_gaussianHazard_sub`,
  `ProbabilityTheory.integral_iSup_abs_le_of_hasLaw_gaussianReal`: the tail and the mean.
* `ProbabilityTheory.exp_lt_measureReal_integral_add_le_iSup_abs_gaussian`,
  `ProbabilityTheory.eventually_exp_lt_measureReal_iSup_abs_gaussian`: the counterexample.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.37.
-/

open MeasureTheory Set Real TauCeti.Probability Filter
open scoped Topology

public section

namespace ProbabilityTheory

/-- The standard Gaussian density at a shifted point. -/
private theorem gaussianPDFReal_zero_one_add (u h : ℝ) :
    gaussianPDFReal 0 1 (u + h) = gaussianPDFReal 0 1 u * exp (-(u * h) - h ^ 2 / 2) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- **A shift of the standard Gaussian upper tail, from above**: for `h ≥ 0` the tail at `u + h` is
at most `exp (-u h - h ^ 2 / 2)` times the tail at `u`. -/
theorem one_sub_cdf_gaussianReal_add_le (u : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    1 - cdf (gaussianReal 0 1) (u + h) ≤
      (1 - cdf (gaussianReal 0 1) u) * exp (-(u * h) - h ^ 2 / 2) := by
  rw [← millsRatio_mul_gaussianPDFReal, ← millsRatio_mul_gaussianPDFReal,
    gaussianPDFReal_zero_one_add, mul_assoc]
  exact mul_le_mul_of_nonneg_right (strictAnti_millsRatio.antitone (le_add_of_nonneg_right hh))
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (exp_nonneg _))

/-- **A shift of the standard Gaussian upper tail, from below**: for `u > 0` and `h ≥ 0` the bound
of `ProbabilityTheory.one_sub_cdf_gaussianReal_add_le` is sharp up to the factor
`u (u + h) / (1 + (u + h) ^ 2)`. -/
theorem mul_exp_le_one_sub_cdf_gaussianReal_add {u h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) :
    u * (u + h) / (1 + (u + h) ^ 2) * ((1 - cdf (gaussianReal 0 1) u) *
      exp (-(u * h) - h ^ 2 / 2)) ≤ 1 - cdf (gaussianReal 0 1) (u + h) := by
  rw [← millsRatio_mul_gaussianPDFReal, ← millsRatio_mul_gaussianPDFReal,
    gaussianPDFReal_zero_one_add]
  have h1 := (div_one_add_sq_lt_millsRatio (u + h)).le
  have h2 := (mul_millsRatio_lt_one u).le
  have h0 : 0 ≤ gaussianPDFReal 0 1 u * exp (-(u * h) - h ^ 2 / 2) :=
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (exp_nonneg _)
  calc _ = (u * millsRatio u) * ((u + h) / (1 + (u + h) ^ 2)) *
        (gaussianPDFReal 0 1 u * exp (-(u * h) - h ^ 2 / 2)) := by ring
    _ ≤ 1 * millsRatio (u + h) * (gaussianPDFReal 0 1 u * exp (-(u * h) - h ^ 2 / 2)) := by
        gcongr
    _ = _ := by ring

/-- The two-sided tail of the standard Gaussian law is twice the upper tail. -/
theorem measureReal_gaussianReal_le_abs {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {y | x ≤ |y|} = 2 * (1 - cdf (gaussianReal 0 1) x) := by
  rcases hx.eq_or_lt with rfl | hx
  · have h := cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at h
    have : {y : ℝ | 0 ≤ |y|} = univ := eq_univ_of_forall fun y ↦ abs_nonneg y
    rw [this, probReal_univ]
    linarith
  have hs : {y : ℝ | x ≤ |y|} = Iic (-x) ∪ Ici x := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs, or_comm, le_neg]
  have h1 : (gaussianReal 0 1).real (Ici x) = 1 - cdf (gaussianReal 0 1) x := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [cdf_eq_real, measureReal_congr Ioi_ae_eq_Ici.symm, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hs, measureReal_union (Iic_disjoint_Ici.2 (by linarith)) measurableSet_Ici, h1]
  rw [← cdf_eq_real, cdf_gaussianReal_zero_one_neg]
  ring

variable {ι : Type*} [Fintype ι]

/-- The union bound for the largest deviation of independent Gaussian variables from their
means. -/
theorem measureReal_pi_gaussianReal_exists_le_abs_sub_le (m : ι → ℝ) (v : ι → NNReal) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun i => gaussianReal (m i) (v i)).real {y | ∃ i, t ≤ |y i - m i|} ≤
      ∑ i, exp (-t ^ 2 / (2 * v i)) := by
  rw [show {y : ι → ℝ | ∃ i, t ≤ |y i - m i|} =
    ⋃ i, Function.eval i ⁻¹' {x | t ≤ |x - m i|} by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((measurePreserving_eval (fun i => gaussianReal (m i) (v i)) i).measureReal_preimage
    (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet).trans_le
    (measureReal_gaussianReal_abs_sub_ge_le (m i) (v i) ht)

/-- **The law of the largest absolute value of independent standard Gaussian variables**, in terms
of the distribution function. -/
theorem measureReal_le_iSup_abs_gaussian [Nonempty ι] {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {y | x ≤ ⨆ i, |y i|} =
      1 - (1 - 2 * (1 - cdf (gaussianReal 0 1) x)) ^ Fintype.card ι := by
  have hm : Measurable fun y : ι → ℝ ↦ ⨆ i, |y i| := .iSup fun i ↦ by fun_prop
  have hs : {y : ι → ℝ | x ≤ ⨆ i, |y i|}ᶜ = univ.pi fun _ ↦ {y : ℝ | x ≤ |y|}ᶜ := by
    ext y
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |y i|)
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_univ_pi]
    exact ⟨fun h i ↦ (le_ciSup (finite_range _).bddAbove i).trans_lt h, fun h ↦ hj ▸ h j⟩
  have hc := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    (measurableSet_le measurable_const hm : MeasurableSet {y : ι → ℝ | x ≤ ⨆ i, |y i|})
  rw [hs, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod] at hc
  simp only [← measureReal_def] at hc
  rw [Finset.prod_const, probReal_compl_eq_one_sub (measurableSet_le measurable_const
    continuous_abs.measurable), measureReal_gaussianReal_le_abs hx, Finset.card_univ] at hc
  linarith

/-- **The upper tail of the largest absolute value of standard Gaussian variables**, which may be
dependent. If `2 n (1 - Φ u) ≤ 1`, then it is larger than `u + t` with probability at most
`exp (-u t - t ^ 2 / 2)`. -/
theorem measureReal_add_le_iSup_abs_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    P.real {ω | u + t ≤ ⨆ i, |X i ω|} ≤
      2 * Fintype.card ι * (1 - cdf (gaussianReal 0 1) u) * exp (-(u * t) - t ^ 2 / 2) := by
  have hsub : {ω | u + t ≤ ⨆ i, |X i ω|} ⊆ ⋃ i, {ω | u + t ≤ |X i ω|} := fun ω hω ↦ by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |X i ω|)
    exact mem_iUnion.2 ⟨j, (mem_ofPred_eq.mp hω).trans_eq hj.symm⟩
  have hi (i : ι) : P.real {ω | u + t ≤ |X i ω|} ≤
      2 * ((1 - cdf (gaussianReal 0 1) u) * exp (-(u * t) - t ^ 2 / 2)) := by
    have h := map_measureReal_apply_of_aemeasurable (hX i).aemeasurable
      (measurableSet_le measurable_const continuous_abs.measurable :
        MeasurableSet {y | u + t ≤ |y|})
    rw [(hX i).map_eq, measureReal_gaussianReal_le_abs (add_nonneg hu ht)] at h
    exact h.symm.trans_le
      (mul_le_mul_of_nonneg_left (one_sub_cdf_gaussianReal_add_le u ht) zero_le_two)
  refine (measureReal_mono hsub).trans <| (measureReal_iUnion_fintype_le _).trans <|
    (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The hazard rate of the standard Gaussian law exceeds `u > 0` by at most `1 / u`. -/
private theorem gaussianHazard_sub_le_one_div {u : ℝ} (hu : 0 < u) :
    gaussianHazard u - u ≤ 1 / u := by
  have h2 := lt_gaussianHazard u
  rw [le_div_iff₀ hu]
  refine (mul_le_mul_of_nonneg_left h2.le (sub_pos.2 h2).le).trans ?_
  rw [mul_comm]
  exact (gaussianHazard_mul_sub_lt_one u).le

/-- **The mean excess of the absolute value of a standard Gaussian variable** over a level `u ≥ 0`,
in terms of the hazard rate `φ u / (1 - Φ u)`. -/
theorem integral_max_abs_sub_gaussianReal {u : ℝ} (hu : 0 ≤ u) :
    ∫ y, max (|y| - u) 0 ∂gaussianReal 0 1 =
      2 * (1 - cdf (gaussianReal 0 1) u) * (gaussianHazard u - u) := by
  have hi : Integrable (fun y : ℝ ↦ max (y - u) 0) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl |>.sub (integrable_const u)).pos_part
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hi' : Integrable (fun y : ℝ ↦ max (-y - u) 0) (gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable hi
  have he : (fun y : ℝ ↦ max (|y| - u) 0) = fun y ↦ max (y - u) 0 + max (-y - u) 0 := by
    ext y
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith : -y - u ≤ 0), add_zero]
    · rw [abs_of_nonpos h, max_eq_right (by linarith : y - u ≤ 0), zero_add]
  have hs : ∫ y, max (-y - u) 0 ∂gaussianReal 0 1 = ∫ y, max (y - u) 0 ∂gaussianReal 0 1 :=
    hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding fun y ↦ max (y - u) 0
  have hQ : (gaussianReal 0 1).real (Ioi u) = 1 - cdf (gaussianReal 0 1) u := by
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [he, integral_add hi hi', hs, integral_max_sub_gaussianReal]
  rw [hQ, ← gaussianHazard_mul_one_sub_cdf]
  ring

/-- The mean excess of the absolute value of a standard Gaussian variable over a level `u > 0` is at
most `2 (1 - Φ u) / u`. -/
theorem integral_max_abs_sub_gaussianReal_le {u : ℝ} (hu : 0 < u) :
    ∫ y, max (|y| - u) 0 ∂gaussianReal 0 1 ≤ 2 * (1 - cdf (gaussianReal 0 1) u) / u := by
  have hQ0 : 0 ≤ 1 - cdf (gaussianReal 0 1) u := sub_nonneg.2 (cdf_le_one _ _)
  rw [integral_max_abs_sub_gaussianReal hu.le, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (gaussianHazard_sub_le_one_div hu) (by positivity)

/-- **The mean of the largest absolute value of standard Gaussian variables**, which may be
dependent, in terms of the hazard rate. If `2 n (1 - Φ u) = 1`, the bound is the hazard rate
at `u`. -/
theorem integral_iSup_abs_le_add_gaussianHazard_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, ⨆ i, |X i ω| ∂P ≤
      u + 2 * Fintype.card ι * (1 - cdf (gaussianReal 0 1) u) * (gaussianHazard u - u) := by
  have hi : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  have h := TauCeti.integral_sup'_le_add_sum_integral_max_sub_zero Finset.univ_nonempty
    (fun i _ ↦ (hX i).integrable_comp hi) u
  simp only [Finset.sup'_univ_eq_ciSup] at h
  refine h.trans_eq (congrArg (u + ·) ?_)
  have hint (i : ι) : ∫ ω, max (|X i ω| - u) 0 ∂P =
      2 * (1 - cdf (gaussianReal 0 1) u) * (gaussianHazard u - u) :=
    ((hX i).integral_comp (f := fun y ↦ max (|y| - u) 0) (by fun_prop)).trans
      (integral_max_abs_sub_gaussianReal hu)
  refine (Finset.sum_congr rfl fun i _ ↦ hint i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The mean of the largest absolute value of standard Gaussian variables**, which may be
dependent. If `2 n (1 - Φ u) ≤ 1`, then it is at most `u + 1 / u`. -/
theorem integral_iSup_abs_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {u : ℝ} (hu : 0 < u) :
    ∫ ω, ⨆ i, |X i ω| ∂P ≤ u + 2 * Fintype.card ι * (1 - cdf (gaussianReal 0 1) u) / u := by
  have hQ0 : 0 ≤ 1 - cdf (gaussianReal 0 1) u := sub_nonneg.2 (cdf_le_one _ _)
  refine (integral_iSup_abs_le_add_gaussianHazard_sub hX hu.le).trans (add_le_add_right ?_ u)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (gaussianHazard_sub_le_one_div hu) (by positivity)

/-- **A lower bound for the upper tail of the largest absolute value** of independent standard
Gaussian variables, by the sum of the tails. -/
theorem one_sub_exp_le_measureReal_le_iSup_abs_gaussian [Nonempty ι] {x : ℝ} (hx : 0 ≤ x) :
    1 - exp (-(2 * Fintype.card ι * (1 - cdf (gaussianReal 0 1) x))) ≤
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {y | x ≤ ⨆ i, |y i|} := by
  have hq1 : 0 ≤ 1 - 2 * (1 - cdf (gaussianReal 0 1) x) := by
    rw [← measureReal_gaussianReal_le_abs hx]
    exact sub_nonneg.2 measureReal_le_one
  rw [measureReal_le_iSup_abs_gaussian hx]
  refine sub_le_sub_left ((pow_le_pow_left₀ hq1 (one_sub_le_exp_neg _) _).trans_eq ?_) 1
  rw [← exp_natCast_mul]
  congr 1
  ring

/-- At the distance `32 / u` above the quantile `u ≥ 33`, the sum of the tails is at least
`exp (-34)`. -/
private theorem exp_neg_le_card_mul_one_sub_cdf_add {u m : ℝ} (hu : 33 ≤ u) (hm : 0 ≤ m)
    (hQ : m * (1 - cdf (gaussianReal 0 1) u) = 1) :
    exp (-34) ≤ m * (1 - cdf (gaussianReal 0 1) (u + 32 / u)) := by
  have hu0 : 0 < u := by linarith
  have hh0 : 0 < 32 / u := by positivity
  have hh1 : 32 / u ≤ 1 := (div_le_one hu0).2 (by linarith)
  have huh : u * (32 / u) = 32 := by field_simp
  have hq := mul_exp_le_one_sub_cdf_gaussianReal_add hu0 hh0.le
  have hhalf : 1 / 2 ≤ u * (u + 32 / u) / (1 + (u + 32 / u) ^ 2) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith
  have h1 : exp (-33) ≤ exp (-(u * (32 / u)) - (32 / u) ^ 2 / 2) := by
    rw [huh]
    exact exp_le_exp.2 (by nlinarith)
  have h2 : exp (-34) ≤ 1 / 2 * exp (-33) := by
    have h3 : exp (-34) = exp (-1) * exp (-33) := by
      rw [← exp_add]
      norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith [exp_neg_one_lt_half]) (exp_nonneg _)
  calc exp (-34) ≤ 1 / 2 * exp (-(u * (32 / u)) - (32 / u) ^ 2 / 2) := by linarith
    _ ≤ u * (u + 32 / u) / (1 + (u + 32 / u) ^ 2) *
        exp (-(u * (32 / u)) - (32 / u) ^ 2 / 2) := by gcongr
    _ = m * (u * (u + 32 / u) / (1 + (u + 32 / u) ^ 2) *
        ((1 - cdf (gaussianReal 0 1) u) * exp (-(u * (32 / u)) - (32 / u) ^ 2 / 2))) := by
        linear_combination -(u * (u + 32 / u) / (1 + (u + 32 / u) ^ 2) *
          exp (-(u * (32 / u)) - (32 / u) ^ 2 / 2)) * hQ
    _ ≤ _ := by gcongr

/-- **A lower bound for the upper tail of the largest absolute value about its mean.** Let `Z` be
the largest absolute value of `n` independent standard Gaussian variables and `2 n (1 - Φ u) = 1`.
The bound `P (E Z + t + δ ≤ Z) ≤ exp (-t ^ 2 u ^ 2 / (2 (2 + t u / 3)))`, with a small `δ`, is false
for `u ≥ 33` and `t = 30 / u`: the right side is `exp (-37.5)`, and the left side is at least
`exp (-35)`. -/
theorem exp_lt_measureReal_integral_add_le_iSup_abs_gaussian [Nonempty ι] {u δ : ℝ} (hu : 33 ≤ u)
    (hQ : 2 * Fintype.card ι * (1 - cdf (gaussianReal 0 1) u) = 1) (hδ : δ ≤ 1 / u) :
    exp (-((30 / u) ^ 2 * u ^ 2 / (2 * (2 + 30 / u * u / 3)))) <
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {y |
        ∫ y : ι → ℝ, ⨆ i, |y i| ∂Measure.pi (fun _ ↦ gaussianReal 0 1) + (30 / u + δ) ≤
          ⨆ i, |y i|} := by
  have hu0 : 0 < u := by linarith
  have h32 : 0 ≤ 32 / u := by positivity
  have hlaw (i : ι) : HasLaw (fun y : ι → ℝ ↦ y i) (gaussianReal 0 1)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq⟩
  have hmean := integral_iSup_abs_le_of_hasLaw_gaussianReal hlaw hu0
  rw [hQ] at hmean
  have hsub : {y : ι → ℝ | u + 32 / u ≤ ⨆ i, |y i|} ⊆ {y |
      ∫ y : ι → ℝ, ⨆ i, |y i| ∂Measure.pi (fun _ ↦ gaussianReal 0 1) + (30 / u + δ) ≤
        ⨆ i, |y i|} := fun y hy ↦ by
    have h3 : 32 / u = 1 / u + 30 / u + 1 / u := by ring
    simp only [mem_ofPred_eq] at hy ⊢
    linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
  refine lt_of_lt_of_le ?_ (one_sub_exp_le_measureReal_le_iSup_abs_gaussian (by positivity))
  have hq := exp_neg_le_card_mul_one_sub_cdf_add hu (by positivity) hQ
  have hlast : exp (-35) ≤ 1 - exp (-exp (-34)) := by
    have h1 : exp (-1) ≤ exp (-exp (-34)) :=
      exp_le_exp.2 (neg_le_neg (exp_le_one_iff.2 (by norm_num)))
    have h2 := add_one_le_exp (exp (-34))
    have h3 : exp (-exp (-34)) * exp (exp (-34)) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h4 : exp (-35) = exp (-34) * exp (-1) := by
      rw [← exp_add]
      norm_num
    nlinarith [exp_pos (-34), exp_pos (-exp (-34))]
  have hval : (30 / u) ^ 2 * u ^ 2 / (2 * (2 + 30 / u * u / 3)) = 75 / 2 := by
    field_simp
    norm_num
  rw [hval]
  have h1 : exp (-(75 / 2)) < exp (-35) := exp_lt_exp.2 (by norm_num)
  have h2 := exp_le_exp.2 (neg_le_neg hq)
  linarith

/-- **The tail bound of Exercise 5.37 of Boucheron, Lugosi and Massart is false for large `n`.** Let
`u n` be the quantile with `2 n (1 - Φ (u n)) = 1`. Whatever the corrections `δ n` are, if
`(2 log (2 n)) ^ (3 / 2) δ n` converges, then for all large `n` there is a `t > 0` which violates
the bound. -/
theorem eventually_exp_lt_measureReal_iSup_abs_gaussian {u δ : ℕ → ℝ} {c : ℝ}
    (hQ : ∀ n ≠ 0, 2 * n * (1 - cdf (gaussianReal 0 1) (u n)) = 1)
    (hδ : Tendsto (fun n : ℕ ↦ √(2 * log (2 * n)) ^ 3 * δ n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, ∃ t > 0, exp (-(t ^ 2 * u n ^ 2 / (2 * (2 + t * u n / 3)))) <
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real {y |
        ∫ y : Fin n → ℝ, ⨆ i, |y i| ∂Measure.pi (fun _ ↦ gaussianReal 0 1) + (t + δ n) ≤
          ⨆ i, |y i|} := by
  have hL : Tendsto (fun n : ℕ ↦ √(2 * log (2 * n))) atTop atTop :=
    tendsto_sqrt_atTop.comp ((tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul_atTop two_pos)
  have hδ0 : Tendsto (fun n : ℕ ↦ √(2 * log (2 * n)) * δ n) atTop (𝓝 0) := by
    have h := hδ.mul ((tendsto_inv_atTop_zero.comp hL).pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    field_simp
  have hQ33 : 0 < 1 - cdf (gaussianReal 0 1) 33 :=
    sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero _)
  filter_upwards [hδ0.eventually_le_const zero_lt_one, eventually_ne_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (1 / (1 - cdf (gaussianReal 0 1) 33))] with n h1 hn0 hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have hQn := hQ n hn0
  have hu : 33 ≤ u n := by
    by_contra! h
    have h2 := monotone_cdf (gaussianReal 0 1) h.le
    rw [div_lt_iff₀ hQ33] at hn
    nlinarith
  have hu0 : 0 < u n := by linarith
  have huL : u n ≤ √(2 * log (2 * n)) := by
    refine le_sqrt_of_sq_le ?_
    have h2 := one_sub_cdf_gaussianReal_le_exp_div_two hu0.le
    have h3 : 1 ≤ 2 * n * exp (-(u n) ^ 2 / 2) := by nlinarith [exp_pos (-(u n) ^ 2 / 2)]
    have h4 := log_nonneg h3
    rw [log_mul (by positivity) (exp_ne_zero _), log_exp] at h4
    linarith
  have hδu : δ n ≤ 1 / u n := by
    rw [le_div_iff₀ hu0]
    rcases le_total (δ n) 0 with h | h
    · nlinarith
    · exact (mul_le_mul_of_nonneg_left huL h).trans (mul_comm (δ n) _ ▸ h1)
  have : NeZero n := ⟨hn0⟩
  exact ⟨30 / u n, by positivity,
    exp_lt_measureReal_integral_add_le_iSup_abs_gaussian hu (by simpa using hQn) hδu⟩

end ProbabilityTheory
