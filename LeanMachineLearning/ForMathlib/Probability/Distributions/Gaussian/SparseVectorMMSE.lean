/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.MeasureTheory.Integral.Pi

/-!
# The MMSE phase transition of sparse vector denoising

This file formalizes the phase transition of the minimum mean squared error in Section 7.3 of
Krzakala--Zdeborová, *Statistical physics of inference*, for the model of
`LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SparseVectorDenoising`: a
uniformly random basis vector `e_i` of `ℝ^d` is observed as `y = a e_i + z` with `z` i.i.d.
`N(0, 1)`, and `d = 2^N`, `a² = N / Δ`. The source derives the transition from the limit of the
free entropy through the I-MMSE theorem; here it is proved directly, by a Bayes lower bound and a
threshold estimator, which gives the non-asymptotic statement (the two sides are explicit in `d`
and `a`) and needs no vector I-MMSE theorem.

## Main results

* `ProbabilityTheory.pi_gaussianReal_map_add_smul_single`: shifting an i.i.d. standard Gaussian
  vector by `a e_i` reweights it by `exp (a y_i - a² / 2)` (Cameron--Martin for one coordinate).
* `ProbabilityTheory.ofReal_sub_le_sparseVectorMSE`: for every measurable estimator and
  `0 ≤ a ≤ t`, `MSE ≥ 1 - d⁻¹ exp (a t - a² / 2) - exp (-(t - a)² / 2)`.
* `ProbabilityTheory.sparseVectorMSE_threshold_le`: the threshold estimator has
  `MSE ≤ exp (-(a - t)² / 2) + d exp (-t² / 2)` for `0 ≤ t ≤ a`.
* `ProbabilityTheory.tendsto_sparseVectorMMSE_one`: for `Δ > Δ_c = 1 / (2 log 2)` the minimum mean
  squared error tends to `1` as `d = 2^N → ∞`.
* `ProbabilityTheory.tendsto_sparseVectorMMSE_zero`: for `Δ < Δ_c` it tends to `0`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ENNReal Real Finset
open scoped NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- Shifting an i.i.d. standard Gaussian vector coordinatewise by `c` is the product of the shifted
Gaussian laws. -/
theorem pi_gaussianReal_map_add_vec (c : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => z + c) =
      Measure.pi fun j => (gaussianReal 0 1).map (· + c j) := by
  have hprob (j : ι) : IsProbabilityMeasure ((gaussianReal 0 1).map (· + c j)) :=
    ⟨by rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ]; simp⟩
  have := Measure.pi_map_pi (X := fun _ : ι => ℝ) (Y := fun _ : ι => ℝ)
    (μ := fun _ : ι => gaussianReal 0 1) (f := fun j x => x + c j)
    fun j => (measurable_add_const (c j)).aemeasurable
  exact this

/-- Shifting an i.i.d. standard Gaussian vector by `a e_i` reweights it by `exp (a y_i - a² / 2)`
(Cameron--Martin for one coordinate). -/
theorem pi_gaussianReal_map_add_smul_single [DecidableEq ι] (a : ℝ) (i : ι) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => z + a • Pi.single i (1 : ℝ)) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).withDensity
        fun y => ENNReal.ofReal (exp (a * y i - a ^ 2 / 2)) := by
  let dens : ι → ℝ → ℝ≥0∞ := fun j x =>
    if j = i then ENNReal.ofReal (exp (a * x - a ^ 2 / 2)) else 1
  have hdens (j : ι) : Measurable (dens j) := by
    by_cases h : j = i
    · simp only [dens, h, ite_true]; fun_prop
    · simp only [dens, h, ite_false]; fun_prop
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, c = a • Pi.single i (1 : ℝ) := ⟨_, rfl⟩
  rw [← hc]
  have hci : c i = a := by simp [hc]
  have hcj (j : ι) (h : j ≠ i) : c j = 0 := by simp [hc, h]
  have hγ (j : ι) : (gaussianReal 0 1).withDensity (dens j) =
      (gaussianReal 0 1).map (· + c j) := by
    by_cases h : j = i
    · subst h
      rw [hci, gaussianReal_map_add_const, zero_add]
      simpa only [dens, ite_true] using gaussianReal_withDensity_exp_mul_sub a
    · rw [hcj j h]
      simp [dens, h]
  rw [pi_gaussianReal_map_add_vec c]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have hprod (y : ι → ℝ) : (Set.univ.pi s).indicator
      (fun y => ENNReal.ofReal (exp (a * y i - a ^ 2 / 2))) y =
      ∏ j, (s j).indicator (dens j) (y j) := by
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      have h (j : ι) : (s j).indicator (dens j) (y j) = dens j (y j) :=
        Set.indicator_of_mem (hy j (Set.mem_univ j)) _
      simp only [h]
      rw [Finset.prod_eq_single i]
      · simp [dens]
      · intro j _ hj; simp [dens, hj]
      · simp
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨j, hj⟩ : ∃ j, y j ∉ s j := by simpa [Set.mem_pi] using hy
      exact (Finset.prod_eq_zero (mem_univ j) (Set.indicator_of_notMem hj _)).symm
  simp_rw [hprod]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun j => (hdens j).indicator (hs j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hγ j, withDensity_apply _ (hs j), lintegral_indicator (hs j)]


/-- Pointwise Bayes bound: whatever the estimate `g`, the weighted squared error against the
basis vectors `e_i` with weights `w i ≥ 0` is at least `∑ w - m` when `w j ≤ m` for all `j`. -/
theorem sub_le_sum_mul_sum_sq_sub_single [DecidableEq ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) {m : ℝ} (hm : ∀ j, w j ≤ m) (g : ι → ℝ) :
    ∑ j, w j - m ≤ ∑ i, w i * ∑ j, (g j - (Pi.single i 1 : ι → ℝ) j) ^ 2 := by
  set W := ∑ j, w j with hW
  have hWpos : 0 < W := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  have hrow : ∑ i, w i * ∑ j, (g j - (Pi.single i 1 : ι → ℝ) j) ^ 2 =
      ∑ j, (W * g j ^ 2 - 2 * w j * g j + w j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.single_apply, sub_sq, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp [← hW, Finset.sum_ite_eq]
    ring
  rw [hrow]
  have hj (j : ι) : w j - w j ^ 2 / W ≤ W * g j ^ 2 - 2 * w j * g j + w j := by
    have : 0 ≤ (W * g j - w j) ^ 2 / W := by positivity
    have e : (W * g j - w j) ^ 2 / W = W * g j ^ 2 - 2 * w j * g j + w j ^ 2 / W := by
      field_simp
      ring
    linarith
  have hsq : ∑ j, w j ^ 2 / W ≤ m := by
    rw [← Finset.sum_div, div_le_iff₀ hWpos]
    calc ∑ j, w j ^ 2 ≤ ∑ j, m * w j :=
          Finset.sum_le_sum fun j _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hm j) (hw j).le
      _ = m * W := by rw [← Finset.mul_sum]
  calc ∑ j, w j - m ≤ ∑ j, w j - ∑ j, w j ^ 2 / W := by linarith
    _ = ∑ j, (w j - w j ^ 2 / W) := by rw [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hj j

/-- The normalized Gaussian exponential `exp (a x - a² / 2)` is integrable. -/
theorem integrable_exp_mul_sub_gaussianReal (a : ℝ) :
    Integrable (fun x : ℝ => exp (a * x - a ^ 2 / 2)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal a).const_mul (exp (-(a ^ 2 / 2)))).congr
    (.of_forall fun x => ?_)
  beta_reduce; rw [← exp_add]; ring_nf

/-- The normalized Gaussian exponential has mean one. -/
theorem integral_exp_mul_sub_gaussianReal_zero_one (a : ℝ) :
    ∫ x, exp (a * x - a ^ 2 / 2) ∂gaussianReal 0 1 = 1 := by
  have h := integral_exp_mul_gaussianReal_zero_one a
  have e : (fun x : ℝ => exp (a * x - a ^ 2 / 2)) = fun x => exp (-(a ^ 2 / 2)) * exp (a * x) := by
    ext x; rw [← exp_add]; ring_nf
  rw [e, integral_const_mul, h, ← exp_add, neg_add_cancel, exp_zero]

/-- Mass of the right tail of a shifted Gaussian: `𝔼 [1{t < z} e^{a z - a²/2}] = ℙ(z + a > t)`,
bounded by `exp (-(t - a)² / 2)` for `a ≤ t`. -/
theorem integral_indicator_Ioi_exp_mul_sub_le {a t : ℝ} (hat : a ≤ t) :
    ∫ x, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) x ∂gaussianReal 0 1 ≤
      exp (-(t - a) ^ 2 / 2) := by
  have h := integral_gaussianReal_add_const_eq ((Set.Ioi t).indicator 1) a
  have e1 : (fun x : ℝ => (Set.Ioi t).indicator (1 : ℝ → ℝ) x * exp (a * x - a ^ 2 / 2)) =
      fun x => (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) x := by
    ext x; by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
  have e2 : (fun z : ℝ => (Set.Ioi t).indicator (1 : ℝ → ℝ) (z + a)) =
      (Set.Ioi (t - a)).indicator 1 := by
    ext z; simp only [Set.indicator, Set.mem_Ioi, Pi.one_apply, sub_lt_iff_lt_add']
    rw [add_comm]
  rw [e1, e2, integral_indicator_one measurableSet_Ioi] at h
  rw [← h]
  have := measureReal_Ici_gaussianReal_le 1 (sub_nonneg.2 hat)
  simpa using (measureReal_mono Set.Ioi_subset_Ici_self).trans this

/-- Right Gaussian tail in `ℝ≥0∞`: `γ (t, ∞) ≤ exp (-t² / 2)` for `t ≥ 0`. -/
theorem gaussianReal_Ioi_le {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 (Set.Ioi t) ≤ ENNReal.ofReal (exp (-t ^ 2 / 2)) := by
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using (measureReal_mono Set.Ioi_subset_Ici_self).trans
    (measureReal_Ici_gaussianReal_le 1 ht)

/-- Left Gaussian tail in `ℝ≥0∞`: `γ (-∞, s] ≤ exp (-s² / 2)` for `s ≤ 0`. -/
theorem gaussianReal_Iic_le {s : ℝ} (hs : s ≤ 0) :
    gaussianReal 0 1 (Set.Iic s) ≤ ENNReal.ofReal (exp (-s ^ 2 / 2)) := by
  have h : gaussianReal 0 1 (Set.Iic s) = gaussianReal 0 1 (Set.Ici (-s)) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_lhs => rw [← this]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    simp
  rw [h, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using measureReal_Ici_gaussianReal_le 1 (neg_nonneg.2 hs)

/-- Expectation of an indicator of one coordinate under the product law. -/
theorem lintegral_indicator_one_comp_eval {B : Set ℝ} (hB : MeasurableSet B) (i : ι) :
    ∫⁻ y, ENNReal.ofReal (B.indicator (1 : ℝ → ℝ) (y i))
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = gaussianReal 0 1 B := by
  have h : ∀ x : ℝ, ENNReal.ofReal (B.indicator (1 : ℝ → ℝ) x) = B.indicator 1 x := fun x => by
    by_cases hx : x ∈ B <;> simp [hx]
  simp_rw [h]
  rw [(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp
    (measurable_one.indicator hB)]
  exact lintegral_indicator_one hB

section Model

variable [DecidableEq ι]

/-- Squared error `‖g y - e_i‖²` of the estimate `g y` of the planted basis vector `e_i`. -/
def sparseVectorLoss (g : (ι → ℝ) → ι → ℝ) (i : ι) (y : ι → ℝ) : ℝ :=
  ∑ j, (g y j - (Pi.single i 1 : ι → ℝ) j) ^ 2

theorem sparseVectorLoss_def (g : (ι → ℝ) → ι → ℝ) (i : ι) (y : ι → ℝ) :
    sparseVectorLoss g i y = ∑ j, (g y j - (Pi.single i 1 : ι → ℝ) j) ^ 2 := (rfl)

theorem sparseVectorLoss_nonneg (g : (ι → ℝ) → ι → ℝ) (i : ι) (y : ι → ℝ) :
    0 ≤ sparseVectorLoss g i y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_sparseVectorLoss {g : (ι → ℝ) → ι → ℝ} (hg : Measurable g) (i : ι) :
    Measurable (sparseVectorLoss g i) := by
  unfold sparseVectorLoss
  exact Finset.measurable_sum _ fun j _ =>
    (((measurable_pi_apply j).comp hg).sub measurable_const).pow_const 2

/-- **Mean squared error of an estimator in the sparse-vector model**: the planted vector is a
uniformly random basis vector `e_i`, the observation is `y = e_i * a + z` with `z` i.i.d.
`N(0, 1)` (the observation coordinates of `sparseVectorPartition`), and the estimator `g` is scored
by `𝔼 ‖g y - e_i‖²`. -/
noncomputable def sparseVectorMSE (a : ℝ) (g : (ι → ℝ) → ι → ℝ) : ℝ≥0∞ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, ∫⁻ z,
    ENNReal.ofReal (sparseVectorLoss g i (z + a • Pi.single i 1))
      ∂Measure.pi fun _ : ι => gaussianReal 0 1

theorem sparseVectorMSE_def (a : ℝ) (g : (ι → ℝ) → ι → ℝ) :
    sparseVectorMSE a g = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, ∫⁻ z,
      ENNReal.ofReal (sparseVectorLoss g i (z + a • Pi.single i 1))
        ∂Measure.pi fun _ : ι => gaussianReal 0 1 := (rfl)

/-- **Bayes form of the mean squared error:** moving the planted shift onto the density,
`MSE = 𝔼_null [∑ i, w_i(y) ‖g y - e_i‖²]` with `w_i(y) = d⁻¹ exp (a y_i - a² / 2)`. -/
theorem sparseVectorMSE_eq_lintegral [Nonempty ι] {g : (ι → ℝ) → ι → ℝ} (hg : Measurable g)
    (a : ℝ) :
    sparseVectorMSE a g = ∫⁻ y, ENNReal.ofReal (∑ i, (Fintype.card ι : ℝ)⁻¹ *
      exp (a * y i - a ^ 2 / 2) * sparseVectorLoss g i y)
      ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have hshift (i : ι) : Measurable fun z : ι → ℝ => z + a • (Pi.single i 1 : ι → ℝ) :=
    measurable_id.add_const _
  have hdens (i : ι) : Measurable fun y : ι → ℝ => ENNReal.ofReal (exp (a * y i - a ^ 2 / 2)) := by
    fun_prop
  have hi (i : ι) : ∫⁻ z, ENNReal.ofReal (sparseVectorLoss g i (z + a • Pi.single i 1))
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∫⁻ y, ENNReal.ofReal (sparseVectorLoss g i y) *
        ENNReal.ofReal (exp (a * y i - a ^ 2 / 2)) ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
    have hL := ENNReal.measurable_ofReal.comp (measurable_sparseVectorLoss hg i)
    calc _ = ∫⁻ y, ENNReal.ofReal (sparseVectorLoss g i y)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => z + a • Pi.single i 1) :=
          (lintegral_map hL (hshift i)).symm
      _ = ∫⁻ y, ENNReal.ofReal (sparseVectorLoss g i y) ∂(Measure.pi fun _ : ι => gaussianReal 0 1
          ).withDensity fun y => ENNReal.ofReal (exp (a * y i - a ^ 2 / 2)) := by
          rw [pi_gaussianReal_map_add_smul_single]
      _ = _ := by
          refine (lintegral_withDensity_eq_lintegral_mul _ (hdens i) hL).trans ?_
          exact lintegral_congr fun y => by rw [Pi.mul_apply, Function.comp_apply, mul_comm]
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hw (i : ι) (y : ι → ℝ) : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ * exp (a * y i - a ^ 2 / 2) :=
    by positivity
  rw [sparseVectorMSE_def]
  simp_rw [hi]
  rw [← lintegral_finsetSum (f := fun i y => ENNReal.ofReal (sparseVectorLoss g i y) *
      ENNReal.ofReal (exp (a * y i - a ^ 2 / 2))) _ fun i _ =>
      (ENNReal.measurable_ofReal.comp (measurable_sparseVectorLoss hg i)).mul (hdens i),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by simp [Fintype.card_ne_zero]))]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i y) (sparseVectorLoss_nonneg g i y),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (hw i y), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
    (by positivity), ENNReal.ofReal_natCast]
  ring


section LowerBound

variable [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
/-- Each Bayes weight `d⁻¹ exp (a y_i - a² / 2)` is integrable under the null law. -/
theorem integrable_weight_comp_eval (a : ℝ) (i : ι) :
    Integrable (fun y : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * exp (a * y i - a ^ 2 / 2))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x => (Fintype.card ι : ℝ)⁻¹ * exp (a * x - a ^ 2 / 2))
    ((integrable_exp_mul_sub_gaussianReal a).const_mul _)

omit [DecidableEq ι] in
/-- The Bayes weights `d⁻¹ exp (a y_i - a² / 2)` sum to a likelihood ratio of mean one. -/
theorem integral_sum_weight (a : ℝ) :
    ∫ y, ∑ i, (Fintype.card ι : ℝ)⁻¹ * exp (a * y i - a ^ 2 / 2)
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = 1 := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [integral_finsetSum _ fun i _ => integrable_weight_comp_eval a i]
  have h (i : ι) : ∫ y, (Fintype.card ι : ℝ)⁻¹ * exp (a * y i - a ^ 2 / 2)
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = (Fintype.card ι : ℝ)⁻¹ := by
    rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x => (Fintype.card ι : ℝ)⁻¹ * exp (a * x - a ^ 2 / 2))
      ((integrable_exp_mul_sub_gaussianReal a).const_mul _).aestronglyMeasurable,
      integral_const_mul, integral_exp_mul_sub_gaussianReal_zero_one, mul_one]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hd.ne'

omit [DecidableEq ι] [Nonempty ι] in
/-- The majorant of the Bayes weights: the threshold term plus the weights of the coordinates
above the threshold `t`. -/
theorem integrable_majorant (a t : ℝ) :
    Integrable (fun y : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * (exp (a * t - a ^ 2 / 2) +
      ∑ i, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  ((integrable_const _).add (integrable_finsetSum _ fun i _ =>
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := (Set.Ioi t).indicator fun x => exp (a * x - a ^ 2 / 2))
      ((integrable_exp_mul_sub_gaussianReal a).indicator measurableSet_Ioi))).const_mul _

omit [DecidableEq ι] [Nonempty ι] in
/-- Every Bayes weight is dominated by the majorant (for `a ≥ 0`). -/
theorem weight_le_majorant {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (y : ι → ℝ) (j : ι) :
    (Fintype.card ι : ℝ)⁻¹ * exp (a * y j - a ^ 2 / 2) ≤ (Fintype.card ι : ℝ)⁻¹ *
      (exp (a * t - a ^ 2 / 2) +
        ∑ i, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i)) := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have hnn (i : ι) : 0 ≤ (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i) :=
    Set.indicator_nonneg (fun x _ => (exp_pos _).le) _
  have hsum : 0 ≤ ∑ i, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i) :=
    Finset.sum_nonneg fun i _ => hnn i
  by_cases h : y j ≤ t
  · have : exp (a * y j - a ^ 2 / 2) ≤ exp (a * t - a ^ 2 / 2) :=
      exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left h ha])
    linarith
  · have hj : exp (a * y j - a ^ 2 / 2) =
        (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y j) :=
      (Set.indicator_of_mem (s := Set.Ioi t) (not_le.1 h)
        (fun x => exp (a * x - a ^ 2 / 2))).symm
    have := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
    linarith [exp_pos (a * t - a ^ 2 / 2)]

omit [DecidableEq ι] in
/-- The majorant has mean at most `d⁻¹ exp (a t - a² / 2) + exp (-(t - a)² / 2)` for `a ≤ t`: the
coordinates above `t` carry the Gaussian tail mass of the shifted law. -/
theorem integral_majorant_le {a t : ℝ} (hat : a ≤ t) :
    ∫ y, (Fintype.card ι : ℝ)⁻¹ * (exp (a * t - a ^ 2 / 2) +
        ∑ i, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i))
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤
      (Fintype.card ι : ℝ)⁻¹ * exp (a * t - a ^ 2 / 2) + exp (-(t - a) ^ 2 / 2) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hind (i : ι) : Integrable (fun y : ι → ℝ =>
      (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := (Set.Ioi t).indicator fun x => exp (a * x - a ^ 2 / 2))
      ((integrable_exp_mul_sub_gaussianReal a).indicator measurableSet_Ioi)
  have hJ (i : ι) : ∫ y, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i)
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤ exp (-(t - a) ^ 2 / 2) := by
    rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := (Set.Ioi t).indicator fun x => exp (a * x - a ^ 2 / 2))
      ((integrable_exp_mul_sub_gaussianReal a).indicator measurableSet_Ioi).aestronglyMeasurable]
    exact integral_indicator_Ioi_exp_mul_sub_le hat
  rw [integral_const_mul,
    integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hind i),
    integral_const, integral_finsetSum _ fun i _ => hind i]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hsum : ∑ i, ∫ y, (Set.Ioi t).indicator (fun x => exp (a * x - a ^ 2 / 2)) (y i)
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤ Fintype.card ι * exp (-(t - a) ^ 2 / 2) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hJ i
  calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * exp (a * t - a ^ 2 / 2) +
        (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * exp (-(t - a) ^ 2 / 2)) := by
        rw [mul_add]; gcongr
    _ = _ := by field_simp

/-- **No estimator beats `1 - ε` below the threshold:** for every measurable estimator `g`, every
`0 ≤ a ≤ t`,
`MSE(g) ≥ 1 - (d⁻¹ exp (a t - a² / 2) + exp (-(t - a)² / 2))`.
Pointwise the Bayes risk is at least `∑ w - max w`, and `max w` is dominated by the threshold term
plus the sum over the coordinates above `t`. -/
theorem ofReal_sub_le_sparseVectorMSE {g : (ι → ℝ) → ι → ℝ} (hg : Measurable g) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) :
    ENNReal.ofReal (1 - ((Fintype.card ι : ℝ)⁻¹ * exp (a * t - a ^ 2 / 2) +
      exp (-(t - a) ^ 2 / 2))) ≤ sparseVectorMSE a g := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hwsum := integrable_finsetSum (Finset.univ : Finset ι) fun i _ =>
    integrable_weight_comp_eval (ι := ι) a i
  rw [sparseVectorMSE_eq_lintegral hg a]
  calc _ ≤ ENNReal.ofReal (∫ y, (∑ i, (Fintype.card ι : ℝ)⁻¹ * exp (a * y i - a ^ 2 / 2) -
          (Fintype.card ι : ℝ)⁻¹ * (exp (a * t - a ^ 2 / 2) + ∑ i, (Set.Ioi t).indicator
            (fun x => exp (a * x - a ^ 2 / 2)) (y i)))
          ∂Measure.pi fun _ : ι => gaussianReal 0 1) := by
        rw [integral_sub hwsum (integrable_majorant a t), integral_sum_weight]
        exact ENNReal.ofReal_le_ofReal (by linarith [integral_majorant_le (ι := ι) hat])
    _ ≤ _ := ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono fun y =>
        ENNReal.ofReal_le_ofReal (sub_le_sum_mul_sum_sq_sub_single
          (w := fun j => (Fintype.card ι : ℝ)⁻¹ * exp (a * y j - a ^ 2 / 2))
          (fun j => mul_pos (inv_pos.2 hd) (exp_pos _)) (weight_le_majorant ha t y) (g y)))

end LowerBound

section UpperBound

/-- The threshold estimator `g_t y = (1{t < y_j})_j`: flag the coordinates above `t`. -/
noncomputable def sparseVectorThreshold (t : ℝ) (y : ι → ℝ) : ι → ℝ := fun j =>
  (Set.Ioi t).indicator 1 (y j)

omit [Fintype ι] [DecidableEq ι] in
theorem sparseVectorThreshold_def (t : ℝ) (y : ι → ℝ) :
    sparseVectorThreshold t y = fun j => (Set.Ioi t).indicator 1 (y j) := (rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_sparseVectorThreshold (t : ℝ) :
    Measurable (sparseVectorThreshold (ι := ι) t) :=
  measurable_pi_iff.2 fun j => (measurable_one.indicator measurableSet_Ioi).comp
    (measurable_pi_apply j)

/-- At the planted observation `y = z + a e_i` the threshold estimator's squared error is the
number of misclassified coordinates: `1{z_i + a ≤ t} + ∑_{j ≠ i} 1{t < z_j}`. -/
theorem sparseVectorLoss_threshold (t a : ℝ) (i : ι) (z : ι → ℝ) :
    sparseVectorLoss (sparseVectorThreshold t) i (z + a • Pi.single i 1) =
      ∑ j, (if j = i then (Set.Iic (t - a)).indicator (1 : ℝ → ℝ) (z j)
        else (Set.Ioi t).indicator (1 : ℝ → ℝ) (z j)) := by
  unfold sparseVectorLoss
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h
    simp only [sparseVectorThreshold, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, ite_true]
    by_cases hz : t < z j + a
    · have : ¬ z j ≤ t - a := by linarith
      simp [Set.indicator, hz, this]
    · have : z j ≤ t - a := by linarith
      simp [Set.indicator, hz, this]
  · simp only [sparseVectorThreshold, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h,
      smul_zero, add_zero, h, ↓reduceIte]
    by_cases hz : t < z j <;> simp [Set.indicator, hz]

/-- **Error of the threshold estimator at a planted coordinate `i`:** for `0 ≤ t ≤ a`,
`𝔼 ‖g_t(z + a e_i) - e_i‖² ≤ exp (-(a - t)² / 2) + d exp (-t² / 2)`. -/
theorem lintegral_sparseVectorLoss_threshold_le {a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) (i : ι) :
    ∫⁻ z, ENNReal.ofReal (sparseVectorLoss (sparseVectorThreshold t) i (z + a • Pi.single i 1))
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (-(a - t) ^ 2 / 2)) +
        Fintype.card ι * ENNReal.ofReal (exp (-t ^ 2 / 2)) := by
  set ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1 with hν
  set E1 : ℝ≥0∞ := ENNReal.ofReal (exp (-(a - t) ^ 2 / 2)) with hE1
  set E2 : ℝ≥0∞ := ENNReal.ofReal (exp (-t ^ 2 / 2)) with hE2
  have hterm (j : ι) : ∫⁻ z, ENNReal.ofReal (if j = i then
        (Set.Iic (t - a)).indicator (1 : ℝ → ℝ) (z j) else (Set.Ioi t).indicator (1 : ℝ → ℝ) (z j))
        ∂ν ≤ (if j = i then E1 else 0) + E2 := by
    by_cases h : j = i
    · simp only [h, ite_true]
      rw [lintegral_indicator_one_comp_eval measurableSet_Iic]
      refine (gaussianReal_Iic_le (by linarith)).trans (le_trans ?_ le_self_add)
      refine le_of_eq (by rw [hE1]; congr 2; ring)
    · simp only [h, ite_false, zero_add]
      rw [lintegral_indicator_one_comp_eval measurableSet_Ioi]
      exact gaussianReal_Ioi_le ht
  simp_rw [sparseVectorLoss_threshold]
  have hnn (z : ι → ℝ) (j : ι) : 0 ≤ (if j = i then (Set.Iic (t - a)).indicator
      (1 : ℝ → ℝ) (z j) else (Set.Ioi t).indicator (1 : ℝ → ℝ) (z j)) := by
    split_ifs <;> exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hmeas (j : ι) : Measurable fun z : ι → ℝ => ENNReal.ofReal (if j = i then
      (Set.Iic (t - a)).indicator (1 : ℝ → ℝ) (z j) else
        (Set.Ioi t).indicator (1 : ℝ → ℝ) (z j)) := by
    split_ifs
    · exact ENNReal.measurable_ofReal.comp
        ((measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply j))
    · exact ENNReal.measurable_ofReal.comp
        ((measurable_one.indicator measurableSet_Ioi).comp (measurable_pi_apply j))
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hnn _ j]
  rw [lintegral_finsetSum _ fun j _ => hmeas j]
  calc _ ≤ ∑ j : ι, ((if j = i then E1 else 0) + E2) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = E1 + Fintype.card ι * E2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => E1)]
        simp

/-- **A threshold estimator achieves small error above the threshold:** for `0 ≤ t ≤ a`,
`MSE(g_t) ≤ exp (-(a - t)² / 2) + d exp (-t² / 2)`. -/
theorem sparseVectorMSE_threshold_le [Nonempty ι] {a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    sparseVectorMSE a (sparseVectorThreshold (ι := ι) t) ≤
      ENNReal.ofReal (exp (-(a - t) ^ 2 / 2) + Fintype.card ι * exp (-t ^ 2 / 2)) := by
  set E1 : ℝ≥0∞ := ENNReal.ofReal (exp (-(a - t) ^ 2 / 2)) with hE1
  set E2 : ℝ≥0∞ := ENNReal.ofReal (exp (-t ^ 2 / 2)) with hE2
  have hd0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hdtop : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [sparseVectorMSE_def]
  calc (Fintype.card ι : ℝ≥0∞)⁻¹ * _ ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ _i : ι, (E1 + Fintype.card ι * E2) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ =>
          lintegral_sparseVectorLoss_threshold_le ht hta i) _
    _ = E1 + Fintype.card ι * E2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hd0 hdtop, one_mul]
    _ = _ := by
        rw [hE1, hE2, ENNReal.ofReal_add (exp_pos _).le (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end UpperBound

section MMSE

/-- **Minimum mean squared error** of the sparse-vector model: the infimum of the mean squared
error over measurable estimators. -/
noncomputable def sparseVectorMMSE (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℝ) : ℝ≥0∞ :=
  ⨅ g : {g : (ι → ℝ) → ι → ℝ // Measurable g}, sparseVectorMSE a g.val

theorem sparseVectorMMSE_def (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℝ) :
    sparseVectorMMSE ι a = ⨅ g : {g : (ι → ℝ) → ι → ℝ // Measurable g}, sparseVectorMSE a g.val :=
  (rfl)

variable [Nonempty ι]

/-- The trivial estimator `0` has error `1`, so `MMSE ≤ 1`. -/
theorem sparseVectorMMSE_le_one (a : ℝ) : sparseVectorMMSE ι a ≤ 1 := by
  refine (iInf_le _ ⟨fun _ _ => 0, measurable_const⟩).trans ?_
  have hloss (i : ι) (y : ι → ℝ) : sparseVectorLoss (fun _ _ => (0 : ℝ)) i y = 1 := by
    simp [sparseVectorLoss, Pi.single_apply]
  have hd0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hdtop : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [sparseVectorMSE_def]
  simp only [hloss, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (ENNReal.inv_mul_cancel hd0 hdtop).le

/-- **MMSE lower bound** (impossibility): for `0 ≤ a ≤ t`,
`MMSE ≥ 1 - (d⁻¹ exp (a t - a² / 2) + exp (-(t - a)² / 2))`. -/
theorem ofReal_sub_le_sparseVectorMMSE {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ENNReal.ofReal (1 - ((Fintype.card ι : ℝ)⁻¹ * exp (a * t - a ^ 2 / 2) +
      exp (-(t - a) ^ 2 / 2))) ≤ sparseVectorMMSE ι a :=
  by
  rw [sparseVectorMMSE_def]
  refine le_iInf fun g => ?_
  exact ofReal_sub_le_sparseVectorMSE g.property ha hat

/-- **MMSE upper bound** (recovery): for `0 ≤ t ≤ a`,
`MMSE ≤ exp (-(a - t)² / 2) + d exp (-t² / 2)`. -/
theorem sparseVectorMMSE_le_threshold {a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    sparseVectorMMSE ι a ≤
      ENNReal.ofReal (exp (-(a - t) ^ 2 / 2) + Fintype.card ι * exp (-t ^ 2 / 2)) :=
  by
  rw [sparseVectorMMSE_def]
  exact (iInf_le (fun g : {g : (ι → ℝ) → ι → ℝ // Measurable g} => sparseVectorMSE a g.val)
    ⟨sparseVectorThreshold (ι := ι) t, measurable_sparseVectorThreshold t⟩).trans
    (sparseVectorMSE_threshold_le ht hta)

end MMSE

section PhaseTransition

variable [Nonempty ι]

/-- **Below the detection threshold the MMSE is almost `1`.** With signal amplitude
`a = s √(2 log d)`, `s < 1`, no estimator does better than
`MSE ≥ 1 - exp (log d (s - 1)) - exp (-((1 - s) / 2)² log d)`. -/
theorem ofReal_sub_le_sparseVectorMMSE_of_lt {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ENNReal.ofReal (1 - (exp (log (Fintype.card ι) * (s - 1)) +
      exp (-((1 - s) / 2) ^ 2 * log (Fintype.card ι)))) ≤
      sparseVectorMMSE ι (s * √(2 * log (Fintype.card ι))) := by
  set L : ℝ := log (Fintype.card ι) with hL
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : 0 ≤ L := log_nonneg (by exact_mod_cast Fintype.card_pos)
  set r : ℝ := √(2 * L) with hr_def
  have hr : r ^ 2 = 2 * L := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have h := ofReal_sub_le_sparseVectorMMSE (ι := ι) (a := s * r) (t := (1 + s) / 2 * r)
    (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hr0)
  have h1 : (Fintype.card ι : ℝ)⁻¹ * exp (s * r * ((1 + s) / 2 * r) - (s * r) ^ 2 / 2) =
      exp (L * (s - 1)) := by
    rw [← exp_log hd, ← exp_neg, ← exp_add, ← hL]
    congr 1
    linear_combination (s / 2) * hr
  have h2 : exp (-((1 + s) / 2 * r - s * r) ^ 2 / 2) = exp (-((1 - s) / 2) ^ 2 * L) := by
    congr 1
    linear_combination (-((1 - s) / 2) ^ 2 / 2) * hr
  rwa [h1, h2] at h

/-- **Above the detection threshold the MMSE is almost `0`.** With signal amplitude
`a = s √(2 log d)`, `s > 1`, the threshold estimator has
`MSE ≤ exp (-((s - 1) / 2)² log d) + exp (log d (1 - ((1 + s) / 2)²))`. -/
theorem sparseVectorMMSE_le_of_gt {s : ℝ} (hs : 1 < s) :
    sparseVectorMMSE ι (s * √(2 * log (Fintype.card ι))) ≤
      ENNReal.ofReal (exp (-((s - 1) / 2) ^ 2 * log (Fintype.card ι)) +
        exp (log (Fintype.card ι) * (1 - ((1 + s) / 2) ^ 2))) := by
  set L : ℝ := log (Fintype.card ι) with hL
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : 0 ≤ L := log_nonneg (by exact_mod_cast Fintype.card_pos)
  set r : ℝ := √(2 * L) with hr_def
  have hr : r ^ 2 = 2 * L := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  refine (sparseVectorMMSE_le_threshold (ι := ι) (a := s * r) (t := (1 + s) / 2 * r)
    (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hr0)).trans (le_of_eq ?_)
  congr 1
  have h1 : exp (-(s * r - (1 + s) / 2 * r) ^ 2 / 2) = exp (-((s - 1) / 2) ^ 2 * L) := by
    congr 1
    linear_combination (-((s - 1) / 2) ^ 2 / 2) * hr
  have h2 : (Fintype.card ι : ℝ) * exp (-((1 + s) / 2 * r) ^ 2 / 2) =
      exp (L * (1 - ((1 + s) / 2) ^ 2)) := by
    rw [← exp_log hd, ← exp_add, ← hL]
    congr 1
    linear_combination (-((1 + s) / 2) ^ 2 / 2) * hr
  rw [h1, h2]

end PhaseTransition

end Model

section Asymptotics

open Filter Topology

/-- `exp (c L) → 0` as `L → ∞` for `c < 0`. -/
theorem tendsto_exp_mul_atTop_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun L : ℝ => exp (L * c)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hc)

/-- `√(log₂ d / Δ) = s √(2 log d)` with `s = √(1 / (2 Δ log 2))`: the amplitude of the signal in
the scaling `d = 2^N`, `a² = N / Δ` of the source. -/
theorem sqrt_logb_div_eq {d Δ : ℝ} (hΔ : 0 < Δ) :
    √(logb 2 d / Δ) = √(1 / (2 * Δ * log 2)) * √(2 * log d) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  rw [← sqrt_mul (by positivity)]
  congr 1
  rw [logb]
  field_simp

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **MMSE phase transition, noisy side** (source, Section 7.3, `Δ > Δ_c = 1 / (2 log 2)`): for
a sparse signal in dimension `d = 2^N → ∞` observed with noise variance `Δ` (`a² = N / Δ`), the
minimum mean squared error tends to `1`: the signal cannot be recovered. -/
theorem tendsto_sparseVectorMMSE_one (hcard : Tendsto (fun n => Fintype.card (κ n)) atTop atTop)
    {Δ : ℝ} (hΔ : 1 / (2 * log 2) < Δ) :
    Tendsto (fun n => sparseVectorMMSE (κ n) (√(logb 2 (Fintype.card (κ n)) / Δ))) atTop
      (𝓝 1) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hΔ0 : 0 < Δ := lt_trans (by positivity) hΔ
  set s : ℝ := √(1 / (2 * Δ * log 2)) with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [hs, sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hΔ
    linarith
  have hL : Tendsto (fun n => log (Fintype.card (κ n) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hb : Tendsto (fun n => exp (log (Fintype.card (κ n) : ℝ) * (s - 1)) +
      exp (-((1 - s) / 2) ^ 2 * log (Fintype.card (κ n) : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_exp_mul_atTop_of_neg (sub_neg.2 hs1)).comp hL
    have h2 := (tendsto_exp_mul_atTop_of_neg (c := -((1 - s) / 2) ^ 2)
      (neg_neg_of_pos (pow_pos (div_pos (sub_pos.2 hs1) two_pos) 2))).comp hL
    simpa [mul_comm] using h1.add h2
  have hlow : Tendsto (fun n => ENNReal.ofReal (1 - (exp (log (Fintype.card (κ n) : ℝ) * (s - 1))
      + exp (-((1 - s) / 2) ^ 2 * log (Fintype.card (κ n) : ℝ))))) atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hb)
    rwa [sub_zero, ENNReal.ofReal_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hcard.eventually_gt_atTop 0] with n hn
    have : Nonempty (κ n) := Fintype.card_pos_iff.1 hn
    rw [sqrt_logb_div_eq hΔ0]
    exact ofReal_sub_le_sparseVectorMMSE_of_lt hs0 hs1
  · filter_upwards [hcard.eventually_gt_atTop 0] with n hn
    have : Nonempty (κ n) := Fintype.card_pos_iff.1 hn
    exact sparseVectorMMSE_le_one _

/-- **MMSE phase transition, signal side** (source, Section 7.3, `Δ < Δ_c = 1 / (2 log 2)`): for
a sparse signal in dimension `d = 2^N → ∞` observed with noise variance `Δ` (`a² = N / Δ`), the
minimum mean squared error tends to `0`: the signal is recovered exactly. -/
theorem tendsto_sparseVectorMMSE_zero (hcard : Tendsto (fun n => Fintype.card (κ n)) atTop atTop)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < 1 / (2 * log 2)) :
    Tendsto (fun n => sparseVectorMMSE (κ n) (√(logb 2 (Fintype.card (κ n)) / Δ))) atTop
      (𝓝 0) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set s : ℝ := √(1 / (2 * Δ * log 2)) with hs
  have hs1 : 1 < s := by
    rw [hs, lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hΔ
    linarith
  have hL : Tendsto (fun n => log (Fintype.card (κ n) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hb : Tendsto (fun n => exp (-((s - 1) / 2) ^ 2 * log (Fintype.card (κ n) : ℝ)) +
      exp (log (Fintype.card (κ n) : ℝ) * (1 - ((1 + s) / 2) ^ 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_exp_mul_atTop_of_neg (c := -((s - 1) / 2) ^ 2)
      (neg_neg_of_pos (pow_pos (div_pos (sub_pos.2 hs1) two_pos) 2))).comp hL
    have h2 := (tendsto_exp_mul_atTop_of_neg (c := 1 - ((1 + s) / 2) ^ 2)
      (sub_neg.2 (one_lt_pow₀ (by linarith) two_ne_zero))).comp hL
    simpa [mul_comm] using h1.add h2
  have hup : Tendsto (fun n => ENNReal.ofReal (exp (-((s - 1) / 2) ^ 2 *
      log (Fintype.card (κ n) : ℝ)) + exp (log (Fintype.card (κ n) : ℝ) *
      (1 - ((1 + s) / 2) ^ 2)))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hb
    rwa [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hcard.eventually_gt_atTop 0] with n hn
  have : Nonempty (κ n) := Fintype.card_pos_iff.1 hn
  rw [sqrt_logb_div_eq hΔ0]
  exact sparseVectorMMSE_le_of_gt hs1

end Asymptotics

end ProbabilityTheory
