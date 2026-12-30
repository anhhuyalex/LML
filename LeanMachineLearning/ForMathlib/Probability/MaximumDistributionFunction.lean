/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Quantile
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import TauCeti.Probability.Cdf
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The mean of the maximum of a sample and the distribution function

For `n ≥ 1` independent variables with an atomless law `ν` on `ℝ`, the distribution function `F` of
`ν` satisfies `𝔼 F(max_i x i) = n / (n + 1)`. If `F` is concave on a closed convex set that carries
`ν`, Jensen's inequality gives `F(𝔼 max_i x i) ≥ n / (n + 1)`, so the mean of the maximum is at
least the quantile of the order `n / (n + 1)`.

## Main results

* `ProbabilityTheory.integral_cdf_pow_of_noAtoms`: `∫ F ^ n dν = 1 / (n + 1)`.
* `ProbabilityTheory.integral_cdf_iSup_pi`: `𝔼 F(max_i x i) = 1 - 1 / (n + 1)`.
* `ProbabilityTheory.one_sub_le_cdf_integral_iSup_pi`: the bound for concave `F`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), proof of Lemma 11.3, for the absolute value of a Gaussian variable.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The mean of the `n`-th power of the distribution function of an atomless law is
`1 / (n + 1)`. -/
theorem integral_cdf_pow_of_noAtoms [NullSingletonClass ν] (n : ℕ) :
    ∫ x, cdf ν x ^ n ∂ν = 1 / (n + 1) := by
  have hm : Measurable fun x ↦ cdf ν x ^ n := (monotone_cdf ν).measurable.pow_const n
  have h1 := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (Measure.measurable_quantile ν).aemeasurable (f := fun x ↦ cdf ν x ^ n) hm.aestronglyMeasurable
  rw [Measure.map_quantile_volume_Ioo] at h1
  rw [h1, setIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ u ^ n)
      fun u hu ↦ congrArg (· ^ n) (Measure.cdf_quantile_of_noAtoms ν hu.1 hu.2),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-- **The distribution function at the maximum of a sample**: for `n ≥ 1` independent variables with
an atomless law `ν`, the mean of `ν (-∞, max_i x i]` is `n / (n + 1)`. -/
theorem integral_cdf_iSup_pi [Nonempty ι] [NullSingletonClass ν] :
    ∫ x : ι → ℝ, cdf ν (⨆ i, x i) ∂Measure.pi (fun _ ↦ ν) =
      1 - 1 / (Fintype.card ι + 1) := by
  set P := Measure.pi fun _ : ι ↦ ν
  have hsup : Measurable fun x : ι → ℝ ↦ ⨆ i, x i := by fun_prop
  have hS : MeasurableSet {p : (ι → ℝ) × ℝ | p.2 ≤ ⨆ i, p.1 i} :=
    measurableSet_le measurable_snd (hsup.comp measurable_fst)
  have hint : Integrable (fun p : (ι → ℝ) × ℝ ↦
      {p : (ι → ℝ) × ℝ | p.2 ≤ ⨆ i, p.1 i}.indicator (fun _ ↦ (1 : ℝ)) p) (P.prod ν) :=
    (integrable_const 1).indicator hS
  have h1 (x : ι → ℝ) : ∫ y, {p : (ι → ℝ) × ℝ | p.2 ≤ ⨆ i, p.1 i}.indicator
      (fun _ ↦ (1 : ℝ)) (x, y) ∂ν = cdf ν (⨆ i, x i) := by
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    rfl
  have h2 (y : ℝ) : ∫ x, {p : (ι → ℝ) × ℝ | p.2 ≤ ⨆ i, p.1 i}.indicator
      (fun _ ↦ (1 : ℝ)) (x, y) ∂P = 1 - cdf ν y ^ Fintype.card ι := by
    have h3 : {x : ι → ℝ | y ≤ ⨆ i, x i}ᶜ = univ.pi fun _ ↦ Iio y := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_univ_pi, mem_Iio]
      exact ⟨fun h i ↦ (le_ciSup (finite_range x).bddAbove i).trans_lt h, fun h ↦ by
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
        exact hi ▸ h i⟩
    have h4 : P.real {x : ι → ℝ | y ≤ ⨆ i, x i}ᶜ = cdf ν y ^ Fintype.card ι := by
      rw [h3, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        ENNReal.toReal_pow, cdf_eq_real, ← measureReal_congr Iio_ae_eq_Iic, measureReal_def]
    have h5 : MeasurableSet {x : ι → ℝ | y ≤ ⨆ i, x i} := measurableSet_le measurable_const hsup
    rw [← h4, probReal_compl_eq_one_sub h5, sub_sub_cancel, ← integral_indicator_one h5]
    rfl
  calc ∫ x, cdf ν (⨆ i, x i) ∂P = ∫ y, 1 - cdf ν y ^ Fintype.card ι ∂ν := by
        simp only [← h1, ← h2]
        exact integral_integral_swap hint
    _ = _ := by
        have hb : Integrable (fun y ↦ cdf ν y ^ Fintype.card ι) ν :=
          .of_bound ((monotone_cdf ν).measurable.pow_const _).aestronglyMeasurable 1
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (pow_nonneg (cdf_nonneg ν y) _)]
              exact pow_le_one₀ (cdf_nonneg ν y) (cdf_le_one ν y))
        rw [integral_sub (integrable_const _) hb, integral_cdf_pow_of_noAtoms]
        simp

/-- **A lower bound for the mean of the maximum of a sample.** Let the atomless law `ν` be supported
in the closed convex set `s`, and let its distribution function be concave on `s`. For `n`
independent variables with law `ν`, `1 - 1 / (n + 1) ≤ ν (-∞, 𝔼 max_i x i]`. -/
theorem one_sub_le_cdf_integral_iSup_pi [Nonempty ι] [NullSingletonClass ν] {s : Set ℝ}
    (hs : IsClosed s) (hsν : ∀ᵐ x ∂ν, x ∈ s) (hF : ConcaveOn ℝ s (cdf ν))
    (hi : Integrable id ν) :
    1 - 1 / (Fintype.card ι + 1) ≤ cdf ν (∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi fun _ ↦ ν) := by
  rw [← integral_cdf_iSup_pi (ν := ν) (ι := ι)]
  have hx : ∀ᵐ x : ι → ℝ ∂Measure.pi (fun _ ↦ ν), (⨆ i, x i) ∈ s := by
    filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : ι ↦ ν) fun _ ↦ hsν] with x hx
    obtain ⟨i, h⟩ := exists_eq_ciSup_of_finite (f := x)
    exact h ▸ hx i
  have hsum : Integrable (fun x : ι → ℝ ↦ ∑ i, |x i|) (Measure.pi fun _ ↦ ν) :=
    integrable_finsetSum _ fun i _ ↦
      (integrable_comp_eval (μ := fun _ : ι ↦ ν) (i := i) (f := id) hi).abs
  have hsup : Integrable (fun x : ι → ℝ ↦ ⨆ i, x i) (Measure.pi fun _ ↦ ν) :=
    integrable_iSup_of_abs_le (fun i ↦ (measurable_pi_apply i).aemeasurable) hsum
      (ae_of_all _ fun x i ↦ Finset.single_le_sum (f := fun i ↦ |x i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  refine hF.le_map_integral (Measure.continuous_cdf_of_noAtoms ν).continuousOn hs hx hsup
    (.of_bound ((monotone_cdf ν).measurable.comp_aemeasurable
      hsup.aemeasurable).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_))
  exact (Real.norm_of_nonneg (cdf_nonneg ν _)).trans_le (cdf_le_one ν _)

end ProbabilityTheory
