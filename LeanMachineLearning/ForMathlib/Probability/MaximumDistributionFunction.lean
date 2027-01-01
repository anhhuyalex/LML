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
# The law of the maximum of a sample and the distribution function

For `n ≥ 1` independent variables with an atomless law `ν` on `ℝ`, the distribution function `F` of
`ν` satisfies `𝔼 F(max_i x i) = n / (n + 1)`. If `F` is concave on a closed convex set that carries
`ν`, Jensen's inequality gives `F(𝔼 max_i x i) ≥ n / (n + 1)`, so the mean of the maximum is at
least the quantile of the order `n / (n + 1)`.

## Main results

* `ProbabilityTheory.integral_cdf_pow_of_noAtoms`: `∫ F ^ n dν = 1 / (n + 1)`.
* `ProbabilityTheory.map_iSup_pi_eq_withDensity`: the maximum has the density `n F ^ (n - 1)`.
* `ProbabilityTheory.integral_iSup_pi_eq_integral_mul_cdf_pow`: the mean of a function of the
  maximum.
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
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp [integral_pow]

/-- The product of an integrable function and a power of a distribution function is integrable. -/
theorem integrable_cdf_pow_mul {μ : Measure ℝ} (ν : Measure ℝ)
    {g : ℝ → ℝ} (hg : Integrable g μ) (n : ℕ) : Integrable (fun x ↦ cdf ν x ^ n * g x) μ :=
  hg.bdd_mul (c := 1) ((monotone_cdf ν).measurable.pow_const n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (cdf_nonneg ν x) _)]
      exact pow_le_one₀ (cdf_nonneg ν x) (cdf_le_one ν x))

/-- The distribution function of the maximum of `n ≥ 1` independent variables with law `ν` is the
`n`-th power of the distribution function of `ν`. -/
theorem cdf_map_iSup_pi [Nonempty ι] (t : ℝ) :
    cdf ((Measure.pi fun _ : ι ↦ ν).map fun x ↦ ⨆ i, x i) t = cdf ν t ^ Fintype.card ι := by
  have hm : Measurable fun x : ι → ℝ ↦ ⨆ i, x i := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : ι ↦ ν) hm.aemeasurable).2
    inferInstance
  have hset : (fun x : ι → ℝ ↦ ⨆ i, x i) ⁻¹' Iic t = univ.pi fun _ ↦ Iic t := by
    ext x
    simp only [mem_preimage, mem_Iic, ciSup_le_iff (finite_range x).bddAbove, mem_univ_pi]
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, hset, cdf_eq_real]
  simp only [measureReal_def, Measure.pi_pi, Finset.prod_const, ENNReal.toReal_pow,
    Finset.card_univ]

/-- **The law of the maximum of a sample**: for `n ≥ 1` independent variables with an atomless law
`ν` and distribution function `F`, it has the density `n F ^ (n - 1)` with respect to `ν`. -/
theorem map_iSup_pi_eq_withDensity [Nonempty ι] [NullSingletonClass ν] :
    (Measure.pi fun _ : ι ↦ ν).map (fun x ↦ ⨆ i, x i) =
      ν.withDensity fun x ↦ ENNReal.ofReal (Fintype.card ι * cdf ν x ^ (Fintype.card ι - 1)) := by
  have hm : Measurable fun x : ι → ℝ ↦ ⨆ i, x i := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : ι ↦ ν) hm.aemeasurable).2
    inferInstance
  set n := Fintype.card ι
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hd : Measurable fun x ↦ ENNReal.ofReal (n * cdf ν x ^ (n - 1)) :=
    (((monotone_cdf ν).measurable.pow_const _).const_mul _).ennreal_ofReal
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hF0 := cdf_nonneg ν t
  have hF1 := cdf_le_one ν t
  have hleft : (Measure.pi fun _ : ι ↦ ν).map (fun x ↦ ⨆ i, x i) (Iic t) =
      ENNReal.ofReal (cdf ν t ^ n) := by
    rw [← cdf_map_iSup_pi, cdf_eq_real, ofReal_measureReal]
  rw [hleft, withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
  nth_rw 2 [← Measure.map_quantile_volume_Ioo ν]
  rw [lintegral_map (hd.indicator measurableSet_Iic) (Measure.measurable_quantile ν)]
  have hq : ∀ u ∈ Ioo (0 : ℝ) 1, (Iic t).indicator (fun x ↦ ENNReal.ofReal (n * cdf ν x ^ (n - 1)))
      (ν.quantile u) = (Iic (cdf ν t)).indicator (fun u ↦ ENNReal.ofReal (n * u ^ (n - 1))) u := by
    intro u hu
    simp only [indicator, mem_Iic, Measure.quantile_le_iff ν hu.1 hu.2,
      Measure.cdf_quantile_of_noAtoms ν hu.1 hu.2]
  have hset : Iic (cdf ν t) ∩ Ioc 0 1 = Ioc 0 (cdf ν t) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hF1⟩⟩
  rw [setLIntegral_congr_fun measurableSet_Ioo hq, setLIntegral_congr Ioo_ae_eq_Ioc,
    lintegral_indicator measurableSet_Iic]
  rw [Measure.restrict_restrict measurableSet_Iic, hset, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hF0]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    have h1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_one_add_one hn
    rw [h1, Nat.sub_one_add_one hn, zero_pow hn, sub_zero]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
  · exact (by fun_prop : Continuous fun u : ℝ ↦ (n : ℝ) * u ^ (n - 1)).integrableOn_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have := hu.1.le
    positivity

/-- **The mean of a function of the maximum of a sample**: it is `n ∫ F ^ (n - 1) g dν`. -/
theorem integral_iSup_pi_eq_integral_mul_cdf_pow [Nonempty ι] [NullSingletonClass ν] {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x : ι → ℝ, g (⨆ i, x i) ∂Measure.pi (fun _ ↦ ν) =
      Fintype.card ι * ∫ x, cdf ν x ^ (Fintype.card ι - 1) * g x ∂ν := by
  have hm : Measurable fun x : ι → ℝ ↦ ⨆ i, x i := by fun_prop
  have hc (x : ℝ) : 0 ≤ (Fintype.card ι : ℝ) * cdf ν x ^ (Fintype.card ι - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (cdf_nonneg ν x) _)
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, map_iSup_pi_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (((monotone_cdf ν).measurable.pow_const _).const_mul _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hc x), mul_assoc]

/-- **The distribution function at the maximum of a sample**: for `n ≥ 1` independent variables with
an atomless law `ν`, the mean of `ν (-∞, max_i x i]` is `n / (n + 1)`. -/
theorem integral_cdf_iSup_pi [Nonempty ι] [NullSingletonClass ν] :
    ∫ x : ι → ℝ, cdf ν (⨆ i, x i) ∂Measure.pi (fun _ ↦ ν) =
      1 - 1 / (Fintype.card ι + 1) := by
  rw [integral_iSup_pi_eq_integral_mul_cdf_pow (monotone_cdf ν).measurable]
  simp only [← pow_succ, Nat.sub_one_add_one Fintype.card_ne_zero, integral_cdf_pow_of_noAtoms]
  field_simp
  ring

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
  have hsup : Integrable (fun x : ι → ℝ ↦ ⨆ i, x i) (Measure.pi fun _ ↦ ν) :=
    integrable_iSup_of_finite fun _ ↦ integrable_comp_eval (μ := fun _ : ι ↦ ν) (f := id) hi
  refine hF.le_map_integral (Measure.continuous_cdf_of_noAtoms ν).continuousOn hs hx hsup
    (.of_bound ((monotone_cdf ν).measurable.comp_aemeasurable
      hsup.aemeasurable).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_))
  exact (Real.norm_of_nonneg (cdf_nonneg ν _)).trans_le (cdf_le_one ν _)

end ProbabilityTheory
