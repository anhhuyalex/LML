/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Complex moments of gamma and chi-squared laws

Tau Ceti and Mathlib give the integer moments; the Mellin transform needs complex exponents.

## Main results

* `ProbabilityTheory.integral_cpow_gammaMeasure`: `E X ^ z = r ^ (-z) Γ(a + z) / Γ(a)`.
* `ProbabilityTheory.integral_cpow_sum_sq_pi_gaussianReal`: the same for `∑ g i ^ 2`.
-/

public section

open MeasureTheory Set Complex TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

/-- **Complex moments of the gamma law.** -/
theorem integral_cpow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {z : ℂ} (hz : -a < z.re) :
    ∫ x, (x : ℂ) ^ z ∂gammaMeasure a r
      = (1 / r : ℂ) ^ z * Gamma (a + z) / Gamma a := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x (hx : ¬0 ≤ x) => by
      rw [gammaPDF_of_neg (not_le.1 hx), ENNReal.toReal_zero, zero_smul]),
    integral_Ici_eq_integral_Ioi]
  have h : ∀ x ∈ Ioi (0 : ℝ), (gammaPDF a r x).toReal • (x : ℂ) ^ z
      = (r : ℂ) ^ (a : ℂ) / Gamma a * ((x : ℂ) ^ (a + z - 1) * cexp (-(r * x))) := by
    intro x (hx : 0 < x)
    have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    rw [gammaPDF_of_nonneg hx.le, ENNReal.toReal_ofReal (by positivity), real_smul,
      show (a : ℂ) + z - 1 = ((a - 1 : ℝ) : ℂ) + z by push_cast; ring,
      cpow_add _ _ (by exact_mod_cast hx.ne'), Gamma_ofReal, ← ofReal_cpow hr.le,
      ← ofReal_cpow hx.le]
    push_cast
    ring
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hr.le]
    exact Real.pi_ne_zero.symm
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_cpow_mul_exp_neg_mul_Ioi (by simpa using by linarith) hr, one_div,
    inv_cpow _ _ harg, inv_cpow _ _ harg, cpow_add _ _ hr']
  have : (r : ℂ) ^ (a : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hr']
  field_simp

/-- A sum of squares of independent standard Gaussians is almost surely positive. -/
lemma ae_sum_sq_pos_pi_gaussianReal {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∀ᵐ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1), 0 < ∑ i, g i ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hφ : Measurable fun g : ι → ℝ => ∑ i, g i ^ 2 := by fun_prop
  refine ae_of_ae_map (p := fun x => 0 < x) hφ.aemeasurable ?_
  rw [map_sum_sq_pi_gaussianReal]
  simpa using ae_pos_chiSquaredMeasure hn

/-- **Complex moments of a chi-squared variable** `∑ i, g i ^ 2`. -/
theorem integral_cpow_sum_sq_pi_gaussianReal {ι : Type*} [Fintype ι] [Nonempty ι] {z : ℂ}
    (hz : -((Fintype.card ι : ℝ) / 2) < z.re) :
    ∫ g, ((∑ i, g i ^ 2 : ℝ) : ℂ) ^ z ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (2 : ℂ) ^ z * Gamma (Fintype.card ι / 2 + z) / Gamma (Fintype.card ι / 2) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hchi : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun g => ∑ i, g i ^ 2)
      = gammaMeasure ((Fintype.card ι : ℝ) / 2) (1 / 2) := by
    rw [map_sum_sq_pi_gaussianReal, ← chiSquaredMeasure_eq_gammaMeasure hn]
    simp
  have hf : Measurable fun x : ℝ => (x : ℂ) ^ z := by fun_prop
  have hφ : Measurable fun g : ι → ℝ => ∑ i, g i ^ 2 := by fun_prop
  rw [← integral_map hφ.aemeasurable hf.aestronglyMeasurable,
    hchi, integral_cpow_gammaMeasure (by positivity) (by norm_num) hz]
  norm_num

end ProbabilityTheory
