/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The interpolating pressure at `s = 0`

Talagrand, *Spin Glasses* Vol. I, (5.88): at `s = 0` the interpolating pressure of a field-only
energy separates into the spin part and the field part. This is model-neutral, so it lives with
the interpolating system of `FieldInterpolation/` and is shared by Chapter 2 and Chapter 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

/-- At `s = 0` the partition function of a field-only energy is the product of the one of the spins
in the fields `y_i √r` and of the average over the Gaussian variables `ξ_k`. -/
private theorem log_integral_exp_interpEnergy_zero {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ z, |V z| ≤ B) (q r : ℝ) (ω : InterpDisorder N M) :
    Real.log (∫ x, Real.exp (interpEnergy N M V q r 0 ω x) ∂interpBase N M) =
      Real.log (∫ ξ : Fin M → ℝ, Real.exp (V (fun k => √q * ω.1.2 k + √(1 - q) * ξ k))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) +
        Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (ω.2 i * √r))) := by
  have hpt (x : InterpState N M) : interpEnergy N M V q r 0 ω x =
      (∑ i, ((x.1 i : ℤ) : ℝ) * (ω.2 i * √r)) +
        V (fun k => √q * ω.1.2 k + √(1 - q) * x.2 k) := by
    have hfield : interpField N M q 0 ω x = fun k => √q * ω.1.2 k + √(1 - q) * x.2 k := by
      funext k
      simp [interpField]
    rw [interpEnergy, hfield]
    simp [mul_assoc, add_comm (V _)]
  have hX : Integrable (fun ξ : Fin M → ℝ =>
      Real.exp (V (fun k => √q * ω.1.2 k + √(1 - q) * ξ k)))
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_exp_of_ae_le (hV.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun ξ => (le_abs_self _).trans (hB _))
  have hZs : 0 < ∑ σ : Fin (N + 1) → ℤˣ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (ω.2 i * √r)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  simp_rw [hpt, Real.exp_add, interpBase]
  rw [integral_prod_mul (fun σ : Fin (N + 1) → ℤˣ =>
      Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (ω.2 i * √r)))
    (fun ξ : Fin M → ℝ => Real.exp (V (fun k => √q * ω.1.2 k + √(1 - q) * ξ k))), integral_count]
  rw [Real.log_mul hZs.ne' (integral_exp_pos hX).ne', add_comm]

/-- **Talagrand (5.88).** At `s = 0`, a field-only energy separates from the independent spin
fields. The contribution of those spin fields is `log 2 + E log cosh(z √r)`. The factorization
works for any bounded measurable field energy, without symmetry, derivative, or sign conditions
on the spin field parameter. -/
theorem interpPressure_zero {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ z, |V z| ≤ B) (q r : ℝ) :
    interpPressure N M V q r 0 = Real.log 2 +
      (∫ z, Real.log (Real.cosh (z * √r)) ∂(gaussianReal 0 1)) +
      (1 / ((N : ℝ) + 1)) * ∫ z : Fin M → ℝ,
        Real.log (∫ ξ : Fin M → ℝ, Real.exp (V (fun k => √q * z k + √(1 - q) * ξ k))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  have hVm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      V (fun k => √q * p.1 k + √(1 - q) * p.2 k) :=
    hV.comp (measurable_pi_iff.mpr fun k => by fun_prop)
  let L (z : Fin M → ℝ) := Real.log (∫ ξ : Fin M → ℝ,
    Real.exp (V (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))
  have hL : Integrable L (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_of_measurable_bound
      (Real.measurable_log.comp hVm.exp.stronglyMeasurable.integral_prod_right'.measurable)
      (fun z => abs_log_integral_exp_le_of_ae_abs_le
        (hVm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun ξ => hB _))
  have hgi : Integrable (fun z => Real.log (Real.cosh (z * √r))) (gaussianReal 0 1) := by
    simpa only [mul_comm _ (√r), add_zero] using integrable_log_cosh_affine_gaussianReal (√r) 0
  have hspin := decoupled_free_energy_pi_eq (ι := Fin (N + 1)) hgi
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← one_div] at hspin
  have hsum := integral_add_prod
    (hL.comp_snd (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) =>
      gaussianReal 0 1)) (integrable_log_decoupled_partition_function_pi (ι := Fin (N + 1)) hgi)
  rw [integral_prod_fun_snd_of_isProbabilityMeasure _ _ L] at hsum
  rw [interpPressure, integral_congr_ae
    (ae_of_all _ (log_integral_exp_interpEnergy_zero hV hB q r)), interpDisorderLaw, hsum]
  exact (mul_add _ _ _).trans ((congrArg (_ + ·) hspin).trans (add_comm _ _))

end SpinGlasses
