/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem

/-!
# Continuity of the interpolating pressure on `[0, 1]`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Theorem 5.5.8.  The derivative formula
`hasDerivAt_interpPressure_eq` holds on the open interval `(0, 1)` only; the mean value argument
that compares `p_{N,M,1}` with `p_{N,M,0}` also needs continuity at the endpoints.

## Main declarations

* `SpinGlasses.continuous_interpEnergy_left`: `s ↦ interpEnergy N M V q r s ω x` is continuous
  for continuous `V`;
* `SpinGlasses.continuousOn_interpPressure`: `s ↦ p_{N,M,s}` is continuous on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- The interpolating energy is continuous in `s`. -/
theorem continuous_interpEnergy_left (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Continuous V)
    (q r : ℝ) (ω : InterpDisorder N M) (x : InterpState N M) :
    Continuous fun s : ℝ => interpEnergy N M V q r s ω x := by
  simp only [interpEnergy_def]
  have : Continuous fun s : ℝ => fun k : Fin M => √s *
      ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        √(1 - s) * (√q * ω.1.2 k + √(1 - q) * x.2 k) := by
    refine continuous_pi fun k => ?_
    fun_prop
  exact (hV.comp this).add (by fun_prop)

/-- The log partition function `log ∫ exp(-H_{N,M,s})` is continuous in `s` on `[0, 1]` for each
disorder, by dominated convergence: the integrand is bounded by `exp (B + ∑_i |z'_i| √r)`. -/
theorem continuousOn_log_integral_exp_interpEnergy (N M : ℕ) {V : (Fin M → ℝ) → ℝ}
    (hV : Continuous V) {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r : ℝ) (ω : InterpDisorder N M) :
    ContinuousOn (fun s => Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x)
      ∂interpBase N M)) (Icc 0 1) := by
  have hE (s : ℝ) := measurable_interpEnergy N M hV.measurable q r s ω
  have hle (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : InterpState N M) :
      interpEnergy N M V q r s ω x ≤ B + ∑ i, |ω.2 i| * √r :=
    (le_abs_self _).trans (abs_interpEnergy_le N M hB q r hs.1 ω x)
  have hc : ContinuousOn (fun s : ℝ => ∫ x, Real.exp (interpEnergy N M V q r s ω x)
      ∂interpBase N M) (Icc 0 1) := by
    refine continuousOn_of_dominated (bound := fun _ => Real.exp (B + ∑ i, |ω.2 i| * √r))
      (fun s _ => (hE s).exp.aestronglyMeasurable) (fun s hs => ae_of_all _ fun x => ?_)
      (integrable_const _) (ae_of_all _ fun x => (Real.continuous_exp.comp
        (continuous_interpEnergy_left N M hV q r ω x)).continuousOn)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (hle s hs x)
  exact hc.log fun s hs => (integral_exp_pos_of_ae_le (hE s).aemeasurable
    (ae_of_all _ (hle s hs))).ne'

/-- **Continuity of the interpolating pressure on `[0, 1]`.** For a continuous field energy `V`
bounded by `B`, `s ↦ p_{N,M,s}` is continuous on `[0, 1]`, including the endpoints, where the
derivative formula `hasDerivAt_interpPressure_eq` is not available. The log partition function is
continuous in `s` (`continuousOn_log_integral_exp_interpEnergy`) and bounded by
`abs_log_integral_exp_interpEnergy_le`.
Continuity of `V` is needed, since at `s = 1` there is no smoothing by `ξ`. -/
theorem continuousOn_interpPressure (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Continuous V) {B : ℝ}
    (hB : ∀ S, |V S| ≤ B) (q r : ℝ) :
    ContinuousOn (interpPressure N M V q r) (Icc 0 1) := by
  refine continuousOn_const.mul (continuousOn_of_dominated (bound := fun ω : InterpDisorder N M =>
      |Real.log ((interpBase N M).real Set.univ)| + (B + ∑ i, |ω.2 i| * √r)) (fun s _ => ?_)
    (fun s hs => ae_of_all _ fun ω => ?_) ?_
    (ae_of_all _ (continuousOn_log_integral_exp_interpEnergy N M hV hB q r)))
  · exact (Real.measurable_log.comp (Real.measurable_exp.comp
      (measurable_interpEnergy_uncurry N M hV.measurable q r s)
      ).stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_log_integral_exp_interpEnergy_le N M hV.measurable hB q r hs.1 ω
  · exact (integrable_const _).add ((integrable_const B).add
      (integrable_finsetSum _ fun i _ => (integrable_abs_interpDisorder_z' N M i).mul_const _))

end SpinGlasses
