/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative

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

/-- **Continuity of the interpolating pressure on `[0, 1]`.** For a continuous field energy `V`
bounded by `B`, `s ↦ p_{N,M,s}` is continuous on `[0, 1]`, including the endpoints, where the
derivative formula `hasDerivAt_interpPressure_eq` is not available.  Dominated convergence twice:
for the state integral the integrand is bounded by `exp (B + ∑_i |z'_i| √r)`, and for the
disorder integral the log partition function is bounded by `abs_log_integral_exp_interpEnergy_le`.
Continuity of `V` is needed, since at `s = 1` there is no smoothing by `ξ`. -/
theorem continuousOn_interpPressure (N M : ℕ) {V : (Fin M → ℝ) → ℝ} (hV : Continuous V) {B : ℝ}
    (hB : ∀ S, |V S| ≤ B) (q r : ℝ) :
    ContinuousOn (interpPressure N M V q r) (Icc 0 1) := by
  have hVm : Measurable V := hV.measurable
  change ContinuousOn (fun s => (1 / ((N : ℝ) + 1)) * ∫ ω, Real.log (∫ x, Real.exp
    (interpEnergy N M V q r s ω x) ∂interpBase N M) ∂interpDisorderLaw N M) (Icc 0 1)
  refine continuousOn_const.mul ?_
  have hbd : Integrable (fun ω : InterpDisorder N M =>
      |Real.log ((interpBase N M).real Set.univ)| + (B + ∑ i, |ω.2 i| * √r))
      (interpDisorderLaw N M) :=
    (integrable_const _).add ((integrable_const B).add
      (integrable_finsetSum _ fun i _ => (integrable_abs_interpDisorder_z' N M i).mul_const _))
  refine continuousOn_of_dominated (bound := fun ω : InterpDisorder N M =>
      |Real.log ((interpBase N M).real Set.univ)| + (B + ∑ i, |ω.2 i| * √r)) (fun s _ => ?_)
    (fun s hs => ae_of_all _ fun ω => ?_) hbd (ae_of_all _ fun ω => ?_)
  · exact (Real.measurable_log.comp (Real.measurable_exp.comp
      (measurable_interpEnergy_uncurry N M hVm q r s)
      ).stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_log_integral_exp_interpEnergy_le N M hVm hB q r hs.1 ω
  · have hc : ContinuousOn (fun s : ℝ => ∫ x, Real.exp (interpEnergy N M V q r s ω x)
        ∂interpBase N M) (Icc 0 1) := by
      refine continuousOn_of_dominated
        (bound := fun _ => Real.exp (B + ∑ i, |ω.2 i| * √r)) (fun s _ => ?_)
        (fun s hs => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
      · exact (Real.measurable_exp.comp (measurable_interpEnergy N M hVm q r s ω)
          ).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans
          (abs_interpEnergy_le N M hB q r hs.1 ω x))
      · exact (Real.continuous_exp.comp
          (continuous_interpEnergy_left N M hV q r ω x)).continuousOn
    refine hc.log fun s hs => (integral_exp_pos_of_ae_le
      (f := fun x => interpEnergy N M V q r s ω x)
      (measurable_interpEnergy N M hVm q r s ω).aemeasurable (C := B + ∑ i, |ω.2 i| * √r)
      (ae_of_all _ fun x => (le_abs_self _).trans
        (abs_interpEnergy_le N M hB q r hs.1 ω x))).ne'

end SpinGlasses
