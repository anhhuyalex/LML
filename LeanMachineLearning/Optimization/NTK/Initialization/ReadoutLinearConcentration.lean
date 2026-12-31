/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Initialization.ReadoutConcentration
public import LeanMachineLearning.Optimization.NTK.Initialization.ResidualConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.PiSumChebyshev
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInMeasureCalculus

/-!
# Gaussian Linear Forms in the Readout

`g_{d-1} = W_d ⊙ φ'(h_{d-1})`, so the gradient-independence quantity at the top hidden layer
`n⁻¹ ⟨h_{d-1}^b, g_{d-1}^a⟩ = n⁻¹ ∑ⱼ (h^b φ'(h^a))ⱼ W_{d,j}` is a centred Gaussian linear form in
the independent readout.

* `chebyshev_linear_weighted`: `P(|n⁻¹ ∑ⱼ aⱼ yⱼ| ≥ ε) ≤ (∑ⱼ yⱼ²) / (n² ε²)` for `a ~ 𝒩(0, Iₙ)`.
* `tendstoInMeasure_gaussianLinear_average`: if the weights `y n w` (a function of the past `w`)
  satisfy `n⁻¹ ∑ⱼ yⱼ² ≤` a convergent sequence, then `n⁻¹ ∑ⱼ yⱼ vⱼ → 0` in measure for an
  independent standard Gaussian readout `v`.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NTK

/-- **Chebyshev for a weighted Gaussian linear form.** -/
theorem chebyshev_linear_weighted (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {a | ε ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, a j * y j|} ≤
      ENNReal.ofReal ((∑ j, y j ^ 2) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
  have h := measure_pi_ge_abs_mul_sum_le (gaussianReal 0 1) (fun j x => x * y j)
    (fun j => (memLp_id_gaussianReal 2).mul_const (y j))
    (fun j => by rw [integral_mul_const, integral_id_gaussianReal, zero_mul]) (n : ℝ)⁻¹ hε
  have hv : ∀ j, Var[fun x : ℝ => x * y j; gaussianReal 0 1] = y j ^ 2 := by
    intro j
    have : (fun x : ℝ => x * y j) = fun x => y j * id x := by funext x; simp [mul_comm]
    rw [this, variance_const_mul, variance_id_gaussianReal]
    simp
  simp_rw [hv] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Gaussian linear forms in the readout vanish.** Let `v ~ 𝒩(0, I)` (the readout population) be
independent of the weights `y n w`, with `n⁻¹ ∑ⱼ yⱼ²` bounded by a convergent sequence. Then
`n⁻¹ ∑ⱼ vⱼ yⱼ → 0` in measure. -/
theorem tendstoInMeasure_gaussianLinear_average
    {Ω : Type*} [MeasurableSpace Ω] (νH : Measure Ω) [IsProbabilityMeasure νH]
    (y : ∀ n : ℕ, Ω → Fin n → ℝ) (hy : ∀ n j, Measurable fun w => y n w j)
    (hb : BddByConv νH (fun (n : ℕ) (w : Ω) => (n : ℝ)⁻¹ * ∑ j : Fin n, y n w j ^ 2)) :
    TendstoInMeasure (νH.prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
      (fun (n : ℕ) (q : Ω × (ℕ → ℝ)) => (n : ℝ)⁻¹ * ∑ j : Fin n, q.2 j.val * y n q.1 j)
      atTop (fun _ => 0) := by
  obtain ⟨B, cB, hB, hBc⟩ := hb
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine (tendsto_measure_gaussianReadout_of_section_le νH
    (S := fun n => {q | ε ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, q.2 j * y n q.1 j|})
    (fun n => measurableSet_le measurable_const (by fun_prop))
    (tendstoInMeasure_const_mul_inv_nat_mul (ε ^ 2)⁻¹ hBc) ?_).congr fun n => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn w
    refine (chebyshev_linear_weighted n hn (y n w) hε).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ = (ε ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ j : Fin n, y n w j ^ 2)) := by field_simp
      _ ≤ (ε ^ 2)⁻¹ * ((n : ℝ)⁻¹ * B n w) := by gcongr; exact hB n w
  · simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]

end NTK

end
