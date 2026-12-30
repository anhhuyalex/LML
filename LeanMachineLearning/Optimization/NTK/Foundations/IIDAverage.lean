/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Pi
import LeanMachineLearning.Optimization.NTK.Basic
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Empirical averages of i.i.d. samples

Chebyshev bounds for the empirical average of an `ℒ²` observable under a finite product probability
measure. There is no neural-network content.
-/
@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter ConvexOpt
open scoped RealInnerProductSpace Matrix

namespace NTK

/-! ### Generic Finite-Sample Concentration for i.i.d. Averages -/

section IIDAverageConcentration

/-- Chebyshev inequality for empirical averages bounded by the uncentered second moment
`∫ x, (Y x)^2 ∂ν`. -/
theorem chebyshev_average_pi_le_second_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) (Y : Ω → ℝ) (hY : MemLp Y 2 ν)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => ν)
      {ω | c ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, Y (ω i) - ∫ x, Y x ∂ν|} ≤
      ENNReal.ofReal ((∫ x, Y x ^ 2 ∂ν) / ((n : ℝ) * c ^ 2)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin n) hY hc
  simp only [Fintype.card_fin, div_eq_inv_mul _ (n : ℝ)] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (variance_le_expectation_sq hY.aestronglyMeasurable) (by positivity)))

end IIDAverageConcentration

end NTK

end
