/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma

/-!
# Averages of independent sub-gamma variables

The average of `d` independent sub-gamma variables with the variance factors `v i` and the scale `c`
is sub-gamma with the variance factor `(∑ i, v i) / d ^ 2` and the scale `c / d`
(`TauCeti.HasSubgammaMGF.average_of_iIndepFun`). For sub-exponential variables see
`ProbabilityTheory.HasSubexponentialMGF.average_of_iIndepFun`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The average of independent sub-gamma variables** with the variance factors `v i` and the
common scale `c` is sub-gamma with the variance factor `(∑ i, v i) / d ^ 2` and the scale `c / d`,
where `d` is the number of variables. -/
theorem TauCeti.HasSubgammaMGF.average_of_iIndepFun {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {v : ι → ℝ≥0} {c : ℝ≥0}
    (h : ∀ i, HasSubgammaMGF (X i) (v i) c μ) :
    HasSubgammaMGF (fun ω ↦ (∑ i, X i ω) / Fintype.card ι)
      ((∑ i, v i) / (Fintype.card ι : ℝ≥0) ^ 2) (c / Fintype.card ι) μ := by
  have h1 := (sum_of_iIndepFun h_indep (s := Finset.univ) (fun i _ ↦ h i)
    fun _ _ ↦ le_rfl).const_mul (Fintype.card ι : ℝ≥0)⁻¹
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, inv_pow, inv_mul_eq_div] using h1
