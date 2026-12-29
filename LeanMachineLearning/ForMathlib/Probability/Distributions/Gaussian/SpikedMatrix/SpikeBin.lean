/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeEndpoints
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeUpperBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeGuerra
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelEndpoints

/-!
# One overlap bin of the spike-Wigner upper bound

At a fixed hidden signal `x₀` and a bin `S` of the prior of positive mass on which the overlap
`∑ᵢ x₀ᵢ xᵢ` is within `N ε` of `N m`, the expected log-partition function of the spike-Wigner
channel restricted to `S` is bounded by the sum over coordinates of the scalar denoising
channel's expected log-partition function at SNR `lam * m`, minus `lam * N * m² / 4`, plus
explicit errors.

## Main results

* `ProbabilityTheory.integral_separableLogZ_spike_restrict_le`: the per-bin inequality.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- **One overlap bin at a fixed hidden signal.** `v` is any measurable truncation of the
coordinates to `[-R, R]` that fixes the points of the cube. -/
theorem integral_separableLogZ_spike_restrict_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {v : (ι → ℝ) → ι → ℝ} (hv : ∀ i, Measurable fun x => v x i)
    (hvb : ∀ x i, |v x i| ≤ R) (hvid : ∀ x i, |x i| ≤ R → v x i = x i) {lam m ε : ℝ}
    (hlam : 0 ≤ lam) (hm : 0 ≤ m) {x₀ : ι → ℝ} (hx₀ : ∀ i, |x₀ i| ≤ R) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) (hνS : Measure.pi (fun _ : ι => μ) S ≠ 0)
    (hbin : ∀ x ∈ S, |(∑ i, x₀ i * x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    (∫ z, separableLogZ ((Measure.pi fun _ : ι => μ).restrict S) (spikeStrength lam m (π / 2))
        (spikeFeature v) x₀ z ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)) ≤
      (∑ i : ι, ∫ ω, Real.log (Z[μ, (lam * m), (√(lam * m) * x₀ i + ω)])
        ∂gaussianReal 0 1) - lam * Fintype.card ι * m ^ 2 / 4 +
        lam * Fintype.card ι * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hx₀ (Classical.arbitrary ι))
  set ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => μ with hν
  have hae : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R := Measure.ae_forall_pi_of_ae μ hμ
  have hvx₀ (i : ι) : v x₀ i = x₀ i := hvid x₀ i (hx₀ i)
  have hbin' : ∀ᵐ x ∂ν.restrict S, |(∑ i, v x₀ i * v x i) - Fintype.card ι * m| ≤
      Fintype.card ι * ε := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hae] with x hxS hx
    simpa only [hvx₀, hvid x _ (hx _)] using hbin x hxS
  have key := integral_separableLogZ_spikeStrength_restrict_le (ν := ν) hv hR0 hvb hlam hm x₀
    hνS hbin'
  have hfeat : ∀ᵐ x ∂ν, ∀ k, spikeFeature v k x = spikeFeature (fun y (i : ι) => y i) k x := by
    filter_upwards [hae] with x hx k
    exact spikeFeature_congr (funext fun i => hvid x i (hx i)) k
  have hfeat₀ : ∀ k, spikeFeature v k x₀ = spikeFeature (fun y (i : ι) => y i) k x₀ :=
    spikeFeature_congr (funext hvx₀)
  have h0 : spikeStrength (ι := ι) lam m 0 = Sum.elim (fun _ => 0) fun _ => √(lam * m) := by
    simp [spikeStrength_def]
  have hend : ∫ z, separableLogZ ν (spikeStrength lam m 0) (spikeFeature v) x₀ z
      ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) =
      ∑ i : ι, ∫ ω, Real.log (Z[μ, (lam * m), (√(lam * m) * x₀ i + ω)])
        ∂gaussianReal 0 1 := by
    rw [integral_congr_ae (.of_forall fun z => separableLogZ_congr_ae hfeat₀ hfeat _ z), h0,
      spikeFeature_def, integral_separableLogZ_elim_zero_left (fun i => measurable_pi_apply i),
      integral_separableLogZ_site_eq_sum μ hμ (mul_nonneg hlam hm)]
  rwa [hend] at key

end ProbabilityTheory
