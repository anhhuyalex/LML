/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelEndpoints
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeGuerra
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint

/-!
# Fixed-overlap comparison for the spike-Wigner channel

The reference measure is carried by an overlap bin around a fixed hidden signal. In particular,
it can be a restriction of a probability prior to a bin of positive mass.

## Main results

* `ProbabilityTheory.integral_separableLogZ_spikeStrength_pi_div_two_le` bounds the
  matrix endpoint by the scalar endpoint with an explicit finite-size error.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped BigOperators

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [MeasurableSpace α]
  {T : Measure α} [IsFiniteMeasure T] [NeZero T] {v : α → ι → ℝ}
  {R lam m ε : ℝ}

local notation "Pz" => Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)

omit [Nonempty ι] [IsFiniteMeasure T] [NeZero T] in
/-- The derivative integrand `2 u_k(ξ) ⟨u_k⟩ - ⟨u_k⟩²` is integrable in the noise. -/
private theorem integrable_spike_derivative_term
    (hv : ∀ i, Measurable fun x => v x i) (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R)
    (a : SymPairs ι ⊕ ι → ℝ) (ξ : α) (k : SymPairs ι ⊕ ι) :
    Integrable (fun z => 2 * spikeFeature v k ξ * separableMean T a (spikeFeature v) ξ z k -
      separableMean T a (spikeFeature v) ξ z k ^ 2) Pz :=
  ((integrable_integral_separablePosterior (ν := T) (measurable_spikeFeature hv) a ξ
    (measurable_spikeFeature hv k) (abs_spikeFeature_le hR hR0 k)).const_mul _).sub
    (integrable_integral_separablePosterior_sq (measurable_spikeFeature hv) a ξ
      (measurable_spikeFeature hv k) (by positivity) (abs_spikeFeature_le hR hR0 k))

private theorem integral_spike_derivative_integrand_le
    (hv : ∀ i, Measurable fun x => v x i) (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R)
    (hlam : 0 ≤ lam) (ξ : α) (θ : ℝ)
    (hbin : ∀ᵐ x ∂T, |(∑ i, v ξ i * v x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    lam / Fintype.card ι * (∑ p : SymPairs ι,
        ∫ z, (2 * spikeFeature v (Sum.inl p) ξ *
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inl p) -
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inl p) ^ 2) ∂Pz) -
      lam * m * ∑ i : ι,
        ∫ z, (2 * spikeFeature v (Sum.inr i) ξ *
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inr i) -
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inr i) ^ 2) ∂Pz ≤
    -(lam * Fintype.card ι * m ^ 2 / 2) + lam * Fintype.card ι * ε ^ 2 + lam * R ^ 4 := by
  set a : SymPairs ι ⊕ ι → ℝ := spikeStrength lam m θ
  set u : SymPairs ι ⊕ ι → α → ℝ := spikeFeature v with hu_def
  have hu : ∀ k, Measurable (u k) := measurable_spikeFeature hv
  set g : (SymPairs ι ⊕ ι) → ((SymPairs ι ⊕ ι) → ℝ) → ℝ :=
    fun k z => 2 * u k ξ * separableMean T a u ξ z k - separableMean T a u ξ z k ^ 2 with hg
  have hi (k : SymPairs ι ⊕ ι) : Integrable (g k) Pz :=
    integrable_spike_derivative_term hv hR0 hR a ξ k
  have hleft := (integrable_finsetSum (univ : Finset (SymPairs ι)) fun p _ => hi (Sum.inl p))
    |>.const_mul (lam / Fintype.card ι)
  have hright := (integrable_finsetSum (univ : Finset ι) fun i _ => hi (Sum.inr i)).const_mul
    (lam * m)
  have hle := integral_mono
    (f := fun z => lam / Fintype.card ι * (∑ p, g (Sum.inl p) z) -
      lam * m * ∑ i, g (Sum.inr i) z)
    (hleft.sub hright)
    (integrable_const (-(lam * Fintype.card ι * m ^ 2 / 2) +
      lam * Fintype.card ι * ε ^ 2 + lam * R ^ 4)) fun z => by
    have := isProbabilityMeasure_separablePosterior (ν := T) hu a ξ z
    have hac : separablePosterior T a u ξ z ≪ T := by
      rw [separablePosterior_def]
      exact tilted_absolutelyContinuous _ _
    have hpair (p : SymPairs ι) (x : α) : u (Sum.inl p) x = v x p.val.1 * v x p.val.2 := by
      rw [hu_def, spikeFeature_def, Sum.elim_inl]
    have hsite (i : ι) (x : α) : u (Sum.inr i) x = v x i := by
      rw [hu_def, spikeFeature_def, Sum.elim_inr]
    simpa only [hg, separableMean_def, hpair, hsite, mul_assoc] using spike_derivative_integrand_le
        (T := separablePosterior T a u ξ z) hv hlam (hR ξ) hR (hac.ae_le hbin)
  rw [integral_sub hleft hright, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun p _ => hi (Sum.inl p)),
    integral_finsetSum _ (fun i _ => hi (Sum.inr i))] at hle
  simpa only [integral_const, probReal_univ, one_smul] using hle

/-- At fixed hidden signal, the expected log-partition function at the matrix endpoint is at
most its value at the scalar endpoint minus `lam * N * m² / 4`, with errors
`lam * N * ε² / 2` from the bin radius and `lam * R⁴ / 2` from the matrix diagonal. -/
theorem integral_separableLogZ_spikeStrength_pi_div_two_le
    (hv : ∀ i, Measurable fun x => v x i) (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R)
    (hlam : 0 ≤ lam) (hm : 0 ≤ m) (ξ : α)
    (hbin : ∀ᵐ x ∂T, |(∑ i, v ξ i * v x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    (∫ z, separableLogZ T (spikeStrength lam m (π / 2)) (spikeFeature v) ξ z ∂Pz) ≤
      (∫ z, separableLogZ T (spikeStrength lam m 0) (spikeFeature v) ξ z ∂Pz) -
        lam * Fintype.card ι * m ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
  have hd (r : ℝ) := hasDerivAt_integral_separableLogZ_spikeStrength (T := T) hv hR0 hR hlam hm ξ r
  have hle := sub_le_half_of_deriv_le hd
    (K := -(lam * Fintype.card ι * m ^ 2 / 2) + lam * Fintype.card ι * ε ^ 2 + lam * R ^ 4)
    fun r hr => by
      have hsc := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, pi_pos]))
        (cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, pi_pos], hr.2⟩)
      rw [mul_comm _ (sin r * cos r)]
      exact mul_le_mul_of_nonneg_left
        (integral_spike_derivative_integrand_le hv hR0 hR hlam ξ r hbin) hsc
  linarith only [hle]

/-- **One overlap bin at a fixed hidden signal.** For a bin `S` of positive mass, the expected
log-partition function of the spike-Wigner channel restricted to `S` is at most the expected
log-partition function of the pure-site channel on the whole space, minus `lam * N * m² / 4`, up to
the errors of `integral_separableLogZ_spikeStrength_pi_div_two_le`. -/
theorem integral_separableLogZ_spikeStrength_restrict_le {ν : Measure α} [IsFiniteMeasure ν]
    (hv : ∀ i, Measurable fun x => v x i) (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R)
    (hlam : 0 ≤ lam) (hm : 0 ≤ m) (ξ : α) {S : Set α} (hνS : ν S ≠ 0)
    (hbin : ∀ᵐ x ∂ν.restrict S,
      |(∑ i, v ξ i * v x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    (∫ z, separableLogZ (ν.restrict S) (spikeStrength lam m (π / 2)) (spikeFeature v) ξ z ∂Pz) ≤
      (∫ z, separableLogZ ν (spikeStrength lam m 0) (spikeFeature v) ξ z ∂Pz) -
        lam * Fintype.card ι * m ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
  have : NeZero (ν.restrict S) :=
    ⟨fun h => hνS (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
  have : NeZero ν := ⟨fun h => hνS (by simp [h])⟩
  have hu := measurable_spikeFeature hv
  have hub := abs_spikeFeature_le hR hR0
  have hmain := integral_separableLogZ_spikeStrength_pi_div_two_le (T := ν.restrict S) hv hR0 hR
    hlam hm ξ (ε := ε) hbin
  have hmono := integral_separableLogZ_restrict_le (ν := ν) (S := S) hu hub
    (spikeStrength lam m 0) (fun k => abs_spikeStrength_le lam m 0 k) ξ
  linarith only [hmain, hmono]


end ProbabilityTheory
