/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SeparableChannelCover
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeBin

/-!
# Overlap bins of the spike-Wigner upper bound at a fixed hidden signal

For a finite measurable cover of the prior by overlap bins (of either sign), the expected
log-partition function of the spike-Wigner channel at a fixed hidden signal is bounded by the
largest per-bin bound, up to a `log |κ| / t` term and a sub-Gaussian fluctuation term.

## Main results

* `ProbabilityTheory.integral_separableLogZ_spike_restrict_le_signed`: the per-bin inequality of
  `SpikeBin.lean` for an overlap of either sign (the hidden signal is reflected for negative
  overlap).
* `ProbabilityTheory.integral_separableLogZ_spike_le_of_bins`: the bound over a finite cover.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

omit [Nonempty ι] in
/-- At the angle `π / 2` the strengths do not depend on the scalar strength `m`. -/
theorem spikeStrength_pi_div_two (lam m m' : ℝ) :
    spikeStrength (ι := ι) lam m (π / 2) = spikeStrength lam m' (π / 2) := by
  simp [spikeStrength_def]

/-- **One signed overlap bin.** For a bin with overlap `m` of either sign, use the hidden signal
`σ x₀` with `σ = ±1` so that the overlap becomes `σ m = |m|`. -/
theorem integral_separableLogZ_spike_restrict_le_signed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {v : (ι → ℝ) → ι → ℝ} (hv : ∀ i, Measurable fun x => v x i)
    (hvb : ∀ x i, |v x i| ≤ R) (hvid : ∀ x i, |x i| ≤ R → v x i = x i) {lam m ε σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : σ = 1 ∨ σ = -1) (hσm : 0 ≤ σ * m) {x₀ : ι → ℝ}
    (hx₀ : ∀ i, |x₀ i| ≤ R) {S : Set (ι → ℝ)} (hS : MeasurableSet S)
    (hνS : Measure.pi (fun _ : ι => μ) S ≠ 0)
    (hbin : ∀ x ∈ S, |(∑ i, x₀ i * x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    (∫ z, separableLogZ ((Measure.pi fun _ : ι => μ).restrict S) (spikeStrength lam 0 (π / 2))
        (spikeFeature v) x₀ z ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)) ≤
      (∑ i : ι, ∫ ω, Real.log (scalarChannelZ μ (lam * (σ * m))
        (√(lam * (σ * m)) * (σ * x₀ i) + ω)) ∂gaussianReal 0 1) -
        lam * Fintype.card ι * m ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσx (i : ι) : |σ * x₀ i| ≤ R := by
    rw [abs_mul]
    rcases hσ with rfl | rfl <;> simpa using hx₀ i
  have hbin' : ∀ x ∈ S, |(∑ i, (σ * x₀ i) * x i) - Fintype.card ι * (σ * m)| ≤
      Fintype.card ι * ε := by
    intro x hx
    have : (∑ i, (σ * x₀ i) * x i) - Fintype.card ι * (σ * m) =
        σ * ((∑ i, x₀ i * x i) - Fintype.card ι * m) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
      ring
    rw [this, abs_mul]
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hσ1, one_mul]
    exact hbin x hx
  have key := integral_separableLogZ_spike_restrict_le μ hμ hv hvb hvid hlam hσm hσx hS hνS hbin'
  have hsig : ∀ k, spikeStrength (ι := ι) lam 0 (π / 2) k * spikeFeature v k x₀ =
      spikeStrength (ι := ι) lam 0 (π / 2) k * spikeFeature v k (fun i => σ * x₀ i) := by
    rintro (p | i)
    · have h1 (j : ι) : v x₀ j = x₀ j := hvid x₀ j (hx₀ j)
      have h2 (j : ι) : v (fun i => σ * x₀ i) j = σ * x₀ j := hvid _ j (hσx j)
      simp only [spikeFeature_def, Sum.elim_inl, h1, h2]
      congr 1
      calc x₀ p.val.1 * x₀ p.val.2 = σ ^ 2 * (x₀ p.val.1 * x₀ p.val.2) := by rw [hσ2, one_mul]
        _ = σ * x₀ p.val.1 * (σ * x₀ p.val.2) := by ring
    · simp [spikeStrength_def]
  have hflip : (∫ z, separableLogZ ((Measure.pi fun _ : ι => μ).restrict S)
        (spikeStrength lam 0 (π / 2)) (spikeFeature v) x₀ z
          ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)) =
      ∫ z, separableLogZ ((Measure.pi fun _ : ι => μ).restrict S)
        (spikeStrength lam (σ * m) (π / 2)) (spikeFeature v) (fun i => σ * x₀ i) z
          ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) := by
    rw [spikeStrength_pi_div_two lam (σ * m) 0]
    exact integral_congr_ae (.of_forall fun z => separableLogZ_congr_signal hsig z)
  rw [hflip, mul_pow, hσ2, one_mul] at *
  simpa only [mul_pow, hσ2, one_mul] using key

/-- **All overlap bins at a fixed hidden signal.** A finite measurable cover of the prior by bins
`S b` with overlap `m b` (of either sign, `σ b = ±1` its sign) bounds the expected log-partition
function of the spike-Wigner channel at `θ = π / 2` by the largest bin bound `B`, plus a
`log |κ| / t` term from the number of bins and a sub-Gaussian fluctuation term. -/
theorem integral_separableLogZ_spike_le_of_bins (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {v : (ι → ℝ) → ι → ℝ} (hv : ∀ i, Measurable fun x => v x i)
    (hvb : ∀ x i, |v x i| ≤ R) (hvid : ∀ x i, |x i| ≤ R → v x i = x i) {lam ε : ℝ}
    (hlam : 0 ≤ lam) {x₀ : ι → ℝ} (hx₀ : ∀ i, |x₀ i| ≤ R) {κ : Type*} [Fintype κ] [Nonempty κ]
    (S : κ → Set (ι → ℝ)) (hS : ∀ b, MeasurableSet (S b)) (m σ : κ → ℝ)
    (hσ : ∀ b, σ b = 1 ∨ σ b = -1) (hσm : ∀ b, 0 ≤ σ b * m b)
    (hbin : ∀ b, ∀ x ∈ S b, |(∑ i, x₀ i * x i) - Fintype.card ι * m b| ≤ Fintype.card ι * ε)
    (hcover : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), ∃ b, x ∈ S b) {B : ℝ}
    (hB : ∀ b, Measure.pi (fun _ : ι => μ) (S b) ≠ 0 →
      (∑ i : ι, ∫ ω, Real.log (scalarChannelZ μ (lam * (σ b * m b))
        (√(lam * (σ b * m b)) * (σ b * x₀ i) + ω)) ∂gaussianReal 0 1) -
        lam * Fintype.card ι * m b ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 +
        lam * R ^ 4 / 2 ≤ B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ z, separableLogZ (Measure.pi fun _ : ι => μ) (spikeStrength lam 0 (π / 2))
        (spikeFeature v) x₀ z ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) ≤
      B + (Real.log (Fintype.card κ) / t +
        (∑ _k : SymPairs ι ⊕ ι, (√(lam / Fintype.card ι) * (R * R + R)) ^ 2) * t) := by
  classical
  set ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => μ with hν
  have hnull : ∀ᵐ x ∂ν, ∀ b, ν (S b) = 0 → x ∉ S b := by
    refine ae_all_iff.2 fun b => ?_
    by_cases h : ν (S b) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx _ using hx
    · exact ae_of_all _ fun x h' => absurd h' h
  have hcover' : ∀ᵐ x ∂ν, ∃ b : {b // ν (S b) ≠ 0}, x ∈ S b.val := by
    filter_upwards [hcover, hnull] with x ⟨b, hb⟩ hn
    exact ⟨⟨b, fun h => hn b h hb⟩, hb⟩
  have hne : Nonempty {b // ν (S b) ≠ 0} := by
    obtain ⟨x, ⟨b, hb⟩, hn⟩ := (hcover.and hnull).exists
    exact ⟨⟨b, fun h => hn b h hb⟩⟩
  have : ∀ b' : {b // ν (S b) ≠ 0}, NeZero (ν.restrict (S b'.val)) := fun b' =>
    ⟨fun h => b'.property (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
  have hdom := Measure.le_sum_restrict_of_ae_mem hcover'
  have hA (k : SymPairs ι ⊕ ι) :
      |spikeStrength (ι := ι) lam 0 (π / 2) k| ≤ √(lam / Fintype.card ι) := by
    rcases k with p | i
    · simp only [spikeStrength_def, Sum.elim_inl, sin_pi_div_two, mul_one]
      exact (abs_of_nonneg (Real.sqrt_nonneg _)).le
    · simp only [spikeStrength_def, Sum.elim_inr, cos_pi_div_two, mul_zero, abs_zero]
      exact Real.sqrt_nonneg _
  have hcov := integral_separableLogZ_le_of_cover (ν := ν)
    (G := fun b' : {b // ν (S b) ≠ 0} => ν.restrict (S b'.val)) hdom (measurable_spikeFeature hv)
    (abs_spikeFeature_le hvb ((abs_nonneg _).trans (hvb x₀ (Classical.arbitrary ι))))
    (spikeStrength lam 0 (π / 2)) hA x₀ (B := B) ?_ ht0 ht1
  · refine hcov.trans ?_
    have hc : Real.log (Fintype.card {b // ν (S b) ≠ 0}) ≤ Real.log (Fintype.card κ) :=
      Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_le.2 (Fintype.card_subtype_le _))
    have := div_le_div_of_nonneg_right hc ht0.le
    linarith
  · intro b'
    have := integral_separableLogZ_spike_restrict_le_signed μ hμ hv hvb hvid hlam (hσ b'.val)
      (hσm b'.val) hx₀ (hS b'.val) b'.property (hbin b'.val)
    exact this.trans (hB b'.val b'.property)

end ProbabilityTheory
