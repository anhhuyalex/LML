/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeGuerra

/-!
# The endpoints of Guerra's interpolation for the spike-Wigner model

Krzakala--Zdeborová, Section 8.4.  `SpikeGuerra.lean` compares the free entropy of the
separable channel at the two endpoints `θ = 0` and `θ = π / 2` of the interpolation.  Here the
endpoints are identified with the quantities of the book:

* a coordinate of the channel with strength `0` does not change the free entropy
  (`separableFreeEntropy_elim_zero_left`, `separableFreeEntropy_elim_zero_right`);
* features that agree almost everywhere give the same free entropy
  (`separableFreeEntropy_congr_ae`), so the bounded (clamped) features of the Guerra bound can be
  replaced by the coordinates `x ↦ x i` for a prior supported in `[-R, R]`;
* at `θ = 0` the free entropy is `N` times the scalar free entropy
  (`separableFreeEntropy_site_eq_mul`), at `θ = π / 2` it is `𝔼 log Z_B`
  (`separableFreeEntropy_pairs_eq`).

## Main results

* `ProbabilityTheory.scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ`: **the lower half of
  the limit theorem (8.4)**, for every `N` and `m ≥ 0`:
  `Φ_den(lam m) - lam m² / 4 ≤ (1 / N) 𝔼 log Z_B(lam, x*, ξ)`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset

namespace ProbabilityTheory

section DropOut

variable {α K K₁ K₂ : Type*} [MeasurableSpace α] [Fintype K] [Fintype K₁] [Fintype K₂]
  {ν : Measure α} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- Coordinates with strength `0` on the left block do not enter the log-partition function. -/
theorem separableLogZ_elim_zero_left (a : K₂ → ℝ) (u₁ : K₁ → α → ℝ) (u₂ : K₂ → α → ℝ) (ξ : α)
    (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ ν (Sum.elim (fun _ => 0) a) (Sum.elim u₁ u₂) ξ z =
      separableLogZ ν a u₂ ξ fun k => z (Sum.inr k) := by
  simp [separableLogZ_def, gaussianSignalEnergy_def, separableSignal_def, Fintype.sum_sum_type]

omit [IsProbabilityMeasure ν] in
/-- Coordinates with strength `0` on the right block do not enter the log-partition function. -/
theorem separableLogZ_elim_zero_right (a : K₁ → ℝ) (u₁ : K₁ → α → ℝ) (u₂ : K₂ → α → ℝ) (ξ : α)
    (z : K₁ ⊕ K₂ → ℝ) :
    separableLogZ ν (Sum.elim a fun _ => 0) (Sum.elim u₁ u₂) ξ z =
      separableLogZ ν a u₁ ξ fun k => z (Sum.inl k) := by
  simp [separableLogZ_def, gaussianSignalEnergy_def, separableSignal_def, Fintype.sum_sum_type]

/-- **Zero-strength coordinates drop out of the free entropy** (left block). -/
theorem separableFreeEntropy_elim_zero_left {u₂ : K₂ → α → ℝ} (hu₂ : ∀ k, Measurable (u₂ k))
    (a : K₂ → ℝ) (u₁ : K₁ → α → ℝ) :
    separableFreeEntropy ν (Sum.elim (fun _ => 0) a) (Sum.elim u₁ u₂) =
      separableFreeEntropy ν a u₂ := by
  simp only [separableFreeEntropy_def, separableLogZ_elim_zero_left]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  exact (measurePreserving_pi_sum_inr (κ₁ := K₁) (κ₂ := K₂)
    (gaussianReal 0 1)).integral_comp_of_aestronglyMeasurable
    (g := separableLogZ ν a u₂ ξ)
    ((measurable_separableLogZ hu₂ a).comp measurable_prodMk_left).aestronglyMeasurable

/-- **Zero-strength coordinates drop out of the free entropy** (right block). -/
theorem separableFreeEntropy_elim_zero_right {u₁ : K₁ → α → ℝ} (hu₁ : ∀ k, Measurable (u₁ k))
    (a : K₁ → ℝ) (u₂ : K₂ → α → ℝ) :
    separableFreeEntropy ν (Sum.elim a fun _ => 0) (Sum.elim u₁ u₂) =
      separableFreeEntropy ν a u₁ := by
  simp only [separableFreeEntropy_def, separableLogZ_elim_zero_right]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  exact (measurePreserving_pi_sum_inl (κ₁ := K₁) (κ₂ := K₂)
    (gaussianReal 0 1)).integral_comp_of_aestronglyMeasurable
    (g := separableLogZ ν a u₁ ξ)
    ((measurable_separableLogZ hu₁ a).comp measurable_prodMk_left).aestronglyMeasurable

omit [IsProbabilityMeasure ν] in
/-- **Features that agree almost everywhere give the same free entropy.** -/
theorem separableFreeEntropy_congr_ae {u u' : K → α → ℝ}
    (h : ∀ᵐ x ∂ν, ∀ k, u k x = u' k x) (a : K → ℝ) :
    separableFreeEntropy ν a u = separableFreeEntropy ν a u' := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [separableLogZ_def, gaussianSignalEnergy_def, separableSignal_def, hξ]
  refine congrArg Real.log (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  simp only [hx]

end DropOut

section Endpoints

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- The sites of the channel at SNR `s`: the log-partition function is the one of the parallel
scalar problem `spikeScalarZ`. -/
theorem separableLogZ_site_eq {s : ℝ} (hs : 0 ≤ s) (μ : Measure ℝ) (ξ z : ι → ℝ) :
    separableLogZ (Measure.pi fun _ : ι => μ) (fun _ => √s) (fun i (x : ι → ℝ) => x i) ξ z =
      Real.log (spikeScalarZ μ s ξ z) := by
  have hsq : √s ^ 2 = s := sq_sqrt hs
  simp only [separableLogZ_def, spikeScalarZ_def, spikeScalarEnergy_def, gaussianSignalEnergy_def,
    separableSignal_def, scalarChannelEnergy_def]
  refine congrArg Real.log (integral_congr_ae (.of_forall fun x => ?_))
  simp only
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, hsq]
  ring

omit [LinearOrder ι] in
/-- **The endpoint `θ = 0`:** `N` parallel scalar channels, free entropy `N Φ_den(s)`. -/
theorem separableFreeEntropy_site_eq_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) [Nonempty ι] :
    separableFreeEntropy (Measure.pi fun _ : ι => μ) (fun _ => √s) (fun i (x : ι → ℝ) => x i) =
      Fintype.card ι * scalarChannelFreeEntropy μ s := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← integral_log_spikeScalarZ_div_eq (ι := ι) μ hμ hs, mul_div_cancel₀ _ hcard,
    integral_prod _ (integrable_log_spikeScalarZ μ hμ hs), separableFreeEntropy_def]
  simp only [separableLogZ_site_eq hs]

/-- **The endpoint `θ = π / 2`:** the free entropy of the spike-Wigner channel is
`𝔼 log Z_B(lam, x*, ξ)`. -/
theorem separableFreeEntropy_pairs_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (lam : ℝ) :
    separableFreeEntropy (Measure.pi fun _ : ι => μ) (fun _ : SymPairs ι => √(lam / Fintype.card ι))
        (fun p (x : ι → ℝ) => x p.val.1 * x p.val.2) =
      ∫ x₀, ∫ ξ, Real.log (spikeWignerZ μ lam x₀ ξ) ∂Measure.pi (fun _ : SymPairs ι =>
        gaussianReal 0 1) ∂Measure.pi fun _ : ι => μ := by
  have hsig : separableSignal (fun _ : SymPairs ι => √(lam / Fintype.card ι))
      (fun p (x : ι → ℝ) => x p.val.1 * x p.val.2) = spikeWignerSignal lam := by
    funext x p
    simp [separableSignal_def, spikeWignerSignal_def, mul_assoc]
  simp only [separableFreeEntropy_def, separableLogZ_def, spikeWignerZ_def,
    spikeWignerEnergy_def, hsig]

end Endpoints

section LowerBound

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Lower half of the limit theorem (Section 8.4), at every finite `N`.** For a prior supported in
`[-R, R]` and `lam, m ≥ 0`,
`Φ_den(lam m) - lam m² / 4 ≤ (1 / N) 𝔼 log Z_B(lam, x*, ξ)`. -/
theorem scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ [Nonempty ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {lam m : ℝ}
    (hlam : 0 ≤ lam) (hm : 0 ≤ m) :
    scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4 ≤
      (∫ x₀, ∫ ξ, Real.log (spikeWignerZ μ lam x₀ ξ) ∂Measure.pi (fun _ : SymPairs ι =>
        gaussianReal 0 1) ∂Measure.pi fun _ : ι => μ) / Fintype.card ι := by
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hμ.exists
    exact (abs_nonneg x).trans hx
  set ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => μ with hν
  set v : (ι → ℝ) → ι → ℝ := fun x i => max (-R) (min R (x i)) with hv
  have hvm : ∀ i, Measurable fun x : ι → ℝ => v x i := fun i =>
    measurable_const.max (measurable_const.min (measurable_pi_apply i))
  have hvb : ∀ x i, |v x i| ≤ R := fun x i => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hae : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ
  have hv_ae : ∀ᵐ x ∂ν, ∀ k, spikeFeature v k x = spikeFeature (fun y (i : ι) => y i) k x := by
    filter_upwards [hae] with x hx k
    have hxi : ∀ i, v x i = x i := fun i => by
      have h := abs_le.1 (hx i)
      simp only [hv]
      rw [min_eq_right h.2, max_eq_right h.1]
    rcases k with p | i
    · simp [spikeFeature_def, hxi]
    · simp [spikeFeature_def, hxi]
  have key := separableFreeEntropy_spike_zero_sub_le (ν := ν) hvm hR0 hvb hlam hm
  rw [separableFreeEntropy_congr_ae hv_ae, separableFreeEntropy_congr_ae hv_ae] at key
  have h0 : spikeStrength (ι := ι) lam m 0 = Sum.elim (fun _ => 0) fun _ => √(lam * m) := by
    simp [spikeStrength_def]
  have hπ : spikeStrength (ι := ι) lam m (π / 2) = Sum.elim (fun _ => √(lam / Fintype.card ι))
      fun _ => 0 := by
    simp [spikeStrength_def]
  rw [h0, hπ, spikeFeature_def, separableFreeEntropy_elim_zero_left
    (fun i => measurable_pi_apply i), separableFreeEntropy_site_eq_mul μ hμ (mul_nonneg hlam hm),
    separableFreeEntropy_elim_zero_right
      (fun p => by fun_prop),
    separableFreeEntropy_pairs_eq μ lam] at key
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [le_div_iff₀ hcard]
  have hexp : (scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4) * Fintype.card ι =
      Fintype.card ι * scalarChannelFreeEntropy μ (lam * m) - lam * Fintype.card ι * m ^ 2 / 4 := by
    ring
  linarith

end LowerBound

end ProbabilityTheory
