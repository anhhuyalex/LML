/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# Test functions that are Lipschitz for a general cost on a set of full measure

`enorm_integral_sub_le_transportCost` needs a function that is Lipschitz for the extended distance
of a pseudo-extended metric space on the whole space. Often the cost is a different one (an `ℓ¹`
cost on a coordinate subset, as in Talagrand's (6.68)) and the function is controlled only on a set
of full measure for both measures (the cube `[-1, 1]^ι` of magnetizations). The statement here is
for an arbitrary cost `c` and an arbitrary set.

## Main declarations

* `MeasureTheory.enorm_integral_sub_le_transportCost_of_lipschitzOn`.
* `MeasureTheory.norm_integral_sub_le_of_transportCost_le`: the same with real constants.
-/

@[expose] public section

open TauCeti

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lipschitz test functions for a general cost, on a set of full measure.** If
`‖g x - g y‖ₑ ≤ K c(x, y)` for `x, y` in a set `s` of full `μ`- and `ν`-measure, `K ≠ 0`, and `g`
is integrable for both measures, then `‖∫ g dμ - ∫ g dν‖ₑ ≤ K · transportCost c μ ν`. -/
theorem enorm_integral_sub_le_transportCost_of_lipschitzOn {μ ν : Measure α} {c : α × α → ℝ≥0∞}
    {g : α → E} {K : ℝ≥0} (hK : K ≠ 0) {s : Set α} (hμ : ∀ᵐ x ∂μ, x ∈ s)
    (hν : ∀ᵐ x ∂ν, x ∈ s) (hg : ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ₑ ≤ K * c (x, y))
    (hgμ : Integrable g μ) (hgν : Integrable g ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ K * transportCost c μ ν := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by simpa using hK
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top)]
  refine le_transportCost fun π hπ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  obtain ⟨h₁, h₂⟩ := hπ
  subst h₁ h₂
  have i₁ : Integrable (fun p : α × α => g p.1) π := hgμ.comp_measurable measurable_fst
  have i₂ : Integrable (fun p : α × α => g p.2) π := hgν.comp_measurable measurable_snd
  have a₁ : ∀ᵐ p ∂π, p.1 ∈ s := ae_of_ae_map measurable_fst.aemeasurable hμ
  have a₂ : ∀ᵐ p ∂π, p.2 ∈ s := ae_of_ae_map measurable_snd.aemeasurable hν
  rw [Measure.fst, Measure.snd, integral_map measurable_fst.aemeasurable hgμ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hgν.aestronglyMeasurable, ← integral_sub i₁ i₂,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [a₁, a₂] with p hp₁ hp₂
  exact hg p.1 hp₁ p.2 hp₂

/-- **Lipschitz test functions for a general cost, with real constants.** If
`‖g x - g y‖ ≤ K c(x, y)` for `x, y` in a set `s` of full `μ`- and `ν`-measure, `K > 0`, `g` is
integrable for both measures and the transport cost is at most `r`, then
`‖∫ g dμ - ∫ g dν‖ ≤ K r`. -/
theorem norm_integral_sub_le_of_transportCost_le {μ ν : Measure α} {c : α × α → ℝ≥0∞}
    {g : α → E} {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) {s : Set α} (hμ : ∀ᵐ x ∂μ, x ∈ s)
    (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, ENNReal.ofReal ‖g x - g y‖ ≤ ENNReal.ofReal K * c (x, y))
    (hgμ : Integrable g μ) (hgν : Integrable g ν)
    (hc : transportCost c μ ν ≤ ENNReal.ofReal r) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ ≤ K * r := by
  have h := enorm_integral_sub_le_transportCost_of_lipschitzOn (K := K.toNNReal)
    (Real.toNNReal_pos.2 hK).ne' hμ hν
    (fun x hx y hy => by rw [← ofReal_norm]; exact hg x hx y hy) hgμ hgν
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le hr), ofReal_norm,
    ENNReal.ofReal_mul hK.le]
  exact h.trans (mul_le_mul_right hc _)

end MeasureTheory

namespace MeasureTheory

section PiFinset

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] [PseudoEMetricSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α]

/-- **Tensorization on a subset of the coordinates.** For probability measures on a finite product
and the `ℓ¹` cost on the coordinates of a set `K`, the transport cost between the product measures
is at most the sum over `K` of the transport costs between the factors. -/
theorem transportCost_pi_finset_le (K : Finset ι) (μ ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    transportCost (fun z : (ι → α) × (ι → α) => ∑ i ∈ K, edist (z.1 i) (z.2 i))
        (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i ∈ K, transportCost (fun z : α × α => edist z.1 z.2) (μ i) (ν i) := by
  classical
  have h := transportCost_pi_le (fun i (z : α × α) => if i ∈ K then edist z.1 z.2 else 0)
    (fun i => by
      by_cases hi : i ∈ K
      · simpa only [hi, ite_true] using measurable_edist
      · simp only [hi, ite_false]; exact measurable_const) μ ν
  have e1 : ∀ x y : ι → α, ∑ i, (if i ∈ K then edist (x i) (y i) else 0) =
      ∑ i ∈ K, edist (x i) (y i) := fun x y => by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  simp only [e1] at h
  refine h.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
  have h0 : ∀ i, ¬ i ∈ K → transportCost (fun z : α × α => (if i ∈ K then edist z.1 z.2 else 0))
      (μ i) (ν i) = 0 := fun i hi => by
    simp only [hi, ite_false]
    refine le_antisymm ?_ bot_le
    refine (transportCost_le_lintegral (π := (μ i).prod (ν i))
      ⟨Measure.fst_prod, Measure.snd_prod⟩ _).trans ?_
    simp
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ i ∈ K) fun i hi =>
    h0 i (Finset.mem_filter.1 hi).2, add_zero]
  refine le_of_eq (Finset.sum_congr (by ext; simp) fun i hi => ?_)
  simp only [hi, ite_true]

end PiFinset

end MeasureTheory
