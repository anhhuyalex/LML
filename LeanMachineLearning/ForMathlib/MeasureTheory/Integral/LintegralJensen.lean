/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import LeanMachineLearning.ForMathlib.Probability.StrongLawLintegral

/-!
# Jensen's inequality for the lower Lebesgue integral

Mathlib states Jensen's inequality for the Bochner integral, and its finite form for modules over
a field. Neither applies to functions `φ : ℝ≥0∞ → ℝ≥0∞`. We prove the finite form over a linearly
ordered semifield, and `φ (∫⁻ u) ≤ ∫⁻ φ ∘ u` for a probability measure and a convex and lower
semicontinuous `φ`. Lower semicontinuity cannot be dropped: `φ = 0` on `[0, ∞)`, `φ ∞ = ∞` is
convex, and the inequality fails for a finite function of infinite integral.

Statlib's `DivFunction.map_lintegral_le` is the case of a continuous `φ` with `φ 1 = 0` and a
function `u` of finite integral.

## Main results

* `ConvexOn.map_sum_le_of_semifield`: the finite form.
* `ConvexOn.map_lintegral_le`: the form for lower integrals.
-/

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

/-- **Jensen's inequality** for finite sums, over a linearly ordered semifield. -/
theorem ConvexOn.map_sum_le_of_semifield {𝕜 E β ι : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β}
    (hf : ConvexOn 𝕜 s f) {t : Finset ι} {w : ι → 𝕜} {p : ι → E} (h₀ : ∀ i ∈ t, 0 ≤ w i)
    (h₁ : ∑ i ∈ t, w i = 1) (hmem : ∀ i ∈ t, p i ∈ s) :
    ∑ i ∈ t, w i • p i ∈ s ∧ f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i • f (p i) := by
  induction t using Finset.cons_induction generalizing w with
  | empty => simp at h₁
  | cons a t ha ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h₀ hmem
    rw [sum_cons] at h₁
    simp only [sum_cons]
    rcases (sum_nonneg h₀.2).eq_or_lt with hW | hW
    · have hz := (sum_eq_zero_iff_of_nonneg h₀.2).1 hW.symm
      rw [← hW, add_zero] at h₁
      rw [sum_eq_zero fun i hi => by rw [hz i hi, zero_smul],
        sum_eq_zero fun i hi => by rw [hz i hi, zero_smul], h₁]
      simpa using hmem.1
    set W := ∑ i ∈ t, w i
    have hsum : ∑ i ∈ t, W⁻¹ * w i = 1 := by rw [← mul_sum, inv_mul_cancel₀ hW.ne']
    obtain ⟨hs, hle⟩ := ih (w := fun i => W⁻¹ * w i)
      (fun i hi => mul_nonneg (inv_nonneg.2 hW.le) (h₀.2 i hi)) hsum hmem.2
    have hE : ∑ i ∈ t, w i • p i = W • ∑ i ∈ t, (W⁻¹ * w i) • p i := by
      simp only [smul_sum, smul_smul, mul_inv_cancel_left₀ hW.ne']
    have hβ : ∑ i ∈ t, w i • f (p i) = W • ∑ i ∈ t, (W⁻¹ * w i) • f (p i) := by
      simp only [smul_sum, smul_smul, mul_inv_cancel_left₀ hW.ne']
    rw [hE, hβ]
    exact ⟨hf.1 hmem.1 hs h₀.1 hW.le h₁, (hf.2 hmem.1 hs h₀.1 hW.le h₁).trans
      (add_le_add_right (smul_le_smul_of_nonneg_left hle hW.le) _)⟩

/-- **Jensen's inequality for the lower integral**: `φ (∫⁻ u) ≤ ∫⁻ φ ∘ u` for a probability
measure and a convex and lower semicontinuous function `φ` on `[0, ∞]`. The averages of `u` along
independent samples converge to `∫⁻ u`, those of `φ ∘ u` converge to `∫⁻ φ ∘ u`, and the finite
form compares them. -/
theorem ConvexOn.map_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : ConvexOn ℝ≥0 univ φ)
    (hlsc : LowerSemicontinuous φ) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) :
    φ (∫⁻ a, u a ∂μ) ≤ ∫⁻ a, φ (u a) ∂μ := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  obtain ⟨x, hx, hφx⟩ := ((ProbabilityTheory.strong_law_ae_lintegral_infinitePi μ hu).and
    (ProbabilityTheory.strong_law_ae_lintegral_infinitePi μ
      (hlsc.measurable.comp_aemeasurable hu))).exists
  obtain ⟨n, hn, hn', hn0⟩ := ((hx.eventually (hlsc _ _ hc')).and
    ((hφx.eventually_lt_const hc).and (eventually_gt_atTop 0))).exists
  have hw : ∑ _i ∈ range n, (n : ℝ≥0)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0.ne')]
  have h := (hφ.map_sum_le_of_semifield (p := fun i => u (x i)) (fun _ _ => zero_le) hw
    fun _ _ => mem_univ _).2
  simp only [ENNReal.smul_def, smul_eq_mul, ← mul_sum,
    ENNReal.coe_inv (Nat.cast_ne_zero.2 hn0.ne'), ENNReal.coe_natCast] at h
  exact (hn.trans_le h).not_gt hn'

end
