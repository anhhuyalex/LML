/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Empirical measures of finite families

For a finite family of points `x : ι → α`, the empirical measure
`empiricalMeasure x = (card ι)⁻¹ • ∑ i, dirac (x i)` is the uniform average of the Dirac masses at
the points.  It is a probability measure as soon as `ι` is nonempty, and integrating against it is
averaging over the family (`integral_empiricalMeasure`).

This is the finite-index case of the empirical measures studied in optimal transport (see
`TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical`); it carries no dependency on that
repository and no neural-network content, so that mean-field limits of neuron ensembles can reuse
it verbatim.

## Main declarations

* `MeasureTheory.empiricalMeasure`: the measure `(card ι)⁻¹ • ∑ i, dirac (x i)`.
* `MeasureTheory.empiricalMeasure_comp_equiv`: the empirical measure is invariant under reindexing.
* `MeasureTheory.empiricalMeasure_apply`: `empiricalMeasure x s = (card ι)⁻¹ * ∑ i, 1_s (x i)`
  for a measurable set `s`.
* `MeasureTheory.measurable_empiricalMeasure`: the empirical measure is a measurable function of
  the family (for the Giry σ-algebra).
* `MeasureTheory.map_empiricalMeasure`: pushing an empirical measure forward is the empirical
  measure of the image family.
* `MeasureTheory.integral_empiricalMeasure`, `MeasureTheory.lintegral_empiricalMeasure`:
  `∫ g ∂(empiricalMeasure x) = (card ι)⁻¹ • ∑ i, g (x i)`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {ι α E : Type*} [Fintype ι] [MeasurableSpace α]

/-- The empirical measure `(card ι)⁻¹ • ∑ i, dirac (x i)` of a finite family of points. -/
noncomputable def empiricalMeasure (x : ι → α) : Measure α :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

lemma empiricalMeasure_univ [Nonempty ι] (x : ι → α) : empiricalMeasure x Set.univ = 1 := by
  have h0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  simp [empiricalMeasure, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)]

instance instIsProbabilityMeasureEmpiricalMeasure [Nonempty ι] (x : ι → α) :
    IsProbabilityMeasure (empiricalMeasure x) :=
  ⟨empiricalMeasure_univ x⟩

/-- The empirical measure of an empty family is zero. -/
instance instIsZeroOrProbabilityMeasureEmpiricalMeasure (x : ι → α) :
    IsZeroOrProbabilityMeasure (empiricalMeasure x) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨.inl (by simp [empiricalMeasure])⟩
  · infer_instance

/-- Reindexing the family by an equivalence does not change its empirical measure. -/
lemma empiricalMeasure_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x : ι → α) :
    empiricalMeasure (x ∘ e) = empiricalMeasure x := by
  simp only [empiricalMeasure, Fintype.card_congr e, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i => Measure.dirac (x i))]

/-- Pushing an empirical measure forward along a measurable map is the empirical measure of the
image family. -/
lemma map_empiricalMeasure {β : Type*} [MeasurableSpace β] (x : ι → α) {f : α → β}
    (hf : Measurable f) : (empiricalMeasure x).map f = empiricalMeasure (f ∘ x) := by
  rw [empiricalMeasure, empiricalMeasure, ← Measure.mapₗ_apply_of_measurable hf, map_smul, map_sum]
  simp [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf]

/-- The empirical measure of a measurable set is the fraction of the family lying in it. -/
lemma empiricalMeasure_apply (x : ι → α) {s : Set α} (hs : MeasurableSet s) :
    empiricalMeasure x s = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, s.indicator 1 (x i) := by
  simp only [empiricalMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]

/-- Repeating each entry of `x : ι → α` uniformly over a nonempty finite type `κ` does not change
its empirical measure. -/
lemma empiricalMeasure_comp_fst {κ : Type*} [Fintype κ] [Nonempty ι] [Nonempty κ] (x : ι → α) :
    empiricalMeasure (fun p : ι × κ => x p.1) = empiricalMeasure x := by
  have hι0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  have hκ0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
  have hκt : (Fintype.card κ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  ext s hs
  rw [empiricalMeasure_apply _ hs, empiricalMeasure_apply _ hs, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hι0) (Or.inl (ENNReal.natCast_ne_top _)), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm ((Fintype.card ι : ℝ≥0∞)⁻¹), mul_comm ((Fintype.card κ : ℝ≥0∞)⁻¹), mul_assoc,
    ← mul_assoc ((Fintype.card κ : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hκ0 hκt, one_mul]

/-- The `ℝ`-valued version of `empiricalMeasure_apply`. -/
theorem empiricalMeasure_apply_toReal (x : ι → α) {s : Set α} (hs : MeasurableSet s) :
    (empiricalMeasure x s).toReal =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, s.indicator (1 : α → ℝ) (x i) := by
  have h : ∀ y, (s.indicator (1 : α → ℝ≥0∞) y).toReal = s.indicator (1 : α → ℝ) y := fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  rw [empiricalMeasure_apply x hs, ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => by
    by_cases hy : x i ∈ s <;> simp [hy]]
  simp [h]

/-- The empirical measure `(card ι)⁻¹ ∑_i δ_{x i}` is a measurable function of the family `x`
(for the Giry σ-algebra on measures). -/
theorem measurable_empiricalMeasure :
    Measurable fun x : ι → α => empiricalMeasure x := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [empiricalMeasure_apply _ hs]
  exact Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator hs).comp (measurable_pi_apply i)) _

/-- The expected empirical measure of a nonempty family with identical marginal laws is
that common law. The coordinates may be dependent. -/
theorem bind_empiricalMeasure_eq_of_map_eq [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {x : Ω → ι → α} (hx : Measurable x) {ν : Measure α}
    (hlaw : ∀ i, P.map (fun ω => x ω i) = ν) :
    P.bind (fun ω => empiricalMeasure (x ω)) = ν := by
  ext s hs
  have hm (i : ι) : Measurable fun ω => x ω i := (measurable_pi_apply i).comp hx
  have hM : Measurable fun ω => empiricalMeasure (x ω) := measurable_empiricalMeasure.comp hx
  rw [Measure.bind_apply hs hM.aemeasurable]
  simp_rw [empiricalMeasure_apply _ hs]
  have hi (i : ι) : Measurable fun ω => s.indicator (1 : α → ℝ≥0∞) (x ω i) :=
    (measurable_one.indicator hs).comp (hm i)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hi i),
    lintegral_finsetSum _ fun i _ => hi i]
  have h (i : ι) : ∫⁻ ω, s.indicator (1 : α → ℝ≥0∞) (x ω i) ∂P = ν s := by
    rw [← lintegral_map (measurable_one.indicator hs) (hm i), hlaw i]
    simp [lintegral_indicator, hs]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp : (Fintype.card ι : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _),
    one_mul]

section MeasurableSingletonClass

variable [MeasurableSingletonClass α]

/-- Every function is integrable for an empirical measure. -/
theorem integrable_empiricalMeasure [NormedAddCommGroup E] (x : ι → α) (f : α → E) :
    Integrable f (empiricalMeasure x) := by
  cases isEmpty_or_nonempty ι
  · simp [empiricalMeasure]
  · exact (integrable_finsetSum_measure.2 fun _ _ => integrable_dirac (by simp)).smul_measure
      (by simp)

/-- Integrating against an empirical measure is averaging over the family. No measurability or
integrability hypothesis is needed, since every function is integrable against a finite sum of
Dirac masses on a space with measurable singletons. -/
theorem integral_empiricalMeasure [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : ι → α) (g : α → E) :
    ∫ y, g y ∂(empiricalMeasure x) = (Fintype.card ι : ℝ)⁻¹ • ∑ i, g (x i) := by
  rw [empiricalMeasure, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
  simp [ENNReal.toReal_inv]

/-- The `ℝ≥0∞`-valued version of `integral_empiricalMeasure`. -/
theorem lintegral_empiricalMeasure (x : ι → α) (g : α → ℝ≥0∞) :
    ∫⁻ y, g y ∂(empiricalMeasure x) = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, g (x i) := by
  simp [empiricalMeasure, lintegral_finsetSum_measure, lintegral_dirac]

end MeasurableSingletonClass

end MeasureTheory
