/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Bounds on product measures from sections

Two small tools for conditioning arguments on a product `μ ⊗ ν` of probability spaces:

* `MeasureTheory.measure_prod_le_of_ae_section_le`: if every `ν`-section `{b | (a, b) ∈ s}` of a
  measurable event `s` has measure at most `c`, then `(μ ⊗ ν) s ≤ c`;
* `MeasureTheory.measureReal_prod_compl_le`: the complement of a rectangle `s ×ˢ t` has
  `(μ ⊗ ν)`-probability at most `μ sᶜ + ν tᶜ`;
* `MeasureTheory.measure_prod_preimage_swap`: swapping the two factors of a product does not change
  the measure of any event pulled back along `Prod.swap` (`measure_prod_swap_le` is the inequality
  form);
* `MeasureTheory.measure_prod_le_add`: if the sections of `s` have measure at most `c` off a set
  `E`, then `(μ ⊗ ν) s ≤ μ E + c`;
* `MeasureTheory.lintegral_min_one_ofReal_le`: a truncated integrand `min 1 (ofReal (f x))` that
  is at most `c` off an event `E` has integral at most `μ E + ofReal c`. This turns the integrated
  Chebyshev bounds of `NTK/Initialization/GaussianConditioning.lean` into probability bounds;
* `MeasureTheory.Measure.prod_prod_le_mul`: `(μ ⊗ ν) (s ×ˢ t) ≤ μ s * ν t` for all sets, with no
  s-finiteness hypothesis;
* `MeasureTheory.Measure.ae_prod_of_forall_ae`: on a product whose first factor is countable, a
  property that holds almost everywhere in every section holds almost everywhere, with no
  measurability hypothesis.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **A product measure is bounded by the sup of its sections.** If every section
`{b | (a, b) ∈ s}` of the measurable set `s` has `ν`-measure at most `c` (for `μ`-a.e. `a`), then
`(μ ⊗ ν) s ≤ c`, when `μ` is a probability measure. -/
theorem measure_prod_le_of_ae_section_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) {c : ℝ≥0∞} (h : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' s) ≤ c) :
    (μ.prod ν) s ≤ c := by
  rw [Measure.prod_apply hs]
  calc ∫⁻ a, ν (Prod.mk a ⁻¹' s) ∂μ ≤ ∫⁻ _, c ∂μ := lintegral_mono_ae h
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- **A truncated integrand that is small off an event.** If `f x ≤ c` for all `x ∉ E`, with `E`
measurable and `μ` a probability measure, then `∫⁻ min 1 (ofReal (f x)) ≤ μ E + ofReal c`. -/
theorem lintegral_min_one_ofReal_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) {f : α → ℝ} {c : ℝ}
    (hf : ∀ x, x ∉ E → f x ≤ c) :
    ∫⁻ x, min 1 (ENNReal.ofReal (f x)) ∂μ ≤ μ E + ENNReal.ofReal c := by
  calc ∫⁻ x, min 1 (ENNReal.ofReal (f x)) ∂μ
      ≤ ∫⁻ x, (E.indicator (1 : α → ℝ≥0∞) x + ENNReal.ofReal c) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ E
        · simp only [Set.indicator_of_mem hx]
          exact (min_le_left _ _).trans le_self_add
        · simp only [Set.indicator_of_notMem hx, zero_add]
          exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (hf x hx))
    _ = μ E + ENNReal.ofReal c := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hE, lintegral_const,
          measure_univ, mul_one]

/-- **An event of a product space, off a small event of the first factor.** If the section of `s`
at `x` has measure at most `c` for all `x ∉ E`, then `s` has measure at most `μ E + c`. The set `E`
need not be measurable. -/
theorem measure_prod_le_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) {E : Set α} {c : ℝ≥0∞}
    (h : ∀ x ∉ E, ν (Prod.mk x ⁻¹' s) ≤ c) : μ.prod ν s ≤ μ E + c := by
  rw [Measure.prod_apply₀ hs]
  calc ∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ ≤ ∫⁻ x, ((toMeasurable μ E).indicator 1 x + c) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ toMeasurable μ E
        · rw [Set.indicator_of_mem hx]
          exact prob_le_one.trans le_self_add
        · exact (h x fun hE => hx (subset_toMeasurable μ E hE)).trans le_add_self
    _ = μ E + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one
          (measurableSet_toMeasurable _ _), measure_toMeasurable, lintegral_const, measure_univ,
          mul_one]

/-- **Union bound for the complement of a rectangle.** For probability measures `μ` and `ν`,
`(μ ⊗ ν) (s ×ˢ t)ᶜ ≤ μ sᶜ + ν tᶜ`, since `(s ×ˢ t)ᶜ = sᶜ ×ˢ univ ∪ univ ×ˢ tᶜ`. -/
theorem measureReal_prod_compl_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (s : Set α) (t : Set β) : (μ.prod ν).real (s ×ˢ t)ᶜ ≤ μ.real sᶜ + ν.real tᶜ := by
  rw [Set.compl_prod_eq_union]
  refine (measureReal_union_le _ _).trans_eq ?_
  simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]

/-- **Swapping the factors of a product measure** preserves the measure of every event, measurable
or not, since `Prod.swap` is a measurable equivalence. -/
theorem measure_prod_preimage_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] (E : Set (β × α)) :
    (μ.prod ν) {x | x.swap ∈ E} = (ν.prod μ) E := by
  rw [← Measure.prod_swap (μ := μ) (ν := ν)]
  exact ((MeasurableEquiv.prodComm (α := α) (β := β)).map_apply E).symm

/-- **Swapping the factors of a product measure** (inequality form of
`measure_prod_preimage_swap`). -/
theorem measure_prod_swap_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] (E : Set (β × α)) :
    (μ.prod ν) {x | x.swap ∈ E} ≤ (ν.prod μ) E :=
  (measure_prod_preimage_swap μ ν E).le

/-- On a product whose first factor is countable, a property that holds almost everywhere in the
second variable for every value of the first holds almost everywhere on the product. No
measurability of the property is needed. -/
theorem Measure.ae_prod_of_forall_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α × β → Prop}
    (h : ∀ a, ∀ᵐ b ∂ν, p (a, b)) : ∀ᵐ x ∂μ.prod ν, p x := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ a, {a} ×ˢ {b | ¬p (a, b)}) ?_
    (measure_iUnion_null fun a => ?_)
  · rintro ⟨a, b⟩ hx
    exact Set.mem_iUnion.2 ⟨a, rfl, hx⟩
  · rw [Measure.prod_prod, ae_iff.1 (h a), mul_zero]

/-- The product measure of a rectangle is at most the product of the measures of its sides, with no
s-finiteness hypothesis. For s-finite `ν` this is an equality, `Measure.prod_prod`. -/
theorem Measure.prod_prod_le_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s : Set α) (t : Set β) :
    μ.prod ν (s ×ˢ t) ≤ μ s * ν t := by
  classical
  set S := toMeasurable μ s
  set T := toMeasurable ν t
  calc
    μ.prod ν (s ×ˢ t) ≤ μ.prod ν (S ×ˢ T) := by gcongr <;> apply subset_toMeasurable
    _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' (S ×ˢ T)) ∂μ :=
      Measure.prod_apply_le ((measurableSet_toMeasurable _ _).prod (measurableSet_toMeasurable _ _))
    _ = μ S * ν T := by
      simp_rw [S, Set.mk_preimage_prod_right_eq_if, measure_if,
        lintegral_indicator (measurableSet_toMeasurable _ _), lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    _ = μ s * ν t := by rw [measure_toMeasurable, measure_toMeasurable]

end MeasureTheory

end
