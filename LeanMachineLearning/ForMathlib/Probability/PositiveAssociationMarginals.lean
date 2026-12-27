/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PositiveAssociation
public import Mathlib.MeasureTheory.Measure.Regular
import LeanMachineLearning.ForMathlib.Probability.PositiveAssociationCriteria
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Topology.Order.OrderClosed

/-!
# Positive association is a property of the finite-dimensional marginals

A probability measure on a product `∀ t, α t` of ordered Polish spaces is positively associated as
soon as its images under the restrictions to finitely many coordinates are. The index set is
arbitrary.

For a countable index set, the increasing hull of a compact set `K` is the decreasing limit of the
increasing events "some point of `K` is below `x` in the coordinates of `I`", which depend on the
finitely many coordinates `I`. For a general index set, a measurable set depends on countably many
coordinates.

## Main results

* `ProbabilityTheory.IsPositivelyAssociated.of_forall_map_restrict`

## References

* Compare T. Lindqvist, *Association of probability measures on partially ordered spaces*,
  J. Multivariate Anal. 26 (1988).
-/

open Filter MeasureTheory Set
open scoped Topology

public section

namespace ProbabilityTheory.IsPositivelyAssociated

variable {T : Type*} {α : T → Type*} [∀ t, Preorder (α t)] [∀ t, TopologicalSpace (α t)]
  [∀ t, OrderClosedTopology (α t)]

/-- The increasing hull of a compact set in a product is determined by finitely many coordinates at
a time. -/
private theorem coe_upperClosure_eq_iInter {K : Set (∀ t, α t)} (hK : IsCompact K) :
    (upperClosure K : Set (∀ t, α t)) =
      ⋂ I : Finset T, I.restrict ⁻¹' (upperClosure (I.restrict '' K)) := by
  ext x
  simp only [SetLike.mem_coe, mem_upperClosure, mem_iInter, mem_preimage, exists_mem_image]
  refine ⟨fun ⟨k, hk, hkx⟩ I ↦ ⟨k, hk, fun i ↦ hkx i⟩, fun h ↦ ?_⟩
  obtain ⟨k, hk, hkx⟩ := hK.inter_iInter_nonempty (fun t ↦ {k | k t ≤ x t})
    (fun t ↦ isClosed_le (continuous_apply t) continuous_const) fun I ↦ by
      obtain ⟨k, hk, hkx⟩ := h I
      exact ⟨k, hk, mem_iInter₂.2 fun i hi ↦ hkx ⟨i, hi⟩⟩
  exact ⟨k, hk, fun t ↦ mem_iInter.1 hkx t⟩

variable [∀ t, MeasurableSpace (α t)] [∀ t, BorelSpace (α t)] {μ : Measure (∀ t, α t)}
  [IsProbabilityMeasure μ]

private theorem of_forall_map_restrict_of_countable [Countable T]
    [∀ t, SecondCountableTopology (α t)] [μ.InnerRegularCompactLTTop]
    (h : ∀ I : Finset T, IsPositivelyAssociated (μ.map I.restrict)) :
    IsPositivelyAssociated μ := by
  refine of_forall_isCompact fun K L hK hL ↦ ?_
  let U (K : Set (∀ t, α t)) (I : Finset T) : Set (∀ t, α t) :=
    I.restrict ⁻¹' (upperClosure (I.restrict '' K))
  have hr (I : Finset T) : Measurable (I.restrict (π := α)) := by fun_prop
  have hUm {K : Set (∀ t, α t)} (hK : IsCompact K) (I : Finset T) :
      MeasurableSet (upperClosure (I.restrict '' K) : Set (∀ i : I, α i)) :=
    (hK.image (by fun_prop : Continuous (I.restrict (π := α)))).isClosed_upperClosure.measurableSet
  have hUa (K : Set (∀ t, α t)) : Antitone (U K) := fun I J hIJ x hx ↦ by
    simp only [U, mem_preimage, SetLike.mem_coe, mem_upperClosure, exists_mem_image] at hx ⊢
    obtain ⟨k, hk, hkx⟩ := hx
    exact ⟨k, hk, fun i ↦ hkx ⟨i, hIJ i.property⟩⟩
  have hlim {V : Finset T → Set (∀ t, α t)} (hV : ∀ I, MeasurableSet (V I)) (hVa : Antitone V) :
      Tendsto (fun I ↦ μ.real (V I)) atTop (𝓝 (μ.real (⋂ I, V I))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun I ↦ (hV I).nullMeasurableSet) hVa ⟨∅, measure_ne_top _ _⟩)
  have hKL : (upperClosure K ∩ upperClosure L : Set (∀ t, α t)) = ⋂ I, U K I ∩ U L I := by
    rw [coe_upperClosure_eq_iInter hK, coe_upperClosure_eq_iInter hL, iInter_inter_distrib]
  rw [hKL, coe_upperClosure_eq_iInter hK, coe_upperClosure_eq_iInter hL]
  refine le_of_tendsto_of_tendsto' ((hlim (fun I ↦ hr I (hUm hK I)) (hUa K)).mul
    (hlim (fun I ↦ hr I (hUm hL I)) (hUa L))) (hlim (fun I ↦ (hr I (hUm hK I)).inter
      (hr I (hUm hL I))) ((hUa K).inter (hUa L))) fun I ↦ ?_
  have key := (h I).measure_mul_le_of_isUpperSet (hUm hK I) (hUm hL I)
    (upperClosure _).upper (upperClosure _).upper
  rw [Measure.map_apply (hr I) (hUm hK I), Measure.map_apply (hr I) (hUm hL I),
    Measure.map_apply (hr I) ((hUm hK I).inter (hUm hL I))] at key
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) key

/-- **Positive association is a property of the finite-dimensional marginals**, for a probability
measure on a product of ordered Polish spaces over any index set. -/
theorem of_forall_map_restrict [∀ t, PolishSpace (α t)]
    (h : ∀ I : Finset T, IsPositivelyAssociated (μ.map I.restrict)) :
    IsPositivelyAssociated μ := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine of_forall_isUpperSet fun S S' hS hS' hSu hSu' ↦ ?_
  obtain ⟨J₁, t₁, hJ₁, ht₁⟩ := MeasurableSet.eq_preimage_restrict_countable hS
  obtain ⟨J₂, t₂, hJ₂, ht₂⟩ := MeasurableSet.eq_preimage_restrict_countable hS'
  let J := J₁ ∪ J₂
  have : Countable J := (hJ₁.union hJ₂).to_subtype
  -- Extend a point of the countable product by the coordinates of a fixed point.
  let e (a : ∀ j : J, α j) (t : T) : α t := if ht : t ∈ J then a ⟨t, ht⟩ else x₀ t
  have hem : Measurable e := Measurable.of_eval fun t ↦ by
    by_cases ht : t ∈ J <;> simp only [e, ht, dite_true, dite_false] <;> fun_prop
  have hemono : Monotone e := fun a b hab t ↦ by
    by_cases ht : t ∈ J <;> simp only [e, ht, dite_true, dite_false]
    exacts [hab _, le_rfl]
  have hr : Measurable (J.domRestrict (π := α)) := by fun_prop
  have hSe {S : Set (∀ t, α t)} {J' : Set T} {t' : Set (∀ j : J', α j)} (hJ' : J' ⊆ J)
      (hS : S = J'.domRestrict ⁻¹' t') : J.domRestrict ⁻¹' (e ⁻¹' S) = S := by
    ext x
    have : J'.domRestrict (e (J.domRestrict x)) = J'.domRestrict x := by
      ext j
      simp [e, hJ' j.property]
    simp only [hS, mem_preimage, this]
  have key : IsPositivelyAssociated (μ.map (J.domRestrict (π := α))) := by
    refine of_forall_map_restrict_of_countable fun F ↦ ?_
    let F' : Finset T := F.map (Function.Embedding.subtype _)
    let r (a : ∀ i : F', α i) (i : F) : α i.val := a ⟨i.val, Finset.mem_map_of_mem _ i.property⟩
    have := (h F').map (X := r) (fun a b hab i ↦ hab _) (by fun_prop)
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at this ⊢
    exact this
  have := key.measure_mul_le_of_isUpperSet (hem hS) (hem hS') (hSu.preimage hemono)
    (hSu'.preimage hemono)
  rw [Measure.map_apply hr (hem hS), Measure.map_apply hr (hem hS'),
    Measure.map_apply hr ((hem hS).inter (hem hS')), preimage_inter] at this
  rw [hSe subset_union_left ht₁, hSe subset_union_right ht₂] at this
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) this

end ProbabilityTheory.IsPositivelyAssociated
