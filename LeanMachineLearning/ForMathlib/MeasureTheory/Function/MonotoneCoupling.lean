/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The monotone coupling of two laws

A probability measure `ν` on a product of two linear orders is *ordered* if two independent points
`z`, `z'` with the law `ν` almost surely do not cross: it does not happen that `z.1 < z'.1` and
`z'.2 < z.2`. An ordered measure is determined by its two marginals. It is the law of `(p u, t u)`,
where `p` and `t` are any two monotone functions with the right laws, for example the two quantile
functions at one uniform point.

## Main results

* `MeasureTheory.Measure.ext_of_Iic_prod_Iic`: a finite measure on a product of two linear orders is
  determined by its values on the sets `Iic x ×ˢ Iic y`.
* `MeasureTheory.map_prodMk_eq_of_monotoneOn`: the description of the ordered measures.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.6.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {α β S : Type*} [TopologicalSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [LinearOrder α] [OrderTopology α] [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β]
  [SecondCountableTopology β] [LinearOrder β] [OrderTopology β] [BorelSpace β]

/-- Two measures on a product of two linear orders, one of them finite, are equal if they agree on
all sets `Iic x ×ˢ Iic y`. -/
theorem Measure.ext_of_Iic_prod_Iic {μ ν : Measure (α × β)} [IsFiniteMeasure μ]
    (h : ∀ x y, μ (Iic x ×ˢ Iic y) = ν (Iic x ×ˢ Iic y)) : μ = ν := by
  have e1 : ∀ (ρ : Measure (α × β)) (s : Set α) {t : Set β}, MeasurableSet s → MeasurableSet t →
      (ρ.restrict (s ×ˢ univ)).map Prod.snd t = ρ (s ×ˢ t) := fun ρ s t hs ht => by
    rw [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
    congr 1
    ext z
    simp [and_comm]
  have e2 : ∀ (ρ : Measure (α × β)) {s : Set α} (t : Set β), MeasurableSet s → MeasurableSet t →
      (ρ.restrict (univ ×ˢ t)).map Prod.fst s = ρ (s ×ˢ t) := fun ρ s t hs ht => by
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    congr 1
    ext z
    simp
  have h1 : ∀ x {t : Set β}, MeasurableSet t → μ (Iic x ×ˢ t) = ν (Iic x ×ˢ t) := fun x t ht => by
    rw [← e1 μ _ measurableSet_Iic ht, ← e1 ν _ measurableSet_Iic ht]
    refine congrFun (congrArg DFunLike.coe (Measure.ext_of_Iic _ _ fun y => ?_)) t
    rw [e1 μ _ measurableSet_Iic measurableSet_Iic, e1 ν _ measurableSet_Iic measurableSet_Iic, h]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [← e2 μ t hs ht, ← e2 ν t hs ht]
  refine congrFun (congrArg DFunLike.coe (Measure.ext_of_Iic _ _ fun x => ?_)) s
  rw [e2 μ t measurableSet_Iic ht, e2 ν t measurableSet_Iic ht, h1 x ht]

/-- If one of two sets contains the other up to a null set, then the measure of the intersection is
the smaller of the two measures. -/
private theorem measure_inter_eq_min {S : Type*} [MeasurableSpace S] {μ : Measure S} {A B : Set S}
    (h : μ (A \ B) = 0 ∨ μ (B \ A) = 0) : μ (A ∩ B) = min (μ A) (μ B) := by
  rcases h with h | h
  · rw [measure_congr (Filter.inter_eventuallyEqSet_left.2 (ae_subset.2 h)),
      min_eq_left (measure_mono_ae (ae_subset.2 h))]
  · rw [measure_congr (Filter.inter_eventuallyEqSet_right.2 (ae_subset.2 h)),
      min_eq_right (measure_mono_ae (ae_subset.2 h))]

/-- **An ordered measure is the law of two monotone functions at one random point.** Let `ν` be a
probability measure on `α × β` such that two independent points with the law `ν` almost surely do
not cross. Let `p` and `t` be monotone functions on a set of full measure for a measure `μ`, whose
laws are the two marginals of `ν`. Then `ν` is the law of `u ↦ (p u, t u)`. -/
theorem map_prodMk_eq_of_monotoneOn [MeasurableSpace S] [LinearOrder S] {μ : Measure S}
    {ν : Measure (α × β)} [IsFiniteMeasure ν]
    (hν : ∀ᵐ z ∂ν.prod ν, ¬(z.1.1 < z.2.1 ∧ z.2.2 < z.1.2)) {p : S → α} {t : S → β}
    (hp : AEMeasurable p μ) (ht : AEMeasurable t μ) {s : Set S} (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hpm : MonotoneOn p s) (htm : MonotoneOn t s) (h1 : μ.map p = ν.map Prod.fst)
    (h2 : μ.map t = ν.map Prod.snd) : μ.map (fun u => (p u, t u)) = ν := by
  refine (Measure.ext_of_Iic_prod_Iic fun x y => Eq.symm ?_).symm
  have hx : μ {u | p u ≤ x} = ν {z | z.1 ≤ x} := by
    have := congrFun (congrArg DFunLike.coe h1) (Iic x)
    rwa [Measure.map_apply_of_aemeasurable hp measurableSet_Iic,
      Measure.map_apply measurable_fst measurableSet_Iic] at this
  have hy : μ {u | t u ≤ y} = ν {z | z.2 ≤ y} := by
    have := congrFun (congrArg DFunLike.coe h2) (Iic y)
    rwa [Measure.map_apply_of_aemeasurable ht measurableSet_Iic,
      Measure.map_apply measurable_snd measurableSet_Iic] at this
  have hμ : μ ({u | p u ≤ x} \ {u | t u ≤ y}) = 0 ∨ μ ({u | t u ≤ y} \ {u | p u ≤ x}) = 0 := by
    by_cases h : ∀ u ∈ s, p u ≤ x → t u ≤ y
    · exact .inl (measure_eq_zero_iff_ae_notMem.2 (hs.mono fun u hu hu' => hu'.2 (h u hu hu'.1)))
    · push Not at h
      obtain ⟨v, hv, hvx, hvy⟩ := h
      refine .inr (measure_eq_zero_iff_ae_notMem.2 (hs.mono fun u hu hu' => hu'.2 ?_))
      exact (hpm hu hv (le_of_not_ge fun h => (hvy.trans_le (htm hv hu h)).not_ge hu'.1)).trans hvx
  have hν' : ν ({z | z.1 ≤ x} \ {z | z.2 ≤ y}) = 0 ∨ ν ({z | z.2 ≤ y} \ {z | z.1 ≤ x}) = 0 := by
    rw [← mul_eq_zero, ← Measure.prod_prod]
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hν)
    simp only [not_not, mem_ofPred_eq]
    exact ⟨hz.1.1.trans_lt (not_le.1 hz.2.2), hz.2.1.trans_lt (not_le.1 hz.1.2)⟩
  rw [Measure.map_apply_of_aemeasurable (hp.prodMk ht) (measurableSet_Iic.prod measurableSet_Iic)]
  calc μ ({u | p u ≤ x} ∩ {u | t u ≤ y}) = min (μ {u | p u ≤ x}) (μ {u | t u ≤ y}) :=
        measure_inter_eq_min hμ
    _ = ν ({z | z.1 ≤ x} ∩ {z | z.2 ≤ y}) := by rw [hx, hy, measure_inter_eq_min hν']

end MeasureTheory
