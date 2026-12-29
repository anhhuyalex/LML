/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Kernel.CodingLemma
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Measure preserving maps that match two partitions

Let `(S, P)` and `(α, μ)` be probability spaces, and let `p : S → F` and `a : α → F` be measurable
functions, for example the labels of the cells of two partitions. For every coupling of the laws of
`p` and `a` there is a measure preserving map from `S × [0, 1]` to `α` that realizes the coupling.
So if corresponding cells of two partitions have the same measures, then there is a measure
preserving map that maps each cell into the corresponding cell. If the measures of the cells are
only close, then there is still a measure preserving map that respects the cells outside a small
set. The additional variable in `[0, 1]` makes the atoms of `P` irrelevant.

## Main results

* `MeasureTheory.exists_measurePreserving_map_eq_coupling`: the map that realizes a coupling.
* `MeasureTheory.exists_measurePreserving_ae_eq`: the map for labels with equal laws.
* `MeasureTheory.exists_measurePreserving_measure_ne_eq`: the map for labels with different
  laws. The probability of an error is half of the total variation distance of the laws.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Lemma A.4.
-/

@[expose] public section

open TauCeti

open ProbabilityTheory
open scoped ENNReal unitInterval

namespace MeasureTheory

variable {S α F : Type*} [MeasurableSpace S] [MeasurableSpace α] [MeasurableSpace F]
  [StandardBorelSpace α] {P : Measure S} {μ : Measure α} [IsProbabilityMeasure P]
  [IsProbabilityMeasure μ] {p : S → F} {a : α → F}

/-- **Every coupling of two labels is realized by a measure preserving map.** Let `p` and `a` be
measurable functions on `S` and `α`. For every coupling `γ` of their laws there is a measure
preserving map `T` from `S × [0, 1]` to `α` such that the pair `(p s, a (T (s, u)))` has the law
`γ`. -/
theorem exists_measurePreserving_map_eq_coupling [MeasurableEq F] (hp : Measurable p)
    (ha : Measurable a) {γ : Measure (F × F)} (h1 : γ.fst = P.map p) (h2 : γ.snd = μ.map a) :
    ∃ T : S × I → α, MeasurePreserving T (P.prod volume) μ ∧
      (P.prod volume).map (fun q => (p q.1, a (T q))) = γ := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hγ : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, h1]; exact measure_univ⟩
  set ρ := γ ⊗ₘ Kernel.prodMkLeft F (condDistrib id a μ)
  have hρ : ρ.map (fun q => (q.1.2, q.2)) = μ.map fun x => (a x, x) := by
    rw [map_compProd_prodMkLeft_snd, h2]
    exact compProd_map_condDistrib ha.aemeasurable measurable_id.aemeasurable
  have hρ1 : ρ.map Prod.fst = γ := Measure.fst_compProd _ _
  have hρa : ∀ᵐ q ∂ρ, a q.2 = q.1.2 := by
    have h3 : ∀ᵐ r ∂ρ.map (fun q => (q.1.2, q.2)), a r.2 = r.1 := by
      rw [hρ, ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      exact .of_forall fun _ => rfl
    exact ae_of_ae_map (by fun_prop) h3
  obtain ⟨f, hf, hfρ⟩ := exists_coding_function (P := ρ) (X := fun q => q.1.1) (Y := fun q => q.2)
    (by fun_prop) (by fun_prop)
  have h4 : ρ.map (fun q => q.1.1) = P.map p := by
    rw [← h1, ← hρ1, Measure.fst, Measure.map_map measurable_fst measurable_fst]
    rfl
  have h5 : (P.prod volume).map (fun q : S × I => (p q.1, f (p q.1, q.2))) =
      ρ.map fun q => (q.1.1, q.2) := by
    have h6 : (P.map p).prod (volume : Measure I) = (P.prod volume).map (Prod.map p id) := by
      rw [← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]
    rw [← hfρ, h4, h6, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine ⟨fun q => f (p q.1, q.2), ⟨by fun_prop, ?_⟩, ?_⟩
  · have h6 := congrArg (Measure.map Prod.snd) h5
    have h7 := congrArg (Measure.map Prod.snd) hρ
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at h6 h7
    exact h6.trans (h7.trans Measure.map_id)
  · have h6 := congrArg (Measure.map (Prod.map id a)) h5
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at h6
    refine h6.trans (.trans (Measure.map_congr ?_) hρ1)
    filter_upwards [hρa] with q hq
    exact Prod.ext rfl hq

/-- **Labels with equal laws can be matched by a measure preserving map** (Panchenko, Lemma A.4). If
corresponding cells of two partitions of `S` and `α` have the same measures, then there is a measure
preserving map from `S × [0, 1]` to `α` that maps almost every point of each cell into the
corresponding cell. -/
theorem exists_measurePreserving_ae_eq [MeasurableEq F] (hp : Measurable p) (ha : Measurable a)
    (h : P.map p = μ.map a) :
    ∃ T : S × I → α, MeasurePreserving T (P.prod volume) μ ∧
      ∀ᵐ q ∂P.prod volume, a (T q) = p q.1 := by
  have hd : Measurable fun f : F => (f, f) := by fun_prop
  obtain ⟨T, hT, h1⟩ := exists_measurePreserving_map_eq_coupling (P := P) (μ := μ) hp ha
    (γ := (P.map p).map fun f => (f, f))
    (by rw [Measure.fst, Measure.map_map measurable_fst hd]; exact Measure.map_id)
    (by rw [Measure.snd, Measure.map_map measurable_snd hd, ← h]; exact Measure.map_id)
  have hTm := hT.measurable
  refine ⟨T, hT, ?_⟩
  have h2 : ∀ᵐ r ∂(P.prod volume).map (fun q => (p q.1, a (T q))), r.2 = r.1 := by
    rw [h1, ae_map_iff hd.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact .of_forall fun _ => rfl
  exact ae_of_ae_map (by fun_prop) h2

/-- **Partitions can be matched up to the total variation distance.** Let `p` and `a` be labels of
the points of `S` and `α`, for example the cells of two partitions. There is a measure preserving
map `T` from `S × [0, 1]` to `α` for which the labels of `s` and `T (s, u)` are different with the
least possible probability, half of the distance in total variation of the laws of the labels. -/
theorem exists_measurePreserving_measure_ne_eq [MeasurableEq F] (hp : Measurable p)
    (ha : Measurable a) :
    ∃ T : S × I → α, MeasurePreserving T (P.prod volume) μ ∧
      P.prod volume {q | p q.1 ≠ a (T q)} = etvDist (P.map p) (μ.map a) / 2 := by
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ := (exists_isCoupling_measure_ne_eq (μ := P.map p) (ν := μ.map a)
    (by simp [Measure.map_apply hp .univ, Measure.map_apply ha .univ])).1
  obtain ⟨T, hT, h4⟩ := exists_measurePreserving_map_eq_coupling hp ha h1 h2
  have hTm := hT.measurable
  refine ⟨T, hT, ?_⟩
  have hD : MeasurableSet {z : F × F | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rwa [← h4, Measure.map_apply (by fun_prop) hD] at h3

end MeasureTheory
