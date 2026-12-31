/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.LabelEntropy
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.MutualInformation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Relative entropy with respect to a product measure

The relative entropy to a product measure splits into the relative entropy to the product of the
marginals, which measures the dependence of the coordinates, and the relative entropies of the
marginals. For two factors this is `MeasureTheory.Measure.klDiv_prod_eq_add_mutualInfo` in Tau Ceti.

## Main results

* `InformationTheory.klDiv_pi_eq_add`: the decomposition for finitely many factors.
* `InformationTheory.klDiv_pi_map_eval_eq_ofReal`: for finite sets, the first term is a difference
  of Shannon entropies.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 4.12 and 4.15.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real TauCeti

namespace InformationTheory

/-- The case of the index set `Fin n` of `InformationTheory.klDiv_pi_eq_add`. -/
private theorem klDiv_pi_eq_add_fin {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (ρ : Measure (∀ i, X i)) [IsProbabilityMeasure ρ] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv ρ (Measure.pi ν) = klDiv ρ (Measure.pi fun i ↦ ρ.map (Function.eval i)) +
      ∑ i, klDiv (ρ.map (Function.eval i)) (ν i) := by
  have hprob {n : ℕ} {X : Fin n → Type _} [∀ i, MeasurableSpace (X i)] (ρ : Measure (∀ i, X i))
      [IsProbabilityMeasure ρ] (i : Fin n) : IsProbabilityMeasure (ρ.map (Function.eval i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  induction n with
  | zero =>
    have h : (Measure.pi fun i ↦ ρ.map (Function.eval i)) = Measure.pi ν := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    simp [h]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have := hprob ρ
    have : IsProbabilityMeasure (ρ.map e) :=
      (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
    have hfst : (ρ.map e).fst = ρ.map (Function.eval 0) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
      rfl
    have hsnd (i : Fin n) : (ρ.map e).snd.map (Function.eval i) =
        ρ.map (Function.eval ((0 : Fin (n + 1)).succAbove i)) := by
      rw [Measure.snd, Measure.map_map (measurable_pi_apply i) measurable_snd,
        Measure.map_map ((measurable_pi_apply i).comp measurable_snd) e.measurable]
      rfl
    have := fun i ↦ hprob (ρ.map e).snd i
    have hsplit (ν' : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν' i)] :
        klDiv ρ (Measure.pi ν') = klDiv (ρ.map (Function.eval 0)) (ν' 0) +
          klDiv (ρ.map e).snd (Measure.pi fun i ↦ ν' ((0 : Fin (n + 1)).succAbove i)) +
            mutualInfo (ρ.map e) := by
      rw [← Measure.klDiv_map_measurableEquiv ρ (Measure.pi ν') e,
        (measurePreserving_piFinSuccAbove ν' 0).map_eq, klDiv_prod_eq_add_mutualInfo, hfst]
    rw [hsplit ν, hsplit fun i ↦ ρ.map (Function.eval i), ih (ρ.map e).snd, klDiv_self]
    simp only [hsnd, Fin.sum_univ_succAbove _ (0 : Fin (n + 1))]
    ring

/-- **Relative entropy with respect to a product.** The relative entropy of a probability measure
`ρ` on a finite product to a product of probability measures `ν i` is its relative entropy to the
product of its own marginals plus the relative entropies of the marginals to the `ν i`. -/
theorem klDiv_pi_eq_add {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ρ : Measure (∀ i, X i)) [IsProbabilityMeasure ρ] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv ρ (Measure.pi ν) = klDiv ρ (Measure.pi fun i ↦ ρ.map (Function.eval i)) +
      ∑ i, klDiv (ρ.map (Function.eval i)) (ν i) := by
  let e := MeasurableEquiv.piCongrLeft X (Fintype.equivFin ι).symm
  have hρ (i : ι) : IsProbabilityMeasure (ρ.map (Function.eval i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ρ.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have hm (i) : (ρ.map e.symm).map (Function.eval i) =
      ρ.map (Function.eval ((Fintype.equivFin ι).symm i)) := by
    rw [Measure.map_map (measurable_pi_apply i) e.symm.measurable]
    rfl
  have he (ν' : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν' i)] :
      klDiv ρ (Measure.pi ν') =
        klDiv (ρ.map e.symm) (Measure.pi fun i ↦ ν' ((Fintype.equivFin ι).symm i)) := by
    rw [← Measure.klDiv_map_measurableEquiv ρ (Measure.pi ν') e.symm,
      (measurePreserving_piCongrLeft ν' (Fintype.equivFin ι).symm).symm.map_eq]
  rw [he ν, he fun i ↦ ρ.map (Function.eval i), klDiv_pi_eq_add_fin]
  simp only [hm]
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm fun i ↦ klDiv (ρ.map (Function.eval i)) (ν i)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- **Relative entropy and Shannon entropy.** On a finite product of finite sets, the relative
entropy of `ρ` to the product of its marginals is the sum of the entropies of the coordinates minus
the entropy of `ρ`. -/
theorem klDiv_pi_map_eval_eq_ofReal (ρ : Measure (∀ i, A i)) [IsProbabilityMeasure ρ] :
    klDiv ρ (Measure.pi fun i ↦ ρ.map (Function.eval i)) =
      ENNReal.ofReal (∑ i, labelEntropy ρ (Function.eval i) - labelEntropy ρ id) := by
  have hprob (i : ι) : IsProbabilityMeasure (ρ.map (Function.eval i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hmap (i : ι) (a : A i) :
      (ρ.map (Function.eval i)).real {a} = ρ.real (Function.eval i ⁻¹' {a}) :=
    map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton a)
  have hle (i : ι) (x : ∀ i, A i) : ρ.real {x} ≤ (ρ.map (Function.eval i)).real {x i} := by
    rw [hmap]
    exact measureReal_mono (by simp)
  have hpi (x : ∀ i, A i) : (Measure.pi fun i ↦ ρ.map (Function.eval i)).real {x} =
      ∏ i, (ρ.map (Function.eval i)).real {x i} := by
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hac : ρ ≪ Measure.pi fun i ↦ ρ.map (Function.eval i) := by
    refine absolutelyContinuous_of_forall_singleton_eq_zero fun x h0 ↦ ?_
    rw [Measure.pi_singleton, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    refine (measureReal_eq_zero_iff).1 (le_antisymm ((hle i x).trans_eq ?_) measureReal_nonneg)
    rw [measureReal_def, hi, ENNReal.toReal_zero]
  rw [klDiv_eq_ofReal_sum_log_singleton hac, probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1
  have h1 (x : ∀ i, A i) : ρ.real {x} * log (ρ.real {x} /
      (Measure.pi fun i ↦ ρ.map (Function.eval i)).real {x}) =
      ρ.real {x} * log (ρ.real {x}) -
        ∑ i, ρ.real {x} * log ((ρ.map (Function.eval i)).real {x i}) := by
    rcases eq_or_ne (ρ.real {x}) 0 with h0 | h0
    · simp [h0]
    have hne (i : ι) : (ρ.map (Function.eval i)).real {x i} ≠ 0 :=
      ((lt_of_le_of_ne measureReal_nonneg h0.symm).trans_le (hle i x)).ne'
    rw [hpi, log_div h0 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hne i), log_prod fun i _ ↦ hne i]
    rw [mul_sub, Finset.mul_sum]
  have h2 (i : ι) : ∑ x, ρ.real {x} * log ((ρ.map (Function.eval i)).real {x i}) =
      -labelEntropy ρ (Function.eval i) := by
    have h := integral_map (μ := ρ) (measurable_pi_apply i).aemeasurable
      (f := fun a ↦ log ((ρ.map (Function.eval i)).real {a})) .of_discrete
    rw [integral_fintype .of_finite, integral_fintype .of_finite] at h
    simp only [smul_eq_mul] at h
    rw [← h, labelEntropy_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hmap, negMulLog, neg_mul, neg_neg]
  simp only [h1, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [h2, labelEntropy_def, Set.preimage_id, negMulLog, Finset.sum_neg_distrib, neg_mul]
  ring

end InformationTheory
