/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.InformationTheory.LabelEntropy
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.ProductMarginals
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Poisson approximation in relative entropy

The number of successes among Bernoulli variables, which may be dependent, is compared with a
Poisson variable of the same mean. For the total variation distance and independent variables see
`TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`.

## Main results

* `InformationTheory.klDiv_map_toNat_poissonMeasure_le`: one Bernoulli variable.
* `InformationTheory.klDiv_map_sum_toNat_poissonMeasure_le`: the number of successes.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 4.15.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti

open scoped ENNReal NNReal

namespace InformationTheory

/-- The numerical bound behind `InformationTheory.klDiv_map_toNat_poissonMeasure_le`. -/
private theorem ofReal_add_ofReal_le_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ENNReal.ofReal (p * log (p / (exp (-p) * p)) + (1 - p) * log ((1 - p) / exp (-p)) +
      exp (-p) * (1 + p) - 1) + ENNReal.ofReal (1 - exp (-p) * (1 + p)) ≤
      ENNReal.ofReal (p ^ 2) := by
  have he : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  have hu1 : 1 - exp (-p) * (1 + p) ≤ p ^ 2 := by nlinarith
  have hu0 : 0 ≤ 1 - exp (-p) * (1 + p) := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp p) (exp_pos (-p)).le
    rw [← exp_add, neg_add_cancel, exp_zero, add_comm p] at this
    linarith
  have h2 : p * log (p / (exp (-p) * p)) = p ^ 2 := by
    rcases eq_or_ne p 0 with h0 | h0
    · simp [h0]
    · rw [div_mul_cancel_right₀ h0, log_inv, log_exp]
      ring
  have h3 : (1 - p) * log ((1 - p) / exp (-p)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp1)
      (log_nonpos (div_nonneg (sub_nonneg.2 hp1) (exp_pos _).le) ((div_le_one (exp_pos _)).2 he))
  rw [h2]
  rcases le_total 0 (p ^ 2 + (1 - p) * log ((1 - p) / exp (-p)) + exp (-p) * (1 + p) - 1)
    with h0 | h0
  · rw [← ENNReal.ofReal_add h0 hu0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_of_nonpos h0, zero_add]
    exact ENNReal.ofReal_le_ofReal hu1

/-- The relative entropy of a Bernoulli law to the Poisson law of the same mean `p` is at most `p²`.
-/
theorem klDiv_map_toNat_poissonMeasure_le (p : ℝ≥0) (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hp : ν.real {true} = p) :
    klDiv (ν.map Bool.toNat) (poissonMeasure p) ≤ ENNReal.ofReal (p ^ 2) := by
  have hf : MeasurableEmbedding Bool.toNat :=
    ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all, .of_discrete, fun _ _ ↦ .of_discrete⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hf.measurable.aemeasurable).2 inferInstance
  set η := (poissonMeasure p).comap Bool.toNat
  have hη (b : Bool) : η.real {b} = exp (-p) * (p : ℝ) ^ b.toNat := by
    have h : η.real {b} = (poissonMeasure p).real {b.toNat} := by
      rw [measureReal_def, hf.comap_apply, Set.image_singleton, measureReal_def]
    rw [h, poissonMeasure_real_singleton]
    cases b <;> simp
  have hfin : IsFiniteMeasure η := ⟨by rw [hf.comap_apply]; exact measure_lt_top _ _⟩
  have h1 : poissonMeasure p = η.map Bool.toNat +
      (poissonMeasure p).restrict (Set.range Bool.toNat)ᶜ := by
    rw [hf.map_comap, Measure.restrict_add_restrict_compl hf.measurableSet_range]
  have hν0 : ν.real {false} = 1 - p := by
    linarith [probReal_singleton_true_eq_one_sub (μ := ν)]
  have hp1 : (p : ℝ) ≤ 1 := hp ▸ measureReal_le_one
  have hac : ν ≪ η := by
    refine absolutelyContinuous_of_forall_singleton_eq_zero fun b h0 ↦ ?_
    rw [← measureReal_eq_zero_iff, hη] at h0
    rw [← measureReal_eq_zero_iff]
    cases b
    · simp [exp_ne_zero] at h0
    · rw [hp]
      simpa [exp_ne_zero] using h0
  have hrest : klDiv 0 ((poissonMeasure p).restrict (Set.range Bool.toNat)ᶜ) =
      ENNReal.ofReal (1 - η.real Set.univ) := by
    have hu : η.real Set.univ = (poissonMeasure p).real (Set.range Bool.toNat) := by
      rw [measureReal_def, hf.comap_apply, Set.image_univ, measureReal_def]
    rw [klDiv_zero_left, Measure.restrict_apply_univ, hu,
      ← probReal_compl_eq_one_sub hf.measurableSet_range, ofReal_measureReal]
  calc klDiv (ν.map Bool.toNat) (poissonMeasure p)
      ≤ klDiv (ν.map Bool.toNat) (η.map Bool.toNat) +
          klDiv 0 ((poissonMeasure p).restrict (Set.range Bool.toNat)ᶜ) := by
        conv_lhs => rw [h1, ← add_zero (ν.map Bool.toNat)]
        exact klDiv_add_le
    _ ≤ klDiv ν η + ENNReal.ofReal (1 - η.real Set.univ) := by
        rw [hrest]
        gcongr
        exact klDiv_map_le _ _ hf.measurable
    _ ≤ ENNReal.ofReal (p ^ 2) := by
        have hu : η.real Set.univ = exp (-p) * (1 + p) := by
          rw [← Finset.coe_univ, ← sum_measureReal_singleton, Fintype.sum_bool]
          simp only [hη, Bool.toNat_true, Bool.toNat_false]
          ring
        rw [klDiv_eq_ofReal_sum_log_singleton hac, probReal_univ (μ := ν), Fintype.sum_bool, hu]
        simp only [hp, hν0, hη, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, mul_one]
        exact ofReal_add_ofReal_le_sq p.coe_nonneg hp1

/-- The relative entropy of the law of finitely many bits to the product of its marginals is the sum
of their entropies minus the joint entropy. -/
private theorem klDiv_map_pi_map_eval_eq_ofReal {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) :
    klDiv (P.map fun ω i ↦ X i ω)
        (Measure.pi fun i ↦ (P.map fun ω i ↦ X i ω).map (Function.eval i)) =
      ENNReal.ofReal (∑ i, labelEntropy P (X i) - labelEntropy P fun ω i ↦ X i ω) := by
  have hXm : Measurable fun ω i ↦ X i ω := Measurable.of_eval hX
  have : IsProbabilityMeasure (P.map fun ω i ↦ X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 ‹_›
  have h4 (i : ι) : labelEntropy (P.map fun ω i ↦ X i ω) (Function.eval i) =
      labelEntropy P (X i) := by
    simp only [labelEntropy_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_measureReal_apply hXm .of_discrete]
    rfl
  have h5 : labelEntropy (P.map fun ω i ↦ X i ω) id = labelEntropy P fun ω i ↦ X i ω := by
    simp only [labelEntropy_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_measureReal_apply hXm .of_discrete]
    rfl
  rw [klDiv_pi_map_eval_eq_ofReal, h5]
  simp only [h4]

/-- **The law of rare events in relative entropy.** Let `X i` be Bernoulli variables, not
necessarily independent, with the success probabilities `p i`. The relative entropy of the law of
their number of successes to the Poisson law of the same mean is at most `∑ i, p i ^ 2` plus the sum
of the entropies of the `X i` minus their joint entropy, which is `0` for independent variables. -/
theorem klDiv_map_sum_toNat_poissonMeasure_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) {p : ι → ℝ≥0} (hp : ∀ i, P.real (X i ⁻¹' {true}) = p i) :
    klDiv (P.map fun ω ↦ ∑ i, (X i ω).toNat) (poissonMeasure (∑ i, p i)) ≤
      ENNReal.ofReal (∑ i, (p i : ℝ) ^ 2) + ENNReal.ofReal (∑ i, labelEntropy P (X i) -
        labelEntropy P fun ω i ↦ X i ω) := by
  have hXm : Measurable fun ω i ↦ X i ω := Measurable.of_eval hX
  set ρ : Measure (ι → Bool) := P.map fun ω i ↦ X i ω with hρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 ‹_›
  have hf : Measurable fun (x : ι → Bool) i ↦ (x i).toNat := .of_discrete
  have hsum : Measurable fun k : ι → ℕ ↦ ∑ i, k i := by fun_prop
  set σ := ρ.map fun (x : ι → Bool) i ↦ (x i).toNat with hσ
  have : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 ‹_›
  have hρi (i : ι) : ρ.map (Function.eval i) = P.map (X i) := by
    rw [hρ, Measure.map_map (measurable_pi_apply i) hXm]
    rfl
  have hprob (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 ‹_›
  have hσi (i : ι) : σ.map (Function.eval i) = (P.map (X i)).map Bool.toNat := by
    rw [hσ, Measure.map_map (measurable_pi_apply i) hf, ← hρi]
    exact (Measure.map_map (g := Bool.toNat) .of_discrete (measurable_pi_apply i)).symm
  have h1 : P.map (fun ω ↦ ∑ i, (X i ω).toNat) = σ.map fun k ↦ ∑ i, k i := by
    rw [hσ, hρ, Measure.map_map hf hXm, Measure.map_map hsum (hf.comp hXm)]
    rfl
  have h2 : klDiv σ (Measure.pi fun i ↦ σ.map (Function.eval i)) ≤
      ENNReal.ofReal (∑ i, labelEntropy P (X i) - labelEntropy P fun ω i ↦ X i ω) := by
    have hpi : (Measure.pi fun i ↦ ρ.map (Function.eval i)).map
        (fun (x : ι → Bool) i ↦ (x i).toNat) = Measure.pi fun i ↦ σ.map (Function.eval i) := by
      simp only [hσi, hρi]
      exact Measure.pi_map_pi (μ := fun i ↦ P.map (X i)) (f := fun _ ↦ Bool.toNat)
        fun i ↦ (Measurable.of_discrete (f := Bool.toNat)).aemeasurable
    rw [← klDiv_map_pi_map_eval_eq_ofReal hX, ← hpi]
    exact klDiv_map_le _ _ hf
  rw [h1, ← TauCeti.Probability.map_sum_pi_poissonMeasure]
  refine (klDiv_map_le _ _ hsum).trans ?_
  rw [klDiv_pi_eq_add, add_comm, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) h2
  rw [hσi]
  refine klDiv_map_toNat_poissonMeasure_le (p i) _ ?_
  rw [map_measureReal_apply (hX i) .of_discrete, hp]

end InformationTheory
