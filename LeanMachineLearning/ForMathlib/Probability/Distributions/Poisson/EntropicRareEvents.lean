/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.FisherInformation
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.Entropy
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The entropic law of rare events for Bernoulli variables

Let `S` be a sum of independent Bernoulli variables with the parameters `p i < 1`, and let
`m = ∑ i, p i`. The relative entropy of `S` from the Poisson law with the mean `m` is at most
`(∑ i, p i ^ 3 / (1 - p i)) / m`. For `p i = m / n` this is of the order `1 / n ^ 2`.

The bound comes from `ProbabilityTheory.klDiv_map_sum_poissonMeasure_le`, for laws whose support has
no gaps. This file also shows that the condition on the support cannot be omitted: for a law on
`{0, 2}` the relative entropy from the Poisson law is larger than the scaled Fisher information.

## Main results

* `ProbabilityTheory.lintegral_poissonScore_sq_bernoulliMeasure`: the second moment of the score of
  a Bernoulli law is `p ^ 3 / (1 - p)`.
* `ProbabilityTheory.klDiv_poissonBinomialMeasure_poissonMeasure_le`: the bound for the sum.
* `ProbabilityTheory.lintegral_poissonScore_sq_div_lt_klDiv_bernoulliMeasure_two`: the
  counterexample.

## References

* I. Kontoyiannis, P. Harremoës and O. Johnson, *Entropy and the law of small numbers*, IEEE
  Transactions on Information Theory 51 (2005), 466–472.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.13.
-/

public section

open MeasureTheory Real TauCeti.Probability InformationTheory unitInterval
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The mean of a function for a two-valued law, as an upper integral. -/
private theorem lintegral_bernoulliMeasure_natural (a : ℕ) (p : I) (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂Ber(a, 0, p) = ENNReal.ofReal p * f a + ENNReal.ofReal (1 - p) * f 0 := by
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg p),
    ENNReal.ofReal_eq_coe_nnreal (unitInterval.one_sub_nonneg p)]
  rfl

/-- The mean of a two-valued law. -/
private theorem integral_natCast_bernoulliMeasure (a : ℕ) (p : I) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) Ber(a, 0, p) ∧ ∫ k, (k : ℝ) ∂Ber(a, 0, p) = p * a :=
  ⟨integrable_bernoulliMeasure _ _ _ _, by simp [integral_bernoulliMeasure]⟩

private theorem bernoulliMeasure_real_succ_eq_zero (p : I) (hp : p < 1) (k : ℕ)
    (h : Ber((1 : ℕ), 0, p).real {k} = 0) : Ber((1 : ℕ), 0, p).real {k + 1} = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [bernoulliMeasure_real_apply_singleton_right p one_ne_zero, sub_eq_zero] at h
    exact absurd (Subtype.ext h.symm) hp.ne
  · exact bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton _)
      (by simp; omega) (by simp)

/-- **The second moment of the score of a Bernoulli law.** -/
theorem lintegral_poissonScore_sq_bernoulliMeasure {p : I} (hp : p < 1) :
    ∫⁻ k, ENNReal.ofReal (poissonScore Ber((1 : ℕ), 0, p) k ^ 2) ∂Ber((1 : ℕ), 0, p) =
      ENNReal.ofReal ((p : ℝ) ^ 3 / (1 - p)) := by
  have h1 : (0 : ℝ) < 1 - p := sub_pos.2 hp
  have h2 : Ber((1 : ℕ), 0, p).real {1 + 1} = 0 :=
    bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton _)
      (by simp) (by simp)
  have hs0 : poissonScore Ber((1 : ℕ), 0, p) 0 = (p : ℝ) ^ 2 / (1 - p) := by
    rw [poissonScore_def, (integral_natCast_bernoulliMeasure 1 p).2, zero_add,
      bernoulliMeasure_real_apply_singleton_left p one_ne_zero,
      bernoulliMeasure_real_apply_singleton_right p one_ne_zero]
    push_cast
    field_simp
    ring
  have hs1 : poissonScore Ber((1 : ℕ), 0, p) 1 = -p := by
    rw [poissonScore_def, (integral_natCast_bernoulliMeasure 1 p).2, h2]
    simp
  rw [lintegral_bernoulliMeasure_natural, hs0, hs1,
    ← ENNReal.ofReal_mul (unitInterval.nonneg p), ← ENNReal.ofReal_mul h1.le,
    ← ENNReal.ofReal_add (mul_nonneg (unitInterval.nonneg p) (sq_nonneg _))
      (mul_nonneg h1.le (sq_nonneg _))]
  congr 1
  field_simp
  ring

/-- **The entropic law of rare events** (Boucheron, Lugosi and Massart, Exercise 6.13). Let `S` be
the sum of independent Bernoulli variables with the parameters `p i < 1`. The relative entropy of
`S` from the Poisson law with the same mean `m` is at most `(∑ i, p i ^ 3 / (1 - p i)) / m`. -/
theorem klDiv_poissonBinomialMeasure_poissonMeasure_le {ι : Type*} [Fintype ι] {p : ι → I}
    (hp : ∀ i, p i < 1) :
    klDiv (poissonBinomialMeasure p) (poissonMeasure (∑ i, (p i : ℝ)).toNNReal) ≤
      ENNReal.ofReal ((∑ i, (p i : ℝ) ^ 3 / (1 - p i)) / ∑ i, (p i : ℝ)) := by
  let P := Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)
  have hlaw (i : ι) : P.map (fun x ↦ x i) = Ber((1 : ℕ), 0, p i) :=
    (measurePreserving_eval (fun i ↦ Ber((1 : ℕ), 0, p i)) i).map_eq
  have hind : iIndepFun (fun (i : ι) (x : ι → ℕ) ↦ x i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hmeas (i : ι) : AEMeasurable (fun x : ι → ℕ ↦ x i) P := (measurable_pi_apply i).aemeasurable
  have hi (i : ι) := (hlaw i ▸ integral_natCast_bernoulliMeasure 1 (p i) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map fun x ↦ x i) ∧ _ = _)
  have hmean (i : ι) : ∫ x, (x i : ℝ) ∂P = p i := by
    rw [← integral_map (f := fun k : ℕ ↦ (k : ℝ)) (hmeas i) .of_discrete, (hi i).2]
    simp
  have hsum : P.map (∑ i, fun x ↦ x i) = poissonBinomialMeasure p := by
    rw [← map_sum_pi_bernoulliMeasure]
    exact congrArg P.map (by ext x; simp)
  have h0 (i : ι) : 0 ≤ (p i : ℝ) ^ 3 / (1 - p i) :=
    div_nonneg (pow_nonneg (unitInterval.nonneg _) _) (unitInterval.one_sub_nonneg (p i))
  have key := klDiv_map_sum_poissonMeasure_le hmeas hind
    (fun i ↦ by rw [hlaw]; exact bernoulliMeasure_real_succ_eq_zero (p i) (hp i))
    (fun i ↦ (integrable_map_measure .of_discrete (hmeas i)).1 (hi i).1) Finset.univ
  simp only [hmean, hlaw, lintegral_poissonScore_sq_bernoulliMeasure (hp _), hsum] at key
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i] at key
  have hnn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ (p i : ℝ) := unitInterval.nonneg (p i)
  rcases (Finset.sum_nonneg hnn).eq_or_lt with h | h
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm
    rw [Finset.sum_congr rfl fun i hi ↦ show (p i : ℝ) ^ 3 / (1 - p i) = 0 by simp [hz i hi]] at key
    refine le_of_le_of_eq key ?_
    simp [← h]
  · rwa [ENNReal.ofReal_div_of_pos h]

/-- The relative entropy of a two-point law from a Poisson law. -/
private theorem klDiv_bernoulliMeasure_two {p : I} (hp : (p : ℝ) = 1 / 10) :
    klDiv Ber((2 : ℕ), 0, p) (poissonMeasure (1 / 5 : ℝ).toNNReal) =
      ENNReal.ofReal (1 / 5 + (9 / 10 * log (9 / 10) + 1 / 10 * log 5)) := by
  set ν := poissonMeasure (1 / 5 : ℝ).toNNReal with hν
  have hr : ((1 / 5 : ℝ).toNNReal : ℝ) = 1 / 5 := Real.coe_toNNReal _ (by norm_num)
  have hνpos (k : ℕ) : 0 < ν.real {k} :=
    poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.2 (by norm_num))
  have hν0 (k : ℕ) : ν {k} ≠ 0 := fun h ↦ (hνpos k).ne' (by rw [measureReal_def, h]; rfl)
  have hac : Ber((2 : ℕ), 0, p) ≪ ν := fun s hs ↦ by
    have : s = ∅ := Set.eq_empty_of_forall_notMem fun k hk ↦
      hν0 k (measure_mono_null (Set.singleton_subset_iff.2 hk) hs)
    rw [this, measure_empty]
  have hllr (k : ℕ) : llr Ber((2 : ℕ), 0, p) ν k =
      log (Ber((2 : ℕ), 0, p).real {k} / ν.real {k}) := by
    simp only [llr_def]
    rw [Measure.rnDeriv_eq_measure_singleton_div (hν0 k) (measure_ne_top _ _),
      ENNReal.toReal_div, measureReal_def, measureReal_def]
  have hν2 : ν.real {2} = exp (-(1 / 5)) / 50 := by
    rw [hν, poissonMeasure_real_singleton, hr]
    norm_num [Nat.factorial]
    ring
  have hν0' : ν.real {0} = exp (-(1 / 5)) := by
    rw [hν, poissonMeasure_real_singleton, hr]
    simp
  have hkl : ∫ k, llr Ber((2 : ℕ), 0, p) ν k ∂Ber((2 : ℕ), 0, p) =
      1 / 5 + (9 / 10 * log (9 / 10) + 1 / 10 * log 5) := by
    have e2 : (1 / 10 : ℝ) / (exp (-(1 / 5)) / 50) = 5 * exp (1 / 5) := by
      rw [exp_neg]
      field_simp
      norm_num
    have e0 : (1 - 1 / 10 : ℝ) / exp (-(1 / 5)) = 9 / 10 * exp (1 / 5) := by
      rw [exp_neg, div_inv_eq_mul]
      norm_num
    rw [integral_bernoulliMeasure, hllr, hllr, bernoulliMeasure_real_apply_singleton_left p
      two_ne_zero, bernoulliMeasure_real_apply_singleton_right p two_ne_zero, hp, hν2, hν0', e2, e0,
      log_mul (by norm_num) (exp_pos _).ne', log_mul (by norm_num) (exp_pos _).ne', log_exp]
    simp only [smul_eq_mul]
    ring
  rw [klDiv_of_ac_of_integrable hac (integrable_bernoulliMeasure _ _ _ _), hkl, probReal_univ,
    probReal_univ, add_sub_cancel_right]

/-- **The condition on the support is needed** in the bound of the relative entropy by the scaled
Fisher information, which Exercise 6.13 of Boucheron, Lugosi and Massart states for all laws on `ℕ`.
For the law with `P {2} = 1 / 10` and `P {0} = 9 / 10` the score is `-1 / 5` at both points, because
it does not see the mass at `2`. The scaled Fisher information is `1 / 5`. The relative entropy is
`1 / 5 + (9 / 10) log (9 / 10) + (1 / 10) log 5`, which is larger. -/
theorem lintegral_poissonScore_sq_div_lt_klDiv_bernoulliMeasure_two {p : I}
    (hp : (p : ℝ) = 1 / 10) :
    (∫⁻ k, ENNReal.ofReal (poissonScore Ber((2 : ℕ), 0, p) k ^ 2) ∂Ber((2 : ℕ), 0, p)) /
        ENNReal.ofReal (∫ k, (k : ℝ) ∂Ber((2 : ℕ), 0, p)) <
      klDiv Ber((2 : ℕ), 0, p)
        (poissonMeasure (∫ k, (k : ℝ) ∂Ber((2 : ℕ), 0, p)).toNNReal) := by
  have hm : ∫ k, (k : ℝ) ∂Ber((2 : ℕ), 0, p) = 1 / 5 := by
    rw [(integral_natCast_bernoulliMeasure 2 p).2, hp]
    norm_num
  have h1 : Ber((2 : ℕ), 0, p).real {1} = 0 :=
    bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton _)
      (by simp) (by simp)
  have h3 : Ber((2 : ℕ), 0, p).real {3} = 0 :=
    bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton _)
      (by simp) (by simp)
  have hs0 : poissonScore Ber((2 : ℕ), 0, p) 0 = -(1 / 5) := by
    rw [poissonScore_def, hm, zero_add, h1]
    simp
  have hs2 : poissonScore Ber((2 : ℕ), 0, p) 2 = -(1 / 5) := by
    rw [poissonScore_def, hm, h3]
    simp
  have hlog : 0 < 9 / 10 * log (9 / 10) + 1 / 10 * log 5 := by
    have h5 : log ((10 / 9) ^ 9) < log 5 := log_lt_log (by norm_num) (by norm_num)
    have h6 : log (9 / 10 : ℝ) = -log (10 / 9) := by rw [← log_inv]; norm_num
    rw [log_pow] at h5
    push_cast at h5
    linarith
  rw [hm, lintegral_bernoulliMeasure_natural, hs0, hs2, hp, ← add_mul, ← ENNReal.ofReal_add
    (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos
    (by norm_num), klDiv_bernoulliMeasure_two hp]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  linarith

end ProbabilityTheory
