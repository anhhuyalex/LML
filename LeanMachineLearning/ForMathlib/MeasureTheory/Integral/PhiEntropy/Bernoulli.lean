/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TwoPointPhiSobolev
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Product
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.Moments.Variance

/-!
# `Φ`-Sobolev inequalities for Bernoulli variables

Let `X` be a vector of independent Bernoulli variables, not necessarily with the same law, and let
`1 ≤ r ≤ 2`. The gap `E f(X) ^ 2 - (E |f(X)| ^ r) ^ (2 / r)` is the `Φ`-entropy of `|f| ^ r` for
`Φ z = z ^ (2 / r)`. It is at most the sum over the coordinates of the mean variance of `f` in this
coordinate, times the best constant for two points. For `r = 1` this is the Efron–Stein inequality.
The limit `r → 2` of the inequality divided by `2 - r` is the logarithmic Sobolev inequality.

## Main results

* `MeasureTheory.phiEntropy_bool_le`: one variable.
* `MeasureTheory.phiEntropy_pi_bool_le`: independent variables.
* `MeasureTheory.phiEntropy_pi_bool_le_of_uniform`: independent signs, with the constant
  `(2 - r) / 4` in front of the sum of the squared differences.
* `MeasureTheory.entropy_sq_pi_bool_le`: the logarithmic Sobolev inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 14.8 and 14.9 and Corollary 14.10.
-/

public section

open Set Function ProbabilityTheory

namespace MeasureTheory

variable {r : ℝ}

/-- **The `Φ`-Sobolev inequality for one Bernoulli variable**, for `Φ z = z ^ (2 / r)`. -/
theorem phiEntropy_bool_le (h1 : 1 ≤ r) (h2 : r ≤ 2) (π : Measure Bool) [IsProbabilityMeasure π]
    (f : Bool → ℝ) : phiEntropy (fun z : ℝ => z ^ (2 / r)) π (fun x => |f x| ^ r) ≤
      Real.twoPointSobolevConstant (π.real {true}) r * Var[f; π] := by
  have hr : 0 < r := by linarith
  have hpow (x : ℝ) : (|x| ^ r) ^ (2 / r) = x ^ 2 := by
    rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ hr.ne', Real.rpow_two, sq_abs]
  have hf : π.real {false} = 1 - π.real {true} := by
    rw [probReal_singleton_true_eq_one_sub, sub_sub_cancel]
  have e : phiEntropy (fun z : ℝ => z ^ (2 / r)) π (fun x => |f x| ^ r) =
      π.real {true} * f true ^ 2 + (1 - π.real {true}) * f false ^ 2 -
        (π.real {true} * |f true| ^ r + (1 - π.real {true}) * |f false| ^ r) ^ (2 / r) := by
    simp only [phiEntropy_def, integral_fintype Integrable.of_finite, Fintype.sum_bool, hpow,
      smul_eq_mul, hf]
  rw [e, Measure.variance_bool, hf]
  rcases (measureReal_nonneg (μ := π) (s := {true})).eq_or_lt with h0 | h0
  · simp [← h0, hpow]
  rcases (measureReal_le_one (μ := π) (s := {true})).eq_or_lt with h1' | h1'
  · simp [h1', hpow]
  exact (Real.twoPoint_sub_rpow_le h0 h1' h1 h2 _ _).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The `Φ`-Sobolev inequality for independent Bernoulli variables**, for `Φ z = z ^ (2 / r)`
(Boucheron, Lugosi and Massart, Theorem 14.9). The laws of the variables may be different, and `f`
may have negative values. -/
theorem phiEntropy_pi_bool_le (h1 : 1 ≤ r) (h2 : r ≤ 2) (π : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)] (f : (ι → Bool) → ℝ) :
    phiEntropy (fun z : ℝ => z ^ (2 / r)) (Measure.pi π) (fun x => |f x| ^ r) ≤
      ∑ i, Real.twoPointSobolevConstant ((π i).real {true}) r *
        ∫ x, Var[fun y => f (update x i y); π i] ∂Measure.pi π := by
  have hr : 0 < r := by linarith
  refine ((hasJointlyConvexBregman_rpow ((one_le_div hr).2 h2)
    (div_le_self zero_le_two h1)).phiEntropy_pi_le_sum_integral π Integrable.of_finite
      (.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) r) Integrable.of_finite).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_const_mul]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun x =>
    phiEntropy_bool_le h1 h2 (π i) _

/-- **The `Φ`-Sobolev inequality for independent signs**, for `Φ z = z ^ (2 / r)` (Boucheron, Lugosi
and Massart, Theorem 14.8). -/
theorem phiEntropy_pi_bool_le_of_uniform (h1 : 1 ≤ r) (h2 : r ≤ 2) (π : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)] (hπ : ∀ i, (π i).real {true} = 1 / 2)
    (f : (ι → Bool) → ℝ) :
    phiEntropy (fun z : ℝ => z ^ (2 / r)) (Measure.pi π) (fun x => |f x| ^ r) ≤
      (2 - r) / 4 * ∑ i, ∫ x, (f (update x i true) - f (update x i false)) ^ 2 ∂Measure.pi π := by
  refine (phiEntropy_pi_bool_le h1 h2 π f).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : (π i).real {false} = 1 / 2 := by
    have := probReal_singleton_true_eq_one_sub (μ := π i)
    linarith [hπ i]
  simp only [Measure.variance_bool, hπ, hf, Real.twoPointSobolevConstant_half, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  · ring
  · exact integral_congr_ae (.of_forall fun x => sub_sq_comm _ _)

/-- The logarithmic Sobolev inequality for one Bernoulli variable, also for a constant one. -/
private theorem entropy_sq_bool_le (π : Measure Bool) [IsProbabilityMeasure π] (f : Bool → ℝ) :
    π.entropy (fun x => f x ^ 2) ≤ (Real.twoPointConstant (π.real {true}))⁻¹ * Var[f; π] := by
  have hf : π.real {false} = 1 - π.real {true} := by
    rw [probReal_singleton_true_eq_one_sub, sub_sub_cancel]
  rcases (measureReal_nonneg (μ := π) (s := {true})).eq_or_lt with h0 | h0
  · simp [Measure.entropy_def, integral_fintype Integrable.of_finite, hf, ← h0]
  rcases (measureReal_le_one (μ := π) (s := {true})).eq_or_lt with h1 | h1
  · simp [Measure.entropy_def, integral_fintype Integrable.of_finite, hf, h1]
  have h := π.twoPointConstant_mul_entropy_sq_le_variance f
  rwa [hf, Real.twoPointConstant_one_sub, ← le_inv_mul_iff₀ (Real.twoPointConstant_pos h0 h1)] at h

/-- **The logarithmic Sobolev inequality for independent Bernoulli variables** (Boucheron, Lugosi
and Massart, Corollary 14.10). It is `Real.tendsto_twoPointSobolevConstant_div` that makes it the
limit `r → 2` of `phiEntropy_pi_bool_le`; the proof uses the inequality for two points. -/
theorem entropy_sq_pi_bool_le (π : ι → Measure Bool) [∀ i, IsProbabilityMeasure (π i)]
    (f : (ι → Bool) → ℝ) : (Measure.pi π).entropy (fun x => f x ^ 2) ≤
      ∑ i, (Real.twoPointConstant ((π i).real {true}))⁻¹ *
        ∫ x, Var[fun y => f (update x i y); π i] ∂Measure.pi π := by
  rw [← phiEntropy_mul_log]
  refine (hasJointlyConvexBregman_mul_log.phiEntropy_pi_le_sum_integral π Integrable.of_finite
    (.of_forall fun x => sq_nonneg (f x)) Integrable.of_finite).trans
      (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
  exact (phiEntropy_mul_log _ _).trans_le (entropy_sq_bool_le (π i) _)

end MeasureTheory
