/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondMomentIncrement
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Strong concavity of the field functional and uniqueness of the optimal field path

The Ising entropy of a path `q` is the supremum of `ℓ(h) + ½ ∫ h q` over the field paths `h`, where
`ℓ` is the Ising field functional. The functional `ℓ` is concave
(`SpinGlasses.monotoneFieldFunctional_concave`). This file proves that it is strongly concave in
`L²(0, 1)` on the field paths with values in `[0, T]`, with a constant that depends only on `T`. So
a bounded path `q` has at most one optimal field path, up to a set of measure zero.

The concavity comes from two properties of the coefficients of the first variation of `ℓ`. One of
them is that the coefficients increase if all the values of the field path increase by the same
number `a`. The strong concavity follows from a lower bound `κ a` of this increase. The second
derivative of `log cosh` is at least `exp (-x²)`, and a Gaussian lower bound of this form passes
through all the levels of the recursion.

## Main results

* `SpinGlasses.exists_pos_fieldDerivSecondMoment_add_mul_le`: the coefficients increase at least by
  `κ a`.
* `SpinGlasses.exists_pos_monotoneFieldFunctional_concave_add_integral_sq`: strong concavity.
* `SpinGlasses.exists_pos_add_mul_integral_sq_le_of_isingEntropy_eq`: a nearly optimal field path is
  close to the optimal one.
* `SpinGlasses.IsMonotonePath.field_ae_eq_of_isingEntropy_eq`: uniqueness of the optimal field path.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 3.5: concavity of `ℓ`. No
  source was found for the strong concavity and the uniqueness.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {T T' c : ℝ} {q h h' : ℝ → ℝ}

/-- **The second moments of a field path grow at least linearly in a common shift of its values.**
For every `K` there is a number `κ > 0` as follows. If all the values of a field path increase by
`a ≥ 0`, and the new values are at most `K`, then every second moment increases by at least `κ a`.
The number `κ` does not depend on the partition. -/
theorem exists_pos_fieldDerivSecondMoment_add_mul_le {K : ℝ} (hK : 0 ≤ K) :
    ∃ κ > 0, ∀ {k : ℕ} {ζ h h' : ℕ → ℝ}, IsStepPath k ζ h → IsStepPath k ζ h' → h' k ≤ K →
      ∀ {a : ℝ}, 0 ≤ a → (∀ i < k, h' (i + 1) = h (i + 1) + a) → ∀ p < k,
        fieldDerivSecondMoment k ζ h (p + 1) + κ * a ≤ fieldDerivSecondMoment k ζ h' (p + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have h5 (x : ℝ) : 1 * Real.exp (-(1 * x ^ 2)) ≤
      deriv (deriv fun x => Real.log (Real.cosh x)) x := by
    have hc := Real.cosh_pos x
    rw [Real.deriv_log_cosh, Real.deriv_tanh_eq, Real.exp_neg]
    have e : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]
      field_simp
      ring
    beta_reduce
    rw [e, one_mul, one_mul]
    refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ hc.le (Real.cosh_le_exp_half_sq x)
      2).trans_eq ?_)
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  obtain ⟨κ, hκ, H⟩ := exists_pos_parisiDerivSecondMoment_add_mul_le h1 h2 h3 h4
    (fun x => by simp only [Real.cosh_neg]) one_pos one_pos h5 hK
  refine ⟨κ, hκ, fun {k ζ h h'} hh hh' hhK {a} ha heq p hp => ?_⟩
  have h0 := hh.value_le_succ (p := 0) (by omega)
  refine H (δ := fun p => √(h (p + 1) - h p)) (δ' := fun p => √(h' (p + 1) - h' p))
    hh.weight_zero (fun q hq => ⟨hh.weight_nonneg hq.le, hh.weight_le_one hq.le⟩) hp ha
    (Real.sqrt_nonneg _) ?_ (fun q hq => ?_) ?_
  · rw [Real.sq_sqrt (by linarith), hh.value_zero, hh'.value_zero, heq 0 (by omega)]
    ring_nf
  · rw [heq (q + 1) hq, heq q (by omega), add_sub_add_right_eq_sub]
  · rw [Finset.sum_congr rfl fun q hq =>
      Real.sq_sqrt (sub_nonneg.2 (hh'.value_le_succ (Finset.mem_range.1 hq))),
      Finset.sum_range_sub, hh'.value_zero, sub_zero]
    exact hhK

/-- **The field functional is strongly concave** in `L²(0, 1)` on the monotone paths with values in
`[0, T]`. The constant `κ > 0` depends only on `T`. -/
theorem exists_pos_monotoneFieldFunctional_concave_add_integral_sq (hT : 0 ≤ T) :
    ∃ κ > 0, ∀ {h h' : ℝ → ℝ}, IsMonotonePath T h → IsMonotonePath T h' → ∀ {a : ℝ},
      a ∈ Icc (0 : ℝ) 1 → (1 - a) * monotoneFieldFunctional h + a * monotoneFieldFunctional h' +
          κ * (a * (1 - a)) * ∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2 ≤
        monotoneFieldFunctional fun u => (1 - a) * h u + a * h' u := by
  obtain ⟨κ, hκ, H⟩ := exists_pos_fieldDerivSecondMoment_add_mul_le (K := 2 * T) (by positivity)
  exact ⟨κ / 4, by positivity, fun {_ _} hh hh' {_} ha =>
    monotoneFieldFunctional_concave_add_of_isStepPath hh hh' ha fun hp hp' hpT hpT' hg hgr =>
      isStepPathVariation_isingFieldFunctional.concave_add_integral_sq H hp hp' hpT hpT' hg ha hgr⟩

/-- **Stability of the optimal field path.** For every `T` there is a number `κ > 0` as follows. Let
`h` attain the supremum in the Ising entropy of a bounded monotone path `q`. Then the value of every
other field path `h'` is smaller by at least `κ ∫ (h' - h) ^ 2`. Here `h` and `h'` have values in
`[0, T]`. So a field path that is nearly optimal is close to `h` in `L²(0, 1)`. -/
theorem exists_pos_add_mul_integral_sq_le_of_isingEntropy_eq (hT : 0 ≤ T) :
    ∃ κ > 0, ∀ {c : ℝ} {q h h' : ℝ → ℝ}, IsMonotonePath c q → IsMonotonePath T h →
      IsMonotonePath T h' → isingEntropy q =
        ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 : ℝ) : EReal) →
      monotoneFieldFunctional h' + (∫ u in (0 : ℝ)..1, h' u * q u) / 2 +
          κ * ∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2 ≤
        monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 := by
  obtain ⟨κ, hκ, H⟩ := exists_pos_monotoneFieldFunctional_concave_add_integral_sq hT
  refine ⟨κ, hκ, fun {c q h h'} hq hh hh' hS => ?_⟩
  have hi {g : ℝ → ℝ} (hg : IsMonotonePath T g) :
      IntervalIntegrable (fun u => g u * q u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hg.integrableOn_Ioo.mul_bdd (c := c) hq.aemeasurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
        (abs_of_nonneg (hq.mem_Icc u hu).1).trans_le (hq.mem_Icc u hu).2)
  -- compare with the point `(1 - a) h + a h'` of the segment, divide by `a`, and let `a → 0`
  have key (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      monotoneFieldFunctional h' + (∫ u in (0 : ℝ)..1, h' u * q u) / 2 +
          κ * (1 - a) * ∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2 ≤
        monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 := by
    have ha' := Ioo_subset_Icc_self ha
    have h1 := H hh hh' ha'
    have h2 := hq.le_isingEntropy (hh.convexCombination hh' ha')
    rw [hS, EReal.coe_le_coe_iff] at h2
    have h3 : ∫ u in (0 : ℝ)..1, ((1 - a) * h u + a * h' u) * q u =
        (1 - a) * (∫ u in (0 : ℝ)..1, h u * q u) + a * ∫ u in (0 : ℝ)..1, h' u * q u := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hi hh).const_mul _) ((hi hh').const_mul _)]
      exact intervalIntegral.integral_congr fun u _ => by ring
    refine le_of_mul_le_mul_left ?_ ha.1
    linarith
  have hlim : Tendsto (fun a : ℝ => monotoneFieldFunctional h' +
      (∫ u in (0 : ℝ)..1, h' u * q u) / 2 + κ * (1 - a) * ∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2)
        (𝓝[>] 0) (𝓝 (monotoneFieldFunctional h' + (∫ u in (0 : ℝ)..1, h' u * q u) / 2 +
          κ * (1 - 0) * ∫ u in (0 : ℝ)..1, (h' u - h u) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, mul_one] at hlim
  exact le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) key)

/-- **The optimal field path is unique.** If two bounded monotone field paths `h` and `h'` attain
the supremum in the Ising entropy of a bounded monotone path `q`, then `h = h'` almost everywhere on
`(0, 1)`. By `SpinGlasses.IsMonotonePath.exists_field_eq_isingEntropy` an optimal field path exists
if `q ≤ c` for a number `c < 1`. -/
theorem IsMonotonePath.field_ae_eq_of_isingEntropy_eq (hq : IsMonotonePath c q)
    (hh : IsMonotonePath T h) (hh' : IsMonotonePath T' h')
    (hS : isingEntropy q =
      ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 : ℝ) : EReal))
    (hS' : isingEntropy q =
      ((monotoneFieldFunctional h' + (∫ u in (0 : ℝ)..1, h' u * q u) / 2 : ℝ) : EReal)) :
    h =ᵐ[volume.restrict (Ioo 0 1)] h' := by
  replace hh := hh.mono (le_max_left T T')
  replace hh' := hh'.mono (le_max_right T T')
  obtain ⟨κ, hκ, H⟩ := exists_pos_add_mul_integral_sq_le_of_isingEntropy_eq hh.nonneg_total
  have h1 := H hq hh hh' hS
  rw [EReal.coe_eq_coe_iff.1 (hS.symm.trans hS')] at h1
  have h2 : ∫ u in Ioo (0 : ℝ) 1, (h' u - h u) ^ 2 ≤ 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact nonpos_of_mul_nonpos_right (by linarith) hκ
  have hsq : Integrable (fun u => (h' u - h u) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hd := hh'.integrableOn_Ioo.sub hh.integrableOn_Ioo
    simp only [sq]
    refine hd.mul_bdd (c := max T T') hd.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
    have h6 := hh.mem_Icc u hu
    have h7 := hh'.mem_Icc u hu
    exact abs_le.2 ⟨by linarith [h6.2, h7.1], by linarith [h6.1, h7.2]⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq).1
    (h2.antisymm (integral_nonneg fun _ => sq_nonneg _))] with u hu
  exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hu)).symm

end SpinGlasses
