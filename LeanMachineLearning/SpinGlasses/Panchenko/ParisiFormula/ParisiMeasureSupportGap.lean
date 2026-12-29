/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.MixedPSpinParisiMeasure
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshShift
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureSupport
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation

/-!
# The gap above zero in the support of a Parisi measure

Let the terminal function `f` be even and let `L` be a bound for the second derivatives of all
functions of the recursion. Then the second moment `G` of the derivative satisfies `G 0 = 0` and
`G t ≤ L² t`. Every point `x > 0` of the support of a minimizer satisfies `x ≤ G (Cz x)`, so
`x ≤ L² Cz x`. For `f x = log (2 cosh x)` one can take `L = 1`. So for a mixed `p`-spin model
without a field no point `x > 0` with `ξ' x < x` is in the support. If `ξ'' 0 < 1` and `ξ'' q ≤ 1`,
these are at least all points of `(0, q)`.

## Main results

* `SpinGlasses.parisiDerivSecondMomentOfWeight_zero_of_even`: `G 0 = 0`.
* `SpinGlasses.le_sq_mul_of_mem_support`: `x ≤ L² Cz x` on the support.
* `SpinGlasses.mixed_pSpin_le_of_mem_support`: `x ≤ ξ' x` on the support.
* `SpinGlasses.mixed_pSpin_notMem_support_of_lt`: the gap `(0, q)`.

## References

* A. Auffinger, W.-K. Chen, *On properties of Parisi measures*, 2015, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f w Cz Cy : ℝ → ℝ} {D D₂ L T c : ℝ}

/-- For an even terminal function the second moment of the derivative is `0` at the time `0`. -/
theorem parisiDerivSecondMomentOfWeight_zero_of_even (hfe : f.Even) (T : ℝ) (w : ℝ → ℝ) :
    parisiDerivSecondMomentOfWeight f T w 0 = 0 := by
  have h (N : ℕ) : parisiDerivSecondMoment f N (fun p => w (p * (T / N))) (fun _ => √(T / N))
      ⌊0 / (T / N)⌋₊ 0 = 0 := by
    have h0 := (parisiRecursion_neg hfe N (fun p => w (p * (T / N)))
      fun _ => √(T / N)).deriv.map_zero
    rw [zero_div, Nat.floor_zero, parisiDerivSecondMoment_def, parisiRecursionMean_zero]
    simpa using h0
  rw [parisiDerivSecondMomentOfWeight_def]
  simp only [h]
  exact tendsto_const_nhds.limUnder_eq

/-- **A lower bound for `Cz` on the support.** Let `f` be even and convex, let `L` bound the second
derivatives of all functions of the recursion, and let `Cz 0 = 0`. At a point `x` of the support of
a minimizer where the derivative `c` of `Cz` is positive and `Cy' x = x * c`, we have
`x ≤ L² Cz x`. -/
theorem le_sq_mul_of_mem_support (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) (hconv : ConvexOn ℝ univ f)
    (hfe : f.Even) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : Cz 0 = 0)
    (hzc : ContinuousOn Cz (Icc 0 1)) (hCy : ContinuousOn Cy (Icc 0 1))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν) {x : Icc (0 : ℝ) 1}
    (hx : x ∈ μ.support) (hc : 0 < c) (hCzx : HasDerivWithinAt Cz c (Icc 0 1) x)
    (hCyx : HasDerivWithinAt Cy (x * c) (Icc 0 1) x) : (x : ℝ) ≤ L ^ 2 * Cz x := by
  have hw := weight_map_variance hzm μ
  have hx0 : 0 ≤ Cz x := hz0.symm.trans_le
    (hzm (left_mem_Icc.2 zero_le_one) x.property x.property.1)
  have hx1 : Cz x ≤ Cz 1 := hzm x.property (right_mem_Icc.2 zero_le_one) x.property.2
  have h1 := le_parisiDerivSecondMomentOfWeight_of_mem_support hzm hz0.ge hf hD hf' hD₂ hconv hzc
    hCy hμ hx hc hCzx hCyx
  have h2 := (parisiDerivSecondMomentOfWeight_sub_mem_Icc_of_forall_le hf hD hf' hD₂ hw.1 hw.2 hL
    ⟨le_rfl, hx0.trans hx1⟩ ⟨hx0, hx1⟩ hx0).2
  rw [parisiDerivSecondMomentOfWeight_zero_of_even hfe, sub_zero, sub_zero] at h2
  exact h1.trans h2

/-- The second derivatives in the recursion of `log (2 cosh x)` are at most `1`. -/
theorem abs_deriv_deriv_parisiRecursion_log_two_mul_cosh_le (r : ℕ) (ζ δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion (fun x => Real.log (2 * Real.cosh x)) r ζ δ)) x| ≤ 1 := by
  have h := abs_deriv_deriv_parisiRecursion_log_cosh_sub_le (-Real.log 2) r ζ δ hζ x
  simpa only [sub_neg_eq_add, add_comm (Real.log (Real.cosh _)),
    ← Real.log_mul two_ne_zero (Real.cosh_pos _).ne'] using h

section MixedPSpin

variable {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (hs : Summable fun p : ℕ => (p : ℝ) ^ 2 * a p)
  (hp : ∃ p ≥ 2, 0 < a p) (h1 : a 1 = 0) {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
  (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
    parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
        (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) μ ≤
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
        (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) ν)
include ha hs hp h1 hμ

/-- **The support of the Parisi measure of a mixed `p`-spin model without a field:** every point `x`
of the support satisfies `x ≤ ξ' x`, where `ξ x = ∑ₚ a p x^p`. -/
theorem mixed_pSpin_le_of_mem_support {x : Icc (0 : ℝ) 1} (hx : x ∈ μ.support) :
    (x : ℝ) ≤ ∑' p : ℕ, p * a p * (x : ℝ) ^ (p - 1) := by
  rcases x.property.1.eq_or_lt with hx0 | hx0
  · rw [← hx0]
    exact tsum_nonneg fun p => mul_nonneg (mul_nonneg p.cast_nonneg (ha p)) (pow_nonneg le_rfl _)
  obtain ⟨hf, hD, hf', hD₂, hconv⟩ := Real.log_two_mul_cosh_add_derivative_bounds 0
  simp only [add_zero] at hf hD hf' hD₂ hconv
  obtain ⟨-, c, hc, hd⟩ := exists_hasDerivWithinAt_mixed_pSpin ha hs
  have hz0 : ∑' p : ℕ, p * a p * (0 : ℝ) ^ (p - 1) = 0 := by
    rw [tsum_eq_single 1 fun p hp1 => ?_]
    · simp [h1]
    · rcases p with _ | p
      · simp
      · rw [Nat.add_sub_cancel, zero_pow (by omega), mul_zero]
  obtain ⟨-, -, hzm, -⟩ := continuousOn_and_monotoneOn_mixed_pSpin_of_nonneg ha
    (hs.of_nonneg_of_le (fun p => mul_nonneg p.cast_nonneg (ha p)) fun p =>
      mul_le_mul_of_nonneg_right (mod_cast Nat.le_self_pow two_ne_zero p) (ha p))
  have h := le_sq_mul_of_mem_support hf hD hf' hD₂
    abs_deriv_deriv_parisiRecursion_log_two_mul_cosh_le hconv
    (fun x => by simp only [Real.cosh_neg]) hzm hz0
    (fun x hx => (hd x hx).1.continuousWithinAt)
    (fun x hx => (hd x hx).2.continuousWithinAt) hμ hx (hc hp x ⟨hx0, x.property.2⟩)
    (hd x x.property).1 (hd x x.property).2
  rwa [one_pow, one_mul] at h

/-- **The gap above zero.** For a mixed `p`-spin model without a field let `ξ'' 0 = 2 a 2 < 1` and
`ξ'' q ≤ 1`, with `q ≤ 1`. Then the support of the Parisi measure has no point in `(0, q)`. -/
theorem mixed_pSpin_notMem_support_of_lt (h2 : 2 * a 2 < 1) {q : ℝ} (hq1 : q ≤ 1)
    (hq : ∑' p : ℕ, p * (p - 1) * a p * q ^ (p - 2) ≤ 1) {x : Icc (0 : ℝ) 1}
    (hx : (x : ℝ) ∈ Ioo 0 q) : x ∉ μ.support := fun hxs => by
  refine (mixed_pSpin_le_of_mem_support ha hs hp h1 hμ hxs).not_gt ?_
  have hq0 : 0 ≤ q := (hx.1.trans hx.2).le
  have hpp (p : ℕ) : 0 ≤ (p : ℝ) * (p - 1) * a p := by
    refine mul_nonneg ?_ (ha p)
    rcases p with _ | p
    · simp
    · push_cast
      rw [add_sub_cancel_right]
      positivity
  have hsum : Summable fun p : ℕ => (p : ℝ) * (p - 1) * a p * q ^ (p - 2) := by
    refine hs.of_nonneg_of_le (fun p => mul_nonneg (hpp p) (pow_nonneg hq0 _)) fun p => ?_
    refine (mul_le_of_le_one_right (hpp p) (pow_le_one₀ hq0 hq1)).trans
      (mul_le_mul_of_nonneg_right ?_ (ha p))
    nlinarith [p.cast_nonneg (α := ℝ)]
  have hsum2 : Summable fun p : ℕ => if p = 2 then a 2 else 0 :=
    summable_of_ne_finset_zero (s := {2}) fun p hp => ite_eq_right (by simpa using hp)
  have hle (p : ℕ) : (p : ℝ) * a p * (x : ℝ) ^ (p - 1) ≤
      x * (1 / 2 * (p * (p - 1) * a p * q ^ (p - 2)) + if p = 2 then a 2 else 0) := by
    rcases p with _ | _ | _ | p
    · simp
    · simp [h1]
    · refine le_of_eq ?_
      norm_num
      ring
    · have hpow : (x : ℝ) ^ (p + 1) ≤ q ^ (p + 1) := pow_le_pow_left₀ hx.1.le hx.2.le _
      have hA : 0 ≤ ((p : ℝ) + 3) * a (p + 3) * x := by have := ha (p + 3); have := hx.1; positivity
      have h3 := mul_le_mul_of_nonneg_left hpow hA
      have h4 : 0 ≤ ((p : ℝ) + 3) * a (p + 3) * x * q ^ (p + 1) * p := by positivity
      simp only [show p + 1 + 1 + 1 - 1 = p + 1 + 1 by omega,
        show p + 1 + 1 + 1 - 2 = p + 1 by omega, show p + 1 + 1 + 1 ≠ 2 by omega, ite_false]
      push_cast
      rw [pow_succ]
      linarith
  have hsum3 := ((hsum.mul_left (1 / 2)).add hsum2).mul_left (x : ℝ)
  have h5 := (hsum3.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg p.cast_nonneg (ha p))
    (pow_nonneg hx.1.le _)) hle).tsum_le_tsum hle hsum3
  rw [tsum_mul_left, (hsum.mul_left (1 / 2)).tsum_add hsum2, tsum_mul_left, tsum_ite_eq] at h5
  refine h5.trans_lt (mul_lt_of_lt_one_right hx.1 ?_)
  linarith

end MixedPSpin

end SpinGlasses
