/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureUniqueness
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ZeroInParisiMeasureSupport
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshShift
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureSupport
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation

/-!
# The support of the Parisi measure of a mixed `p`-spin model

Let `ξ x = ∑ₚ a p x^p` with `a p ≥ 0`, `∑ₚ p² a p < ∞` and `a p > 0` for some `p ≥ 2`. This file
applies the results on the support of a minimizer of the Parisi functional to `Cz = ξ'` and
`Cy x = x ξ' x - ξ x`. The terminal function is `log (2 cosh (x + h))`, so `h` is a constant field.
A Gaussian field is the coefficient `a 1`.

## Main results

* `SpinGlasses.mixed_pSpin_support_le_one_sub_exp`: every point of the support is at most
  `1 - exp (-ξ' 1) (1 - tanh² h)`.
* `SpinGlasses.mixed_pSpin_zero_mem_support`: if `h = 0` and `a 1 = 0`, then `0` belongs to the
  support.

## References

* A. Auffinger, W.-K. Chen, *On properties of Parisi measures*, 2015, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (hs : Summable fun p : ℕ => (p : ℝ) ^ 2 * a p)
include ha hs

/-- The derivative of `ξ x = ∑ₚ a p x^p` as a power series. -/
private theorem tsum_natCast_mul_pow_sub_one_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∑' p : ℕ, p * a p * x ^ (p - 1) = ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * a (q + 1) * x ^ q := by
  have h1 : Summable fun p : ℕ => p * a p := hs.of_nonneg_of_le
    (fun p => mul_nonneg p.cast_nonneg (ha p)) fun p => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_self_pow two_ne_zero p) (ha p)
  rw [(summable_mul_pow_of_mem_Icc h1.abs hx fun p => p - 1).tsum_eq_zero_add]
  simp

/-- **The functions `ξ'` and `x ξ' x - ξ x` of a mixed `p`-spin model:** the function `ξ'` is convex
on `[0, 1]`, it has a derivative `c`, and the derivative of `x ξ' x - ξ x` is `x c x`. If `a p > 0`
for some `p ≥ 2`, then `c` is positive on `(0, 1]`. -/
theorem exists_hasDerivWithinAt_mixed_pSpin :
    ConvexOn ℝ (Icc 0 1) (fun x : ℝ => ∑' p : ℕ, p * a p * x ^ (p - 1)) ∧
    ∃ c : ℝ → ℝ, ((∃ p ≥ 2, 0 < a p) → ∀ x ∈ Ioc (0 : ℝ) 1, 0 < c x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1)) (c x)
          (Icc 0 1) x ∧
        HasDerivWithinAt (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)
          (x * c x) (Icc 0 1) x := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by simp)
  have hb0 (q : ℕ) : 0 ≤ ((q + 1 : ℕ) : ℝ) * a (q + 1) := mul_nonneg (Nat.cast_nonneg _) (ha _)
  have hb : Summable fun q : ℕ => (q : ℝ) * |((q + 1 : ℕ) : ℝ) * a (q + 1)| :=
    ((summable_nat_add_iff 1).2 hs).of_nonneg_of_le (fun q => by positivity) fun q => by
      rw [abs_of_nonneg (hb0 q), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith) (ha _)
  have h1 : Summable fun p : ℕ => (p : ℝ) * |a p| := hs.of_nonneg_of_le
    (fun p => mul_nonneg p.cast_nonneg (abs_nonneg _)) fun p => by
      rw [abs_of_nonneg (ha p)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero p) (ha p)
  have hb1 := (summable_of_summable_natCast_mul_abs hb)
  have hξ' {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) := tsum_natCast_mul_pow_sub_one_eq ha hs (hsub hx)
  refine ⟨⟨convex_Icc _ _, fun x hx y hy s t hs0 ht0 hst => ?_⟩, fun x => ∑' q : ℕ,
    q * (((q + 1 : ℕ) : ℝ) * a (q + 1)) * x ^ (q - 1), fun ⟨p, hp, hap⟩ x hx => ?_, fun x hx => ?_⟩
  · have hz := convex_Icc (0 : ℝ) 1 hx hy hs0 ht0 hst
    have hsum {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
        Summable fun q : ℕ => ((q + 1 : ℕ) : ℝ) * a (q + 1) * z ^ q :=
      summable_mul_pow_of_mem_Icc hb1.abs (hsub hz) id
    simp only [hξ' hx, hξ' hy, hξ' hz]
    simp only [smul_eq_mul]
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((hsum hx).mul_left s).tsum_add ((hsum hy).mul_left t)]
    refine (hsum hz).tsum_le_tsum (fun q => ?_) (((hsum hx).mul_left s).add
      ((hsum hy).mul_left t))
    have h := mul_le_mul_of_nonneg_left ((convexOn_pow q).2 hx.1 hy.1 hs0 ht0 hst) (hb0 q)
    simp only [smul_eq_mul] at h ⊢
    linarith
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
    have hq : 0 < (q : ℝ) := Nat.cast_pos.2 (by omega)
    refine (summable_mul_pow_of_mem_Icc ?_ (hsub (Ioc_subset_Icc_self hx)) fun q => q - 1).tsum_pos
      (fun q => mul_nonneg (mul_nonneg q.cast_nonneg (hb0 q)) (pow_nonneg hx.1.le _)) q ?_
    · exact hb.congr fun q => by rw [abs_mul (q : ℝ), Nat.abs_cast]
    · have := hx.1
      positivity
  · have hd := ((hasDerivWithinAt_tsum_mul_pow hb (hsub hx)).mono hsub).congr
      (fun y hy => hξ' hy) (hξ' hx)
    have hd' := (hasDerivWithinAt_tsum_mul_pow h1 (hsub hx)).mono hsub
    exact ⟨hd, (((hasDerivWithinAt_id x _).mul hd).sub hd').congr_deriv (by simp)⟩

/-- **The largest point of the support of the Parisi measure of a mixed `p`-spin model** with the
constant field `h` is at most `1 - exp (-ξ' 1) (1 - tanh² h)`. -/
theorem mixed_pSpin_support_le_one_sub_exp (hp : ∃ p ≥ 2, 0 < a p) (h : ℝ)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h)))
          (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
          (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) μ ≤
        parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h)))
          (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
          (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) ν)
    {x : Icc (0 : ℝ) 1} (hx : x ∈ μ.support) :
    (x : ℝ) ≤ 1 - Real.exp (-∑' p : ℕ, p * a p) * (1 - Real.tanh h ^ 2) := by
  have h1 : Summable fun p : ℕ => p * a p := hs.of_nonneg_of_le
    (fun p => mul_nonneg p.cast_nonneg (ha p)) fun p => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_self_pow two_ne_zero p) (ha p)
  obtain ⟨-, -, hm, -, h0⟩ := continuousOn_and_monotoneOn_mixed_pSpin_of_nonneg ha h1
  obtain ⟨-, c, hc, hd⟩ := exists_hasDerivWithinAt_mixed_pSpin ha hs
  rcases x.property.1.eq_or_lt with hx0 | hx0
  · rw [← hx0, sub_nonneg]
    exact (mul_le_of_le_one_left (sub_nonneg.2 (Real.tanh_sq_lt_one h).le) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (tsum_nonneg fun p => mul_nonneg p.cast_nonneg (ha p))))).trans
        (sub_le_self _ (sq_nonneg _))
  · simpa only [one_pow, mul_one] using le_one_sub_exp_neg_of_mem_support h hm h0
      (fun y hy => (hd y hy).1.continuousWithinAt) (fun y hy => (hd y hy).2.continuousWithinAt) hμ
        hx (hc hp x ⟨hx0, x.property.2⟩) (hd x x.property).1 (hd x x.property).2

/-- **Without a field, `0` belongs to the support of the Parisi measure of a mixed `p`-spin
model.** The coefficient `a 1` is the variance of a Gaussian field, so it is `0`. -/
theorem mixed_pSpin_zero_mem_support (hp : ∃ p ≥ 2, 0 < a p) (h1 : a 1 = 0)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
          (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
          (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) μ ≤
        parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
          (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
          (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) ν) :
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ∈ μ.support := by
  obtain ⟨hf, hD, hf', hD₂, hconv⟩ := Real.log_two_mul_cosh_add_derivative_bounds 0
  simp only [add_zero] at hf hD hf' hD₂ hconv
  obtain ⟨hz, c, hc, hd⟩ := exists_hasDerivWithinAt_mixed_pSpin ha hs
  refine zero_mem_support_of_forall_parisiFunctionalOfLaw_le hf hD hf' hD₂ hconv
    (fun x => by simp only [Real.cosh_neg]) hz ?_ (hc hp) (fun x hx => (hd x hx).1)
      (fun x hx => (hd x hx).2) hμ
  rw [tsum_eq_single 1 fun p hp1 => ?_]
  · simp [h1]
  · rcases p with _ | p
    · simp
    · rw [Nat.add_sub_cancel, zero_pow (by omega), mul_zero]

end SpinGlasses
