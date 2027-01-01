/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Constants in moment inequalities for sums are at least the Gaussian ones

An inequality `E f ((X 0 + … + X (n - 1)) / √n) ≤ C` for centred independent and identically
distributed variables passes to the Gaussian limit, by the central limit theorem and the lower
semicontinuity of the integral. So the constant `C` is at least the Gaussian integral of `f`. For
random signs and even powers this shows that the constant `(2 m - 1)‼` in Khinchine's inequality,
`TauCeti.Probability.integral_norm_sum_smul_pow_le_doubleFactorial_mul`, is the best possible.

## Main results

* `ProbabilityTheory.lintegral_gaussianReal_le_of_frequently_lintegral_le`: the general form.
* `ProbabilityTheory.lintegral_enorm_rpow_gaussianReal_le_of_frequently`: for powers.
* `ProbabilityTheory.doubleFactorial_le_of_frequently_integral_sum_pow_le`: for random signs.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.10.
-/

open MeasureTheory Filter Real TauCeti.Probability
open scoped ENNReal Topology Nat

public section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **Fatou's lemma and the central limit theorem.** Let the `X k` be independent, identically
distributed and square integrable, and let `f ≥ 0` be lower semicontinuous. If `E f` of the
normalized centred sum of `n` terms is at most `C` for infinitely many `n`, then `E f (Y) ≤ C` for a
centred Gaussian variable `Y` with the variance of `X 0`. -/
theorem lintegral_gaussianReal_le_of_frequently_lintegral_le (hX : MemLp (X 0) 2 P)
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {f : ℝ → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {C : ℝ≥0∞}
    (hC : ∃ᶠ n : ℕ in atTop,
      ∫⁻ ω, f ((√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0])) ∂P ≤ C) :
    ∫⁻ y, f y ∂gaussianReal 0 Var[X 0; P].toNNReal ≤ C := by
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal)) hX hind hident
  have hl := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hf h.tendsto
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at hl
  refine hl.trans (liminf_le_of_frequently_le (hC.mono fun n hn ↦ ?_))
  rwa [lintegral_map' hf.measurable.aemeasurable (h.forall_aemeasurable n)]

/-- **Constants in moment inequalities for sums are at least the Gaussian ones.** If
`E |X 0 + … + X (n - 1)| ^ q ≤ C n ^ (q / 2)` for infinitely many `n`, for centred independent and
identically distributed variables with a finite second moment, then `E |Y| ^ q ≤ C` for a centred
Gaussian variable `Y` with the same variance. -/
theorem lintegral_enorm_rpow_gaussianReal_le_of_frequently (hX : MemLp (X 0) 2 P)
    (h0 : P[X 0] = 0) (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {q : ℝ} (hq : 0 ≤ q) {C : ℝ≥0∞}
    (hC : ∃ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖∑ k ∈ Finset.range n, X k ω‖ₑ ^ q ∂P ≤ C * (n : ℝ≥0∞) ^ (q / 2)) :
    ∫⁻ y, ‖y‖ₑ ^ q ∂gaussianReal 0 Var[X 0; P].toNNReal ≤ C := by
  refine lintegral_gaussianReal_le_of_frequently_lintegral_le hX hind hident
    (Continuous.lowerSemicontinuous (by fun_prop)) ?_
  refine (hC.and_eventually (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have he : ‖(√(n : ℝ))⁻¹‖ₑ ^ q = ((n : ℝ≥0∞) ^ (q / 2))⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (sqrt_pos.2 hn'),
      sqrt_eq_rpow]
    rw [← ENNReal.ofReal_rpow_of_pos hn', ENNReal.ofReal_natCast, ENNReal.inv_rpow]
    rw [← ENNReal.rpow_mul]
    congr 2
    ring
  simp only [h0, mul_zero, sub_zero, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq, he]
  rw [lintegral_const_mul' _ _ (by simp [hn0.ne'])]
  calc _ ≤ ((n : ℝ≥0∞) ^ (q / 2))⁻¹ * (C * (n : ℝ≥0∞) ^ (q / 2)) := by gcongr
    _ = C := by
      rw [mul_comm C, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
      · simp [hn0.ne']
      · simp [hn0.ne']

/-- **The constant in Khinchine's inequality is the best possible**: if
`E (ε 0 + … + ε (n - 1)) ^ (2 m) ≤ C n ^ m` for infinitely many `n`, for independent random signs,
then `(2 m - 1)‼ ≤ C`. -/
theorem doubleFactorial_le_of_frequently_integral_sum_pow_le {ε : ℕ → Ω → ℝ}
    (hind : iIndepFun ε P) (hlaw : ∀ i, HasLaw (ε i) rademacherMeasure P) (m : ℕ) {C : ℝ}
    (hC : ∃ᶠ n : ℕ in atTop, ∫ ω, (∑ k ∈ Finset.range n, ε k ω) ^ (2 * m) ∂P ≤ C * (n : ℝ) ^ m) :
    ((2 * m - 1)‼ : ℝ) ≤ C := by
  have h0 : P[ε 0] = 0 := (hlaw 0).integral_rademacherMeasure
  have hL : MemLp (ε 0) 2 P := (hlaw 0).memLp_rademacherMeasure 2
  have hv : Var[ε 0; P] = 1 := (hlaw 0).variance_rademacherMeasure
  have hpow (x : ℝ) : ‖x‖ₑ ^ ((2 * m : ℕ) : ℝ) = ENNReal.ofReal (x ^ (2 * m)) := by
    rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x)]
    rw [pow_abs, abs_of_nonneg ((even_two_mul m).pow_nonneg x)]
  have hint (n : ℕ) : Integrable (fun ω ↦ (∑ k ∈ Finset.range n, ε k ω) ^ (2 * m)) P := by
    have h (k : ℕ) (_ : k ∈ Finset.range n) : MemLp (ε k) (2 * m : ℕ) P :=
      (hlaw k).memLp_rademacherMeasure _
    refine ((memLp_finsetSum _ h).integrable_norm_pow').congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [pow_abs, abs_of_nonneg ((even_two_mul m).pow_nonneg _)]
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn, hn0⟩ := (hC.and_eventually (eventually_gt_atTop 0)).exists
    exact nonneg_of_mul_nonneg_left
      ((integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg _).trans hn) (by positivity)
  have h := lintegral_enorm_rpow_gaussianReal_le_of_frequently hL h0 hind
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) (q := (2 * m : ℕ)) (Nat.cast_nonneg _)
    (C := ENNReal.ofReal C) (hC.mono fun n hn ↦ ?_)
  · simp only [hpow, hv, toNNReal_one] at h
    rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun x ↦
      (even_two_mul m).pow_nonneg x), ENNReal.ofReal_le_ofReal_iff hC0] at h
    · have hg := integral_sub_pow_two_mul_gaussianReal 0 1 m
      simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at hg
      exact hg ▸ h
    · have hg : MemLp id (2 * m : ℕ) (gaussianReal 0 1) :=
        memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
      refine hg.integrable_norm_pow'.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Real.norm_eq_abs, id_eq]
      rw [pow_abs, abs_of_nonneg ((even_two_mul m).pow_nonneg _)]
  · simp only [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun x ↦
      (even_two_mul m).pow_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
    rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, ENNReal.rpow_natCast]

end ProbabilityTheory
