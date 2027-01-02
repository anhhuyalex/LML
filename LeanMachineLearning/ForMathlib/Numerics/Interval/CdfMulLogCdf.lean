/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Numerics.Interval.LogGaussianCdf
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Computable enclosures of the Gaussian average of `Φ (a z) log Φ (a z)`

For a standard Gaussian `z` and the standard Gaussian distribution function `Φ`, twice the average
of `-Φ (a z) log Φ (a z)` is the mean entropy of the sign of `a z + w`, where the standard Gaussian
`w` is independent of `z` and only `z` is observed. This file encloses the function and its first
two derivatives on dyadic cells, for rational `a`, and bounds the average from above.

The second derivative on a cell is enclosed by the values of the density, of the hazard rate and of
`log Φ` at the centre of the cell. The density and the hazard rate are Lipschitz with constant `1`,
and `log Φ` is controlled by the mean value theorem.

## Main results

* `cdfMulLogCdfCell`, `cdfMulLogCdfCell_mem`: the enclosures on a cell.
* `integral_cdf_mul_log_cdf_le`: an explicit bound for the average from one comparison of dyadic
  numbers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace ProbabilityTheory

/-- The derivative of `Φ (a z) log Φ (a z)`. -/
theorem hasDerivAt_cdf_mul_log_cdf (a z : ℝ) :
    HasDerivAt (fun z => cdf (gaussianReal 0 1) (a * z) * log (cdf (gaussianReal 0 1) (a * z)))
      (a * (gaussianPDFReal 0 1 (a * z) * (log (cdf (gaussianReal 0 1) (a * z)) + 1))) z := by
  have h := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a * z)).comp z
    ((hasDerivAt_id' z).const_mul a))
  have h1 := (Real.hasDerivAt_mul_log (cdf_gaussianReal_pos 0 one_ne_zero (a * z)).ne').comp z h
  exact h1.congr_deriv (by ring)

/-- The second derivative of `Φ (a z) log Φ (a z)`. -/
theorem hasDerivAt_gaussianPDFReal_mul_log_cdf_add_one (a z : ℝ) :
    HasDerivAt (fun z => a * (gaussianPDFReal 0 1 (a * z) *
        (log (cdf (gaussianReal 0 1) (a * z)) + 1)))
      (a * (a * (gaussianPDFReal 0 1 (a * z) * (gaussianHazard (-(a * z)) -
        a * z * (log (cdf (gaussianReal 0 1) (a * z)) + 1))))) z := by
  have h := (hasDerivAt_gaussianPDFReal 0 1 (a * z)).comp z ((hasDerivAt_id' z).const_mul a)
  have h1 := hasDerivAt_log_cdf_affine a 0 z
  simp only [add_zero] at h1
  refine ((h.mul (h1.add_const 1)).const_mul a).congr_deriv ?_
  simp only [Function.comp_apply, NNReal.coe_one]
  ring

/-- **Mean value theorem for `log Φ`.** Its increment from `y` to `u` is the hazard rate at a point
between `y` and `u`, times `u - y`. -/
theorem exists_log_cdf_sub_eq_gaussianHazard_mul (y u : ℝ) :
    ∃ c ∈ uIcc y u, log (cdf (gaussianReal 0 1) u) - log (cdf (gaussianReal 0 1) y) =
      gaussianHazard (-c) * (u - y) := by
  have h (x : ℝ) := hasDerivAt_log_cdf_affine 1 0 x
  simp only [one_mul, add_zero] at h
  have key {y u : ℝ} (hyu : y < u) : ∃ c ∈ uIcc y u, log (cdf (gaussianReal 0 1) u) -
      log (cdf (gaussianReal 0 1) y) = gaussianHazard (-c) * (u - y) := by
    obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope _ _ hyu
      (fun x _ => (h x).continuousAt.continuousWithinAt) fun x _ => h x
    exact ⟨c, uIcc_of_le hyu.le ▸ Ioo_subset_Icc_self hc, by
      rw [h1, div_mul_cancel₀ _ (sub_pos.2 hyu).ne']⟩
  rcases lt_trichotomy y u with hyu | rfl | hyu
  · exact key hyu
  · exact ⟨y, left_mem_uIcc, by simp⟩
  · obtain ⟨c, hc, h1⟩ := key hyu
    exact ⟨c, uIcc_comm y u ▸ hc, by linarith⟩

/-- `Φ (a z) log Φ (a z)` is integrable for a standard Gaussian `z`, because it is bounded. -/
theorem integrable_cdf_mul_log_cdf (a : ℝ) :
    Integrable (fun z => cdf (gaussianReal 0 1) (a * z) * log (cdf (gaussianReal 0 1) (a * z)))
      (gaussianReal 0 1) := by
  refine .of_bound ?_ 1 (.of_forall fun z => ?_)
  · exact (continuous_iff_continuousAt.2 fun z =>
      (hasDerivAt_cdf_mul_log_cdf a z).continuousAt).aestronglyMeasurable
  · rw [norm_eq_abs, mul_comm]
    exact (abs_log_mul_self_lt _ (cdf_gaussianReal_pos 0 one_ne_zero _) (cdf_le_one _ _)).le

end ProbabilityTheory

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- Enclosures of `Φ (a z) log Φ (a z)` and its derivative at the centre of the cell
`[j / 2ᵉ, (j + 1) / 2ᵉ]`, and of its second derivative on the cell, for `a = p / q`. -/
def cdfMulLogCdfCell (C : Interval Dyadic) (p : ℤ) (q e prec : ℕ) (j : ℤ) :
    Interval Dyadic × Interval Dyadic × Interval Dyadic :=
  let N := gaussianNode C (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
  let L := log N.2 prec
  let A := rat (mkRat p q) prec
  let R := symmetricHull (rat (mkRat |p| (q * 2 ^ (e + 1))) prec)
  let H := (div N.1 N.2 prec).add R
  let one := Interval.singleton (Dyadic.ofIntWithPrec 1 0)
  (N.2.mul L, A.mul (N.1.mul (L.add one)),
    roundOut (A.mul (A.mul ((N.1.add R).mul (H.sub
      (((rat (mkRat (p * (2 * j + 1)) (q * 2 ^ (e + 1))) prec).add R).mul
        ((L.add (H.mul R)).add one)))))) prec)

theorem cdfMulLogCdfCell_def (C : Interval Dyadic) (p : ℤ) (q e prec : ℕ) (j : ℤ) :
    cdfMulLogCdfCell C p q e prec j =
      letI N := gaussianNode C (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
      letI L := log N.2 prec
      letI A := rat (mkRat p q) prec
      letI R := symmetricHull (rat (mkRat |p| (q * 2 ^ (e + 1))) prec)
      letI H := (div N.1 N.2 prec).add R
      letI one := Interval.singleton (Dyadic.ofIntWithPrec 1 0)
      (N.2.mul L, A.mul (N.1.mul (L.add one)),
        roundOut (A.mul (A.mul ((N.1.add R).mul (H.sub
          (((rat (mkRat (p * (2 * j + 1)) (q * 2 ^ (e + 1))) prec).add R).mul
            ((L.add (H.mul R)).add one)))))) prec) := rfl

theorem cdfMulLogCdfCell_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (p : ℤ)
    (q e prec : ℕ) (j : ℤ) :
    cdf (gaussianReal 0 1) (p / q * ((2 * j + 1) / 2 ^ (e + 1))) *
        Real.log (cdf (gaussianReal 0 1) (p / q * ((2 * j + 1) / 2 ^ (e + 1)))) ∈
      (cdfMulLogCdfCell C p q e prec j).1 ∧
    p / q * (gaussianPDFReal 0 1 (p / q * ((2 * j + 1) / 2 ^ (e + 1))) *
        (Real.log (cdf (gaussianReal 0 1) (p / q * ((2 * j + 1) / 2 ^ (e + 1)))) + 1)) ∈
      (cdfMulLogCdfCell C p q e prec j).2.1 ∧
    ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e),
      p / q * (p / q * (gaussianPDFReal 0 1 (p / q * z) * (gaussianHazard (-(p / q * z)) -
        p / q * z * (Real.log (cdf (gaussianReal 0 1) (p / q * z)) + 1)))) ∈
        (cdfMulLogCdfCell C p q e prec j).2.2 := by
  set a : ℝ := p / q with ha
  set y : ℝ := a * ((2 * j + 1) / 2 ^ (e + 1)) with hy
  have ey : ((p * (2 * j + 1) : ℤ) : ℝ) / (q * 2 ^ (e + 1) : ℕ) = y := by
    push_cast
    rw [hy, ha, mul_div_mul_comm]
  have hP := gaussianPDFReal_mem_gaussianNode hC (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
  have hF := cdf_mem_gaussianNode hC (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
  have hY := mkRat_mem (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec
  rw [ey] at hP hF hY
  have hA := mkRat_mem p q prec
  have hL := log_mem prec hF
  have h1 : (1 : ℝ) ∈ Interval.singleton (Dyadic.ofIntWithPrec 1 0) := by
    simpa using ofIntWithPrec_mem 1 0
  rw [cdfMulLogCdfCell_def]
  refine ⟨mul_mem hF hL, mul_mem hA (mul_mem hP (add_mem hL h1)), fun z hz => ?_⟩
  have hR := mkRat_mem |p| (q * 2 ^ (e + 1)) prec
  have hd := abs_mul_sub_cell_centre_le p q e j hz
  rw [← ha, ← hy] at hd
  have hz1 {c : ℝ} (hc : |c - y| ≤ (|p| : ℤ) / (q * 2 ^ (e + 1) : ℕ)) :
      gaussianHazard (-c) ∈ (div (gaussianNode C (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec).1
        (gaussianNode C (p * (2 * j + 1)) (q * 2 ^ (e + 1)) prec).2 prec).add
          (symmetricHull (rat (mkRat |p| (q * 2 ^ (e + 1))) prec)) := by
    have k := mem_symmetricHull hR ((abs_gaussianHazard_sub_le (-c) (-y)).trans
      ((by rw [neg_sub_neg, abs_sub_comm] : |-c - -y| = |c - y|).trans_le hc))
    have m := add_mem (div_mem hP hF prec) k
    rwa [← gaussianHazard_neg, add_sub_cancel] at m
  have hφ : gaussianPDFReal 0 1 (a * z) ∈ (gaussianNode C (p * (2 * j + 1)) (q * 2 ^ (e + 1))
      prec).1.add (symmetricHull (rat (mkRat |p| (q * 2 ^ (e + 1))) prec)) := by
    have hK : ((√(2 * π * rexp 1) * (1 : NNReal))⁻¹.toNNReal : ℝ) ≤ 1 := by
      rw [NNReal.coe_one, mul_one, Real.coe_toNNReal _ (by positivity)]
      refine inv_le_one_of_one_le₀ (one_le_sqrt.2 ?_)
      nlinarith [pi_gt_three, add_one_le_exp (1 : ℝ)]
    have k := (lipschitzWith_gaussianPDFReal 0 1).dist_le_mul (a * z) y
    rw [dist_eq, dist_eq] at k
    have m := add_mem hP (mem_symmetricHull hR
      ((k.trans (mul_le_of_le_one_left (abs_nonneg _) hK)).trans hd))
    rwa [add_sub_cancel] at m
  have hu := add_mem hY (mem_symmetricHull hR hd)
  rw [add_sub_cancel] at hu
  obtain ⟨c, hc, hcL⟩ := exists_log_cdf_sub_eq_gaussianHazard_mul y (a * z)
  have hL' := add_mem hL (mul_mem (hz1 ((abs_sub_left_of_mem_uIcc hc).trans hd))
    (mem_symmetricHull hR hd))
  rw [← hcL, add_sub_cancel] at hL'
  exact roundOut_mem (mul_mem hA (mul_mem hA (mul_mem hφ (sub_mem (hz1 hd)
    (mul_mem hu (add_mem hL' h1)))))) prec

/-- **Certified quadrature for `Φ (a z) log Φ (a z)`** over a dyadic interval. -/
theorem setIntegral_cdf_mul_log_cdf_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (p : ℤ)
    (q e prec : ℕ) (m : ℤ) (n : ℕ) :
    ∫ z in Ioc (m / 2 ^ e : ℝ) ((m + n) / 2 ^ e), cdf (gaussianReal 0 1) (p / q * z) *
        Real.log (cdf (gaussianReal 0 1) (p / q * z)) ∂gaussianReal 0 1 ∈
      (gaussianQuadrature (cdfMulLogCdfCell C p q e prec) C e prec m n).2 :=
  setIntegral_mem_gaussianQuadrature hC e prec m n (integrable_cdf_mul_log_cdf _)
    (fun z _ => hasDerivAt_cdf_mul_log_cdf _ z)
    (fun z _ => hasDerivAt_gaussianPDFReal_mul_log_cdf_add_one _ z)
    (fun j _ _ => (cdfMulLogCdfCell_mem hC p q e prec j).1)
    (fun j _ _ => (cdfMulLogCdfCell_mem hC p q e prec j).2.1)
    fun j _ _ => (cdfMulLogCdfCell_mem hC p q e prec j).2.2

/-- **A certificate for the average of `Φ (a z) log Φ (a z)`:** one comparison of dyadic numbers,
which can be proved by `decide +kernel`, gives an explicit upper bound. The integrand is not
positive, so the part outside the cells can be omitted. -/
theorem integral_cdf_mul_log_cdf_le {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (p : ℤ)
    (q e prec : ℕ) (m : ℤ) (n : ℕ) {k : ℕ} {u : ℤ}
    (h : (gaussianQuadrature (cdfMulLogCdfCell C p q e prec) C e prec m n).2.ub ≤
      ((Dyadic.ofIntWithPrec u k : Dyadic) : WithTop Dyadic)) :
    ∫ z, cdf (gaussianReal 0 1) (p / q * z) *
      Real.log (cdf (gaussianReal 0 1) (p / q * z)) ∂gaussianReal 0 1 ≤ u / 2 ^ k := by
  have h1 := le_toReal_of_mem (setIntegral_cdf_mul_log_cdf_mem hC p q e prec m n) h
  rw [toReal_ofIntWithPrec] at h1
  refine le_trans ?_ h1
  have h2 := setIntegral_le_integral (s := Ioc (m / 2 ^ e : ℝ) ((m + n) / 2 ^ e))
    (integrable_cdf_mul_log_cdf (p / q)).neg (.of_forall fun z => neg_nonneg.2
      (mul_nonpos_of_nonneg_of_nonpos (cdf_nonneg _ _)
        (log_nonpos (cdf_nonneg _ _) (cdf_le_one _ _))))
  simp only [Pi.neg_apply, integral_neg] at h2
  linarith

end Inclusion.IntervalDyadicReal
