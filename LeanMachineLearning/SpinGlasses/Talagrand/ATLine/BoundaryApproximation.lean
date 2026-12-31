/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedAbsMonotone
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Gaussian means at the Almeida-Thouless line

For the Sherrington-Kirkpatrick model let `q = 𝔼 tanh² (β √q Z + h)` and
`α = β² 𝔼 (1 - tanh² (β √q Z + h))² = β² 𝔼 sech⁴ (β √q Z + h)`. This file contains the facts that
reduce a statement for `α ≤ 1`, which is closed under limits, to the open region `α < 1`.

If `w = β √q` is fixed and `|h|` increases, then `q` strictly increases and `𝔼 (1 - tanh²)²`
strictly decreases, so `α` strictly decreases. `RandomFieldReplicaSymmetry.lean` uses this for a
random field. If `q = 0`, then `h = 0` and `β² ≤ 1`. In this case the field `ε` and the inverse
temperature `β / (1 + ε)` give the approximation.

## Main results

* `SpinGlasses.integral_tanh_sq_lt_of_abs_lt` and
  `SpinGlasses.integral_one_sub_tanh_sq_sq_lt_of_abs_lt`: the two Gaussian means are strictly
  monotone in the absolute value of the field.
* `SpinGlasses.integral_tanh_ne_zero`: the magnetization is not zero for a field `h ≠ 0`.
* `SpinGlasses.fixedPoint_mul_one_sub_sq_le`: `q (1 - β²) ≤ h²` for every solution `q`.
* `SpinGlasses.exists_tendsto_almeidaThouless_zero_field`: the approximation for `h = 0`.
* `SpinGlasses.exists_forall_sq_mul_integral_one_sub_tanh_sq_sq_lt`: for a large field the strict
  condition holds for all `w` in a bounded set.

## References

* P. Lopatto, *Replica symmetry up to the de Almeida-Thouless line in the Sherrington-Kirkpatrick
  model*, arXiv:2604.11921, Proposition 1.2. The paper parametrizes the line by the implicit
  function theorem, which is not needed here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {β h h' q w : ℝ}

/-- The mean `𝔼 tanh² (w Z + h)` is strictly increasing in `|h|`. -/
theorem integral_tanh_sq_lt_of_abs_lt (hw : w ≠ 0) (hh : |h| < |h'|) :
    ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1 <
      ∫ z, Real.tanh (w * z + h') ^ 2 ∂gaussianReal 0 1 := by
  simpa only [add_comm] using integral_comp_add_mul_gaussianReal_lt_of_abs_lt
    (A := fun x => Real.tanh x ^ 2) (fun x => by simp only [Real.tanh_neg, neg_sq])
    (fun x y hxy => sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 hxy)) hw
    (integrable_exp_mul_comp_affine_gaussianReal (A := fun x => Real.tanh x ^ 2) (by fun_prop)
      Real.abs_tanh_sq_le_one w) hh

/-- The magnetization `𝔼 tanh (w Z + h)` is not zero if the field `h` is not zero. -/
theorem integral_tanh_ne_zero (hh : h ≠ 0) (w : ℝ) :
    ∫ z, Real.tanh (w * z + h) ∂gaussianReal 0 1 ≠ 0 := by
  have hpos {h : ℝ} (hh : 0 < h) : 0 < ∫ z, Real.tanh (w * z + h) ∂gaussianReal 0 1 := by
    have ht (y : ℝ) (hy : 0 < y) : 0 < Real.tanh y := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono hy
    rcases eq_or_ne w 0 with rfl | hw
    · simpa using ht h hh
    · simpa only [add_comm] using integral_comp_add_mul_gaussianReal_pos_of_odd
        (fun y => Real.tanh_neg y) ht hw hh fun a => by
          simpa only [zero_add] using integrable_exp_mul_comp_affine_gaussianReal (by fun_prop)
            (fun x => (Real.abs_tanh_lt_one x).le) w 0 a
  rcases hh.lt_or_gt with hh | hh
  · have h1 := hpos (neg_pos.2 hh)
    rw [← integral_neg_eq_self _ (gaussianReal 0 1)] at h1
    simp only [mul_neg, ← neg_add, Real.tanh_neg, integral_neg, neg_pos] at h1
    exact h1.ne
  · exact (hpos hh).ne'

/-- The mean `𝔼 (1 - tanh² (w Z + h))² = 𝔼 sech⁴ (w Z + h)` is strictly decreasing in `|h|`. -/
theorem integral_one_sub_tanh_sq_sq_lt_of_abs_lt (hw : w ≠ 0) (hh : |h| < |h'|) :
    ∫ z, (1 - Real.tanh (w * z + h') ^ 2) ^ 2 ∂gaussianReal 0 1 <
      ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have key := integral_comp_add_mul_gaussianReal_lt_of_abs_lt
    (A := fun x => -(1 - Real.tanh x ^ 2) ^ 2) (fun x => by simp only [Real.tanh_neg, neg_sq])
    (fun x y hxy => neg_lt_neg (pow_lt_pow_left₀
      (sub_lt_sub_left (sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 hxy)) 1)
      (sub_nonneg.2 (Real.tanh_sq_lt_one y).le) two_ne_zero)) hw
    (integrable_exp_mul_comp_affine_gaussianReal (A := fun x => -(1 - Real.tanh x ^ 2) ^ 2)
      (by fun_prop) (fun y => by
      have h1 := Real.tanh_sq_lt_one y
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (sub_nonneg.2 h1.le) (by linarith [sq_nonneg (Real.tanh y)])) w) hh
  simp only [integral_neg, neg_lt_neg_iff] at key
  simpa only [add_comm] using key

/-- `𝔼 (1 - tanh² (w Z + h))² ≤ 1`. So the Almeida-Thouless number is at most `β²`. -/
theorem integral_one_sub_tanh_sq_sq_le_one (w h : ℝ) :
    ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
  have h1 := norm_integral_le_of_ae_norm_le (μ := gaussianReal 0 1) (C := 1)
    (f := fun z => (1 - Real.tanh (w * z + h) ^ 2) ^ 2) (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_one_sub_tanh_sq_le _))
  exact (le_abs_self _).trans h1

/-- **The overlap is small for a small field and `|β| < 1`:** a solution `q` of the fixed-point
equation satisfies `q (1 - β²) ≤ h²`, since `tanh² x ≤ x²`. -/
theorem fixedPoint_mul_one_sub_sq_le
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q) :
    q * (1 - β ^ 2) ≤ h ^ 2 := by
  have hq : 0 ≤ q := (fixedPoint_mem_Icc hfix).1
  have i1 := (IsGaussian.integrable_id (μ := gaussianReal 0 1)).const_mul (2 * (β * √q) * h)
  have i2 := ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).const_mul ((β * √q) ^ 2)
  have key := integral_mono (integrable_tanh_sq_affine (β * √q) h)
    ((i2.add i1).add (integrable_const (h ^ 2))) fun z => by
      have := sq_le_sq.2 (Real.abs_tanh_le_abs (β * √q * z + h))
      simp only [Pi.add_apply, id]
      linarith
  simp only [hfix, integral_add' (i2.add i1) (integrable_const _), integral_add' i2 i1,
    integral_const_mul, integral_const, probReal_univ] at key
  have e2 : ∫ z, id z ^ 2 ∂gaussianReal 0 1 = 1 := integral_sq_gaussianReal_zero_one
  have e1 : ∫ z, id z ∂gaussianReal 0 1 = 0 := by simp
  rw [e1, e2, mul_pow, Real.sq_sqrt hq] at key
  simp only [mul_one, mul_zero, add_zero, one_smul] at key
  linarith

/-- **The point `β² ≤ 1`, `h = 0` is a limit of points with a strict inequality.** For every field
`ε > 0` let `β' ε = β / (1 + ε)`. Then there is a solution `q' ε` of the fixed-point equation at
`(β' ε, ε)` that tends to `0` as `ε → 0`, and the Almeida-Thouless number at this point is smaller
than `1`. -/
theorem exists_tendsto_almeidaThouless_zero_field (hβ : β ^ 2 ≤ 1) :
    ∃ β' q' : ℝ → ℝ, Tendsto β' (𝓝[>] 0) (𝓝 β) ∧ Tendsto q' (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε > 0,
        ∫ z, Real.tanh (β' ε * √(q' ε) * z + ε) ^ 2 ∂gaussianReal 0 1 = q' ε ∧
        β' ε ^ 2 * ∫ z, (1 - Real.tanh (β' ε * √(q' ε) * z + ε) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1 := by
  choose Q hQ hQfix using fun h' : ℝ => exists_fixedPoint (β / (1 + h')) h'
  refine ⟨fun h' => β / (1 + h'), Q, ?_, ?_, fun h' h1 => ⟨(hQfix h').symm, ?_⟩⟩
  · have h2 : Tendsto (fun h' : ℝ => β / (1 + h')) (𝓝 0) (𝓝 (β / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
    simpa using h2.mono_left nhdsWithin_le_nhds
  · have h2 : Tendsto (fun h' : ℝ => h' * (1 + h') ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h' : ℝ => h' * (1 + h') ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun h' => (hQ h').1) ?_ h2
    filter_upwards [self_mem_nhdsWithin] with h' h1
    rw [Set.mem_Ioi] at h1
    have h3 := fixedPoint_mul_one_sub_sq_le (hQfix h').symm
    have h5 : 0 < (1 + h') ^ 2 := by positivity
    have h6 : Q h' * (1 - (β / (1 + h')) ^ 2) * (1 + h') ^ 2 =
      Q h' * ((1 + h') ^ 2 - β ^ 2) := by field_simp
    have h7 := mul_le_mul_of_nonneg_left
      (by nlinarith : h' ≤ (1 + h') ^ 2 - β ^ 2) (hQ h').1
    have h8 := mul_le_mul_of_nonneg_right h3 h5.le
    rw [h6] at h8
    exact le_of_mul_le_mul_right (h7.trans (h8.trans_eq (by ring))) h1
  · have h2 : (β / (1 + h')) ^ 2 < 1 := by
      have h3 : (0 : ℝ) < h' := h1
      rw [div_pow, div_lt_one (by positivity)]
      nlinarith
    exact (mul_le_of_le_one_right (sq_nonneg _) (integral_one_sub_tanh_sq_sq_le_one _ _)).trans_lt
      h2

/-- For every `w₀` there is a field `H ≥ h` such that the de Almeida–Thouless condition holds at
`(w, H)` for all `|w| ≤ |w₀|`. -/
theorem exists_forall_sq_mul_integral_one_sub_tanh_sq_sq_lt (w₀ h : ℝ) :
    ∃ H ≥ h, ∀ w, |w| ≤ |w₀| →
      w ^ 2 * ∫ z, (1 - Real.tanh (w * z + H) ^ 2) ^ 2 ∂gaussianReal 0 1 <
        ∫ z, Real.tanh (w * z + H) ^ 2 ∂gaussianReal 0 1 := by
  have h1 : Tendsto (fun H : ℝ => (w₀ ^ 2 + 1) * (4 * Real.exp (2 * w₀ ^ 2 - 2 * H))) atTop
      (𝓝 ((w₀ ^ 2 + 1) * (4 * 0))) := by
    refine ((Real.tendsto_exp_atBot.comp ?_).const_mul 4).const_mul _
    exact tendsto_atBot_add_const_left _ _
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  rw [mul_zero, mul_zero] at h1
  obtain ⟨H, hH, hH1⟩ := ((h1.eventually_lt_const one_pos).and (eventually_ge_atTop h)).exists
  refine ⟨H, hH1, fun w hw => ?_⟩
  have h2 : w ^ 2 ≤ w₀ ^ 2 := sq_le_sq.2 hw
  have h3 := one_sub_integral_tanh_sq_le w H
  have h4 : 4 * Real.exp (2 * w ^ 2 - 2 * H) ≤ 4 * Real.exp (2 * w₀ ^ 2 - 2 * H) := by gcongr
  have h5 : ∫ z, (1 - Real.tanh (w * z + H) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤
      1 - ∫ z, Real.tanh (w * z + H) ^ 2 ∂gaussianReal 0 1 := by
    rw [← integral_one_sub_tanh_sq_mul_add_gaussianReal]
    refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      ((integrable_const (1 : ℝ)).sub (integrable_tanh_sq_affine w H)) (.of_forall fun z => ?_)
    exact pow_le_of_le_one (sub_nonneg.2 (Real.tanh_sq_lt_one _).le)
      (sub_le_self _ (sq_nonneg _)) two_ne_zero
  have h6 := mul_le_mul h2 h5 (integral_nonneg fun z => sq_nonneg _) (sq_nonneg w₀)
  have h7 := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : 0 ≤ w₀ ^ 2 + 1)
  linarith

end SpinGlasses
