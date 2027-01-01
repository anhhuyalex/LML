/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.Influence
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
public import TauCeti.Analysis.Fourier.BooleanCube.Norm
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity

/-!
# Talagrand's `L¹`–`L²` inequality on the uniform cube

For a real function `f` on the cube with the uniform law,
`Var f ≤ (3 / 10) ∑ᵢ E (Dᵢ f)² / (1 + log (√(E (Dᵢ f)²) / E |Dᵢ f|))`, where `Dᵢ f` is the change of
`f` when the coordinate `i` is flipped. The constant cannot be smaller than `1 / 4`.

In the Walsh expansion the variance is `∑_{S ≠ ∅} f̂(S)²`, and
`f̂(S)² = ∑_{i ∈ S} f̂(S)² ∫₀¹ ρ ^ (|S| - 1) dρ`. So the variance is the sum over `i` of the
integral over `ρ` of the noise stability of the derivative `∂ᵢ f`. By hypercontractivity the noise
stability is at most `‖∂ᵢ f‖²` for the exponent `1 + ρ`, and the norms are interpolated between `L¹`
and `L²`. The book uses the differences `Dᵢ f` in place of the derivatives, which depend on one
coordinate less, and obtains the constant `9 / 10`.

## Main results

* `TauCeti.noiseStability_le_cubeNorm_sq`: noise stability and the norm with exponent `1 + ρ`.
* `TauCeti.variance_eq_sum_integral_noiseStability`: the representation of the variance.
* `TauCeti.variance_le_sum_cubeNorm_sq_div_log`, `TauCeti.variance_le_sum_expect_sq_div_log`: the
  inequality, for derivatives and for differences.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 9.9 and Exercise 9.3.
* I. Benjamini, G. Kalai and O. Schramm, *First passage percolation has sublinear distance
  variance*, Annals of Probability 31 (2003), 1970-1978, for the proof by hypercontractivity.
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Noise stability and the norm with exponent `1 + ρ`**: for `0 ≤ ρ ≤ 1`, the hypercontractive
inequality gives `noiseStability ρ f ≤ cubeNorm (1 + ρ) f ^ 2`. -/
theorem noiseStability_le_cubeNorm_sq {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : (ι → ZMod 2) → ℝ) : noiseStability ρ f ≤ cubeNorm (1 + ρ) f ^ 2 := by
  rw [noiseStability_def, sq]
  exact expect_mul_noise_le_cubeNorm_mul_cubeNorm hρ₀ hρ₀
    ((mul_le_of_le_one_left hρ₀ hρ₁).trans hρ₁) (sq ρ).le f f

/-- **The variance as an integral of noise stabilities**, in the variable `ρ = exp (-t)`:
`Var f = ∑ᵢ ∫₀¹ Stab_ρ (∂ᵢ f) dρ`, where `∂ᵢ f` is the derivative in direction `i`. -/
theorem variance_eq_sum_integral_noiseStability (f : (ι → ZMod 2) → ℝ) :
    variance f = ∑ i, ∫ t in Set.Ioi 0, exp (-t) * noiseStability (exp (-t)) (cubeDeriv i f) := by
  have hexp (S : Finset ι) (hS : S.Nonempty) (t : ℝ) :
      exp (-t) * exp (-t) ^ (#S - 1) = exp (-(#S : ℝ) * t) := by
    rw [← pow_succ', Nat.sub_add_cancel hS.card_pos, ← exp_natCast_mul]
    ring_nf
  have hneg (S : Finset ι) (hS : S.Nonempty) : -(#S : ℝ) < 0 :=
    neg_neg_of_pos (Nat.cast_pos.2 hS.card_pos)
  have h (i : ι) : ∫ t in Set.Ioi 0, exp (-t) * noiseStability (exp (-t)) (cubeDeriv i f) =
      ∑ S with i ∈ S, walshCoeff f S ^ 2 / #S := by
    have h1 (t : ℝ) : exp (-t) * noiseStability (exp (-t)) (cubeDeriv i f) =
        ∑ S with i ∈ S, exp (-(#S : ℝ) * t) * walshCoeff f S ^ 2 := by
      rw [noiseStability_cubeDeriv, mul_sum]
      refine sum_congr rfl fun S hS ↦ ?_
      rw [← mul_assoc, hexp S ⟨i, (mem_filter_univ S).1 hS⟩]
    simp only [h1]
    rw [integral_finsetSum _ fun S hS ↦ (integrableOn_exp_mul_Ioi
      (hneg S ⟨i, (mem_filter_univ S).1 hS⟩) 0).mul_const _]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [integral_mul_const, integral_exp_mul_Ioi (hneg S ⟨i, (mem_filter_univ S).1 hS⟩)]
    rw [mul_zero, exp_zero, neg_div_neg_eq]
    ring
  simp only [h, variance_eq_sum_sq_walshCoeff, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_const, nsmul_eq_mul]
  split_ifs with hS
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hS.card_ne_zero)]
  · simp [not_nonempty_iff_eq_empty.1 hS]

/-- **Talagrand's `L¹`–`L²` inequality on the uniform cube**, in terms of the derivatives `∂ᵢ f`:
`Var f ≤ (6 / 5) ∑ᵢ ‖∂ᵢ f‖₂² / (1 + log (‖∂ᵢ f‖₂ / ‖∂ᵢ f‖₁))`. -/
theorem variance_le_sum_cubeNorm_sq_div_log (f : (ι → ZMod 2) → ℝ) :
    variance f ≤ 6 / 5 * ∑ i, cubeNorm 2 (cubeDeriv i f) ^ 2 /
      (1 + log (cubeNorm 2 (cubeDeriv i f) / cubeNorm 1 (cubeDeriv i f))) := by
  have hN (i : ι) {p : ℝ} (hp : 0 < p) :
      lpNorm (cubeDeriv i f) (.ofReal p) (uniformOn .univ) = cubeNorm p (cubeDeriv i f) := by
    rw [← toReal_eLpNorm, eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm hp,
      ENNReal.toReal_ofReal (cubeNorm_nonneg _ _)]
    simp [cubeNorm_def]
  rw [variance_eq_sum_integral_noiseStability, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  refine (integral_Ioi_le_lpNorm_two_sq_div_log (μ := uniformOn .univ) (g := cubeDeriv i f)
    MemLp.of_discrete one_half_pos le_rfl
    (fun t _ ↦ mul_nonneg (exp_pos _).le (noiseStability_nonneg (exp_pos _).le _))
    fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans_eq ?_
  · rw [hN i (by positivity), show 2 * (1 / 2) * t = t by ring]
    exact noiseStability_le_cubeNorm_sq (exp_pos _).le
      (exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))) _
  · have h1 := hN i one_pos
    have h2 := hN i two_pos
    rw [ENNReal.ofReal_one] at h1
    rw [ENNReal.ofReal_ofNat] at h2
    rw [h1, h2, ← div_div]
    ring

/-- **Talagrand's `L¹`–`L²` inequality on the uniform cube**, in terms of the differences
`Dᵢ f x = f x - f (x + eᵢ)`: `Var f ≤ (3 / 10) ∑ᵢ E (Dᵢ f)² / (1 + log (√(E (Dᵢ f)²) / E |Dᵢ f|))`.
For `f = (-1) ^ xᵢ` both sides have the value `1` if `3 / 10` is replaced by `1 / 4`, so no constant
below `1 / 4` is possible. -/
theorem variance_le_sum_expect_sq_div_log (f : (ι → ZMod 2) → ℝ) :
    variance f ≤ 3 / 10 * ∑ i, (𝔼 x, (f x - f (x + Pi.single i 1)) ^ 2) /
      (1 + log (√(𝔼 x, (f x - f (x + Pi.single i 1)) ^ 2) /
        𝔼 x, |f x - f (x + Pi.single i 1)|)) := by
  refine (variance_le_sum_cubeNorm_sq_div_log f).trans_eq ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h (x : ι → ZMod 2) : |cubeDeriv i f x| = 2⁻¹ * |f x - f (x + Pi.single i 1)| := by
    rw [cubeDeriv_eq_walsh_smul, smul_eq_mul, smul_eq_mul]
    rw [abs_mul, abs_mul]
    simp
  have h1 : cubeNorm 1 (cubeDeriv i f) = 2⁻¹ * 𝔼 x, |f x - f (x + Pi.single i 1)| := by
    simp only [cubeNorm_def, h, rpow_one, inv_one, ← mul_expect]
  have h2 : cubeNorm 2 (cubeDeriv i f) ^ 2 =
      2⁻¹ ^ 2 * 𝔼 x, (f x - f (x + Pi.single i 1)) ^ 2 := by
    rw [cubeNorm_two_sq, mul_expect]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [← sq_abs, h, mul_pow, sq_abs]
  have h3 : cubeNorm 2 (cubeDeriv i f) = 2⁻¹ * √(𝔼 x, (f x - f (x + Pi.single i 1)) ^ 2) := by
    rw [← Real.sqrt_sq (cubeNorm_nonneg 2 (cubeDeriv i f)), h2, sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [h2, h1, h3, mul_div_mul_left _ _ (by norm_num)]
  ring
end TauCeti
