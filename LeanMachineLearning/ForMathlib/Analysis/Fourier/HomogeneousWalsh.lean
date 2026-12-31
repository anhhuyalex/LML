/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Vector
public import TauCeti.Analysis.Fourier.BooleanCube.Norm

/-!
# Moments of a homogeneous Walsh polynomial

A function on the discrete cube is homogeneous of degree `k` if only the sets with `k` elements
occur in its Walsh expansion. The noise operator with the parameter `ρ` multiplies such a function
by `ρ ^ k`. Hypercontractivity therefore compares all its moments of an order larger than one. The
values of the function may lie in any real normed space.

## Main results

* `TauCeti.cubeNoise_eq_pow_smul`: the noise operator on homogeneous functions.
* `TauCeti.cubeNorm_norm_le_of_homogeneous`: the comparison of the norms of the orders `p` and `q`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 5.16.
-/

public section

open Finset Real

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- **The noise operator multiplies a homogeneous function of degree `k` by `ρ ^ k`.** -/
theorem cubeNoise_eq_pow_smul [AddCommGroup E] [Module ℝ E] (ρ : ℝ) {k : ℕ}
    {f : (ι → ZMod 2) → E} (hf : ∀ S : Finset ι, #S ≠ k → walshCoeff f S = 0) :
    cubeNoise ρ f = ρ ^ k • f := by
  ext x
  have h := cubeNoise_eq_sum_walshCoeff 1 f x
  simp only [cubeNoise_one_left, one_pow, one_smul] at h
  rw [cubeNoise_eq_sum_walshCoeff, Pi.smul_apply, h, smul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hS : #S = k
  · rw [hS, smul_comm]
  · simp [hf S hS]

/-- **Moments of a homogeneous function on the discrete cube.** If only sets with `k` elements occur
in the Walsh expansion of `f` and `1 < p ≤ q`, then
`‖f‖_q ≤ ((q - 1) / (p - 1)) ^ (k / 2) * ‖f‖_p`. -/
theorem cubeNorm_norm_le_of_homogeneous [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) {k : ℕ} {f : (ι → ZMod 2) → E}
    (hf : ∀ S : Finset ι, #S ≠ k → walshCoeff f S = 0) :
    cubeNorm q (fun x ↦ ‖f x‖) ≤
      ((q - 1) / (p - 1)) ^ ((k : ℝ) / 2) * cubeNorm p fun x ↦ ‖f x‖ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq1 : 0 < q - 1 := by linarith
  have hr : 0 < (q - 1) / (p - 1) := div_pos hq1 hp1
  set ρ := (√((q - 1) / (p - 1)))⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.2 (sqrt_pos.2 hr)
  have hρ2 : ρ ^ 2 * (q - 1) ≤ p - 1 := by
    have h1 : ρ ^ 2 = (p - 1) / (q - 1) := by rw [hρ, inv_pow, sq_sqrt hr.le, inv_div]
    rw [h1, div_mul_cancel₀ _ hq1.ne']
  have h := cubeNorm_norm_cubeNoise_le_of_sq_mul_le hpq (hp.trans_le hpq) hρ2 f
  have hsmul : (fun x ↦ ‖cubeNoise ρ f x‖) = ρ ^ k • fun x ↦ ‖f x‖ := by
    ext x
    simp only [cubeNoise_eq_pow_smul ρ hf, Pi.smul_apply, norm_smul, smul_eq_mul,
      norm_of_nonneg (pow_nonneg hρ0.le k)]
  rw [hsmul, cubeNorm_smul (by linarith), abs_of_pos (by positivity)] at h
  have hpow : ((q - 1) / (p - 1)) ^ ((k : ℝ) / 2) = (ρ ^ k)⁻¹ := by
    rw [hρ, inv_pow, inv_inv]
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hr.le]
    ring_nf
  rwa [hpow, inv_mul_eq_div, le_div_iff₀' (by positivity)]

end TauCeti
