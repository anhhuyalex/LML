/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Square roots are Lipschitz at a coercive operator

For symmetric operators `X ≥ 0` and `Y ≥ c > 0` on a finite dimensional real inner product space,
`‖X - Y‖ ≤ ‖X² - Y²‖ / c`. Applied to `X = √S`, `Y = √T` it shows that the square root is
Lipschitz near a positive definite operator, with no condition on `S`.

## Main results

* `LinearMap.IsSymmetric.norm_sub_apply_le_of_norm_sq_sub_le`.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `X` is nonnegative, `Y` is bounded below by `c > 0` and `‖(X² - Y²) v‖ ≤ M ‖v‖`, then
`‖(X - Y) v‖ ≤ (M / c) ‖v‖`. -/
theorem LinearMap.IsSymmetric.norm_sub_apply_le_of_norm_sq_sub_le {X Y : E →ₗ[ℝ] E}
    (hX : X.IsSymmetric) (hY : Y.IsSymmetric) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hX0 : ∀ v, 0 ≤ ⟪X v, v⟫) (hYc : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪Y v, v⟫)
    (h : ∀ v, ‖X (X v) - Y (Y v)‖ ≤ M * ‖v‖) (v : E) : ‖(X - Y) v‖ ≤ M / c * ‖v‖ := by
  have hD : (X - Y).IsSymmetric := hX.sub hY
  set b := hD.eigenvectorBasis rfl with hb
  set μ := hD.eigenvalues rfl with hμ
  have hDb : ∀ i, (X - Y) (b i) = μ i • b i := fun i => by
    simpa using hD.apply_eigenvectorBasis rfl i
  have hμb : ∀ i, |μ i| ≤ M / c := fun i => by
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    have key : ⟪X (X (b i)) - Y (Y (b i)), b i⟫ = μ i * (⟪X (b i), b i⟫ + ⟪Y (b i), b i⟫) := by
      have e : X (X (b i)) - Y (Y (b i)) = X ((X - Y) (b i)) + (X - Y) (Y (b i)) := by
        simp [map_sub]
      rw [e, inner_add_left, hD (Y (b i)), hDb, map_smul, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have hle : |⟪X (X (b i)) - Y (Y (b i)), b i⟫| ≤ M := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      simpa [hn] using h (b i)
    have hsum : c ≤ ⟪X (b i), b i⟫ + ⟪Y (b i), b i⟫ := by
      have := hYc (b i)
      rw [hn, one_pow, mul_one] at this
      linarith [hX0 (b i)]
    rw [key, abs_mul, abs_of_nonneg (hc.le.trans hsum)] at hle
    rw [le_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans hle
  have hr : 0 ≤ M / c := div_nonneg hM hc.le
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).1 ?_
  rw [mul_pow, ← b.sum_sq_inner_right ((X - Y) v), ← b.sum_sq_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hD (b i) v, hDb, real_inner_smul_left, mul_pow, ← sq_abs (μ i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hμb i) 2) (sq_nonneg _)
