/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Statistics.LassoStability
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold

/-!
# How nearly a message passing step solves the lasso

One step of approximate message passing for the lasso is `x = η_θ(u)`, `u = x' + Aᵀ z'`,
`z = y - A x + b z'`, where `η_θ` is soft thresholding and `b` is the Onsager coefficient.
Then `v = (u - x) / θ` is a subgradient of the `ℓ¹` norm at `x`, and the gradient
`lam v - Aᵀ (y - A x)` of the lasso objective is small when the successive iterates are close and
`lam = (1 - b) θ`. Together with the stability of the lasso this bounds the distance from `x` to
the lasso solution. Everything is deterministic.

The gradient bound holds in any real inner product spaces; the bound on the distance uses the
coordinates of the `ℓ¹` norm.

## Main results

* `abs_lassoGradient_le_of_amp`: the bound on the gradient.
* `norm_sub_le_of_amp_of_lasso_minimizer`: the bound on the distance to a lasso solution.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory 58,
  2012, the proof of Theorem 1.8 (the subgradient computation and Lemma 3.1).
-/

public section

open Finset TauCeti
open scoped RealInnerProductSpace

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rescaled truncation `(u - η_θ(u)) / θ` is a subgradient of the absolute value at
`η_θ(u)`. -/
private theorem abs_div_le_one_and_mul_softThreshold {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    |(u - softThreshold θ u) / θ| ≤ 1 ∧
      (u - softThreshold θ u) / θ * softThreshold θ u = |softThreshold θ u| := by
  have h := (eq_softThreshold_iff (z := u) hθ.le).1 rfl
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hθ, div_le_one hθ]
    exact (abs_sub_softThreshold_le θ u).trans_eq (abs_of_pos hθ)
  · by_cases h0 : softThreshold θ u = 0
    · simp [h0]
    rw [h.1 h0, mul_div_cancel_left₀ _ hθ.ne']
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn, neg_one_mul]
    · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

/-- **The gradient of the lasso objective after one message passing step.** With
`u - x' = Aᵀ z'` and `z = y - A x + b z'`, the vector `lam (u - x) / θ - Aᵀ (y - A x)` is bounded
by the increments `x - x'`, `z - z'` and the mismatch between `lam / θ` and `1 - b`. When
`x = η_θ(u)` the vector `(u - x) / θ` is a subgradient of the `ℓ¹` norm at `x`, so this is a
gradient of the lasso objective. -/
theorem abs_lassoGradient_le_of_amp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] F) (y : F) {lam θ b L : ℝ} {x x' u : E} {z z' : F} (hlam : 0 ≤ lam) (hθ : 0 < θ)
    (hL : ∀ w, ‖A w‖ ≤ L * ‖w‖) (hu : ∀ r, ⟪u - x', r⟫ = ⟪z', A r⟫)
    (hz : z = y - A x + b • z') (r : E) :
    |lam / θ * ⟪u - x, r⟫ - ⟪y - A x, A r⟫| ≤
      (lam / θ * ‖x - x'‖ + L * ‖z - z'‖ + |lam / θ - (1 - b)| * (L * ‖z'‖)) * ‖r‖ := by
  have hsum : ⟪u - x, r⟫ = ⟪z', A r⟫ - ⟪x - x', r⟫ := by
    rw [← hu r, ← inner_sub_left, show u - x' - (x - x') = u - x by abel]
  have hres : y - A x = z - b • z' := by rw [hz]; abel
  have hsplit : lam / θ * ⟪u - x, r⟫ - ⟪y - A x, A r⟫ =
      -(lam / θ * ⟪x - x', r⟫) - ⟪z - z', A r⟫ + (lam / θ - (1 - b)) * ⟪z', A r⟫ := by
    rw [hsum, hres, inner_sub_left z, inner_sub_left z, real_inner_smul_left]
    ring
  have h1 : |lam / θ * ⟪x - x', r⟫| ≤ lam / θ * ‖x - x'‖ * ‖r‖ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hlam hθ.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (div_nonneg hlam hθ.le)
  have h2 (w : F) : |⟪w, A r⟫| ≤ L * ‖w‖ * ‖r‖ :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hL r) (norm_nonneg w)).trans_eq (by ring))
  have h3 : |(lam / θ - (1 - b)) * ⟪z', A r⟫| ≤
      |lam / θ - (1 - b)| * (L * ‖z'‖) * ‖r‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z') (abs_nonneg _)
  rw [hsplit]
  refine (abs_add_le _ _).trans (((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_neg _).trans_le h1) (h2 _))) h3)).trans_eq (by ring))

/-- **A message passing step is close to the lasso solution.** If moreover `x̂` has an objective no
larger than that of `x`, and `A` is bounded below by `c` on the vectors supported on the
coordinates with `|u i - x i| ≥ (1 - κ) θ` and `k` more coordinates, then `‖x̂ - x‖ ≤ 8 ε / c²`,
where `ε` is the gradient bound of `abs_lassoGradient_le_of_amp`, provided `ε` is small. -/
theorem norm_sub_le_of_amp_of_lasso_minimizer (A : EuclideanSpace ℝ ι →ₗ[ℝ] F) (y : F)
    {lam θ b L c κ ε : ℝ} {k : ℕ} {x x' u xhat : EuclideanSpace ℝ ι} {z z' : F}
    (hlam : 0 < lam) (hθ : 0 < θ) (hL0 : 0 ≤ L) (hL : ∀ w, ‖A w‖ ≤ L * ‖w‖)
    (hu : ∀ r, ⟪u - x', r⟫ = ⟪z', A r⟫) (hx : ∀ i, x i = softThreshold θ (u i))
    (hz : z = y - A x + b • z')
    (hε : lam / θ * ‖x - x'‖ + L * ‖z - z'‖ + |lam / θ - (1 - b)| * (L * ‖z'‖) ≤ ε)
    (hκ : 0 < κ) (hc : 0 < c) (hk : 1 ≤ k)
    (hlow : ∀ T : Finset ι, #T ≤ k → ∀ w : EuclideanSpace ℝ ι,
      (∀ i ∉ T, |(u i - x i) / θ| < 1 - κ → w i = 0) → c * ‖w‖ ≤ ‖A w‖)
    (hsmall : 2 * ((L + c) * ε) ≤ c * (lam * κ * √k))
    (hmin : ‖y - A xhat‖ ^ 2 / 2 + lam * ∑ i, |xhat i| ≤
      ‖y - A x‖ ^ 2 / 2 + lam * ∑ i, |x i|) :
    ‖xhat - x‖ ≤ 8 * ε / c ^ 2 := by
  have hv (i : ι) : |(u i - x i) / θ| ≤ 1 ∧ (u i - x i) / θ * x i = |x i| := by
    rw [hx i]
    exact abs_div_le_one_and_mul_softThreshold hθ (u i)
  have hε0 : 0 ≤ ε := le_trans (add_nonneg (add_nonneg
    (mul_nonneg (div_nonneg hlam.le hθ.le) (norm_nonneg _)) (mul_nonneg hL0 (norm_nonneg _)))
    (mul_nonneg (abs_nonneg _) (mul_nonneg hL0 (norm_nonneg _)))) hε
  refine norm_le_of_lasso_objective_le A y hlam hκ hc hk hε0 (fun i => (hv i).1)
    (fun i => (hv i).2) ?_ (by rwa [add_sub_cancel]) hL0 hL hlow hsmall
  have h := abs_lassoGradient_le_of_amp A y (b := b) hlam.le hθ hL hu hz (xhat - x)
  have hsum : lam * ∑ i, (u i - x i) / θ * (xhat - x) i = lam / θ * ⟪u - x, xhat - x⟫ := by
    rw [PiLp.inner_apply, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      ring
  rw [← hsum] at h
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hε (norm_nonneg _))).trans
    (neg_le_of_abs_le h)
