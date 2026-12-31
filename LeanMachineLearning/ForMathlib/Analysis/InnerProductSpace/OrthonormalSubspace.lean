/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A finite-dimensional space cannot approximate many orthonormal vectors

Let `v` be an orthonormal family and `U` a subspace of dimension `m`. The squared norms of the
projections of the `v i` on `U` add up to at most `m`. Hence, whatever `g i ∈ U` is chosen for each
`i ∈ s`, the squared errors `‖v i - g i‖²` add up to at least `#s - m`.

In learning theory `U` is the span of `m` fixed features (or of the kernel sections at `m` inputs)
and the `v i` are candidate targets: a predictor in `U` has, on average over the targets, an excess
risk of at least `1 - m / #s`, however it uses the labels.

## Main results

* `Orthonormal.sum_sq_norm_strongDual_apply_le`: Bessel's inequality for a linear form.
* `Orthonormal.sum_norm_sq_starProjection_le_finrank`: `∑ i ∈ s, ‖P_U (v i)‖² ≤ dim U`.
* `Orthonormal.card_sub_finrank_le_sum_norm_sub_sq`: `#s - dim U ≤ ∑ i ∈ s, ‖v i - g i‖²`.
-/

@[expose] public section

open Finset Module
open scoped InnerProductSpace

namespace Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {v : ι → E}

/-- **Bessel's inequality for a linear form:** the sum of the squared values of a continuous linear
form on an orthonormal family is at most the square of its norm. -/
theorem sum_sq_norm_strongDual_apply_le [CompleteSpace E] (hv : Orthonormal 𝕜 v) (s : Finset ι)
    (l : StrongDual 𝕜 E) : ∑ i ∈ s, ‖l (v i)‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h (i : ι) : ‖l (v i)‖ = ‖⟪v i, (InnerProductSpace.toDual 𝕜 E).symm l⟫_𝕜‖ := by
    rw [norm_inner_symm, InnerProductSpace.toDual_symm_apply]
  simpa only [h, LinearIsometryEquiv.norm_map] using
    hv.sum_inner_products_le (s := s) ((InnerProductSpace.toDual 𝕜 E).symm l)

/-- The squared norms of the projections of orthonormal vectors on a finite-dimensional subspace
add up to at most its dimension. -/
theorem sum_norm_sq_starProjection_le_finrank (hv : Orthonormal 𝕜 v) (s : Finset ι)
    (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] :
    ∑ i ∈ s, ‖U.starProjection (v i)‖ ^ 2 ≤ finrank 𝕜 U := by
  set b := stdOrthonormalBasis 𝕜 U
  have h (x : E) : ‖U.starProjection x‖ ^ 2 = ∑ j, ‖⟪x, (b j : E)⟫_𝕜‖ ^ 2 := by
    rw [U.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_norm_inner_right]
    exact sum_congr rfl fun j _ => by
      rw [U.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]
  simp only [h]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ => ?_).trans_eq (by simp)
  refine (hv.sum_inner_products_le (b j : E)).trans_eq ?_
  rw [Submodule.norm_coe, b.orthonormal.1 j, one_pow]

/-- **Lower bound for approximation from a finite-dimensional space**: whatever `g i ∈ U` is chosen
for each of the orthonormal targets `v i`, the squared errors add up to at least `#s - dim U`. -/
theorem card_sub_finrank_le_sum_norm_sub_sq (hv : Orthonormal 𝕜 v) (s : Finset ι)
    (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] {g : ι → E} (hg : ∀ i ∈ s, g i ∈ U) :
    (#s : ℝ) - finrank 𝕜 U ≤ ∑ i ∈ s, ‖v i - g i‖ ^ 2 := by
  have h (i : ι) (hi : i ∈ s) : 1 - ‖U.starProjection (v i)‖ ^ 2 ≤ ‖v i - g i‖ ^ 2 := by
    have hpyth := U.norm_sq_eq_add_norm_sq_starProjection (v i)
    rw [hv.1 i, one_pow, U.starProjection_orthogonal_val] at hpyth
    have hmin : ‖v i - U.starProjection (v i)‖ ≤ ‖v i - g i‖ := by
      rw [U.starProjection_minimal]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨g i, hg i hi⟩ : U)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hmin 2]
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  exact sub_le_sub_left (hv.sum_norm_sq_starProjection_le_finrank s U) _

end Orthonormal
