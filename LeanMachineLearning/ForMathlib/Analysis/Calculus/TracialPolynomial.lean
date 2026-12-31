/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.Deriv.Aeval

/-!
# The first two derivatives of the trace of a polynomial

Let `τ` be a continuous trace on a normed algebra `𝔸`, that is a continuous linear map with
`τ (a b) = τ (b a)`, and let `A` be a continuous linear map from a normed space `E` to `𝔸`. For a
polynomial `p`, the derivative of `x ↦ τ (p (A x))` in the direction `h` is `τ (p' (A x) (A h))`.

This file bounds the first two derivatives when `𝔸` carries a second seminorm `F` which behaves
like the Hilbert–Schmidt norm: `‖τ (a b)‖ ≤ F a F b`, and `F (a b)` is at most `‖a‖ F b` and at most
`F a ‖b‖`. If `F (A h) ≤ K ‖h‖` and `q` is a real polynomial whose coefficients dominate the norms
of the coefficients of `p`, the first derivative is at most `F 1 K q' (‖A x‖)` and the second one at
most `K² q'' (‖A x‖)`. The main example is the trace on `N × N` matrices, with the operator norm
and the Frobenius norm, where `F 1 = √N`.

## Main results

* `Polynomial.norm_aeval_le_eval_of_norm_coeff_le`: `‖p a‖ ≤ q (‖a‖)`.
* `Polynomial.seminorm_fderiv_aeval_le`: the derivative of `a ↦ p a` in the direction `h` has
  seminorm at most `q' (‖a‖) F h`.
* `ContinuousLinearMap.hasFDerivAt_map_aeval_of_map_mul_comm`: the derivative of `x ↦ τ (p (A x))`.
* `ContinuousLinearMap.norm_fderiv_map_aeval_le`,
  `ContinuousLinearMap.norm_iteratedFDeriv_two_map_aeval_le`: the two bounds.

## References

* R. van Handel, *Probability in High Dimension*, proof of Lemma 9.26 (matrices and monomials).
-/

public section

open Polynomial Finset

variable {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

namespace Polynomial

/-- The derivative keeps a domination of the coefficients. -/
theorem norm_coeff_derivative_le_of_norm_coeff_le {p : 𝕜[X]} {q : ℝ[X]}
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) (k : ℕ) :
    ‖(derivative p).coeff k‖ ≤ (derivative q).coeff k := by
  rw [coeff_derivative, coeff_derivative, norm_mul]
  refine mul_le_mul (hpq _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hpq _))
  simpa using Nat.norm_cast_le (α := 𝕜) (k + 1)

private theorem natDegree_le_of_norm_coeff_le {p : 𝕜[X]} {q : ℝ[X]}
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) : p.natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
    norm_le_zero_iff.1 ((hpq k).trans_eq (coeff_eq_zero_of_natDegree_lt hk))

/-- If the coefficients of `q` dominate the norms of the coefficients of `p`, then
`‖p a‖ ≤ q (‖a‖)`. -/
theorem norm_aeval_le_eval_of_norm_coeff_le [NormOneClass 𝔸] {p : 𝕜[X]} {q : ℝ[X]}
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) (a : 𝔸) : ‖aeval a p‖ ≤ q.eval ‖a‖ := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_norm_coeff_le hpq)),
    eval_eq_sum_range]
  refine norm_sum_le_of_le _ fun k _ => (norm_smul_le _ _).trans ?_
  exact mul_le_mul (hpq k) (norm_pow_le a k) (norm_nonneg _) ((norm_nonneg _).trans (hpq k))

/-- A polynomial is a smooth function on a normed algebra, which need not be commutative. -/
theorem contDiff_aeval_normedAlgebra (p : 𝕜[X]) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n fun a : 𝔸 => aeval a p := by
  simp only [aeval_eq_sum_range]
  fun_prop

/-- The derivative of `a ↦ p a` on a normed algebra which need not be commutative. -/
theorem fderiv_aeval_apply_eq_sum (p : 𝕜[X]) (a h : 𝔸) :
    fderiv 𝕜 (fun a : 𝔸 => aeval a p) a h = ∑ k ∈ range (p.natDegree + 1), p.coeff k •
      ∑ i ∈ range k, a ^ (k - 1 - i) * h * a ^ i := by
  have hd := HasFDerivAt.fun_sum (u := range (p.natDegree + 1)) fun k _ =>
    (hasFDerivAt_pow' (𝕜 := 𝕜) k (x := a)).const_smul (p.coeff k)
  simp only [Pi.smul_apply] at hd
  simp only [aeval_eq_sum_range]
  rw [hd.fderiv]
  simp

/-- **The derivative of a polynomial in a normed algebra.** Let `F` be a seminorm with
`F (a b) ≤ ‖a‖ F b` and `F (a b) ≤ F a ‖b‖`. If the coefficients of `q` dominate the norms of the
coefficients of `p`, then the derivative of `a ↦ p a` in the direction `h` has seminorm at most
`q' (‖a‖) F h`. -/
theorem seminorm_fderiv_aeval_le [NormOneClass 𝔸] {F : Seminorm 𝕜 𝔸}
    (hl : ∀ a b, F (a * b) ≤ ‖a‖ * F b) (hr : ∀ a b, F (a * b) ≤ F a * ‖b‖) {p : 𝕜[X]} {q : ℝ[X]}
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) (a h : 𝔸) :
    F (fderiv 𝕜 (fun a : 𝔸 => aeval a p) a h) ≤ (derivative q).eval ‖a‖ * F h := by
  have hterm (k i : ℕ) (hi : i ∈ range k) :
      F (a ^ (k - 1 - i) * h * a ^ i) ≤ ‖a‖ ^ (k - 1) * F h := by
    have hik : k - 1 - i + i = k - 1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (mem_range.1 hi))
    calc F (a ^ (k - 1 - i) * h * a ^ i)
        ≤ ‖a ^ (k - 1 - i)‖ * F h * ‖a ^ i‖ :=
          (hr _ _).trans (mul_le_mul_of_nonneg_right (hl _ _) (norm_nonneg _))
      _ ≤ ‖a‖ ^ (k - 1 - i) * F h * ‖a‖ ^ i := by gcongr <;> exact norm_pow_le _ _
      _ = ‖a‖ ^ (k - 1) * F h := by rw [mul_right_comm, ← pow_add, hik]
  have hsum {ι : Type} (s : Finset ι) (f : ι → 𝔸) : F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, F (f i) :=
    le_sum_of_subadditive F (map_zero F).le (map_add_le_add F) s f
  have hq (k : ℕ) : 0 ≤ q.coeff k * k * ‖a‖ ^ (k - 1) * F h := by
    have := (norm_nonneg _).trans (hpq k)
    have := apply_nonneg F h
    positivity
  rw [fderiv_aeval_apply_eq_sum, derivative_eval, sum_over_range' _ (by simp) (q.natDegree + 1)
    (Nat.lt_succ_self _), Finset.sum_mul]
  refine (hsum _ _).trans ((sum_le_sum fun k _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (Nat.succ_le_succ (natDegree_le_of_norm_coeff_le hpq)))
    fun k _ _ => hq k))
  rw [map_smul_eq_mul, mul_assoc, mul_assoc]
  refine mul_le_mul (hpq k) ?_ (apply_nonneg F _) ((norm_nonneg _).trans (hpq k))
  refine (hsum _ _).trans ((sum_le_card_nsmul _ _ _ (hterm k)).trans_eq ?_)
  rw [card_range, nsmul_eq_mul]

end Polynomial

namespace ContinuousLinearMap

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- A trace of a polynomial of a linear map is a smooth function. -/
theorem contDiff_map_aeval (τ : 𝔸 →L[𝕜] G) (A : E →L[𝕜] 𝔸) (p : 𝕜[X]) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n fun x => τ (aeval (A x) p) :=
  τ.contDiff.comp ((contDiff_aeval_normedAlgebra p n).comp A.contDiff)

/-- **The derivative of the trace of a polynomial.** If `τ (a b) = τ (b a)`, the derivative of
`x ↦ τ (p (A x))` in the direction `h` is `τ (p' (A x) (A h))`. -/
theorem hasFDerivAt_map_aeval_of_map_mul_comm {τ : 𝔸 →L[𝕜] G} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (A : E →L[𝕜] 𝔸) (p : 𝕜[X]) (x : E) :
    HasFDerivAt (fun x => τ (aeval (A x) p))
      (τ ∘L ContinuousLinearMap.mul 𝕜 𝔸 (aeval (A x) (derivative p)) ∘L A) x := by
  have hd := ((contDiff_map_aeval τ A p 1).differentiable one_ne_zero x).hasFDerivAt
  refine hd.congr_fderiv (ext fun h => ?_)
  have hline : HasDerivAt (fun s : 𝕜 => x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const h).const_add x
  have h1 := (A.hasFDerivAt.comp_hasDerivAt 0 hline).map_aeval_of_map_mul_comm τ hτ p
  have h2 := HasFDerivAt.comp_hasDerivAt 0 (by simpa using hd) hline
  simpa using h2.unique h1

section Bounds

variable [NormOneClass 𝔸] {F : Seminorm 𝕜 𝔸} {τ : 𝔸 →L[𝕜] G} {A : E →L[𝕜] 𝔸} {p : 𝕜[X]} {q : ℝ[X]}
  {K : ℝ}

/-- **The first derivative of the trace of a polynomial** is at most `F 1 K q' (‖A x‖)`. Here
`‖τ (a b)‖ ≤ F a F b`, `F (a b) ≤ ‖a‖ F b`, `F (A h) ≤ K ‖h‖`, and the coefficients of `q` dominate
the norms of the coefficients of `p`. -/
theorem norm_fderiv_map_aeval_le (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hF : ∀ a b, ‖τ (a * b)‖ ≤ F a * F b) (hl : ∀ a b, F (a * b) ≤ ‖a‖ * F b) (hK0 : 0 ≤ K)
    (hK : ∀ h, F (A h) ≤ K * ‖h‖) (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) (x : E) :
    ‖fderiv 𝕜 (fun x => τ (aeval (A x) p)) x‖ ≤ F 1 * K * (derivative q).eval ‖A x‖ := by
  have hp := norm_aeval_le_eval_of_norm_coeff_le (norm_coeff_derivative_le_of_norm_coeff_le hpq)
    (A x)
  have h0 := (norm_nonneg _).trans hp
  have h1 := apply_nonneg F 1
  rw [(hasFDerivAt_map_aeval_of_map_mul_comm hτ A p x).fderiv]
  refine opNorm_le_bound _ (by positivity) fun h => ?_
  have hF1 : F (aeval (A x) (derivative p)) ≤ (derivative q).eval ‖A x‖ * F 1 := by
    simpa using (hl (aeval (A x) (derivative p)) 1).trans (mul_le_mul_of_nonneg_right hp h1)
  calc ‖τ (aeval (A x) (derivative p) * A h)‖
      ≤ ((derivative q).eval ‖A x‖ * F 1) * (K * ‖h‖) :=
        (hF _ _).trans (mul_le_mul hF1 (hK h) (apply_nonneg F _) (by positivity))
    _ = F 1 * K * (derivative q).eval ‖A x‖ * ‖h‖ := by ring

/-- **The second derivative of the trace of a polynomial** is at most `K² q'' (‖A x‖)`, under the
hypotheses of `ContinuousLinearMap.norm_fderiv_map_aeval_le` and `F (a b) ≤ F a ‖b‖`. The bound does
not contain `F 1`: this is the gain in the central limit theorem for traces of random matrices. -/
theorem norm_iteratedFDeriv_two_map_aeval_le (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hF : ∀ a b, ‖τ (a * b)‖ ≤ F a * F b) (hl : ∀ a b, F (a * b) ≤ ‖a‖ * F b)
    (hr : ∀ a b, F (a * b) ≤ F a * ‖b‖) (hK0 : 0 ≤ K) (hK : ∀ h, F (A h) ≤ K * ‖h‖)
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) (x : E) :
    ‖iteratedFDeriv 𝕜 2 (fun x => τ (aeval (A x) p)) x‖ ≤
      K ^ 2 * (derivative (derivative q)).eval ‖A x‖ := by
  have hpq' := norm_coeff_derivative_le_of_norm_coeff_le hpq
  have hq2 := (norm_nonneg _).trans (norm_aeval_le_eval_of_norm_coeff_le
    (norm_coeff_derivative_le_of_norm_coeff_le hpq') (A x))
  have hf (x : E) := (hasFDerivAt_map_aeval_of_map_mul_comm hτ A p x).fderiv
  have hd (h : E) : HasFDerivAt (fun y => fderiv 𝕜 (fun x => τ (aeval (A x) p)) y h)
      ((τ ∘L (ContinuousLinearMap.mul 𝕜 𝔸).flip (A h)) ∘L
        (fderiv 𝕜 (fun a : 𝔸 => aeval a (derivative p)) (A x) ∘L A)) x := by
    simp only [hf]
    exact (τ ∘L (ContinuousLinearMap.mul 𝕜 𝔸).flip (A h)).hasFDerivAt.comp x
      ((((contDiff_aeval_normedAlgebra (derivative p) 1).differentiable one_ne_zero
        (A x)).hasFDerivAt).comp x A.hasFDerivAt)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hdiff : DifferentiableAt 𝕜 (fderiv 𝕜 fun x => τ (aeval (A x) p)) x :=
    ((contDiff_map_aeval τ A p 2).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hm : iteratedFDeriv 𝕜 2 (fun x => τ (aeval (A x) p)) x m =
      τ (fderiv 𝕜 (fun a : 𝔸 => aeval a (derivative p)) (A x) (A (m 0)) * A (m 1)) := by
    rw [iteratedFDeriv_two_apply]
    have := (hd (m 1)).fderiv
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)] at this
    simpa using congr($this (m 0))
  rw [hm, Fin.prod_univ_two]
  have h2 := seminorm_fderiv_aeval_le hl hr hpq' (A x) (A (m 0))
  calc _ ≤ ((derivative (derivative q)).eval ‖A x‖ * (K * ‖m 0‖)) * (K * ‖m 1‖) :=
        (hF _ _).trans (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left (hK _) hq2)) (hK _)
          (apply_nonneg F _) (by positivity))
    _ = _ := by ring

end Bounds

end ContinuousLinearMap
