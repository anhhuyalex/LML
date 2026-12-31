/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.DoublingSequence

/-!
# Semigroups of symmetric operators

Let `S a`, `a : M`, be linear maps on a semi-inner product space with `S (a + b) = S a ∘ S b` and
every `S a` symmetric. Then the orbit norms `‖S a x‖` are log-convex, and any exponential bound on
an orbit holds with the constant `‖x‖`. No continuity and no generator is used.

The space may be a semi-inner product space, so both statements also apply to the Dirichlet form
of a reversible Markov semigroup.

## Main results

* `LinearMap.norm_sq_apply_add_le`: `‖S (a + b) x‖ ^ 2 ≤ ‖S (a + a) x‖ * ‖S (b + b) x‖`.
* `LinearMap.norm_apply_le_norm_mul_exp`: if `‖S t x‖ ≤ K e^{-φ t}` for all `t`, with `φ`
  additive, then `‖S t x‖ ≤ ‖x‖ e^{-φ t}`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 2.32,
  Lemma 2.33 and Theorem 2.18.
-/

public section

open Real

namespace LinearMap

variable {𝕜 E M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid M] {S : M → E →ₗ[𝕜] E}

/-- **Log-convexity of the orbit norms** of a semigroup of symmetric operators. -/
theorem norm_sq_apply_add_le (hS : ∀ a b x, S (a + b) x = S a (S b x))
    (hsymm : ∀ a, (S a).IsSymmetric) (a b : M) (x : E) :
    ‖S (a + b) x‖ ^ 2 ≤ ‖S (a + a) x‖ * ‖S (b + b) x‖ := by
  have key : inner 𝕜 (S (a + b) x) (S (a + b) x) = inner 𝕜 (S (b + b) x) (S (a + a) x) :=
    calc inner 𝕜 (S (a + b) x) (S (a + b) x)
        = inner 𝕜 (S a (S b x)) (S (a + b) x) := by rw [← hS]
      _ = inner 𝕜 (S b x) (S a (S (a + b) x)) := hsymm a _ _
      _ = inner 𝕜 (S b x) (S b (S (a + a) x)) := by
          rw [← hS, ← hS, show a + (a + b) = b + (a + a) by abel]
      _ = inner 𝕜 (S b (S b x)) (S (a + a) x) := (hsymm b _ _).symm
      _ = inner 𝕜 (S (b + b) x) (S (a + a) x) := by rw [← hS]
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), key, mul_comm]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- **Exponential decay without a constant**: if an orbit of a semigroup of symmetric operators
satisfies `‖S t x‖ ≤ K e^{-φ t}` for all times, with `φ` additive, then the bound holds with
`‖x‖` in place of `K`. -/
theorem norm_apply_le_norm_mul_exp (hS : ∀ a b x, S (a + b) x = S a (S b x))
    (hsymm : ∀ a, (S a).IsSymmetric) {x : E} (φ : M →+ ℝ) {K : ℝ}
    (h : ∀ t, ‖S t x‖ ≤ K * exp (-φ t)) (t : M) : ‖S t x‖ ≤ ‖x‖ * exp (-φ t) := by
  have hdouble (u : M) : ‖S u x‖ ^ 2 ≤ ‖x‖ * ‖S (u + u) x‖ := by
    have key : inner 𝕜 (S u x) (S u x) = inner 𝕜 x (S (u + u) x) := by rw [hsymm, ← hS]
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), key]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h1 := Real.le_mul_of_sq_le_mul_two_mul (a := fun m : ℕ => ‖S (m • t) x‖) (c := ‖x‖) (K := K)
    (r := exp (-φ t)) (norm_nonneg x) (exp_nonneg _)
    (fun m => (hdouble (m • t)).trans_eq (by rw [two_mul, add_nsmul]))
    fun m => (h _).trans_eq (by rw [map_nsmul, nsmul_eq_mul, ← mul_neg, exp_natCast_mul])
  simpa [mul_comm] using h1

end LinearMap
