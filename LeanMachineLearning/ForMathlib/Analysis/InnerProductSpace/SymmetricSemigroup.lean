/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exp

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
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · have h0 : ‖S t x‖ ^ 2 ≤ 0 := (hdouble t).trans_eq (by rw [← hx, zero_mul])
    rw [← hx, zero_mul]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h0 (sq_nonneg _)) |>.le
  have hiter (n : ℕ) : (‖S t x‖ / ‖x‖) ^ 2 ^ n ≤ ‖S (2 ^ n • t) x‖ / ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) hx]
      refine (mul_le_mul_of_nonneg_right (hdouble (2 ^ n • t)) hx.le).trans_eq ?_
      rw [← add_nsmul, ← mul_two]
      ring
  have hr : ‖S t x‖ / ‖x‖ * exp (φ t) ≤ 1 := by
    by_contra! hr
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K / ‖x‖) hr
    refine (hm.trans_le (pow_le_pow_right₀ hr.le Nat.lt_two_pow_self.le)).not_ge ?_
    rw [mul_pow, ← exp_natCast_mul]
    refine (mul_le_mul_of_nonneg_right (hiter m) (exp_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    refine (mul_le_mul_of_nonneg_right (h _) (exp_nonneg _)).trans_eq ?_
    have hcancel : exp (-φ (2 ^ m • t)) * exp (((2 ^ m : ℕ) : ℝ) * φ t) = 1 := by
      simp [← exp_add]
    rw [mul_assoc, hcancel, mul_one]
  rw [div_mul_eq_mul_div, div_le_one hx, ← le_div_iff₀ (exp_pos _)] at hr
  simpa [div_eq_mul_inv, exp_neg] using hr

end LinearMap
