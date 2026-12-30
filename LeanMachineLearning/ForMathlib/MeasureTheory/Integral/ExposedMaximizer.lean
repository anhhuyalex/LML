/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A quadratic perturbation selects one maximizer of a linear functional

Let `A` be a set of square integrable functions, and let `g` be a weight. The linear functional
`k ↦ ∫ g k` can have several maximizers in `A`. Let `k₀` be a maximizer in `A` of the strictly
convex functional `k ↦ ∫ (g k + δ k² / 2)` with `δ > 0`. Then `k₀` is the only maximizer in `A` of
the linear functional with the weight `g + δ k₀`, up to equality almost everywhere. So a small
change of the weight is enough for a unique maximizer. The set `A` need not be convex.

The statement compares `k₀` with one function `k`, so `A` does not occur.

## Main results

* `MeasureTheory.integral_add_mul_mul_le_and_ae_eq`: the comparison of `k` and `k₀`.
-/

public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **A weight that selects a function.** Let `k` and `k₀` be square integrable, let `g k` and
`g k₀` be integrable, and let `δ > 0`. Suppose that the integral of `g k + δ k² / 2` is at most the
integral of `g k₀ + δ k₀² / 2`. Then the integral of `(g + δ k₀) k` is at most the integral of
`(g + δ k₀) k₀`. If these two integrals are equal, then `k = k₀` almost everywhere. -/
theorem integral_add_mul_mul_le_and_ae_eq {g k k₀ : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hk : MemLp k 2 μ) (hk₀ : MemLp k₀ 2 μ) (hg : Integrable (fun x => g x * k x) μ)
    (hg₀ : Integrable (fun x => g x * k₀ x) μ)
    (h : ∫ x, (g x * k x + δ / 2 * k x ^ 2) ∂μ ≤ ∫ x, (g x * k₀ x + δ / 2 * k₀ x ^ 2) ∂μ) :
    ∫ x, (g x + δ * k₀ x) * k x ∂μ ≤ ∫ x, (g x + δ * k₀ x) * k₀ x ∂μ ∧
      (∫ x, (g x + δ * k₀ x) * k x ∂μ = ∫ x, (g x + δ * k₀ x) * k₀ x ∂μ → k =ᵐ[μ] k₀) := by
  have h1 := hg.add (hk.integrable_sq.const_mul (δ / 2))
  have h2 := hg₀.add (hk₀.integrable_sq.const_mul (δ / 2))
  have h3 {l : X → ℝ} (hl : MemLp l 2 μ) (hgl : Integrable (fun x => g x * l x) μ) :
      Integrable (fun x => (g x + δ * k₀ x) * l x) μ := by
    simpa only [add_mul, mul_assoc, Pi.mul_apply] using
      hgl.fun_add ((hk₀.integrable_mul hl).const_mul δ)
  have h4 := (hk₀.sub hk).integrable_sq
  -- the difference of the weighted integrals controls the distance of `k` and `k₀`
  have h5 : ∫ x, (g x + δ * k₀ x) * k₀ x ∂μ - ∫ x, (g x + δ * k₀ x) * k x ∂μ =
      ∫ x, (g x * k₀ x + δ / 2 * k₀ x ^ 2) ∂μ - ∫ x, (g x * k x + δ / 2 * k x ^ 2) ∂μ +
        δ / 2 * ∫ x, (k₀ - k) x ^ 2 ∂μ := by
    rw [← integral_sub (h3 hk₀ hg₀) (h3 hk hg), ← integral_const_mul]
    refine .trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      ((integral_add (h2.sub h1) (h4.const_mul (δ / 2))).trans
        (congrArg (· + _) (integral_sub h2 h1)))
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have h6 : 0 ≤ ∫ x, (k₀ - k) x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  refine ⟨by linarith [mul_nonneg hδ.le h6], fun e => ?_⟩
  have h7 : ∫ x, (k₀ - k) x ^ 2 ∂μ = 0 :=
    h6.antisymm' (nonpos_of_mul_nonpos_right (a := δ / 2) (by linarith) (by positivity))
  exact ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) h4).1 h7).mono fun x hx =>
    (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)).symm

end MeasureTheory
