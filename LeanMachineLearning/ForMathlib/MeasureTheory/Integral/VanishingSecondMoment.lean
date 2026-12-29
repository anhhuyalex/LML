/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Functions with a vanishing second moment

If the integral of the square of a function is at most `0`, then the function is `0` almost
everywhere. Applied to a difference, this says that two functions at mean square distance `0` are
equal almost everywhere. The measure is arbitrary, and the only hypothesis is that the square is
integrable: without it the Bochner integral of the square is `0` by convention.

`TauCeti.ae_eq_iff_lintegral_enorm_sub_sq_eq_zero` is the version for the lower integral, and
`TauCeti.sum_integral_sq_eq_zero_iff` the version for the sum of finitely many second moments of
real functions.

## Main results

* `MeasureTheory.integral_norm_sub_sq_nonpos_iff`: two functions with values in a normed group.
* `MeasureTheory.integral_sub_sq_nonpos_iff`: two real functions.
* `MeasureTheory.integral_sq_nonpos_iff`: one real function.
-/

public section

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- **Functions at mean square distance zero are equal almost everywhere:** if `‖f - g‖²` is
integrable, then `∫ ‖f - g‖² ≤ 0` if and only if `f = g` almost everywhere. -/
theorem integral_norm_sub_sq_nonpos_iff {E : Type*} [NormedAddCommGroup E] {f g : α → E}
    (h : Integrable (fun x => ‖f x - g x‖ ^ 2) μ) :
    ∫ x, ‖f x - g x‖ ^ 2 ∂μ ≤ 0 ↔ f =ᵐ[μ] g := by
  rw [(integral_nonneg fun x => sq_nonneg ‖f x - g x‖).ge_iff_eq',
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h]
  exact Filter.eventually_congr (ae_of_all _ fun x => by simp [sub_eq_zero])

/-- **Real functions at mean square distance zero are equal almost everywhere:** if `(f - g)²` is
integrable, then `∫ (f - g)² ≤ 0` if and only if `f = g` almost everywhere. -/
theorem integral_sub_sq_nonpos_iff {f g : α → ℝ} (h : Integrable (fun x => (f x - g x) ^ 2) μ) :
    ∫ x, (f x - g x) ^ 2 ∂μ ≤ 0 ↔ f =ᵐ[μ] g := by
  simpa using integral_norm_sub_sq_nonpos_iff (f := f) (g := g) (μ := μ) (by simpa using h)

/-- **A real function with second moment zero vanishes almost everywhere:** if `f²` is integrable,
then `∫ f² ≤ 0` if and only if `f = 0` almost everywhere. -/
theorem integral_sq_nonpos_iff {f : α → ℝ} (h : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, f x ^ 2 ∂μ ≤ 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  simpa [Filter.EventuallyEq] using integral_sub_sq_nonpos_iff (f := f) (g := fun _ => 0) (μ := μ)
    (by simpa using h)

end MeasureTheory
