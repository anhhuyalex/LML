/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights

/-!
# Derivative of the log-partition function in a tilt parameter, as an explicit ratio of sums

For any finite nonempty type `α`, an energy `d : α → ℝ` and an observable `b : α → ℝ`,
`s ↦ log ∑ₓ exp (d x + s b x)` has derivative `∑ₓ exp (d x + s b x) b x / ∑ₓ exp (d x + s b x)`,
the Gibbs average of `b`. With the convexity of this function in `s`
(`convexOn_log_sum_exp_add_mul`) it is the finite-volume input of every
"derivative of the pressure converges" argument. The measure-theoretic form with the Boltzmann
measure written as `Measure.count.tilted` is `MeasureTheory.hasDerivAt_log_sum_exp_path`.
Both are instances of `TauCeti.hasDerivAt_log_sum_of_logDeriv`: for any positive or signed weights
with nonzero sum, the derivative of the log of the sum is the average of the logarithmic
derivatives under the normalized weights. The derivative of a Gibbs average is the Gibbs covariance
(`hasDerivAt_sum_exp_add_mul_mul_div`).

In the field variable `y : α → ℝ` (section `Gradient`): `hasFDerivAt_log_sum_exp` (the gradient
is the Gibbs weight vector), `fderiv_log_sum_exp_single` and `fderiv_fderiv_log_sum_exp_single`
(partial derivatives `w_l` and Hessian `w_l (1[l = k] - w_k)`), and `contDiff_log_sum_exp`.
-/

@[expose] public section

open Finset

/-- **The derivative of a log-partition function**: if each weight `F t` has logarithmic
derivative `g t` at `x`, then `log ∑ t, F t` has as derivative the average of `g` under the
normalized weights. -/
theorem TauCeti.hasDerivAt_log_sum_of_logDeriv {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {g : ι → ℝ}
    {x : ℝ} (hF : ∀ t, HasDerivAt (F t) (F t x * g t) x) (h0 : ∑ t, F t x ≠ 0) :
    HasDerivAt (fun y => Real.log (∑ t, F t y))
      (∑ t, TauCeti.normalizeWeights (fun s => F s x) t * g t) x := by
  refine ((HasDerivAt.fun_sum fun t _ => hF t).log h0).congr_deriv ?_
  simp only [TauCeti.normalizeWeights_apply, sum_div, div_mul_eq_mul_div]

/-- Derivative of a sum of exponentially tilted terms in the tilt parameter. -/
theorem hasDerivAt_sum_exp_add_mul_mul {α : Type*} [Fintype α] (d b f : α → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∑ x, Real.exp (d x + r * b x) * f x)
      (∑ x, Real.exp (d x + s * b x) * (f x * b x)) s :=
  HasDerivAt.fun_sum fun x _ => by
    simpa only [one_mul, mul_right_comm, mul_assoc, mul_comm (b x)] using
      ((((hasDerivAt_id' s).mul_const (b x)).const_add (d x)).exp).mul_const (f x)

/-- **Derivative of the log-partition function in a tilt parameter.** -/
theorem hasDerivAt_log_sum_exp_add_mul {α : Type*} [Fintype α] [Nonempty α] (d b : α → ℝ)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.log (∑ x, Real.exp (d x + r * b x)))
      ((∑ x, Real.exp (d x + s * b x) * b x) / ∑ x, Real.exp (d x + s * b x)) s := by
  have h (x : α) : HasDerivAt (fun r : ℝ => Real.exp (d x + r * b x))
      (Real.exp (d x + s * b x) * b x) s :=
    ((hasDerivAt_mul_const (b x)).const_add (d x)).exp
  refine (TauCeti.hasDerivAt_log_sum_of_logDeriv h
    (sum_pos (fun x _ => Real.exp_pos _) univ_nonempty).ne').congr_deriv ?_
  simp only [TauCeti.normalizeWeights_apply, sum_div, div_mul_eq_mul_div]

/-- **Derivative of a Gibbs average in a tilt parameter** (fluctuation--dissipation for finite
sums): the derivative of `⟨f⟩_s` for the weights `exp (d x + s b x)` is the covariance
`⟨f b⟩_s - ⟨f⟩_s ⟨b⟩_s`. -/
theorem hasDerivAt_sum_exp_add_mul_mul_div {α : Type*} [Fintype α] (d b f : α → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (∑ x, Real.exp (d x + r * b x) * f x) /
        ∑ x, Real.exp (d x + r * b x))
      ((∑ x, Real.exp (d x + s * b x) * (f x * b x)) / (∑ x, Real.exp (d x + s * b x)) -
        (∑ x, Real.exp (d x + s * b x) * f x) / (∑ x, Real.exp (d x + s * b x)) *
          ((∑ x, Real.exp (d x + s * b x) * b x) / ∑ x, Real.exp (d x + s * b x))) s := by
  rcases isEmpty_or_nonempty α with h | h
  · simpa using hasDerivAt_const s (0 : ℝ)
  have hZ := hasDerivAt_sum_exp_add_mul_mul d b (fun _ => 1) s
  simp only [mul_one, one_mul] at hZ
  have hpos : 0 < ∑ x, Real.exp (d x + s * b x) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) univ_nonempty
  refine ((hasDerivAt_sum_exp_add_mul_mul d b f s).div hZ hpos.ne').congr_deriv ?_
  field_simp

section Gradient

variable {α : Type*} [Fintype α] (h : α → ℝ)

/-- A partition function is positive. -/
theorem sum_exp_add_pos [Nonempty α] (y : α → ℝ) : 0 < ∑ a, Real.exp (y a + h a) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The gradient of the partition function `y ↦ ∑ₐ exp (y a + h a)`. -/
theorem hasFDerivAt_sum_exp_add (y : α → ℝ) :
    HasFDerivAt (fun y : α → ℝ => ∑ a, Real.exp (y a + h a))
      (∑ a, Real.exp (y a + h a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a) y :=
  HasFDerivAt.fun_sum fun a _ => ((hasFDerivAt_apply a y).add_const (h a)).exp

/-- The gradient of `w ↦ log ∑ₐ exp (wₐ + hₐ)` is the Gibbs weight vector. -/
theorem hasFDerivAt_log_sum_exp [Nonempty α] (u : α → ℝ) :
    HasFDerivAt (fun w : α → ℝ => Real.log (∑ a, Real.exp (w a + h a)))
      (∑ b, (Real.exp (u b + h b) / ∑ a, Real.exp (u a + h a)) •
        (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)) u := by
  convert (hasFDerivAt_sum_exp_add h u).log (sum_exp_add_pos h u).ne' using 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, div_eq_inv_mul]

/-- `y ↦ log ∑ₐ exp (y a + h a)` is `C^n` for every `n` (including analytic, `n = ω`). -/
theorem contDiff_log_sum_exp [Nonempty α] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : α → ℝ => Real.log (∑ a, Real.exp (y a + h a))) :=
  ContDiff.log (ContDiff.sum fun a _ =>
    ((contDiff_apply ℝ (fun _ : α => ℝ) a).add contDiff_const).exp)
    fun y => (sum_exp_add_pos h y).ne'

variable [DecidableEq α] [Nonempty α]

/-- **The partial derivatives of the free energy are the Gibbs weights:**
`∂_l log ∑ₐ exp (y a + h a) = exp (y l + h l) / ∑ₐ exp (y a + h a)`. -/
theorem fderiv_log_sum_exp_single (y : α → ℝ) (l : α) :
    fderiv ℝ (fun y : α → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y (Pi.single l 1) =
      Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a) := by
  rw [((hasFDerivAt_sum_exp_add h y).log (sum_exp_add_pos h y).ne').fderiv]
  simp [Pi.single_apply, div_eq_inv_mul]

/-- **The Hessian of the free energy is `diag w - w wᵀ`:** with the Gibbs weights
`w_l = exp (y l + h l) / ∑ₐ exp (y a + h a)`,
`∂_k ∂_l log ∑ₐ exp (y a + h a) = w_l (1[l = k] - w_k)`. -/
theorem fderiv_fderiv_log_sum_exp_single (y : α → ℝ) (l k : α) :
    fderiv ℝ (fun y : α → ℝ =>
      fderiv ℝ (fun y : α → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y (Pi.single l 1)) y
      (Pi.single k 1) =
    Real.exp (y l + h l) / (∑ a, Real.exp (y a + h a)) *
      ((if l = k then 1 else 0) - Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)) := by
  have hZ := (sum_exp_add_pos h y).ne'
  have hfun : (fun y : α → ℝ =>
      fderiv ℝ (fun y : α → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y (Pi.single l 1)) =
      fun y => Real.exp (y l + h l) * (∑ a, Real.exp (y a + h a))⁻¹ := by
    ext y
    rw [fderiv_log_sum_exp_single, div_eq_mul_inv]
  have hinv : HasFDerivAt (fun y : α → ℝ => (∑ a, Real.exp (y a + h a))⁻¹) _ y :=
    (hasDerivAt_inv hZ).comp_hasFDerivAt y (hasFDerivAt_sum_exp_add h y)
  have hexp : HasFDerivAt (fun y : α → ℝ => Real.exp (y l + h l))
      (Real.exp (y l + h l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) l) y :=
    ((hasFDerivAt_apply l y).add_const (h l)).exp
  rw [hfun, (hexp.fun_mul hinv).fderiv]
  simp [Pi.single_apply]
  split_ifs <;> field_simp <;> ring

end Gradient
