/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-!
# Log-sum-exp and the maximum

For `f : α → ℝ` on a finite nonempty type and `β > 0`,
`max f ≤ β⁻¹ log ∑ₐ exp (β f a) ≤ β⁻¹ log |α| + max f`: the log-partition function at inverse
temperature `β` approximates the maximum (the ground-state energy) up to `β⁻¹ log |α|`. The second
part integrates this sandwich for a random function with integrable coordinates.

## Main declarations

* `max_le_inv_mul_log_sum_exp`, `inv_mul_log_sum_exp_le`, `abs_inv_mul_log_sum_exp_sub_max_le`.
* `MeasureTheory.integrable_max`, `MeasureTheory.integrable_log_sum_exp`,
  `MeasureTheory.integral_max_le_inv_mul_integral_log_sum_exp`,
  `MeasureTheory.inv_mul_integral_log_sum_exp_le`,
  `MeasureTheory.abs_inv_mul_integral_log_sum_exp_sub_integral_max_le`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Eq. (1.7).
-/

@[expose] public section

open MeasureTheory Finset

section Deterministic

variable {α : Type*} [Fintype α] [Nonempty α] {β : ℝ}

/-- **Log-sum-exp, lower bound:** `max_a f a ≤ β⁻¹ log ∑ₐ exp (β f a)` for `β > 0`. -/
theorem max_le_inv_mul_log_sum_exp (hβ : 0 < β) (f : α → ℝ) :
    f.max ≤ β⁻¹ * Real.log (∑ a, Real.exp (β * f a)) := by
  obtain ⟨a, ha⟩ := exists_argmax f
  rw [le_inv_mul_iff₀ hβ, ← ha, mul_comm, ← Real.log_exp (f a * β)]
  exact Real.log_le_log (Real.exp_pos _)
    (Finset.single_le_sum (f := fun a => Real.exp (β * f a)) (fun _ _ => (Real.exp_pos _).le)
      (mem_univ a) |>.trans_eq' (by rw [mul_comm]))

/-- **Log-sum-exp, upper bound:** `β⁻¹ log ∑ₐ exp (β f a) ≤ β⁻¹ log |α| + max_a f a` for `β > 0`. -/
theorem inv_mul_log_sum_exp_le (hβ : 0 < β) (f : α → ℝ) :
    β⁻¹ * Real.log (∑ a, Real.exp (β * f a)) ≤ β⁻¹ * Real.log (Fintype.card α) + f.max := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ a, Real.exp (β * f a) ≤ Fintype.card α * Real.exp (β * f.max) := by
    calc ∑ a, Real.exp (β * f a) ≤ ∑ _a : α, Real.exp (β * f.max) :=
          Finset.sum_le_sum fun a _ =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (f.le_max a) hβ.le)
      _ = Fintype.card α * Real.exp (β * f.max) := by simp
  have hpos : 0 < ∑ a, Real.exp (β * f a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  calc β⁻¹ * Real.log (∑ a, Real.exp (β * f a))
      ≤ β⁻¹ * Real.log (Fintype.card α * Real.exp (β * f.max)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos hsum) (inv_nonneg.2 hβ.le)
    _ = β⁻¹ * Real.log (Fintype.card α) + f.max := by
        rw [Real.log_mul hcard (Real.exp_pos _).ne', Real.log_exp, mul_add,
          inv_mul_cancel_left₀ hβ.ne']

/-- The smooth approximation error: `|β⁻¹ log ∑ₐ exp (β f a) - max_a f a| ≤ β⁻¹ log |α|`. -/
theorem abs_inv_mul_log_sum_exp_sub_max_le (hβ : 0 < β) (f : α → ℝ) :
    |β⁻¹ * Real.log (∑ a, Real.exp (β * f a)) - f.max| ≤ β⁻¹ * Real.log (Fintype.card α) := by
  have hlog : 0 ≤ β⁻¹ * Real.log (Fintype.card α) :=
    mul_nonneg (inv_nonneg.2 hβ.le) (Real.log_natCast_nonneg _)
  exact abs_le.2 ⟨by linarith [max_le_inv_mul_log_sum_exp hβ f],
    by linarith [inv_mul_log_sum_exp_le hβ f]⟩

end Deterministic

namespace MeasureTheory

section Random

variable {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H : Ω → α → ℝ} {β : ℝ}

/-- The maximum of a random energy landscape with integrable coordinates is integrable, since
`|max_a H a| ≤ ∑ₐ |H a|`. No separate measurability hypothesis is needed. -/
theorem integrable_max (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    Integrable (fun ω => (H ω).max) μ := by
  have hm : AEStronglyMeasurable (fun ω => (H ω).max) μ :=
    (measurable_max.comp_aemeasurable
      (AEMeasurable.of_eval fun a => (hint a).aemeasurable)).aestronglyMeasurable
  refine Integrable.mono' (g := fun ω => ∑ b, |H ω b|)
    (integrable_finsetSum univ fun a _ => (hint a).abs) hm
    (ae_of_all _ fun ω => ?_)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hle : ∀ a, |H ω a| ≤ ∑ b, |H ω b| := fun a =>
    Finset.single_le_sum (f := fun b => |H ω b|) (fun _ _ => abs_nonneg _) (mem_univ a)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (H ω a₀), (H ω).le_max a₀, hle a₀],
    Finset.sup'_le _ _ fun a _ => (le_abs_self _).trans (hle a)⟩

/-- The log-partition function of a random energy landscape with integrable coordinates is
integrable for `β > 0`, using the integrable envelope `∑ a, β * |H ω a|`. -/
theorem integrable_log_sum_exp [IsFiniteMeasure μ] (hβ : 0 < β)
    (hmeas : ∀ a, Measurable fun ω => H ω a) (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    Integrable (fun ω => Real.log (∑ a, Real.exp (β * H ω a))) μ := by
  exact integrable_log_sum_exp_of_abs_le (E := fun ω a => β * H ω a)
    (fun a => (hmeas a).const_mul β)
    (integrable_finsetSum _ fun a _ => (hint a).abs.const_mul β)
    (ae_of_all _ fun ω a => by
      rw [abs_mul, abs_of_pos hβ]
      exact Finset.single_le_sum (f := fun a => β * |H ω a|)
        (fun a _ => mul_nonneg hβ.le (abs_nonneg _)) (Finset.mem_univ a))

variable [IsProbabilityMeasure μ]

/-- **Smooth approximation, lower bound, in expectation:**
`𝔼 max_a H a ≤ β⁻¹ 𝔼 log ∑ₐ exp (β H a)` for `β > 0`. -/
theorem integral_max_le_inv_mul_integral_log_sum_exp (hβ : 0 < β)
    (hmeas : ∀ a, Measurable fun ω => H ω a) (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    ∫ ω, (H ω).max ∂μ ≤ β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_max hint)
    ((integrable_log_sum_exp hβ hmeas hint).const_mul _)
    fun ω => max_le_inv_mul_log_sum_exp hβ (H ω)

/-- **Smooth approximation, upper bound, in expectation:**
`β⁻¹ 𝔼 log ∑ₐ exp (β H a) ≤ β⁻¹ log |α| + 𝔼 max_a H a` for `β > 0`. -/
theorem inv_mul_integral_log_sum_exp_le (hβ : 0 < β)
    (hmeas : ∀ a, Measurable fun ω => H ω a) (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ ≤
      β⁻¹ * Real.log (Fintype.card α) + ∫ ω, (H ω).max ∂μ := by
  rw [← integral_const_mul]
  calc _ ≤ ∫ ω, (β⁻¹ * Real.log (Fintype.card α) + (H ω).max) ∂μ :=
        integral_mono ((integrable_log_sum_exp hβ hmeas hint).const_mul _)
          ((integrable_const _).add (integrable_max hint))
          fun ω => inv_mul_log_sum_exp_le hβ (H ω)
    _ = _ := by rw [integral_add (integrable_const _) (integrable_max hint)]; simp

/-- **Smooth approximation error in expectation:**
`|β⁻¹ 𝔼 log ∑ₐ exp (β H a) - 𝔼 max_a H a| ≤ β⁻¹ log |α|`. -/
theorem abs_inv_mul_integral_log_sum_exp_sub_integral_max_le (hβ : 0 < β)
    (hmeas : ∀ a, Measurable fun ω => H ω a) (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    |β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ - ∫ ω, (H ω).max ∂μ| ≤
      β⁻¹ * Real.log (Fintype.card α) := by
  have hlog : 0 ≤ β⁻¹ * Real.log (Fintype.card α) :=
    mul_nonneg (inv_nonneg.2 hβ.le) (Real.log_natCast_nonneg _)
  exact abs_le.2 ⟨by linarith [integral_max_le_inv_mul_integral_log_sum_exp hβ hmeas hint],
    by linarith [inv_mul_integral_log_sum_exp_le hβ hmeas hint]⟩

end Random

end MeasureTheory
