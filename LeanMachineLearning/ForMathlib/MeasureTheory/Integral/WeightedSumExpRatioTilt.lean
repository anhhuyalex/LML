/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RatioExpTilt

/-!
# A bounded tilt moves a ratio of weighted exponential sums little

For finite sums the ratio form of Talagrand's Exercise 6.3.5 reads as follows. Let `p ≥ 0` be
weights on a finite set `Λ`, `|w ε| ≤ 1`, and `E, W : Λ → κ → ℝ` with `|W| ≤ S`. Adding `W` to the
exponent moves the ratio `∑_a p a ∑_ε w ε exp (E a ε) / ∑_a p a ∑_ε exp (E a ε)` by at most
`2 S exp (2 S)` (`abs_div_sum_mul_sum_mul_exp_add_sub_le`). It is the integral statement
`MeasureTheory.abs_integral_mul_exp_div_sub_le_mul_exp` for the finite measure
`∑ p a • dirac a` (`integral_sum_smul_dirac`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Exercise 6.3.5.
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

/-- The integral against a finite weighted sum of Dirac masses is the weighted sum. -/
theorem integral_sum_smul_dirac {Λ : Type*} [Fintype Λ] [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] (p : Λ → ℝ) (hp : ∀ a, 0 ≤ p a) (f : Λ → ℝ) :
    ∫ x, f x ∂(∑ a, ENNReal.ofReal (p a) • Measure.dirac a) = ∑ a, p a * f a := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp a), smul_eq_mul]
  · intro a _
    exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

/-- **A bounded tilt moves a ratio of weighted exponential sums little.** For weights `p ≥ 0` with
positive total mass, `|w| ≤ 1` and `|W| ≤ S`,
`|∑ p ∑ w e^{E + W} / ∑ p ∑ e^{E + W} - ∑ p ∑ w e^E / ∑ p ∑ e^E| ≤ 2 S e^{2 S}`
(Exercise 6.3.5 with `Q = 1`). -/
theorem abs_div_sum_mul_sum_mul_exp_add_sub_le {Λ κ : Type*} [Fintype Λ] [Fintype κ]
    [Nonempty κ] (p : Λ → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : 0 < ∑ a, p a) {w : κ → ℝ}
    (hw : ∀ ε, |w ε| ≤ 1) (E W : Λ → κ → ℝ) {S : ℝ} (hW : ∀ a ε, |W a ε| ≤ S) :
    |(∑ a, p a * ∑ ε, w ε * Real.exp (E a ε + W a ε)) /
        (∑ a, p a * ∑ ε, Real.exp (E a ε + W a ε)) -
      (∑ a, p a * ∑ ε, w ε * Real.exp (E a ε)) / (∑ a, p a * ∑ ε, Real.exp (E a ε))| ≤
      2 * S * Real.exp (2 * S) := by
  let _ : MeasurableSpace Λ := ⊤
  let _ : MeasurableSpace κ := ⊤
  have : DiscreteMeasurableSpace Λ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have : DiscreteMeasurableSpace κ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set μ : Measure (Λ × κ) := ∑ x : Λ × κ, ENNReal.ofReal (p x.1) • Measure.dirac x with hμ
  have hint : ∀ f : Λ × κ → ℝ, ∫ x, f x ∂μ = ∑ a, p a * ∑ ε, f (a, ε) := fun f => by
    rw [hμ, integral_sum_smul_dirac (fun x : Λ × κ => p x.1) (fun x => hp _), Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
  have hmeas : ∀ f : Λ × κ → ℝ, AEStronglyMeasurable f μ := fun f =>
    (measurable_of_finite f).aestronglyMeasurable
  have : ∀ x : Λ × κ, IsFiniteMeasure (ENNReal.ofReal (p x.1) • Measure.dirac x) := fun x =>
    ⟨by simp⟩
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hB : 0 < ∫ x, Real.exp (E x.1 x.2) ∂μ := by
    rw [hint]
    obtain ⟨a, ha⟩ : ∃ a, 0 < p a := by
      by_contra h
      push Not at h
      exact hp1.ne' (Finset.sum_eq_zero fun a _ => le_antisymm (h a) (hp a))
    refine Finset.sum_pos' (fun b _ => mul_nonneg (hp b) (Finset.sum_nonneg fun ε _ =>
      (Real.exp_pos _).le)) ⟨a, Finset.mem_univ a, mul_pos ha (Finset.sum_pos (fun ε _ =>
      Real.exp_pos _) Finset.univ_nonempty)⟩
  have key := abs_integral_mul_exp_div_sub_le_mul_exp (μ := μ) (Q := 1) (S := S)
    (U := fun x : Λ × κ => w x.2 * Real.exp (E x.1 x.2))
    (V := fun x : Λ × κ => Real.exp (E x.1 x.2)) (W := fun x => W x.1 x.2)
    (hmeas _) Integrable.of_finite (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun x => (Real.exp_pos _).le)
    (ae_of_all _ fun x => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hw _))
    (ae_of_all _ fun x => hW _ _) hB
  simp only [hint, ← Real.exp_add, mul_one] at key
  simpa only [mul_comm, mul_left_comm, mul_assoc, ← Real.exp_add] using key

end MeasureTheory
