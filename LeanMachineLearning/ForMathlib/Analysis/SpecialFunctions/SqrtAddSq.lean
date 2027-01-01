/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Minkowski for second moments from a weighted Young bound

If `x ≤ (1 + θ) A + (1 + θ⁻¹) B` for every `θ > 0` (the output of integrating the pointwise
inequality `(a + b)² ≤ (1 + θ) a² + (1 + θ⁻¹) b²`), then `x ≤ (√A + √B)²`.  This is the
`L²`-triangle inequality `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂` in the form needed for iterated integrals, where
Mathlib's `eLpNorm_add_le` does not apply directly.

* `le_sq_sum_sqrt_of_forall_pos`: the optimisation over the weights `w` of a bound `∑ i, A i / w i`;
* `le_sq_sqrt_add_sqrt_of_forall_pos`: the optimisation over `θ`, the case of two terms;
* `le_sqrt_of_forall_pos_le_half_mul_add_inv`: the same for `x ≤ (θ A + θ⁻¹) / 2`, the
  Cauchy–Schwarz bound `E|f| ≤ (E f²)^{1/2}` of a probability measure;
* `le_add_mul_sqrt_add_sq_of_sub_mul_sqrt_le`: a bound for `y` from a bound for `y - a √y`;
* `sq_div_le_one_add_sub_sqrt`: the second-order term of `√(1 + 2 u)`, from the bound
  `√(1 + 2 u) ≤ 1 + u`.
-/

@[expose] public section

/-- **Optimising the weights of a sum.** If `x ≤ ∑ i, A i / w i` for all positive weights `w` with
sum `1`, where `A ≥ 0`, then `x ≤ (∑ i, √(A i))²`. The best weights are proportional to
`√(A i)`. -/
theorem le_sq_sum_sqrt_of_forall_pos {ι : Type*} [Fintype ι] [Nonempty ι] {x : ℝ} {A : ι → ℝ}
    (hA : ∀ i, 0 ≤ A i)
    (h : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 → x ≤ ∑ i, A i / w i) :
    x ≤ (∑ i, √(A i)) ^ 2 := by
  -- Move the square roots away from zero by `ε`, and let `ε` tend to zero.
  have hlim : Filter.Tendsto (fun ε : ℝ => (∑ i, (√(A i) + ε)) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∑ i, (√(A i) + 0)) ^ 2)) :=
    ((by fun_prop : Continuous fun ε : ℝ => (∑ i, (√(A i) + ε)) ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simp only [add_zero] at hlim
  refine ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
  have hc (i : ι) : 0 < √(A i) + ε := by positivity
  have hC : 0 < ∑ i, (√(A i) + ε) := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  refine (h (fun i => (√(A i) + ε) / ∑ i, (√(A i) + ε)) (fun i => div_pos (hc i) hC)
    (by rw [← Finset.sum_div, div_self hC.ne'])).trans ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_div_eq_mul_div, div_le_iff₀ (hc i), mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hC.le
  exact (Real.mul_self_sqrt (hA i)).symm.le.trans
    (mul_self_le_mul_self (Real.sqrt_nonneg _) (le_add_of_nonneg_right hε.le))

/-- **Optimising a weighted Young bound.** If `x ≤ (1 + θ) A + (1 + θ⁻¹) B` for all `θ > 0`, with
`A, B ≥ 0`, then `x ≤ (√A + √B)²`. -/
theorem le_sq_sqrt_add_sqrt_of_forall_pos {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ θ : ℝ, 0 < θ → x ≤ (1 + θ) * A + (1 + θ⁻¹) * B) : x ≤ (√A + √B) ^ 2 := by
  have h2 := le_sq_sum_sqrt_of_forall_pos (A := ![A, B]) (x := x)
    (by simp [Fin.forall_fin_two, hA, hB]) fun w hw hw1 => by
      have h0 := hw 0
      have h1 := hw 1
      rw [Fin.sum_univ_two] at hw1
      refine (h (w 1 / w 0) (div_pos h1 h0)).trans_eq ?_
      have e0 : 1 + w 1 / w 0 = (w 0)⁻¹ := by
        field_simp
        linarith
      have e1 : 1 + (w 1 / w 0)⁻¹ = (w 1)⁻¹ := by
        field_simp
        linarith
      rw [e0, e1, Fin.sum_univ_two]
      simp only [← div_eq_inv_mul]
      rfl
  simpa [Fin.sum_univ_two] using h2

/-- **Optimising a weighted AM-GM bound.** If `x ≤ (θ A + θ⁻¹) / 2` for all `θ > 0`, with
`A ≥ 0`, then `x ≤ √A`.  Integrating the pointwise bound `|f| ≤ (θ f² + θ⁻¹) / 2` against a
probability measure gives `E|f| ≤ (E f²)^{1/2}`, also for iterated integrals. -/
theorem le_sqrt_of_forall_pos_le_half_mul_add_inv {x A : ℝ} (hA : 0 ≤ A)
    (h : ∀ θ : ℝ, 0 < θ → x ≤ (θ * A + θ⁻¹) / 2) : x ≤ √A := by
  rcases hA.eq_or_lt with rfl | hA'
  · simp only [Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := h (1 / (2 * ε)) (by positivity)
    have e : (1 / (2 * ε))⁻¹ = 2 * ε := by rw [one_div, inv_inv]
    rw [e] at this
    linarith
  · have hs := Real.sqrt_pos.2 hA'
    have := h (√A)⁻¹ (inv_pos.2 hs)
    have e1 : (√A)⁻¹ * A = √A := by
      have : A = √A * √A := (Real.mul_self_sqrt hA'.le).symm
      field_simp
      nlinarith [this]
    rw [e1, inv_inv] at this
    linarith

/-- **Solving for `y`**: if `y - a √y ≤ x` with `0 ≤ a`, then `y ≤ x + a √x + a ^ 2`. Neither `x`
nor `y` needs to be nonnegative. -/
theorem le_add_mul_sqrt_add_sq_of_sub_mul_sqrt_le {a x y : ℝ} (ha : 0 ≤ a)
    (h : y - a * √y ≤ x) : y ≤ x + a * √x + a ^ 2 := by
  have hx : x ≤ √x ^ 2 := by
    rcases le_total 0 x with h0 | h0
    · exact (Real.sq_sqrt h0).ge
    · exact h0.trans (sq_nonneg _)
  have hr := Real.sqrt_nonneg x
  have h1 : √y ≤ √x + a := by
    by_contra! hlt
    have hy : √y ^ 2 = y := Real.sq_sqrt (Real.sqrt_pos.1 (by linarith)).le
    nlinarith [mul_lt_mul'' (show √x < √y - a by linarith) (show √x < √y by linarith) hr hr]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha]

/-- The function `1 + u - √(1 + 2 u)`, whose inverse is `t ↦ t + √(2 t)`, is at least
`u² / (2 (1 + u))` (Boucheron, Lugosi and Massart, *Concentration Inequalities*, Oxford University
Press (2013), Exercise 2.8). -/
theorem sq_div_le_one_add_sub_sqrt {u : ℝ} (hu : -(1 / 2) ≤ u) :
    u ^ 2 / (2 * (1 + u)) ≤ 1 + u - √(1 + 2 * u) := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 ≤ 1 + 2 * u := by linarith
  have h3 : √(1 + 2 * u) ≤ 1 + u := Real.sqrt_le_iff.2 ⟨h1.le, by linarith [sq_nonneg u]⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), Real.mul_self_sqrt h2]
