/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The function `q / (2 (ρ - q)) + log (ρ - q) / 2 - κ ρ + h² (ρ - q) / 2`

This function of `0 ≤ q < ρ` is the Gaussian part of the replica-symmetric functional of models with
real spins, a confinement `κ` and a Gaussian field of variance `h²`. With `v = ρ - q` it is, up to a
constant and the term `κ ρ`, the free energy `log (π / κ') / 2 + s / (4 κ') + κ' ρ` of independent
Gaussian spins at `κ' = 1 / (2 v)`, minus `(s - h²) v / 2`, for every field variance `s`.

## Main results

* `exists_forall_log_add_div_add_mul_le`: the minimum of the free energy over the confinement `κ'`.
* `exists_forall_log_variance_minimax`: the value of `sup_ρ inf_q` of the function.
* `SpinGlasses.exists_forall_mem_Icc_of_neg_le`: radii `ρ` at which the function is bounded below
  for all `q` lie in a compact subset of `(0, ∞)`.
-/

public section

open Set

/-- **The minimum over the confinement.** For `s ≥ 0` and `ρ > 0` the function
`κ ↦ log (π / κ) / 2 + s / (4 κ) + κ ρ` on `(0, ∞)` has its minimum at `κ = 1 / (2 v)`, where
`v ∈ (0, ρ]` is the solution of `ρ - v = s v²`. -/
theorem exists_forall_log_add_div_add_mul_le {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) :
    ∃ v, 0 < v ∧ v ≤ ρ ∧ ρ - v = s * v ^ 2 ∧ ∀ κ, 0 < κ →
      Real.log (2 * Real.pi * v) / 2 + s * v / 2 + ρ / (2 * v) ≤
        Real.log (Real.pi / κ) / 2 + s / (4 * κ) + κ * ρ := by
  obtain ⟨v, ⟨hv0, hvρ⟩, hv⟩ : ∃ v ∈ Icc 0 ρ, s * v ^ 2 + v = ρ := by
    refine intermediate_value_Icc hρ.le (f := fun v => s * v ^ 2 + v) (by fun_prop)
      ⟨by simpa using hρ.le, ?_⟩
    have : 0 ≤ s * ρ ^ 2 := by positivity
    simpa using this
  have hvp : 0 < v := hv0.lt_of_ne' fun h => hρ.ne (by simpa [h] using hv)
  refine ⟨v, hvp, hvρ, by linarith only [hv], fun κ hκ => ?_⟩
  have hx : 0 < 2 * κ * v := by positivity
  have h1 : Real.log (Real.pi / κ) = Real.log (2 * Real.pi * v) - Real.log (2 * κ * v) := by
    rw [← Real.log_div (by positivity) hx.ne']
    congr 1
    field_simp
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 : s / (4 * κ) + κ * ρ = s * v / 2 + ρ / (2 * v) + (2 * κ * v - 1) / 2 +
      s * v * (2 * κ * v - 1) ^ 2 / (2 * (2 * κ * v)) := by
    rw [← hv]
    field_simp
    ring
  have h4 : 0 ≤ s * v * (2 * κ * v - 1) ^ 2 / (2 * (2 * κ * v)) := by positivity
  linarith only [h1, h2, h3, h4]

/-- **The minimax value.** Let `κ > 0`. The supremum over `ρ > 0` of the infimum over `q ∈ [0, ρ)`
of `q / (2 (ρ - q)) + log (ρ - q) / 2 - κ ρ + h² (ρ - q) / 2` is
`h² / (4 κ) - log (2 κ) / 2 - 1 / 2`. The supremum is attained at `ρ = 1 / (2 κ) + h² / (4 κ²)`. -/
theorem exists_forall_log_variance_minimax {κ : ℝ} (hκ : 0 < κ) (h : ℝ) :
    (∀ ρ, 0 < ρ → ∃ q, 0 ≤ q ∧ q < ρ ∧
      q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2 ≤
        h ^ 2 / (4 * κ) - Real.log (2 * κ) / 2 - 1 / 2) ∧
    ∀ q, q < 1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2) →
      h ^ 2 / (4 * κ) - Real.log (2 * κ) / 2 - 1 / 2 ≤
        q / (2 * (1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2) - q)) +
          Real.log (1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2) - q) / 2 -
            κ * (1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2)) +
              h ^ 2 * (1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2) - q) / 2 := by
  constructor
  · intro ρ hρ
    obtain ⟨v, hv, -, hvρ, -⟩ := exists_forall_log_add_div_add_mul_le (sq_nonneg h) hρ
    refine ⟨h ^ 2 * v ^ 2, by positivity, by linarith only [hv, hvρ], ?_⟩
    have e1 : ρ - h ^ 2 * v ^ 2 = v := by linarith only [hvρ]
    have e2 : ρ = v + h ^ 2 * v ^ 2 := by linarith only [hvρ]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * κ * v)
    rw [Real.log_mul (by positivity) hv.ne'] at h1
    have h2 : h ^ 2 / (4 * κ) + κ * (h ^ 2 * v ^ 2) - h ^ 2 * v =
        h ^ 2 * (2 * κ * v - 1) ^ 2 / (4 * κ) := by
      field_simp
      ring
    have h3 : 0 ≤ h ^ 2 * (2 * κ * v - 1) ^ 2 / (4 * κ) := by positivity
    have h4 : h ^ 2 * v ^ 2 / (2 * v) = h ^ 2 * v / 2 := by field_simp
    rw [e1, h4, e2]
    linarith only [h1, h2, h3]
  · intro q hq
    set ρ := 1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2) with hρ
    have hv : 0 < ρ - q := sub_pos.2 hq
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 (by positivity : 0 < 2 * κ * (ρ - q)))
    rw [Real.log_inv, Real.log_mul (by positivity) hv.ne'] at h1
    have h2 : q / (2 * (ρ - q)) = ρ / (2 * (ρ - q)) - 1 / 2 := by
      field_simp
      ring
    have h3 : ρ / (2 * (ρ - q)) + h ^ 2 * (ρ - q) / 2 - κ * ρ - h ^ 2 / (4 * κ) =
        (2 * κ * (ρ - q))⁻¹ / 2 - 1 / 2 +
          h ^ 2 * (2 * κ * (ρ - q) - 1) ^ 2 / (8 * κ ^ 2 * (ρ - q)) := by
      rw [show κ * ρ = 1 / 2 + h ^ 2 / (4 * κ) by rw [hρ]; field_simp]
      generalize hw : ρ - q = w at hv ⊢
      rw [hρ]
      field_simp
      ring
    have h4 : 0 ≤ h ^ 2 * (2 * κ * (ρ - q) - 1) ^ 2 / (8 * κ ^ 2 * (ρ - q)) := by positivity
    linarith only [h1, h2, h3, h4]

namespace SpinGlasses

/-- **Radii at which the functional without the constraints is bounded below for all overlaps** lie
in a compact subset of `(0, ∞)`. -/
theorem exists_forall_mem_Icc_of_neg_le {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (h₀ C : ℝ) :
    ∃ c₁ Q₁ : ℝ, 0 < c₁ ∧ c₁ ≤ Q₁ ∧ ∀ κ h ρ : ℝ, κ₀ ≤ κ → |h| ≤ h₀ → 0 < ρ →
      (∀ q, 0 ≤ q → q < ρ →
        -C ≤ q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2) →
      ρ ∈ Icc c₁ Q₁ := by
  set θ : ℝ := min (1 / 2) (κ₀ / (1 + h₀ ^ 2)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθκ : h₀ ^ 2 * θ ≤ κ₀ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 2) (κ₀ / (1 + h₀ ^ 2)))
    rw [← hθ] at h1
    linarith only [h1, hθ0]
  set Q₁ : ℝ := max 1 (4 / κ₀ * (C + 1 / (2 * θ) + Real.log (2 / κ₀) / 2)) with hQ₁
  have hQ0 : 0 < Q₁ := one_pos.trans_le (le_max_left _ _)
  refine ⟨min (Real.exp (-2 * C - h₀ ^ 2 * Q₁)) Q₁, Q₁, by positivity, min_le_right _ _,
    fun κ h ρ hκ hh hρ H => ?_⟩
  have hsq : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (by linarith only [neg_abs_le h, hh])
    ((le_abs_self h).trans hh)
  have hκρ : κ₀ * ρ ≤ κ * ρ := mul_le_mul_of_nonneg_right hκ hρ.le
  have hup : ρ ≤ Q₁ := by
    have h1 := H ((1 - θ) * ρ) (mul_nonneg (by linarith only [hθ1]) hρ.le)
      (mul_lt_of_lt_one_left hρ (by linarith only [hθ0]))
    rw [show ρ - (1 - θ) * ρ = θ * ρ by ring, Real.log_mul hθ0.ne' hρ.ne'] at h1
    have h2 : (1 - θ) * ρ / (2 * (θ * ρ)) ≤ 1 / (2 * θ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (mul_nonneg hθ0.le hθ0.le) hρ.le]
    have h3 : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le (by linarith only [hθ1])
    have h4 : h ^ 2 * (θ * ρ) ≤ κ₀ * ρ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsq hθ0.le).trans hθκ) hρ.le
    have h5 := Real.log_le_sub_one_of_pos (by positivity : 0 < κ₀ / 2 * ρ)
    rw [Real.log_mul (by positivity) hρ.ne', ← inv_div, Real.log_inv] at h5
    refine le_trans ?_ (le_max_right _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ₀]
    rw [inv_div] at h5
    linarith only [h1, h2, h3, h4, h5, hκρ]
  refine ⟨(min_le_left _ _).trans ?_, hup⟩
  have h1 := H 0 le_rfl hρ
  rw [sub_zero, zero_div] at h1
  rw [← Real.le_log_iff_exp_le hρ]
  have h2 := mul_le_mul hsq hup hρ.le (sq_nonneg h₀)
  have h3 : 0 ≤ κ₀ * ρ := by positivity
  linarith only [h1, h2, h3, hκρ]

end SpinGlasses
