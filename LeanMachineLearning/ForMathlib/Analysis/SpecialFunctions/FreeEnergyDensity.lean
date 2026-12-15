/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv

/-!
# Free energy, energy and entropy densities

Krzakala--Zdeborová, Appendix 1.A, (1.25)--(1.28). For a finite state space `α`, an energy
`H : α → ℝ` and a size `n`, put `Z(β) = ∑ₓ exp (-β H x)`,
`f(β) = -log Z(β) / (β n)` (the free energy density, (1.26)) and
`e(β) = (∑ₓ H x exp (-β H x) / Z(β)) / n` (the mean energy density).
Then `e = ∂_β (β f)`, and with `s(β) = β² f'(β)` (the entropy density, (1.27)) one has
`f = e - s / β` (1.28). The entropy density is the Gibbs entropy per site:
`s = (log Z + β ⟨H⟩) / n`.

* `hasDerivAt_free_energy_density`: `f' = (e - f) / β`, the differential form of (1.28).
* `free_energy_density_eq_energy_sub_entropy_div`: (1.28).
* `hasDerivAt_neg_log_partition_div`: (1.27), `e = ∂_β (β f)`.

The size `n` is any real number; no hypothesis `n ≠ 0` is needed (for `n = 0` all three
densities vanish in Lean).
-/

@[expose] public section

open Finset

namespace FreeEnergyDensity

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The derivative of `log Z(β)`, for `Z(β) = ∑ₓ exp (-β H x)`, is minus the mean energy. -/
private lemma hasDerivAt_log_partition (H : α → ℝ) (β : ℝ) :
    HasDerivAt (fun b : ℝ => Real.log (∑ x, Real.exp (-(b * H x))))
      (-((∑ x, Real.exp (-(β * H x)) * H x) / ∑ x, Real.exp (-(β * H x)))) β := by
  have h := hasDerivAt_log_sum_exp_add_mul (fun _ : α => (0 : ℝ)) (fun x => -H x) β
  have e1 : (fun b : ℝ => Real.log (∑ x, Real.exp (0 + b * -H x))) =
      fun b => Real.log (∑ x, Real.exp (-(b * H x))) := by
    funext b
    simp only [zero_add, mul_neg]
  have e2 : (∑ x, Real.exp (0 + β * -H x) * -H x) / ∑ x, Real.exp (0 + β * -H x) =
      -((∑ x, Real.exp (-(β * H x)) * H x) / ∑ x, Real.exp (-(β * H x))) := by
    simp only [zero_add, mul_neg, mul_neg, Finset.sum_neg_distrib, neg_div]
  rw [e1, e2] at h
  exact h

/-- **Differential form of (1.28)** (Krzakala--Zdeborová, Appendix 1.A): the free energy density
`f(b) = -log Z(b) / (b n)` has derivative `(e - f) / β` at `β ≠ 0`, where `e` is the mean energy
density. -/
theorem hasDerivAt_free_energy_density (H : α → ℝ) (n : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / (b * n))
      (((∑ x, Real.exp (-(β * H x)) * H x) / (∑ x, Real.exp (-(β * H x))) / n -
          -Real.log (∑ x, Real.exp (-(β * H x))) / (β * n)) / β) β := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hasDerivAt_const β (0 : ℝ)
  have hZ : 0 < ∑ x, Real.exp (-(β * H x)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hL := hasDerivAt_log_partition H β
  have hd : HasDerivAt (fun b : ℝ => b * n) n β := by simpa using (hasDerivAt_id β).mul_const n
  convert hL.neg.div hd (mul_ne_zero hβ hn) using 1
  simp only [Pi.neg_apply]
  field_simp

/-- **(1.28)** (Krzakala--Zdeborová, Appendix 1.A): `f = e - s / β` with the entropy density
`s = β² f'`. -/
theorem free_energy_density_eq_energy_sub_entropy_div (H : α → ℝ) (n : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    -Real.log (∑ x, Real.exp (-(β * H x))) / (β * n) =
      (∑ x, Real.exp (-(β * H x)) * H x) / (∑ x, Real.exp (-(β * H x))) / n -
        β ^ 2 * deriv (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / (b * n)) β / β := by
  rw [(hasDerivAt_free_energy_density H n hβ).deriv]
  field_simp
  ring

/-- **The entropy density is the Gibbs entropy per site** (Krzakala--Zdeborová, Appendix 1.A,
(1.27)): `s = β² f' = (log Z + β ⟨H⟩) / n`. -/
theorem sq_mul_deriv_free_energy_density (H : α → ℝ) (n : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    β ^ 2 * deriv (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / (b * n)) β =
      (Real.log (∑ x, Real.exp (-(β * H x))) +
          β * ((∑ x, Real.exp (-(β * H x)) * H x) / ∑ x, Real.exp (-(β * H x)))) / n := by
  rw [(hasDerivAt_free_energy_density H n hβ).deriv]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp
    ring

/-- **(1.27)**: the mean energy density is `e = ∂_β (β f)`, where `β f = -log Z / n`. -/
theorem hasDerivAt_neg_log_partition_div (H : α → ℝ) (n : ℝ) (β : ℝ) :
    HasDerivAt (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / n)
      ((∑ x, Real.exp (-(β * H x)) * H x) / (∑ x, Real.exp (-(β * H x))) / n) β := by
  have h := ((hasDerivAt_log_partition H β).neg).div_const n
  convert h using 1
  simp [neg_neg]

end FreeEnergyDensity
