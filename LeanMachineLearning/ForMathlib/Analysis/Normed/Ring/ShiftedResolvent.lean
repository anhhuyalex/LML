/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Expansions of a sandwiched resolvent at large and at zero shift

For `a`, `g` in a normed algebra with summable geometric series, we expand
`Γ⁻¹ g Γ⁻¹ - Γ⁻¹`, `Γ = a + t`, in the two limits of the shift. These are the high and low
temperature limits of the leading finite width correction of a Bayesian neural network:
J. Zavatone-Veth, thesis (2024), (8.6), (8.7) and (8.9), where `a` is the limiting kernel,
`g` the output Gram matrix and `t` is proportional to the temperature.

## Main results

* `NormedRing.isBigO_highTemperature`: the expansion (8.6), in the inverse temperature `b`.
* `NormedRing.isBigO_lowTemperature`: the limit (8.7) at invertible `a`.
* `NormedRing.isBigO_mul_lowTemperature_mul`: the limit (8.9).
-/

public section

open Asymptotics Filter Ring
open scoped Topology

namespace NormedRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]

/-- **The high temperature expansion**, Zavatone-Veth (8.6): with `Γ = a + b⁻¹` one has
`Γ⁻¹ = b (1 + b a)⁻¹`, and `Γ⁻¹ g Γ⁻¹ - Γ⁻¹ = -b + b² (g + a) + O(b³)`. -/
theorem isBigO_highTemperature (a g : 𝔸) :
    (fun b : ℝ => b ^ 2 • (inverse (1 + b • a) * g * inverse (1 + b • a))
        - b • inverse (1 + b • a) - (-(b • 1) + b ^ 2 • (g + a))) =O[𝓝 0] fun b => b ^ 3 := by
  have hsmul : (fun b : ℝ => b • a) =O[𝓝 0] fun b => b :=
    IsBigO.of_bound ‖a‖ (.of_forall fun b => by rw [norm_smul, mul_comm])
  have ht : Tendsto (fun b : ℝ => b • a) (𝓝 0) (𝓝 0) := hsmul.trans_tendsto tendsto_id
  set P := fun b : ℝ => inverse (1 + b • a) with hP
  have h1 : (fun b => P b - 1) =O[𝓝 0] fun b => b := by
    have h := (inverse_add_norm_diff_first_order (1 : 𝔸ˣ)).comp_tendsto ht
    simp only [Units.val_one, inv_one] at h
    exact h.trans hsmul.norm_left
  have h2 : (fun b => P b - 1 + b • a) =O[𝓝 0] fun b => b ^ 2 := by
    have h := (inverse_add_norm_diff_second_order (1 : 𝔸ˣ)).comp_tendsto ht
    simp only [Units.val_one, inv_one, one_mul, mul_one, Function.comp_def] at h
    refine (h.congr_left fun b => by simp [hP]).trans ?_
    exact hsmul.norm_left.pow 2
  have hb : (fun b : ℝ => b) =O[𝓝 0] fun _ => (1 : ℝ) := tendsto_id.isBigO_one ℝ
  have hPb : P =O[𝓝 0] fun _ => (1 : ℝ) := by
    refine ((h1.trans hb).add (isBigO_const_const (1 : 𝔸) one_ne_zero _)).congr_left fun b => ?_
    simp
  have h3 : (fun b => P b * g * P b - g) =O[𝓝 0] fun b => b := by
    have hl : (fun b => (P b - 1) * g * P b) =O[𝓝 0] fun b => b := by
      have h := (h1.norm_left.mul (isBigO_const_const ‖g‖ (one_ne_zero' ℝ) _)).mul hPb.norm_left
      refine (IsBigO.of_norm_le fun b => ?_).trans (h.congr_right fun b => by simp)
      exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    have hr : (fun b => g * (P b - 1)) =O[𝓝 0] fun b => b := h1.const_mul_left g
    exact (hl.add hr).congr_left fun b => by noncomm_ring
  have h4 : (fun b : ℝ => b ^ 2 • (P b * g * P b - g)) =O[𝓝 0] fun b => b ^ 3 :=
    ((isBigO_refl (fun b : ℝ => b ^ 2) (𝓝 0)).smul h3).congr_right fun b => by
      rw [smul_eq_mul]; ring
  have h5 : (fun b : ℝ => b • (P b - 1 + b • a)) =O[𝓝 0] fun b => b ^ 3 :=
    ((isBigO_refl (fun b : ℝ => b) (𝓝 0)).smul h2).congr_right fun b => by
      rw [smul_eq_mul]; ring
  refine (h4.sub h5).congr_left fun b => ?_
  simp only [hP, smul_sub, smul_add, smul_smul, ← pow_two]
  abel

/-- **The low temperature limit**, Zavatone-Veth (8.7): for invertible `a`,
`Γ⁻¹ g Γ⁻¹ - Γ⁻¹ = a⁻¹ g a⁻¹ - a⁻¹ + O(t)`, `Γ = a + t`. -/
theorem isBigO_lowTemperature (a : 𝔸ˣ) (g : 𝔸) :
    (fun t : ℝ => inverse ((a : 𝔸) + t • (1 : 𝔸)) * g * inverse ((a : 𝔸) + t • (1 : 𝔸)) - inverse ((a : 𝔸) + t • (1 : 𝔸))
      - (((a⁻¹ : 𝔸ˣ) : 𝔸) * g * ((a⁻¹ : 𝔸ˣ) : 𝔸) - ((a⁻¹ : 𝔸ˣ) : 𝔸))) =O[𝓝 0] fun t => t := by
  have hsmul : (fun t : ℝ => t • (1 : 𝔸)) =O[𝓝 0] fun t => t :=
    IsBigO.of_bound ‖(1 : 𝔸)‖ (.of_forall fun t => by rw [norm_smul, mul_comm])
  set P := fun t : ℝ => inverse ((a : 𝔸) + t • (1 : 𝔸)) with hP
  have h1 : (fun t => P t - ((a⁻¹ : 𝔸ˣ) : 𝔸)) =O[𝓝 0] fun t => t := by
    have h := (inverse_add_norm_diff_first_order a).comp_tendsto
      (hsmul.trans_tendsto tendsto_id)
    simp only [Function.comp_def] at h
    exact h.trans hsmul.norm_left
  have hPb : P =O[𝓝 0] fun _ => (1 : ℝ) := by
    refine ((h1.trans (tendsto_id.isBigO_one ℝ)).add
      (isBigO_const_const ((a⁻¹ : 𝔸ˣ) : 𝔸) one_ne_zero _)).congr_left fun t => ?_
    simp
  have hl : (fun t => (P t - ↑a⁻¹) * g * P t) =O[𝓝 0] fun t => t := by
    have h := (h1.norm_left.mul (isBigO_const_const ‖g‖ (one_ne_zero' ℝ) _)).mul hPb.norm_left
    refine (IsBigO.of_norm_le fun t => ?_).trans (h.congr_right fun t => by simp)
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  refine ((hl.add (h1.const_mul_left (((a⁻¹ : 𝔸ˣ) : 𝔸) * g))).sub h1).congr_left fun t => ?_
  simp only [hP]
  noncomm_ring

/-- **The low temperature kernel**, Zavatone-Veth (8.9): `a (Γ⁻¹ g Γ⁻¹ - Γ⁻¹) a = g - a + O(t)`
for invertible `a`, so that the average kernel interpolates between `a` and `g`. -/
theorem isBigO_mul_lowTemperature_mul (a : 𝔸ˣ) (g : 𝔸) :
      (fun t : ℝ => (a : 𝔸) * (inverse ((a : 𝔸) + t • (1 : 𝔸)) * g * inverse ((a : 𝔸) + t • (1 : 𝔸))
      - inverse ((a : 𝔸) + t • (1 : 𝔸))) * (a : 𝔸) - (g - (a : 𝔸))) =O[𝓝 0] fun t => t := by
  have h : ∀ x : 𝔸, (a : 𝔸) * x * a - (g - a) =
      a * (x - (((a⁻¹ : 𝔸ˣ) : 𝔸) * g * ((a⁻¹ : 𝔸ˣ) : 𝔸) - ((a⁻¹ : 𝔸ˣ) : 𝔸))) * a := by
      intro x
      simp only [mul_sub, sub_mul, ← mul_assoc, Units.mul_inv, one_mul]
      simp only [mul_assoc, Units.inv_mul, mul_one]
  simp only [h]
  refine (((isBigO_lowTemperature a g).const_mul_left (a : 𝔸)).norm_left.mul
      (isBigO_const_const ‖(a : 𝔸)‖ (one_ne_zero' ℝ) _) |>.congr_right fun t => mul_one t)
      |> (IsBigO.of_norm_le fun t => norm_mul_le _ _).trans

end NormedRing
