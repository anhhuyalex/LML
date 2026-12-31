/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.ThermodynamicLimit
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.FreeEntropyLimit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.ReplicaSymmetric

/-!
# The energy and the ground state of the random field Ising model

Krzakala--Zdeborová, Section 2.2.3, (2.2) and (2.3), for the system of `N` spins. The fields are
independent with a law `μ` that has a finite first moment, and `V β = sup_m Φ_RS (β, m)` is the
limit of the free entropy.

* `SpinGlasses.tendsto_inv_mul_integral_rfim_energy`: if `V` is differentiable at `β > 0` and `m` is
  a maximizer of `Φ_RS (β, ·)`, then the mean energy per spin converges to
  `m² / 2 - 𝔼 [(h + m) tanh (β (h + m))]` (stated for the energy with the opposite sign).
* `SpinGlasses.tendsto_rfim_ground_state_energy`: the mean of the maximum of `-H_N / N` converges to
  `sup_m (𝔼 |h + m| - m² / 2)`. The proof does not use the maximizer `m* (β)`. Its limit as `β → ∞`
  is in `ZeroTemperatureMagnetization.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The energy `-H_N` of the random field Ising model is integrable in the fields. -/
theorem integrable_rfim_energy (hμ : Integrable id μ) (N : ℕ) (σ : Fin N → ℤˣ) :
    Integrable (fun h : Fin N → ℝ =>
      1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
      (Measure.pi fun _ : Fin N => μ) :=
  (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ =>
    ((measurePreserving_eval (fun _ : Fin N => μ) i).integrable_comp_of_integrable hμ).const_mul _)

/-- The partition function in terms of the energy `-H_N`. -/
theorem sum_exp_mul_rfim_energy (β : ℝ) {N : ℕ} (h : Fin N → ℝ) :
    ∑ σ : Fin N → ℤˣ, Real.exp (β * (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      ∑ i, ((σ i : ℤ) : ℝ) * h i)) = rfimPartition β h :=
  Finset.sum_congr rfl fun σ _ => congrArg Real.exp (by
    rw [mul_add, Finset.mul_sum, ← mul_assoc]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm)

/-- **The energy of the random field Ising model** (Krzakala--Zdeborová, (2.2)). Let the limit
`V β = sup_m Φ_RS (β, m)` of the free entropy be differentiable at `β > 0`, and let `m` be a
maximizer of `Φ_RS (β, ·)`. Then the mean of `-H_N / N` under the Gibbs measure converges to
`𝔼 [(h + m) tanh (β (h + m))] - m² / 2`. For Gaussian fields, the case of the notes, `V` is
differentiable at every `β > 0`, and `tendsto_inv_mul_integral_rfim_energy_gaussianReal` is the
statement without this hypothesis. -/
theorem tendsto_inv_mul_integral_rfim_energy (hμ : Integrable id μ) {β m : ℝ} (hβ : 0 < β)
    (hV : DifferentiableAt ℝ (fun b => ⨆ x : ℝ, -(b * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + x))) ∂μ) β)
    (hm : ∀ x : ℝ, -(β * x ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂μ ≤
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, ∫ σ : Fin N → ℤˣ,
        (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
        ∂(Measure.count.tilted fun σ => β * (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, ((σ i : ℤ) : ℝ) * h i)) ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (-(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β * (h + m)) ∂μ)) := by
  rw [← eq_of_hasDerivAt_of_rfim_rs_potential_le hμ m hV.hasDerivAt
    ((lt_mem_nhds hβ).mono fun b hb => le_ciSup (bddAbove_range_rfim_rs_potential hμ hb.le) m)
    (le_antisymm (ciSup_le hm) (le_ciSup (bddAbove_range_rfim_rs_potential hμ hβ.le) m))]
  refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := 0) (b := β + 1)
    (f := fun (N : ℕ) b => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Real.log (rfimPartition b h)
      ∂(Measure.pi fun _ : Fin N => μ)) ⟨hβ, lt_add_one β⟩ (Eventually.of_forall fun N => ?_)
    (Eventually.of_forall fun N => ?_)
    (fun b hb => tendsto_inv_mul_integral_log_rfimPartition hμ hb.1.le) hV
  · have := ProbabilityTheory.convexOn_integral_log_sum_exp_add_mul
      (P := Measure.pi fun _ : Fin N => μ) (X := fun _ (_ : Fin N → ℤˣ) => 0)
      (fun _ => aemeasurable_const) (integrable_rfim_energy hμ N) (integrable_const _)
    simp only [zero_add, sum_exp_mul_rfim_energy] at this
    exact (this.smul (inv_nonneg.2 N.cast_nonneg)).subset (subset_univ _) (convex_Ioo _ _)
  · have := (hasDerivAt_integral_log_sum_exp (β := β) (integrable_rfim_energy hμ N)).const_mul
      (N : ℝ)⁻¹
    simpa only [sum_exp_mul_rfim_energy] using this

/-- The replica-symmetric potential at the inverse temperature `β > 0` differs from `β` times its
zero-temperature form `𝔼 |h + m| - m² / 2` by a number in `[0, log 2]`. -/
theorem rfim_rs_potential_sub_mul_mem_Icc (hμ : Integrable id μ) {β : ℝ} (hβ : 0 < β) (m : ℝ) :
    -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ -
      β * (-(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) ∈ Icc 0 (Real.log 2) := by
  have hA : Integrable (fun h => β * |h + m|) μ :=
    (hμ.add (integrable_const m)).abs.const_mul β
  have hL := integrable_log_two_mul_cosh_mul_add hμ β m
  have habs : ∀ h, |β * (h + m)| = β * |h + m| := fun h => by rw [abs_mul, abs_of_pos hβ]
  have h1 : β * ∫ h, |h + m| ∂μ ≤ ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hA hL fun h =>
      (habs h).symm.trans_le (Real.abs_le_log_two_mul_cosh (β * (h + m)))
  have h2 : ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ ≤
      β * ∫ h, |h + m| ∂μ + Real.log 2 := by
    calc _ ≤ ∫ h, (β * |h + m| + Real.log 2) ∂μ :=
          integral_mono hL (hA.add (integrable_const _)) fun h => by
            have := (le_abs_self _).trans (Real.abs_log_two_mul_cosh_le (β * (h + m)))
            rw [habs] at this
            linarith
      _ = _ := by
          rw [integral_add hA (integrable_const _), integral_const_mul]
          simp
  constructor <;> linarith

/-- **The ground state energy of the random field Ising model** (Krzakala--Zdeborová, (2.3)). The
mean of `max_σ (-H_N (σ)) / N` converges to `sup_m (𝔼 |h + m| - m² / 2)`. -/
theorem tendsto_rfim_ground_state_energy (hμ : Integrable id μ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Function.max (fun σ : Fin N → ℤˣ =>
        1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
        ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (⨆ m : ℝ, -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ)) := by
  let F : ℝ → ℝ := fun β =>
    ⨆ m : ℝ, -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ
  obtain ⟨E₀, h1, h2⟩ := exists_tendsto_ground_state_energy (l := atTop)
    (ι := fun N : ℕ => Fin N) (F := F) (integrable_rfim_energy hμ) fun β hβ => by
      simpa only [sum_exp_mul_rfim_energy, Fintype.card_fin] using
        tendsto_inv_mul_integral_log_rfimPartition hμ hβ.le
  simp only [Fintype.card_fin] at h1
  have hbF : ∀ β : ℝ, 0 < β → BddAbove (range fun m : ℝ =>
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) := fun β hβ =>
    bddAbove_range_rfim_rs_potential hμ hβ.le
  have hbG : BddAbove (range fun m : ℝ => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) := by
    obtain ⟨C, hC⟩ := hbF 1 one_pos
    refine ⟨C, forall_mem_range.2 fun m => ?_⟩
    have := (rfim_rs_potential_sub_mul_mem_Icc hμ one_pos m).1
    have := hC (mem_range_self m)
    simp only [one_mul] at *
    linarith
  set G := ⨆ m : ℝ, -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ with hG
  have hE : Tendsto (fun β : ℝ => β⁻¹ * F β) atTop (𝓝 G) := by
    have hup : Tendsto (fun β : ℝ => G + β⁻¹ * Real.log 2) atTop (𝓝 G) := by
      simpa using (tendsto_inv_atTop_zero.mul_const (Real.log 2)).const_add G
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      refine ciSup_le fun m => ?_
      rw [inv_mul_eq_div, le_div_iff₀ hβ, mul_comm]
      have := (rfim_rs_potential_sub_mul_mem_Icc hμ hβ m).1
      exact (sub_nonneg.1 this).trans (le_ciSup (hbF β hβ) m)
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      have : F β ≤ β * G + Real.log 2 := ciSup_le fun m => by
        have h3 := (rfim_rs_potential_sub_mul_mem_Icc hμ hβ m).2
        have h4 := mul_le_mul_of_nonneg_left (le_ciSup hbG m) hβ.le
        linarith
      calc β⁻¹ * F β ≤ β⁻¹ * (β * G + Real.log 2) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 hβ.le)
        _ = G + β⁻¹ * Real.log 2 := by field_simp
  rwa [tendsto_nhds_unique h2 hE] at h1

end SpinGlasses
