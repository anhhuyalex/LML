/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TwoReplicaCovariance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Powers of a covariance through independent replicas

Let `a` and `b` be square-integrable functions for a probability measure `μ`, with the covariance
`C = ⟨a b⟩ - ⟨a⟩⟨b⟩`. For two replicas the average of `(a(σ¹) - a(σ²))(b(σ¹) - b(σ²))` is `2 C`
(`integral_pi_sub_mul_sub_eq_two_mul_covariance`). Independent pairs of replicas give the powers of
the covariance.

## Main results

* `integral_four_replicas_cov_sq`: two pairs give `4 C²`.
* `integral_two_mul_replicas_cov_pow`, `cov_pow_eq_two_inv_pow_mul_integral`: `k` pairs give
  `(2 C)^k`, Talagrand Eq. (1.349).

In the book `μ` is a Gibbs measure on `Fin M → ℤˣ`, and `a` and `b` are two spins.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : Ω → ℝ}

/-- **Four replicas and a covariance:** the average over four independent replicas of
`(a(σ¹) - a(σ²))(b(σ¹) - b(σ²))(a(σ³) - a(σ⁴))(b(σ³) - b(σ⁴))` is `4 C²`, where `C` is the
covariance of the square-integrable functions `a` and `b` (the identity behind Corollary 1.8.6). -/
theorem integral_four_replicas_cov_sq (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ τ : Fin 4 → Ω, ((a (τ 0) - a (τ 1)) * (b (τ 0) - b (τ 1))) *
        ((a (τ 2) - a (τ 3)) * (b (τ 2) - b (τ 3))) ∂(Measure.pi fun _ : Fin 4 => μ) =
      4 * ((∫ x, a x * b x ∂μ) - (∫ x, a x ∂μ) * ∫ x, b x ∂μ) ^ 2 := by
  have h4 := integral_pi_fin_add_mul μ 2 2
    (fun ρ : Fin 2 → Ω => (a (ρ 0) - a (ρ 1)) * (b (ρ 0) - b (ρ 1)))
    (fun ρ : Fin 2 → Ω => (a (ρ 0) - a (ρ 1)) * (b (ρ 0) - b (ρ 1)))
  rw [integral_pi_sub_mul_sub_eq_two_mul_covariance (by decide) μ ha hb,
    covariance_eq_sub ha hb] at h4
  exact h4.trans (by simp only [Pi.mul_apply]; ring)

/-- **`2k` replicas and a covariance power (Talagrand Eq. (1.349)):** the average over `2k`
independent replicas of `∏ w < k, (a(σ^{2w}) - a(σ^{2w+1})) (b(σ^{2w}) - b(σ^{2w+1}))` is `(2 C)^k`,
where `C` is the covariance of the square-integrable functions `a` and `b`. -/
theorem integral_two_mul_replicas_cov_pow (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (k : ℕ) :
    ∫ ρ : Fin (2 * k) → Ω,
        (∏ w : Fin k,
          (a (ρ ⟨2 * w.val, by omega⟩) - a (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (b (ρ ⟨2 * w.val, by omega⟩) - b (ρ ⟨2 * w.val + 1, by omega⟩)))
        ∂(Measure.pi fun _ : Fin (2 * k) => μ) =
      (2 * ((∫ x, a x * b x ∂μ) - (∫ x, a x ∂μ) * ∫ x, b x ∂μ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let B : (Fin 2 → Ω) → ℝ := fun ρ => (a (ρ 0) - a (ρ 1)) * (b (ρ 0) - b (ρ 1))
    let F : (Fin (2 * k) → Ω) → ℝ := fun ρ =>
      ∏ w : Fin k,
        (a (ρ ⟨2 * w.val, by omega⟩) - a (ρ ⟨2 * w.val + 1, by omega⟩)) *
        (b (ρ ⟨2 * w.val, by omega⟩) - b (ρ ⟨2 * w.val + 1, by omega⟩))
    have h_nat0 : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = Fin.natAdd (2 * k) 0 := by
      ext; simp [Fin.natAdd]
    have h_nat1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) = Fin.natAdd (2 * k) 1 := by
      ext; simp [Fin.natAdd]
    have hprod (ρ : Fin (2 * k + 2) → Ω) :
        (∏ w : Fin (k + 1),
          (a (ρ ⟨2 * w.val, by omega⟩) - a (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (b (ρ ⟨2 * w.val, by omega⟩) - b (ρ ⟨2 * w.val + 1, by omega⟩))) =
        F (fun a => ρ (Fin.castAdd 2 a)) * B (fun c => ρ (Fin.natAdd (2 * k) c)) := by
      rw [Fin.prod_univ_castSucc]
      have hB : (a (ρ ⟨2 * (Fin.last k).val, by omega⟩) -
            a (ρ ⟨2 * (Fin.last k).val + 1, by omega⟩)) *
          (b (ρ ⟨2 * (Fin.last k).val, by omega⟩) -
            b (ρ ⟨2 * (Fin.last k).val + 1, by omega⟩)) =
          B (fun c => ρ (Fin.natAdd (2 * k) c)) := by
        simp only [Fin.val_last, B, h_nat0, h_nat1]
      rw [hB]
      rfl
    change (∫ ρ : Fin (2 * k + 2) → Ω,
        (∏ w : Fin (k + 1),
          (a (ρ ⟨2 * w.val, by omega⟩) - a (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (b (ρ ⟨2 * w.val, by omega⟩) - b (ρ ⟨2 * w.val + 1, by omega⟩)))
        ∂(Measure.pi fun _ : Fin (2 * k + 2) => μ)) = _
    simp_rw [hprod]
    rw [integral_pi_fin_add_mul μ (2 * k) 2 F B, ih]
    simp only [B]
    rw [integral_pi_sub_mul_sub_eq_two_mul_covariance (by decide) μ ha hb, covariance_eq_sub ha hb]
    simp only [Pi.mul_apply]
    ring

/-- **Covariance power as a `2k`-replica average (Talagrand Eq. (1.349)):** the `k`-th power of the
covariance of the square-integrable functions `a` and `b` is `2^{-k}` times the average over `2k`
independent replicas of `∏ w < k, (a(σ^{2w}) - a(σ^{2w+1})) (b(σ^{2w}) - b(σ^{2w+1}))`. -/
theorem cov_pow_eq_two_inv_pow_mul_integral (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (k : ℕ) :
    ((∫ x, a x * b x ∂μ) - (∫ x, a x ∂μ) * ∫ x, b x ∂μ) ^ k =
    (2 : ℝ)⁻¹ ^ k *
      ∫ ρ : Fin (2 * k) → Ω,
        (∏ w : Fin k,
          (a (ρ ⟨2 * w.val, by omega⟩) - a (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (b (ρ ⟨2 * w.val, by omega⟩) - b (ρ ⟨2 * w.val + 1, by omega⟩)))
        ∂(Measure.pi fun _ : Fin (2 * k) => μ) := by
  rw [integral_two_mul_replicas_cov_pow μ ha hb k, mul_pow, ← mul_assoc, ← mul_pow]
  norm_num

end MeasureTheory
