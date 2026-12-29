/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKReplicaSymmetricBound
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Algebra.Ring.Int.Units

/-!
# The interacting last-spin cavity path

This module begins Talagrand's cavity-method formalization (Section 1.6). The exact last-spin
calculation is model-free and lives in `ForMathlib/Probability/Gibbs/IsingCavityIdentity.lean`, for
instance `MeasureTheory.integral_count_tilted_cavity_units`. This module adds what is specific to
the Sherrington–Kirkpatrick model. For the random cavity path, the Gaussian replica derivative is
already supplied by `ProbabilityTheory.hasDerivAt_integral_replica_trig` in
`GaussianInterpolationReplica.lean`; a path theorem should specialize that existing result rather
than repeat Gaussian integration by parts.

The module also holds the split of the overlap of `N + 1` spins into the truncated overlap of the
first `N` spins and the last-spin term (Eq. (1.149)): `SpinGlasses.sk_overlap_succ_eq_cavity`,
and the truncated self-overlap `N / (N + 1)`: `SpinGlasses.sk_cavity_self_overlap`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Real Matrix

namespace SpinGlasses

variable {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **Covariance of the interacting last-spin cavity field.**  The field
`ε β M^{-1/2} ∑ᵢ gᵢ ρᵢ` has covariance
`β² ε ε' M⁻¹ (ρ · ρ')`.  In the `(N+1)`-spin SK model take `M = N+1`;
thus the first `N` spins are normalized by the total number of spins.  The proof is only a
coefficient reindexing of the generic
Gaussian linear-form covariance, so it applies without choosing an SK Hamiltonian or a Gibbs
measure. -/
theorem integral_last_spin_cavity_field_mul (N : ℕ) (M β : ℝ) (hM : 0 ≤ M)
    (σ τ : Fin (N + 1) → ℤˣ) :
    ∫ g : Fin N → ℝ,
      ((Real.sqrt M)⁻¹ * β * (σ (Fin.last N) : ℝ) *
        ∑ i, g i * (σ i.castSucc : ℝ)) *
      ((Real.sqrt M)⁻¹ * β * (τ (Fin.last N) : ℝ) *
        ∑ i, g i * (τ i.castSucc : ℝ))
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      β ^ 2 * (σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ) *
        (M⁻¹ *
          ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (τ i.castSucc : ℝ))) := by
  let a : Fin N → ℝ := fun i => (σ (Fin.last N) : ℝ) * (σ i.castSucc : ℝ)
  let b : Fin N → ℝ := fun i => (τ (Fin.last N) : ℝ) * (τ i.castSucc : ℝ)
  have hmain := integral_normalized_gaussian_linear_form_mul M β hM a b
  have hab : a ⬝ᵥ b = (σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ) *
      ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (τ i.castSucc : ℝ)) := by
    simp only [a, b, dotProduct]
    calc
      _ = ∑ i : Fin N, ((σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ)) *
          ((σ i.castSucc : ℝ) * (τ i.castSucc : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hab] at hmain
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun g => ?_)) (hmain.trans (by ring))
  simp only [a, b, mul_left_comm (g _), ← mul_sum]
  ring

section TruncatedOverlap

/-! ### Truncated overlaps for the SK cavity

The overlap of an enlarged system splits exactly into the overlap of its first
`N` coordinates (with the *same* `N+1` normalization) and the contribution of
its last spin. This is Talagrand's equation (1.149).
-/

open Finset
open scoped BigOperators

/-- The full overlap is the truncated overlap plus the last-spin contribution.
Both overlaps use the full system size `N+1` as their normalization. -/
theorem sk_overlap_succ_eq_cavity (N : ℕ)
    (σ τ : Fin (N + 1) → ℤˣ) :
    ((N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (τ i : ℝ))) =
      (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (τ i.castSucc : ℝ)) +
      (N + 1 : ℝ)⁻¹ * (σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ) := by
  simp only [dotProduct, Fin.sum_univ_castSucc]
  ring

/-- The truncated self-overlap is `N/(N+1)`, not one. In the replica
interpolation this common diagonal value cancels between the first `n`
replicas and the extra replica. -/
theorem sk_cavity_self_overlap (N : ℕ) (σ : Fin (N + 1) → ℤˣ) :
    (N + 1 : ℝ)⁻¹ *
      ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ i.castSucc : ℝ)) =
      (N : ℝ) / (N + 1 : ℝ) := by
  simp only [dotProduct, ← sq]
  simp_rw [show ∀ i : Fin N, (σ i.castSucc : ℝ) ^ 2 = 1 from
    fun i => by simp]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  ring

end TruncatedOverlap

end SpinGlasses
