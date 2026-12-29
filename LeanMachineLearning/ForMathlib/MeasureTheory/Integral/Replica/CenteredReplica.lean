/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaIntegrateOut
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A replica entering linearly through mean-zero coordinates integrates to zero

Let `σ = (σ_r)_{r ∈ R}` be distributed as the product `μ^{⊗R}` of a probability measure `μ`.  If
the coordinates `z_j` have `μ`-mean zero and `H`, `c_j` do not depend on the replica `σ_ℓ`, then
`E[H(σ) · ∑_j z_j(σ_ℓ) c_j(σ)] = 0`: integrating out the replica `ℓ` first kills every term.

This is the mechanism behind the parity vanishing of Talagrand's Theorem 1.7.11
(`Talagrand/GaussianFluctuation/GibbsProjectionFluctuation.lean`) and the orthogonality relations
of Proposition 1.8.8 and Eq. (1.257)
(`SpinGlasses/Talagrand/OverlapSecondMoments/GibbsTBasisOrthogonality.lean`).  No model, no
finiteness of the state space and no Gaussian disorder is involved; the only analytic input is the
integrability of the terms of the sum.

## Main declarations

* `MeasureTheory.integral_pi_centered_replica_eq_zero`.
-/

@[expose] public section

open Finset

namespace MeasureTheory

/-- **Single centered replica.**  For independent replicas `σ_r ∼ μ` (`r ∈ R`), if the
coordinates `z j` have `μ`-mean zero and `H`, `c j` do not depend on the replica `ℓ`, then
`E[H · ∑_j z_j(σ_ℓ) c_j] = 0`, provided every term `H · z_j(σ_ℓ) · c_j` is integrable (automatic
on a finite state space). The values may lie in any `RCLike` field. -/
theorem integral_pi_centered_replica_eq_zero {α R ι 𝕜 : Type*} [MeasurableSpace α] [Fintype R]
    [DecidableEq R] [RCLike 𝕜] (μ : Measure α) [IsProbabilityMeasure μ] (ℓ : R) (s : Finset ι)
    (z : ι → α → 𝕜) (hz : ∀ j ∈ s, ∫ a, z j a ∂μ = 0) (H : (R → α) → 𝕜)
    (c : ι → (R → α) → 𝕜) (hH : ∀ σ a, H (Function.update σ ℓ a) = H σ)
    (hc : ∀ j ∈ s, ∀ σ a, c j (Function.update σ ℓ a) = c j σ)
    (hint : ∀ j ∈ s, Integrable (fun σ => H σ * (z j (σ ℓ) * c j σ))
      (Measure.pi fun _ : R => μ)) :
    ∫ σ, H σ * ∑ j ∈ s, z j (σ ℓ) * c j σ ∂(Measure.pi fun _ : R => μ) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [integral_pi_integrate_out_coordinate (fun _ => μ) ℓ
    (fun σ t => H σ * (z j t * c j σ)) (fun σ a t => by simp only [hH, hc j hj]) (hint j hj)]
  simp [integral_const_mul, integral_mul_const, hz j hj]

end MeasureTheory
