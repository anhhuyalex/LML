/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogAffine
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Variational.FirstVariation

/-!
# Concavity of the log-posterior of Poisson compressed sensing

Counts `s k` are Poisson with intensities `(r + A c) k`, and the concentrations `c j` have
independent Gamma priors with shapes `α j` and rates `lam j`; see J. A. Zavatone-Veth, P. Masset,
W. L. Tong, J. D. Zak, V. N. Murthy and C. Pehlevan, *Neural circuits for fast Poisson compressed
sensing in the olfactory bulb* (2023), and Chapter 15 of Zavatone-Veth's thesis.

## Main results

* `PoissonSensing.concaveOn_logPosterior`: the log-posterior is concave when every shape is at
  least one.

Hence a critical point maximizes it, by the variational inequality of Tau Ceti,
`ConvexOn.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg`, applied to its negative.
-/

@[expose] public section

open Real Matrix

namespace PoissonSensing

variable {K J : Type*} [Fintype K] [Fintype J]

/-- **The log-posterior of Poisson compressed sensing is concave** on the domain of positive
concentrations and intensities, for Gamma priors of shape `α j ≥ 1`. The additive constants of the
log-density are omitted. -/
theorem concaveOn_logPosterior (A : Matrix K J ℝ) (r s : K → ℝ) (hs : ∀ k, 0 ≤ s k)
    (α lam : J → ℝ) (hα : ∀ j, 1 ≤ α j) :
    ConcaveOn ℝ {c : J → ℝ | (∀ j, 0 < c j) ∧ ∀ k, 0 < r k + (A *ᵥ c) k} fun c =>
      (∑ k, (s k * log (r k + (A *ᵥ c) k) - (r k + (A *ᵥ c) k)))
        + ∑ j, ((α j - 1) * log (c j) - lam j * c j) := by
  set ℓ : K ⊕ J → (J → ℝ) →ᵃ[ℝ] ℝ := Sum.elim
    (fun k => (LinearMap.proj k ∘ₗ A.mulVecLin).toAffineMap + AffineMap.const ℝ _ (r k))
    (fun j => (LinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).toAffineMap) with hℓ
  have h := concaveOn_sum_mul_log_affineMap_add Finset.univ ℓ
    (w := Sum.elim s fun j => α j - 1)
    (fun i _ => by rcases i with k | j <;> simp [hs, hα])
    (-(∑ k, ℓ (.inl k)) - ∑ j, lam j • ℓ (.inr j))
  have hset : {c : J → ℝ | (∀ j, 0 < c j) ∧ ∀ k, 0 < r k + (A *ᵥ c) k}
      = {c | ∀ i ∈ Finset.univ, 0 < ℓ i c} := by
    ext c
    simp [hℓ, Sum.forall, add_comm, and_comm]
  rw [hset]
  refine h.congr fun c _ => ?_
  simp only [Fintype.sum_sum_type, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_sum,
    Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
  simp [hℓ, Finset.sum_sub_distrib, add_comm (r _)]
  ring

end PoissonSensing
