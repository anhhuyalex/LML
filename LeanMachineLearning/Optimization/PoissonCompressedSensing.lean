/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogAffine
public import LeanMachineLearning.Optimization.ConvexOpt.ConvexConvergence
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Variational.FirstVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concavity of the log-posterior of Poisson compressed sensing

Counts `s k` are Poisson with intensities `(r + A c) k`, and the concentrations `c j` have
independent Gamma priors with shapes `α j` and rates `lam j`; see J. A. Zavatone-Veth, P. Masset,
W. L. Tong, J. D. Zak, V. N. Murthy and C. Pehlevan, *Neural circuits for fast Poisson compressed
sensing in the olfactory bulb* (2023), and Chapter 15 of Zavatone-Veth's thesis.

## Main results

* `PoissonSensing.concaveOn_logPosterior`: the log-posterior is concave when every shape is at
  least one.
* `PoissonSensing.exists_tendsto_gradientFlow`: the preconditioned circuit `c = Γ g` converges to
  a maximum a posteriori estimate.

Hence a critical point maximizes it, by the variational inequality of Tau Ceti,
`ConvexOn.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg`, applied to its negative.
-/

@[expose] public section

open Real Matrix Filter Topology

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

/-- **The preconditioned circuit converges to a MAP estimate.** Let `L g` be minus the
log-posterior at the concentrations `Γ g`. Suppose that the gradient flow of `L` stays in a closed
set `K` of preconditioned variables with positive concentrations and intensities, and that `K`
contains a minimizer `z` of `L` over all such variables. Then the flow converges to a point of `K`
which also minimizes `L`, so its concentrations maximize the posterior. -/
theorem exists_tendsto_gradientFlow {G : Type*} [Fintype G] (A : Matrix K J ℝ) (r s : K → ℝ)
    (hs : ∀ k, 0 ≤ s k) (α lam : J → ℝ) (hα : ∀ j, 1 ≤ α j) (Γ : Matrix J G ℝ)
    {L : EuclideanSpace ℝ G → ℝ}
    (hL : ∀ g, L g = -((∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)))
    {D C : Set (EuclideanSpace ℝ G)}
    (hD : D = {g | (∀ j, 0 < (Γ *ᵥ g.ofLp) j) ∧ ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ g.ofLp) k})
    (hCD : C ⊆ D) (hC : IsClosed C) {w₀ : EuclideanSpace ℝ G} {w : ℝ → EuclideanSpace ℝ G}
    (hw : ConvexOpt.ForwardGFTrajectory L w₀ w) (hwC : ∀ t, 0 ≤ t → w t ∈ C)
    {z : EuclideanSpace ℝ G} (hz : z ∈ C) (hmin : IsMinOn L D z) :
    ∃ z' ∈ C, IsMinOn L D z' ∧ Tendsto w atTop (𝓝 z') := by
  have hconv : ConvexOn ℝ D L := by
    have h := ((concaveOn_logPosterior A r s hs α lam hα).comp_linearMap
      (Γ.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (G → ℝ)).toLinearMap)).neg
    rw [hD, funext hL]
    exact h
  have hdiff : ∀ g ∈ C, DifferentiableAt ℝ L g := by
    intro g hg
    have hg' := hCD hg
    rw [hD] at hg'
    have hp : ∀ i, Differentiable ℝ fun g : EuclideanSpace ℝ G => g.ofLp i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
    have hc : ∀ j, DifferentiableAt ℝ (fun g : EuclideanSpace ℝ G => (Γ *ᵥ g.ofLp) j) g :=
      fun j => by simp only [mulVec, dotProduct]; fun_prop
    have hi : ∀ k, DifferentiableAt ℝ
        (fun g : EuclideanSpace ℝ G => r k + (A *ᵥ Γ *ᵥ g.ofLp) k) g := fun k => by
      simp only [mulVec, dotProduct]; fun_prop
    rw [funext hL]
    refine (DifferentiableAt.add ?_ ?_).neg
    · exact DifferentiableAt.fun_sum fun k _ =>
        (((hi k).log (hg'.2 k).ne').const_mul _).sub (hi k)
    · exact DifferentiableAt.fun_sum fun j _ =>
        (((hc j).log (hg'.1 j).ne').const_mul _).sub ((hc j).const_mul _)
  obtain ⟨z', hz', heq, hlim⟩ := hw.exists_tendsto_of_convexOn hconv hCD hC hwC hdiff hz
    fun x hx => hmin (hCD hx)
  exact ⟨z', hz', fun x hx => heq.le.trans (hmin hx), hlim⟩

end PoissonSensing
