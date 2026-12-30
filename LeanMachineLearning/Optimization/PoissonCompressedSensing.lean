/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.LogAffine
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CompleteRecipe
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LeanMachineLearning.Optimization.ConvexOpt.ConvexConvergence
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalKer
import LeanMachineLearning.ForMathlib.Analysis.ODE.PrimalDualCircuit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulLogSubMul
import LeanMachineLearning.Optimization.ConvexOpt.GradientFlowExistence
import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Variational.FirstVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LeanMachineLearning.Optimization.ConvexOpt.Basic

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
* `PoissonSensing.exists_gradientFlow_tendsto_isMinOn`: with positive baseline rates, a nonnegative
  sensing matrix and shapes larger than one, this flow exists for all time and converges to a
  maximum a posteriori estimate, with no assumption on the trajectory.
* `PoissonSensing.exists_circuit_solution_tendsto`: the full spiking-compatible rate circuit, with
  auxiliary cells for the two ratios and arbitrary time constants, converges to it too.
* `PoissonSensing.integral_posterior_mul_langevinGenerator_eq_zero`: the posterior density is
  infinitesimally invariant under the Langevin samplers of the concentrations.
* `PoissonSensing.integral_spikeSlabPosterior_mul_langevinGenerator_eq_zero`: the same for the
  sampler with a spike and slab prior, whose log-posterior is only Lipschitz.

Hence a critical point maximizes it, by the variational inequality of Tau Ceti,
`ConvexOn.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg`, applied to its negative.
-/

@[expose] public section

open Real Matrix Filter Topology
open scoped RealInnerProductSpace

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

/-- Positive concentrations lie in a box as soon as the log-posterior is bounded below: the gamma
priors with shapes larger than one and positive rates form a barrier at zero and at infinity. -/
private lemma exists_Icc_of_le_logPosterior (s : K → ℝ) (hs : ∀ k, 0 ≤ s k) (α lam : J → ℝ)
    (hα : ∀ j, 1 < α j) (hlam : ∀ j, 0 < lam j) (B : ℝ) :
    ∃ δ R : J → ℝ, (∀ j, 0 < δ j) ∧ ∀ (x : K → ℝ) (c : J → ℝ), (∀ k, 0 < x k) → (∀ j, 0 < c j) →
      B ≤ (∑ k, (s k * log (x k) - x k)) + ∑ j, ((α j - 1) * log (c j) - lam j * c j) →
      ∀ j, c j ∈ Set.Icc (δ j) (R j) := by
  set M : K → ℝ := fun k => s k * log (s k) - s k with hM
  set N : J → ℝ := fun j => (α j - 1) * log ((α j - 1) / lam j) - (α j - 1) with hN
  set b : J → ℝ := fun j => B - (∑ k, M k) - ((∑ i, N i) - N j) with hb
  refine ⟨fun j => exp (b j / (α j - 1)),
    fun j => 2 * ((α j - 1) * log ((α j - 1) / (lam j / 2)) - (α j - 1) - b j) / lam j,
    fun j => exp_pos _, fun x c hx hc h j => ?_⟩
  have ha : ∀ i, 0 < α i - 1 := fun i => sub_pos.2 (hα i)
  have hk : ∑ k, (s k * log (x k) - x k) ≤ ∑ k, M k := Finset.sum_le_sum fun k _ => by
    simpa [hM] using mul_log_sub_mul_le (hs k) one_pos (hx k)
  have hbj : b j ≤ (α j - 1) * log (c j) - lam j * c j := by
    have hsum := Finset.single_le_sum
      (f := fun i => N i - ((α i - 1) * log (c i) - lam i * c i)) (s := Finset.univ)
      (fun i _ => sub_nonneg.2 (mul_log_sub_mul_le (ha i).le (hlam i) (hc i))) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib] at hsum
    simp only [hb]
    linarith
  exact mem_Icc_of_le_mul_log_sub_mul (ha j) (hlam j) (hc j) hbj

/-- Minus the log-posterior of the preconditioned variables is `C²` where the concentrations and
the intensities are positive. -/
private lemma contDiffOn_neg_logPosterior {G : Type*} [Fintype G] (A : Matrix K J ℝ)
    (r s : K → ℝ) (α lam : J → ℝ) (Γ : Matrix J G ℝ) {L : EuclideanSpace ℝ G → ℝ}
    (hL : ∀ g, L g = -((∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)))
    (T : EuclideanSpace ℝ G →L[ℝ] (J → ℝ)) (hT : ∀ g, T g = Γ *ᵥ g.ofLp) :
    ContDiffOn ℝ 2 L
      {g | (∀ j, 0 < (Γ *ᵥ g.ofLp) j) ∧ ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ g.ofLp) k} := by
  have hc : ∀ j, ContDiff ℝ 2 fun g : EuclideanSpace ℝ G => (Γ *ᵥ g.ofLp) j := fun j => by
    simpa only [hT] using contDiff_pi.1 (T.contDiff (n := 2)) j
  have hi : ∀ k, ContDiff ℝ 2 fun g : EuclideanSpace ℝ G => r k + (A *ᵥ Γ *ᵥ g.ofLp) k :=
    fun k => by
      have h := contDiff_pi.1
        ((LinearMap.toContinuousLinearMap A.mulVecLin).contDiff.comp (T.contDiff (n := 2))) k
      simp only [Function.comp_apply, hT] at h
      exact contDiff_const.add h
  rw [funext hL]
  refine (ContDiffOn.add (ContDiffOn.sum fun k _ => ?_) (ContDiffOn.sum fun j _ => ?_)).neg
  · exact (contDiffOn_const.mul ((hi k).contDiffOn.log fun g hg => (hg.2 k).ne')).sub
      (hi k).contDiffOn
  · exact (contDiffOn_const.mul ((hc j).contDiffOn.log fun g hg => (hg.1 j).ne')).sub
      (contDiffOn_const.mul (hc j).contDiffOn)

/-- The sublevel set of `w₀` in the slice `w₀ + (ker Γ)ᗮ` of positive concentrations is compact. -/
private lemma isCompact_sublevel_neg_logPosterior {G : Type*} [Fintype G] (A : Matrix K J ℝ)
    (r s : K → ℝ) (hr : ∀ k, 0 < r k) (hA : ∀ k j, 0 ≤ A k j) (hs : ∀ k, 0 ≤ s k)
    (α lam : J → ℝ) (hα : ∀ j, 1 < α j) (hlam : ∀ j, 0 < lam j) (Γ : Matrix J G ℝ)
    {L : EuclideanSpace ℝ G → ℝ}
    (hL : ∀ g, L g = -((∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)))
    (T : EuclideanSpace ℝ G →L[ℝ] (J → ℝ)) (hT : ∀ g, T g = Γ *ᵥ g.ofLp)
    (w₀ : EuclideanSpace ℝ G) :
    IsCompact {g | T g ∈ {c | ∀ j, 0 < c j} ∧ g - w₀ ∈ T.kerᗮ ∧ L g ≤ L w₀} := by
  obtain ⟨δ, R, hδ, hbox⟩ := exists_Icc_of_le_logPosterior s hs α lam hα hlam (-L w₀)
  set C := {g | T g ∈ Set.Icc δ R ∧ g - w₀ ∈ T.kerᗮ} with hC
  have hCcomp : IsCompact C := T.isCompact_setOf_sub_mem_orthogonal_ker isCompact_Icc w₀
  have hpos : ∀ g : EuclideanSpace ℝ G, (∀ j, 0 < (Γ *ᵥ g.ofLp) j) →
      ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ g.ofLp) k :=
    fun g hg k => add_pos_of_pos_of_nonneg (hr k)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hA k j) (hg j).le)
  have hCpos : ∀ g ∈ C, ∀ j, 0 < (Γ *ᵥ g.ofLp) j := fun g hg j =>
    hT g ▸ (hδ j).trans_le (hg.1.1 j)
  have hcont : ContinuousOn L C :=
    (contDiffOn_neg_logPosterior A r s α lam Γ hL T hT).continuousOn.mono fun g hg =>
      ⟨hCpos g hg, hpos g (hCpos g hg)⟩
  have hSC : {g | T g ∈ {c | ∀ j, 0 < c j} ∧ g - w₀ ∈ T.kerᗮ ∧ L g ≤ L w₀}
      = C ∩ L ⁻¹' Set.Iic (L w₀) := by
    ext g
    refine ⟨fun hg => ⟨⟨?_, hg.2.1⟩, hg.2.2⟩, fun hg => ⟨?_, hg.1.2, hg.2⟩⟩
    · have hg1 : ∀ j, 0 < (Γ *ᵥ g.ofLp) j := hT g ▸ hg.1
      have hle : -L w₀ ≤ -L g := neg_le_neg hg.2.2
      rw [hL g, neg_neg] at hle
      have h := hbox _ _ (hpos g hg1) hg1 hle
      rw [hT]
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    · rw [hT]
      exact hCpos g hg.1
  rw [hSC]
  exact hCcomp.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hCcomp.isClosed isClosed_Iic) Set.inter_subset_left

/-- **The preconditioned circuit solves the MAP problem.** Let the baseline rates be positive, the
sensing matrix nonnegative and the gamma shapes larger than one, and let `L g` be minus the
log-posterior at the concentrations `Γ g`. From every `w₀` with positive concentrations, the
gradient flow of `L` exists for all `t ≥ 0`, keeps the concentrations positive, and converges to a
minimizer of `L`, whose concentrations maximize the posterior. `Γ` may have any number of
columns. -/
theorem exists_gradientFlow_tendsto_isMinOn {G : Type*} [Fintype G] (A : Matrix K J ℝ)
    (r s : K → ℝ) (hr : ∀ k, 0 < r k) (hA : ∀ k j, 0 ≤ A k j) (hs : ∀ k, 0 ≤ s k)
    (α lam : J → ℝ) (hα : ∀ j, 1 < α j) (hlam : ∀ j, 0 < lam j) (Γ : Matrix J G ℝ)
    {L : EuclideanSpace ℝ G → ℝ}
    (hL : ∀ g, L g = -((∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)))
    {w₀ : EuclideanSpace ℝ G} (hw₀ : ∀ j, 0 < (Γ *ᵥ w₀.ofLp) j) :
    ∃ w : ℝ → EuclideanSpace ℝ G, ConvexOpt.ForwardGFTrajectory L w₀ w ∧
      (∀ t, 0 ≤ t → ∀ j, 0 < (Γ *ᵥ (w t).ofLp) j) ∧
      ∃ z : EuclideanSpace ℝ G, (∀ j, 0 < (Γ *ᵥ z.ofLp) j) ∧
        IsMinOn L {g | ∀ j, 0 < (Γ *ᵥ g.ofLp) j} z ∧ Tendsto w atTop (𝓝 z) := by
  set T : EuclideanSpace ℝ G →L[ℝ] (J → ℝ) := LinearMap.toContinuousLinearMap
    (Γ.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (G → ℝ)).toLinearMap)
  have hT : ∀ g, T g = Γ *ᵥ g.ofLp := fun g => rfl
  set D : Set (EuclideanSpace ℝ G) :=
    {g | (∀ j, 0 < (Γ *ᵥ g.ofLp) j) ∧ ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ g.ofLp) k} with hD
  have hint : ∀ g : EuclideanSpace ℝ G, (∀ j, 0 < (Γ *ᵥ g.ofLp) j) → g ∈ D := fun g hg =>
    ⟨hg, fun k => add_pos_of_pos_of_nonneg (hr k)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hA k j) (hg j).le)⟩
  have hDT : D = T ⁻¹' {c | ∀ j, 0 < c j} := Set.ext fun g => ⟨fun hg => hg.1, hint g⟩
  have hDo : IsOpen D := by
    rw [hDT, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_apply j)).preimage T.continuous
  have hsmooth : ContDiffOn ℝ 2 L D := contDiffOn_neg_logPosterior A r s α lam Γ hL T hT
  have hLip : LocallyLipschitzOn D (gradient L) := fun g hg => by
    have h1 : ContDiffOn ℝ 1 (gradient L) D := hsmooth.gradient_of_isOpen hDo (by norm_num)
    obtain ⟨C, t, ht, h⟩ := (h1.contDiffAt (hDo.mem_nhds hg)).exists_lipschitzOnWith
    exact ⟨C, t, nhdsWithin_le_nhds ht, h⟩
  have hfac : ∀ g g', T g = T g' → L g = L g' := fun g g' h => by
    rw [hT, hT] at h
    rw [hL, hL, h]
  set S := {g | T g ∈ {c : J → ℝ | ∀ j, 0 < c j} ∧ g - w₀ ∈ T.kerᗮ ∧ L g ≤ L w₀}
  have hSD : S ⊆ D := fun g hg => hint g hg.1
  have hScomp : IsCompact S :=
    isCompact_sublevel_neg_logPosterior A r s hr hA hs α lam hα hlam Γ hL T hT w₀
  have hSeq : {g | g ∈ D ∧ g - w₀ ∈ T.kerᗮ ∧ L g ≤ L w₀} = S := by
    rw [hDT]
    rfl
  have : IsClosed (T.kerᗮ : Set (EuclideanSpace ℝ G)) := Submodule.isClosed_orthogonal _
  obtain ⟨w, hw, hwS⟩ := ConvexOpt.exists_forwardGFTrajectory_of_isCompact hDo
    (fun g hg => (hsmooth.contDiffAt (hDo.mem_nhds hg)).differentiableAt two_ne_zero) hLip
    T.kerᗮ (fun g _ => gradient_mem_orthogonal_ker T hfac g) (hint w₀ hw₀) (hSeq ▸ hScomp)
  rw [hSeq] at hwS
  have hw₀S : w₀ ∈ S := ⟨hw₀, by simp, le_rfl⟩
  obtain ⟨z, hz, hzmin⟩ := hScomp.exists_isMinOn ⟨w₀, hw₀S⟩ (hsmooth.continuousOn.mono hSD)
  have hmin : IsMinOn L D z :=
    hDT ▸ isMinOn_preimage_of_isMinOn_sub_mem_orthogonal_ker T hfac hz.2.2 hzmin
  obtain ⟨z', hz', hz'min, hlim⟩ := exists_tendsto_gradientFlow A r s hs α lam
    (fun j => (hα j).le) Γ hL hD hSD hScomp.isClosed hw hwS hz hmin
  refine ⟨w, hw, fun t ht => (hSD (hwS t ht)).1, z', (hSD hz').1, ?_, hlim⟩
  exact fun g hg => hz'min (hint g hg)

/-- At a local minimum of minus the log-posterior, with positive concentrations and intensities,
the drive of the circuit with its auxiliary cells at equilibrium vanishes. -/
private lemma sum_ratio_eq_zero_of_isLocalMin {G : Type*} [Fintype G] (A : Matrix K J ℝ)
    (r s : K → ℝ) (α lam : J → ℝ) (Γ : Matrix J G ℝ) {L : EuclideanSpace ℝ G → ℝ}
    (hL : ∀ g, L g = -((∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)))
    {z : EuclideanSpace ℝ G} (hc : ∀ j, 0 < (Γ *ᵥ z.ofLp) j)
    (hi : ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ z.ofLp) k) (hmin : IsLocalMin L z) (v : G → ℝ) :
    ∑ k, (s k / (r k + (A *ᵥ Γ *ᵥ z.ofLp) k) - 1) * (A *ᵥ Γ *ᵥ v) k
      + ∑ j, ((α j - 1) / (Γ *ᵥ z.ofLp) j - lam j) * (Γ *ᵥ v) j = 0 := by
  set x : ℝ → EuclideanSpace ℝ G := fun t => z + t • WithLp.toLp 2 v with hx
  have hx0 : x 0 = z := by simp [hx]
  have hcj : ∀ (t : ℝ) j, (Γ *ᵥ (x t).ofLp) j = (Γ *ᵥ z.ofLp) j + t * (Γ *ᵥ v) j :=
    fun t j => by simp [hx, mulVec_add, mulVec_smul]
  have hik : ∀ (t : ℝ) k, (A *ᵥ Γ *ᵥ (x t).ofLp) k
      = (A *ᵥ Γ *ᵥ z.ofLp) k + t * (A *ᵥ Γ *ᵥ v) k :=
    fun t k => by simp [hx, mulVec_add, mulVec_smul]
  have haff : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hd : HasDerivAt (fun t => L (x t))
      (-((∑ k, (s k * ((A *ᵥ Γ *ᵥ v) k / (r k + (A *ᵥ Γ *ᵥ z.ofLp) k)) - (A *ᵥ Γ *ᵥ v) k))
        + ∑ j, ((α j - 1) * ((Γ *ᵥ v) j / (Γ *ᵥ z.ofLp) j) - lam j * (Γ *ᵥ v) j))) 0 := by
    simp only [hL, hik, hcj, ← add_assoc]
    refine (HasDerivAt.add (HasDerivAt.fun_sum fun k _ => ?_)
      (HasDerivAt.fun_sum fun j _ => ?_)).neg
    · have h := haff (r k + (A *ᵥ Γ *ᵥ z.ofLp) k) ((A *ᵥ Γ *ᵥ v) k)
      simpa using ((h.log (by simpa using (hi k).ne')).const_mul (s k)).fun_sub h
    · have h := haff ((Γ *ᵥ z.ofLp) j) ((Γ *ᵥ v) j)
      simpa using ((h.log (by simpa using (hc j).ne')).const_mul (α j - 1)).fun_sub
        (h.const_mul (lam j))
  have hloc : IsLocalMin (fun t => L (x t)) 0 := by
    have hcont : ContinuousAt x 0 := by fun_prop
    rw [← hx0] at hmin
    exact hmin.comp_continuous hcont
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [neg_eq_zero] at h0
  rw [← h0]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- The weighted sum of the rows of two matrices, minus the sum with the weights `1` and `lam`, is
the drive of the circuit. -/
private lemma sum_smul_rows_sub {G : Type*} (M : Matrix K G ℝ) (N : Matrix J G ℝ)
    (lam : J → ℝ) (c : K ⊕ J → ℝ) :
    ∑ i, c i • Sum.elim (fun k => WithLp.toLp 2 (M k)) (fun j => WithLp.toLp 2 (N j)) i
        - ∑ i, (Sum.elim 1 lam : K ⊕ J → ℝ) i
          • Sum.elim (fun k => WithLp.toLp 2 (M k)) (fun j => WithLp.toLp 2 (N j)) i
      = WithLp.toLp 2 (Mᵀ *ᵥ (c ∘ Sum.inl - 1) + Nᵀ *ᵥ (c ∘ Sum.inr - lam)) := by
  ext m
  change _ = (∑ k, M k m * (c (.inl k) - 1)) + ∑ j, N j m * (c (.inr j) - lam j)
  simp [Fintype.sum_sum_type, mul_sub, Finset.sum_sub_distrib, mul_comm]
  have e : (∑ k, M k) m = ∑ k, M k m := Fintype.sum_apply m fun k => M k
  linear_combination -e

/-- **The full rate circuit converges to the MAP estimate.** The circuit with `g` cells, cells `p`
computing `s / (r + A Γ g)` and cells `z` computing `(α - 1) / (Γ g)`, each with its own time
constant, is globally stable: if `z⋆` is a local minimum of minus the log-posterior with positive
concentrations and intensities, then from every state with `p, z > 0` there is a solution on
`[0, ∞)` with `p, z > 0` whose concentrations `Γ g` tend to `Γ z⋆`. -/
theorem exists_circuit_solution_tendsto {G : Type*} [Fintype G] (A : Matrix K J ℝ) (r s : K → ℝ)
    (hs : ∀ k, 0 ≤ s k) (α lam : J → ℝ) (hα : ∀ j, 1 < α j) (Γ : Matrix J G ℝ)
    {L : EuclideanSpace ℝ G → ℝ}
    (hL : ∀ g, L g = -((∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)))
    {z : EuclideanSpace ℝ G} (hc : ∀ j, 0 < (Γ *ᵥ z.ofLp) j)
    (hi : ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ z.ofLp) k) (hmin : IsLocalMin L z)
    {τg : ℝ} {τp : K → ℝ} {τz : J → ℝ} (hτg : 0 < τg) (hτp : ∀ k, 0 < τp k)
    (hτz : ∀ j, 0 < τz j) (g₀ : EuclideanSpace ℝ G) {p₀ : K → ℝ} {z₀ : J → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (hz₀ : ∀ j, 0 < z₀ j) :
    ∃ (g : ℝ → EuclideanSpace ℝ G) (p : ℝ → K → ℝ) (y : ℝ → J → ℝ),
      g 0 = g₀ ∧ p 0 = p₀ ∧ y 0 = z₀ ∧
      (∀ t, 0 ≤ t → (∀ k, 0 < p t k) ∧ (∀ j, 0 < y t j) ∧
        HasDerivAt g (τg⁻¹ • WithLp.toLp 2
          ((A * Γ)ᵀ *ᵥ (p t - 1) + Γᵀ *ᵥ (y t - lam))) t ∧
        (∀ k, HasDerivAt (fun u => p u k)
          ((τp k)⁻¹ * (s k - p t k * (r k + (A *ᵥ Γ *ᵥ (g t).ofLp) k))) t) ∧
        ∀ j, HasDerivAt (fun u => y u j)
          ((τz j)⁻¹ * (α j - 1 - y t j * (Γ *ᵥ (g t).ofLp) j)) t) ∧
      Tendsto (fun t => Γ *ᵥ (g t).ofLp) atTop (𝓝 (Γ *ᵥ z.ofLp)) := by
  set a : K ⊕ J → EuclideanSpace ℝ G :=
    Sum.elim (fun k => WithLp.toLp 2 ((A * Γ) k)) fun j => WithLp.toLp 2 (Γ j) with ha
  have hinner : ∀ (g : EuclideanSpace ℝ G),
      (∀ k, inner ℝ (a (.inl k)) g = (A *ᵥ Γ *ᵥ g.ofLp) k) ∧
        ∀ j, inner ℝ (a (.inr j)) g = (Γ *ᵥ g.ofLp) j := fun g => by
    refine ⟨fun k => ?_, fun j => ?_⟩
    · rw [mulVec_mulVec]
      simp [ha, EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct_comm]
    · simp [ha, EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct_comm]
  set w : K ⊕ J → ℝ := Sum.elim s fun j => α j - 1 with hw
  set rr : K ⊕ J → ℝ := Sum.elim r 0 with hrr
  set us : K ⊕ J → ℝ := Sum.elim (fun k => s k / (r k + (A *ᵥ Γ *ᵥ z.ofLp) k))
    fun j => (α j - 1) / (Γ *ᵥ z.ofLp) j with hus
  set b : EuclideanSpace ℝ G := ∑ i, (Sum.elim 1 lam : K ⊕ J → ℝ) i • a i with hb
  have hsum : ∀ (c : K ⊕ J → ℝ), ∑ i, c i • a i - b = WithLp.toLp 2
      ((A * Γ)ᵀ *ᵥ (c ∘ Sum.inl - 1) + Γᵀ *ᵥ (c ∘ Sum.inr - lam)) := fun c =>
    sum_smul_rows_sub (A * Γ) Γ lam c
  have hbal : ∑ i, us i • a i = b := by
    rw [← sub_eq_zero]
    refine ext_inner_right ℝ fun v => ?_
    have h := sum_ratio_eq_zero_of_isLocalMin A r s α lam Γ hL hc hi hmin v.ofLp
    simp only [sub_mul, Finset.sum_sub_distrib] at h
    simp only [hb, inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left,
      Fintype.sum_sum_type,
      inner_zero_left, (hinner v).1, (hinner v).2, hus, Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
    linear_combination h
  have husz : ∀ j, 0 < us (.inr j) := fun j => div_pos (sub_pos.2 (hα j)) (hc j)
  have hcpos : ∀ i, 0 < rr i + inner ℝ (a i) z := by
    rintro (k | j)
    · simpa [hrr, (hinner z).1] using hi k
    · simpa [hrr, (hinner z).2] using hc j
  obtain ⟨g, u, hg0, hu0, hsol, -, hlim⟩ := PrimalDualCircuit.exists_solution_tendsto
    (a := a) (b := b) (gs := z) (r := rr) (w := w) (us := us) (τ := Sum.elim τp τz) hτg
    (Sum.rec hτp hτz) hcpos (Sum.rec (fun k => div_nonneg (hs k) (hi k).le) fun j => (husz j).le)
    (by
      rintro (k | j)
      · simpa [hus, hrr, hw, (hinner z).1] using div_mul_cancel₀ (s k) (hi k).ne'
      · simpa [hus, hrr, hw, (hinner z).2] using div_mul_cancel₀ (α j - 1) (hc j).ne')
    hbal g₀ (u₀ := Sum.elim p₀ z₀) (Sum.rec hp₀ hz₀)
  refine ⟨g, fun t k => u t (.inl k), fun t j => u t (.inr j), hg0,
    funext fun k => by simp [hu0], funext fun j => by simp [hu0], fun t ht => ?_, ?_⟩
  · obtain ⟨hpos, hgd, hud⟩ := hsol t ht
    refine ⟨fun k => hpos _, fun j => hpos _, ?_, fun k => ?_, fun j => ?_⟩
    · rw [hsum] at hgd
      exact hgd
    · simpa [hrr, hw, (hinner (g t)).1] using hud (.inl k)
    · simpa [hrr, hw, (hinner (g t)).2] using hud (.inr j)
  · exact tendsto_pi_nhds.2 fun j => by simpa only [(hinner _).2] using hlim (.inr j) (husz j)

/-- **The Langevin sampler targets the posterior.** In the coordinates `g` with `c = Γ g`, the
unnormalized posterior density is infinitesimally invariant under the diffusion with constant
diffusion operator `D` and drift `(D + S)` applied to the gradient of the log-posterior, `S` skew
adjoint: the generator of every test function supported where concentrations and intensities
are positive integrates to zero. This is the complete recipe with constant
matrices. The sampler of the thesis, `τ dg = ∇ log p dt + ξ` with noise
covariance `2 τ`, is `D = τ⁻¹ I`, `S = 0`. No condition on the shapes is needed. -/
theorem integral_posterior_mul_langevinGenerator_eq_zero {G : Type*} [Fintype G]
    (A : Matrix K J ℝ) (r s : K → ℝ) (α lam : J → ℝ) (Γ : Matrix J G ℝ)
    (D S : EuclideanSpace ℝ G →L[ℝ] EuclideanSpace ℝ G) (hS : ∀ v w, ⟪S v, w⟫ = -⟪v, S w⟫)
    {φ : EuclideanSpace ℝ G → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ {g | (∀ j, 0 < (Γ *ᵥ g.ofLp) j) ∧ ∀ k, 0 < r k + (A *ᵥ Γ *ᵥ g.ofLp) k})
    {f : EuclideanSpace ℝ G → ℝ}
    (hf : ∀ g, f g = (∑ k, (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)
        - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
      + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j))
    (b : OrthonormalBasis G ℝ (EuclideanSpace ℝ G)) :
    ∫ g, (∑ i, ⟪fderiv ℝ (gradient φ) g (b i), D (b i)⟫
      + ⟪gradient φ g, (D + S) (gradient f g)⟫) * exp (f g) = 0 := by
  have hc : ∀ j, ContDiff ℝ 1 fun g : EuclideanSpace ℝ G => (Γ *ᵥ g.ofLp) j := fun j => by
    simp only [mulVec, dotProduct]
    fun_prop
  have hq : ∀ k, ContDiff ℝ 1 fun g : EuclideanSpace ℝ G => r k + (A *ᵥ Γ *ᵥ g.ofLp) k :=
    fun k => by
    simp only [mulVec, dotProduct]
    fun_prop
  have h := MeasureTheory.integral_completeRecipe_generator_mul_exp_eq_zero (μ :=
    MeasureTheory.volume) b
    (f := f) (D := fun _ => D) (S := fun _ => S) ?_ ?_ contDiff_const contDiff_const
    (fun _ => hS) hφ hφc hφU
  · simpa using h
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hc j).continuous).inter
      (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hq k).continuous)
  · rw [funext hf]
    refine fun g hg => ?_
    have h : ContDiffAt ℝ 1 (fun g : EuclideanSpace ℝ G => (∑ k,
        (s k * log (r k + (A *ᵥ Γ *ᵥ g.ofLp) k) - (r k + (A *ᵥ Γ *ᵥ g.ofLp) k)))
        + ∑ j, ((α j - 1) * log ((Γ *ᵥ g.ofLp) j) - lam j * (Γ *ᵥ g.ofLp) j)) g :=
      (ContDiffAt.sum fun k _ => (contDiffAt_const.mul
        ((hq k).contDiffAt.log (hg.2 k).ne')).sub (hq k).contDiffAt).add
      (ContDiffAt.sum fun j _ => (contDiffAt_const.mul
        ((hc j).contDiffAt.log (hg.1 j).ne')).sub (contDiffAt_const.mul (hc j).contDiffAt))
    obtain ⟨C, t, ht, hC⟩ := h.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

/-- **The sampler with a spike and slab prior targets its posterior.** With the concentrations
`c j = (|u j| - u₀)₊`, a Laplace prior on the coordinates `u j` gives the spike and slab prior on
`c j`, and the log-posterior in `u` is only Lipschitz. Its density is infinitesimally invariant
  under
the diffusion with drift `(D + S)` applied to the gradient, which exists almost everywhere. This
  is the
sampler of Appendix I.5 of Zavatone-Veth's thesis, with the gradient including `sign (u j)`. -/
theorem integral_spikeSlabPosterior_mul_langevinGenerator_eq_zero (A : Matrix K J ℝ)
    (r s : K → ℝ) (lam : J → ℝ) (u₀ : ℝ)
    (D S : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) (hS : ∀ v w, ⟪S v, w⟫ = -⟪v, S w⟫)
    {φ : EuclideanSpace ℝ J → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ {u | ∀ k, 0 < r k + (A *ᵥ fun j => max (|u j| - u₀) 0) k})
    {f : EuclideanSpace ℝ J → ℝ}
    (hf : ∀ u, f u = (∑ k, (s k * log (r k + (A *ᵥ fun j => max (|u j| - u₀) 0) k)
        - (r k + (A *ᵥ fun j => max (|u j| - u₀) 0) k))) - ∑ j, lam j * |u j|)
    (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) :
    ∫ u, (∑ i, ⟪fderiv ℝ (gradient φ) u (b i), D (b i)⟫
      + ⟪gradient φ u, (D + S) (gradient f u)⟫) * exp (f u) = 0 := by
  set c : EuclideanSpace ℝ J → J → ℝ := fun u j => max (|u j| - u₀) 0 with hcdef
  set a : EuclideanSpace ℝ J → J → ℝ := fun u j => |u j| with hadef
  have ha : ∀ u v j, |a u j - a v j| ≤ dist u v := fun u v j =>
    (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [dist_eq_norm]; exact PiLp.norm_apply_le (u - v) j)
  have hΨ : LipschitzWith (max 1 1) fun u => (c u, a u) := by
    refine (LipschitzWith.of_dist_le_mul fun u v => ?_).prodMk
      (LipschitzWith.of_dist_le_mul fun u v => ?_)
    all_goals
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro j
      rw [Real.dist_eq]
    · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact ha u v j
    · exact ha u v j
  have hq : ∀ k, ContDiff ℝ 1 fun p : (J → ℝ) × (J → ℝ) => r k + (A *ᵥ p.1) k := fun k => by
    simp only [mulVec, dotProduct]
    fun_prop
  have h := MeasureTheory.integral_completeRecipe_generator_mul_exp_eq_zero (μ :=
    MeasureTheory.volume) b
    (f := f) (D := fun _ => D) (S := fun _ => S) ?_ ?_ contDiff_const contDiff_const
    (fun _ => hS) hφ hφc hφU
  · simpa using h
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      ((hq k).continuous.comp hΨ.continuous)
  · intro u hu
    have h : ContDiffAt ℝ 1 (fun p : (J → ℝ) × (J → ℝ) =>
        (∑ k, (s k * log (r k + (A *ᵥ p.1) k) - (r k + (A *ᵥ p.1) k))) - ∑ j, lam j * p.2 j)
        (c u, a u) :=
      (ContDiffAt.sum fun k _ => (contDiffAt_const.mul
        ((hq k).contDiffAt.log (hu k).ne')).sub (hq k).contDiffAt).sub
      (by fun_prop)
    obtain ⟨C, t, ht, hC⟩ := h.exists_lipschitzOnWith
    have h' := hC.comp (hΨ.lipschitzOnWith (s := (fun u => (c u, a u)) ⁻¹' t)) fun v hv => hv
    refine ⟨C * max 1 1, _, mem_nhdsWithin_of_mem_nhds
      (hΨ.continuous.continuousAt.preimage_mem_nhds ht),
      fun v hv w hw => ?_⟩
    rw [hf v, hf w]
    exact h' hv hw

end PoissonSensing
