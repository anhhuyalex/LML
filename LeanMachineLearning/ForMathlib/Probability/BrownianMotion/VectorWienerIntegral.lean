/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Wiener
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.Distributions.Gaussian.ClosedSpan
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.MeasureTheory.Function.L2Space

/-!
# Wiener integrals against a vector Brownian motion

For a coordinate vector pre-Brownian motion `B` and square integrable deterministic integrands
`f a k`, the sums `X a = ∑ k, ∫ f a k dB k` form a centered Gaussian family with covariance
`cov (X a) (X b) = ∑ k, ∫ f a k * f b k`. The index type `a` is arbitrary, and every member of
the family may have its own time horizon. This builds on the scalar Wiener integral of Tau Ceti.

## Main results

* `TauCeti.Probability.IsPreBrownianVector.isGaussianProcess_sum_wienerIntegral`: joint
  Gaussianity.
* `TauCeti.Probability.IsPreBrownianVector.integral_sum_wienerIntegral`: the mean is zero.
* `TauCeti.Probability.IsPreBrownianVector.covariance_sum_wienerIntegral`: the covariance.
-/

public section

open MeasureTheory ProbabilityTheory Set Submodule TauCeti.Probability
open scoped NNReal InnerProductSpace

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A Wiener integral lies in every closed subspace of `L²` that contains the Brownian motion. -/
theorem wienerIntegral_mem_of_isClosed (hB : IsPreBrownianReal B P) {S : Submodule ℝ (Lp ℝ 2 P)}
    (hS : IsClosed (S : Set (Lp ℝ 2 P))) (hmem : ∀ t, hB.toL2 t ∈ S) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) : hB.wienerIntegral T f ∈ S := by
  set W := (hB.wienerIntegral T).toContinuousLinearMap
  have hle : (span ℝ (range fun t : ℝ≥0 => indicatorConstLp 2 (μ := timeMeasure T)
      (measurableSet_Iic (a := t)) (measure_ne_top _ _) (1 : ℝ))).topologicalClosure
      ≤ S.comap W.toLinearMap := by
    refine topologicalClosure_minimal _ (span_le.2 ?_) (hS.preimage W.continuous)
    rintro _ ⟨t, rfl⟩
    change hB.wienerIntegral T _ ∈ S
    rw [hB.wienerIntegral_indicatorConstLp_Iic, one_smul]
    exact hmem _
  rw [TauCeti.topologicalClosure_span_indicatorConstLp_Iic_eq_top
    (fun _ ↦ measure_ne_top _ _)] at hle
  exact hle (mem_top : f ∈ ⊤)

end ProbabilityTheory.IsPreBrownianReal

namespace TauCeti.Probability

/-- The `L²` inner product of the zero extensions of two functions on horizons `S` and `T` is the
integral of the product of any representatives over the shorter horizon. -/
theorem inner_timeMeasureExtendLp_of_ae_eq {S T U : ℝ≥0} (hS : S ≤ U) (hT : T ≤ U)
    {f : Lp ℝ 2 (timeMeasure S)} {g : Lp ℝ 2 (timeMeasure T)} {F G : ℝ≥0 → ℝ}
    (hf : f =ᵐ[timeMeasure S] F) (hg : g =ᵐ[timeMeasure T] G) :
    ⟪timeMeasureExtendLp ℝ hS f, timeMeasureExtendLp ℝ hT g⟫_ℝ =
      ∫ s, F s * G s ∂timeMeasure (min S T) := by
  rw [L2.inner_def, ← timeMeasure_restrict_of_le (min_le_of_left_le hS),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hS hf,
    coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hT hg] with s h1 h2
  have h : Ioc (0 : ℝ≥0) (min S T) = Ioc 0 S ∩ Ioc 0 T := by
    rw [Ioc_inter_Ioc, max_self]
  rw [h1, h2, h, Set.inter_indicator_mul]
  simp [mul_comm]

end TauCeti.Probability

namespace TauCeti.Probability.IsPreBrownianVector

variable {ι α Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}

omit [Fintype ι] in
/-- Wiener integrals against different coordinates are orthogonal in `L²`. -/
theorem inner_wienerIntegral_of_ne (hB : IsPreBrownianVector B P) {k l : ι} (hkl : k ≠ l)
    (S T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure S)) (g : Lp ℝ 2 (timeMeasure T)) :
    ⟪(hB.isPreBrownianReal k).wienerIntegral S f,
      (hB.isPreBrownianReal l).wienerIntegral T g⟫_ℝ = 0 := by
  classical
  have := hB.isProbabilityMeasure
  have h0 : ∀ (s t : ℝ≥0), ⟪(hB.isPreBrownianReal k).toL2 s,
      (hB.isPreBrownianReal l).toL2 t⟫_ℝ = 0 := fun s t => by
    have hcov := hB.covariance_fun_eval k l s t
    rw [ite_eq_right hkl, covariance_eq_sub (hB.memLp_two_eval k s) (hB.memLp_two_eval l t),
      hB.integral_eval, zero_mul, sub_zero] at hcov
    rw [L2.inner_def, ← hcov]
    refine integral_congr_ae ?_
    filter_upwards [(hB.isPreBrownianReal k).coeFn_toL2 s,
      (hB.isPreBrownianReal l).coeFn_toL2 t] with ω h1 h2
    simp [h1, h2, mul_comm]
  -- first in the second argument, then in the first
  have h1 : ∀ s, ⟪(hB.isPreBrownianReal k).toL2 s,
      (hB.isPreBrownianReal l).wienerIntegral T g⟫_ℝ = 0 := fun s => by
    refine mem_orthogonal_singleton_iff_inner_right.1
      ((hB.isPreBrownianReal l).wienerIntegral_mem_of_isClosed (isClosed_orthogonal _)
        (fun t => mem_orthogonal_singleton_iff_inner_right.2 (h0 s t)) T g)
  refine mem_orthogonal_singleton_iff_inner_left.1
    ((hB.isPreBrownianReal k).wienerIntegral_mem_of_isClosed (isClosed_orthogonal _)
      (fun s => mem_orthogonal_singleton_iff_inner_left.2 (h1 s)) S f)

/-- **Sums of Wiener integrals against a vector Brownian motion are jointly Gaussian.** -/
theorem isGaussianProcess_sum_wienerIntegral (hB : IsPreBrownianVector B P) (T : α → ℝ≥0)
    (f : ∀ a, ι → Lp ℝ 2 (timeMeasure (T a))) :
    IsGaussianProcess (fun a =>
      ⇑(∑ k, (hB.isPreBrownianReal k).wienerIntegral (T a) (f a k))) P := by
  set w : ι × ℝ≥0 → Lp ℝ 2 P := fun p => (hB.isPreBrownianReal p.1).toL2 p.2
  have hw : IsGaussianProcess (fun p => ⇑(w p)) P :=
    hB.isGaussianProcess.congr fun p =>
      ((hB.isPreBrownianReal p.1).coeFn_toL2 p.2).symm
  have hmem : ∀ a, ∑ k, (hB.isPreBrownianReal k).wienerIntegral (T a) (f a k)
      ∈ (span ℝ (range w)).topologicalClosure := fun a =>
    sum_mem fun k _ => (hB.isPreBrownianReal k).wienerIntegral_mem_of_isClosed
      (isClosed_topologicalClosure _)
      (fun t => le_topologicalClosure _ (subset_span (Set.mem_range_self (f := w) (k, t)))) _ _
  exact hw.topologicalClosure_span.comp_right
    fun a => (⟨_, hmem a⟩ : (span ℝ (range w)).topologicalClosure)

/-- A sum of Wiener integrals has mean zero. -/
theorem integral_sum_wienerIntegral (hB : IsPreBrownianVector B P) (T : ℝ≥0)
    (f : ι → Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, (∑ k, (hB.isPreBrownianReal k).wienerIntegral T (f k) : Lp ℝ 2 P) ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  rw [integral_congr_ae (Lp.coeFn_fun_finsetSum _ _), integral_finsetSum _ fun k _ =>
    (Lp.memLp _).integrable one_le_two]
  exact Finset.sum_eq_zero fun k _ => (hB.isPreBrownianReal k).integral_wienerIntegral _ _

/-- **The covariance of sums of Wiener integrals** with horizons `S` and `T` is the integral of
`∑ k, F k * G k` over the shorter horizon, for any representatives `F`, `G` of the integrands. -/
theorem covariance_sum_wienerIntegral (hB : IsPreBrownianVector B P) {S T : ℝ≥0}
    {f : ι → Lp ℝ 2 (timeMeasure S)} {g : ι → Lp ℝ 2 (timeMeasure T)} {F G : ι → ℝ≥0 → ℝ}
    (hf : ∀ k, f k =ᵐ[timeMeasure S] F k) (hg : ∀ k, g k =ᵐ[timeMeasure T] G k) :
    cov[(∑ k, (hB.isPreBrownianReal k).wienerIntegral S (f k) : Lp ℝ 2 P),
      (∑ k, (hB.isPreBrownianReal k).wienerIntegral T (g k) : Lp ℝ 2 P); P]
      = ∑ k, ∫ s, F k s * G k s ∂timeMeasure (min S T) := by
  classical
  have := hB.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hB.integral_sum_wienerIntegral,
    zero_mul, sub_zero]
  have hinner : ∀ X Y : Lp ℝ 2 P, ∫ ω, (⇑X * ⇑Y) ω ∂P = ⟪X, Y⟫_ℝ := fun X Y => by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
  rw [hinner, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hS := le_max_left S T
  have hT := le_max_right S T
  rw [inner_sum, Finset.sum_eq_single k (fun l _ hl =>
    hB.inner_wienerIntegral_of_ne hl.symm _ _ _ _) (by simp),
    ← (hB.isPreBrownianReal k).wienerIntegral_timeMeasureExtendLp hS (f k),
    ← (hB.isPreBrownianReal k).wienerIntegral_timeMeasureExtendLp hT (g k),
    LinearIsometry.inner_map_map, inner_timeMeasureExtendLp_of_ae_eq hS hT (hf k) (hg k)]

end TauCeti.Probability.IsPreBrownianVector
