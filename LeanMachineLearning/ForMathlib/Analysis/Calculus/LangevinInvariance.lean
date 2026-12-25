/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Invariance of `exp f` under Langevin generators

On a finite dimensional real normed space with a Haar measure, the measure with density `exp f` is
infinitesimally invariant under the diffusions whose drift is obtained from `df` by a constant
matrix: the integral of the generator applied to a test function vanishes. This is the weak form of
the stationary Fokker-Planck equation. The potential `f` need only be locally Lipschitz on an open
set carrying the test functions: kinks, as in a Laplace prior, are allowed, and so are densities
which vanish or blow up at the boundary. Nothing is asserted about the behaviour of the process at
the boundary, nor about existence of the process.

## Main results

* `MeasureTheory.integral_exp_mul_fderiv_fderiv_add_eq_zero`: `∫ eᶠ (∂_w ∂_v φ + ∂_w f ∂_v φ) = 0`.
* `MeasureTheory.integral_exp_mul_langevinGenerator_eq_zero`: the generator
  `∑ᵢⱼ Dᵢⱼ ∂ᵢ∂ⱼ φ + ∑ᵢⱼ (D + Q)ᵢⱼ ∂ⱼ f ∂ᵢ φ` with `Q` antisymmetric integrates to zero. This is
  the case of constant matrices in Y.-A. Ma, T. Chen and E. B. Fox, "A complete recipe for
  stochastic gradient MCMC" (NeurIPS 2015), Theorem 1.
-/

public section

open MeasureTheory Set
open Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {f φ : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The function `eᶠ ∂_v φ` is Lipschitz with compact support. -/
private lemma exists_lipschitzWith_exp_mul_fderiv (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (v : E) :
    (∃ C, LipschitzWith C fun x => exp (f x) * fderiv ℝ φ x v) ∧
      HasCompactSupport fun x => exp (f x) * fderiv ℝ φ x v := by
  have hcs : HasCompactSupport fun x => exp (f x) * fderiv ℝ φ x v :=
    (hφc.fderiv_apply ℝ v).mul_left
  refine ⟨LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport (fun x => ?_) hcs, hcs⟩
  have hd : ContDiff ℝ 1 fun y => fderiv ℝ φ y v :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  by_cases hx : x ∈ U
  · have hG : ContDiff ℝ 1 fun p : ℝ × ℝ => exp p.1 * p.2 := contDiff_fst.exp.mul contDiff_snd
    obtain ⟨C₁, t₁, ht₁, h₁⟩ := hf hx
    obtain ⟨C₂, t₂, ht₂, h₂⟩ := hd.locallyLipschitz x
    obtain ⟨C', t', ht', h'⟩ := hG.locallyLipschitz (f x, fderiv ℝ φ x v)
    rw [hU.nhdsWithin_eq hx] at ht₁
    have hcont : ContinuousAt (fun y => (f y, fderiv ℝ φ y v)) x :=
      (hf.continuousOn.continuousAt (hU.mem_nhds hx)).prodMk hd.continuous.continuousAt
    have h := (h₁.mono (inter_subset_left (t := t₂))).prodMk (h₂.mono inter_subset_right)
    exact ⟨_, t₁ ∩ t₂ ∩ (fun y => (f y, fderiv ℝ φ y v)) ⁻¹' t',
      Filter.inter_mem (Filter.inter_mem ht₁ ht₂) (hcont.preimage_mem_nhds ht'),
      h'.comp (h.mono inter_subset_left) fun y hy => hy.2⟩
  have hx' : x ∉ tsupport φ := fun h => hx (hφU h)
  refine ⟨0, (tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hx', ?_⟩
  have h0 : ∀ y ∈ (tsupport φ)ᶜ, exp (f y) * fderiv ℝ φ y v = 0 := fun y hy => by
    have : fderiv ℝ φ y = 0 := Function.notMem_support.1 fun h => hy (support_fderiv_subset ℝ h)
    simp [this]
  exact LipschitzOnWith.of_dist_le_mul fun y hy z hz => by simp [h0 y hy, h0 z hz]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The derivative of `eᶠ ∂_v φ` wherever `f` is differentiable inside `U`. -/
private lemma fderiv_exp_mul_fderiv_apply (hφ : ContDiff ℝ 2 φ) (hφU : tsupport φ ⊆ U) (v w : E)
    {x : E} (hfx : x ∈ U → DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => exp (f y) * fderiv ℝ φ y v) x w = exp (f x) *
      (fderiv ℝ (fderiv ℝ φ) x w v + fderiv ℝ f x w * fderiv ℝ φ x v) := by
  by_cases hx : x ∈ U
  · have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
    have h := (hfx hx).hasFDerivAt.exp.mul
      ((hd.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    rw [show fderiv ℝ (fun y => exp (f y) * fderiv ℝ φ y v) x = _ from h.fderiv]
    simp [ContinuousLinearMap.flip_apply]
    ring
  have hx' : x ∉ tsupport φ := fun h => hx (hφU h)
  have h2 : fderiv ℝ φ =ᶠ[nhds x] 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx').fderiv.trans (.of_eq (by simp [Pi.zero_def]))
  have h1 : (fun y => exp (f y) * fderiv ℝ φ y v) =ᶠ[nhds x] 0 := by
    filter_upwards [h2] with y hy
    simp [hy]
  simp [h1.fderiv_eq, h2.fderiv_eq, h2.eq_of_nhds, Pi.zero_def]

/-- The integrand of the invariance identity is integrable. -/
private lemma integrable_exp_mul (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (v w : E) :
    Integrable (fun x => exp (f x) *
      (fderiv ℝ (fderiv ℝ φ) x w v + fderiv ℝ f x w * fderiv ℝ φ x v)) μ := by
  obtain ⟨⟨C, hC⟩, hcs⟩ := exists_lipschitzWith_exp_mul_fderiv hU hf hφ hφc hφU v
  have h : Integrable (fun x => fderiv ℝ (fun y => exp (f y) * fderiv ℝ φ y v) x w) μ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport fun y =>
      exp (f y) * fderiv ℝ φ y v) ?_).1 (Measure.integrableOn_of_bounded (M := C * ‖w‖)
      hcs.measure_lt_top.ne (measurable_fderiv_apply_const ℝ _ w).aestronglyMeasurable
      (.of_forall fun x => ?_))
    · exact fun x hx => by_contra fun h => hx (by simp [fderiv_of_notMem_tsupport ℝ h])
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg w))
  refine h.congr ?_
  filter_upwards [hf.ae_differentiableAt_of_mem (μ := μ) hU] with x hx
  exact fderiv_exp_mul_fderiv_apply hφ hφU v w hx

/-- **The directional invariance identity**: `∫ eᶠ (∂_w ∂_v φ + ∂_w f ∂_v φ) = 0`, the integral of
the derivative in the direction `w` of the compactly supported function `eᶠ ∂_v φ`. -/
theorem integral_exp_mul_fderiv_fderiv_add_eq_zero (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (v w : E) :
    ∫ x, exp (f x) * (fderiv ℝ (fderiv ℝ φ) x w v + fderiv ℝ f x w * fderiv ℝ φ x v) ∂μ = 0 := by
  obtain ⟨⟨C, hC⟩, hcs⟩ := exists_lipschitzWith_exp_mul_fderiv hU hf hφ hφc hφU v
  have h := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := μ) isOpen_univ
    (f := fun _ => (1 : ℝ)) contDiffOn_const hC hcs (subset_univ _) w
  simp only [mul_one, fderiv_fun_const, _root_.zero_apply, mul_zero,
    integral_zero, neg_zero] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hf.ae_differentiableAt_of_mem (μ := μ) hU,
    hC.ae_differentiableAt (μ := μ)] with x hx hgx
  rw [hgx.lineDeriv_eq_fderiv, fderiv_exp_mul_fderiv_apply hφ hφU v w hx]

/-- **Invariance under Langevin generators.** For a constant matrix `D` and a constant
antisymmetric matrix `Q`, the generator with diffusion `D` and drift `(D + Q) ∇f` integrates to zero
against `eᶠ`, in the coordinates given by any finite family of vectors `b`. -/
theorem integral_exp_mul_langevinGenerator_eq_zero {ι : Type*} [Fintype ι] (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (b : ι → E) (D Q : ι → ι → ℝ) (hQ : ∀ i j, Q j i = -Q i j) :
    ∫ x, exp (f x) * (∑ i, ∑ j, D i j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i)
      + ∑ i, ∑ j, (D i j + Q i j) * fderiv ℝ f x (b j) * fderiv ℝ φ x (b i)) ∂μ = 0 := by
  have hQsum : ∀ x, ∑ i, ∑ j, Q i j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i) = 0 := fun x => by
    have hsymm : IsSymmSndFDerivAt ℝ φ x := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
    have h : ∑ i, ∑ j, Q i j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i)
        = -∑ i, ∑ j, Q i j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i) := by
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hQ i j, hsymm (b i) (b j)]
      ring
    linarith
  have hsum : ∀ x, exp (f x) * (∑ i, ∑ j, D i j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i)
        + ∑ i, ∑ j, (D i j + Q i j) * fderiv ℝ f x (b j) * fderiv ℝ φ x (b i))
      = ∑ i, ∑ j, (D i j + Q i j) * (exp (f x) * (fderiv ℝ (fderiv ℝ φ) x (b j) (b i)
        + fderiv ℝ f x (b j) * fderiv ℝ φ x (b i))) := fun x => by
    have h : ∑ i, ∑ j, D i j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i)
        = ∑ i, ∑ j, (D i j + Q i j) * fderiv ℝ (fderiv ℝ φ) x (b j) (b i) := by
      simp [add_mul, Finset.sum_add_distrib, hQsum x]
    rw [h]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ i j, Integrable (fun x => (D i j + Q i j) *
      (exp (f x) * (fderiv ℝ (fderiv ℝ φ) x (b j) (b i)
        + fderiv ℝ f x (b j) * fderiv ℝ φ x (b i)))) μ := fun i j =>
    (integrable_exp_mul hU hf hφ hφc hφU (b i) (b j)).const_mul _
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul,
    integral_exp_mul_fderiv_fderiv_add_eq_zero hU hf hφ hφc hφU, mul_zero]

end MeasureTheory
