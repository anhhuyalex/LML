/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Invariance of `exp f` under Langevin generators

On a finite dimensional real normed space with a Haar measure, the measure with density `exp f` is
infinitesimally invariant under the diffusions whose drift is obtained from `df` by a constant
matrix: the integral of the generator applied to a test function vanishes. This is the weak form of
the stationary Fokker-Planck equation. The potential `f` need only be `C¹` on an open set carrying
the test functions, so densities which vanish or blow up at the boundary are allowed; nothing is
asserted about the behaviour of the process at the boundary, nor about existence of the process.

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
/-- The integrand of the invariance identity is continuous with compact support. -/
private lemma continuous_hasCompactSupport_exp_mul (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (v w : E) :
    let h := fun x => exp (f x) *
      (fderiv ℝ (fderiv ℝ φ) x w v + fderiv ℝ f x w * fderiv ℝ φ x v)
    Continuous h ∧ HasCompactSupport h := by
  intro h
  have h0 : ∀ x ∉ tsupport φ, h x = 0 := fun x hx => by
    have h1 : fderiv ℝ φ =ᶠ[nhds x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx).fderiv.trans (.of_eq (by simp [Pi.zero_def]))
    simp [h, h1.fderiv_eq, h1.eq_of_nhds, Pi.zero_def]
  have hsub : tsupport h ⊆ tsupport φ :=
    closure_minimal (fun x hx => by_contra fun h' => hx (h0 x h')) (isClosed_tsupport φ)
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hφc
    ((subset_tsupport h).trans hsub)⟩
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hdc : Continuous (fderiv ℝ (fderiv ℝ φ)) := hd.continuous_fderiv one_ne_zero
  have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  refine ContinuousOn.continuous_of_tsupport_subset (s := U) ?_ hU (hsub.trans hφU)
  exact (continuous_exp.comp_continuousOn hf.continuousOn).mul
    (((hdc.clm_apply continuous_const).clm_apply continuous_const).continuousOn.add
      ((hfd.clm_apply continuousOn_const).mul
        (hd.continuous.clm_apply continuous_const).continuousOn))

/-- **The directional invariance identity**: `∫ eᶠ (∂_w ∂_v φ + ∂_w f ∂_v φ) = 0`, the integral of
the derivative in the direction `w` of the compactly supported function `eᶠ ∂_v φ`. -/
theorem integral_exp_mul_fderiv_fderiv_add_eq_zero (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (v w : E) :
    ∫ x, exp (f x) * (fderiv ℝ (fderiv ℝ φ) x w v + fderiv ℝ f x w * fderiv ℝ φ x v) ∂μ = 0 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  set g : E → ℝ := fun x => exp (f x) * fderiv ℝ φ x v with hg
  have h0 : ∀ x ∉ tsupport φ, g =ᶠ[nhds x] 0 := fun x hx => by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    have : fderiv ℝ φ y = 0 := Function.notMem_support.1 fun h => hy (support_fderiv_subset ℝ h)
    simp [hg, this]
  have hgd : ∀ x, HasFDerivAt g (fderiv ℝ g x) x ∧
      fderiv ℝ g x w = exp (f x) *
        (fderiv ℝ (fderiv ℝ φ) x w v + fderiv ℝ f x w * fderiv ℝ φ x v) := fun x => by
    by_cases hx : x ∈ U
    · have hfx := ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
      have h2 := ((hd.differentiable one_ne_zero x).hasFDerivAt.clm_apply
        (hasFDerivAt_const v x))
      have h := hfx.exp.mul h2
      refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
      rw [show fderiv ℝ g x = _ from h.fderiv]
      simp [ContinuousLinearMap.flip_apply]
      ring
    have hx' : x ∉ tsupport φ := fun h => hx (hφU h)
    have h1 := h0 x hx'
    refine ⟨((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h1).differentiableAt.hasFDerivAt,
      ?_⟩
    have h2 : fderiv ℝ φ =ᶠ[nhds x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx').fderiv.trans (.of_eq (by simp [Pi.zero_def]))
    simp [h1.fderiv_eq, h2.fderiv_eq, h2.eq_of_nhds, Pi.zero_def]
  have hcs := continuous_hasCompactSupport_exp_mul hU hf hφ hφc hφU v w
  have hint : Integrable (fun x => fderiv ℝ g x w) μ := by
    simp_rw [(hgd _).2]
    exact hcs.1.integrable_of_hasCompactSupport hcs.2
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hgd x).1.continuousAt
  have hgs : HasCompactSupport g := hφc.mono' fun x hx => by_contra fun h =>
    hx (h0 x h).eq_of_nhds
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := w)
    (f := fun _ : E => (1 : ℝ)) (g := g) (by simp) (by simpa using hint)
    (by simpa using hgc.integrable_of_hasCompactSupport hgs)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hgd x).1.differentiableAt)
  simpa [(hgd _).2] using h

/-- **Invariance under Langevin generators.** For a constant matrix `D` and a constant
antisymmetric matrix `Q`, the generator with diffusion `D` and drift `(D + Q) ∇f` integrates to zero
against `eᶠ`, in the coordinates given by any finite family of vectors `b`. -/
theorem integral_exp_mul_langevinGenerator_eq_zero {ι : Type*} [Fintype ι] (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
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
        + fderiv ℝ f x (b j) * fderiv ℝ φ x (b i)))) μ := fun i j => by
    have h := continuous_hasCompactSupport_exp_mul hU hf hφ hφc hφU (b i) (b j)
    exact (h.1.integrable_of_hasCompactSupport h.2).const_mul _
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul,
    integral_exp_mul_fderiv_fderiv_add_eq_zero hU hf hφ hφc hφU, mul_zero]

end MeasureTheory
