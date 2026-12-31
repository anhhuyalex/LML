/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Distributions.Gaussian.Stein.Characterization

/-!
# Stein's characterization of a Gaussian law with any mean and covariance

A probability measure `μ` on `ℝ` is the normal law `𝒩(m, v)` if and only if
`∫ (v f'(x) - (x - m) f(x)) dμ = 0` for every `f` of class `C¹` with compact support. For `m = 0`
and `v = 1` this is a theorem of Tau Ceti; an affine change of variables gives every `v ≠ 0`, and
for `v = 0` the identity says that `μ` is the Dirac mass at `m`.

A law on a normed space is Gaussian when its images under the continuous linear functionals are, so
the same identity along every functional `L` characterizes the Gaussian measures on the space, and
identifies the one with a given mean and covariance. The covariance may be degenerate, the space may
have infinite dimension, and no moment of `μ` is assumed.

## Main results

* `ProbabilityTheory.eq_gaussianReal_iff_forall_integral_stein`: the law `𝒩(m, v)` on `ℝ`.
* `ProbabilityTheory.map_eq_gaussianReal_iff_forall_integral_stein`: the law of a random variable.
* `ProbabilityTheory.isGaussian_iff_forall_integral_stein`: Gaussian measures on a normed space.
* `ProbabilityTheory.IsGaussian.eq_iff_forall_integral_stein`: equality with a given Gaussian
  measure.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Section 9.2.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- If `∫ (x - m) f(x) dμ = 0` for every `f` of class `C¹` with compact support, then `μ` is the
Dirac mass at `m`. -/
private theorem eq_dirac_of_forall_integral_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    (H : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∫ x, (x - m) * f x ∂μ = 0) :
    μ = Measure.dirac m := by
  have hball (n : ℕ) : ∀ᵐ x ∂μ, x ∈ Metric.ball m (n + 1) → x = m := by
    let ρ : ContDiffBump m := ⟨n + 1, n + 2, by positivity, by linarith⟩
    have hc : ContDiff ℝ 1 fun x ↦ (x - m) * ρ x :=
      (contDiff_id.sub contDiff_const).mul ρ.contDiff
    have hs : HasCompactSupport fun x ↦ (x - m) * ρ x := ρ.hasCompactSupport.mul_left
    have hnn : 0 ≤ fun x ↦ (x - m) * ((x - m) * ρ x) := fun x ↦ by
      have := mul_nonneg (mul_self_nonneg (x - m)) (ρ.nonneg (x := x))
      simpa [mul_assoc] using this
    have hint : Integrable (fun x ↦ (x - m) * ((x - m) * ρ x)) μ :=
      ((continuous_id.sub continuous_const).mul hc.continuous).integrable_of_hasCompactSupport
        hs.mul_left
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hint).1 (H _ hc hs)] with x hx hxn
    have h1 : ρ x = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxn)
    simpa [h1, sub_eq_zero] using hx
  have hae : ∀ᵐ x ∂μ, x = m := by
    filter_upwards [ae_all_iff.2 hball] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x m)
    exact hx n (Metric.mem_ball.2 (hn.trans (lt_add_one _)))
  have hmap : μ.map id = μ.map fun _ ↦ m := Measure.map_congr hae
  simpa using hmap

/-- The change of variables `x = σ y + m` in the Stein operator of the standard normal law. -/
private theorem integral_stein_map_affine {μ : Measure ℝ} {σ m : ℝ} (hσ : σ ≠ 0) (e : ℝ ≃ₜ ℝ)
    (he : ∀ y, e y = σ * y + m) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    ∫ y, (deriv (f ∘ e) y - y * (f ∘ e) y) ∂μ.map e.symm =
      σ⁻¹ * ∫ x, (σ ^ 2 * deriv f x - (x - m) * f x) ∂μ := by
  rw [e.symm.measurableEmbedding.integral_map, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective x
  have h1 : HasDerivAt e σ y := by
    rw [funext he]
    simpa using ((hasDerivAt_id y).const_mul σ).add_const m
  simp only [e.symm_apply_apply, Function.comp_apply,
    ((hf (e y)).hasDerivAt.comp y h1).deriv]
  rw [he y]
  field_simp
  ring

/-- **Stein's characterization of a normal law.** A probability measure `μ` on `ℝ` is `𝒩(m, v)` if
and only if `∫ (v f'(x) - (x - m) f(x)) dμ = 0` for every `f` of class `C¹` with compact support.
The variance `v` may be zero. -/
theorem eq_gaussianReal_iff_forall_integral_stein {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    {v : ℝ≥0} :
    μ = gaussianReal m v ↔ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x, (v * deriv f x - (x - m) * f x) ∂μ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    refine ⟨?_, fun H ↦ eq_dirac_of_forall_integral_eq_zero fun f hf hs ↦ ?_⟩
    · rintro rfl f - -
      simp
    · simpa [integral_neg] using H f hf hs
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ σ ^ 2 = v :=
    ⟨√v, Real.sqrt_ne_zero'.2 (by exact_mod_cast pos_iff_ne_zero.2 hv), Real.sq_sqrt v.coe_nonneg⟩
  -- The affine change of variables `x = σ y + m`, with `y` standard.
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ σ hσ).trans (Homeomorph.addRight m)
  have he (y : ℝ) : e y = σ * y + m := rfl
  have hγ : (gaussianReal 0 1).map e = gaussianReal m v := by
    have hcomp : (e : ℝ → ℝ) = (· + m) ∘ (σ * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · simp
    · ext
      simp [hσ2]
  have hμ : μ = gaussianReal m v ↔ μ.map e.symm = gaussianReal 0 1 := by
    rw [← hγ]
    exact eq_comm.trans (e.toMeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq.trans eq_comm)
  have : IsProbabilityMeasure (μ.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 ‹_›
  rw [hμ, TauCeti.Probability.eq_gaussianReal_iff_integral_stein, ← hσ2]
  constructor
  · intro H f hf hs
    have h := H (f ∘ e) (hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
      (hs.comp_homeomorph e)
    rw [integral_stein_map_affine hσ e he (hf.differentiable one_ne_zero)] at h
    exact (mul_eq_zero_iff_left (inv_ne_zero hσ)).1 h
  · intro H f hf hs
    have hes : (e.symm : ℝ → ℝ) = fun x ↦ σ⁻¹ * (x - m) := by
      funext x
      rw [Homeomorph.symm_apply_eq, he]
      field_simp
      ring
    have hf' : ContDiff ℝ 1 (f ∘ e.symm) := hf.comp (by rw [hes]; fun_prop)
    have h := integral_stein_map_affine (μ := μ) hσ e he (hf'.differentiable one_ne_zero)
    rw [H _ hf' (hs.comp_homeomorph e.symm), mul_zero] at h
    simpa [Function.comp_assoc] using h

/-- **Stein's characterization of a normal random variable.** A random variable `X` has law
`𝒩(m, v)` if and only if `𝔼[v f'(X) - (X - m) f(X)] = 0` for every `f` of class `C¹` with compact
support. -/
theorem map_eq_gaussianReal_iff_forall_integral_stein {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {m : ℝ} {v : ℝ≥0} :
    P.map X = gaussianReal m v ↔ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ ω, (v * deriv f (X ω) - (X ω - m) * f (X ω)) ∂P = 0 := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  rw [eq_gaussianReal_iff_forall_integral_stein]
  refine forall₃_congr fun f hf hs ↦ ?_
  rw [integral_map hX]
  have := hf.continuous_deriv le_rfl
  have := hf.continuous
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Stein's characterization of Gaussian measures.** A probability measure `μ` on a normed space
is Gaussian if and only if `∫ (Var[L] f'(L x) - (L x - μ[L]) f(L x)) dμ = 0` for every continuous
linear functional `L` and every `f` of class `C¹` with compact support. No moment of `μ` is
assumed. -/
theorem isGaussian_iff_forall_integral_stein :
    IsGaussian μ ↔ ∀ (L : StrongDual ℝ E) (f : ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x, (Var[L; μ] * deriv f (L x) - (L x - μ[L]) * f (L x)) ∂μ = 0 := by
  have h (L : StrongDual ℝ E) := map_eq_gaussianReal_iff_forall_integral_stein (P := μ)
    (X := L) (by fun_prop) (m := μ[L]) (v := Var[L; μ].toNNReal)
  simp only [Real.coe_toNNReal _ (variance_nonneg _ _)] at h
  simp only [← h]
  exact ⟨fun _ ↦ IsGaussian.map_eq_gaussianReal, fun h ↦ ⟨h⟩⟩

/-- **Stein's characterization of a given Gaussian measure.** Let `ν` be a Gaussian measure on a
separable Banach space, possibly degenerate. A probability measure `μ` is equal to `ν` if and only
if `∫ (Var[L; ν] f'(L x) - (L x - ν[L]) f(L x)) dμ = 0` for every continuous linear functional `L`
and every `f` of class `C¹` with compact support. -/
theorem IsGaussian.eq_iff_forall_integral_stein [CompleteSpace E] [SecondCountableTopology E]
    {ν : Measure E} [IsGaussian ν] :
    μ = ν ↔ ∀ (L : StrongDual ℝ E) (f : ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x, (Var[L; ν] * deriv f (L x) - (L x - ν[L]) * f (L x)) ∂μ = 0 := by
  have h (L : StrongDual ℝ E) := map_eq_gaussianReal_iff_forall_integral_stein (P := μ)
    (X := L) (by fun_prop) (m := ν[L]) (v := Var[L; ν].toNNReal)
  simp only [Real.coe_toNNReal _ (variance_nonneg _ _), ← IsGaussian.map_eq_gaussianReal] at h
  simp only [← h]
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  rw [charFunDual_eq_charFun_map_one, h L, ← charFunDual_eq_charFun_map_one]

end ProbabilityTheory
