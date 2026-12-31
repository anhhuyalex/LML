/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.LinearLangevin
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
public import TauCeti.Probability.BrownianMotion.Vector.Basic
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.VectorWienerIntegral

/-!
# The law at a fixed time of a linear Langevin process, and its invariant law

The process `x t = √2 ∫₀^t e^(-(t - s) A) Bm dW s` solves `dx = -A x dt + √2 Bm dW` from `0`. Let
`C` satisfy the Lyapunov equation `A C + C Aᵀ = 2 Bm Bmᵀ`, and write `E = e^(-t A)`. Then `x t` has
law `N(0, C - E C Eᵀ)`, and `N(μ, C)` is invariant for the dynamics relaxing to `μ`.

For `A = (D + S) Σ⁻¹` with `D = Bm Bmᵀ`, `S` antisymmetric and `C = Σ`, this is the "complete
recipe" sampler (14.13) of Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning
in neural networks* (2024), after Y.-A. Ma, T. Chen and E. Fox (2015). The classical theory is that
of Ornstein-Uhlenbeck processes; Tau Ceti has the case `A = 1`, `C = 1`
(`TauCeti.Probability.invariant_ouKernel`).

## Main results

* `TauCeti.Probability.IsPreBrownianVector.hasLaw_langevin`: the law of `x t`.
* `TauCeti.Probability.IsPreBrownianVector.conv_map_affine_langevin`: `N(μ, C)` is invariant.
-/

public section

open MeasureTheory ProbabilityTheory NormedSpace Matrix TauCeti.Probability
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace TauCeti.Probability.IsPreBrownianVector

variable {n m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [MeasurableSpace Ω]
  {P : Measure Ω} {W : m → ℝ≥0 → Ω → ℝ} {A C : Matrix n n ℝ} {Bm : Matrix n m ℝ} {t : ℝ≥0}
  {f : n → m → Lp ℝ 2 (timeMeasure t)}

omit [Fintype n] [DecidableEq n] in
/-- The coordinates of `x t` are jointly Gaussian. -/
private lemma hasGaussianLaw_langevin [Finite n] (hW : IsPreBrownianVector W P)
    (f : n → m → Lp ℝ 2 (timeMeasure t)) :
    HasGaussianLaw (fun ω i =>
      (∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f i k) : Lp ℝ 2 P) ω) P := by
  have := Fintype.ofFinite n
  have h := (hW.isGaussianProcess_sum_wienerIntegral (fun _ : n => t) f).hasGaussianLaw
    Finset.univ
  exact h.map (ContinuousLinearMap.pi fun i : n => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : (Finset.univ : Finset n) => ℝ) ⟨i, Finset.mem_univ i⟩)

/-- The covariance matrix of `x t`, and the fact that it is positive semidefinite. -/
private lemma posSemidef_langevin_covariance (hW : IsPreBrownianVector W P)
    (hC : A * C + C * Aᵀ = (2 : ℝ) • (Bm * Bmᵀ))
    (hf : ∀ i k, f i k =ᵐ[timeMeasure t] fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k)
    {x : n → Ω → ℝ}
    (hx : ∀ i, x i = ⇑(∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f i k)))
    (hg : HasGaussianLaw (fun ω i => x i ω) P) :
    (Matrix.of fun i j => cov[x i, x j; P]) = C - exp ((t : ℝ) • -A) * C * (exp ((t : ℝ) • -A))ᵀ ∧
      (C - exp ((t : ℝ) • -A) * C * (exp ((t : ℝ) • -A))ᵀ).PosSemidef := by
  have := hW.isProbabilityMeasure
  have h : (Matrix.of fun i j => cov[x i, x j; P])
      = C - exp ((t : ℝ) • -A) * C * (exp ((t : ℝ) • -A))ᵀ := by
    ext i j
    have hT : (exp ((t : ℝ) • -A))ᵀ = exp ((t : ℝ) • -Aᵀ) := by
      rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
    rw [of_apply, hx, hx, hW.covariance_langevin_lyapunov hC le_rfl i j (hf i) (hf j), sub_self,
      zero_smul, exp_zero, Matrix.one_mul, hT]
  exact ⟨h, h ▸ posSemidef_covariance fun i => (hg.eval i).memLp_two⟩

/-- **The law of a linear Langevin process at a fixed time** is the centred Gaussian with
covariance `C - e^(-t A) C e^(-t Aᵀ)`, where `A C + C Aᵀ = 2 Bm Bmᵀ`. -/
theorem hasLaw_langevin (hW : IsPreBrownianVector W P)
    (hC : A * C + C * Aᵀ = (2 : ℝ) • (Bm * Bmᵀ))
    (hf : ∀ i k, f i k =ᵐ[timeMeasure t] fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k) :
    HasLaw (fun ω => WithLp.toLp 2 fun i =>
        (∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f i k) : Lp ℝ 2 P) ω)
      (multivariateGaussian 0 (C - exp ((t : ℝ) • -A) * C * (exp ((t : ℝ) • -A))ᵀ)) P := by
  have := hW.isProbabilityMeasure
  set x : n → Ω → ℝ := fun i =>
    ⇑(∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f i k)) with hx
  have hg : HasGaussianLaw (fun ω i => x i ω) P := hasGaussianLaw_langevin hW f
  have hmean : ∀ i, ∫ ω, x i ω ∂P = 0 := fun i => hW.integral_sum_wienerIntegral t (f i)
  have hcov := (posSemidef_langevin_covariance hW hC hf (fun _ => rfl) hg).1
  refine ⟨((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hg.aemeasurable), ?_⟩
  rw [← hcov]
  exact map_toLp_eq_multivariateGaussian hg hmean

/-- **Invariance of the Gaussian target.** Draw `z` from `N(μ, C)`, relax it towards `μ` by
`e^(-t A)` and add independent noise with the law of `x t`: the result has law `N(μ, C)` again. -/
theorem conv_map_affine_langevin (hW : IsPreBrownianVector W P) (hCpsd : C.PosSemidef)
    (hC : A * C + C * Aᵀ = (2 : ℝ) • (Bm * Bmᵀ))
    (hf : ∀ i k, f i k =ᵐ[timeMeasure t] fun s => √2 * (exp (((t : ℝ) - s) • -A) * Bm) i k)
    (μ : EuclideanSpace ℝ n) :
    (multivariateGaussian μ C).map (fun z => (exp ((t : ℝ) • -A)).toEuclideanLin z
          + (μ - (exp ((t : ℝ) • -A)).toEuclideanLin μ))
      ∗ P.map (fun ω => WithLp.toLp 2 fun i =>
          (∑ k, (hW.isPreBrownianReal k).wienerIntegral t (f i k) : Lp ℝ 2 P) ω)
      = multivariateGaussian μ C := by
  have hpsd := (posSemidef_langevin_covariance hW hC hf (fun _ => rfl)
    (hasGaussianLaw_langevin hW f)).2
  have hE : (exp ((t : ℝ) • -A) * C * (exp ((t : ℝ) • -A))ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hCpsd.mul_mul_conjTranspose_same (exp ((t : ℝ) • -A))
  rw [(hW.hasLaw_langevin hC hf).map_eq, map_affine_multivariateGaussian μ hCpsd,
    multivariateGaussian_conv_multivariateGaussian _ _ hE hpsd, add_sub_cancel, add_zero,
    add_sub_cancel]

end TauCeti.Probability.IsPreBrownianVector
