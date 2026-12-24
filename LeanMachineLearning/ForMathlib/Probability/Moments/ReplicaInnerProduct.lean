/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The squared norm and the mean inner product of two replicas

Let `G s` be a family of measures on a real Hilbert space such that the derivative at `s₀` of the
barycenter is the covariance of `σ` with a function `X`. This is the case for Gibbs measures, where
`X` is the derivative of the exponent. The average of `⟪σ¹, σ²⟫` under `G s ⊗ G s` is the squared
norm of the barycenter of `G s`, so its derivative is again a covariance with `X`, now of the
linear form `σ ↦ 2 ⟪b, σ⟫`, where `b` is the barycenter of `G s₀`. We also record when `c ‖σ‖²` is
square integrable.

## Main statements

* `MeasureTheory.integral_mul_sub_const_mul_integral`: a covariance as the integral of a product
  with a centred factor.
* `MeasureTheory.integral_const_mul_inner_prod_self`: the average of `c ⟪σ¹, σ²⟫` is `c ‖b‖²`.
* `MeasureTheory.hasDerivAt_integral_inner_prod_self`: the derivative of the average of
  `c ⟪σ¹, σ²⟫`; `MeasureTheory.hasDerivAt_integral_inner_prod_self_of_coord` is the version on
  `ℝ^ι` with a hypothesis for each coordinate.
* `MeasureTheory.memLp_const_mul_inner_sub_self`, `MeasureTheory.integral_const_mul_inner_sub_self`:
  the function `c (⟪b, σ⟫ - ⟪b, b⟫)` is square integrable and centred.
* `MeasureTheory.memLp_const_mul_norm_sq`: `c ‖f‖²` is square integrable if `‖f‖⁴` is integrable.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MeasureTheory

/-- `∫ F X - c ∫ X = ∫ (F - c) X`. With `c = ∫ F` this is the covariance of `F` and `X`. -/
theorem integral_mul_sub_const_mul_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F X : Ω → ℝ} (hFX : Integrable (fun ω => F ω * X ω) μ) (hX : Integrable X μ) (c : ℝ) :
    (∫ ω, F ω * X ω ∂μ) - c * ∫ ω, X ω ∂μ = ∫ ω, (F ω - c) * X ω ∂μ := by
  simp only [sub_mul]
  rw [integral_sub hFX (hX.const_mul c), integral_const_mul]

/-- The function `c ‖f‖²` is square integrable if `‖f‖⁴` is integrable. -/
theorem memLp_const_mul_norm_sq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    (h4 : Integrable (fun ω => ‖f ω‖ ^ 4) μ) (c : ℝ) : MemLp (fun ω => c * ‖f ω‖ ^ 2) 2 μ := by
  refine MemLp.const_mul ((memLp_two_iff_integrable_sq (hf.norm.pow 2)).2 ?_) c
  simpa only [Pi.pow_apply, ← pow_mul] using h4

/-- The average of `c ⟪σ¹, σ²⟫` over two replicas is `c` times the squared norm of the
barycenter. -/
theorem integral_const_mul_inner_prod_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    (hμ : Integrable (fun σ : E => σ) μ) (c : ℝ) :
    ∫ p, c * ⟪p.1, p.2⟫ ∂(μ.prod μ) = c * ‖∫ σ, σ ∂μ‖ ^ 2 := by
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq]
  exact congrArg _ (integral_prod_bilin (innerSL ℝ) hμ hμ)

/-- **Derivative of the mean inner product of two replicas**, in a real Hilbert space. If the
barycenter of `G s` has at `s₀` the covariance of `σ` and `X` as its derivative, then the derivative
of `∫ c ⟪σ¹, σ²⟫` under `G s ⊗ G s` is the integral of `2 c (⟪b, σ⟫ - ⟪b, b⟫) X`, where `b` is the
barycenter of `G s₀`. -/
theorem hasDerivAt_integral_inner_prod_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {G : ℝ → Measure E}
    [∀ s, SFinite (G s)] {s₀ : ℝ} (hG : ∀ s, Integrable (fun σ => σ) (G s)) {X : E → ℝ}
    (hX : Integrable X (G s₀)) (hiX : Integrable (fun σ => X σ • σ) (G s₀))
    (hder : HasDerivAt (fun s => ∫ σ, σ ∂(G s))
      ((∫ σ, X σ • σ ∂(G s₀)) - (∫ σ, X σ ∂(G s₀)) • ∫ σ, σ ∂(G s₀)) s₀) (c : ℝ) :
    HasDerivAt (fun s => ∫ p, c * ⟪p.1, p.2⟫ ∂((G s).prod (G s)))
      (∫ σ, 2 * c * (⟪∫ τ, τ ∂(G s₀), σ⟫ - ⟪∫ τ, τ ∂(G s₀), ∫ τ, τ ∂(G s₀)⟫) * X σ ∂(G s₀)) s₀ := by
  set b := ∫ τ, τ ∂(G s₀)
  simp only [fun s => integral_const_mul_inner_prod_self (hG s) c]
  refine (hder.norm_sq.const_mul c).congr_deriv ?_
  have hbX : ∫ σ, ⟪b, σ⟫ * X σ ∂(G s₀) = ⟪b, ∫ σ, X σ • σ ∂(G s₀)⟫ := by
    rw [← integral_inner hiX]
    simp only [inner_smul_right, mul_comm]
  have hbi : Integrable (fun σ => ⟪b, σ⟫ * X σ) (G s₀) := by
    simpa only [inner_smul_right, mul_comm] using hiX.const_inner (𝕜 := ℝ) b
  simp only [mul_assoc (2 * c)]
  rw [integral_const_mul, ← integral_mul_sub_const_mul_integral hbi hX, hbX, inner_sub_right,
    inner_smul_right]
  ring

/-- The derivative of the mean inner product of two replicas on `ℝ^ι`, from the derivatives of the
averages of the coordinates. -/
theorem hasDerivAt_integral_inner_prod_self_of_coord {ι : Type*} [Fintype ι]
    {G : ℝ → Measure (EuclideanSpace ℝ ι)} [∀ s, SFinite (G s)] {s₀ : ℝ}
    (hG : ∀ s, Integrable (fun σ => σ) (G s)) {X : EuclideanSpace ℝ ι → ℝ}
    (hX : Integrable X (G s₀)) (hiX : Integrable (fun σ => X σ • σ) (G s₀))
    (hder : ∀ i, HasDerivAt (fun s => ∫ σ, σ i ∂(G s))
      ((∫ σ, σ i * X σ ∂(G s₀)) - (∫ σ, σ i ∂(G s₀)) * ∫ σ, X σ ∂(G s₀)) s₀) (c : ℝ) :
    HasDerivAt (fun s => ∫ p, c * ⟪p.1, p.2⟫ ∂((G s).prod (G s)))
      (∫ σ, 2 * c * (⟪∫ τ, τ ∂(G s₀), σ⟫ - ⟪∫ τ, τ ∂(G s₀), ∫ τ, τ ∂(G s₀)⟫) * X σ ∂(G s₀)) s₀ := by
  have hcoord {ν : Measure (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      (hF : Integrable F ν) (i : ι) : (∫ σ, F σ ∂ν) i = ∫ σ, F σ i ∂ν :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hF).symm
  refine hasDerivAt_integral_inner_prod_self hG hX hiX
    (((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s₀
      (hasDerivAt_pi.2 hder)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => ?_)) c
  · ext i
    simp [hcoord hiX, hcoord (hG s₀), mul_comm]
  · ext i
    simp [hcoord (hG s)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- The function `c (⟪b, σ⟫ - ⟪b, b⟫)` is square integrable if the norm is. -/
theorem memLp_const_mul_inner_sub_self (hμ : MemLp (fun σ : E => σ) 2 μ) (b : E) (c : ℝ) :
    MemLp (fun σ => c * (⟪b, σ⟫ - ⟪b, b⟫)) 2 μ :=
  ((hμ.const_inner b).sub (memLp_const _)).const_mul c

/-- The function `c (⟪b, σ⟫ - ⟪b, b⟫)` is centred if `b` is the barycenter. -/
theorem integral_const_mul_inner_sub_self [CompleteSpace E]
    (hμ : Integrable (fun σ : E => σ) μ) {b : E} (hb : ∫ σ, σ ∂μ = b) (c : ℝ) :
    ∫ σ, c * (⟪b, σ⟫ - ⟪b, b⟫) ∂μ = 0 := by
  rw [integral_const_mul, integral_sub (hμ.const_inner b) (integrable_const _),
    integral_inner hμ, hb, integral_const, probReal_univ, one_smul, sub_self, mul_zero]

end MeasureTheory
