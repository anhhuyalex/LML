/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.Probability.Distributions.Gaussian.Pi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Linear forms of an i.i.d. standard Gaussian vector

For `g` with i.i.d. `𝒩(0, 1)` coordinates indexed by a finite type `κ`
(`Measure.pi fun _ : κ => gaussianReal 0 1`), the linear forms `a ⬝ᵥ g` are centered with
covariance `𝔼[(a ⬝ᵥ g)(b ⬝ᵥ g)] = a ⬝ᵥ b`.  This is the covariance of `stdGaussian`
(`covarianceBilin_stdGaussian`) transported along
`TauCeti.Probability.measurePreserving_ofLp_stdGaussian`.  It is the Gaussian-field
covariance used for the pure `p`-spin Hamiltonians of
`SpinGlasses/Panchenko/Foundations/MixedPSpin.lean`, with `κ = (Fin p → ι)`.

The coordinate-free statements, for `stdGaussian E` on a finite-dimensional real inner product
space and the linear forms `x ↦ ⟪a, x⟫`, include the exponential and `cosh` moments.
-/

@[expose] public section

open MeasureTheory
open TauCeti.Probability (measurePreserving_ofLp_stdGaussian)
open scoped Matrix ENNReal NNReal

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Covariance of linear forms of a standard Gaussian vector:**
`𝔼[⟪a, x⟫ ⟪b, x⟫] = ⟪a, b⟫`. -/
theorem integral_inner_mul_inner_stdGaussian (a b : E) :
    ∫ x, inner ℝ a x * inner ℝ b x ∂(stdGaussian E) = inner ℝ a b := by
  have hmem : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have h := covarianceBilin_apply hmem a b
  have h0 : ∫ x, id x ∂(stdGaussian E) = 0 := integral_id_stdGaussian
  rw [h0, covarianceBilin_stdGaussian] at h
  simp only [sub_zero] at h
  rw [innerSL_apply_apply] at h
  exact h.symm

/-- **Second moments of affine images of a standard Gaussian vector:**
`𝔼 ⟪c + T x, d + U x⟫ = ⟪c, d⟫ + tr (T† U)`. -/
theorem integral_inner_add_apply_add_apply_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c d : F) (T U : E →L[ℝ] F) :
    ∫ x, inner ℝ (c + T x) (d + U x) ∂(stdGaussian E) =
      inner ℝ c d +
        LinearMap.trace ℝ E (ContinuousLinearMap.adjoint T ∘L U : E →L[ℝ] E) := by
  have hid : MemLp (fun x : E => x) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hL (V : E →L[ℝ] F) : MemLp (fun x => V x) 2 (stdGaussian E) := V.comp_memLp' hid
  have hi (V : E →L[ℝ] F) : Integrable (fun x => V x) (stdGaussian E) :=
    (hL V).integrable one_le_two
  have h0 (V : E →L[ℝ] F) (e : F) : ∫ x, inner ℝ e (V x) ∂(stdGaussian E) = 0 := by
    rw [integral_inner (hi V), V.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_stdGaussian, map_zero, inner_zero_right]
  set b := stdOrthonormalBasis ℝ F
  have hcross : ∫ x, inner ℝ (T x) (U x) ∂(stdGaussian E) =
      LinearMap.trace ℝ E (ContinuousLinearMap.adjoint T ∘L U : E →L[ℝ] E) := by
    have e (x : E) : inner ℝ (T x) (U x) = ∑ i, inner ℝ (ContinuousLinearMap.adjoint T (b i)) x *
        inner ℝ (ContinuousLinearMap.adjoint U (b i)) x := by
      rw [← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (T x)]
    have hint (i) : Integrable (fun x => inner ℝ (ContinuousLinearMap.adjoint T (b i)) x *
        inner ℝ (ContinuousLinearMap.adjoint U (b i)) x) (stdGaussian E) :=
      MemLp.integrable_mul (hid.const_inner _) (hid.const_inner _)
    simp only [e]
    rw [integral_finsetSum _ fun i _ => hint i]
    simp only [integral_inner_mul_inner_stdGaussian]
    change _ = LinearMap.trace ℝ E
      ((ContinuousLinearMap.adjoint T : F →ₗ[ℝ] E) ∘ₗ (U : E →ₗ[ℝ] F))
    rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hTU : Integrable (fun x => inner ℝ (T x) (U x)) (stdGaussian E) :=
    ((hL T).norm.integrable_mul (hL U).norm).mono' (by fun_prop)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have h1 : Integrable (fun x => inner ℝ c (U x)) (stdGaussian E) := (hi U).const_inner c
  have h2 : Integrable (fun x => inner ℝ d (T x)) (stdGaussian E) := (hi T).const_inner d
  have e (x : E) : inner ℝ (c + T x) (d + U x) =
      inner ℝ c d + inner ℝ c (U x) + (inner ℝ d (T x) + inner ℝ (T x) (U x)) := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm d (T x)]
  simp only [e]
  have h3 : Integrable (fun x => inner ℝ c d + inner ℝ c (U x)) (stdGaussian E) :=
    (integrable_const _).add h1
  have h4 : Integrable (fun x => inner ℝ d (T x) + inner ℝ (T x) (U x)) (stdGaussian E) :=
    h2.add hTU
  rw [integral_add h3 h4, integral_add (integrable_const _) h1, integral_add h2 hTU, h0, h0, hcross]
  simp

/-- The exponential of a linear form of a standard Gaussian vector is integrable. -/
theorem integrable_exp_inner_stdGaussian (a : E) :
    Integrable (fun x : E => Real.exp (inner ℝ a x)) (stdGaussian E) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := ‖a‖₊ ^ 2) 1
  rw [← TauCeti.Probability.map_inner_stdGaussian a] at h
  have h' := (integrable_map_measure (by fun_prop) (by fun_prop)).1 h
  simpa only [Function.comp_def, one_mul, real_inner_comm a] using h'

/-- **Exponential moment of a linear form:** `𝔼 exp ⟪a, x⟫ = exp (‖a‖² / 2)`. -/
theorem integral_exp_inner_stdGaussian (a : E) :
    ∫ x, Real.exp (inner ℝ a x) ∂(stdGaussian E) = Real.exp (‖a‖ ^ 2 / 2) := by
  have h := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := ‖a‖₊ ^ 2)) 1
  rw [mgf, ← TauCeti.Probability.map_inner_stdGaussian a,
    integral_map (by fun_prop) (by fun_prop)] at h
  simpa [real_inner_comm a] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product of two Wick exponentials is a multiple of the exponential of one linear form. -/
theorem wickExp_mul_wickExp (a b x : E) :
    Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2) * Real.exp (inner ℝ b x - ‖b‖ ^ 2 / 2) =
      Real.exp (inner ℝ (a + b) x) * Real.exp (-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
  rw [← Real.exp_add, ← Real.exp_add, inner_add_left]
  ring_nf

/-- The product of two Wick exponentials is integrable. -/
theorem integrable_wickExp_mul_wickExp_stdGaussian (a b : E) :
    Integrable (fun x => Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2) *
      Real.exp (inner ℝ b x - ‖b‖ ^ 2 / 2)) (stdGaussian E) := by
  simp_rw [wickExp_mul_wickExp]
  exact (integrable_exp_inner_stdGaussian (a + b)).mul_const _

/-- **Product of two Wick exponentials:**
`𝔼 [exp (⟪a, x⟫ - ‖a‖² / 2) * exp (⟪b, x⟫ - ‖b‖² / 2)] = exp ⟪a, b⟫`. -/
theorem integral_wickExp_mul_wickExp_stdGaussian (a b : E) :
    ∫ x, Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2) * Real.exp (inner ℝ b x - ‖b‖ ^ 2 / 2)
      ∂(stdGaussian E) = Real.exp (inner ℝ a b) := by
  simp_rw [wickExp_mul_wickExp]
  rw [integral_mul_const, integral_exp_inner_stdGaussian, ← Real.exp_add, norm_add_sq_real]
  ring_nf

/-- **The `L²` distance of two Wick exponentials** (Krzakala--Zdeborová, Eq. (9.11)):
`𝔼 (exp (⟪a, x⟫ - ‖a‖² / 2) - exp (⟪b, x⟫ - ‖b‖² / 2))²
  = exp ‖a‖² - 2 exp ⟪a, b⟫ + exp ‖b‖²`. -/
theorem integral_sq_wickExp_sub_wickExp_stdGaussian (a b : E) :
    ∫ x, (Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2) - Real.exp (inner ℝ b x - ‖b‖ ^ 2 / 2)) ^ 2
      ∂(stdGaussian E) =
      Real.exp (‖a‖ ^ 2) - 2 * Real.exp (inner ℝ a b) + Real.exp (‖b‖ ^ 2) := by
  have hi := integrable_wickExp_mul_wickExp_stdGaussian (E := E)
  have hsq (u v : ℝ) : (u - v) ^ 2 = u * u - 2 * (u * v) + v * v := by ring
  simp_rw [hsq]
  rw [integral_add ?_ (hi b b), integral_sub (hi a a) ((hi a b).const_mul 2), integral_const_mul,
    integral_wickExp_mul_wickExp_stdGaussian, integral_wickExp_mul_wickExp_stdGaussian,
    integral_wickExp_mul_wickExp_stdGaussian, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact (hi a a).sub ((hi a b).const_mul 2)

/-- `cosh (⟪a, x⟫ + m)` is integrable for a standard Gaussian vector. -/
theorem integrable_cosh_inner_add_stdGaussian (a : E) (m : ℝ) :
    Integrable (fun x : E => Real.cosh (inner ℝ a x + m)) (stdGaussian E) := by
  have h := (((integrable_exp_inner_stdGaussian a).mul_const (Real.exp m)).add
    ((integrable_exp_inner_stdGaussian (-a)).mul_const (Real.exp (-m)))).div_const 2
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.cosh_eq, inner_neg_left, neg_add, Real.exp_add]

/-- `𝔼 cosh (⟪a, x⟫ + m) = cosh m · exp (‖a‖² / 2)` for a standard Gaussian vector. -/
theorem integral_cosh_inner_add_stdGaussian (a : E) (m : ℝ) :
    ∫ x, Real.cosh (inner ℝ a x + m) ∂(stdGaussian E) =
      Real.cosh m * Real.exp (‖a‖ ^ 2 / 2) := by
  have e : (fun x : E => Real.cosh (inner ℝ a x + m)) = fun x =>
      (Real.exp (inner ℝ a x) * Real.exp m + Real.exp (inner ℝ (-a) x) * Real.exp (-m)) / 2 := by
    funext x
    simp only [Real.cosh_eq, inner_neg_left, neg_add, Real.exp_add]
  rw [e, integral_div, integral_add ((integrable_exp_inner_stdGaussian a).mul_const _)
    ((integrable_exp_inner_stdGaussian (-a)).mul_const _), integral_mul_const,
    integral_mul_const, integral_exp_inner_stdGaussian, integral_exp_inner_stdGaussian,
    norm_neg, Real.cosh_eq]
  ring

end StdGaussian

/-- The linear form `g ↦ a ⬝ᵥ g` of i.i.d. standard Gaussians is the inner product with the
Euclidean vector `a`, after pushing the product measure to `stdGaussian`. -/
private lemma dotProduct_eq_inner (a g : κ → ℝ) :
    a ⬝ᵥ g = inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 g) := by
  simp [dotProduct, PiLp.inner_apply, mul_comm]

/-- **Covariance of linear forms of i.i.d. standard Gaussians:**
`𝔼[(a ⬝ᵥ g)(b ⬝ᵥ g)] = a ⬝ᵥ b`. -/
theorem integral_dotProduct_mul_dotProduct_pi_gaussianReal (a b : κ → ℝ) :
    ∫ g : κ → ℝ, (a ⬝ᵥ g) * (b ⬝ᵥ g) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = a ⬝ᵥ b := by
  rw [← measurePreserving_ofLp_stdGaussian.map_eq, integral_map (by fun_prop) (by fun_prop)]
  simp only [dotProduct_eq_inner a, dotProduct_eq_inner b, WithLp.toLp_ofLp]
  exact integral_inner_mul_inner_stdGaussian _ _

/-- Linear forms of i.i.d. standard Gaussians are centered. -/
theorem integral_dotProduct_pi_gaussianReal (a : κ → ℝ) :
    ∫ g : κ → ℝ, a ⬝ᵥ g ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = 0 := by
  rw [← measurePreserving_ofLp_stdGaussian.map_eq, integral_map (by fun_prop) (by fun_prop)]
  simp only [dotProduct_eq_inner a, WithLp.toLp_ofLp]
  exact integral_strongDual_stdGaussian (innerSL ℝ (WithLp.toLp 2 a))

/-- Linear forms of i.i.d. standard Gaussians are square-integrable. -/
theorem memLp_dotProduct_pi_gaussianReal (a : κ → ℝ) :
    MemLp (fun g : κ → ℝ => a ⬝ᵥ g) 2 (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  rw [← measurePreserving_ofLp_stdGaussian.map_eq]
  refine (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ?_
  simp only [Function.comp_def, dotProduct_eq_inner a]
  exact IsGaussian.memLp_dual _ (innerSL ℝ (WithLp.toLp 2 a)) 2 (by simp)

/-- A linear form `∑ k, g k * a k` is the dot product `a ⬝ᵥ g`. -/
theorem sum_mul_comm_eq_dotProduct (a g : κ → ℝ) : ∑ k, g k * a k = a ⬝ᵥ g :=
  dotProduct_comm g a

/-- **Covariance of two normalized Gaussian linear forms.**  For arbitrary coefficient vectors on
any finite index type and `n ≥ 0`,
`𝔼[(β/√n ∑ k, g k * a k)(β/√n ∑ k, g k * b k)] = n⁻¹ β² (a ⬝ᵥ b)`. -/
theorem integral_normalized_gaussian_linear_form_mul (n β : ℝ) (hn : 0 ≤ n) (a b : κ → ℝ) :
    ∫ g : κ → ℝ,
      ((Real.sqrt n)⁻¹ * β * ∑ k, g k * a k) *
        ((Real.sqrt n)⁻¹ * β * ∑ k, g k * b k)
      ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      n⁻¹ * β ^ 2 * (a ⬝ᵥ b) := by
  have hc (u v : ℝ) : ((Real.sqrt n)⁻¹ * β * u) * ((Real.sqrt n)⁻¹ * β * v) =
      n⁻¹ * β ^ 2 * (u * v) := by
    rw [← Real.inv_sqrt_mul_self hn]
    ring
  simp_rw [sum_mul_comm_eq_dotProduct, hc]
  rw [integral_const_mul, integral_dotProduct_mul_dotProduct_pi_gaussianReal]

/-- Product of two linear forms of i.i.d. standard Gaussians is integrable. -/
theorem integrable_dotProduct_mul_dotProduct_pi_gaussianReal (a b : κ → ℝ) :
    Integrable (fun g : κ → ℝ => (a ⬝ᵥ g) * (b ⬝ᵥ g))
      (Measure.pi fun _ : κ => gaussianReal 0 1) :=
  (memLp_dotProduct_pi_gaussianReal a).integrable_mul (memLp_dotProduct_pi_gaussianReal b)

end ProbabilityTheory

