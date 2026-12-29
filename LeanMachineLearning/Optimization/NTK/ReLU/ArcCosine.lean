/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.ReLU.ChoSaul
import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.EuclideanLin
public import LeanMachineLearning.Optimization.Renormalization.Activation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Cho-Saul / Arc-Cosine Kernel for ReLU (Proposition 2.5)

Bivariate Gaussian expectations of the ReLU and its weak derivative.  For a centred bivariate
Gaussian `(h^α, h^β)` with covariance `[[Φαα, Φαβ], [Φαβ, Φββ]]` and correlation `ρ`:

* `NTK.expected_reluIndicator_mul_reluIndicator_bivariate` :
  `E[1{h^α>0} 1{h^β>0}] = 1/4 + arcsin ρ / (2π)`.
* `NTK.expected_relu_mul_relu_bivariate` :
  `E[relu h^α · relu h^β] = (√(ΦααΦββ)/(2π)) (√(1-ρ²) + ρ(π/2 + arcsin ρ))`.
* `NTK.expected_reluIndicator_mul_reluIndicator_eq_halfspace_sector` : the same orthant probability
  in terms of the inner product of two unit vectors, used by `NTK.ReLU.ClosedForm`.

The reduction proceeds by positive homogeneity to standardized variables, a Cholesky reduction,
and polar-coordinate evaluation (`NTK.ReLU.ChoSaul`).
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Matrix Complex
open scoped BigOperators MatrixOrder RealInnerProductSpace Kronecker ENNReal

namespace NTK

open NeuralNetwork (relu continuous_relu threshold)

variable {d n m : ℕ}

/-! ## Cho-Saul / Arc-Cosine Kernel for ReLU (Proposition 2.5) -/

attribute [simp] NeuralNetwork.relu_def

/-! ### 2×2 Covariance and Correlation Geometry -/

/-- Positive semidefiniteness of the standardized 2×2 correlation matrix `!![1, ρ; ρ, 1]` for
`|ρ| ≤ 1`. -/
lemma corrMatrix2x2_posSemidef {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) :
    (show Matrix (Fin 2) (Fin 2) ℝ from !![1, ρ; ρ, 1]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [star_trivial]
    have h : x ⬝ᵥ !![1, ρ; ρ, 1] *ᵥ x = (x 0) ^ 2 + 2 * ρ * (x 0) * (x 1) + (x 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [h]
    have h_sq : (x 0) ^ 2 + 2 * ρ * (x 0) * (x 1) + (x 1) ^ 2 =
        (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * (x 1) ^ 2 := by ring
    rw [h_sq]
    rcases hρ with ⟨h_ge, h_le⟩
    have h_diff : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    positivity

/-- For any positive-semidefinite 2×2 covariance matrix, the Pearson correlation coefficient
`ρ = Φαβ / √(Φαα * Φββ)` lies in `[-1, 1]`. No positivity of the diagonal is needed: positive
semidefiniteness gives `Φαβ² ≤ Φαα Φββ`, and when `Φαα Φββ = 0` the quotient is `0`
(`x / 0 = 0`). -/
lemma pearsonRho_mem_Icc
    (Φαα Φββ Φαβ : ℝ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    Φαβ / Real.sqrt (Φαα * Φββ) ∈ Set.Icc (-1) 1 := by
  have hq : ∀ x y : ℝ, 0 ≤ Φαα * x ^ 2 + 2 * Φαβ * x * y + Φββ * y ^ 2 := fun x y => by
    have h := hSigma.dotProduct_mulVec_nonneg ![x, y]
    simp only [star_trivial] at h
    have h_eval : (![x, y] : Fin 2 → ℝ) ⬝ᵥ
        (!![Φαα, Φαβ; Φαβ, Φββ] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![x, y] =
        Φαα * x ^ 2 + 2 * Φαβ * x * y + Φββ * y ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rwa [h_eval] at h
  have ha : 0 ≤ Φαα := by simpa using hq 1 0
  have hc : 0 ≤ Φββ := by simpa using hq 0 1
  have h_sq : Φαβ ^ 2 ≤ Φαα * Φββ := by
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h1 := hq (-Φαβ) Φαα
    have h2 := hq Φββ (-Φαβ)
    have ha0 : Φαα = 0 := by nlinarith
    have hc0 : Φββ = 0 := by nlinarith
    have h3 := hq 1 (-Φαβ)
    subst ha0 hc0
    nlinarith
  rcases (Real.sqrt_nonneg (Φαα * Φββ)).eq_or_lt with h0 | h_sqrt_pos
  · rw [← h0, div_zero]
    constructor <;> norm_num
  have h_abs : |Φαβ| ≤ Real.sqrt (Φαα * Φββ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h_sq
  constructor
  · rw [le_div_iff₀ h_sqrt_pos]
    have := neg_le_of_abs_le h_abs
    linarith
  · rw [div_le_iff₀ h_sqrt_pos, one_mul]
    exact le_of_abs_le h_abs

-- Diagonal scaling recovers an off-diagonal covariance entry from its correlation coefficient.
private lemma diagonal_scale_offDiagonal_eq (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt a * (x / Real.sqrt (a * b)) * Real.sqrt b = x := by
  have hab : 0 < a * b := mul_pos ha hb
  have h_sqrt_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  have h_sqrt_mul : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul (le_of_lt ha)]
  calc
    Real.sqrt a * (x / Real.sqrt (a * b)) * Real.sqrt b =
        (Real.sqrt a * Real.sqrt b) * (x / Real.sqrt (a * b)) := by ring
    _ = Real.sqrt (a * b) * (x / Real.sqrt (a * b)) := by rw [h_sqrt_mul]
    _ = x := mul_div_cancel₀ x h_sqrt_ne

/-- Scaling identity: congruent transformation of the standardized correlation matrix by diagonal
standard deviations
recovers the unstandardized 2x2 covariance matrix `!![Φαα, Φαβ; Φαβ, Φββ]`. -/
lemma diagScale2x2_mul_corr_mul_diagScale
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ) :
    diagonal ![Real.sqrt Φαα, Real.sqrt Φββ] *
        !![1, Φαβ / Real.sqrt (Φαα * Φββ); Φαβ / Real.sqrt (Φαα * Φββ), 1] *
      (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ])ᵀ = !![Φαα, Φαβ; Φαβ, Φββ] := by
  have h := diagonal_scale_offDiagonal_eq Φαα Φββ Φαβ hΦαα hΦββ
  rw [diagonal_transpose]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j
  · simp [hΦαα.le]
  · simpa using h
  · rw [mul_comm, mul_comm (Real.sqrt Φαα), ← mul_assoc] at h
    simpa using h
  · simp [hΦββ.le]

/-- Pullback of the ReLU product under diagonal scaling:
`relu (D z)₀ * relu (D z)₁ = √(Φαα * Φββ) * (relu z₀ * relu z₁)`. -/
lemma relu_mul_relu_toEuclideanCLM_diagScale
    (Φαα Φββ : ℝ) (hΦαα : 0 ≤ Φαα)
    (z : EuclideanSpace ℝ (Fin 2)) :
    relu ((toEuclideanCLM (𝕜 := ℝ) (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]) z).ofLp 0) *
      relu ((toEuclideanCLM (𝕜 := ℝ) (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]) z).ofLp 1) =
      Real.sqrt (Φαα * Φββ) * (relu (z.ofLp 0) * relu (z.ofLp 1)) := by
  rw [ofLp_toEuclideanCLM, mulVec_diagonal, mulVec_diagonal]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [relu_pos_mul _ _ (Real.sqrt_nonneg _), relu_pos_mul _ _ (Real.sqrt_nonneg _),
    Real.sqrt_mul hΦαα]
  ring

/-- Pullback of the ReLU indicator product under diagonal scaling:
positive multipliers leave signs invariant, so
`threshold (D z)₀ * threshold (D z)₁ = threshold z₀ * threshold z₁`. -/
lemma reluIndicator_mul_reluIndicator_toEuclideanCLM_diagScale
    (Φαα Φββ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    threshold ((toEuclideanCLM (𝕜 := ℝ) (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]) z).ofLp 0) *
      threshold ((toEuclideanCLM (𝕜 := ℝ) (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]) z).ofLp 1) =
      threshold (z.ofLp 0) * threshold (z.ofLp 1) := by
  rw [ofLp_toEuclideanCLM, mulVec_diagonal, mulVec_diagonal]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [reluIndicator_pos_mul _ _ (Real.sqrt_pos.2 hΦαα),
    reluIndicator_pos_mul _ _ (Real.sqrt_pos.2 hΦββ)]

/-! ### Trigonometric Conversion -/

/-- Trigonometric bridge connecting the Cho-Saul derivative orthant probability to the
complementary arccosine form `(π - arccos ρ) / (2π)`. -/
lemma div_two_pi_pi_sub_arccos_eq_arcsin (ρ : ℝ) :
    (Real.pi - Real.arccos ρ) / (2 * Real.pi) = 1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin ρ := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Cholesky factorization of the 2x2 correlation matrix: `L * Lᵀ = !![1, ρ; ρ, 1]`. -/
lemma cholesky2x2_mul_transpose (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    !![1, 0; ρ, Real.sqrt (1 - ρ ^ 2)] * !![1, 0; ρ, Real.sqrt (1 - ρ ^ 2)]ᵀ =
      !![1, ρ; ρ, 1] := by
  have h_diff : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.sq_sqrt h_diff]

/-- Pushforward of the standard bivariate normal distribution under the lower-triangular Cholesky
factor `L_ρ = !![1, 0; ρ, √(1 - ρ²)]` yields the standardized correlation normal `𝒩(0, R_ρ)`. -/
lemma map_cholesky2x2_stdGaussian (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    Measure.map (toEuclideanCLM (𝕜 := ℝ) !![1, 0; ρ, Real.sqrt (1 - ρ ^ 2)])
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      multivariateGaussian 0 !![1, ρ; ρ, 1] := by
  rw [← cholesky2x2_mul_transpose ρ hρ]
  exact Matrix.map_toEuclideanLin_stdGaussian _

/-! ### Step 1: Reduction to Standardized Variables via Positive Homogeneity -/

/-- Scaling of bivariate Gaussian distributions: pushforward of the standardized bivariate normal
under the diagonal standard deviation scaling yields the unstandardized bivariate normal (Step 1).
-/
lemma map_diagScale2x2_multivariateGaussian
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    Measure.map (toEuclideanCLM (𝕜 := ℝ) (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]))
        (multivariateGaussian 0
          !![1, Φαβ / Real.sqrt (Φαα * Φββ); Φαβ / Real.sqrt (Φαα * Φββ), 1]) =
      multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ] := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    (corrMatrix2x2_posSemidef (pearsonRho_mem_Icc Φαα Φββ Φαβ hSigma))
    (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]) 0
  rw [diagScale2x2_mul_corr_mul_diagScale Φαα Φββ Φαβ hΦαα hΦββ, map_zero, add_zero] at h
  simp only [add_zero] at h
  exact h

/-- Change-of-variables skeleton shared by `expected_relu_mul_relu_eq_scale_mul_standardized` and
`expected_reluIndicator_mul_reluIndicator_eq_standardized`: both pull an integral against
`multivariateGaussian 0 !![Φαα,Φαβ;Φαβ,Φββ]` back, through the diagonal scaling map
`D = diagonal ![√Φαα, √Φββ]`, to the same integral against the standardized correlation measure
`multivariateGaussian 0 !![1,ρ;ρ,1]`. They differ only in the integrand `g` and how it transforms
under the pullback (`hpullback`) — a `√(ΦααΦββ)` factor for the ReLU product, none for the
sign-invariant indicator product — so that single difference is exposed as the `c` parameter. -/
private lemma integral_multivariateGaussian_eq_const_mul_integral_of_diagScale_pullback
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg_meas : Measurable g) (c : ℝ)
    (hpullback : ∀ z : EuclideanSpace ℝ (Fin 2),
      g (toEuclideanCLM (𝕜 := ℝ)
        (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ]) z) = c * g z) :
    ∫ z : EuclideanSpace ℝ (Fin 2), g z ∂(multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ]) =
      c * ∫ z : EuclideanSpace ℝ (Fin 2), g z ∂(multivariateGaussian 0
        !![1, Φαβ / Real.sqrt (Φαα * Φββ); Φαβ / Real.sqrt (Φαα * Φββ), 1]) := by
  set ρ := Φαβ / Real.sqrt (Φαα * Φββ)
  let D := (diagonal ![Real.sqrt Φαα, Real.sqrt Φββ])
  have hmap := map_diagScale2x2_multivariateGaussian Φαα Φββ Φαβ hΦαα hΦββ hSigma
  rw [← hmap]
  rw [integral_map (toEuclideanCLM (𝕜 := ℝ) D).continuous.measurable.aemeasurable
    hg_meas.aestronglyMeasurable]
  have h_comp : g ∘ (toEuclideanCLM (𝕜 := ℝ) D) = fun z => c * g z := funext hpullback
  change ∫ z, (g ∘ (toEuclideanCLM (𝕜 := ℝ) D)) z ∂(multivariateGaussian 0 !![1, ρ; ρ, 1]) = _
  rw [h_comp]
  exact integral_const_mul c g

/--
Informal proof of Step 1 for ReLU products:
By positive homogeneity `relu (c * u) = c * relu u` for `c ≥ 0`, scaling the centered Gaussian
vector `(h^α, h^β) ~ 𝒩(0, Σ)` by diagonal factors `1/√(Φαα)` and `1/√(Φββ)` produces a standard
bivariate normal vector `(z₁, z₂) ~ 𝒩(0, R_ρ)` where `R_ρ = !![1, ρ; ρ, 1]`.
Linearity of expectation pulls out the factor `√(Φαα * Φββ)`.
-/
lemma expected_relu_mul_relu_eq_scale_mul_standardized
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    ∫ z : EuclideanSpace ℝ (Fin 2), relu (z.ofLp 0) * relu (z.ofLp 1)
      ∂(multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ]) =
      Real.sqrt (Φαα * Φββ) *
        ∫ z : EuclideanSpace ℝ (Fin 2), relu (z.ofLp 0) * relu (z.ofLp 1)
          ∂(multivariateGaussian 0
          !![1, Φαβ / Real.sqrt (Φαα * Φββ); Φαβ / Real.sqrt (Φαα * Φββ), 1]) := by
  exact integral_multivariateGaussian_eq_const_mul_integral_of_diagScale_pullback Φαα Φββ Φαβ
    hΦαα hΦββ hSigma (fun z => relu (z.ofLp 0) * relu (z.ofLp 1))
    ((continuous_relu.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).mul
      (continuous_relu.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable
    (Real.sqrt (Φαα * Φββ))
    (relu_mul_relu_toEuclideanCLM_diagScale Φαα Φββ (le_of_lt hΦαα))

/--
Informal proof of Step 1 for derivative products:
Because scaling by positive constants `√(Φαα), √(Φββ) > 0` leaves signs invariant
(`threshold (c * u) = threshold u`), the expected derivative product reduces identically
to the standardized orthant probability `p(ρ) = 𝔼_{(z₁, z₂)}[1[z₁ ≥ 0] 1[z₂ ≥ 0]]`.
-/
lemma expected_reluIndicator_mul_reluIndicator_eq_standardized
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) * threshold (z.ofLp 1)
      ∂(multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ]) =
      ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) * threshold (z.ofLp 1)
        ∂(multivariateGaussian 0
          !![1, Φαβ / Real.sqrt (Φαα * Φββ); Φαβ / Real.sqrt (Φαα * Φββ), 1]) := by
  have h := integral_multivariateGaussian_eq_const_mul_integral_of_diagScale_pullback Φαα Φββ Φαβ
    hΦαα hΦββ hSigma (fun z => threshold (z.ofLp 0) * threshold (z.ofLp 1))
    ((NeuralNetwork.measurable_threshold.comp (EuclideanSpace.proj (0 : Fin 2)).measurable).mul
      (NeuralNetwork.measurable_threshold.comp (EuclideanSpace.proj (1 : Fin 2)).measurable)) 1
    (fun z => by
      simpa using reluIndicator_mul_reluIndicator_toEuclideanCLM_diagScale Φαα Φββ hΦαα hΦββ z)
  simpa using h

/-! ### Steps 2–3: Cholesky Reduction and Polar-Coordinate Evaluation -/

/-- Pull a correlated standard Gaussian integral back to independent Gaussian coordinates.
The Cholesky factor has rows `(1, 0)` and
`(cos (arccos ρ), sin (arccos ρ))`. -/
private lemma integral_corrGaussian_eq_angle
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), f (z.ofLp 0) * g (z.ofLp 1)
      ∂(multivariateGaussian 0 !![1, ρ; ρ, 1]) =
    ∫ z : EuclideanSpace ℝ (Fin 2), f (z.ofLp 0) *
        g (Real.cos (Real.arccos ρ) * z.ofLp 0 +
          Real.sin (Real.arccos ρ) * z.ofLp 1)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; ρ, Real.sqrt (1 - ρ ^ 2)]
  have hmap := map_cholesky2x2_stdGaussian ρ hρ
  rw [← hmap]
  have hint : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 2) => f (z.ofLp 0) * g (z.ofLp 1))
      (Measure.map (toEuclideanCLM (𝕜 := ℝ) L)
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))) :=
    (((hf.comp (EuclideanSpace.proj (0 : Fin 2)).measurable).mul
      (hg.comp (EuclideanSpace.proj (1 : Fin
          2)).measurable)).stronglyMeasurable).aestronglyMeasurable
  rw [integral_map (toEuclideanCLM (𝕜 := ℝ) L).continuous.measurable.aemeasurable hint]
  change ∫ z : EuclideanSpace ℝ (Fin 2),
      f ((toEuclideanCLM (𝕜 := ℝ) L z).ofLp 0) *
        g ((toEuclideanCLM (𝕜 := ℝ) L z).ofLp 1)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = _
  congr 1 with z
  have hz := ofLp_toEuclideanCLM L z
  have hz0 : (toEuclideanCLM (𝕜 := ℝ) L z).ofLp 0 = z.ofLp 0 := by
    rw [hz]
    simp [L, mulVec, dotProduct, Fin.sum_univ_two]
  have hz1 : (toEuclideanCLM (𝕜 := ℝ) L z).ofLp 1 =
      ρ * z.ofLp 0 + Real.sqrt (1 - ρ ^ 2) * z.ofLp 1 := by
    rw [hz]
    simp [L, mulVec, dotProduct, Fin.sum_univ_two]
  have htheta0 : 0 ≤ Real.arccos ρ := Real.arccos_nonneg ρ
  have hthetapi : Real.arccos ρ ≤ Real.pi := Real.arccos_le_pi ρ
  have hcos : Real.cos (Real.arccos ρ) = ρ := Real.cos_arccos hρ.1 hρ.2
  have hsin : Real.sin (Real.arccos ρ) = Real.sqrt (1 - ρ ^ 2) :=
    Real.sin_eq_sqrt_one_sub_cos_sq htheta0 hthetapi |>.trans (by rw [hcos])
  rw [hz0, hz1, hcos, hsin]

/-- The derivative kernel is the angular size of the intersection of two half-planes. -/
lemma expected_reluIndicator_mul_reluIndicator_eq_halfspace_sector
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) * threshold (z.ofLp 1)
      ∂(multivariateGaussian 0 !![1, ρ; ρ, 1]) =
      (Real.pi - Real.arccos ρ) / (2 * Real.pi) := by
  calc
    _ = ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) *
          threshold (Real.cos (Real.arccos ρ) * z.ofLp 0 +
            Real.sin (Real.arccos ρ) * z.ofLp 1)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
      integral_corrGaussian_eq_angle threshold threshold
        NeuralNetwork.measurable_threshold NeuralNetwork.measurable_threshold ρ hρ
    _ = _ := integral_stdGaussian_reluIndicator_angle (Real.arccos ρ)
      (Real.arccos_nonneg ρ) (Real.arccos_le_pi ρ)

/-- Standardized form of the Cho-Saul derivative kernel. -/
lemma expected_reluIndicator_mul_reluIndicator_standardized
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) * threshold (z.ofLp 1)
      ∂(multivariateGaussian 0 !![1, ρ; ρ, 1]) =
      1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin ρ := by
  rw [expected_reluIndicator_mul_reluIndicator_eq_halfspace_sector ρ hρ]
  exact div_two_pi_pi_sub_arccos_eq_arcsin ρ

/-- Standardized form of the Cho-Saul ReLU kernel, obtained by evaluating the same
two-dimensional Gaussian integral in polar coordinates. -/
lemma expected_relu_mul_relu_standardized
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), relu (z.ofLp 0) * relu (z.ofLp 1)
      ∂(multivariateGaussian 0 !![1, ρ; ρ, 1]) =
      (1 / (2 * Real.pi)) *
        (Real.sqrt (1 - ρ ^ 2) + ρ * (Real.pi / 2 + Real.arcsin ρ)) := by
  have htheta0 : 0 ≤ Real.arccos ρ := Real.arccos_nonneg ρ
  have hthetapi : Real.arccos ρ ≤ Real.pi := Real.arccos_le_pi ρ
  have hcos : Real.cos (Real.arccos ρ) = ρ := Real.cos_arccos hρ.1 hρ.2
  have hsin : Real.sin (Real.arccos ρ) = Real.sqrt (1 - ρ ^ 2) :=
    Real.sin_eq_sqrt_one_sub_cos_sq htheta0 hthetapi |>.trans (by rw [hcos])
  have hangle : Real.pi - Real.arccos ρ = Real.pi / 2 + Real.arcsin ρ := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  calc
    _ = ∫ z : EuclideanSpace ℝ (Fin 2), relu (z.ofLp 0) *
          relu (Real.cos (Real.arccos ρ) * z.ofLp 0 +
            Real.sin (Real.arccos ρ) * z.ofLp 1)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
      integral_corrGaussian_eq_angle relu relu
        continuous_relu.measurable continuous_relu.measurable ρ hρ
    _ = (Real.sin (Real.arccos ρ) +
          (Real.pi - Real.arccos ρ) * Real.cos (Real.arccos ρ)) /
          (2 * Real.pi) :=
      integral_stdGaussian_relu_angle (Real.arccos ρ) htheta0 hthetapi
    _ = _ := by
      rw [hcos, hsin, hangle]
      ring

/-! ### Step 4: Final Scaling Assembly -/

/-- **Proposition 2.5 (Cho-Saul / Arc-Cosine Kernel for ReLU Derivative - 1st order / Derivative
Kernel)**:
Under centered bivariate Gaussian preactivations `(h^α, h^β) ~ 𝒩(0, Σ)` with positive diagonal
variances `Φαα, Φββ > 0` and correlation `ρ = Φαβ / √(Φαα * Φββ) ∈ [-1, 1]`, the expected product of
ReLU weak derivatives equals the orthant probability: `1/4 + (1 / (2π)) * arcsin ρ`. -/
theorem expected_reluIndicator_mul_reluIndicator_bivariate
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    ∫ z : EuclideanSpace ℝ (Fin 2), threshold (z.ofLp 0) * threshold (z.ofLp 1)
      ∂(multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ]) =
      1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin (Φαβ / Real.sqrt (Φαα * Φββ)) := by
  set ρ := Φαβ / Real.sqrt (Φαα * Φββ)
  have hρ : ρ ∈ Set.Icc (-1) 1 := pearsonRho_mem_Icc Φαα Φββ Φαβ hSigma
  rw [expected_reluIndicator_mul_reluIndicator_eq_standardized Φαα Φββ Φαβ hΦαα hΦββ hSigma]
  exact expected_reluIndicator_mul_reluIndicator_standardized ρ hρ

/-- **Proposition 2.5 (Cho-Saul / Arc-Cosine Kernel for ReLU - 0th order / NNGP Kernel)**:
Under centered bivariate Gaussian preactivations `(h^α, h^β) ~ 𝒩(0, Σ)` with positive diagonal
variances `Φαα, Φββ > 0` and correlation `ρ = Φαβ / √(Φαα * Φββ) ∈ [-1, 1]`, the expected product of
ReLU activations is `(√(Φαα * Φββ) / (2π)) * (√(1 - ρ²) + ρ * (π/2 + arcsin ρ))`. -/
theorem expected_relu_mul_relu_bivariate
    (Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    ∫ z : EuclideanSpace ℝ (Fin 2), relu (z.ofLp 0) * relu (z.ofLp 1)
      ∂(multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ]) =
      (Real.sqrt (Φαα * Φββ) / (2 * Real.pi)) *
        (Real.sqrt (1 - (Φαβ / Real.sqrt (Φαα * Φββ)) ^ 2) +
          Φαβ / Real.sqrt (Φαα * Φββ) *
            (Real.pi / 2 + Real.arcsin (Φαβ / Real.sqrt (Φαα * Φββ)))) := by
  set ρ := Φαβ / Real.sqrt (Φαα * Φββ)
  have hρ : ρ ∈ Set.Icc (-1) 1 := pearsonRho_mem_Icc Φαα Φββ Φαβ hSigma
  rw [expected_relu_mul_relu_eq_scale_mul_standardized Φαα Φββ Φαβ hΦαα hΦββ hSigma]
  rw [expected_relu_mul_relu_standardized ρ hρ]
  ring

/-- For ReLU activations, the off-diagonal bivariate limiting recurrence entry has closed form
given by the Cho-Saul / Arc-Cosine kernel (Proposition 2.5). -/
theorem limitingRecurrence_relu_bivariate
    (σw σb Φαα Φββ Φαβ : ℝ) (hΦαα : 0 < Φαα) (hΦββ : 0 < Φββ)
    (hSigma : (show Matrix (Fin 2) (Fin 2) ℝ from !![Φαα, Φαβ; Φαβ, Φββ]).PosSemidef) :
    σb ^ 2 + σw ^ 2 * (∫ z : EuclideanSpace ℝ (Fin 2),
      relu (z.ofLp 0) * relu (z.ofLp 1) ∂(multivariateGaussian 0 !![Φαα, Φαβ; Φαβ, Φββ])) =
      σb ^ 2 + σw ^ 2 * ((Real.sqrt (Φαα * Φββ) / (2 * Real.pi)) *
        (Real.sqrt (1 - (Φαβ / Real.sqrt (Φαα * Φββ)) ^ 2) +
          Φαβ / Real.sqrt (Φαα * Φββ) *
            (Real.pi / 2 + Real.arcsin (Φαβ / Real.sqrt (Φαα * Φββ))))) := by
  rw [expected_relu_mul_relu_bivariate Φαα Φββ Φαβ hΦαα hΦββ hSigma]

end NTK
