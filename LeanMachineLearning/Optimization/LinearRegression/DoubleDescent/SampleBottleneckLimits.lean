/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Deviation
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import LeanMachineLearning.ForMathlib.Topology.Order.Sandwich
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.SampleBottleneckDecomposition
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.SampleBottleneckFixedDesign
import LeanMachineLearning.Optimization.NTK.Initialization.ResidualConcentration
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LeftRightInverse
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.MulTranspose
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalProjection
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.BiasProjector
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.InverseGramTrace
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations
import LeanMachineLearning.Optimization.NTK.Initialization.GaussianConditioning
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Probabilistic limits in the sample-bottleneck regime (Milestone 7g)

Random-feature regression with `X ∈ ℝ^{m×n₀}` and `V ∈ ℝ^{n×n₀}` independent standard Gaussian
matrices (so `S = Vᵀ ∈ ℝ^{n₀×n}`), in the regime `m < min {n₀, n}`, `Z = X S`, `Z† = Zᵀ (Z Zᵀ)⁻¹`,
`M = S Z†` ([Bach, 2024]; [Hastie et al., 2022]; [Belkin et al., 2019]).

By `SampleBottleneckDecomposition.lean` the variance trace splits as
`Tr (Mᵀ M) = Tr ((X Xᵀ)⁻¹) + Tr ((Z† Z†ᵀ) (Sᵀ Pᗮ S))`, `Pᗮ = 1 - P_X`. The first term is the
inverse-Wishart trace of `Xᵀ` (`tendsto_measure_trace_inv_gram_deviation`). The second is a
Gaussian trace form in `V Pᗮ`, whose weight `Z† Z†ᵀ` depends on `V` only through `V P` and `X`;
the conditional Chebyshev bound `conditional_traceForm_chebyshev` (no basis of the null space and
no independence statement are needed) shows it is `(n₀ - m) Tr ((Z Zᵀ)⁻¹)` up to `ε₃`, and for a
fixed design `Tr ((Z Zᵀ)⁻¹)` is `Tr ((X Xᵀ)⁻¹) / ν` up to a factor `1 ± η`, `ν = n - m + 1`
(`measure_sampleTrace_mem_le`).

* `measure_sampleVariance_sandwich_le`: the non-asymptotic sandwich of the variance trace with
  an explicit failure probability.
* `tendsto_measure_sampleVariance_deviation`: **the variance trace converges in probability to
  `(γ - 1)⁻¹ + (δ - 1)⁻¹`** along `n₀ / m → γ > 1`, `n / m → δ > 1` (the `_transposed` version
  is the same statement with the feature matrix given as `V = Sᵀ`, the form in which the
  conditioning is carried out);
* `measure_sampleBias_sandwich_le`, `tendsto_measure_sampleBias_deviation`: the bias
  `‖(M X - 1) θ‖² = d + bᵀ (V Pᗮ)(V Pᗮ)ᵀ b - 2 bᵀ (V Pᗮ) θ`, `b = Z† X θ`, `d = ‖Pᗮ θ‖²`,
  converges in probability to `(1 - γ⁻¹) (δ / (δ - 1)) ‖θ‖²`: `d → (1 - γ⁻¹) ‖θ‖²`
  (Milestone 7e) and `(n₀ - m) ‖b‖² → ((γ - 1) / (δ - 1)) γ⁻¹ ‖θ‖²`, since `‖b‖²` is the fit
  energy `(X θ)ᵀ (Z Zᵀ)⁻¹ (X θ)` (`measure_sampleQuadBad_le`).
-/

@[expose]
public section

namespace LinearRegression.DoubleDescent

open MeasureTheory ProbabilityTheory Matrix NTK Filter Topology
open scoped Matrix ENNReal

/-- The law of an `m × n` matrix with independent standard Gaussian entries. -/
local notation "𝒢[" m ", " n "]" =>
  Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- The matrix `Z = X Vᵀ` of a pair `x = (X, V)`. -/
local notation "𝐙[" x "]" => Matrix.of (Prod.fst x) * (Matrix.of (Prod.snd x))ᵀ

/-- The projector `P` on the row space of `X`. -/
local notation "𝐏[" a "]" => gramProjector (Matrix.of a)ᵀ

/-- The vector `b = Zᵀ (Z Zᵀ)⁻¹ X θ` of a pair `x = (X, V)`. -/
local notation "𝐛[" x ", " θ "]" =>
  ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹) *ᵥ (Matrix.of (Prod.fst x) *ᵥ θ)

section Algebra

variable {m n n₀ : ℕ}

/-- Rotation of the row-space projector through `V P`: `X (V P)ᵀ = X Vᵀ`. -/
theorem mul_transpose_mul_gramProjector_transpose (X : Matrix (Fin m) (Fin n₀) ℝ)
    (V : Matrix (Fin n) (Fin n₀) ℝ) (hX : IsUnit (X * Xᵀ).det) :
    X * (V * gramProjector Xᵀ)ᵀ = X * Vᵀ := by
  rw [Matrix.transpose_mul, gramProjector_transpose, ← Matrix.mul_assoc,
    mul_gramProjector_transpose X hX]

/-- For a symmetric `N`, `Tr (B N) = ∑ᵢⱼ Bᵢⱼ Nᵢⱼ`. -/
theorem trace_mul_eq_sum_of_symm {ι : Type*} [Fintype ι] (B N : Matrix ι ι ℝ) (hN : Nᵀ = N) :
    (B * N).trace = ∑ i, ∑ j, B i j * N i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun hN j) i
  rw [Matrix.transpose_apply] at this
  rw [this]

/-- The residual trace form:
`Tr ((Z† Z†ᵀ) (Sᵀ (1 - P) S)) = ∑ᵢⱼ (Z† Z†ᵀ)ᵢⱼ ((V (1-P)) (V (1-P))ᵀ)ᵢⱼ`
for `S = Vᵀ`. -/
theorem trace_mul_residual_eq_sum (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n₀) ℝ)
    (P : Matrix (Fin n₀) (Fin n₀) ℝ) (hP : IsStarProjection P) :
    (B * ((Vᵀ)ᵀ * (1 - P) * Vᵀ)).trace =
      ∑ i, ∑ j, B i j * (((V * (1 - P)) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
        (V * (1 - P))ᵀ : Matrix (Fin n) (Fin n) ℝ) i j) := by
  have hD : IsStarProjection (1 - P) := hP.one_sub
  have hDD : (1 - P)ᵀ * (1 - P) = 1 - P := by
    rw [hD.transpose_eq]; exact ((isStarProjection_matrix_real_iff _).1 hD).2
  have hN : (V * (1 - P)) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (V * (1 - P))ᵀ =
      (Vᵀ)ᵀ * (1 - P) * Vᵀ := by
    rw [Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc V * (1 - P) * ((1 - P)ᵀ * Vᵀ) = V * ((1 - P) * (1 - P)ᵀ) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (1 - P) * Vᵀ := by
          rw [hD.transpose_eq]
          rw [show (1 - P) * (1 - P) = 1 - P by rwa [hD.transpose_eq] at hDD]
  rw [← hN]
  exact trace_mul_eq_sum_of_symm B _ (by simp [Matrix.transpose_mul, Matrix.mul_assoc])

/-- The projector on the null space of an `m × n₀` matrix `X` of rank `m` has trace `n₀ - m`. -/
private theorem trace_one_sub_gramProjector {X : Matrix (Fin m) (Fin n₀) ℝ}
    (hX : IsUnit (X * Xᵀ).det) :
    ((1 - gramProjector Xᵀ) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (1 - gramProjector Xᵀ)).trace =
      (n₀ : ℝ) - m := by
  have hDD : (1 - gramProjector Xᵀ) * (1 - gramProjector Xᵀ) = 1 - gramProjector Xᵀ :=
    ((isStarProjection_matrix_real_iff _).1 (isOrthogonalProjection_gramProjector Xᵀ).one_sub).2
  rw [Matrix.mul_one, hDD, Matrix.trace_sub, trace_gramProjector _ (by simpa using hX)]
  simp

private theorem sum_sq_one_apply :
    ∑ k : Fin n₀, ∑ l : Fin n₀, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2 = n₀ := by
  simp [Matrix.one_apply]

end Algebra


section Residual

/-! ### The Gaussian forms in the residual `V (1 - P)`

Let `P` be the projector on the row space of `X`. The three forms below depend on `V P` and `X`
through their coefficients, and on `V (1 - P)`, which is independent of `(V P, X)`. So the
conditional Chebyshev bounds apply. Off a measurable set `B` the design and `Z` have full rank and
the coefficients are bounded by `c`; the set `B` is paid for once more in each bound. -/

variable {m n n₀ : ℕ} {B : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ))} {c ε : ℝ}

private theorem measure_residualTrace_sdiff_le (hB : MeasurableSet B) (hε : 0 < ε)
    (h : ∀ x ∉ B, IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det ∧ IsUnit (𝐙[x] * (𝐙[x])ᵀ).det ∧
      ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ≤ c) :
    ((𝒢[m, n₀]).prod 𝒢[n, n₀]) ({x | ε ≤
        |((((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹) * ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)ᵀ) *
            ((Matrix.of x.2)ᵀᵀ * (1 - 𝐏[x.1]) * (Matrix.of x.2)ᵀ)).trace -
          ((n₀ : ℝ) - m) * ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace|} \ B) ≤
      ((𝒢[m, n₀]).prod 𝒢[n, n₀]) B + ENNReal.ofReal (2 * (n₀ : ℝ) * c ^ 2 / ε ^ 2) := by
  have hPs (a : Fin m → Fin n₀ → ℝ) : IsStarProjection 𝐏[a] :=
    isOrthogonalProjection_gramProjector _
  set K : Matrix (Fin n) (Fin n₀) ℝ × (Fin m → Fin n₀ → ℝ) → Matrix (Fin n) (Fin m) ℝ :=
    fun y => (Matrix.of y.2 * y.1ᵀ)ᵀ * ((Matrix.of y.2 * y.1ᵀ) * (Matrix.of y.2 * y.1ᵀ)ᵀ)⁻¹ with hK
  have hKeq (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B) :
      K (Matrix.of x.2 * 𝐏[x.1], x.1) = (𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹ := by
    simp only [hK]
    rw [mul_transpose_mul_gramProjector_transpose _ _ (h x hx).1]
  have htr (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B) :
      (((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹) * ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)ᵀ).trace =
        ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace := by
    rw [Matrix.trace_mul_comm, rightInverse_transpose_mul_self _ (h x hx).2.1]
  have hcond := conditional_traceForm_chebyshev 𝒢[m, n₀] n n₀ (fun a => 𝐏[a]) hPs
    (measurable_gramProjector (Φ := fun a => (Matrix.of a)ᵀ) (by fun_prop))
    (fun _ => (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) measurable_const (fun y => K y * (K y)ᵀ)
    (by simp only [hK]; fun_prop) hε
  refine (measure_mono fun x hx => ?_).trans
    (hcond.trans (lintegral_min_one_ofReal_le _ hB fun x hx => ?_))
  · have h1 := hx.1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rw [← trace_mul_residual_eq_sum _ _ _ (hPs x.1), hKeq x hx.2, htr x hx.2]
    rw [trace_one_sub_gramProjector (h x hx.2).1, mul_comm _ ((n₀ : ℝ) - m)]
    exact h1
  · have hF := Matrix.sum_sq_mul_transpose_le_trace_sq ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)
    have h0 : 0 ≤ (((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹) *
        ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)ᵀ).trace := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_self_mul_conjTranspose ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)).trace_nonneg
    rw [htr x hx] at hF h0
    rw [hKeq x hx, sum_sq_one_apply, mul_right_comm]
    gcongr
    exact hF.trans (pow_le_pow_left₀ h0 (h x hx).2.2 2)

private theorem measure_residualQuadForm_sdiff_le (θ : Fin n₀ → ℝ) (hB : MeasurableSet B)
    (hε : 0 < ε) (h : ∀ x ∉ B, IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det ∧
      𝐛[x, θ] ⬝ᵥ 𝐛[x, θ] ≤ c) :
    ((𝒢[m, n₀]).prod 𝒢[n, n₀]) ({x | ε ≤
        |𝐛[x, θ] ⬝ᵥ (((Matrix.of x.2 * (1 - 𝐏[x.1])) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
            (Matrix.of x.2 * (1 - 𝐏[x.1]))ᵀ) *ᵥ 𝐛[x, θ]) -
          ((n₀ : ℝ) - m) * (𝐛[x, θ] ⬝ᵥ 𝐛[x, θ])|} \ B) ≤
      ((𝒢[m, n₀]).prod 𝒢[n, n₀]) B + ENNReal.ofReal (2 * (n₀ : ℝ) * c ^ 2 / ε ^ 2) := by
  set b : Matrix (Fin n) (Fin n₀) ℝ × (Fin m → Fin n₀ → ℝ) → Fin n → ℝ := fun y =>
    ((Matrix.of y.2 * y.1ᵀ)ᵀ * ((Matrix.of y.2 * y.1ᵀ) * (Matrix.of y.2 * y.1ᵀ)ᵀ)⁻¹) *ᵥ
      (Matrix.of y.2 *ᵥ θ) with hb
  have hbm : Measurable b := Measurable.matrix_mulVec (by fun_prop)
    (Measurable.matrix_mulVec (by fun_prop) measurable_const)
  have hbeq (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B) :
      b (Matrix.of x.2 * 𝐏[x.1], x.1) = 𝐛[x, θ] := by
    simp only [hb]
    rw [mul_transpose_mul_gramProjector_transpose _ _ (h x hx).1]
  have hcond := conditional_quadForm_chebyshev 𝒢[m, n₀] n n₀ (fun a => 𝐏[a])
    (fun _ => isOrthogonalProjection_gramProjector _)
    (measurable_gramProjector (Φ := fun a => (Matrix.of a)ᵀ) (by fun_prop))
    (fun _ => (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) measurable_const b b hbm hbm hε
  refine (measure_mono fun x hx => ?_).trans
    (hcond.trans (lintegral_min_one_ofReal_le _ hB fun x hx => ?_))
  · have h1 := hx.1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rw [hbeq x hx.2, trace_one_sub_gramProjector (h x hx.2).1, mul_comm _ ((n₀ : ℝ) - m)]
    exact h1
  · have h0 : 0 ≤ 𝐛[x, θ] ⬝ᵥ 𝐛[x, θ] := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [hbeq x hx, sum_sq_one_apply]
    rw [mul_assoc 2, ← sq, mul_right_comm]
    gcongr
    exact (h x hx).2

private theorem measure_residualLinearForm_sdiff_le (θ : Fin n₀ → ℝ) (hB : MeasurableSet B)
    (hε : 0 < ε) (h : ∀ x ∉ B, IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det ∧
      𝐛[x, θ] ⬝ᵥ 𝐛[x, θ] ≤ c) :
    ((𝒢[m, n₀]).prod 𝒢[n, n₀]) ({x | ε ≤
        |𝐛[x, θ] ⬝ᵥ ((Matrix.of x.2 * (1 - 𝐏[x.1])) *ᵥ θ)|} \ B) ≤
      ((𝒢[m, n₀]).prod 𝒢[n, n₀]) B + ENNReal.ofReal (c * (θ ⬝ᵥ θ) / ε ^ 2) := by
  set b : Matrix (Fin n) (Fin n₀) ℝ × (Fin m → Fin n₀ → ℝ) → Fin n → ℝ := fun y =>
    ((Matrix.of y.2 * y.1ᵀ)ᵀ * ((Matrix.of y.2 * y.1ᵀ) * (Matrix.of y.2 * y.1ᵀ)ᵀ)⁻¹) *ᵥ
      (Matrix.of y.2 *ᵥ θ) with hb
  have hbm : Measurable b := Measurable.matrix_mulVec (by fun_prop)
    (Measurable.matrix_mulVec (by fun_prop) measurable_const)
  have hbeq (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B) :
      b (Matrix.of x.2 * 𝐏[x.1], x.1) = 𝐛[x, θ] := by
    simp only [hb]
    rw [mul_transpose_mul_gramProjector_transpose _ _ (h x hx).1]
  have hcond := conditional_linearForm_chebyshev 𝒢[m, n₀] n n₀ (fun a => 𝐏[a])
    (fun _ => isOrthogonalProjection_gramProjector _)
    (measurable_gramProjector (Φ := fun a => (Matrix.of a)ᵀ) (by fun_prop))
    (fun _ => θ) measurable_const b hbm hε
  have hθ : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (measure_mono fun x hx => ?_).trans
    (hcond.trans (lintegral_min_one_ofReal_le _ hB fun x hx => ?_))
  · have h1 := hx.1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rw [hbeq x hx.2]
    exact h1
  · rw [hbeq x hx]
    gcongr
    exact (h x hx).2

/-- The first marginal of a product with a probability measure, on any set. -/
private theorem measure_prod_preimage_fst (A : Set (Fin m → Fin n₀ → ℝ)) :
    ((𝒢[m, n₀]).prod 𝒢[n, n₀]) (Prod.fst ⁻¹' A) = 𝒢[m, n₀] A := by
  rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]

end Residual

section Variance

variable {m n n₀ : ℕ}

/-- Real arithmetic of the variance sandwich: from the three sandwiches of `T₁`, `τ` and `T₂` to
the sandwich of `T₁ + T₂`. -/
theorem variance_sandwich_arith {T₁ c₁ ε₁ τ T₂ ν η N ε₃ : ℝ} (hν : 0 < ν) (hη : 0 < η)
    (hη1 : η < 1) (hN : 0 ≤ N) (hT₁ : |T₁ - c₁| < ε₁) (hτlo : T₁ / (ν * (1 + η)) ≤ τ)
    (hτhi : τ ≤ T₁ / (ν * (1 - η))) (hT₂ : |T₂ - N * τ| < ε₃) :
    (c₁ - ε₁) * (1 + (N / ν) / (1 + η)) - ε₃ < T₁ + T₂ ∧
      T₁ + T₂ < (c₁ + ε₁) * (1 + (N / ν) / (1 - η)) + ε₃ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hT₁
  obtain ⟨h3, h4⟩ := abs_lt.1 hT₂
  have h1η : 0 < 1 - η := by linarith
  have hfl : 0 < 1 + (N / ν) / (1 + η) := by positivity
  have hfh : 0 < 1 + (N / ν) / (1 - η) := by positivity
  constructor
  · have e : N * (T₁ / (ν * (1 + η))) = T₁ * ((N / ν) / (1 + η)) := by
      field_simp
    have h5 : N * (T₁ / (ν * (1 + η))) ≤ N * τ := mul_le_mul_of_nonneg_left hτlo hN
    have h6 : (c₁ - ε₁) * (1 + (N / ν) / (1 + η)) < T₁ * (1 + (N / ν) / (1 + η)) :=
      mul_lt_mul_of_pos_right (by linarith) hfl
    nlinarith
  · have e : N * (T₁ / (ν * (1 - η))) = T₁ * ((N / ν) / (1 - η)) := by
      field_simp
    have h5 : N * τ ≤ N * (T₁ / (ν * (1 - η))) := mul_le_mul_of_nonneg_left hτhi hN
    have h6 : T₁ * (1 + (N / ν) / (1 - η)) < (c₁ + ε₁) * (1 + (N / ν) / (1 - η)) :=
      mul_lt_mul_of_pos_right (by linarith) hfh
    nlinarith

/-- The bad event of `measure_sampleTraceBad_le` is measurable. -/
theorem measurableSet_sampleTraceBad {η : ℝ} (ν : ℝ) :
    MeasurableSet {x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) |
      0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
        ¬ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 + η)) ≤
            (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ∧
          (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ≤
            ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 - η)))} := by
  have hmT₁ : Measurable fun a : Fin m → Fin n₀ → ℝ => ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace :=
    Measurable.matrix_trace (by fun_prop)
  have hmτ : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) =>
      (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace :=
    Measurable.matrix_trace (by fun_prop)
  have hmT₁' : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) =>
      ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace := hmT₁.comp measurable_fst
  simp only [← Set.compl_ofPred, Set.ofPred_and]
  refine (measurableSet_lt measurable_const hmT₁').inter ?_
  refine MeasurableSet.compl ?_
  exact (measurableSet_le (hmT₁'.div_const _) hmτ).inter
    (measurableSet_le hmτ (hmT₁'.div_const _))

/-- **The trace sandwich fails rarely, jointly over the design and the features.** Over
`X ~ 𝒩(0,1)^{m×n₀}` and an independent `V ~ 𝒩(0,1)^{n×n₀}`, the event that `X Xᵀ` is invertible
(`Tr ((X Xᵀ)⁻¹) > 0`) but `Tr ((Z Zᵀ)⁻¹)`, `Z = X Vᵀ`, leaves
`Tr ((X Xᵀ)⁻¹) / (ν (1 ± η))` has probability at most `60 m / (η⁴ ν²)`, `ν = n - m + 1` (the
fixed-design bound `measure_sampleTrace_mem_le`, integrated over `X`). -/
theorem measure_sampleTraceBad_le (hm : 0 < m) (hmn : m ≤ n) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) :
    ((Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1))
        {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
          ¬ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (((n - m + 1 : ℕ) : ℝ) * (1 + η)) ≤
              (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ∧
            (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ≤
              ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace /
                (((n - m + 1 : ℕ) : ℝ) * (1 - η)))} ≤
      ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ((n - m + 1 : ℕ) : ℝ) ^ 2))) := by
  refine measure_prod_le_of_ae_section_le _ _ (measurableSet_sampleTraceBad _)
    (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : 0 < ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace
  · have hX : IsUnit (Matrix.of a * (Matrix.of a)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ ha.ne'
    refine le_trans (measure_mono ?_) (measure_sampleTrace_mem_le hm hmn _ hX hη hη1)
    intro V hV
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hV ⊢
    exact hV.2
  · refine le_of_eq_of_le (measure_mono_null (t := (∅ : Set _)) (fun V hV => ?_) measure_empty)
      zero_le
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hV
    exact absurd hV.1 ha

/-- The bad event of `measure_sampleQuadBad_le` is measurable. -/
theorem measurableSet_sampleQuadBad {η : ℝ} (ν : ℝ) (θ : Fin n₀ → ℝ) :
    MeasurableSet {x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) |
      0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
        ¬ (((Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
              (Matrix.of x.1 *ᵥ θ))) / (ν * (1 + η)) ≤
            (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
              (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ∧
          (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
              (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ≤
            ((Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
              (Matrix.of x.1 *ᵥ θ))) / (ν * (1 - η)))} := by
  have hmT₁' : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) =>
      ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace :=
    Measurable.matrix_trace (by fun_prop)
  have ha : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) =>
      Matrix.of x.1 *ᵥ θ := Measurable.matrix_mulVec (by fun_prop) measurable_const
  have hs : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) =>
      (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) :=
    Measurable.dotProduct ha (Measurable.matrix_mulVec (by fun_prop) ha)
  have hq : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) =>
      (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
        (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) :=
    Measurable.dotProduct ha (Measurable.matrix_mulVec (by fun_prop) ha)
  simp only [← Set.compl_ofPred, Set.ofPred_and]
  refine (measurableSet_lt measurable_const hmT₁').inter ?_
  refine MeasurableSet.compl ?_
  exact (measurableSet_le (hs.div_const _) hq).inter (measurableSet_le hq (hs.div_const _))

/-- **The fit-energy sandwich fails rarely, jointly over the design and the features.** For a fixed
`θ`, `a = X θ`, the event that `X Xᵀ` is invertible but `aᵀ (Z Zᵀ)⁻¹ a` leaves
`aᵀ (X Xᵀ)⁻¹ a / (ν (1 ± η))` has probability at most `60 / (η⁴ ν²)`, `ν = n - m + 1`
(the fixed-design bound `measure_sampleQuad_mem_le`, integrated over `X`). -/
theorem measure_sampleQuadBad_le (hm : 0 < m) (hmn : m ≤ n) (θ : Fin n₀ → ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) :
    ((Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1))
        {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
          ¬ (((Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
                (Matrix.of x.1 *ᵥ θ))) / (((n - m + 1 : ℕ) : ℝ) * (1 + η)) ≤
              (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
                (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ∧
            (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
                (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ≤
              ((Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
                (Matrix.of x.1 *ᵥ θ))) / (((n - m + 1 : ℕ) : ℝ) * (1 - η)))} ≤
      ENNReal.ofReal (60 / (η ^ 4 * ((n - m + 1 : ℕ) : ℝ) ^ 2)) := by
  refine measure_prod_le_of_ae_section_le _ _ (measurableSet_sampleQuadBad _ θ)
    (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : 0 < ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace
  · have hX : IsUnit (Matrix.of a * (Matrix.of a)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ ha.ne'
    refine le_trans (measure_mono ?_) (measure_sampleQuad_mem_le hm hmn _ hX (Matrix.of a *ᵥ θ)
      hη hη1)
    intro V hV
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hV ⊢
    exact hV.2
  · refine le_of_eq_of_le (measure_mono_null (t := (∅ : Set _)) (fun V hV => ?_) measure_empty)
      zero_le
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hV
    exact absurd hV.1 ha

/-- **Non-asymptotic variance sandwich in the sample-bottleneck regime.**
Let `X` be an `m × n₀` and `V` an independent `n × n₀` Gaussian matrix, `S = Vᵀ`, `Z = X S`,
`m ≤ min {n, n₀}`, `ν = n - m + 1`, and `Var = Tr ((Z Zᵀ)⁻¹ (Z Sᵀ S Zᵀ) (Z Zᵀ)⁻¹)` the variance
trace. For `0 < η < 1`, `0 < ε₁ ≤ c₁`, `ε₃ > 0`, outside an event of probability at most
`2 ℙ (|Tr ((X Xᵀ)⁻¹) - c₁| ≥ ε₁) + 2 · 60 m / (η⁴ ν²) + 2 n₀ ((c₁+ε₁) / (ν (1-η)))² / ε₃²`,
`(c₁ - ε₁)(1 + λ/(1+η)) - ε₃ < Var < (c₁ + ε₁)(1 + λ/(1-η)) + ε₃` with `λ = (n₀ - m) / ν`. -/
theorem measure_sampleVariance_sandwich_le (hm : 0 < m) (hmn : m ≤ n) (hmn₀ : m ≤ n₀)
    {η ε₁ ε₃ c₁ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hε₁c : ε₁ ≤ c₁) (hε₃ : 0 < ε₃)
    (Var : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) → ℝ)
    (hVar : ∀ x, Var x = Matrix.trace
      (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹ *
        ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * ((Matrix.of x.2)ᵀᵀ * (Matrix.of x.2)ᵀ) *
          (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ) *
        ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹)) :
    ((Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1))
        {x | ¬ ((c₁ - ε₁) * (1 + (((n₀ : ℝ) - m) / ((n - m + 1 : ℕ) : ℝ)) / (1 + η)) - ε₃ <
              Var x ∧
            Var x < (c₁ + ε₁) * (1 + (((n₀ : ℝ) - m) / ((n - m + 1 : ℕ) : ℝ)) / (1 - η)) + ε₃)} ≤
      2 * (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1)
          {a | ε₁ ≤ |((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace - c₁|} +
        2 * ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ((n - m + 1 : ℕ) : ℝ) ^ 2))) +
        ENNReal.ofReal (2 * (n₀ : ℝ) * ((c₁ + ε₁) / (((n - m + 1 : ℕ) : ℝ) * (1 - η))) ^ 2 /
          ε₃ ^ 2) := by
  set ν : ℝ := ((n - m + 1 : ℕ) : ℝ) with hνdef
  have hν : 0 < ν := by rw [hνdef]; positivity
  have h1η : 0 < 1 - η := by linarith
  set B1 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    Prod.fst ⁻¹' {a | ε₁ ≤ |((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace - c₁|} with hB1
  set B2 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
      ¬ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 + η)) ≤
          ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ∧ ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ≤
            ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 - η)))} with hB2
  have hmB : MeasurableSet (B1 ∪ B2) := by
    have hT : Measurable fun a : Fin m → Fin n₀ → ℝ =>
        ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace := Measurable.matrix_trace (by fun_prop)
    exact ((measurableSet_le measurable_const (continuous_abs.measurable.comp
      (hT.sub_const c₁))).preimage measurable_fst).union (measurableSet_sampleTraceBad ν)
  have hBμ := (measure_union_le (μ := (𝒢[m, n₀]).prod 𝒢[n, n₀]) B1 B2).trans
    (add_le_add (measure_prod_preimage_fst _).le (measure_sampleTraceBad_le hm hmn hη hη1))
  -- off `B1 ∪ B2` both traces are controlled
  have key (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B1 ∪ B2) :
      |((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace - c₁| < ε₁ ∧
        0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
        ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 + η)) ≤
          ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ∧ ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ≤
            ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 - η)) := by
    have hx1 : |((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace - c₁| < ε₁ :=
      not_le.1 fun h => hx (Or.inl h)
    have hT : 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace := by
      linarith [(abs_lt.1 hx1).1]
    exact ⟨hx1, hT, not_not.1 fun h => hx (Or.inr ⟨hT, h⟩)⟩
  have units (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B1 ∪ B2) :
      IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det ∧ IsUnit (𝐙[x] * (𝐙[x])ᵀ).det := by
    obtain ⟨-, hT, hlo, -⟩ := key x hx
    exact ⟨isUnit_det_of_trace_inv_ne_zero _ hT.ne',
      isUnit_det_of_trace_inv_ne_zero _ ((div_pos hT (by positivity)).trans_le hlo).ne'⟩
  have h3 := measure_residualTrace_sdiff_le (c := (c₁ + ε₁) / (ν * (1 - η))) hmB hε₃
    fun x hx => ⟨(units x hx).1, (units x hx).2, (key x hx).2.2.2.trans
      (div_le_div_of_nonneg_right (by linarith [(abs_lt.1 (key x hx).1).2]) (by positivity))⟩
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le (B1 ∪ B2) _).trans
    ((add_le_add hBμ (h3.trans (add_le_add_left hBμ _))).trans_eq (by ring)))
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  have hxB : x ∉ B1 ∪ B2 := fun h => h.elim hnot.1.1 hnot.1.2
  obtain ⟨hT1, -, hlo, hhi⟩ := key x hxB
  apply hx
  rw [hVar x, sampleBottleneck_trace_eq_add (Matrix.of x.1) (Matrix.of x.2)ᵀ (units x hxB).1
    (units x hxB).2]
  exact variance_sandwich_arith hν hη hη1 (sub_nonneg.2 (Nat.cast_le.2 hmn₀)) hT1 hlo hhi
    (not_le.1 fun h => hnot.2 ⟨h, hxB⟩)

end Variance

/-- **Ratio limits in the sample-bottleneck regime.** If `m_k → ∞`, `n₀_k / m_k → γ` and
`n_k / m_k → δ > 1` with `m_k ≤ n_k`, then for `ν_k = n_k - m_k + 1`: `ν_k → ∞`,
`ν_k / m_k → δ - 1`, `m_k / ν_k² → 0`, `n₀_k / ν_k² → 0` and
`(n₀_k - m_k) / ν_k → (γ - 1) / (δ - 1)`. -/
theorem tendsto_sample_ratios {mm nn n0 : ℕ → ℕ} {γ δ : ℝ} (hδ : 1 < δ)
    (hm : ∀ k, 0 < mm k) (hmn : ∀ k, mm k ≤ nn k) (hmm : Tendsto mm atTop atTop)
    (hγ : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (hδ' : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) :
    Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ) / (mm k : ℝ)) atTop (𝓝 (δ - 1)) ∧
      Tendsto (fun k => (mm k : ℝ) / ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => (n0 k : ℝ) / ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ((n0 k : ℝ) - mm k) / ((nn k - mm k + 1 : ℕ) : ℝ)) atTop
        (𝓝 ((γ - 1) / (δ - 1))) := by
  have hδ1 : 0 < δ - 1 := by linarith
  have hmpos (k : ℕ) : (0 : ℝ) < mm k := Nat.cast_pos.2 (hm k)
  obtain ⟨hνtop, hmν⟩ := tendsto_natCast_div_sub_add_one (inv_lt_one_of_one_lt₀ hδ) hmn
    (tendsto_atTop_mono hmn hmm) ((hδ'.inv₀ (by linarith)).congr fun k => inv_div _ _)
  rw [show δ⁻¹ / (1 - δ⁻¹) = (δ - 1)⁻¹ by field_simp] at hmν
  have hrat : Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ) / (mm k : ℝ)) atTop (𝓝 (δ - 1)) := by
    simpa only [inv_div, inv_inv] using hmν.inv₀ (inv_ne_zero hδ1.ne')
  have hνpos (k : ℕ) : (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := by positivity
  have hinv : Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hνtop
  refine ⟨hνtop, hrat, ?_, ?_, ?_⟩
  · have := hmν.mul hinv
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    field_simp [(hνpos k).ne']
  · have := (hγ.mul hmν).mul hinv
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    field_simp [(hνpos k).ne', (hmpos k).ne']
  · have := (hγ.sub_const 1).div hrat hδ1.ne'
    refine this.congr fun k => ?_
    simp only [Pi.div_apply]
    field_simp [(hνpos k).ne', (hmpos k).ne']

/-- **The design trace `Tr ((X Xᵀ)⁻¹)` converges in probability to `(γ - 1)⁻¹`.** Along
`m_k ≤ n₀_k`, `m_k → ∞`, `n₀_k / m_k → γ > 1`, for `X_k` an `m_k × n₀_k` Gaussian matrix:
`ℙ (|Tr ((X_k X_kᵀ)⁻¹) - (γ - 1)⁻¹| ≥ ε) → 0`. This is Lemma 3.2 for the transpose `X_kᵀ`
(`tendsto_measure_trace_inv_gram_deviation`) together with `measure_preimage_transpose_le`. -/
theorem tendsto_measure_design_trace_inv_deviation {mm n0 : ℕ → ℕ} {γ : ℝ} (hγ : 1 < γ)
    (hm : ∀ k, 0 < mm k) (hmn0 : ∀ k, mm k ≤ n0 k) (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k =>
      (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1)
        {a | ε ≤ |((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace - (γ - 1)⁻¹|}) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := by linarith
  have hρ : Tendsto (fun k => (mm k : ℝ) / (n0 k : ℝ)) atTop (𝓝 γ⁻¹) := by
    have := hγ'.inv₀ hγ0.ne'
    refine this.congr fun k => ?_
    simp [inv_div]
  have hρ1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hn0 : Tendsto n0 atTop atTop := tendsto_atTop_mono hmn0 hmm
  have hc : γ⁻¹ / (1 - γ⁻¹) = (γ - 1)⁻¹ := by
    have : γ - 1 ≠ 0 := by linarith
    field_simp
  have h7d := tendsto_measure_trace_inv_gram_deviation hρ1 hm hmn0 hn0 hρ hε
  rw [hc] at h7d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h7d
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  exact measure_preimage_transpose_le (ι := Fin (mm k)) (κ := Fin (n0 k)) _
    {W | ε ≤ |((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace - (γ - 1)⁻¹|}


/-- **The variance of the sample-bottleneck estimator converges in probability (Milestone 7g,
variance half).** Let `X_k` be `m_k × n₀_k` and `V_k` independent `n_k × n₀_k` Gaussian matrices,
`S_k = V_kᵀ`, `Z_k = X_k S_k`, with `0 < m_k ≤ min {n_k, n₀_k}`, `m_k → ∞`, `n₀_k / m_k → γ > 1` and
`n_k / m_k → δ > 1`. Then the variance trace `Tr ((Z Zᵀ)⁻¹ (Z Sᵀ S Zᵀ) (Z Zᵀ)⁻¹)` of
`θ̂ = S Z† y` (`sampleBottleneck_variance_eq_trace`) converges in probability to
`(γ - 1)⁻¹ + (δ - 1)⁻¹`: for every `ε > 0` the probability that it differs from this by at least
`ε` tends to `0`. The variance of the estimator is `σ²` times this trace.

Proof: with `c₁ = (γ - 1)⁻¹`, `λ = (γ - 1) / (δ - 1)` the limit is `c₁ (1 + λ)`. One small
tolerance `t` (`exists_pos_lt_sandwich`) makes the sandwich of `measure_sampleVariance_sandwich_le`
lie inside `(L - ε, L + ε)` eventually, and its failure probability tends to `0` by
`tendsto_measure_design_trace_inv_deviation` and the ratio limits. -/
theorem tendsto_measure_sampleVariance_deviation_transposed {mm nn n0 : ℕ → ℕ} {γ δ : ℝ}
    (hγ : 1 < γ) (hδ : 1 < δ) (hm : ∀ k, 0 < mm k) (hmn : ∀ k, mm k ≤ nn k)
    (hmn0 : ∀ k, mm k ≤ n0 k) (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (hδ' : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (Var : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) × (Fin (nn k) → Fin (n0 k) → ℝ) → ℝ)
    (hVar : ∀ k x, Var k x = Matrix.trace
      (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹ *
        ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * ((Matrix.of x.2)ᵀᵀ * (Matrix.of x.2)ᵀ) *
          (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ) *
        ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k =>
      ((Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (nn k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1))
        {x | ε ≤ |Var k x - ((γ - 1)⁻¹ + (δ - 1)⁻¹)|}) atTop (𝓝 0) := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hδ1 : 0 < δ - 1 := by linarith
  set c₁ : ℝ := (γ - 1)⁻¹ with hc₁
  have hc₁0 : 0 < c₁ := inv_pos.2 hγ1
  set lam : ℝ := (γ - 1) / (δ - 1) with hlam
  have hL : c₁ * (1 + lam) = c₁ + (δ - 1)⁻¹ := by
    rw [hc₁, hlam]; field_simp
  obtain ⟨t, ht0, ht1, hFt, hGt⟩ := exists_pos_lt_sandwich
    (F := fun t => (c₁ - t) * (1 + lam / (1 + t)) - t)
    (G := fun t => (c₁ + t) * (1 + lam / (1 - t)) + t)
    (by fun_prop (disch := norm_num)) (by fun_prop (disch := norm_num)) (by simpa using hL)
    (by simpa using hL) hε (lt_min one_pos hc₁0)
  have ht1' : t < 1 := ht1.trans_le (min_le_left _ _)
  obtain ⟨hνtop, hrat, -, hnν2, hlamk⟩ := tendsto_sample_ratios hδ hm hmn hmm hγ' hδ'
  have hXtail := tendsto_measure_design_trace_inv_deviation hγ hm hmn0 hmm hγ' ht0
  -- the failure probability of the non-asymptotic sandwich tends to `0`
  have hb2 := ENNReal.tendsto_ofReal_mul_div_mul_sq hνtop
    ((hrat.inv₀ hδ1.ne').congr fun k => inv_div _ _) 60 (t ^ 4)
  have hb3 : Tendsto (fun k => ENNReal.ofReal (2 * (n0 k : ℝ) *
      ((c₁ + t) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t))) ^ 2 / t ^ 2)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hnν2.const_mul (2 * (c₁ + t) ^ 2 / ((1 - t) ^ 2 * t ^ 2)))
    rw [mul_zero, ENNReal.ofReal_zero] at h
    refine h.congr fun k => ?_
    congr 1
    have : 0 < 1 - t := by linarith
    field_simp
  have h2 : (2 : ENNReal) ≠ ⊤ := by simp
  refine tendsto_measure_abs_sub_ge_of_sandwich _
    (((tendsto_const_nhds.add (hlamk.div_const (1 + t))).const_mul (c₁ - t)).sub_const t)
    (((tendsto_const_nhds.add (hlamk.div_const (1 - t))).const_mul (c₁ + t)).add_const t) hFt hGt
    (by simpa only [mul_zero, add_zero] using ((ENNReal.Tendsto.const_mul hXtail (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul hb2 (Or.inr h2))).add hb3) (.of_forall fun k => ?_)
  refine (measure_sampleVariance_sandwich_le (hm k) (hmn k) (hmn0 k) ht0 ht1'
    (ht1.trans_le (min_le_right _ _)).le ht0 (Var k) (hVar k)).trans' (measure_mono ?_)
  exact fun x hx h => hx ⟨h.1.le, h.2.le⟩

section BiasAlgebra

variable {n n₀ : ℕ}

/-- **Expanding the squared bias vector.** For a symmetric idempotent `D` (here `1 - P_X`), a
Gaussian-side matrix `V` (`S = Vᵀ`) and vectors `b`, `θ`,
`‖D S b - D θ‖² = bᵀ (V D)(V D)ᵀ b - 2 bᵀ (V D) θ + ‖D θ‖²`. -/
theorem norm_sq_sub_expand (V : Matrix (Fin n) (Fin n₀) ℝ) (D : Matrix (Fin n₀) (Fin n₀) ℝ)
    (hD : IsStarProjection D) (b : Fin n → ℝ) (θ : Fin n₀ → ℝ) :
    ((D * Vᵀ) *ᵥ b - D *ᵥ θ) ⬝ᵥ ((D * Vᵀ) *ᵥ b - D *ᵥ θ) =
      b ⬝ᵥ (((V * D) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (V * D)ᵀ) *ᵥ b) -
        2 * (b ⬝ᵥ ((V * D) *ᵥ θ)) + (D *ᵥ θ) ⬝ᵥ (D *ᵥ θ) := by
  have hDT : Dᵀ = D := hD.transpose_eq
  have hDD : D * D = D := ((isStarProjection_matrix_real_iff _).1 hD).2
  have key : ∀ (A : Matrix (Fin n₀) (Fin n) ℝ) (x : Fin n → ℝ) (w : Fin n₀ → ℝ),
      (A *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Aᵀ *ᵥ w) := fun A x w => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  have h1 : ((D * Vᵀ) *ᵥ b) ⬝ᵥ ((D * Vᵀ) *ᵥ b) =
      b ⬝ᵥ (((V * D) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (V * D)ᵀ) *ᵥ b) := by
    rw [key, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose, hDT]
    congr 2
    rw [Matrix.mul_one, Matrix.transpose_mul, hDT]
  have h2 : ((D * Vᵀ) *ᵥ b) ⬝ᵥ (D *ᵥ θ) = b ⬝ᵥ ((V * D) *ᵥ θ) := by
    rw [key, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose, hDT,
      Matrix.mul_assoc V D D, hDD]
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, dotProduct_comm (D *ᵥ θ), h2]
  ring

end BiasAlgebra

/-- Real arithmetic of the bias sandwich: from the sandwiches of `d = ‖P⊥ θ‖²`, of the fit energy
`q` and of the two Gaussian forms to the sandwich of `d + Tq - 2 L`. -/
theorem bias_sandwich_arith {d d₀ s s₀ q Tq L r ν η N ε₅ ε₆ ε₇ : ℝ} (hν : 0 < ν) (hη : 0 < η)
    (hη1 : η < 1) (hN : 0 ≤ N) (hd : |d - d₀| < ε₅) (hs : s = r - d) (hs₀ : s₀ = r - d₀)
    (hqlo : s / (ν * (1 + η)) ≤ q) (hqhi : q ≤ s / (ν * (1 - η))) (hTq : |Tq - N * q| < ε₆)
    (hL : |L| < ε₇) :
    d₀ - ε₅ + (N / ν) * (s₀ - ε₅) / (1 + η) - (ε₆ + 2 * ε₇) < d + Tq - 2 * L ∧
      d + Tq - 2 * L < d₀ + ε₅ + (N / ν) * (s₀ + ε₅) / (1 - η) + (ε₆ + 2 * ε₇) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  obtain ⟨h3, h4⟩ := abs_lt.1 hTq
  obtain ⟨h5, h6⟩ := abs_lt.1 hL
  have h1η : 0 < 1 - η := by linarith
  have hc1 : 0 ≤ (N / ν) / (1 + η) := by positivity
  have hc2 : 0 ≤ (N / ν) / (1 - η) := by positivity
  have hs1 : s₀ - ε₅ < s := by rw [hs, hs₀]; linarith
  have hs2 : s < s₀ + ε₅ := by rw [hs, hs₀]; linarith
  constructor
  · have e : N * (s / (ν * (1 + η))) = ((N / ν) / (1 + η)) * s := by field_simp
    have h7 : N * (s / (ν * (1 + η))) ≤ N * q := mul_le_mul_of_nonneg_left hqlo hN
    have h8 : ((N / ν) / (1 + η)) * (s₀ - ε₅) ≤ ((N / ν) / (1 + η)) * s :=
      mul_le_mul_of_nonneg_left hs1.le hc1
    have e2 : (N / ν) * (s₀ - ε₅) / (1 + η) = ((N / ν) / (1 + η)) * (s₀ - ε₅) := by ring
    rw [e2]
    nlinarith
  · have e : N * (s / (ν * (1 - η))) = ((N / ν) / (1 - η)) * s := by field_simp
    have h7 : N * q ≤ N * (s / (ν * (1 - η))) := mul_le_mul_of_nonneg_left hqhi hN
    have h8 : ((N / ν) / (1 - η)) * s ≤ ((N / ν) / (1 - η)) * (s₀ + ε₅) :=
      mul_le_mul_of_nonneg_left hs2.le hc2
    have e2 : (N / ν) * (s₀ + ε₅) / (1 - η) = ((N / ν) / (1 - η)) * (s₀ + ε₅) := by ring
    rw [e2]
    nlinarith

section Bias

variable {m n n₀ : ℕ}

/-- The bias of the sample-bottleneck estimator as a quadratic polynomial in the residual
`V (1 - P)`. -/
private theorem sampleBias_eq (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ))
    (hZ : IsUnit (𝐙[x] * (𝐙[x])ᵀ).det) (θ : Fin n₀ → ℝ) :
    (((Matrix.of x.2)ᵀ * ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)) * Matrix.of x.1 - 1) *ᵥ θ ⬝ᵥ
        (((Matrix.of x.2)ᵀ * ((𝐙[x])ᵀ * (𝐙[x] * (𝐙[x])ᵀ)⁻¹)) * Matrix.of x.1 - 1) *ᵥ θ =
      ((1 - 𝐏[x.1]) *ᵥ θ) ⬝ᵥ ((1 - 𝐏[x.1]) *ᵥ θ) +
        𝐛[x, θ] ⬝ᵥ (((Matrix.of x.2 * (1 - 𝐏[x.1])) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
          (Matrix.of x.2 * (1 - 𝐏[x.1]))ᵀ) *ᵥ 𝐛[x, θ]) -
        2 * (𝐛[x, θ] ⬝ᵥ ((Matrix.of x.2 * (1 - 𝐏[x.1])) *ᵥ θ)) := by
  rw [operator_mul_design_sub_one_mulVec (Matrix.of x.1) (Matrix.of x.2)ᵀ hZ θ,
    norm_sq_sub_expand (Matrix.of x.2) (1 - 𝐏[x.1])
      (isOrthogonalProjection_gramProjector _).one_sub]
  ring

/-- Off the bad events of `measure_sampleTraceBad_le` and `measure_sampleQuadBad_le`, and if `X`
has full rank, `Z` has full rank and the fit energy `‖b‖² = (X θ)ᵀ (Z Zᵀ)⁻¹ (X θ)` lies between
`(X θ)ᵀ (X Xᵀ)⁻¹ (X θ) / (ν (1 ± η))`. In particular it is at most `‖θ‖² / (ν (1 - η))`. -/
private theorem sampleBias_good {η ν : ℝ} (hν : 0 < ν) (hη : 0 < η) (hη1 : η < 1)
    (θ : Fin n₀ → ℝ) (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ))
    (hx : x ∉ Prod.fst ⁻¹' {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0} ∪
      {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
        ¬ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 + η)) ≤
            ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ∧ ((𝐙[x] * (𝐙[x])ᵀ)⁻¹).trace ≤
              ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 - η)))} ∪
      {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
        ¬ ((Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹ *ᵥ
              (Matrix.of x.1 *ᵥ θ)) / (ν * (1 + η)) ≤
            (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((𝐙[x] * (𝐙[x])ᵀ)⁻¹ *ᵥ (Matrix.of x.1 *ᵥ θ)) ∧
          (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((𝐙[x] * (𝐙[x])ᵀ)⁻¹ *ᵥ (Matrix.of x.1 *ᵥ θ)) ≤
            (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹ *ᵥ
              (Matrix.of x.1 *ᵥ θ)) / (ν * (1 - η)))}) :
    IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det ∧ IsUnit (𝐙[x] * (𝐙[x])ᵀ).det ∧
      (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹ *ᵥ (Matrix.of x.1 *ᵥ θ)) /
        (ν * (1 + η)) ≤ 𝐛[x, θ] ⬝ᵥ 𝐛[x, θ] ∧
      𝐛[x, θ] ⬝ᵥ 𝐛[x, θ] ≤ (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹ *ᵥ
        (Matrix.of x.1 *ᵥ θ)) / (ν * (1 - η)) ∧
      𝐛[x, θ] ⬝ᵥ 𝐛[x, θ] ≤ (θ ⬝ᵥ θ) / (ν * (1 - η)) := by
  have h1η : 0 < 1 - η := by linarith
  simp only [Set.mem_union, not_or] at hx
  have hT : 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace := not_le.1 hx.1.1
  have h2 := not_not.1 fun h => hx.1.2 ⟨hT, h⟩
  have h4 := not_not.1 fun h => hx.2 ⟨hT, h⟩
  have hZ : IsUnit (𝐙[x] * (𝐙[x])ᵀ).det :=
    isUnit_det_of_trace_inv_ne_zero _ ((div_pos hT (by positivity)).trans_le h2.1).ne'
  rw [Matrix.mulVec_dotProduct_mulVec_self, rightInverse_transpose_mul_self _ hZ]
  refine ⟨isUnit_det_of_trace_inv_ne_zero _ hT.ne', hZ, h4.1, h4.2, h4.2.trans ?_⟩
  rw [design_quadForm_inv_eq]
  have h0 : 0 ≤ ((1 - 𝐏[x.1]) *ᵥ θ) ⬝ᵥ ((1 - 𝐏[x.1]) *ᵥ θ) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Non-asymptotic bias sandwich in the sample-bottleneck regime.**
Let `X` be an `m × n₀` and `V` an independent `n × n₀` Gaussian matrix, `S = Vᵀ`, `Z = X S`,
`m ≤ min {n, n₀}`, `ν = n - m + 1`, `r = ‖θ‖²`, and `Rb = ‖(M X - 1) θ‖²` the bias of
`θ̂ = M y`, `M = S Z†`. Write `d = ‖(1 - P_X) θ‖²`, `d₀ = (1 - m/n₀) r`, `s₀ = (m/n₀) r`,
`λ = (n₀ - m)/ν`. Off an event of probability at most
`3 ℙ (X Xᵀ singular) + ℙ (|d - d₀| ≥ ε₅) + 3 · 60 m / (η⁴ ν²) + 3 · 60 / (η⁴ ν²) +
2 n₀ (r / (ν (1-η)))² / ε₆² + r² / (ν (1-η) ε₇²)`,
`d₀ - ε₅ + λ (s₀ - ε₅)/(1+η) - (ε₆ + 2 ε₇) < Rb < d₀ + ε₅ + λ (s₀ + ε₅)/(1-η) + (ε₆ + 2 ε₇)`.

Proof: `Rb = d + bᵀ (V Pᗮ)(V Pᗮ)ᵀ b - 2 bᵀ (V Pᗮ) θ` with `b = Z† X θ`
(`operator_mul_design_sub_one_mulVec`, `norm_sq_sub_expand`), where `b` depends on `V` only through
`V P` and `X`; the two Gaussian forms in `V Pᗮ` are controlled by the conditional Chebyshev bounds
(`conditional_quadForm_chebyshev`, `conditional_linearForm_chebyshev`), `‖b‖² = (Xθ)ᵀ (Z Zᵀ)⁻¹ (Xθ)`
by `measure_sampleQuadBad_le`, and `(Xθ)ᵀ (X Xᵀ)⁻¹ (Xθ) = r - d` by `design_quadForm_inv_eq`. -/
theorem measure_sampleBias_sandwich_le (hm : 0 < m) (hmn : m ≤ n) (hmn₀ : m ≤ n₀)
    (θ : Fin n₀ → ℝ) {η ε₅ ε₆ ε₇ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hε₆ : 0 < ε₆) (hε₇ : 0 < ε₇)
    (Rb : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) → ℝ)
    (hRb : ∀ x, Rb x =
      (((Matrix.of x.2)ᵀ * (((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ *
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹))) *
          Matrix.of x.1 - 1) *ᵥ θ) ⬝ᵥ
      (((Matrix.of x.2)ᵀ * (((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ *
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹))) *
          Matrix.of x.1 - 1) *ᵥ θ)) :
    ((Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1))
        {x | ¬ ((1 - (m : ℝ) / n₀) * (θ ⬝ᵥ θ) - ε₅ +
              (((n₀ : ℝ) - m) / ((n - m + 1 : ℕ) : ℝ)) * (((m : ℝ) / n₀) * (θ ⬝ᵥ θ) - ε₅) /
                (1 + η) - (ε₆ + 2 * ε₇) < Rb x ∧
            Rb x < (1 - (m : ℝ) / n₀) * (θ ⬝ᵥ θ) + ε₅ +
              (((n₀ : ℝ) - m) / ((n - m + 1 : ℕ) : ℝ)) * (((m : ℝ) / n₀) * (θ ⬝ᵥ θ) + ε₅) /
                (1 - η) + (ε₆ + 2 * ε₇))} ≤
      3 * (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1)
          {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0} +
        (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1)
          {a | ε₅ ≤ |((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ) ⬝ᵥ
            ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ) - (1 - (m : ℝ) / n₀) * (θ ⬝ᵥ θ)|} +
        3 * ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ((n - m + 1 : ℕ) : ℝ) ^ 2))) +
        3 * ENNReal.ofReal (60 / (η ^ 4 * ((n - m + 1 : ℕ) : ℝ) ^ 2)) +
        ENNReal.ofReal (2 * (n₀ : ℝ) * ((θ ⬝ᵥ θ) / (((n - m + 1 : ℕ) : ℝ) * (1 - η))) ^ 2 /
          ε₆ ^ 2) +
        ENNReal.ofReal ((θ ⬝ᵥ θ) / (((n - m + 1 : ℕ) : ℝ) * (1 - η)) * (θ ⬝ᵥ θ) / ε₇ ^ 2) := by
  set ν : ℝ := ((n - m + 1 : ℕ) : ℝ) with hνdef
  have hν : 0 < ν := by rw [hνdef]; positivity
  have h1η : 0 < 1 - η := by linarith
  set B : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    Prod.fst ⁻¹' {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0} ∪ _ ∪ _ with hBdef
  have hmB : MeasurableSet B := (((measurableSet_le (Measurable.matrix_trace (by fun_prop))
    measurable_const).preimage measurable_fst).union
      (measurableSet_sampleTraceBad (η := η) ν)).union (measurableSet_sampleQuadBad (η := η) ν θ)
  have hBμ := (measure_union_le (μ := (𝒢[m, n₀]).prod 𝒢[n, n₀]) _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      (measure_prod_preimage_fst {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0}).le
      (measure_sampleTraceBad_le hm hmn hη hη1))) (measure_sampleQuadBad_le hm hmn θ hη hη1))
  -- off `B` the design and `Z` have full rank and the fit energy is controlled
  have key (x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) (hx : x ∉ B) :=
    sampleBias_good hν hη hη1 θ x hx
  have h6 := measure_residualQuadForm_sdiff_le θ hmB hε₆ fun x hx =>
    ⟨(key x hx).1, (key x hx).2.2.2.2⟩
  have h7 := measure_residualLinearForm_sdiff_le θ hmB hε₇ fun x hx =>
    ⟨(key x hx).1, (key x hx).2.2.2.2⟩
  set B5 : Set (Fin m → Fin n₀ → ℝ) := {a | ε₅ ≤ |((1 - 𝐏[a]) *ᵥ θ) ⬝ᵥ ((1 - 𝐏[a]) *ᵥ θ) -
    (1 - (m : ℝ) / n₀) * (θ ⬝ᵥ θ)|} with hB5
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le (B ∪ Prod.fst ⁻¹' B5 ∪ _) _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hBμ (measure_prod_preimage_fst B5).le)) (h6.trans (add_le_add_left hBμ _))))
        (h7.trans (add_le_add_left hBμ _))).trans_eq (by ring)))
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨⟨hxB, hx5⟩, hx6⟩, hx7⟩ := hnot
  obtain ⟨-, hZ, hqlo, hqhi, -⟩ := key x hxB
  apply hx
  rw [hRb x, sampleBias_eq x hZ θ]
  exact bias_sandwich_arith hν hη hη1 (sub_nonneg.2 (Nat.cast_le.2 hmn₀)) (not_le.1 hx5)
    (design_quadForm_inv_eq _ θ) (by ring) hqlo hqhi (not_le.1 fun h => hx6 ⟨h, hxB⟩)
    (not_le.1 fun h => hx7 ⟨h, hxB⟩)

end Bias

/-- The failure probability of `measure_sampleBias_sandwich_le`, with all tolerances equal to
`t`, tends to `0`. -/
private theorem tendsto_sampleBias_failure {mm nn n0 : ℕ → ℕ} {γ δ r t : ℝ}
    (hγ : 1 < γ) (hδ : 1 < δ) (hm : ∀ k, 0 < mm k) (hmn : ∀ k, mm k ≤ nn k)
    (hmn0 : ∀ k, mm k ≤ n0 k) (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (hδ' : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (θ : ∀ k, Fin (n0 k) → ℝ) (hθ : Tendsto (fun k => θ k ⬝ᵥ θ k) atTop (𝓝 r))
    (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun k => 3 * 𝒢[mm k, n0 k] {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0} +
        𝒢[mm k, n0 k] {a | t ≤ |((1 - 𝐏[a]) *ᵥ θ k) ⬝ᵥ ((1 - 𝐏[a]) *ᵥ θ k) -
          (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)|} +
        3 * ENNReal.ofReal ((mm k : ℝ) * (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2))) +
        3 * ENNReal.ofReal (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2)) +
        ENNReal.ofReal (2 * (n0 k : ℝ) *
          ((θ k ⬝ᵥ θ k) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t))) ^ 2 / t ^ 2) +
        ENNReal.ofReal ((θ k ⬝ᵥ θ k) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t)) *
          (θ k ⬝ᵥ θ k) / t ^ 2)) atTop (𝓝 0) := by
  have h1t : 0 < 1 - t := by linarith
  have hc : 0 < (γ - 1)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨hνtop, hrat, -, hnν2, -⟩ := tendsto_sample_ratios hδ hm hmn hmm hγ' hδ'
  -- the design tails
  have hX1 : Tendsto (fun k => 𝒢[mm k, n0 k] {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_design_trace_inv_deviation hγ hm hmn0 hmm hγ' hc) (fun _ => zero_le)
      fun k => measure_mono fun a ha => ?_
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨M, hM⟩ := hθ.bddAbove_range
  have hX5 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_resid_deviation n0 mm hmn0 hmm (lt_max_of_lt_right one_pos : 0 < max M 1) ht0 θ
      fun k => (hM ⟨k, rfl⟩).trans (le_max_left _ _)) (fun _ => zero_le)
    fun k => measure_preimage_transpose_le (ι := Fin (mm k)) (κ := Fin (n0 k)) (gaussianReal 0 1)
      {S | t ≤ |((1 - gramProjector (Matrix.of S)) *ᵥ θ k) ⬝ᵥ
        ((1 - gramProjector (Matrix.of S)) *ᵥ θ k) - (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)|}
  have hb2 := ENNReal.tendsto_ofReal_mul_div_mul_sq hνtop
    ((hrat.inv₀ (by linarith)).congr fun k => inv_div _ _) 60 (t ^ 4)
  have hc6 := ENNReal.tendsto_ofReal
    (((hθ.pow 2).const_mul (2 / ((1 - t) ^ 2 * t ^ 2))).mul hnν2)
  have hc7 := ENNReal.tendsto_ofReal
    (((hθ.pow 2).const_mul (1 / ((1 - t) * t ^ 2))).mul (tendsto_inv_atTop_zero.comp hνtop))
  rw [mul_zero, ENNReal.ofReal_zero] at hc6 hc7
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by simp
  have h := (((((ENNReal.Tendsto.const_mul hX1 (Or.inr h3)).add hX5).add
    (ENNReal.Tendsto.const_mul hb2 (Or.inr h3))).add (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal_div_mul_sq hνtop 60 (t ^ 4)) (Or.inr h3))).add hc6).add hc7
  simp only [mul_zero, add_zero] at h
  refine h.congr fun k => ?_
  congr 1
  · congr 2
    field_simp
  · congr 1
    simp only [Function.comp]
    field_simp

/-- **The bias of the sample-bottleneck estimator converges in probability (Milestone 7g, bias
half).** Let `X_k` be `m_k × n₀_k` and `V_k` independent `n_k × n₀_k` Gaussian matrices,
`S_k = V_kᵀ`, `Z_k = X_k S_k`, `M_k = S_k Z_k†`, with `0 < m_k ≤ min {n_k, n₀_k}`, `m_k → ∞`,
`n₀_k / m_k → γ > 1`, `n_k / m_k → δ > 1` and `‖θ_k‖² → r`. Then the bias
`R_bias = ‖(M_k X_k - 1) θ_k‖²` converges in probability to `(1 - γ⁻¹) (δ / (δ - 1)) r`.

Proof: one tolerance `t` (`exists_pos_lt_sandwich`) in `measure_sampleBias_sandwich_le`, whose
failure probability tends to `0` by `tendsto_measure_design_trace_inv_deviation` (singular design),
`tendsto_measure_resid_deviation` (Milestone 7e, for `‖(1 - P_X) θ‖²`) and the ratio limits. -/
theorem tendsto_measure_sampleBias_deviation_transposed {mm nn n0 : ℕ → ℕ} {γ δ r : ℝ}
    (hγ : 1 < γ) (hδ : 1 < δ) (hm : ∀ k, 0 < mm k) (hmn : ∀ k, mm k ≤ nn k)
    (hmn0 : ∀ k, mm k ≤ n0 k) (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (hδ' : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (θ : ∀ k, Fin (n0 k) → ℝ) (hθ : Tendsto (fun k => θ k ⬝ᵥ θ k) atTop (𝓝 r))
    (Rb : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) × (Fin (nn k) → Fin (n0 k) → ℝ) → ℝ)
    (hRb : ∀ k x, Rb k x =
      (((Matrix.of x.2)ᵀ * (((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ *
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹))) *
          Matrix.of x.1 - 1) *ᵥ θ k) ⬝ᵥ
      (((Matrix.of x.2)ᵀ * (((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ *
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹))) *
          Matrix.of x.1 - 1) *ᵥ θ k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k =>
      ((Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (nn k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1))
        {x | ε ≤ |Rb k x - (1 - γ⁻¹) * (δ / (δ - 1)) * r|}) atTop (𝓝 0) := by
  have hδ1 : 0 < δ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  set lam : ℝ := (γ - 1) / (δ - 1) with hlam
  have hL : (1 - γ⁻¹) * r + lam * (γ⁻¹ * r) = (1 - γ⁻¹) * (δ / (δ - 1)) * r := by
    rw [hlam]; field_simp; ring
  obtain ⟨t, ht0, ht1, hFt, hGt⟩ := exists_pos_lt_sandwich
    (F := fun t => (1 - γ⁻¹) * r - t + lam * (γ⁻¹ * r - t) / (1 + t) - (t + 2 * t))
    (G := fun t => (1 - γ⁻¹) * r + t + lam * (γ⁻¹ * r + t) / (1 - t) + (t + 2 * t))
    (by fun_prop (disch := norm_num)) (by fun_prop (disch := norm_num)) (by simpa using hL)
    (by simpa using hL) hε one_pos
  obtain ⟨-, -, -, -, hlamk⟩ := tendsto_sample_ratios hδ hm hmn hmm hγ' hδ'
  have hρ : Tendsto (fun k => (mm k : ℝ) / (n0 k : ℝ)) atTop (𝓝 γ⁻¹) :=
    (hγ'.inv₀ hγ0.ne').congr fun k => inv_div _ _
  have hd₀ := (tendsto_const_nhds (x := (1 : ℝ)).sub hρ).mul hθ
  have hs₀ := hρ.mul hθ
  refine tendsto_measure_abs_sub_ge_of_sandwich _
    (((hd₀.sub_const t).add ((hlamk.mul (hs₀.sub_const t)).div_const (1 + t))).sub_const
      (t + 2 * t))
    (((hd₀.add_const t).add ((hlamk.mul (hs₀.add_const t)).div_const (1 - t))).add_const
      (t + 2 * t))
    hFt hGt (tendsto_sampleBias_failure hγ hδ hm hmn hmn0 hmm hγ' hδ' θ hθ ht0 ht1)
    (.of_forall fun k => ?_)
  refine (measure_sampleBias_sandwich_le (hm k) (hmn k) (hmn0 k) (θ k) ht0 ht1 ht0 ht0 (Rb k)
    (hRb k)).trans' (measure_mono ?_)
  exact fun x hx h => hx ⟨h.1.le, h.2.le⟩

/-- **Variance in the sample-bottleneck regime, in probability (Milestone 7g).** With the random
feature matrix `S_k ∈ ℝ^{n₀_k × n_k}` itself Gaussian (rather than its transpose), the variance
trace `Tr ((Z Zᵀ)⁻¹ (Z Sᵀ S Zᵀ) (Z Zᵀ)⁻¹)`, `Z = X S`, converges in probability to
`(γ - 1)⁻¹ + (δ - 1)⁻¹` along `n₀_k / m_k → γ > 1`, `n_k / m_k → δ > 1`. This is
`tendsto_measure_sampleVariance_deviation_transposed` for `V = Sᵀ`
(`measure_prod_preimage_transpose_le`). -/
theorem tendsto_measure_sampleVariance_deviation {mm nn n0 : ℕ → ℕ} {γ δ : ℝ} (hγ : 1 < γ)
    (hδ : 1 < δ) (hm : ∀ k, 0 < mm k) (hmn : ∀ k, mm k ≤ nn k) (hmn0 : ∀ k, mm k ≤ n0 k)
    (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (hδ' : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (Var : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) × (Fin (n0 k) → Fin (nn k) → ℝ) → ℝ)
    (hVar : ∀ k x, Var k x = Matrix.trace
      (((Matrix.of x.1 * Matrix.of x.2) * (Matrix.of x.1 * Matrix.of x.2)ᵀ)⁻¹ *
        ((Matrix.of x.1 * Matrix.of x.2) * ((Matrix.of x.2)ᵀ * Matrix.of x.2) *
          (Matrix.of x.1 * Matrix.of x.2)ᵀ) *
        ((Matrix.of x.1 * Matrix.of x.2) * (Matrix.of x.1 * Matrix.of x.2)ᵀ)⁻¹))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k =>
      ((Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (n0 k) => Measure.pi fun _ : Fin (nn k) => gaussianReal 0 1))
        {x | ε ≤ |Var k x - ((γ - 1)⁻¹ + (δ - 1)⁻¹)|}) atTop (𝓝 0) := by
  have h := tendsto_measure_sampleVariance_deviation_transposed hγ hδ hm hmn hmn0 hmm hγ' hδ'
    (fun k y => Var k (y.1, fun j i => y.2 i j)) (fun k y => by rw [hVar]; rfl) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  exact measure_prod_preimage_transpose_le _ (ι := Fin (n0 k)) (κ := Fin (nn k)) _
    {y | ε ≤ |Var k (y.1, fun j i => y.2 i j) - ((γ - 1)⁻¹ + (δ - 1)⁻¹)|}

/-- **Bias in the sample-bottleneck regime, in probability (Milestone 7g).** With `S_k ∈
ℝ^{n₀_k × n_k}` Gaussian, `M = S Zᵀ (Z Zᵀ)⁻¹`, `Z = X S`, the bias `‖(M X - 1) θ_k‖²` converges in
probability to `(1 - γ⁻¹) (δ / (δ - 1)) r` along `‖θ_k‖² → r` and the ratio limits of
`tendsto_measure_sampleVariance_deviation`. This is
`tendsto_measure_sampleBias_deviation_transposed` for `V = Sᵀ`. -/
theorem tendsto_measure_sampleBias_deviation {mm nn n0 : ℕ → ℕ} {γ δ r : ℝ} (hγ : 1 < γ)
    (hδ : 1 < δ) (hm : ∀ k, 0 < mm k) (hmn : ∀ k, mm k ≤ nn k) (hmn0 : ∀ k, mm k ≤ n0 k)
    (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (n0 k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (hδ' : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (θ : ∀ k, Fin (n0 k) → ℝ) (hθ : Tendsto (fun k => θ k ⬝ᵥ θ k) atTop (𝓝 r))
    (Rb : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) × (Fin (n0 k) → Fin (nn k) → ℝ) → ℝ)
    (hRb : ∀ k x, Rb k x =
      ((Matrix.of x.2 * (((Matrix.of x.1 * Matrix.of x.2)ᵀ *
        (((Matrix.of x.1 * Matrix.of x.2) * (Matrix.of x.1 * Matrix.of x.2)ᵀ)⁻¹))) *
          Matrix.of x.1 - 1) *ᵥ θ k) ⬝ᵥ
      ((Matrix.of x.2 * (((Matrix.of x.1 * Matrix.of x.2)ᵀ *
        (((Matrix.of x.1 * Matrix.of x.2) * (Matrix.of x.1 * Matrix.of x.2)ᵀ)⁻¹))) *
          Matrix.of x.1 - 1) *ᵥ θ k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k =>
      ((Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (n0 k) => Measure.pi fun _ : Fin (nn k) => gaussianReal 0 1))
        {x | ε ≤ |Rb k x - (1 - γ⁻¹) * (δ / (δ - 1)) * r|}) atTop (𝓝 0) := by
  have h := tendsto_measure_sampleBias_deviation_transposed hγ hδ hm hmn hmn0 hmm hγ' hδ' θ hθ
    (fun k y => Rb k (y.1, fun j i => y.2 i j)) (fun k y => by rw [hRb]; rfl) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  exact measure_prod_preimage_transpose_le _ (ι := Fin (n0 k)) (κ := Fin (nn k)) _
    {y | ε ≤ |Rb k (y.1, fun j i => y.2 i j) - (1 - γ⁻¹) * (δ / (δ - 1)) * r|}

end LinearRegression.DoubleDescent

end
