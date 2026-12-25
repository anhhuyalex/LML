/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
public import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
public import LeanMachineLearning.ForMathlib.Topology.Order.Sandwich
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.SampleBottleneckDecomposition
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.SampleBottleneckFixedDesign
public import LeanMachineLearning.Optimization.NTK.Initialization.ResidualConcentration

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

end Algebra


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
  set μX := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1 with hμX
  set μV := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1 with hμV
  have hX1 : IsProbabilityMeasure μX := by rw [hμX]; infer_instance
  have hV1 : IsProbabilityMeasure μV := by rw [hμV]; infer_instance
  set T₁ : (Fin m → Fin n₀ → ℝ) → ℝ := fun a => ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace with hT₁
  set τ : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) → ℝ := fun x =>
    (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace with hτ
  have hmT₁ : Measurable T₁ := by
    refine Measurable.matrix_trace ?_
    fun_prop
  have hmτ : Measurable τ := by
    refine Measurable.matrix_trace ?_
    fun_prop
  have hmT₁' : Measurable fun x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) => T₁ x.1 :=
    hmT₁.comp measurable_fst
  set B1 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    Prod.fst ⁻¹' {a | ε₁ ≤ |T₁ a - c₁|} with hB1
  set B2 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {x | 0 < T₁ x.1 ∧ ¬ (T₁ x.1 / (ν * (1 + η)) ≤ τ x ∧ τ x ≤ T₁ x.1 / (ν * (1 - η)))}
    with hB2
  have hmB1 : MeasurableSet B1 :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hmT₁'.sub measurable_const))
  have hmB2 : MeasurableSet B2 := measurableSet_sampleTraceBad ν
  have hB1μ : (μX.prod μV) B1 = μX {a | ε₁ ≤ |T₁ a - c₁|} := by
    rw [hB1]
    exact (measurePreserving_fst (μ := μX) (ν := μV)).measure_preimage
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hmT₁.sub measurable_const))).nullMeasurableSet
  have hB2μ : (μX.prod μV) B2 ≤ ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) :=
    measure_sampleTraceBad_le hm hmn hη hη1
  -- the conditional Chebyshev bound for the residual trace form
  set P : (Fin m → Fin n₀ → ℝ) → Matrix (Fin n₀) (Fin n₀) ℝ :=
    fun a => gramProjector (Matrix.of a)ᵀ with hP
  have hPs : ∀ a, IsStarProjection (P a) := fun a => isOrthogonalProjection_gramProjector _
  have hPm : Measurable P := measurable_gramProjector (Φ := fun a => (Matrix.of a)ᵀ) (by fun_prop)
  set Bf : Matrix (Fin n) (Fin n₀) ℝ × (Fin m → Fin n₀ → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun y => ((Matrix.of y.2 * y.1ᵀ)ᵀ * ((Matrix.of y.2 * y.1ᵀ) * (Matrix.of y.2 * y.1ᵀ)ᵀ)⁻¹) *
      ((Matrix.of y.2 * y.1ᵀ)ᵀ * ((Matrix.of y.2 * y.1ᵀ) * (Matrix.of y.2 * y.1ᵀ)ᵀ)⁻¹)ᵀ with hBf
  have hBm : Measurable Bf := by
    simp only [hBf]
    fun_prop
  have hcond := conditional_traceForm_chebyshev μX n n₀ P hPs hPm
    (fun _ => (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) measurable_const Bf hBm hε₃
  set C3 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {q | ε₃ ≤ |∑ i, ∑ j, Bf (Matrix.of q.2 * P q.1, q.1) i j *
        ((Matrix.of q.2 * (1 - P q.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
          (Matrix.of q.2 * (1 - P q.1))ᵀ : Matrix (Fin n) (Fin n) ℝ) i j) -
      (Bf (Matrix.of q.2 * P q.1, q.1)).trace *
        ((1 - P q.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (1 - P q.1)).trace|} with hC3
  have hcond' : (μX.prod μV) C3 ≤ ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * (∑ i, ∑ j, Bf (Matrix.of q.2 * P q.1, q.1) i j ^ 2) *
        (∑ k, ∑ l, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2) / ε₃ ^ 2)) ∂(μX.prod μV) := hcond
  -- the key pointwise facts off `B1 ∪ B2`
  have key : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ), x ∉ B1 → x ∉ B2 →
      (|T₁ x.1 - c₁| < ε₁ ∧ 0 < T₁ x.1 ∧
        T₁ x.1 / (ν * (1 + η)) ≤ τ x ∧ τ x ≤ T₁ x.1 / (ν * (1 - η)) ∧ 0 < τ x) := by
    intro x hx1 hx2
    simp only [hB1, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hx1
    have hT : 0 < T₁ x.1 := by linarith [(abs_lt.1 hx1).1]
    have hx2' : T₁ x.1 / (ν * (1 + η)) ≤ τ x ∧ τ x ≤ T₁ x.1 / (ν * (1 - η)) := by
      by_contra h
      exact hx2 ⟨hT, h⟩
    obtain ⟨hlo, hhi⟩ := hx2'
    refine ⟨hx1, hT, hlo, hhi, lt_of_lt_of_le ?_ hlo⟩
    positivity
  -- the integrated bound is small off `B1 ∪ B2`
  have hint : ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * (∑ i, ∑ j, Bf (Matrix.of q.2 * P q.1, q.1) i j ^ 2) *
        (∑ k, ∑ l, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2) / ε₃ ^ 2)) ∂(μX.prod μV) ≤
      (μX.prod μV) B1 + (μX.prod μV) B2 +
        ENNReal.ofReal (2 * (n₀ : ℝ) * ((c₁ + ε₁) / (ν * (1 - η))) ^ 2 / ε₃ ^ 2) := by
    refine (lintegral_min_one_ofReal_le (μX.prod μV) (hmB1.union hmB2) (fun q hq => ?_)).trans
      (add_le_add_left (measure_union_le _ _) _)
    have hq1 : q ∉ B1 := fun h => hq (Or.inl h)
    have hq2 : q ∉ B2 := fun h => hq (Or.inr h)
    obtain ⟨hT1, hTpos, hlo, hhi, hτpos⟩ := key q hq1 hq2
    have hX : IsUnit (Matrix.of q.1 * (Matrix.of q.1)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ hTpos.ne'
    have hZ : IsUnit ((Matrix.of q.1 * (Matrix.of q.2)ᵀ) *
        (Matrix.of q.1 * (Matrix.of q.2)ᵀ)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ hτpos.ne'
    have hBeq : Bf (Matrix.of q.2 * P q.1, q.1) =
        (((Matrix.of q.1 * (Matrix.of q.2)ᵀ)ᵀ * ((Matrix.of q.1 * (Matrix.of q.2)ᵀ) *
          (Matrix.of q.1 * (Matrix.of q.2)ᵀ)ᵀ)⁻¹) *
        ((Matrix.of q.1 * (Matrix.of q.2)ᵀ)ᵀ * ((Matrix.of q.1 * (Matrix.of q.2)ᵀ) *
          (Matrix.of q.1 * (Matrix.of q.2)ᵀ)ᵀ)⁻¹)ᵀ) := by
      simp only [hBf, hP]
      rw [mul_transpose_mul_gramProjector_transpose _ _ hX]
    set Z0 : Matrix (Fin m) (Fin n) ℝ := Matrix.of q.1 * (Matrix.of q.2)ᵀ with hZ0
    have hFrob := Matrix.sum_sq_mul_transpose_le_trace_sq (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹)
    have htrB : ((Z0ᵀ * (Z0 * Z0ᵀ)⁻¹) * (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹)ᵀ).trace = τ q := by
      rw [Matrix.trace_mul_comm, rightInverse_transpose_mul_self Z0 hZ]
    have hone : ∑ k : Fin n₀, ∑ l : Fin n₀, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2 = n₀ := by
      simp [Matrix.one_apply]
    have hτle : τ q ≤ (c₁ + ε₁) / (ν * (1 - η)) := by
      refine hhi.trans ?_
      rw [div_le_div_iff_of_pos_right (by have : 0 < 1 - η := by linarith
                                          positivity)]
      linarith [(abs_lt.1 hT1).2]
    rw [hBeq, hone]
    rw [htrB] at hFrob
    have hsq : (τ q) ^ 2 ≤ ((c₁ + ε₁) / (ν * (1 - η))) ^ 2 :=
      pow_le_pow_left₀ hτpos.le hτle 2
    have hn₀ : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    have : 2 * (∑ i, ∑ j, ((Z0ᵀ * (Z0 * Z0ᵀ)⁻¹) * (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹)ᵀ) i j ^ 2) * (n₀ : ℝ) ≤
        2 * (n₀ : ℝ) * ((c₁ + ε₁) / (ν * (1 - η))) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hFrob.trans hsq) hn₀]
    exact div_le_div_of_nonneg_right this (sq_nonneg ε₃)
  have hsub : {x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) |
      ¬ ((c₁ - ε₁) * (1 + (((n₀ : ℝ) - m) / ν) / (1 + η)) - ε₃ < Var x ∧
        Var x < (c₁ + ε₁) * (1 + (((n₀ : ℝ) - m) / ν) / (1 - η)) + ε₃)} ⊆ B1 ∪ B2 ∪ C3 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hnot
    apply hx
    obtain ⟨hT1, hTpos, hlo, hhi, hτpos⟩ := key x hx1 hx2
    have hX : IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ hTpos.ne'
    have hZ : IsUnit ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
        (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ hτpos.ne'
    have hBeq : Bf (Matrix.of x.2 * P x.1, x.1) =
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ * ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
          (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *
        ((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ * ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
          (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹)ᵀ) := by
      simp only [hBf, hP]
      rw [mul_transpose_mul_gramProjector_transpose _ _ hX]
    set Z0 : Matrix (Fin m) (Fin n) ℝ := Matrix.of x.1 * (Matrix.of x.2)ᵀ with hZ0
    have htrB : ((Z0ᵀ * (Z0 * Z0ᵀ)⁻¹) * (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹)ᵀ).trace = τ x := by
      rw [Matrix.trace_mul_comm, rightInverse_transpose_mul_self Z0 hZ]
    have htrD : ((1 - P x.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (1 - P x.1)).trace =
        (n₀ : ℝ) - m := by
      have hPs' := hPs x.1
      have hD : IsStarProjection (1 - P x.1) := hPs'.one_sub
      have hDD : (1 - P x.1) * (1 - P x.1) = 1 - P x.1 := by
        exact ((isStarProjection_matrix_real_iff _).1 hD).2
      rw [Matrix.mul_one, hDD, Matrix.trace_sub, Matrix.trace_one, hP]
      simp only [Fintype.card_fin]
      rw [trace_gramProjector _ (by simpa using hX)]
      simp
    have hT2 : ∑ i, ∑ j, Bf (Matrix.of x.2 * P x.1, x.1) i j *
        ((Matrix.of x.2 * (1 - P x.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
          (Matrix.of x.2 * (1 - P x.1))ᵀ : Matrix (Fin n) (Fin n) ℝ) i j) =
        ((Z0ᵀ * (Z0 * Z0ᵀ)⁻¹ * (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹)ᵀ) *
          ((Matrix.of x.2)ᵀᵀ * (1 - gramProjector (Matrix.of x.1)ᵀ) * (Matrix.of x.2)ᵀ)).trace := by
      rw [hBeq, ← trace_mul_residual_eq_sum _ _ _ (hPs x.1)]
    have hVarEq : Var x = ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace +
        ((Z0ᵀ * (Z0 * Z0ᵀ)⁻¹ * (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹)ᵀ) *
          ((Matrix.of x.2)ᵀᵀ * (1 - gramProjector (Matrix.of x.1)ᵀ) * (Matrix.of x.2)ᵀ)).trace := by
      rw [hVar x]
      exact sampleBottleneck_trace_eq_add (Matrix.of x.1) (Matrix.of x.2)ᵀ hX hZ
    simp only [hC3, Set.mem_ofPred_eq, not_le] at hx3
    rw [hT2, hBeq, htrB, htrD] at hx3
    rw [hVarEq]
    refine variance_sandwich_arith hν hη hη1 (sub_nonneg.2 (Nat.cast_le.2 hmn₀ : (m : ℝ) ≤ n₀))
      hT1 hlo hhi ?_
    rw [mul_comm]
    exact hx3
  calc (μX.prod μV) _ ≤ (μX.prod μV) (B1 ∪ B2 ∪ C3) := measure_mono hsub
    _ ≤ (μX.prod μV) (B1 ∪ B2) + (μX.prod μV) C3 := measure_union_le _ _
    _ ≤ ((μX.prod μV) B1 + (μX.prod μV) B2) + (μX.prod μV) C3 :=
        add_le_add_left (measure_union_le _ _) _
    _ ≤ ((μX.prod μV) B1 + (μX.prod μV) B2) + ((μX.prod μV) B1 + (μX.prod μV) B2 +
        ENNReal.ofReal (2 * (n₀ : ℝ) * ((c₁ + ε₁) / (ν * (1 - η))) ^ 2 / ε₃ ^ 2)) :=
        add_le_add_right (hcond'.trans hint) _
    _ ≤ 2 * μX {a | ε₁ ≤ |T₁ a - c₁|} +
        2 * ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) +
        ENNReal.ofReal (2 * (n₀ : ℝ) * ((c₁ + ε₁) / (ν * (1 - η))) ^ 2 / ε₃ ^ 2) := by
        rw [hB1μ]
        have := hB2μ
        calc _ = 2 * μX {a | ε₁ ≤ |T₁ a - c₁|} + 2 * (μX.prod μV) B2 +
              ENNReal.ofReal (2 * (n₀ : ℝ) * ((c₁ + ε₁) / (ν * (1 - η))) ^ 2 / ε₃ ^ 2) := by
              rw [two_mul, two_mul]; ring
          _ ≤ _ := by gcongr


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
  have hmR : Tendsto (fun k => (mm k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hmm
  have hmpos : ∀ k, (0 : ℝ) < mm k := fun k => by exact_mod_cast hm k
  have hν : ∀ k, ((nn k - mm k + 1 : ℕ) : ℝ) = (nn k : ℝ) - mm k + 1 := fun k => by
    rw [Nat.cast_add, Nat.cast_sub (hmn k)]; simp
  have hδ1 : 0 < δ - 1 := by linarith
  have hrat : Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ) / (mm k : ℝ)) atTop (𝓝 (δ - 1)) := by
    have h1 : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ) - 1 + 1 / (mm k : ℝ)) atTop
        (𝓝 (δ - 1 + 0)) :=
      (hδ'.sub_const 1).add (tendsto_const_nhds.div_atTop hmR)
    rw [add_zero] at h1
    refine h1.congr fun k => ?_
    rw [hν k]; field_simp [(hmpos k).ne']
  have hνtop : Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ)) atTop atTop := by
    have := hrat.pos_mul_atTop hδ1 hmR
    refine this.congr fun k => ?_
    field_simp [(hmpos k).ne']
  have hνpos : ∀ k, (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := fun k => by
    rw [hν k]; have : (mm k : ℝ) ≤ nn k := by exact_mod_cast hmn k
    linarith
  have hinv : Tendsto (fun k => ((nn k - mm k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hνtop
  have hmν : Tendsto (fun k => (mm k : ℝ) / ((nn k - mm k + 1 : ℕ) : ℝ)) atTop
      (𝓝 ((δ - 1)⁻¹)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div hrat hδ1.ne'
    rw [one_div] at this
    refine this.congr fun k => ?_
    simp only [Pi.div_apply]
    field_simp [(hmpos k).ne', (hνpos k).ne']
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
  have hL : c₁ * (1 + lam) = (γ - 1)⁻¹ + (δ - 1)⁻¹ := by
    rw [hc₁, hlam]; field_simp
  set F : ℝ → ℝ := fun t => (c₁ - t) * (1 + lam / (1 + t)) - t with hF
  set G : ℝ → ℝ := fun t => (c₁ + t) * (1 + lam / (1 - t)) + t with hG
  have hFc : ContinuousAt F 0 := by
    refine ContinuousAt.sub (ContinuousAt.mul (by fun_prop) (ContinuousAt.add continuousAt_const
      (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)))) (by fun_prop)
  have hGc : ContinuousAt G 0 := by
    refine ContinuousAt.add (ContinuousAt.mul (by fun_prop) (ContinuousAt.add continuousAt_const
      (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)))) (by fun_prop)
  have hF0 : F 0 = (γ - 1)⁻¹ + (δ - 1)⁻¹ := by simp [hF, hL.symm]
  have hG0 : G 0 = (γ - 1)⁻¹ + (δ - 1)⁻¹ := by simp [hG, hL.symm]
  obtain ⟨t, ht0, ht1, hFt, hGt⟩ := exists_pos_lt_sandwich hFc hGc hF0 hG0 hε
    (lt_min one_pos hc₁0)
  have ht1' : t < 1 := lt_of_lt_of_le ht1 (min_le_left _ _)
  have htc : t ≤ c₁ := (lt_of_lt_of_le ht1 (min_le_right _ _)).le
  obtain ⟨hνtop, hrat, hmν2, hnν2, hlamk⟩ := tendsto_sample_ratios hδ hm hmn hmm hγ' hδ'
  have hXtail := tendsto_measure_design_trace_inv_deviation hγ hm hmn0 hmm hγ' ht0
  -- the failure probability of the non-asymptotic sandwich tends to `0`
  have hb2 : Tendsto (fun k => ENNReal.ofReal
      ((mm k : ℝ) * (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2)))) atTop (𝓝 0) := by
    have := (hmν2.const_mul (60 / t ^ 4))
    simp only [mul_zero] at this
    have h2 := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    congr 1
    have : (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hb3 : Tendsto (fun k => ENNReal.ofReal (2 * (n0 k : ℝ) *
      ((c₁ + t) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t))) ^ 2 / t ^ 2)) atTop (𝓝 0) := by
    have h1t : 0 < 1 - t := by linarith
    have := hnν2.const_mul (2 * (c₁ + t) ^ 2 / ((1 - t) ^ 2 * t ^ 2))
    simp only [mul_zero] at this
    have h2 := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    congr 1
    have : (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hbound : Tendsto (fun k =>
      2 * (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1)
          {a | t ≤ |((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace - c₁|} +
        2 * ENNReal.ofReal ((mm k : ℝ) * (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2))) +
        ENNReal.ofReal (2 * (n0 k : ℝ) *
          ((c₁ + t) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t))) ^ 2 / t ^ 2)) atTop (𝓝 0) := by
    have h := ((ENNReal.Tendsto.const_mul hXtail (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul hb2 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤)))).add hb3
    simpa using h
  -- the sandwich endpoints converge to `F t` and `G t`
  have hlo : Tendsto (fun k => (c₁ - t) * (1 + (((n0 k : ℝ) - mm k) /
      ((nn k - mm k + 1 : ℕ) : ℝ)) / (1 + t)) - t) atTop (𝓝 (F t)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (hlamk.div_const (1 + t))).const_mul
      (c₁ - t)).sub_const t
    refine h.congr fun k => ?_
    simp
  have hhi : Tendsto (fun k => (c₁ + t) * (1 + (((n0 k : ℝ) - mm k) /
      ((nn k - mm k + 1 : ℕ) : ℝ)) / (1 - t)) + t) atTop (𝓝 (G t)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (hlamk.div_const (1 - t))).const_mul
      (c₁ + t)).add_const t
    refine h.congr fun k => ?_
    simp
  have hevlo := hlo.eventually (lt_mem_nhds hFt)
  have hevhi := hhi.eventually (gt_mem_nhds hGt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hevlo, hevhi] with k h1 h2
  refine le_trans (measure_mono ?_) (measure_sampleVariance_sandwich_le (hm k) (hmn k) (hmn0 k)
    ht0 ht1' htc ht0 (Var k) (hVar k))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rintro ⟨h3, h4⟩
  have : |Var k x - ((γ - 1)⁻¹ + (δ - 1)⁻¹)| < ε := by
    rw [abs_lt]; constructor <;> linarith
  exact absurd hx (not_le.2 this)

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
  set μX := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1 with hμX
  set μV := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n₀ => gaussianReal 0 1 with hμV
  have hX1 : IsProbabilityMeasure μX := by rw [hμX]; infer_instance
  have hV1 : IsProbabilityMeasure μV := by rw [hμV]; infer_instance
  set r : ℝ := θ ⬝ᵥ θ with hr
  have hr0 : 0 ≤ r := by rw [hr, ← star_trivial θ]; exact dotProduct_star_self_nonneg θ
  set T₁ : (Fin m → Fin n₀ → ℝ) → ℝ := fun a => ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace with hT₁
  have hmT₁ : Measurable T₁ := Measurable.matrix_trace (by fun_prop)
  set dd : (Fin m → Fin n₀ → ℝ) → ℝ := fun a =>
    ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ) ⬝ᵥ ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ)
    with hdd
  have hmdd : Measurable dd := by
    have hP : Measurable fun a : Fin m → Fin n₀ → ℝ => gramProjector (Matrix.of a)ᵀ :=
      measurable_gramProjector (Φ := fun a => (Matrix.of a)ᵀ) (by fun_prop)
    have hD : Measurable fun a : Fin m → Fin n₀ → ℝ => (1 - gramProjector (Matrix.of a)ᵀ) :=
      measurable_orthogonalComplement hP
    exact Measurable.dotProduct (Measurable.matrix_mulVec hD measurable_const)
      (Measurable.matrix_mulVec hD measurable_const)
  set B1 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    Prod.fst ⁻¹' {a | T₁ a ≤ 0} with hB1
  set B5 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    Prod.fst ⁻¹' {a | ε₅ ≤ |dd a - (1 - (m : ℝ) / n₀) * r|} with hB5
  set B2 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
      ¬ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 + η)) ≤
          (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ∧
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ≤
          ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 - η)))} with hB2
  set B4 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {x | 0 < ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace ∧
      ¬ (((Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
            (Matrix.of x.1 *ᵥ θ))) / (ν * (1 + η)) ≤
          (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
            (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ∧
        (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
            (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ≤
          ((Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
            (Matrix.of x.1 *ᵥ θ))) / (ν * (1 - η)))} with hB4
  have hmB1 : MeasurableSet B1 := (measurableSet_le hmT₁ measurable_const).preimage measurable_fst
  have hmB5 : MeasurableSet B5 :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp
      (hmdd.sub measurable_const))).preimage measurable_fst
  have hmB2 : MeasurableSet B2 := measurableSet_sampleTraceBad ν
  have hmB4 : MeasurableSet B4 := measurableSet_sampleQuadBad ν θ
  have hB1μ : (μX.prod μV) B1 = μX {a | T₁ a ≤ 0} :=
    (measurePreserving_fst (μ := μX) (ν := μV)).measure_preimage
      (measurableSet_le hmT₁ measurable_const).nullMeasurableSet
  have hB5μ : (μX.prod μV) B5 =
      μX {a | ε₅ ≤ |dd a - (1 - (m : ℝ) / n₀) * r|} :=
    (measurePreserving_fst (μ := μX) (ν := μV)).measure_preimage
      (measurableSet_le measurable_const (continuous_abs.measurable.comp
        (hmdd.sub measurable_const))).nullMeasurableSet
  have hB2μ : (μX.prod μV) B2 ≤ ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) :=
    measure_sampleTraceBad_le hm hmn hη hη1
  have hB4μ : (μX.prod μV) B4 ≤ ENNReal.ofReal (60 / (η ^ 4 * ν ^ 2)) :=
    measure_sampleQuadBad_le hm hmn θ hη hη1
  -- the conditional Chebyshev bounds
  set P : (Fin m → Fin n₀ → ℝ) → Matrix (Fin n₀) (Fin n₀) ℝ :=
    fun a => gramProjector (Matrix.of a)ᵀ with hP
  have hPs : ∀ a, IsStarProjection (P a) := fun a => isOrthogonalProjection_gramProjector _
  have hPm : Measurable P := measurable_gramProjector (Φ := fun a => (Matrix.of a)ᵀ) (by fun_prop)
  set bf : Matrix (Fin n) (Fin n₀) ℝ × (Fin m → Fin n₀ → ℝ) → Fin n → ℝ :=
    fun y => ((Matrix.of y.2 * y.1ᵀ)ᵀ * ((Matrix.of y.2 * y.1ᵀ) * (Matrix.of y.2 * y.1ᵀ)ᵀ)⁻¹) *ᵥ
      (Matrix.of y.2 *ᵥ θ) with hbf
  have hbm : Measurable bf := by
    simp only [hbf]
    exact Measurable.matrix_mulVec (by fun_prop) (Measurable.matrix_mulVec (by fun_prop)
        measurable_const)
  have hquad := conditional_quadForm_chebyshev μX n n₀ P hPs hPm
    (fun _ => (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) measurable_const bf bf hbm hbm hε₆
  have hlin := conditional_linearForm_chebyshev μX n n₀ P hPs hPm (fun _ => θ) measurable_const
    bf hbm hε₇
  set C6 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {q | ε₆ ≤ |bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
      (((Matrix.of q.2 * (1 - P q.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
        (Matrix.of q.2 * (1 - P q.1))ᵀ : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        bf (Matrix.of q.2 * P q.1, q.1)) -
      (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) *
        ((1 - P q.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (1 - P q.1)).trace|} with hC6
  set C7 : Set ((Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ)) :=
    {q | ε₇ ≤ |bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ ((Matrix.of q.2 * (1 - P q.1)) *ᵥ θ)|}
    with hC7
  have hquad' : (μX.prod μV) C6 ≤ ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) *
        (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) *
        (∑ k, ∑ l, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2) / ε₆ ^ 2)) ∂(μX.prod μV) := hquad
  have hlin' : (μX.prod μV) C7 ≤ ∫⁻ q, min 1 (ENNReal.ofReal
      ((bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) * (θ ⬝ᵥ θ) /
        ε₇ ^ 2)) ∂(μX.prod μV) := hlin
  -- pointwise facts off `B1 ∪ B2 ∪ B4`
  have key : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ), x ∉ B1 → x ∉ B2 → x ∉ B4 →
      (IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det ∧
        IsUnit ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ).det ∧
        (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) /
          (ν * (1 + η)) ≤ (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
            (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ∧
        (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
            (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ≤
          (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
            (Matrix.of x.1 *ᵥ θ)) / (ν * (1 - η))) := by
    intro x hx1 hx2 hx4
    have hT : 0 < T₁ x.1 := by
      simp only [hB1, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hx1; exact hx1
    have hX : IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det :=
      isUnit_det_of_trace_inv_ne_zero _ hT.ne'
    have hx2' : ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 + η)) ≤
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ∧
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace ≤
          ((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹).trace / (ν * (1 - η)) := by
      by_contra h
      exact hx2 ⟨hT, h⟩
    have hx4' : (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
            (Matrix.of x.1 *ᵥ θ)) / (ν * (1 + η)) ≤ (Matrix.of x.1 *ᵥ θ) ⬝ᵥ
          ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ
            (Matrix.of x.1 *ᵥ θ)) ∧
        (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
            (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) ≤
          (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ
            (Matrix.of x.1 *ᵥ θ)) / (ν * (1 - η)) := by
      by_contra h
      exact hx4 ⟨hT, h⟩
    have hτpos : 0 < (((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
        (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹).trace :=
      lt_of_lt_of_le (div_pos hT (mul_pos hν (by linarith))) hx2'.1
    exact ⟨hX, isUnit_det_of_trace_inv_ne_zero _ hτpos.ne', hx4'⟩
  -- identification of the conditional objects with the natural ones
  have hbfeq : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ),
      IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det →
      bf (Matrix.of x.2 * P x.1, x.1) =
        (((Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ * ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
          (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) := by
    intro x hX
    simp only [hbf, hP]
    rw [mul_transpose_mul_gramProjector_transpose _ _ hX]
  have hbb : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ),
      IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det →
      IsUnit ((Matrix.of x.1 * (Matrix.of x.2)ᵀ) * (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ).det →
      bf (Matrix.of x.2 * P x.1, x.1) ⬝ᵥ bf (Matrix.of x.2 * P x.1, x.1) =
        (Matrix.of x.1 *ᵥ θ) ⬝ᵥ ((((Matrix.of x.1 * (Matrix.of x.2)ᵀ) *
          (Matrix.of x.1 * (Matrix.of x.2)ᵀ)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) := by
    intro x hX hZ
    rw [hbfeq x hX, Matrix.mulVec_dotProduct_mulVec_self,
      rightInverse_transpose_mul_self _ hZ]
  have hsr : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ),
      IsUnit (Matrix.of x.1 * (Matrix.of x.1)ᵀ).det →
      (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Matrix.of x.1 * (Matrix.of x.1)ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) =
        r - dd x.1 := fun x _ => design_quadForm_inv_eq _ θ
  have hdd0 : ∀ a, 0 ≤ dd a := fun a => by
    simp only [hdd]; rw [← star_trivial ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ)]
    exact dotProduct_star_self_nonneg _
  -- `bf ⬝ bf ≤ r / (ν (1 - η))` off the bad events
  have hqmax : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ), x ∉ B1 → x ∉ B2 → x ∉ B4 →
      bf (Matrix.of x.2 * P x.1, x.1) ⬝ᵥ bf (Matrix.of x.2 * P x.1, x.1) ≤
        r / (ν * (1 - η)) := by
    intro x hx1 hx2 hx4
    obtain ⟨hX, hZ, -, hqhi⟩ := key x hx1 hx2 hx4
    rw [hbb x hX hZ]
    refine hqhi.trans ?_
    rw [hsr x hX]
    have h1η : 0 < ν * (1 - η) := mul_pos hν (by linarith)
    exact div_le_div_of_nonneg_right (by linarith [hdd0 x.1]) h1η.le
  have hbb0 : ∀ x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ),
      0 ≤ bf (Matrix.of x.2 * P x.1, x.1) ⬝ᵥ bf (Matrix.of x.2 * P x.1, x.1) := fun x => by
    rw [← star_trivial (bf (Matrix.of x.2 * P x.1, x.1))]; exact dotProduct_star_self_nonneg _
  have hint6 : ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) *
        (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) *
        (∑ k, ∑ l, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2) / ε₆ ^ 2)) ∂(μX.prod μV) ≤
      ((μX.prod μV) B1 + (μX.prod μV) B2 + (μX.prod μV) B4) +
        ENNReal.ofReal (2 * (n₀ : ℝ) * (r / (ν * (1 - η))) ^ 2 / ε₆ ^ 2) := by
    refine (lintegral_min_one_ofReal_le (μX.prod μV) ((hmB1.union hmB2).union hmB4)
      (fun q hq => ?_)).trans (add_le_add_left
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) _)
    have hq1 : q ∉ B1 := fun h => hq (Or.inl (Or.inl h))
    have hq2 : q ∉ B2 := fun h => hq (Or.inl (Or.inr h))
    have hq4 : q ∉ B4 := fun h => hq (Or.inr h)
    have hqm := hqmax q hq1 hq2 hq4
    have hone : ∑ k : Fin n₀, ∑ l : Fin n₀, (1 : Matrix (Fin n₀) (Fin n₀) ℝ) k l ^ 2 = n₀ := by
      simp [Matrix.one_apply]
    rw [hone]
    have hn₀ : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    have hb := hbb0 q
    have hsq : (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) ^ 2 ≤
        (r / (ν * (1 - η))) ^ 2 := pow_le_pow_left₀ hb hqm 2
    have : 2 * (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) *
        (bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) * (n₀ : ℝ) ≤
        2 * (n₀ : ℝ) * (r / (ν * (1 - η))) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right this (sq_nonneg ε₆)
  have hint7 : ∫⁻ q, min 1 (ENNReal.ofReal
      ((bf (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ bf (Matrix.of q.2 * P q.1, q.1)) * (θ ⬝ᵥ θ) /
        ε₇ ^ 2)) ∂(μX.prod μV) ≤
      ((μX.prod μV) B1 + (μX.prod μV) B2 + (μX.prod μV) B4) +
        ENNReal.ofReal (r / (ν * (1 - η)) * r / ε₇ ^ 2) := by
    refine (lintegral_min_one_ofReal_le (μX.prod μV) ((hmB1.union hmB2).union hmB4)
      (fun q hq => ?_)).trans (add_le_add_left
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) _)
    have hq1 : q ∉ B1 := fun h => hq (Or.inl (Or.inl h))
    have hq2 : q ∉ B2 := fun h => hq (Or.inl (Or.inr h))
    have hq4 : q ∉ B4 := fun h => hq (Or.inr h)
    have hqm := hqmax q hq1 hq2 hq4
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqm hr0) (sq_nonneg ε₇)
  have hsub : {x : (Fin m → Fin n₀ → ℝ) × (Fin n → Fin n₀ → ℝ) |
      ¬ ((1 - (m : ℝ) / n₀) * (θ ⬝ᵥ θ) - ε₅ +
              (((n₀ : ℝ) - m) / ((n - m + 1 : ℕ) : ℝ)) * (((m : ℝ) / n₀) * (θ ⬝ᵥ θ) - ε₅) /
                (1 + η) - (ε₆ + 2 * ε₇) < Rb x ∧
            Rb x < (1 - (m : ℝ) / n₀) * (θ ⬝ᵥ θ) + ε₅ +
              (((n₀ : ℝ) - m) / ((n - m + 1 : ℕ) : ℝ)) * (((m : ℝ) / n₀) * (θ ⬝ᵥ θ) + ε₅) /
                (1 - η) + (ε₆ + 2 * ε₇))} ⊆ B1 ∪ B2 ∪ B4 ∪ B5 ∪ C6 ∪ C7 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨⟨hx1, hx2⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩ := hnot
    apply hx
    obtain ⟨hX, hZ, hqlo, hqhi⟩ := key x hx1 hx2 hx4
    simp only [hB5, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hx5
    simp only [hC6, Set.mem_ofPred_eq, not_le] at hx6
    simp only [hC7, Set.mem_ofPred_eq, not_le] at hx7
    rw [hbfeq x hX] at hx6 hx7
    set Z0 : Matrix (Fin m) (Fin n) ℝ := Matrix.of x.1 * (Matrix.of x.2)ᵀ with hZ0
    set b : Fin n → ℝ := (Z0ᵀ * (Z0 * Z0ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ) with hb
    have hbbq : b ⬝ᵥ b = (Matrix.of x.1 *ᵥ θ) ⬝ᵥ (((Z0 * Z0ᵀ)⁻¹) *ᵥ (Matrix.of x.1 *ᵥ θ)) := by
      rw [hb, Matrix.mulVec_dotProduct_mulVec_self, rightInverse_transpose_mul_self Z0 hZ]
    have hPs' := hPs x.1
    have hD : IsStarProjection (1 - P x.1) := hPs'.one_sub
    have htrD : ((1 - P x.1) * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (1 - P x.1)).trace =
        (n₀ : ℝ) - m := by
      have hDD : (1 - P x.1) * (1 - P x.1) = 1 - P x.1 :=
        ((isStarProjection_matrix_real_iff _).1 hD).2
      rw [Matrix.mul_one, hDD, Matrix.trace_sub, Matrix.trace_one, hP]
      simp only [Fintype.card_fin]
      rw [trace_gramProjector _ (by simpa using hX)]
      simp
    have hRbx : Rb x = dd x.1 + (b ⬝ᵥ (((Matrix.of x.2 * (1 - P x.1)) *
        (1 : Matrix (Fin n₀) (Fin n₀) ℝ) * (Matrix.of x.2 * (1 - P x.1))ᵀ :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ b)) - 2 * (b ⬝ᵥ ((Matrix.of x.2 * (1 - P x.1)) *ᵥ θ)) := by
      rw [hRb x, operator_mul_design_sub_one_mulVec (Matrix.of x.1) (Matrix.of x.2)ᵀ hZ θ]
      change ((((1 - P x.1) * (Matrix.of x.2)ᵀ) *ᵥ b - (1 - P x.1) *ᵥ θ) ⬝ᵥ
        (((1 - P x.1) * (Matrix.of x.2)ᵀ) *ᵥ b - (1 - P x.1) *ᵥ θ)) = _
      rw [norm_sq_sub_expand (Matrix.of x.2) (1 - P x.1) hD b θ]
      change _ = ((1 - P x.1) *ᵥ θ) ⬝ᵥ ((1 - P x.1) *ᵥ θ) + _ - _
      ring
    rw [hbbq, htrD] at hx6
    rw [hRbx]
    have hd5 := hx5
    refine bias_sandwich_arith hν hη hη1 (sub_nonneg.2 (Nat.cast_le.2 hmn₀ : (m : ℝ) ≤ n₀))
      hd5 (hsr x hX) (by ring) hqlo hqhi ?_ hx7
    rw [mul_comm]
    exact hx6
  have hunion : (μX.prod μV) (B1 ∪ B2 ∪ B4 ∪ B5 ∪ C6 ∪ C7) ≤
      ((μX.prod μV) B1 + (μX.prod μV) B2 + (μX.prod μV) B4) + (μX.prod μV) B5 +
        (μX.prod μV) C6 + (μX.prod μV) C7 := by
    calc _ ≤ (μX.prod μV) (B1 ∪ B2 ∪ B4 ∪ B5 ∪ C6) + (μX.prod μV) C7 := measure_union_le _ _
      _ ≤ ((μX.prod μV) (B1 ∪ B2 ∪ B4 ∪ B5) + (μX.prod μV) C6) + (μX.prod μV) C7 :=
          add_le_add_left (measure_union_le _ _) _
      _ ≤ (((μX.prod μV) (B1 ∪ B2 ∪ B4) + (μX.prod μV) B5) + (μX.prod μV) C6) +
            (μX.prod μV) C7 := add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
      _ ≤ ((((μX.prod μV) (B1 ∪ B2) + (μX.prod μV) B4) + (μX.prod μV) B5) + (μX.prod μV) C6) +
            (μX.prod μV) C7 :=
          add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _
      _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
          (measure_union_le _ _) _) _) _) _
  have h6 := hquad'.trans hint6
  have h7 := hlin'.trans hint7
  rw [hB1μ] at h6 h7 hunion
  rw [hB5μ] at hunion
  calc (μX.prod μV) _ ≤ (μX.prod μV) (B1 ∪ B2 ∪ B4 ∪ B5 ∪ C6 ∪ C7) := measure_mono hsub
    _ ≤ _ := hunion
    _ ≤ ((μX {a | T₁ a ≤ 0} + ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) +
          ENNReal.ofReal (60 / (η ^ 4 * ν ^ 2))) +
        μX {a | ε₅ ≤ |dd a - (1 - (m : ℝ) / n₀) * r|}) +
        ((μX {a | T₁ a ≤ 0} + ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) +
          ENNReal.ofReal (60 / (η ^ 4 * ν ^ 2))) +
          ENNReal.ofReal (2 * (n₀ : ℝ) * (r / (ν * (1 - η))) ^ 2 / ε₆ ^ 2)) +
        ((μX {a | T₁ a ≤ 0} + ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) +
          ENNReal.ofReal (60 / (η ^ 4 * ν ^ 2))) +
          ENNReal.ofReal (r / (ν * (1 - η)) * r / ε₇ ^ 2)) := by
        have hS : μX {a | T₁ a ≤ 0} + (μX.prod μV) B2 + (μX.prod μV) B4 ≤
            μX {a | T₁ a ≤ 0} + ENNReal.ofReal ((m : ℝ) * (60 / (η ^ 4 * ν ^ 2))) +
              ENNReal.ofReal (60 / (η ^ 4 * ν ^ 2)) := by gcongr
        calc _ ≤ (μX {a | T₁ a ≤ 0} + (μX.prod μV) B2 + (μX.prod μV) B4) +
              μX {a | ε₅ ≤ |dd a - (1 - (m : ℝ) / n₀) * r|} +
              ((μX {a | T₁ a ≤ 0} + (μX.prod μV) B2 + (μX.prod μV) B4) +
                ENNReal.ofReal (2 * (n₀ : ℝ) * (r / (ν * (1 - η))) ^ 2 / ε₆ ^ 2)) +
              ((μX {a | T₁ a ≤ 0} + (μX.prod μV) B2 + (μX.prod μV) B4) +
                ENNReal.ofReal (r / (ν * (1 - η)) * r / ε₇ ^ 2)) := by
              gcongr
          _ ≤ _ := by gcongr
    _ = _ := by ring

end Bias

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
  have hγ1 : 0 < γ - 1 := by linarith
  have hδ1 : 0 < δ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  set lam : ℝ := (γ - 1) / (δ - 1) with hlam
  set F : ℝ → ℝ := fun t => (1 - γ⁻¹) * r - t + lam * (γ⁻¹ * r - t) / (1 + t) - (t + 2 * t)
    with hF
  set G : ℝ → ℝ := fun t => (1 - γ⁻¹) * r + t + lam * (γ⁻¹ * r + t) / (1 - t) + (t + 2 * t)
    with hG
  have hL : (1 - γ⁻¹) * r + lam * (γ⁻¹ * r) = (1 - γ⁻¹) * (δ / (δ - 1)) * r := by
    rw [hlam]; field_simp; ring
  have hFc : ContinuousAt F 0 := by
    refine ContinuousAt.sub (ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop)
      (by fun_prop) (by norm_num))) (by fun_prop)
  have hGc : ContinuousAt G 0 := by
    refine ContinuousAt.add (ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop)
      (by fun_prop) (by norm_num))) (by fun_prop)
  have hF0 : F 0 = (1 - γ⁻¹) * (δ / (δ - 1)) * r := by simp [hF, ← hL]
  have hG0 : G 0 = (1 - γ⁻¹) * (δ / (δ - 1)) * r := by simp [hG, ← hL]
  obtain ⟨t, ht0, ht1, hFt, hGt⟩ := exists_pos_lt_sandwich hFc hGc hF0 hG0 hε one_pos
  have ht1' : t < 1 := ht1
  obtain ⟨hνtop, hrat, hmν2, hnν2, hlamk⟩ := tendsto_sample_ratios hδ hm hmn hmm hγ' hδ'
  have hρ : Tendsto (fun k => (mm k : ℝ) / (n0 k : ℝ)) atTop (𝓝 γ⁻¹) := by
    have := hγ'.inv₀ hγ0.ne'
    refine this.congr fun k => ?_
    simp [inv_div]
  have hr0 : 0 ≤ r := ge_of_tendsto' hθ fun k => by
    rw [← star_trivial (θ k)]; exact dotProduct_star_self_nonneg _
  have hd₀ : Tendsto (fun k => (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)) atTop
      (𝓝 ((1 - γ⁻¹) * r)) := (tendsto_const_nhds.sub hρ).mul hθ
  have hs₀ : Tendsto (fun k => ((mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)) atTop (𝓝 (γ⁻¹ * r)) :=
    hρ.mul hθ
  -- the design tails
  have hX1 : Tendsto (fun k =>
      (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1)
        {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_design_trace_inv_deviation hγ hm hmn0 hmm hγ' (inv_pos.2 hγ1))
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => measure_mono ?_)
    intro a ha
    have hc : 0 < (γ - 1)⁻¹ := inv_pos.2 hγ1
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨M, hM⟩ := hθ.bddAbove_range
  have hM' : ∀ k, θ k ⬝ᵥ θ k ≤ max M 1 := fun k => (hM ⟨k, rfl⟩).trans (le_max_left _ _)
  have h7e := tendsto_measure_resid_deviation n0 mm hmn0 hmm (M := max M 1)
    (lt_of_lt_of_le one_pos (le_max_right _ _)) ht0 θ hM'
  have hX5 : Tendsto (fun k =>
      (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1)
        {a | t ≤ |((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ k) ⬝ᵥ
          ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ k) -
          (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h7e
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
    exact measure_preimage_transpose_le (ι := Fin (mm k)) (κ := Fin (n0 k)) _
      {S | t ≤ |((1 - gramProjector (Matrix.of S)) *ᵥ θ k) ⬝ᵥ
        ((1 - gramProjector (Matrix.of S)) *ᵥ θ k) - (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)|}
  have hb2 : Tendsto (fun k => ENNReal.ofReal
      ((mm k : ℝ) * (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2)))) atTop (𝓝 0) := by
    have := (hmν2.const_mul (60 / t ^ 4))
    simp only [mul_zero] at this
    have h2 := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    congr 1
    have : (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hb4 : Tendsto (fun k => ENNReal.ofReal
      (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) :=
    ENNReal.tendsto_ofReal_div_mul_sq hνtop 60 (t ^ 4)
  have h1t : 0 < 1 - t := by linarith
  have hc6 : Tendsto (fun k => ENNReal.ofReal (2 * (n0 k : ℝ) *
      ((θ k ⬝ᵥ θ k) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t))) ^ 2 / t ^ 2)) atTop (𝓝 0) := by
    have := ((hθ.pow 2).const_mul (2 / ((1 - t) ^ 2 * t ^ 2))).mul hnν2
    simp only [mul_zero] at this
    have h2 := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    congr 1
    have : (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hc7 : Tendsto (fun k => ENNReal.ofReal
      ((θ k ⬝ᵥ θ k) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t)) * (θ k ⬝ᵥ θ k) / t ^ 2))
      atTop (𝓝 0) := by
    have := ((hθ.pow 2).const_mul (1 / ((1 - t) * t ^ 2))).mul
      (tendsto_inv_atTop_zero.comp hνtop)
    simp only [mul_zero] at this
    have h2 := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    congr 1
    have : (0 : ℝ) < ((nn k - mm k + 1 : ℕ) : ℝ) := by positivity
    simp only [Function.comp]
    field_simp
  have hbound : Tendsto (fun k =>
      3 * (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1)
          {a | ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace ≤ 0} +
        (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (n0 k) => gaussianReal 0 1)
          {a | t ≤ |((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ k) ⬝ᵥ
            ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ k) - (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k)|} +
        3 * ENNReal.ofReal ((mm k : ℝ) * (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2))) +
        3 * ENNReal.ofReal (60 / (t ^ 4 * ((nn k - mm k + 1 : ℕ) : ℝ) ^ 2)) +
        ENNReal.ofReal (2 * (n0 k : ℝ) *
          ((θ k ⬝ᵥ θ k) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t))) ^ 2 / t ^ 2) +
        ENNReal.ofReal ((θ k ⬝ᵥ θ k) / (((nn k - mm k + 1 : ℕ) : ℝ) * (1 - t)) *
          (θ k ⬝ᵥ θ k) / t ^ 2)) atTop (𝓝 0) := by
    have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by simp
    have := (((((ENNReal.Tendsto.const_mul hX1 (Or.inr h3)).add hX5).add
      (ENNReal.Tendsto.const_mul hb2 (Or.inr h3))).add
      (ENNReal.Tendsto.const_mul hb4 (Or.inr h3))).add hc6).add hc7
    simpa using this
  -- the sandwich endpoints converge to `F t` and `G t`
  have hlo : Tendsto (fun k => (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k) - t +
      (((n0 k : ℝ) - mm k) / ((nn k - mm k + 1 : ℕ) : ℝ)) *
        (((mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k) - t) / (1 + t) - (t + 2 * t)) atTop (𝓝 (F t)) := by
    have h := ((hd₀.sub_const t).add ((hlamk.mul (hs₀.sub_const t)).div_const (1 + t))).sub_const
      (t + 2 * t)
    refine h.congr fun k => ?_
    simp
  have hhi : Tendsto (fun k => (1 - (mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k) + t +
      (((n0 k : ℝ) - mm k) / ((nn k - mm k + 1 : ℕ) : ℝ)) *
        (((mm k : ℝ) / n0 k) * (θ k ⬝ᵥ θ k) + t) / (1 - t) + (t + 2 * t)) atTop (𝓝 (G t)) := by
    have h := ((hd₀.add_const t).add ((hlamk.mul (hs₀.add_const t)).div_const (1 - t))).add_const
      (t + 2 * t)
    refine h.congr fun k => ?_
    simp
  have hevlo := hlo.eventually (lt_mem_nhds hFt)
  have hevhi := hhi.eventually (gt_mem_nhds hGt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hevlo, hevhi] with k h1 h2
  refine le_trans (measure_mono ?_) (measure_sampleBias_sandwich_le (hm k) (hmn k) (hmn0 k)
    (θ k) ht0 ht1' ht0 ht0 (Rb k) (hRb k) (ε₅ := t))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rintro ⟨h3, h4⟩
  have : |Rb k x - (1 - γ⁻¹) * (δ / (δ - 1)) * r| < ε := by
    rw [abs_lt]; constructor <;> linarith
  exact absurd hx (not_le.2 this)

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
