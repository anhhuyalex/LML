/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicResidual
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.StructuredDeepFeatures

/-!
# The learning curve of a deep linear network with structured covariances below the sample size

Layers `B_ℓ W_ℓ C_ℓ` with `W_ℓ` standard Gaussian and `B_ℓ`, `C_ℓ` invertible, data `Z R`, and a
random target `H g / √d` with `g` standard Gaussian. By the column space identity only the first
non-input covariance matters: the risk has the law of ridgeless regression on the features `M G`,
`M = R C₀ᵀ`, `G` Gaussian, and so converges to the limit of the anisotropic residual theorem.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepAnisotropicRisk_deviation`
* `LinearRegression.DoubleDescent.tendsto_measure_structuredDeepMatchedRisk_deviation`: the case of
  an isotropic teacher, where the limit is explicit in `κ`.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  Proposition 12.3.2, second case, and Corollary 12.3.4, equation (12.27), derived there by the
  replica method.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

local notation "⟪" B ", " C ", " Y "⟫" =>
  fun ℓ i j => (B (Fin.val ℓ) * Matrix.of (Y ℓ) * C (Fin.val ℓ)) i j

/-- Reordering data, target and weights. -/
private lemma measurePreserving_rearrange {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) (ρ : Measure δ) [SFinite μ] [SFinite ν]
    [SFinite ρ] :
    MeasurePreserving (fun x : α × β × δ => (x.2.1, x.1, x.2.2)) (μ.prod (ν.prod ρ))
      (ν.prod (μ.prod ρ)) := by
  have h1 := (measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ρ)
  exact (measurePreserving_prodAssoc ν μ ρ).comp (h2.comp h1)

/-- **The column space identity with a random target**: the risk of the deep structured model has
the law of the risk of regression on the features `R C₀ᵀ G`. -/
private lemma measure_structuredDeepRandomRisk_eq {m : ℕ} (n : ℕ → ℕ) (L : ℕ)
    (hlow : ∀ j ≤ L + 1, n (L + 1) ≤ n j) (hm : n (L + 1) ≤ m)
    (B : ∀ ℓ, Matrix (Fin (n (ℓ + 1))) (Fin (n (ℓ + 1))) ℝ)
    (C : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ) (hB : ∀ ℓ, IsUnit (B ℓ).det)
    (hC : ∀ ℓ, IsUnit (C ℓ).det) (R : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (σ_sq : ℝ)
    {θ : (Fin (n 0) → ℝ) → Fin (n 0) → ℝ} (hθ : Measurable θ)
    (μ : Measure (Fin (n 0) → ℝ)) [IsProbabilityMeasure μ] {s : Set ℝ} (hs : MeasurableSet s) :
    (μ.prod (γ[m, n 0].prod Γ[n, L + 1]))
        {x | conditionalRisk σ_sq (θ x.1) (Matrix.of x.2.1)
          (R * (matrixProduct n (L + 1) ⟪B, C, x.2.2⟫)ᵀ) ∈ s} =
      (γ[m, n 0].prod (μ.prod γ[n 0, n (L + 1)]))
        {x | conditionalRisk σ_sq (θ x.2.1) (Matrix.of x.1)
          (R * (C 0)ᵀ * Matrix.of x.2.2) ∈ s} := by
  have h : n (L + 1) ≤ min m (n 0) := le_min hm (hlow 0 (Nat.zero_le _))
  have h1 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h
    (hθ.comp measurable_fst)
    ((measurable_fst.comp measurable_snd).matrix_of (m := Fin m) (n := Fin (n 0)))
    (measurable_const.matrix_mul ((measurable_structuredLayers n (L + 1) B C).comp
      (measurable_snd.comp measurable_snd)).matrix_transpose (A := fun _ => R)))
  have h2 := hs.preimage (measurable_conditionalRisk_of_feature σ_sq h
    (hθ.comp measurable_fst)
    ((measurable_fst.comp measurable_snd).matrix_of (m := Fin m) (n := Fin (n 0)))
    (measurable_const.matrix_mul ((measurable_snd.comp measurable_snd).matrix_of
      (m := Fin (n 0)) (n := Fin (n (L + 1)))) (A := fun _ => R * (C 0)ᵀ)))
  refine Eq.trans ?_ ((measurePreserving_rearrange γ[m, n 0] μ
    γ[n 0, n (L + 1)]).measure_preimage h2.nullMeasurableSet).symm
  refine (Measure.prod_apply h1).trans (Eq.trans ?_ (Measure.prod_apply h2).symm)
  exact lintegral_congr fun g =>
    measure_structuredDeepFeatureRisk_eq n L hlow hm B C hB hC R σ_sq (θ g) hs

/-- **The learning curve of a deep linear network with structured covariances below the sample
size** (Zavatone-Veth, Proposition 12.3.2, second case, for a random target). With `d` inputs,
narrowest layer `r` (not the input), `mm` samples, `r / mm → δ < 1`, `r / d → ρ < 1`,
`M = R C₀ᵀ` with `s₀ ≤ M Mᵀ ≤ s₁`, and `κ`, `a` as in the anisotropic residual theorem for the
target covariance `R H (R H)ᵀ`, the risk converges in probability to
`a / (1 - δ) + σ² δ / (1 - δ)`. No other layer covariance appears. -/
theorem tendsto_measure_structuredDeepAnisotropicRisk_deviation {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ}
    {δ ρ a h s0 s1 : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1)
    (hlow : ∀ k, ∀ j ≤ l k + 1, n k (l k + 1) ≤ n k j) (hpos : ∀ k, 0 < n k (l k + 1))
    (hm : ∀ k, n k (l k + 1) ≤ mm k) (htop : Tendsto (fun k => n k (l k + 1)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k + 1) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun k => (n k (l k + 1) : ℝ) / (n k 0 : ℝ)) atTop (𝓝 ρ))
    (B : ∀ k ℓ, Matrix (Fin (n k (ℓ + 1))) (Fin (n k (ℓ + 1))) ℝ)
    (C : ∀ k ℓ, Matrix (Fin (n k ℓ)) (Fin (n k ℓ)) ℝ) (hB : ∀ k ℓ, IsUnit (B k ℓ).det)
    (hC : ∀ k ℓ, IsUnit (C k ℓ).det) (R H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)
    (M : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) (hM : ∀ k, M k = R k * (C k 0)ᵀ)
    (hs0 : 0 < s0)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (hH : ∀ k, ‖R k * H k * (R k * H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = n k (l k + 1))
    (ha : Tendsto (fun k => κ k * (R k * H k * (R k * H k)ᵀ *
      (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / n k 0) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((Measure.pi fun _ : Fin (n k 0) => gaussianReal 0 1).prod
        (γ[mm k, n k 0].prod Γ[n k, l k + 1]))
      {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ ((√(n k 0))⁻¹ • H k *ᵥ x.1)) (Matrix.of x.2.1)
          (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2.2⟫)ᵀ) -
        (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have h := tendsto_measure_anisotropicRisk_deviation (mm := mm) (d := fun k => n k 0)
    (r := fun k => n k (l k + 1)) σ_sq hδ1 hm hδ hρ1 hpos
    (fun k => hlow k 0 (Nat.zero_le _)) htop hratio hs0 M (fun k => R k * H k) hM0 hM1 hH κ hκ0
    hκ ha hε
  refine h.congr fun k => ?_
  have e (g : Fin (n k 0) → ℝ) : R k *ᵥ ((√(n k 0))⁻¹ • H k *ᵥ g) =
      (√(n k 0))⁻¹ • (R k * H k) *ᵥ g := by
    simp only [mulVec_smul, mulVec_mulVec]
  simp only [e, hM k]
  refine (measure_structuredDeepRandomRisk_eq (n k) (l k) (hlow k) (hm k) (B k) (C k) (hB k)
    (hC k) (R k) σ_sq (θ := fun g => (√(n k 0))⁻¹ • (R k * H k) *ᵥ g)
    ((by fun_prop : Continuous fun g : Fin (n k 0) → ℝ =>
      (√(n k 0))⁻¹ • (R k * H k) *ᵥ g).measurable) _
    (s := {y | ε ≤ |y - (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|})
    (measurableSet_le measurable_const (by fun_prop))).symm

/-- **The isotropic teacher** (Zavatone-Veth, Corollary 12.3.4, equation (12.27), second case).
When the covariance of the target equals that of the features, as for an isotropic teacher behind
structured data and orthogonal first layer covariance, `a = κ ρ`: the risk converges to
`κ ρ / (1 - δ) + σ² δ / (1 - δ)`, with `κ` the limit of the effective regularization. -/
theorem tendsto_measure_structuredDeepMatchedRisk_deviation {n : ℕ → ℕ → ℕ} {l mm : ℕ → ℕ}
    {δ ρ s0 s1 κlim : ℝ} (σ_sq : ℝ) (hδ1 : δ < 1)
    (hlow : ∀ k, ∀ j ≤ l k + 1, n k (l k + 1) ≤ n k j) (hpos : ∀ k, 0 < n k (l k + 1))
    (hm : ∀ k, n k (l k + 1) ≤ mm k) (htop : Tendsto (fun k => n k (l k + 1)) atTop atTop)
    (hδ : Tendsto (fun k => (n k (l k + 1) : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun k => (n k (l k + 1) : ℝ) / (n k 0 : ℝ)) atTop (𝓝 ρ))
    (B : ∀ k ℓ, Matrix (Fin (n k (ℓ + 1))) (Fin (n k (ℓ + 1))) ℝ)
    (C : ∀ k ℓ, Matrix (Fin (n k ℓ)) (Fin (n k ℓ)) ℝ) (hB : ∀ k ℓ, IsUnit (B k ℓ).det)
    (hC : ∀ k ℓ, IsUnit (C k ℓ).det) (R H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)
    (M : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) (hM : ∀ k, M k = R k * (C k 0)ᵀ)
    (hH : ∀ k, R k * H k * (R k * H k)ᵀ = M k * (M k)ᵀ) (hs0 : 0 < s0)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = n k (l k + 1))
    (hκlim : Tendsto κ atTop (𝓝 κlim)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((Measure.pi fun _ : Fin (n k 0) => gaussianReal 0 1).prod
        (γ[mm k, n k 0].prod Γ[n k, l k + 1]))
      {x | ε ≤ |conditionalRisk σ_sq (R k *ᵥ ((√(n k 0))⁻¹ • H k *ᵥ x.1)) (Matrix.of x.2.1)
          (R k * (matrixProduct (n k) (l k + 1) ⟪B k, C k, x.2.2⟫)ᵀ) -
        (κlim * ρ / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  refine tendsto_measure_structuredDeepAnisotropicRisk_deviation (h := s1) σ_sq hδ1 hlow hpos hm
    htop hδ hρ1 hratio B C hB hC R H M hM hs0 hM0 hM1 (fun k => by rw [hH]; exact hM1 k) κ hκ0
    hκ ?_ hε
  refine (hκlim.mul hratio).congr fun k => ?_
  rw [hH, hκ, mul_div_assoc]

end LinearRegression.DoubleDescent
