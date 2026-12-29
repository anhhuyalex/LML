/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Disorder
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Bounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TemperatureDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import TauCeti.Probability.Distributions.Gaussian.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Energy
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.SiteSymmetry

/-!
# The free energy of the vector SK model and its temperature derivative

`p_N(β, μ) = N⁻¹ 𝔼 log ∫ exp (-H_N) dμ^{⊗N}` (Talagrand Eq. (1.360) and the definition of `p_N`).
Its
derivative in `β` is `(β/N) ∑_{i<j} 𝔼 (⟨s_{ij}²⟩ - ⟨s_{ij}⟩²) / N` with `s_{ij} = ∑ᵤ ξ(σᵢ)ᵤ ξ(σⱼ)ᵤ`
(first display in the proof of Theorem 1.12.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- The free energy `p_N(β, μ) = N⁻¹ 𝔼 log ∫ exp (-H_N(σ)) dμ^{⊗N}(σ)` of the vector SK model
with i.i.d. standard Gaussian couplings. -/
noncomputable def skVectorFreeEnergy {d : ℕ} (μ : Measure α) (ξ : α → Fin d → ℝ) (N : ℕ)
    (β : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∫ σ : Fin N → α,
    Real.exp (skVectorEnergy N β g (fun i => ξ (σ i))) ∂(Measure.pi fun _ : Fin N => μ))
    ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)

/-- The defining formula of `skVectorFreeEnergy`, for rewriting. -/
theorem skVectorFreeEnergy_def {d : ℕ} (μ : Measure α) (ξ : α → Fin d → ℝ) (N : ℕ) (β : ℝ) :
    skVectorFreeEnergy μ ξ N β =
      (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∫ σ : Fin N → α,
      Real.exp (skVectorEnergy N β g (fun i => ξ (σ i))) ∂(Measure.pi fun _ : Fin N => μ))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := rfl

/-- The normalized pair feature `X_{ij}(σ) = N^{-1/2} ∑ᵤ ξ(σᵢ)ᵤ ξ(σⱼ)ᵤ`. -/
noncomputable def skVectorPairFeature {d : ℕ} (ξ : α → Fin d → ℝ) (N : ℕ) (p : FinPairs N)
    (σ : Fin N → α) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ u, ξ (σ p.val.1) u * ξ (σ p.val.2) u

omit [MeasurableSpace α] in
/-- The defining formula of `skVectorPairFeature`, for rewriting. -/
theorem skVectorPairFeature_def {d : ℕ} (ξ : α → Fin d → ℝ) (N : ℕ) (p : FinPairs N) (σ : Fin N → α)
    :
    skVectorPairFeature ξ N p σ =
      (Real.sqrt N)⁻¹ * ∑ u, ξ (σ p.val.1) u * ξ (σ p.val.2) u := rfl

/-- The pair features are measurable. -/
theorem measurable_skVectorPairFeature {d : ℕ} (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (N : ℕ) (p : FinPairs N) :
    Measurable (skVectorPairFeature ξ N p) :=
  measurable_const.mul (Finset.measurable_sum _ fun u _ =>
    ((hξ u).comp (measurable_pi_apply _)).mul ((hξ u).comp (measurable_pi_apply _)))

omit [MeasurableSpace α] in
/-- The pair features of spins of squared radius at most `d` are at most `N^{-1/2} d`. -/
theorem abs_skVectorPairFeature_le {d : ℕ} (ξ : α → Fin d → ℝ) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d)
    (N : ℕ) (p : FinPairs N) (σ : Fin N → α) :
    |skVectorPairFeature ξ N p σ| ≤ (Real.sqrt N)⁻¹ * d := by
  rw [skVectorPairFeature_def, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  gcongr
  exact abs_sum_spin_mul_spin_le ξ hbound _ _

omit [MeasurableSpace α] in
theorem skVectorEnergy_eq_sum_features {d : ℕ} (ξ : α → Fin d → ℝ) (N : ℕ) (β : ℝ)
    (g : FinPairs N → ℝ) (σ : Fin N → α) :
    skVectorEnergy N β g (fun i => ξ (σ i)) =
      ∑ p, g p * (β * skVectorPairFeature ξ N p σ) := by
  simp only [skVectorEnergy_def, skVectorPairFeature_def]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The temperature derivative of the free energy** (proof of Theorem 1.12.3).  The derivative of
`β ↦ 𝔼 log ∫ exp (-H_N) dμ^{⊗N}` is `β ∑_p 𝔼 (⟨X_p²⟩ - ⟨X_p⟩²)` with `X_p` the normalized pair
features. -/
theorem hasDerivAt_skVectorLogPartition {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (N : ℕ) (β : ℝ) :
    HasDerivAt (fun b => ∫ g : FinPairs N → ℝ, Real.log (∫ σ : Fin N → α,
        Real.exp (skVectorEnergy N b g (fun i => ξ (σ i))) ∂(Measure.pi fun _ : Fin N => μ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (β * ∑ p : FinPairs N, ∫ g : FinPairs N → ℝ,
        (∫ σ, skVectorPairFeature ξ N p σ ^ 2 ∂(Measure.pi fun _ : Fin N => μ).tilted
            (fun σ => skVectorEnergy N β g fun i => ξ (σ i)) -
          (∫ σ, skVectorPairFeature ξ N p σ ∂(Measure.pi fun _ : Fin N => μ).tilted
            fun σ => skVectorEnergy N β g fun i => ξ (σ i)) ^ 2)
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) β := by
  simpa only [skVectorEnergy_eq_sum_features] using
    hasDerivAt_integral_log_partition_temperature (μ := Measure.pi fun _ : Fin N => μ)
      (P := Measure.pi fun _ : FinPairs N => gaussianReal 0 1) (g := fun p g => g p)
      (measurable_skVectorPairFeature ξ hξ N) (abs_skVectorPairFeature_le ξ hbound N)
      IsGaussian.hasGaussianLaw_id integral_pi_gaussianReal_coord
      integral_pi_gaussianReal_coord_mul β

omit [MeasurableSpace α] in
/-- **Pair features and overlaps.**  The sum over pairs `i < j` of the product of the normalized
pair features of two configurations is half the sum of the squared overlaps minus the diagonal:
`∑_p X_p(σ) X_p(τ) = (2N)⁻¹ ∑ᵤᵥ ((∑ᵢ ξ(σᵢ)ᵤ ξ(τᵢ)ᵥ)² - ∑ᵢ (ξ(σᵢ)ᵤ ξ(τᵢ)ᵥ)²)`. -/
theorem sum_skVectorPairFeature_mul {d : ℕ} (ξ : α → Fin d → ℝ) (N : ℕ) (σ τ : Fin N → α) :
    ∑ p : FinPairs N, skVectorPairFeature ξ N p σ * skVectorPairFeature ξ N p τ =
      (2 * (N : ℝ))⁻¹ * ∑ u, ∑ v, ((∑ i, ξ (σ i) u * ξ (τ i) v) ^ 2 -
        ∑ i, (ξ (σ i) u * ξ (τ i) v) ^ 2) := by
  have hN : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ :=
    Real.inv_sqrt_mul_self (Nat.cast_nonneg N)
  have h1 : ∀ p : FinPairs N, skVectorPairFeature ξ N p σ * skVectorPairFeature ξ N p τ =
      (N : ℝ)⁻¹ * ∑ u, ∑ v, (ξ (σ p.val.1) u * ξ (τ p.val.1) v) *
        (ξ (σ p.val.2) u * ξ (τ p.val.2) v) := fun p => by
    simp only [skVectorPairFeature_def]
    rw [show (Real.sqrt N)⁻¹ * (∑ u, ξ (σ p.val.1) u * ξ (σ p.val.2) u) *
        ((Real.sqrt N)⁻¹ * ∑ v, ξ (τ p.val.1) v * ξ (τ p.val.2) v) =
        ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) * ((∑ u, ξ (σ p.val.1) u * ξ (σ p.val.2) u) *
          ∑ v, ξ (τ p.val.1) v * ξ (τ p.val.2) v) by ring, hN, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have hswap : ∑ p : FinPairs N, ∑ u, ∑ v, (ξ (σ p.val.1) u * ξ (τ p.val.1) v) *
        (ξ (σ p.val.2) u * ξ (τ p.val.2) v) =
      ∑ u, ∑ v, ∑ p : FinPairs N, (ξ (σ p.val.1) u * ξ (τ p.val.1) v) *
        (ξ (σ p.val.2) u * ξ (τ p.val.2) v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hswap]
  have hpair : ∀ u v, ∑ p : FinPairs N, (ξ (σ p.val.1) u * ξ (τ p.val.1) v) *
      (ξ (σ p.val.2) u * ξ (τ p.val.2) v) = ((∑ i, ξ (σ i) u * ξ (τ i) v) ^ 2 -
        ∑ i, (ξ (σ i) u * ξ (τ i) v) ^ 2) / 2 := fun u v =>
    sum_finPairs_mul_eq_sub_sum_sq_div_two N (fun i => ξ (σ i) u * ξ (τ i) v)
  simp only [hpair]
  rw [mul_inv]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- **Gibbs variance as a two-replica average.**  For a probability measure `ν` and a
square-integrable feature `X`, `⟨X²⟩ - ⟨X⟩² = ∫ (X(σ¹)² - X(σ¹) X(σ²)) d(ν ⊗ ν)`. -/
theorem variance_eq_integral_pi_two {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {X : β → ℝ} (hX : MemLp X 2 ν) :
    ∫ a, X a ^ 2 ∂ν - (∫ a, X a ∂ν) ^ 2 =
      ∫ σ : Fin 2 → β, (X (σ 0) ^ 2 - X (σ 0) * X (σ 1)) ∂(Measure.pi fun _ : Fin 2 => ν) := by
  have hev : ∀ i : Fin 2, MemLp (fun σ : Fin 2 → β => X (σ i)) 2
      (Measure.pi fun _ : Fin 2 => ν) := fun i =>
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 => ν) i)
  have h0 : ∫ σ : Fin 2 → β, X (σ 0) ^ 2 ∂(Measure.pi fun _ : Fin 2 => ν) = ∫ a, X a ^ 2 ∂ν :=
    integral_pi_eval ν 0 (fun a => X a ^ 2) (hX.aestronglyMeasurable.pow 2)
  have h1 : ∫ σ : Fin 2 → β, X (σ 0) * X (σ 1) ∂(Measure.pi fun _ : Fin 2 => ν) =
      (∫ a, X a ∂ν) ^ 2 := by
    rw [integral_pi_fin_two_mul_fun ν X X, sq]
  have hi0 : Integrable (fun σ : Fin 2 → β => X (σ 0) ^ 2) (Measure.pi fun _ : Fin 2 => ν) :=
    (hev 0).integrable_sq
  have hi1 : Integrable (fun σ : Fin 2 → β => X (σ 0) * X (σ 1))
      (Measure.pi fun _ : Fin 2 => ν) := (hev 0).integrable_mul (hev 1)
  rw [integral_sub hi0 hi1, h0, h1]

section GibbsVariance

variable {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
  (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) {N : ℕ}
include hξ hbound

omit [IsProbabilityMeasure μ] in
/-- The two-replica function whose Gibbs average is the variance of a pair feature is measurable
and bounded. -/
private theorem measurable_and_exists_abs_pairFeature_sub_le (p : FinPairs (N + 1)) :
    Measurable (fun σ : Fin 2 → Fin (N + 1) → α => skVectorPairFeature ξ (N + 1) p (σ 0) ^ 2 -
        skVectorPairFeature ξ (N + 1) p (σ 0) * skVectorPairFeature ξ (N + 1) p (σ 1)) ∧
      ∃ M, ∀ σ : Fin 2 → Fin (N + 1) → α, |skVectorPairFeature ξ (N + 1) p (σ 0) ^ 2 -
        skVectorPairFeature ξ (N + 1) p (σ 0) * skVectorPairFeature ξ (N + 1) p (σ 1)| ≤ M := by
  have hm (i : Fin 2) : Measurable fun σ : Fin 2 → Fin (N + 1) → α =>
      skVectorPairFeature ξ (N + 1) p (σ i) :=
    (measurable_skVectorPairFeature ξ hξ (N + 1) p).comp (measurable_pi_apply i)
  have hb := abs_skVectorPairFeature_le ξ hbound (N + 1) p
  exact ⟨((hm 0).pow_const 2).sub ((hm 0).mul (hm 1)), _, fun σ => (abs_sub _ _).trans
    (add_le_add ((abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb _) 2))
      (abs_mul_le_mul_of_abs_le (hb _) (hb _)))⟩

/-- The Gibbs variance of a pair feature as a two-replica average. -/
private theorem gibbsVariance_skVectorPairFeature_eq (β : ℝ) (g : FinPairs (N + 1) → ℝ)
    (p : FinPairs (N + 1)) :
    (∫ σ : Fin (N + 1) → α, skVectorPairFeature ξ (N + 1) p σ ^ 2
          ∂((Measure.pi fun _ : Fin (N + 1) => μ).tilted
            (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i))))) -
        (∫ σ : Fin (N + 1) → α, skVectorPairFeature ξ (N + 1) p σ
          ∂((Measure.pi fun _ : Fin (N + 1) => μ).tilted
            (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i))))) ^ 2 =
      ∫ σ : Fin 2 → Fin (N + 1) → α, (skVectorPairFeature ξ (N + 1) p (σ 0) ^ 2 -
          skVectorPairFeature ξ (N + 1) p (σ 0) * skVectorPairFeature ξ (N + 1) p (σ 1))
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i)))) := by
  have := isProbabilityMeasure_tilted_skVectorEnergy μ ξ hξ hbound N β g
  exact variance_eq_integral_pi_two _ (MemLp.of_bound
    (measurable_skVectorPairFeature ξ hξ _ p).aestronglyMeasurable _
      (ae_of_all _ (abs_skVectorPairFeature_le ξ hbound _ p)))

/-- The Gibbs-covariance sum over pairs, written through the squared overlaps of two replicas
(`∑_p (⟨X_p²⟩ - ⟨X_p⟩²) = ⟨(2M)⁻¹ ∑ᵤᵥ (S₀₀² - D₀₀ - S₀₁² + D₀₁)⟩`). -/
theorem sum_skVectorPairFeature_gibbsVariance_eq (β : ℝ) (g : FinPairs (N + 1) → ℝ) :
    ∑ p : FinPairs (N + 1),
      ((∫ σ : Fin (N + 1) → α, skVectorPairFeature ξ (N + 1) p σ ^ 2
          ∂((Measure.pi fun _ : Fin (N + 1) => μ).tilted
            (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i))))) -
        (∫ σ : Fin (N + 1) → α, skVectorPairFeature ξ (N + 1) p σ
          ∂((Measure.pi fun _ : Fin (N + 1) => μ).tilted
            (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i))))) ^ 2) =
      ∫ σ : Fin 2 → Fin (N + 1) → α, (2 * ((N : ℝ) + 1))⁻¹ * ∑ u, ∑ v,
          (((∑ i, ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2) -
            ((∑ i, ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2))
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i)))) := by
  have := isProbabilityMeasure_tilted_skVectorEnergy μ ξ hξ hbound N β g
  simp only [gibbsVariance_skVectorPairFeature_eq μ ξ hξ hbound]
  rw [← integral_finsetSum _ fun p _ => (measurable_and_exists_abs_pairFeature_sub_le ξ hξ hbound
    p).elim fun hm hb => integrable_of_measurable_bound hm hb.choose_spec]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h0 := sum_skVectorPairFeature_mul ξ (N + 1) (σ 0) (σ 0)
  have h1 := sum_skVectorPairFeature_mul ξ (N + 1) (σ 0) (σ 1)
  simp only [Finset.sum_sub_distrib, sq, Nat.cast_add, Nat.cast_one, mul_sub] at h0 h1 ⊢
  rw [h0, h1]

/-- **`∂p_{N+1}/∂β` through the squared overlaps** (proof of Theorem 1.12.3, first display). -/
theorem hasDerivAt_skVectorFreeEnergy (N : ℕ) (β : ℝ) :
    HasDerivAt (skVectorFreeEnergy μ ξ (N + 1))
      (((N : ℝ) + 1)⁻¹ * (β * ∫ g : FinPairs (N + 1) → ℝ,
        ∫ σ : Fin 2 → Fin (N + 1) → α, (2 * ((N : ℝ) + 1))⁻¹ * ∑ u, ∑ v,
          (((∑ i, ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2) -
            ((∑ i, ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2))
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun σ => skVectorEnergy (N + 1) β g (fun i => ξ (σ i))))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))) β := by
  have h := (hasDerivAt_skVectorLogPartition μ ξ hξ hbound (N + 1) β).const_mul
    (((N + 1 : ℕ) : ℝ)⁻¹)
  simp only [← skVectorFreeEnergy_def] at h
  refine h.congr_deriv ?_
  rw [← integral_finsetSum _ fun p _ => ?_]
  · simp only [sum_skVectorPairFeature_gibbsVariance_eq μ ξ hξ hbound, Nat.cast_add, Nat.cast_one]
  · simp only [gibbsVariance_skVectorPairFeature_eq μ ξ hξ hbound]
    obtain ⟨hm, hb⟩ := measurable_and_exists_abs_pairFeature_sub_le ξ hξ hbound p
    exact integrable_integral_skVectorEnergy μ ξ hξ β measurable_id _ hm hb

end GibbsVariance

end SpinGlasses
