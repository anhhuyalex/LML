/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisAlgebra
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The rectangular combination at the decoupled endpoint (Talagrand's Lemma 1.8.4)

At the decoupled endpoint of the cavity path, the derivative of the average of
`(ε₁ - ε₂)(ε₃ - ε₄) f⁻` is `β² (1 - 2 q + q̂) ν₀(f⁻ (R⁻₁₃ - R⁻₁₄ - R⁻₂₃ + R⁻₂₄))` with
`q̂ = 𝔼 tanh⁴ Y`.  The proof is Lemma 1.8.2 for the signed sum of the four pair covariances of the
rectangle (`sk_cavity_deriv_zero_pair_combo`); the sum over the replica families is evaluated in
`sk_cavity_replica_pair_sum_rect`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Talagrand's Lemma 1.8.4, Eq. (1.237)** (for the rectangle of replicas `i₁, i₂ | j₁, j₂`).
For an observable `f = f⁻ · (ε_{i₁} - ε_{i₂})(ε_{j₁} - ε_{j₂})` the first derivative at the
decoupled endpoint is `β² (1 - 2 q + q̂)` times the decoupled average of
`f⁻ (R⁻_{i₁ j₁} - R⁻_{i₁ j₂} - R⁻_{i₂ j₁} + R⁻_{i₂ j₂})`, where `q̂ = 𝔼 tanh⁴ Y` and
`R⁻_{ab} = (N+1)⁻¹ ∑_{i<N} σᵃ_i σᵇ_i`. -/
theorem sk_cavity_deriv_zero_rect (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1) = q)
    {i₁ i₂ j₁ j₂ : Fin n} (h13 : i₁ ≠ j₁) (h14 : i₁ ≠ j₂) (h23 : i₂ ≠ j₁) (h24 : i₂ ≠ j₂)
    (F : (Fin n → Fin N → ℤˣ) → ℝ)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
    (hf : ∀ σ, f σ = F (fun r i => σ r i.castSucc) *
      ((((σ i₁ (Fin.last N) : ℤˣ) : ℝ) - ((σ i₂ (Fin.last N) : ℤˣ) : ℝ)) *
        (((σ j₁ (Fin.last N) : ℤˣ) : ℝ) - ((σ j₂ (Fin.last N) : ℤˣ) : ℝ)))) :
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                skCavityPathKernel N β q (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, skCavityPathKernel N β q (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * skCavityPathKernel N β q (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    β ^ 2 * ((∫ z, Real.tanh (β * z * Real.sqrt q + h) ^ 4 ∂(gaussianReal 0 1)) - 2 * q + 1) *
      ∫ g', ∫ ρ : Fin n → Fin N → ℤˣ, F ρ *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ i₁ i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ j₁ i : ℝ)) -
            (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ i₁ i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ j₂ i : ℝ)) -
            (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ i₂ i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ j₁ i : ℝ)) +
            (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ i₂ i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ j₂ i : ℝ)))
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  -- the signed sum of the four pair covariances of the rectangle
  have H := sk_cavity_deriv_zero_pair_combo N n β q h
    ((integral_tanh_pow_mul_z_sqrt_eq β q h 2).symm.trans hfix) _ rfl (ι := Bool × Bool)
    (fun m => (if m.1 then 1 else -1) * if m.2 then 1 else -1)
    (x := fun m => if m.1 then i₁ else i₂) (y := fun m => if m.2 then j₁ else j₂)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) F
  have hpt (u₁ u₂ v₁ v₂ : ℝ) : 1 * 1 * (u₁ * v₁ - q) + 1 * -1 * (u₁ * v₂ - q) +
      (-1 * 1 * (u₂ * v₁ - q) + -1 * -1 * (u₂ * v₂ - q)) = (u₁ - u₂) * (v₁ - v₂) := by
    ring
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true,
    hpt] at H
  simp only [hf]
  refine H.trans ?_
  let Eo : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ := fun g' r => (Real.sqrt (N + 1))⁻¹ * β *
    (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) + h * ∑ i : Fin N, (r i : ℝ)
  let J : Option (Option (Fin n)) → Option (Option (Fin n)) → ℝ := fun a b =>
    ∫ g', ∫ ρ : Option (Option (Fin n)) → Fin N → ℤˣ, F (fun r => ρ (some (some r))) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ a i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ b i : ℝ)) - q)
      ∂(Measure.pi fun _ => Measure.count.tilted (Eo g'))
    ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
  -- the replica families collapse to the four pairs of the rectangle
  have S := sk_cavity_replica_pair_sum_rect (skCavityBCoef β q
    (∫ z, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1))) h13 h14 h23 h24 J
    fun a b => by simp only [J, dotProduct_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (congrArg (· * _) ?_))
    (S.trans ?_)
  · ring
  have hJ (a b : Fin n) : J (some (some a)) (some (some b)) = _ :=
    integral_congr_ae (ae_of_all _ fun g' => integral_pi_comp_injective _
      ((Option.some_injective _).comp (Option.some_injective _))
      (fun ρ : Fin n → Fin N → ℤˣ => F ρ * ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (ρ a i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ b i : ℝ)) - q))
      (measurable_of_finite _).aestronglyMeasurable)
  have hlin := integral_gibbs_finset_sum (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    (R := Fin n) Eo (fun a => by fun_prop) (Finset.univ : Finset (Bool × Bool))
    (fun m => (if m.1 then 1 else -1) * if m.2 then 1 else -1)
    (fun m ρ => F ρ * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (if m.1 then i₁ else i₂) i : ℝ)) ⬝ᵥ
      fun i : Fin N => (ρ (if m.2 then j₁ else j₂) i : ℝ)) - q))
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true,
    ← hJ] at hlin
  have hpt' (f a b c d : ℝ) : f * (a - b - c + d) = 1 * 1 * (f * (a - q)) +
      1 * -1 * (f * (b - q)) + (-1 * 1 * (f * (c - q)) + -1 * -1 * (f * (d - q))) := by
    ring
  simp only [hpt']
  rw [sk_at_eigenvalue_one_eq, integral_tanh_pow_mul_z_sqrt_eq]
  refine Eq.trans ?_ (congrArg (_ * ·) hlin.symm)
  ring

end SpinGlasses
