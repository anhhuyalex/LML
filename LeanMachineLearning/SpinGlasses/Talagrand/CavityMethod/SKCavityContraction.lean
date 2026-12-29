/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDerivativeBound
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupledEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairHolder
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDomination
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityOuterDerivative

/-!
# Cavity interpolation bound (Talagrand's Proposition 1.6.5)

`|ν(f) - ν₀(f)|` is bounded by `2 n² β² exp(4 (n+2)² β²)` times a Hölder product of `ν(|f|^p)`
and `ν(|R_{1,2} - q|^r)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The cavity comparison in terms of one pair of replicas.**  If the averages of
`|f| |R_{ab} - q|` over `n + 2` replicas are at most `C` for all `a ≠ b`, then
`|ν(f) - ν₀(f)| ≤ 2 n² β² exp (4 (n + 2)² β²) C`.  Proposition 1.6.5 and Eq. (1.215) follow with
different bounds `C`. -/
theorem sk_cavity_nu_sub_nu_zero_le_of_pair_le (N n : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {C : ℝ}
    (hC : ∀ a b : Option (Option (Fin n)), a ≠ b →
      ∫ g, ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          |f (fun s => τ (some (some s)))| *
            |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ a i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ b i : ℝ)) - q|
          ∂(Measure.pi fun _ : Option (Option (Fin n)) =>
            Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ C) :
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    2 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) * C := by
  let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
  let dev : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun x y =>
    |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (x i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (y i : ℝ)) - q|
  have hsum := integral_integral_mul_replicaPair_sum_le
    (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    (fun g => Measure.count.tilted (Esk g)) (fun σ => |f σ|) dev
    (fun _ _ _ => Integrable.of_finite)
    (fun _ _ => integrable_integral_pi_count_tilted_det (g := fun a g => Esk g a)
      (fun a => (measurable_sk_energy_disorder N β h a).aemeasurable) _) hC
  rw [Fintype.card_fin] at hsum
  let Φ : ℝ → ℝ := fun s =>
    ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityPathEnergy N β q h s g' ω))
      ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
  have hd (s : ℝ) : ∃ D : ℝ, HasDerivAt Φ (Real.sin s * Real.cos s * D) s ∧
      (s ∈ Set.Icc (0 : ℝ) (π / 2) →
        |D| ≤ 4 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) * C) := by
    refine ⟨_, hasDerivAt_integral_sk_cavity_path_angle_offDiag N n β q h hq f _ (fun _ _ => rfl) s,
      fun hs => ?_⟩
    refine (abs_sk_cavity_angle_derivative_le N n β q h hq f _ (fun _ _ => rfl) dev
      (fun _ _ => rfl) hs).trans ?_
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hzero : Φ 0 = ∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
    integral_sk_cavity_path_zero N n β q h f
  rw [abs_sub_comm, ← hzero]
  exact (Real.abs_sub_le_half_of_exists_hasDerivAt hd).trans_eq (by ring)

/-- **Talagrand's Proposition 1.6.5 (Eq. (1.156))**, with the constant `exp (4 (n + 2)² β²)`
(the terms of Eq. (1.152) are averages over `n + 2` replicas, to which Lemma 1.6.4 applies with
`n + 2` replicas). -/
theorem sk_cavity_nu_sub_nu_zero_le (N n : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    2 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) *
      ((∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, |f σ| ^ p
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / p) *
      (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ r
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / r)) := by
  exact sk_cavity_nu_sub_nu_zero_le_of_pair_le N n β q h hq f fun a b hab =>
    integral_integral_abs_mul_pair_le_Lp_mul_Lq
      (fun x => (measurable_sk_energy_disorder N β h x).aemeasurable) hpr
      ((Option.some_injective _).comp (Option.some_injective _)) f
      (D := fun x y => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (x i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (y i : ℝ)) - q|) (fun _ _ => abs_nonneg _) hab

/-- **Talagrand's Proposition 1.8.1, Eq. (1.215), with `τ₁ = ∞`, `τ₂ = 1`.**  For a bounded
observable, `|ν(f) - ν₀(f)| ≤ 2 n² β² exp (4 (n+2)² β²) · sup |f| · ν(|R_{1,2} - q|)`. -/
theorem sk_cavity_nu_sub_nu_zero_le_of_abs_le (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {M : ℝ}
    (hM : ∀ σ, |f σ| ≤ M) :
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    2 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) * M *
      ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
  have hint {R : Type} [Fintype R] (Θ : (R → Fin (N + 1) → ℤˣ) → ℝ) :=
    integrable_integral_pi_count_tilted_det (P := Measure.pi fun _ : FinPairs (N + 1) =>
      gaussianReal 0 1) (g := fun a g => Esk g a)
      (fun a => (measurable_sk_energy_disorder N β h a).aemeasurable) Θ
  rw [mul_assoc _ M]
  refine sk_cavity_nu_sub_nu_zero_le_of_pair_le N n β q h hq f fun a b hab => ?_
  rw [← integral_const_mul]
  refine integral_mono (hint _) ((hint _).const_mul M) fun g => ?_
  dsimp only
  rw [← integral_pi_pair_eq_of_aestronglyMeasurable (Measure.count.tilted (Esk g)) hab
      (zero_ne_one' (Fin 2)) (fun x y =>
        |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (x i : ℝ)) ⬝ᵥ fun i => (y i : ℝ)) - q|)
      (measurable_of_finite _).aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun τ =>
    mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

/-- **Talagrand's Eq. (1.215) with `τ₁ = τ₂ = 2`** (Cauchy-Schwarz):
`|ν(f) - ν₀(f)| ≤ 2 n² β² exp (4 (n+2)² β²) ν(f²)^{1/2} ν((R_{1,2} - q)²)^{1/2}`. -/
theorem sk_cavity_nu_sub_nu_zero_le_two (N n : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    2 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) *
      (Real.sqrt (∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ ^ 2
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) *
      Real.sqrt (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))) := by
  have := sk_cavity_nu_sub_nu_zero_le N n β q h hq f Real.HolderConjugate.two_two
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at this
  exact this

end SpinGlasses
