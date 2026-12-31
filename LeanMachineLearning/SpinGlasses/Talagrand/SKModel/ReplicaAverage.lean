/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.FiniteProductBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

/-!
# The calculus of SK replica averages

For the SK model with `N + 1` spins, the `n`-replica average `ν Φ = 𝔼_g ⟨Φ⟩_g^{⊗n}` (the
hypothesis `skReplicaAverage% N β h ν n`) is a positive, normalized linear functional of the
observable `Φ`.  This file collects these elementary properties, which Talagrand uses
throughout Chapter 1 without comment.

## Main declarations

* `SpinGlasses.integrable_integral_sk_replica`: the Gibbs average is integrable in the disorder.
* `SpinGlasses.sk_replica_avg_calculus`: `ν` is additive, homogeneous, monotone and normalized;
  `SpinGlasses.sk_replica_avg_finset_sum` for finite combinations.
* `SpinGlasses.sk_avg_nonneg`, `SpinGlasses.abs_sk_avg_sub_avg_le`: `ν(f) ≥ 0` for `f ≥ 0`, and
  `|ν(f) - ν(g)| ≤ ν(G)` if `|f - g| ≤ G`.
* `SpinGlasses.sk_nu_sq_le`, `SpinGlasses.sk_nu_abs_le`: `ν(f)² ≤ ν(f²)` and `|ν(f)| ≤ ν(|f|)`.
* `SpinGlasses.sk_nu_marginal_inj`, `SpinGlasses.sk_nu_pair_marginal`: an observable of some of the
  replicas has the same average under any number of replicas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

/-- The SK energy of a fixed configuration is measurable in the disorder (the written-out energy
of `skReplicaAverage%`). -/
theorem measurable_sk_energy_disorder (N : ℕ) (β h : ℝ) (a : Fin (N + 1) → ℤˣ) :
    Measurable fun g : FinPairs (N + 1) → ℝ =>
      (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      h * ∑ i : Fin (N + 1), (a i : ℝ) := by
  fun_prop

/-- The `n`-replica SK average of an observable is an integrable function of the disorder. -/
theorem integrable_integral_sk_replica (N n : ℕ) (β h : ℝ)
    (Φ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    Integrable (fun g : FinPairs (N + 1) → ℝ => ∫ σ : Fin n → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))))
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
  integrable_integral_pi_count_tilted_det
    (fun a => (measurable_sk_energy_disorder N β h a).aemeasurable) Φ

/-- **Monotonicity of the `n`-replica SK average.** -/
theorem integral_integral_sk_replica_mono (N n : ℕ) (β h : ℝ)
    {Φ Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ} (hΦΨ : ∀ σ, Φ σ ≤ Ψ σ) :
    ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
    ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, Ψ σ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
  integral_gibbs_mono _ _ (fun a => (measurable_sk_energy_disorder N β h a).aemeasurable) hΦΨ

/-- **Affine behaviour of the `n`-replica SK average.** -/
theorem integral_integral_sk_replica_affine (N n : ℕ) (β h a b : ℝ)
    (Φ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, (a * Φ σ + b)
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun τ : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (τ p.val.1 : ℝ) * (τ p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (τ i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
    a * ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun τ : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (τ p.val.1 : ℝ) * (τ p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (τ i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) + b := by
  have hin (g : FinPairs (N + 1) → ℝ) : ∫ σ : Fin n → Fin (N + 1) → ℤˣ, (a * Φ σ + b)
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun τ : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (τ p.val.1 : ℝ) * (τ p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (τ i : ℝ))) =
      a * ∫ σ : Fin n → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
        (fun τ : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (τ p.val.1 : ℝ) * (τ p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (τ i : ℝ))) + b := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
    simp
  simp only [hin]
  rw [integral_add ((integrable_integral_sk_replica N n β h Φ).const_mul a) (integrable_const b),
    integral_const_mul]
  simp

/-- Finite combinations commute with an `n`-replica SK average. -/
theorem sk_replica_avg_finset_sum (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (Φ : ι → (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    ν (fun σ => ∑ j ∈ s, c j * Φ j σ) = ∑ j ∈ s, c j * ν (Φ j) := by
  simp only [hν]
  exact integral_gibbs_finset_sum (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    (R := Fin n) _ (fun a => (measurable_sk_energy_disorder N β h a).aemeasurable) s c Φ

/-- An `n`-replica SK average is additive. -/
theorem sk_replica_avg_add (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (Φ Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    ν (fun σ => Φ σ + Ψ σ) = ν Φ + ν Ψ := by
  simpa only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] using
    sk_replica_avg_finset_sum N n β h ν hν (Finset.univ : Finset (Fin 2)) (fun _ => 1) ![Φ, Ψ]

/-- An `n`-replica SK average is homogeneous. -/
theorem sk_replica_avg_smul (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (c : ℝ) (Φ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    ν (fun σ => c * Φ σ) = c * ν Φ := by
  simp only [hν, integral_const_mul]

/-- An `n`-replica SK average is monotone. -/
theorem sk_replica_avg_mono (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (Φ Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (hΦΨ : ∀ σ, Φ σ ≤ Ψ σ) :
    ν Φ ≤ ν Ψ := by
  rw [hν, hν]
  exact integral_integral_sk_replica_mono N n β h hΦΨ

/-- An `n`-replica SK average is normalized. -/
theorem sk_replica_avg_const (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (c : ℝ) : ν (fun _ => c) = c := by
  simp [hν]

/-- **Calculus of an `n`-replica SK average.**  An average `ν` of observables of `n` replicas,
`ν Φ = 𝔼 ⟨Φ⟩`, is additive, homogeneous, monotone and normalized. -/
theorem sk_replica_avg_calculus (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n) :
    (∀ Φ Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ, ν (fun σ => Φ σ + Ψ σ) = ν Φ + ν Ψ) ∧
    (∀ (c : ℝ) (Φ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ), ν (fun σ => c * Φ σ) = c * ν Φ) ∧
    (∀ Φ Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, Φ σ ≤ Ψ σ) → ν Φ ≤ ν Ψ) ∧
    (∀ c : ℝ, ν (fun _ => c) = c) :=
  ⟨sk_replica_avg_add N n β h ν hν,
   sk_replica_avg_smul N n β h ν hν,
   sk_replica_avg_mono N n β h ν hν,
   sk_replica_avg_const N n β h ν hν⟩

/-- An `n`-replica SK average of a nonnegative observable is nonnegative. -/
theorem sk_avg_nonneg (N : ℕ) (β h : ℝ) (n : ℕ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (Φ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (hΦ : ∀ σ, 0 ≤ Φ σ) : 0 ≤ ν Φ := by
  obtain ⟨-, -, hmono, hconst⟩ := sk_replica_avg_calculus N n β h ν hν
  have := hmono (fun _ => 0) Φ hΦ
  rwa [hconst] at this

/-- Two observables of `n` replicas that differ by at most `G` have averages that differ by at most
the average of `G`. -/
theorem abs_sk_avg_sub_avg_le (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν n)
    {f g G : (Fin n → Fin (N + 1) → ℤˣ) → ℝ} (hfg : ∀ σ, |f σ - g σ| ≤ G σ) :
    |ν f - ν g| ≤ ν G := by
  obtain ⟨hadd, hsmul, hmono, -⟩ := sk_replica_avg_calculus N n β h ν hν
  exact LinearMap.abs_sub_apply_le ⟨⟨ν, hadd⟩, hsmul⟩ hmono hfg

/-- **Cauchy-Schwarz for an `n`-replica SK average:** `ν(f)² ≤ ν(f²)`. -/
theorem sk_nu_sq_le (N n : ℕ) (β h : ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) : ν f ^ 2 ≤ ν (fun σ => f σ ^ 2) := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N n β h ν hν
  exact LinearMap.sq_apply_le_apply_sq
    ⟨⟨ν, hadd⟩, hsmul⟩ hmono (hconst 1).le f

section Marginals

variable (N : ℕ) (β h : ℝ)

/-- **Marginal of an `m`-replica SK average along an injection of the replicas.** -/
theorem sk_nu_marginal_inj {k m : ℕ}
    (νk : ((Fin k → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hνk : skReplicaAverage% N β h νk k)
    (νm : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hνm : skReplicaAverage% N β h νm m)
    {ρ : Fin k → Fin m} (hρ : Function.Injective ρ)
    (Φ : (Fin k → Fin (N + 1) → ℤˣ) → ℝ) :
    νm (fun σ => Φ (fun r => σ (ρ r))) = νk Φ := by
  rw [hνm, hνk]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact integral_pi_comp_injective _ hρ Φ (measurable_of_finite _).aestronglyMeasurable

/-- **Two-replica marginal of an `m`-replica SK average:** a function of two distinct replicas
`x ≠ y` has the same average as under two replicas. -/
theorem sk_nu_pair_marginal (m : ℕ)
    (ν : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν m)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {x y : Fin m} (hxy : x ≠ y) (H : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ) :
    ν (fun σ => H (σ x) (σ y)) = ν₂ (fun σ => H (σ 0) (σ 1)) := by
  have hρ : Function.Injective (![x, y] : Fin 2 → Fin m) := Matrix.injective_pair_iff_ne.2 hxy
  simpa using sk_nu_marginal_inj N β h ν₂ hν₂ ν hν hρ
    (fun σ : Fin 2 → Fin (N + 1) → ℤˣ => H (σ 0) (σ 1))

/-- `|ν(Z)| ≤ ν(|Z|)` for an `m`-replica SK average. -/
theorem sk_nu_abs_le (m : ℕ)
    (ν : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν m)
    (Z : (Fin m → Fin (N + 1) → ℤˣ) → ℝ) : |ν Z| ≤ ν (fun σ => |Z σ|) := by
  obtain ⟨hadd, hsmul, hmono, -⟩ := sk_replica_avg_calculus N m β h ν hν
  exact LinearMap.abs_apply_le_apply_abs ⟨⟨ν, hadd⟩, hsmul⟩ hmono Z

end Marginals

end SpinGlasses
