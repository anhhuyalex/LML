/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapSecondMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricSolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionalTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# The overlaps of the Hopfield model around the replica-symmetric solution

Let `(μ, q, r)` be the solution of the replica-symmetric equations at the load `α = M / N`, and let
`ρ = α (1 - β (1 - q)²) / (1 - β (1 - q))²`. For `M ≤ m⁴ N / (L β)` the mean square distances of
`m_{k₀}`, `R_{1,2}`, `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` and `∑_{k ≠ k₀} m_k²` to `μ`, `q`, `r` and `ρ` are
at most `K / N`. The mean square distances to the means are bounded in `OverlapSecondMoments.lean`,
and the distances of the means to the solution are bounded in `ReplicaSymmetricConvergence.lean`.

## Main results

* `SpinGlasses.exists_const_overlap_sub_replicaSymmetric_sq_le`: the four mean square distances.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.7.1 and
  Equation (10.98). The book proves the theorem in a larger region.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

/-- The mean square distance to `y` is at most twice the one to `x`, plus `2 (x - y)²`. -/
private theorem integral_integral_sq_sub_le_of_abs_sub_le {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure S}
    [∀ ω, IsProbabilityMeasure (G ω)] {F : Ω → S → ℝ} {x y K K' N : ℝ} (hN : 1 ≤ N)
    (hF : ∀ ω, MemLp (F ω) 2 (G ω))
    (hG : ∀ c, Integrable (fun ω => ∫ s, (F ω s - c) ^ 2 ∂G ω) P)
    (h1 : ∫ ω, ∫ s, (F ω s - x) ^ 2 ∂G ω ∂P ≤ K / N) (h2 : |x - y| ≤ K' / N) :
    ∫ ω, ∫ s, (F ω s - y) ^ 2 ∂G ω ∂P ≤ 2 * (K + K' ^ 2) / N := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have h3 : (x - y) ^ 2 ≤ K' ^ 2 / N := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hN0 (le_self_pow₀ hN two_ne_zero)
  refine (integral_integral_sub_const_sq_le_two_mul hF hG x y).trans ?_
  rw [mul_div_assoc, add_div]
  linarith

/-- **Fluctuations of order `K / N` around the replica-symmetric solution.** There is `L ≥ 1` such
that for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following
property. Let the pattern `k₀` be identically one and the other entries of the `M` patterns
independent uniform signs, and let `N ≥ 1` and `M ≤ m⁴ N / (L β)`. Let `(μ, q, r)` solve the
replica-symmetric equations at the load `α = M / N` near `(m², m)`, and let
`ρ = α (1 - β (1 - q)²) / (1 - β (1 - q))²`. Under the disorder and the Gibbs measure, each of the
following has a mean square of at most `K / N`:
* `m_{k₀} - μ`;
* `∑_{k ≠ k₀} m_k² - ρ`;
* `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²) - r`;
* `R_{1,2} - q`. -/
theorem exists_const_overlap_sub_replicaSymmetric_sq_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β β h m μ q r →
      ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ - μ) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 -
            Fintype.card κ / Fintype.card ι * (1 - β * (1 - q) ^ 2) / (1 - β * (1 - q)) ^ 2) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
                hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k - r) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - q) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_hopfieldGibbs_overlap_fluctuation_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_overlap_sub_replicaSymmetric_le.{u, v, w}
  refine ⟨L₀ + L₁, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₀, hK₀, H₀⟩ := H₀ hβ hh hm hroot
  obtain ⟨-, K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  refine ⟨2 * (K₀ + K₁ ^ 2), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload μ q r hS
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hβ0 : 0 < β := one_pos.trans hβ
  have hNr : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨a1, a2, a3, a4⟩ := H₀ k₀ hζ hN (hopfield_load_mono (by linarith) (by linarith)
      hβ0 hNr hload)
  obtain ⟨b1, b4, b2, b3⟩ := H₁ k₀ hζ hN (hopfield_load_mono (by linarith)
    (by linarith) hβ0 hNr hload) hS
  have hprob (η : ι → κ → ℤˣ) : IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, η] :=
    isProbabilityMeasure_tilted .of_finite
  have hint (Φ : (ι × κ → ℤˣ) → ℝ) : Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable Φ
  exact ⟨integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ σ, (hopfieldMagnetization (fun i k => a (i, k)) σ k₀ - c) ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)]) a1 b1,
    integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => a (i, k)) σ k ^ 2 - c) ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)]) a2 b2,
    integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => a (i, k)) x.1 k *
          hopfieldMagnetization (fun i k => a (i, k)) x.2 k - c) ^ 2
        ∂(hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)].prod
          hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)])) a3 b3,
    integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ x, ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
        ∂(hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)].prod
          hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)])) a4 b4⟩

end SpinGlasses
