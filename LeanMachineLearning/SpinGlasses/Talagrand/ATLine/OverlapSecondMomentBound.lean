/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapMomentBound
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKSpinProductExpansion
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# Means of the overlap and of one spin at rate `1 / N`

Let `Θ` be a uniformly replica symmetric set of parameters `(β, h, q)` of the SK model, for example
the solutions of `q = 𝔼 tanh² (β √q Z + h)` with `h ≠ 0` in a compact set strictly below the de
Almeida–Thouless line. For every number `N` of spins the means of `R₁₂²` and of one spin differ from
their replica symmetric values by at most `C / N`, uniformly on `Θ`. These two numbers are the
partial derivatives of the free energy, up to simple factors.

## Main results

* `SpinGlasses.exists_forall_abs_sk_avg_overlap_sq_sub_le`: the means of `R₁₂²` and of one spin.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The mean of `X²` minus `q²`, in terms of the mean square error and of the error of the mean.
Here `ν` is linear and `ν 1 = 1`. -/
private theorem average_sq_sub_sq_eq {Ω : Type*} (ν : (Ω → ℝ) → ℝ)
    (hadd : ∀ f g : Ω → ℝ, ν (fun ω => f ω + g ω) = ν f + ν g)
    (hsmul : ∀ (c : ℝ) (f : Ω → ℝ), ν (fun ω => c * f ω) = c * ν f)
    (hconst : ∀ c : ℝ, ν (fun _ => c) = c) (X : Ω → ℝ) (q : ℝ) :
    ν (fun ω => X ω ^ 2) - q ^ 2 = ν (fun ω => (X ω - q) ^ 2) + 2 * q * (ν X - q) := by
  have h1 := hadd (fun ω => (X ω - q) ^ 2) fun ω => 2 * q * X ω + -q ^ 2
  have h2 := hadd (fun ω => 2 * q * X ω) fun _ => -q ^ 2
  rw [h2, hsmul, hconst] at h1
  have h3 : (fun ω => X ω ^ 2) = fun ω => (X ω - q) ^ 2 + (2 * q * X ω + -q ^ 2) :=
    funext fun ω => by ring
  rw [h3, h1]
  ring

/-- **The overlap and the magnetization at rate `1 / N`.** Let `Θ` be a uniformly replica symmetric
set. There is a constant `C` such that, for every `N` and all `(β, h, q) ∈ Θ`, the SK model with
`N + 1` spins at `(β, h)` satisfies `|𝔼 ⟨R₁₂²⟩ - q²| ≤ C / (N + 1)` and
`|𝔼 ⟨σ_{N+1}⟩ - 𝔼 tanh (β √q Z + h)| ≤ C / (N + 1)`. -/
theorem exists_forall_abs_sk_avg_overlap_sq_sub_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ C ≥ 0, ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₂ 2 →
        ∀ (ν₁ : ((Fin 1 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₁ 1 →
      |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) ^ 2) - q ^ 2| ≤ C / (N + 1) ∧
      |ν₁ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ)) -
        ∫ z, Real.tanh (β * √q * z + h) ∂gaussianReal 0 1| ≤ C / (N + 1) := by
  obtain ⟨B, hB⟩ := hΘ.exists_sq_le
  obtain ⟨δ, hδ, hAT⟩ := hΘ.exists_almeidaThouless_le
  obtain ⟨K, hK, hsecond⟩ := hΘ.exists_moment_le 1
  obtain ⟨K₁, hK₁, h1⟩ := exists_forall_abs_sk_avg_prod_last_spin_sub_le B hδ 1
  obtain ⟨K₂, hK₂, h2⟩ := exists_forall_abs_sk_avg_prod_last_spin_sub_le B hδ 2
  refine ⟨K + 2 * (K₂ * (K + 1)) + K₁ * (K + 1), by positivity, fun {β h q} hΘx => ?_⟩
  intro N ν₂ hν₂ ν₁ hν₁
  have hx := hΘ.fixedPoint hΘx
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hD := (le_abs_one_sub_of_almeidaThouless_le hx (hAT hΘx)).2
  have hU := hsecond β h q hΘx N
  rw [← hν₂, mul_one, pow_one] at hU
  have h6 := h1 (hB hΘx) hx hD N ν₁ hν₁ ν₂ hν₂
  have h7 := h2 (hB hΘx) hx hD N ν₂ hν₂ ν₂ hν₂
  simp only [Fin.prod_univ_one, pow_one, Fin.prod_univ_two, hx] at h6 h7
  obtain ⟨hadd, hsmul, -, hconst⟩ := sk_replica_avg_calculus N 2 β h ν₂ hν₂
  have h8 := sk_overlap_mul_eq_last_site_of_perm N 2 β h 0 ν₂ hν₂ 0 1 (fun _ => 1)
    fun _ _ => rfl
  simp only [mul_one, sub_zero] at h8
  rw [← h8] at h7
  set R : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ => (N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ))
  set U := ν₂ (fun σ => (R σ - q) ^ 2)
  have h9 := average_sq_sub_sq_eq ν₂ hadd hsmul hconst R q
  have hq := fixedPoint_mem_Icc hx
  have h10 : U + 1 / ((N : ℝ) + 1) ≤ (K + 1) / (N + 1) := by
    rw [add_div]
    exact add_le_add_left hU _
  have h11 := h7.trans (mul_le_mul_of_nonneg_left h10 hK₂)
  have h12 := h6.trans (mul_le_mul_of_nonneg_left h10 hK₁)
  have hU0 : 0 ≤ U := sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun _ => sq_nonneg _
  have h13 : |2 * q * (ν₂ R - q)| ≤ 2 * (K₂ * ((K + 1) / (N + 1))) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hq.1])]
    exact mul_le_mul (by linarith [hq.2]) h11 (abs_nonneg _) zero_le_two
  have h14 : (K + 2 * (K₂ * (K + 1)) + K₁ * (K + 1)) / ((N : ℝ) + 1) =
      K / (N + 1) + 2 * (K₂ * ((K + 1) / (N + 1))) + K₁ * ((K + 1) / (N + 1)) := by ring
  have h15 : 0 ≤ K / ((N : ℝ) + 1) := by positivity
  have h16 : 0 ≤ K₁ * ((K + 1) / ((N : ℝ) + 1)) := by positivity
  have h17 : 0 ≤ K₂ * ((K + 1) / ((N : ℝ) + 1)) := by positivity
  rw [h9, h14]
  refine ⟨?_, by linarith⟩
  have h18 := abs_add_le U (2 * q * (ν₂ R - q))
  rw [abs_of_nonneg hU0] at h18
  linarith

end SpinGlasses
