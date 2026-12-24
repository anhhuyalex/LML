/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapMomentBound
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKSpinProductExpansion

/-!
# Means of the overlap and of one spin at rate `1 / N`, uniformly near a point

Let `h ≠ 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition.
For all solutions `(β', h', q')` of the fixed point equation near `(β, h, q)` and for every number
`N` of spins, the means of `R₁₂²` and of one spin differ from their replica symmetric values by at
most `C / N`. These two numbers are the partial derivatives of the free energy, up to simple
factors.

## Main results

* `SpinGlasses.exists_eventually_abs_sk_avg_overlap_sq_sub_le_of_almeidaThouless_lt_one`: the means
  of `R₁₂²` and of one spin.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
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

/-- **The overlap and the magnetization at rate `1 / N`, locally uniformly.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. There is a constant
`C` such that, for every `N` and for all solutions `(β', h', q')` of the fixed point equation in a
neighbourhood of `(β, h, q)`, the SK model with `N + 1` spins at `(β', h')` satisfies
`|𝔼 ⟨R₁₂²⟩ - q'²| ≤ C / (N + 1)` and `|𝔼 ⟨σ_{N+1}⟩ - 𝔼 tanh (β' √q' Z + h')| ≤ C / (N + 1)`. -/
theorem exists_eventually_abs_sk_avg_overlap_sq_sub_le_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : h ≠ 0) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ C ≥ 0, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 →
      ∀ (N : ℕ) (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
        skReplicaAverage% N x.1 x.2.1 ν₂ 2 →
        ∀ (ν₁ : ((Fin 1 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N x.1 x.2.1 ν₁ 1 →
      |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) ^ 2) - x.2.2 ^ 2| ≤ C / (N + 1) ∧
      |ν₁ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ)) -
        ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ∂gaussianReal 0 1| ≤ C / (N + 1) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_pos_eventually_almeidaThouless_le hAT
  obtain ⟨K, hK, hsecond⟩ :=
    exists_eventually_sk_overlap_even_moment_le_of_almeidaThouless_lt_one hh hfix hAT 1
  obtain ⟨K₁, hK₁, h1⟩ := exists_forall_abs_sk_avg_prod_last_spin_sub_le (β ^ 2 + 1) hδ 1
  obtain ⟨K₂, hK₂, h2⟩ := exists_forall_abs_sk_avg_prod_last_spin_sub_le (β ^ 2 + 1) hδ 2
  have e1 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), x.1 ^ 2 ≤ β ^ 2 + 1 :=
    (continuous_fst.pow 2).continuousAt.eventually_le_const (by simp)
  refine ⟨K + 2 * (K₂ * (K + 1)) + K₁ * (K + 1), by positivity, ?_⟩
  filter_upwards [e1, hmargin, hsecond] with x hB h4 h5 hx N ν₂ hν₂ ν₁ hν₁
  obtain ⟨β', h', q'⟩ := x
  dsimp only at hB h4 h5 hx hν₂ hν₁ ⊢
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hD := (le_abs_one_sub_of_almeidaThouless_le hx h4).2
  have hU := h5 hx N ν₂ hν₂
  rw [mul_one, pow_one] at hU
  have h6 := h1 hB hx hD N ν₁ hν₁ ν₂ hν₂
  have h7 := h2 hB hx hD N ν₂ hν₂ ν₂ hν₂
  simp only [Fin.prod_univ_one, pow_one, Fin.prod_univ_two, hx] at h6 h7
  obtain ⟨hadd, hsmul, -, hconst⟩ := sk_replica_avg_calculus N 2 β' h' ν₂ hν₂
  have h8 := sk_overlap_mul_eq_last_site_of_perm N 2 β' h' 0 ν₂ hν₂ 0 1 (fun _ => 1)
    fun _ _ => rfl
  simp only [mul_one, sub_zero] at h8
  rw [← h8] at h7
  set R : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ => (N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ))
  set U := ν₂ (fun σ => (R σ - q') ^ 2)
  have h9 := average_sq_sub_sq_eq ν₂ hadd hsmul hconst R q'
  have hq' := fixedPoint_mem_Icc hx
  have h10 : U + 1 / ((N : ℝ) + 1) ≤ (K + 1) / (N + 1) := by
    rw [add_div]
    exact add_le_add_left hU _
  have h11 := h7.trans (mul_le_mul_of_nonneg_left h10 hK₂)
  have h12 := h6.trans (mul_le_mul_of_nonneg_left h10 hK₁)
  have hU0 : 0 ≤ U := sk_avg_nonneg N β' h' 2 ν₂ hν₂ _ fun _ => sq_nonneg _
  have h13 : |2 * q' * (ν₂ R - q')| ≤ 2 * (K₂ * ((K + 1) / (N + 1))) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hq'.1])]
    exact mul_le_mul (by linarith [hq'.2]) h11 (abs_nonneg _) zero_le_two
  have h14 : (K + 2 * (K₂ * (K + 1)) + K₁ * (K + 1)) / ((N : ℝ) + 1) =
      K / (N + 1) + 2 * (K₂ * ((K + 1) / (N + 1))) + K₁ * ((K + 1) / (N + 1)) := by ring
  have h15 : 0 ≤ K / ((N : ℝ) + 1) := by positivity
  have h16 : 0 ≤ K₁ * ((K + 1) / ((N : ℝ) + 1)) := by positivity
  have h17 : 0 ≤ K₂ * ((K + 1) / ((N : ℝ) + 1)) := by positivity
  rw [h9, h14]
  refine ⟨?_, by linarith⟩
  have h18 := abs_add_le U (2 * q' * (ν₂ R - q'))
  rw [abs_of_nonneg hU0] at h18
  linarith

end SpinGlasses
