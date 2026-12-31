/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKSecondMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Uniformly replica symmetric sets of parameters

The central limit theorems for the overlaps of the Sherrington–Kirkpatrick model (Talagrand,
Section 1.10) use the high temperature condition only through three facts, which hold with uniform
constants: `β` is bounded, `β² 𝔼 (1 - tanh² (β √q Z + h))²` stays below `1` (the strict de
Almeida–Thouless condition), and the moments of `√N (R₁₂ - q)` are bounded. This file isolates
these facts in the predicate `IsUniformlyReplicaSymmetric` on sets of parameters `(β, h, q)`. The
theorems of Section 1.10 are then proved for every such set.

## Main definitions and results

* `SpinGlasses.skPairLimitVariance`, `SpinGlasses.skSingleLimitVariance`,
  `SpinGlasses.skGlobalLimitVariance`: the limiting variances `A²`, `B²` and `C²` of the components
  `√N T₁₂`, `√N T₁` and `√N T` of the overlap.
* `SpinGlasses.IsUniformlyReplicaSymmetric`: the predicate.
* `SpinGlasses.IsUniformlyReplicaSymmetric.exists_abs_moment_le`: the absolute moments of
  `√N (R₁₂ - q)`, of odd and even order.
* `SpinGlasses.IsUniformlyReplicaSymmetric.exists_bound`: one constant that bounds `β²` and the
  inverse of `1 - β² α`, where `α = 𝔼 (1 - tanh²)²`.
* `SpinGlasses.isUniformlyReplicaSymmetric_of_sq_le`: Talagrand's range `β² ≤ β₀²` with
  `4 β₀² < 1`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Sections 1.8 and 1.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The limit `A²` of `N ν(T₁₂²)`, the variance of the pair component
`T₁₂ = N⁻¹ (σ¹ - ⟨σ⟩) ⬝ (σ² - ⟨σ⟩)` of the overlap, as a function of the inverse temperature `β`,
`q = 𝔼 tanh² Y` and `qhat = 𝔼 tanh⁴ Y` (Talagrand, Section 1.8, Eqs. (1.247) and (1.248)).
Talagrand's `A²` contains the factor `N⁻¹`, which is left out here. -/
noncomputable def skPairLimitVariance (β q qhat : ℝ) : ℝ :=
  (qhat - 2 * q + 1) / (1 - β ^ 2 * (qhat - 2 * q + 1))

/-- The limit `B²` of `N ν(T₁²)`, the variance of the component `T₁ = N⁻¹ (σ¹ - ⟨σ⟩) ⬝ ⟨σ⟩` of the
overlap, which depends on a single replica (Talagrand, Section 1.8, Eqs. (1.255), (1.256) and
(1.260)). The factor `N⁻¹` of Talagrand's `B²` is left out. The formula is the one that follows from
(1.260); `skSingleLimitVariance_eq_div` proves Talagrand's closed form (1.256). -/
noncomputable def skSingleLimitVariance (β q qhat : ℝ) : ℝ :=
  (q - qhat) * (1 + β ^ 2 * skPairLimitVariance β q qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))

/-- The limit `C²` of `N ν(T²)`, the variance of the component `T = N⁻¹ ⟨σ⟩ ⬝ ⟨σ⟩ - q` of the
overlap, which depends on the disorder only (Talagrand, Section 1.8, Eqs. (1.261) and (1.262)). The
factor `N⁻¹` of Talagrand's `C²` is left out. -/
noncomputable def skGlobalLimitVariance (β q qhat : ℝ) : ℝ :=
  ((qhat - q ^ 2) + β ^ 2 * (qhat - q ^ 2) * skPairLimitVariance β q qhat +
    2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * skSingleLimitVariance β q qhat) /
      (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))

theorem skPairLimitVariance_def (β q qhat : ℝ) : skPairLimitVariance β q qhat =
    (qhat - 2 * q + 1) / (1 - β ^ 2 * (qhat - 2 * q + 1)) := rfl

theorem skSingleLimitVariance_def (β q qhat : ℝ) : skSingleLimitVariance β q qhat =
    (q - qhat) * (1 + β ^ 2 * skPairLimitVariance β q qhat) /
      (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) := rfl

theorem skGlobalLimitVariance_def (β q qhat : ℝ) : skGlobalLimitVariance β q qhat =
    ((qhat - q ^ 2) + β ^ 2 * (qhat - q ^ 2) * skPairLimitVariance β q qhat +
      2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * skSingleLimitVariance β q qhat) /
        (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) := rfl

/-- Talagrand's formula (1.248) for the variance `A²`, without the factor `N⁻¹` and with the terms
in Talagrand's order. -/
theorem skPairLimitVariance_eq_div (β q qhat : ℝ) : skPairLimitVariance β q qhat =
    (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) := by
  rw [skPairLimitVariance_def, show qhat - 2 * q + 1 = 1 - 2 * q + qhat by ring]

/-- Talagrand's closed form (1.256) of the variance `B²`, without the factor `N⁻¹`. The denominator
of `skPairLimitVariance` must not vanish. -/
theorem skSingleLimitVariance_eq_div {β q qhat : ℝ} (hD : 1 - β ^ 2 * (1 - 2 * q + qhat) ≠ 0) :
    skSingleLimitVariance β q qhat =
      (q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))) := by
  have h {a : ℝ} (ha : 1 - β ^ 2 * a ≠ 0) :
      1 + β ^ 2 * (a / (1 - β ^ 2 * a)) = (1 - β ^ 2 * a)⁻¹ := by
    field_simp
    ring
  rw [skSingleLimitVariance_def, skPairLimitVariance_eq_div, h hD]
  rw [← div_eq_mul_inv, div_div]

/-- **The two eigenvalues of the cavity system.** If the de Almeida–Thouless number is at most
`1 - δ`, then `1 - β² (1 - 2q + q̂)` and `1 - β² (1 - 4q + 3q̂)` are at least `δ`, where
`q̂ = 𝔼 tanh⁴ (β √q Z + h)`. -/
theorem le_abs_one_sub_of_almeidaThouless_le {β h q δ : ℝ}
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 - δ) :
    δ ≤ |1 - β ^ 2 * (1 - 2 * q + ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1)| ∧
      δ ≤ |1 - β ^ 2 *
        (1 - 4 * q + 3 * ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1)| := by
  have hqq := qhat_le_of_fixedPoint β q h _ hfix rfl
  rw [integral_one_sub_tanh_sq_sq_eq, hfix] at hAT
  refine ⟨le_trans (by linarith) (le_abs_self _), le_trans ?_ (le_abs_self _)⟩
  have := mul_le_mul_of_nonneg_left (show 1 - 4 * q + 3 * ∫ z, Real.tanh (β * √q * z + h) ^ 4
    ∂gaussianReal 0 1 ≤ 1 - 2 * q + ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1 by
      linarith) (sq_nonneg β)
  linarith

/-- A set `Θ` of parameters `(β, h, q)` of the SK model is uniformly replica symmetric if every
point solves the fixed point equation `q = 𝔼 tanh² (β √q Z + h)`, and, uniformly on `Θ`, the
inverse temperature `β` is bounded, the de Almeida–Thouless condition holds with a margin, and
`𝔼 ⟨(R₁₂ - q)^{2r}⟩ = O(N^{-r})` for every `r`. -/
structure IsUniformlyReplicaSymmetric (Θ : Set (ℝ × ℝ × ℝ)) : Prop where
  /-- Every point of `Θ` solves the replica symmetric fixed point equation. -/
  fixedPoint : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
    ∫ x, Real.tanh (β * √q * x + h) ^ 2 ∂gaussianReal 0 1 = q
  /-- The inverse temperatures of `Θ` are bounded. -/
  exists_sq_le : ∃ B : ℝ, ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → β ^ 2 ≤ B
  /-- The de Almeida–Thouless condition holds on `Θ` with a uniform margin. -/
  exists_almeidaThouless_le : ∃ δ > (0 : ℝ), ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
    β ^ 2 * ∫ x, (1 - Real.tanh (β * √q * x + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 - δ
  /-- The even moments of `√N (R₁₂ - q)` are bounded, uniformly on `Θ`. -/
  exists_moment_le : ∀ r : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ N : ℕ,
    ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * r)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) ^ r

namespace IsUniformlyReplicaSymmetric

variable {Θ Q : Set (ℝ × ℝ × ℝ)}

/-- A subset of a uniformly replica symmetric set is uniformly replica symmetric. -/
theorem mono (hΘ : IsUniformlyReplicaSymmetric Θ) (hQ : Q ⊆ Θ) :
    IsUniformlyReplicaSymmetric Q where
  fixedPoint hx := hΘ.fixedPoint (hQ hx)
  exists_sq_le := hΘ.exists_sq_le.imp fun _ hB _ _ _ hx => hB (hQ hx)
  exists_almeidaThouless_le :=
    hΘ.exists_almeidaThouless_le.imp fun _ hδ => ⟨hδ.1, fun hx => hδ.2 (hQ hx)⟩
  exists_moment_le r := (hΘ.exists_moment_le r).imp fun _ hK =>
    ⟨hK.1, fun β h q hx => hK.2 β h q (hQ hx)⟩

/-- The union of two uniformly replica symmetric sets is uniformly replica symmetric. -/
theorem union (hΘ : IsUniformlyReplicaSymmetric Θ) (hQ : IsUniformlyReplicaSymmetric Q) :
    IsUniformlyReplicaSymmetric (Θ ∪ Q) where
  fixedPoint hx := hx.elim hΘ.fixedPoint hQ.fixedPoint
  exists_sq_le := by
    obtain ⟨B, hB⟩ := hΘ.exists_sq_le
    obtain ⟨C, hC⟩ := hQ.exists_sq_le
    exact ⟨max B C, fun hx => hx.elim (fun h => (hB h).trans (le_max_left B C))
      fun h => (hC h).trans (le_max_right B C)⟩
  exists_almeidaThouless_le := by
    obtain ⟨δ, hδ, hδΘ⟩ := hΘ.exists_almeidaThouless_le
    obtain ⟨ε, hε, hεQ⟩ := hQ.exists_almeidaThouless_le
    exact ⟨min δ ε, lt_min hδ hε, fun hx => hx.elim
      (fun h => (hδΘ h).trans (sub_le_sub_left (min_le_left δ ε) 1))
      fun h => (hεQ h).trans (sub_le_sub_left (min_le_right δ ε) 1)⟩
  exists_moment_le r := by
    obtain ⟨K, hK, hKΘ⟩ := hΘ.exists_moment_le r
    obtain ⟨M, hM, hMQ⟩ := hQ.exists_moment_le r
    refine ⟨K + M, add_pos hK hM, fun β h q hx N => ?_⟩
    rcases hx with hx | hx
    · exact (hKΘ β h q hx N).trans (by gcongr; exact le_add_of_nonneg_right hM.le)
    · exact (hMQ β h q hx N).trans (by gcongr; exact le_add_of_nonneg_left hK.le)

/-- **The absolute moments.** The absolute moments of `√N (R₁₂ - q)` of every order, odd or even,
are bounded, uniformly on `Θ`. -/
theorem exists_abs_moment_le (hΘ : IsUniformlyReplicaSymmetric Θ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν 2 →
      ν (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ n) ≤ K / √((N : ℝ) + 1) ^ n := by
  obtain ⟨K, hK, H⟩ := hΘ.exists_moment_le n
  refine ⟨1 / 2 + K / 2, by positivity, fun β h q hx N ν hν => ?_⟩
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N 2 β h ν hν
  have h1 := H β h q hx N
  rw [← hν] at h1
  set s := √((N : ℝ) + 1) ^ n
  have hs0 : 0 < s := by positivity
  have hss : ((N : ℝ) + 1) ^ n = s * s := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  clear_value s
  -- `|x|ⁿ ≤ (s⁻¹ + s x²ⁿ) / 2` for every `s > 0`
  have h2 (x : ℝ) : |x| ^ n ≤ 1 / 2 / s + s / 2 * x ^ (2 * n) := by
    have h3 := two_mul_le_add_sq (s * |x| ^ n) 1
    rw [mul_pow, ← pow_mul, mul_comm n 2, (even_two_mul n).pow_abs] at h3
    refine le_of_mul_le_mul_left ?_ hs0
    have h4 : s * (1 / 2 / s + s / 2 * x ^ (2 * n)) = 1 / 2 + s ^ 2 * x ^ (2 * n) / 2 := by
      field_simp
    linarith
  refine (hmono _ _ fun σ => h2 _).trans ?_
  rw [hadd, hsmul, hconst, add_div]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_) _
  rw [hss]
  field_simp

/-- One constant `A ≥ 1` bounds `β²` and `(1 - β² α)⁻¹` on `Θ`, where
`α = 𝔼 tanh⁴ - 2 q + 1 = 𝔼 (1 - tanh²)²`. -/
theorem exists_bound (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → β ^ 2 ≤ A ∧
      A⁻¹ ≤ 1 - β ^ 2 *
        (∫ t, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 - 2 * q + 1) := by
  obtain ⟨B, hB⟩ := hΘ.exists_sq_le
  obtain ⟨δ, hδ, hAT⟩ := hΘ.exists_almeidaThouless_le
  refine ⟨max 1 (max B δ⁻¹), le_max_left _ _, fun {β h q} hx =>
    ⟨(hB hx).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩⟩
  have h1 := hAT hx
  rw [integral_one_sub_tanh_sq_sq_eq, hΘ.fixedPoint hx] at h1
  rw [integral_tanh_pow_mul_z_sqrt_eq]
  calc (max 1 (max B δ⁻¹))⁻¹ ≤ δ⁻¹⁻¹ :=
        inv_anti₀ (inv_pos.2 hδ) ((le_max_right _ _).trans (le_max_right _ _))
    _ ≤ _ := by rw [inv_inv]; linarith only [h1]

/-- The denominator `1 - β² α` of the variance coefficients is positive on `Θ`. -/
theorem one_sub_sq_mul_pos (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q : ℝ}
    (hx : (β, h, q) ∈ Θ) :
    0 < 1 - β ^ 2 * (∫ t, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 - 2 * q + 1) := by
  obtain ⟨A, hA, hbd⟩ := hΘ.exists_bound
  exact (inv_pos.2 (one_pos.trans_le hA)).trans_le (hbd hx).2

/-- The limiting variance `A²` of the pair component is nonnegative and bounded on `Θ`. -/
theorem exists_skPairLimitVariance_mem_Icc (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ A : ℝ, ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → skPairLimitVariance β q
      (∫ t, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1) ∈ Set.Icc 0 A := by
  obtain ⟨A, hA, hbd⟩ := hΘ.exists_bound
  exact ⟨A, fun hx => div_mem_Icc_of_inv_le (one_pos.trans_le hA) (hbd hx).2
    (tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint (hΘ.fixedPoint hx))⟩

end IsUniformlyReplicaSymmetric

/-- **Talagrand's range of parameters.** For `4 β₀² < 1`, the solutions `(β, h, q)` of the fixed
point equation with `β² ≤ β₀²` form a uniformly replica symmetric set. -/
theorem isUniformlyReplicaSymmetric_of_sq_le (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) :
    IsUniformlyReplicaSymmetric {x : ℝ × ℝ × ℝ |
      ∫ t, Real.tanh (x.1 * √x.2.2 * t + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 ∧
        x.1 ^ 2 ≤ β₀ ^ 2} where
  fixedPoint hx := hx.1
  exists_sq_le := ⟨β₀ ^ 2, fun hx => hx.2⟩
  exists_almeidaThouless_le := by
    refine ⟨1 - β₀ ^ 2, by linarith [sq_nonneg β₀], fun {β h q} hx => ?_⟩
    have h1 := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hx.1
    rw [integral_tanh_pow_mul_z_sqrt_eq] at h1
    rw [integral_one_sub_tanh_sq_sq_eq, hx.1, sub_sub_cancel]
    exact (mul_le_of_le_one_right (sq_nonneg β) (by linarith [h1.2])).trans hx.2
  exists_moment_le r := (sk_dev_moment_le β₀ hβ₀ r).imp fun _ hK =>
    ⟨hK.1, fun β h q hx => hK.2 β h q hx.1 hx.2⟩

end SpinGlasses
