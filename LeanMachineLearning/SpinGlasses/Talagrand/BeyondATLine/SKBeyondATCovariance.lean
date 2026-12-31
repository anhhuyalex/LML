/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATSolve
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisAlgebra
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATRows
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Lemma 1.9.4 for the SK model

Beyond the Almeida--Thouless line the rectangular second moment and the overlap variance are
obtained from the covariance system (1.231)--(1.233) solved with the cubic remainder of
`sk_cov_row_bound_three`:

* `ν(((σ¹ - σ²)(σ³ - σ⁴)/M)²) = 4 (U - 2V + W)` exactly (`sk_rect_nu_eq`), and the system gives
  `(U - 2V + W) = c₂ / (M D₁) + O(E)`, which is Eq. (1.275);
* `U = ν((R₁₂ - q)²) = A² + 2B² + C² + O(E)`, Eq. (1.276),

where `E = K(β, h) (ν(|R_{1,2} - q|³) + M^{-3/2})` is Eq. (1.277).

On a uniformly replica symmetric set of parameters `E` is of the order `M^{-3/2}`. So both formulas
hold there up to `K / M^{3/2}`
(`IsUniformlyReplicaSymmetric.exists_abs_sk_overlap_second_moments_sub_le`). Proposition 1.8.5 and
the first formula of Theorem 1.8.12 are these two statements.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Lemma 1.9.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix
open Matrix (atRowZero atRowOne atRowTwo)

namespace SpinGlasses

/-- **The rectangular second moment is `4 (U - 2V + W)`** (exact, for every `β`): with
`U = ν((R₁₂ - q)²)`, `V = ν((R₁₂ - q)(R₁₃ - q))`, `W = ν((R₁₂ - q)(R₃₄ - q))`,
`ν(((σ¹ - σ²)·(σ³ - σ⁴)/M)²) = 4 (U - 2V + W)`, because
`(σ¹ - σ²)·(σ³ - σ⁴)/M = (R₁₃ - q) - (R₁₄ - q) - (R₂₃ - q) + (R₂₄ - q)`. -/
theorem sk_rect_nu_eq (N : ℕ) (β h q : ℝ)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₃ : skReplicaAverage% N β h ν₃ 3)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : skReplicaAverage% N β h ν₄ 4) :
    ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2) =
      4 * (ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)) -
        2 * ν₃ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)) +
        ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q))) := by
  obtain ⟨hadd, hsmul, -, -⟩ := sk_replica_avg_calculus N 4 β h ν₄ hν₄
  let ov : (Fin 4 → Fin (N + 1) → ℤˣ) → Fin 4 → Fin 4 → ℝ := fun σ i j =>
    (N + 1 : ℝ)⁻¹ * ((fun k : Fin (N + 1) => (σ i k : ℝ)) ⬝ᵥ fun k : Fin (N + 1) => (σ j k : ℝ)) - q
  have cls : ∀ p₁ p₂ r₁ r₂ : Fin 4, p₁ ≠ p₂ → r₁ ≠ r₂ →
      ν₄ (fun σ => ov σ p₁ p₂ * ov σ r₁ r₂) =
        if (p₁ = r₁ ∧ p₂ = r₂) ∨ (p₁ = r₂ ∧ p₂ = r₁) then
          ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q))
        else if p₁ = r₁ ∨ p₁ = r₂ ∨ p₂ = r₁ ∨ p₂ = r₂ then
          ν₃ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q))
        else
          ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q)) :=
    fun p₁ p₂ r₁ r₂ hp hr => sk_nu_overlap_class N β h (fun t => t - q) (fun t => t - q)
      ν₂ hν₂ ν₃ hν₃ ν₄ hν₄ ν₄ hν₄
      (fun r : Fin 4 => r) (fun _ _ h' => h') hp hr
  have hrect : ∀ σ : Fin 4 → Fin (N + 1) → ℤˣ,
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2 =
        ov σ 0 2 * ov σ 0 2 + ov σ 0 3 * ov σ 0 3 + ov σ 1 2 * ov σ 1 2 + ov σ 1 3 * ov σ 1 3 +
          (-2) * (ov σ 0 2 * ov σ 0 3) + (-2) * (ov σ 0 2 * ov σ 1 2) +
          2 * (ov σ 0 2 * ov σ 1 3) + 2 * (ov σ 0 3 * ov σ 1 2) +
          (-2) * (ov σ 0 3 * ov σ 1 3) + (-2) * (ov σ 1 2 * ov σ 1 3) := fun σ => by
    simp only [ov, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have u1 := cls 0 2 0 2 (by decide) (by decide)
  have u2 := cls 0 3 0 3 (by decide) (by decide)
  have u3 := cls 1 2 1 2 (by decide) (by decide)
  have u4 := cls 1 3 1 3 (by decide) (by decide)
  have v1 := cls 0 2 0 3 (by decide) (by decide)
  have v2 := cls 0 2 1 2 (by decide) (by decide)
  have w1 := cls 0 2 1 3 (by decide) (by decide)
  have w2 := cls 0 3 1 2 (by decide) (by decide)
  have v3 := cls 0 3 1 3 (by decide) (by decide)
  have v4 := cls 1 2 1 3 (by decide) (by decide)
  simp only [hrect, hadd, hsmul]
  simp (config := { decide := true }) only [↓reduceIte] at u1 u2 u3 u4 v1 v2 v3 v4 w1 w2
  linear_combination u1 + u2 + u3 + u4 - 2 * v1 - 2 * v2 - 2 * v3 - 2 * v4 + 2 * w1 + 2 * w2

/-- **Talagrand's Lemma 1.9.4 for the SK model, valid for every `β`** (Eqs. (1.275)--(1.277)).
Let `q` be a fixed point, `q̂ = 𝔼 tanh⁴`, and suppose the denominators
`D₁ = 1 - β² (1 - 2q + q̂)` and `D₂ = 1 - β² (1 - 4q + 3q̂)` satisfy `δ ≤ |D_i|`
(beyond the AT line `D₁ < 0`, and `D₂ > 0` by `sk_beta_sq_mul_one_sub_four_add_three_lt_one`).
Put `M = N + 1`, `Δ = ν(|R_{1,2} - q|³)` and `E = K(β) (Δ + M^{-3/2})`.  Then
`ν(((σ¹ - σ²)(σ³ - σ⁴)/M)²) = 4 (1 - 2q + q̂) / (M D₁) + 𝓡₁` and
`ν((R_{1,2} - q)²) = V₀ / M + 𝓡₂` with `|𝓡₁| ≤ 16 E/δ` and `|𝓡₂| ≤ K(β, δ) E`; the
number `V₀ / M` is the book's `A² + 2B² + C²`, and `(1 - 2q + q̂) / D₁` is `skPairLimitVariance`. No
condition `4 β² < 1` and no moment bound on `R_{1,2} - q` is used. -/
theorem sk_overlap_second_moments_approx_of_denominators (N : ℕ) (β q h qhat δ : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hδ : 0 < δ) (hD₁ : δ ≤ |1 - β ^ 2 * (1 - 2 * q + qhat)|)
    (hD₂ : δ ≤ |1 - β ^ 2 * (1 - 4 * q + 3 * qhat)|)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₃ : skReplicaAverage% N β h ν₃ 3)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : skReplicaAverage% N β h ν₄ 4)
    (E V₀ : ℝ)
    (hE : E = (2304 * β ^ 4 * Real.exp (256 * β ^ 2) * 32 +
        32 * β ^ 2 * (72 * β ^ 2 * Real.exp (256 * β ^ 2) * 4 + 3) +
        64 * β ^ 2 * Real.exp (144 * β ^ 2)) *
      (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3) +
        (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3))
    (hV₀ : V₀ = skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
      skGlobalLimitVariance β q qhat) :
    |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2) -
        4 / ((N : ℝ) + 1) * skPairLimitVariance β q qhat| ≤
        16 / δ * E ∧
      |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) - V₀ / ((N : ℝ) + 1)| ≤
        (16 / δ + (4 * β ^ 2 / δ + 36 * β ^ 2 / δ + 1) / δ) * E := by
  simp only [sq (_ - q)]
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hqh_le : qhat ≤ q := qhat_le_of_fixedPoint β q h qhat hfix hqhat
  have hqh_ge : 0 ≤ qhat := hqhat ▸ integral_nonneg fun x => by positivity
  have hM0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨ν₆, hν₆⟩ : ∃ ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, ∀ Φ, ν₆ Φ =
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin (4 + 2) → Fin (N + 1) → ℤˣ, Φ σ
        ∂(Measure.pi fun _ : Fin (4 + 2) => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨e⟩ : Nonempty (Option (Option (Fin 4)) ≃ Fin (4 + 2)) :=
    ⟨(Fintype.equivFin (Option (Option (Fin 4)))).trans (finCongr (by simp))⟩
  obtain ⟨hR₀, hR₁, hR₂⟩ := abs_sk_weighted_system_sub_le N β q h qhat (fun t => t - q)
    (fun c => (N + 1 : ℝ)⁻¹ * skCavityBUnscaled q qhat c) e ν₂ hν₂ ν₃ hν₃ ν₄ hν₄ ν₆ hν₆ rfl rfl rfl
    fun {a c} hac => sk_cov_row_bound_three N β q h hfix qhat hqhat e ν₂ hν₂ ν₄ hν₄
      ν₆ hν₆ hac E hE
  have bu2 : skCavityBUnscaled q qhat 2 = 1 - q ^ 2 := by simp [skCavityBUnscaled]
  have bu1 : skCavityBUnscaled q qhat 1 = q - q ^ 2 := by simp [skCavityBUnscaled]
  have bu0 : skCavityBUnscaled q qhat 0 = qhat - q ^ 2 := by simp [skCavityBUnscaled]
  simp only [atRowZero, atRowOne, atRowTwo, skCavityBCoef, bu2, bu1, bu0] at hR₀ hR₁ hR₂
  have hrect := sk_rect_nu_eq N β h q ν₂ hν₂ ν₃ hν₃ ν₄ hν₄
  set U : ℝ := ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q))
  set V : ℝ := ν₃ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q))
  set W : ℝ := ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q))
  obtain ⟨k₁, k₂⟩ := sk_at_scalar_solution_of_abs (U := U) (V := V) (W := W) hM0 hδ hD₁ hD₂
    hq.2 hqh_ge hqh_le hR₀ hR₁ hR₂ (by ring) (by ring) (by ring) hV₀
  refine ⟨?_, k₂⟩
  rw [hrect]
  calc _ = 4 * |U - 2 * V + W - skPairLimitVariance β q qhat / ((N : ℝ) + 1)| := by
        rw [← abs_of_pos (four_pos (α := ℝ)), ← abs_mul, abs_of_pos (four_pos (α := ℝ))]
        congr 1
        ring
    _ ≤ 4 * (4 * E / δ) := by gcongr
    _ = 16 / δ * E := by ring

/-- **Lemma 1.9.4 with uniform constants.** Let `q` be a fixed point, `q̂ = 𝔼 tanh⁴`,
`D₁ = 1 - β² (1 - 2q + q̂)` and `D₂ = 1 - β² (1 - 4q + 3q̂)`. For `M = N + 1` spins
`ν(((σ¹ - σ²)(σ³ - σ⁴)/M)²) = 4 (1 - 2q + q̂) / (M D₁) + 𝓡₁` and `ν((R₁₂ - q)²) = V / M + 𝓡₂` with
`|𝓡ᵢ| ≤ K (M^{-3/2} + ν(|R₁₂ - q|³))`. The constant is
`V = A² + 2B² + C²`, without the factor `1 / M` of the book, and `|V| ≤ K`. The constant `K`
depends only on an upper bound for `β²` and on a lower bound `δ > 0` for `|D₁|` and `|D₂|`. -/
theorem exists_forall_sk_overlap_second_moments_remainders (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {β h q qhat V : ℝ}, β ^ 2 ≤ B →
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q →
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat →
      δ ≤ |1 - β ^ 2 * (1 - 2 * q + qhat)| → δ ≤ |1 - β ^ 2 * (1 - 4 * q + 3 * qhat)| →
      V = skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
        skGlobalLimitVariance β q qhat →
      |V| ≤ K ∧ ∀ (N : ℕ)
        (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₂ 2 →
        ∀ (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₄ 4 →
        |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2) -
          4 / ((N : ℝ) + 1) * skPairLimitVariance β q qhat| ≤
          K * ((Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
            ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)) ∧
        |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) - V / ((N : ℝ) + 1)| ≤
          K * ((Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
            ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)) := by
  obtain ⟨B', hB', hBB⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ B ≤ B' := ⟨max B 0, le_max_right _ _, le_max_left _ _⟩
  let Kr : ℝ → ℝ := fun x => 2304 * x ^ 2 * Real.exp (256 * x) * 32 +
    32 * x * (72 * x * Real.exp (256 * x) * 4 + 3) + 64 * x * Real.exp (144 * x)
  let K₂ : ℝ → ℝ := fun x => 16 / δ + (4 * x / δ + 36 * x / δ + 1) / δ
  have hKr (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Kr x := by positivity
  have h1 : 0 ≤ 16 / δ * Kr B' := mul_nonneg (by positivity) (hKr _ hB')
  have h2 : 0 ≤ K₂ B' * Kr B' := mul_nonneg (by positivity) (hKr _ hB')
  have h3 : 0 < K₂ B' := by positivity
  refine ⟨16 / δ * Kr B' + K₂ B' * Kr B' + K₂ B', by positivity,
    fun {β h q qhat V} hβ hfix hqhat hD₁ hD₂ hV => ?_⟩
  have hβ' : β ^ 2 ≤ B' := hβ.trans hBB
  have m1 : Kr (β ^ 2) ≤ Kr B' := by dsimp only [Kr]; gcongr
  have m2 : K₂ (β ^ 2) ≤ K₂ B' := by dsimp only [K₂]; gcongr
  have hq := fixedPoint_mem_Icc hfix
  have hVK : |V| ≤ K₂ (β ^ 2) := abs_at_leading_le hδ hD₁ hD₂ hq.2
    (hqhat ▸ integral_nonneg fun x => by positivity)
    (qhat_le_of_fixedPoint β q h qhat hfix hqhat) hV
  refine ⟨by linarith, fun N ν₂ hν₂ ν₄ hν₄ => ?_⟩
  obtain ⟨ν₃, hν₃⟩ : ∃ ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν₃ 3 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨k1, k2⟩ := sk_overlap_second_moments_approx_of_denominators N β q h qhat δ hfix hqhat
    hδ hD₁ hD₂ ν₂ hν₂ ν₃ hν₃ ν₄ hν₄ _ V rfl hV
  have hE : 0 ≤ (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3) :=
    add_nonneg (by positivity) (sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun σ => by positivity)
  have e : 2304 * β ^ 4 * Real.exp (256 * β ^ 2) * 32 +
      32 * β ^ 2 * (72 * β ^ 2 * Real.exp (256 * β ^ 2) * 4 + 3) +
        64 * β ^ 2 * Real.exp (144 * β ^ 2) = Kr (β ^ 2) := by
    dsimp only [Kr]
    ring
  rw [e, add_comm (ν₂ _), ← mul_assoc] at k1 k2
  refine ⟨k1.trans (mul_le_mul_of_nonneg_right ?_ hE), ?_⟩
  · have := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ 16 / δ)
    linarith
  · refine k2.trans (mul_le_mul_of_nonneg_right ?_ hE)
    have := mul_le_mul m2 m1 (hKr _ (sq_nonneg β)) (by positivity)
    dsimp only [K₂] at this h1 h2 ⊢
    linarith

/-- **Lemma 1.9.4 with a constant that does not depend on `N`.** Let `q` be a fixed point,
`q̂ = 𝔼 tanh⁴`, and suppose that the denominators `D₁ = 1 - β² (1 - 2q + q̂)` and
`D₂ = 1 - β² (1 - 4q + 3q̂)` are not zero. There is a constant `K`, which does not depend on `N`,
such that for `M = N + 1` spins `ν(((σ¹ - σ²)(σ³ - σ⁴)/M)²) = 4 (1 - 2q + q̂) / (M D₁) + 𝓡₁` and
`ν((R₁₂ - q)²) = V / M + 𝓡₂` with `|𝓡ᵢ| ≤ K (M^{-3/2} + ν(|R₁₂ - q|³))`. The constant is
`V = A² + 2B² + C²`, without the factor `1 / M` of the book. Both sides of the de
Almeida–Thouless line are allowed. -/
theorem sk_overlap_second_moments_remainders {β h q qhat V : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hD₁ : 1 - β ^ 2 * (1 - 2 * q + qhat) ≠ 0) (hD₂ : 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) ≠ 0)
    (hV : V = skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
      skGlobalLimitVariance β q qhat) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ)
      (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₂ 2 →
      ∀ (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₄ 4 →
      |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2) -
        4 / ((N : ℝ) + 1) * skPairLimitVariance β q qhat| ≤
        K * ((Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)) ∧
      |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) - V / ((N : ℝ) + 1)| ≤
        K * ((Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3))
      := by
  obtain ⟨K, hK, hrem⟩ := exists_forall_sk_overlap_second_moments_remainders (β ^ 2)
    (lt_min (abs_pos.2 hD₁) (abs_pos.2 hD₂))
  exact ⟨K, hK, (hrem le_rfl hfix hqhat (min_le_left _ _) (min_le_right _ _) hV).2⟩

/-- **The second moments on a uniformly replica symmetric set.** Let `Θ` be a uniformly replica
symmetric set of parameters. There is `K` such that for `(β, h, q) ∈ Θ`, `q̂ = 𝔼 tanh⁴ (β √q z + h)`
and every number `M = N + 1` of spins, `ν(((σ¹ - σ²)(σ³ - σ⁴)/M)²) = 4 A² / M` and
`ν((R₁₂ - q)²) = (A² + 2B² + C²) / M` up to `K / M^{3/2}`. This is Lemma 1.9.4 with uniform
constants, because the third absolute moment of `R₁₂ - q` is of the order `M^{-3/2}` on `Θ`. -/
theorem IsUniformlyReplicaSymmetric.exists_abs_sk_overlap_second_moments_sub_le
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q qhat : ℝ, (β, h, q) ∈ Θ →
      ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat →
      ∀ (N : ℕ) (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₂ 2 →
      ∀ (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₄ 4 →
      |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2) -
        4 * skPairLimitVariance β q qhat / ((N : ℝ) + 1)| ≤ K / √((N : ℝ) + 1) ^ 3 ∧
      |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) -
        (skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
          skGlobalLimitVariance β q qhat) / ((N : ℝ) + 1)| ≤ K / √((N : ℝ) + 1) ^ 3 := by
  obtain ⟨B, hB⟩ := hΘ.exists_sq_le
  obtain ⟨δ, hδ, hAT⟩ := hΘ.exists_almeidaThouless_le
  obtain ⟨K, hK, H⟩ := exists_forall_sk_overlap_second_moments_remainders B hδ
  obtain ⟨K₃, hK₃, hthird⟩ := hΘ.exists_abs_moment_le 3
  refine ⟨K * (1 + K₃), by positivity, fun β h q qhat hx hqhat N ν₂ hν₂ ν₄ hν₄ => ?_⟩
  have hfix := hΘ.fixedPoint hx
  obtain ⟨hD₁, hD₂⟩ := le_abs_one_sub_of_almeidaThouless_le hfix (hAT hx)
  rw [hqhat] at hD₁ hD₂
  have herr : K * ((√((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)) ≤
      K * (1 + K₃) / √((N : ℝ) + 1) ^ 3 := by
    rw [mul_div_assoc, add_div, one_div, ← inv_pow]
    gcongr
    exact hthird β h q hx N _ hν₂
  obtain ⟨h₁, h₂⟩ := (H (hB hx) hfix hqhat hD₁ hD₂ rfl).2 N ν₂ hν₂ ν₄ hν₄
  rw [div_mul_eq_mul_div] at h₁
  exact ⟨h₁.trans herr, h₂.trans herr⟩

end SpinGlasses
