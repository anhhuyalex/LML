/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.GibbsOverlapCovariances
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisSecondMoment

/-!
# The overlap covariances to second order (Talagrand, Theorem 1.8.12)

The three overlap covariances `U = ν((R₁₂ - q)²)`, `V = ν((R₁₂ - q)(R₁₃ - q))`,
`W = ν((R₁₂ - q)(R₃₄ - q))` of the `(N+1)`-spin SK system are
`U = A² + 2B² + C²`, `V = B² + C²`, `W = C²` up to `O(M^{-3/2})`, `M = N + 1`, where
`A², B², C²` are the limits of `ν(T₁₂²)`, `ν(T₁²)`, `ν(T²)` (Eqs. (1.248), (1.256), (1.262)).

For every Gibbs measure `⟨(R₁₂ - q)²⟩ = ⟨T₁₂²⟩ + 2⟨T₁²⟩ + T²`, `⟨(R₁₂ - q)(R₁₃ - q)⟩ = ⟨T₁²⟩ + T²`
and `⟨(R₁₂ - q)(R₃₄ - q)⟩ = T²`, so the theorem follows from `sk_T_basis_second_moments`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.8.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- If `a + 2b + w`, `b + w` and `w` are integrable, then so are `a` and `b`, and the integrals of
the sums split. -/
theorem integral_add_two_mul_add_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b w : Ω → ℝ} (hU : Integrable (fun x => a x + 2 * b x + w x) μ)
    (hV : Integrable (fun x => b x + w x) μ) (hW : Integrable w μ) :
    (∫ x, (a x + 2 * b x + w x) ∂μ = ∫ x, a x ∂μ + 2 * ∫ x, b x ∂μ + ∫ x, w x ∂μ) ∧
      ∫ x, (b x + w x) ∂μ = ∫ x, b x ∂μ + ∫ x, w x ∂μ := by
  have hb : Integrable b μ := (integrable_add_iff_integrable_left hW).1 hV
  have hab := (integrable_add_iff_integrable_left (g := fun x => a x + 2 * b x) hW).1 hU
  have ha : Integrable a μ :=
    (integrable_add_iff_integrable_left (f := fun x => 2 * b x) (hb.const_mul 2)).1 hab
  exact ⟨by rw [integral_add hab hW, integral_add ha (hb.const_mul 2), integral_const_mul],
    integral_add hb hW⟩

/-- **Talagrand's Theorem 1.8.12 (Eq. (1.265)).** Let `Θ` be a uniformly replica symmetric set of
parameters. There is `K` such that for `(β, h, q) ∈ Θ`, `q̂ = 𝔼 tanh⁴ (β √q z + h)` and every `N`,
with `M = N + 1`, the averages `U = ν((R₁₂ - q)²)`, `V = ν((R₁₂ - q)(R₁₃ - q))`,
`W = ν((R₁₂ - q)(R₃₄ - q))` over the replicas of the `(N+1)`-spin system satisfy
`U = A² + 2B² + C²`, `V = B² + C²`, `W = C²` up to `K / M^{3/2}`, where `c₂ = 1 - 2q + q̂`,
`d = 1 - 4q + 3q̂`, `D₁ = 1 - β² c₂`, `D₂ = 1 - β² d`, `A² = c₂/(M D₁)`,
`B² = (q - q̂)/(M D₁ D₂)`, `C² = ((q̂ - q²)/M + β²(q̂ - q²) A² + 2β²(2q + q² - 3q̂) B²)/D₂`
(Eqs. (1.248), (1.256), (1.262)). -/
theorem sk_overlap_covariances {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q qhat : ℝ, (β, h, q) ∈ Θ →
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 4 ∂(gaussianReal 0 1) = qhat) →
      ∀ N : ℕ,
      let c₂ := 1 - 2 * q + qhat
      let d := 1 - 4 * q + 3 * qhat
      let D₁ := 1 - β ^ 2 * c₂
      let D₂ := 1 - β ^ 2 * d
      let A2 := c₂ / (((N : ℝ) + 1) * D₁)
      let B2 := (q - qhat) / (((N : ℝ) + 1) * D₁ * D₂)
      let C2 := ((qhat - q ^ 2) / ((N : ℝ) + 1) + β ^ 2 * (qhat - q ^ 2) * A2 +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * B2) / D₂
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - (A2 + 2 * B2 + C2)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 3 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin 3 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - (B2 + C2)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 4 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin 4 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - C2|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  obtain ⟨K, hK, H⟩ := sk_T_basis_second_moments hΘ
  refine ⟨4 * K, by positivity, fun β h q qhat hx hqhat N => ?_⟩
  obtain ⟨hA, hB, hC⟩ := H β h q qhat hx hqhat N _ fun _ _ => rfl
  intro c₂ d D₁ D₂ A2 B2 C2
  let φ : Fin (N + 1) → (Fin (N + 1) → ℤˣ) → ℝ := fun i y => ((y i : ℤˣ) : ℝ)
  have iU := integrable_integral_sk_replica N 2 β h fun σ =>
    ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)
  have iV := integrable_integral_sk_replica N 3 β h fun σ =>
    ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)
  have iW := integrable_integral_sk_replica N 4 β h fun σ =>
    ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q)
  -- the exact decompositions for every disorder
  have gU (g : FinPairs (N + 1) → ℝ) := integral_overlap_sq_eq
    (Measure.count.tilted ((skEnergy% N β h) g)) φ ((N + 1 : ℝ)⁻¹) q _ (fun _ => rfl) _
    fun _ _ => rfl
  have gV (g : FinPairs (N + 1) → ℝ) := integral_overlap_mul_overlap_eq
    (Measure.count.tilted ((skEnergy% N β h) g)) φ ((N + 1 : ℝ)⁻¹) q _ (fun _ => rfl) _
    fun _ _ => rfl
  have gW (g : FinPairs (N + 1) → ℝ) := integral_overlap_mul_overlap_disjoint_eq
    (Measure.count.tilted ((skEnergy% N β h) g)) φ ((N + 1 : ℝ)⁻¹) q _ fun _ => rfl
  have gA (g : FinPairs (N + 1) → ℝ) := integral_dev_dot_dev_sq_eq
    (Measure.count.tilted ((skEnergy% N β h) g)) φ _ (fun _ => rfl) ((N + 1 : ℝ)⁻¹)
  have gB (g : FinPairs (N + 1) → ℝ) := integral_dev_dot_mean_sq_eq
    (Measure.count.tilted ((skEnergy% N β h) g)) φ _ (fun _ => rfl) (0 : Fin 1) ((N + 1 : ℝ)⁻¹)
  dsimp only [φ] at gU gV gW gA gB
  simp only [dotProduct, ← sq (_ - q), gU, gV, gW] at iU iV iW ⊢
  simp only [gA] at hA
  simp only [gB] at hB
  obtain ⟨e₁, e₂⟩ := integral_add_two_mul_add_of_integrable iU iV iW
  rw [e₁, e₂, mul_div_assoc]
  obtain ⟨a₁, a₂⟩ := abs_le.1 hA
  obtain ⟨b₁, b₂⟩ := abs_le.1 hB
  obtain ⟨c₁, c₃⟩ := abs_le.1 hC
  have hK0 := (abs_nonneg _).trans hA
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, hC.trans ?_⟩ <;> linarith

end SpinGlasses
