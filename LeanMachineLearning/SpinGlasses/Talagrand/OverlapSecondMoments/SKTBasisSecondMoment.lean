/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.GibbsMeanTrick
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.SKOverlapCLTMultiIndex

/-!
# The second moments of `T_{12}`, `T_1` and `T` (Talagrand, Section 1.8)

For the `(N+1)`-spin SK system, `M = N+1`, put `b_i = ⟨σ_i⟩` and
`T_{12} = (σ¹ - b)·(σ² - b)/M`, `T_1 = (σ¹ - b)·b/M`, `T = b·b/M - q` (Eq. (1.245)). Then
`ν(T_{12}²) = A² + O(M^{-3/2})`, `ν(T_1²) = B² + O(M^{-3/2})`, `ν(T²) = C² + O(M^{-3/2})`.

The book proves each of these by its own cavity computation. Here they are the moments of degree two
in Talagrand's Theorem 1.10.1 (`sk_T_multiindex_gaussian_moment_uniform`), whose proof does not use
them. So they hold on every uniformly replica symmetric set of parameters, not only for `β < 1/2`.

## Main declarations

* `SpinGlasses.sk_T_basis_second_moments`: Propositions 1.8.7, 1.8.10 and 1.8.11.
* `SpinGlasses.sk_rect_second_moment`: Proposition 1.8.5, by `ν(rect²) = 4 ν(T_{12}²)`
  (`integral_rect_sq_eq_four_mul_dev_dot_sq`).

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Propositions 1.8.7, 1.8.10 and 1.8.11 (second moments of `T_{12}`, `T_1` and `T`).** Let `Θ`
be a uniformly replica symmetric set of parameters. There is `K` such that for `(β, h, q) ∈ Θ`,
`q̂ = 𝔼 tanh⁴`, every `N` and the Gibbs mean `b g i = ⟨σ_i⟩` of the `(N+1)`-spin system, with
`M = N + 1`, the averages `ν(T_{12}²)`, `ν(T_1²)`, `ν(T²)` are `A²`, `B²`, `C²` up to `K / M^{3/2}`,
where `A² = c₂/(M D₁)`, `B² = (q - q̂)/(M D₁ D₂)`,
`C² = ((q̂ - q²)/M + β²(q̂ - q²) A² + 2β²(2q + q² - 3q̂) B²)/D₂`, `T_{12} = (σ¹ - b)·(σ² - b)/M`,
`T_1 = (σ¹ - b)·b/M` and `T = b·b/M - q`. -/
theorem sk_T_basis_second_moments {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q qhat : ℝ, (β, h, q) ∈ Θ →
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 4 ∂(gaussianReal 0 1) = qhat) →
      ∀ (N : ℕ) (b : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ),
      (∀ g i, b g i = ∫ x : Fin (N + 1) → ℤˣ, ((x i : ℤˣ) : ℝ)
        ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))) →
      let c₂ := 1 - 2 * q + qhat
      let d := 1 - 4 * q + 3 * qhat
      let D₁ := 1 - β ^ 2 * c₂
      let D₂ := 1 - β ^ 2 * d
      let A2 := c₂ / (((N : ℝ) + 1) * D₁)
      let B2 := (q - qhat) / (((N : ℝ) + 1) * D₁ * D₂)
      let C2 := ((qhat - q ^ 2) / ((N : ℝ) + 1) + β ^ 2 * (qhat - q ^ 2) * A2 +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * B2) / D₂
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ∑ i, (((τ 0 i : ℤˣ) : ℝ) - b g i) * (((τ 1 i : ℤˣ) : ℝ) - b g i)) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - A2|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ τ : Fin 1 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ∑ i, (((τ 0 i : ℤˣ) : ℝ) - b g i) * b g i) ^ 2
          ∂(Measure.pi fun _ : Fin 1 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - B2|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ((N + 1 : ℝ)⁻¹ * ∑ i, b g i * b g i - q) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - C2|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  have hsq {A : ℝ} (hA : 0 ≤ A) : ∫ x : ℝ, (Real.sqrt A * x) ^ 2 ∂gaussianReal 0 1 = A := by
    simp_rw [mul_pow, Real.sq_sqrt hA, integral_const_mul]
    exact (congrArg (A * ·) integral_sq_gaussianReal_zero_one).trans (mul_one A)
  obtain ⟨K₁, hK₁, H₁⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ (R := Fin 2)
    (fun p => if p = (0, 1) then 2 else 0) 0 0 (by decide)
  obtain ⟨K₂, hK₂, H₂⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ (R := Fin 1) 0 2 0 (by simp)
  obtain ⟨K₃, hK₃, H₃⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ (R := Fin 1) 0 0 2 (by simp)
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  refine ⟨K₁ + K₂ + K₃, by positivity, fun β h q qhat hx hqhat N b hb => ?_⟩
  obtain rfl : b = _ := funext₂ hb
  intro c₂ d D₁ D₂ A2 B2 C2
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfix := hΘ.fixedPoint hx
  have hq : ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat :=
    (integral_tanh_pow_mul_z_sqrt_eq β q h 4).trans hqhat
  have hc : qhat - 2 * q + 1 = c₂ := by simp only [c₂]; ring
  -- the three variances are nonnegative
  have hD₁ : 0 < D₁ := by simpa only [hq, hc] using hΘ.one_sub_sq_mul_pos hx
  have hA : 0 ≤ A2 := div_nonneg (by
    simpa only [hq, hc] using (tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix).1)
    (mul_pos hM hD₁).le
  have hB : 0 ≤ B2 := by
    have h1 := (sk_single_variance_coefficient_bounds (one_pos.trans_le hA₀) hfix rfl
      (hbd hx).2).2.2.1
    simp only [hq, hc] at h1
    exact (div_nonneg h1 hM.le).trans_eq (sk_T_single_variance_eq β q qhat _ hD₁.ne').symm
  have hC : 0 ≤ C2 := by
    have h1 := sk_T_global_variance_nonneg hΘ hx rfl rfl rfl rfl
    simp only [hq, hc] at h1
    exact (div_nonneg h1 hM.le).trans_eq (sk_T_global_variance_eq β q qhat _ hD₁.ne').symm
  have h₁ := H₁ β h q hx N
  have h₂ := H₂ β h q hx N
  have h₃ := H₃ β h q hx N
  have hexp : ((N : ℝ) + 1) ^ (3 / 2 : ℝ) = Real.sqrt ((N : ℝ) + 1) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hM.le]
    norm_num
  simp only [hq, hc, pow_ite, pow_zero, Finset.prod_ite_eq', Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h₁ h₂ h₃
  norm_num [hexp] at h₁ h₂ h₃
  rw [Fintype.prod_eq_single (0, 1) (fun p hp => by simp [hp])] at h₁
  have e₁ := hsq hA
  have e₂ := hsq hB
  have e₃ := hsq hC
  dsimp only [A2, B2, C2, D₁, D₂, d] at e₁ e₂ e₃
  simp only [ite_true, e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩ <;> gcongr <;> linarith

/-- **Talagrand's Proposition 1.8.5 (Eq. (1.238))** for the `(N+1)`-spin system: on a
uniformly replica symmetric set `Θ` of parameters,
`ν(((σ¹ - σ²)·(σ³ - σ⁴)/(N+1))²) = 4 c₂ / ((N+1) (1 - β² c₂)) + O((N+1)^{-3/2})`,
where `c₂ = 1 - 2q + q̂ = 𝔼 ch⁻⁴ (β z √q + h)` and the error is bounded by `K / (N+1)^{3/2}`
with `K` independent of `N` and of `(β, h, q) ∈ Θ`. -/
theorem sk_rect_second_moment {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ N : ℕ,
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 4 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        4 * ((∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) - 2 * q + 1) /
          (((N : ℝ) + 1) * (1 - β ^ 2 * ((∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4
            ∂(gaussianReal 0 1)) - 2 * q + 1)))| ≤
      K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  obtain ⟨K, hK, H⟩ := sk_T_basis_second_moments hΘ
  refine ⟨4 * K, by positivity, fun β h q hx N => ?_⟩
  have h1 := (H β h q _ hx rfl N _ fun _ _ => rfl).1
  have hrect (g : FinPairs (N + 1) → ℝ) := integral_rect_sq_eq_four_mul_dev_dot_sq
    (Measure.count.tilted ((skEnergy% N β h) g)) (fun i (y : Fin (N + 1) → ℤˣ) => ((y i : ℤˣ) : ℝ))
    _ (fun _ => rfl) ((N + 1 : ℝ)⁻¹)
  simp only [dotProduct]
  simp_rw [hrect]
  have h4 {a b c r : ℝ} (hab : |a - b / c| ≤ K / r) : |4 * a - 4 * b / c| ≤ 4 * K / r :=
    calc |4 * a - 4 * b / c| = 4 * |a - b / c| := by
          rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos four_pos]
      _ ≤ 4 * (K / r) := by gcongr
      _ = 4 * K / r := (mul_div_assoc _ _ _).symm
  rw [integral_const_mul]
  refine h4 (Eq.trans_le ?_ h1)
  ring_nf

end SpinGlasses
