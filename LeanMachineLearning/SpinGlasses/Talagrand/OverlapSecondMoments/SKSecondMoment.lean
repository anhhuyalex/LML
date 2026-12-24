/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKRectangularDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKOverlapContraction
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKOverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Overlap moments and the last site of the rectangular overlap

The estimates of Talagrand, Section 1.8, that the second moments of the overlaps rest on:

* `sk_dev_moment_le`: `𝔼⟨(R_{1,2} - q)^{2r}⟩ = O(N^{-r})` for `β < 1/2`;
* `sk_abs_dev_le`: `𝔼⟨|R_{1,2} - q|⟩ = O(N^{-1/2})` from the second moment;
* `abs_sk_rect_last_site_sq_sub_le`: the mean of `((ε₁ - ε₂)(ε₃ - ε₄))²` over the last spins is
  `4 (1 - 2q + q̂)` up to `O(𝔼⟨|R_{1,2} - q|⟩)`, with `q̂ = 𝔼 tanh⁴ (β z √q + h)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Overlap moments of the `(N+1)`-spin system** (Eq. (1.88)), in the notation of the cavity
files: `𝔼⟨(R_{1,2} - q)^{2r}⟩ ≤ K / (N+1)^r` uniformly in `β² ≤ β₀² < 1/4`. -/
theorem sk_dev_moment_le (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ N : ℕ,
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * r)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) ^ r := by
  obtain ⟨K, hK0, hK⟩ := sk_overlap_moment_le_of_exp_unif β₀ hβ₀ r
  refine ⟨K, hK0, fun β h q hfix hb N => ?_⟩
  have := hK β h q hfix hb (N + 1) (Nat.succ_pos N)
  push_cast at this
  exact this

/-- **The decoupled second moment of the rectangular sign polynomial**:
`ν₀(((ε₁ - ε₂)(ε₃ - ε₄))²) = 4 (1 - 2 q + q̂)` (Eq. (1.242)). -/
theorem sk_cavity_decoupled_rect_sq (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin 4 → Fin (N + 1) → ℤˣ,
          ((((σ 0 (Fin.last N) : ℤˣ) : ℝ) - ((σ 1 (Fin.last N) : ℤˣ) : ℝ)) *
              (((σ 2 (Fin.last N) : ℤˣ) : ℝ) - ((σ 3 (Fin.last N) : ℤˣ) : ℝ))) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    4 * ((∫ z, Real.tanh (β * z * Real.sqrt q + h) ^ 4 ∂(gaussianReal 0 1)) - 2 * q + 1) := by
  intro B E
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E (π / 2) x.1 x.2 a) := by
    dsimp [E, B]
    fun_prop
  let I : Fin 4 → Finset (Fin 4) := ![∅, {0, 1}, {2, 3}, Finset.univ]
  let c : Fin 4 → ℝ := ![4, -4, -4, 4]
  let Gj : Fin 4 → (Fin 4 → Fin (N + 1) → ℤˣ) → ℝ := fun k σ =>
    ∏ r ∈ I k, ((σ r (Fin.last N) : ℤˣ) : ℝ)
  have hpt : ∀ σ : Fin 4 → Fin (N + 1) → ℤˣ,
      ((((σ 0 (Fin.last N) : ℤˣ) : ℝ) - ((σ 1 (Fin.last N) : ℤˣ) : ℝ)) *
          (((σ 2 (Fin.last N) : ℤˣ) : ℝ) - ((σ 3 (Fin.last N) : ℤˣ) : ℝ))) ^ 2 =
      ∑ k, c k * Gj k σ := fun σ => by
    have h0 := Int.units_cast_sq (R := ℝ) (σ 0 (Fin.last N))
    have h1 := Int.units_cast_sq (R := ℝ) (σ 1 (Fin.last N))
    have h2 := Int.units_cast_sq (R := ℝ) (σ 2 (Fin.last N))
    have h3 := Int.units_cast_sq (R := ℝ) (σ 3 (Fin.last N))
    simp only [Fin.isValue, Fin.sum_univ_four, Matrix.cons_val_zero, Finset.prod_empty, mul_one,
      Matrix.cons_val_one, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, neg_mul, Matrix.cons_val, Fin.reduceEq,
      Fin.prod_univ_four, c, Gj, I]
    generalize ((σ 0 (Fin.last N) : ℤˣ) : ℝ) = a0 at *
    generalize ((σ 1 (Fin.last N) : ℤˣ) : ℝ) = a1 at *
    generalize ((σ 2 (Fin.last N) : ℤˣ) : ℝ) = a2 at *
    generalize ((σ 3 (Fin.last N) : ℤˣ) : ℝ) = a3 at *
    linear_combination ((a2 - a3) ^ 2) * (h0 + h1) + (2 - 2 * a0 * a1) * (h2 + h3)
  simp_rw [hpt]
  rw [integral_nested_gibbs_finset_sum (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) (E (π / 2)) hEm
    Finset.univ c Gj]
  have hend : ∀ k : Fin 4, ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 4 → Fin (N + 1) → ℤˣ,
        Gj k σ ∂(Measure.pi fun _ : Fin 4 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      ∫ z, Real.tanh (β * z * Real.sqrt q + h) ^ (I k).card ∂(gaussianReal 0 1) := fun k => by
    have := sk_cavity_decoupled_endpoint_replicas N β q h (I k) (fun _ => 1)
    simp only [one_mul, mul_one, integral_const, probReal_univ, one_smul] at this
    exact this
  have hc2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc3 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  have hc4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  simp only [Fin.sum_univ_four, hend, c, I, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Finset.card_empty, hc2, hc3, hc4, hfix]
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
  ring

/-- The coefficient `α / (1 - β² α) / (N + 1)` of the overlap-CLT variances is nonnegative and at
most `A / (N + 1)` when `0 ≤ α ≤ 1` and `1 - β² α ≥ A⁻¹`. -/
theorem div_one_sub_sq_mul_div_bounds {β α A : ℝ} {N : ℕ} (hA : 0 < A) (hα : 0 ≤ α ∧ α ≤ 1)
    (hden : A⁻¹ ≤ 1 - β ^ 2 * α) :
    0 ≤ α / (1 - β ^ 2 * α) / (N + 1 : ℝ) ∧
      α / (1 - β ^ 2 * α) / (N + 1 : ℝ) ≤ A / (N + 1 : ℝ) := by
  have h1 := div_mem_Icc_of_inv_le hA hden hα
  exact ⟨div_nonneg h1.1 (by positivity), div_le_div_of_nonneg_right h1.2 (by positivity)⟩

/-- Generic four-variable rectangle bound: `((x₀ - x₁)(x₂ - x₃))² ≤ 16` for `|x_i| ≤ 1`. -/
theorem sq_rect_le_of_abs_le_one {x₀ x₁ x₂ x₃ : ℝ}
    (h0 : |x₀| ≤ 1) (h1 : |x₁| ≤ 1) (h2 : |x₂| ≤ 1) (h3 : |x₃| ≤ 1) :
    ((x₀ - x₁) * (x₂ - x₃)) ^ 2 ≤ 16 := by
  have hd1 : |x₀ - x₁| ≤ 2 := (abs_sub x₀ x₁).trans (by linarith)
  have hd2 : |x₂ - x₃| ≤ 2 := (abs_sub x₂ x₃).trans (by linarith)
  have hp : |(x₀ - x₁) * (x₂ - x₃)| ≤ 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (x₀ - x₁), abs_nonneg (x₂ - x₃)]
  nlinarith [sq_abs ((x₀ - x₁) * (x₂ - x₃)), abs_nonneg ((x₀ - x₁) * (x₂ - x₃))]

/-- `((ε₁ - ε₂)(ε₃ - ε₄))² ≤ 16` for four signs. -/
theorem sq_sign_rect_le (u₀ u₁ u₂ u₃ : ℤˣ) :
    ((((u₀ : ℤ) : ℝ) - ((u₁ : ℤ) : ℝ)) * (((u₂ : ℤ) : ℝ) - ((u₃ : ℤ) : ℝ))) ^ 2 ≤ 16 :=
  sq_rect_le_of_abs_le_one (Int.abs_units_cast_le_one u₀) (Int.abs_units_cast_le_one u₁)
    (Int.abs_units_cast_le_one u₂) (Int.abs_units_cast_le_one u₃)

/-- **The last site of the rectangular overlap** (Eq. (1.215) with `τ₁ = ∞`, and Eq. (1.242)): with
`q̂ = 𝔼 tanh⁴ (β z √q + h)`,
`|ν(((ε₁ - ε₂)(ε₃ - ε₄))²) - 4 (1 - 2q + q̂)| ≤ 512 β² e^{144 β²} 𝔼⟨|R_{1,2} - q|⟩`. -/
theorem abs_sk_rect_last_site_sq_sub_le (N : ℕ) (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (ν : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν 4) :
    |ν (fun σ => ((((σ 0 (Fin.last N) : ℤˣ) : ℝ) - ((σ 1 (Fin.last N) : ℤˣ) : ℝ)) *
        (((σ 2 (Fin.last N) : ℤˣ) : ℝ) - ((σ 3 (Fin.last N) : ℤˣ) : ℝ))) ^ 2) -
      4 * ((∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) - 2 * q + 1)| ≤
      512 * β ^ 2 * Real.exp (144 * β ^ 2) *
        ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  have T := sk_cavity_nu_sub_nu_zero_le_of_abs_le N 4 β q h (fixedPoint_mem_Icc hfix) (M := 16)
    (fun σ => ((((σ 0 (Fin.last N) : ℤˣ) : ℝ) - ((σ 1 (Fin.last N) : ℤˣ) : ℝ)) *
      (((σ 2 (Fin.last N) : ℤˣ) : ℝ) - ((σ 3 (Fin.last N) : ℤˣ) : ℝ))) ^ 2)
    fun σ => (abs_of_nonneg (sq_nonneg _)).trans_le (sq_sign_rect_le _ _ _ _)
  have hdec := sk_cavity_decoupled_rect_sq N β q h
    ((integral_tanh_pow_mul_z_sqrt_eq β q h 2).trans hfix)
  dsimp only at T hdec
  rw [hdec, ← hν, integral_tanh_pow_mul_z_sqrt_eq] at T
  refine T.trans_eq (congrArg (· * _) ?_)
  rw [show 4 * (((4 : ℕ) : ℝ) + 2) ^ 2 * β ^ 2 = 144 * β ^ 2 by push_cast; ring]
  push_cast
  ring

/-- `𝔼⟨|R_{1,2} - q|⟩ ≤ (K₁ + 1) / (2 √M)` if `𝔼⟨(R_{1,2} - q)²⟩ ≤ K₁ / M`, by
`|x| ≤ (√M x² + 1/√M) / 2`. -/
theorem sk_abs_dev_le (N : ℕ) (β h q K₁ : ℝ)
    (hD2 : (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤ K₁ / ((N : ℝ) + 1)) :
    (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤
      (K₁ + 1) / (2 * Real.sqrt ((N : ℝ) + 1)) := by
  have hM0 : 0 < (N : ℝ) + 1 := by positivity
  have hs0 : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 hM0
  have hs2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hM0.le
  set s := Real.sqrt ((N : ℝ) + 1) with hs
  have hpt : ∀ x : ℝ, |x| ≤ s / 2 * x ^ 2 + 1 / (2 * s) := fun x => by
    have key : s / 2 * x ^ 2 + 1 / (2 * s) - |x| = (s * |x| - 1) ^ 2 / (2 * s) := by
      field_simp
      rw [← sq_abs x]
      ring
    have : 0 ≤ (s * |x| - 1) ^ 2 / (2 * s) := div_nonneg (sq_nonneg _) (by positivity)
    linarith only [key, this]
  calc _ ≤ ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        (s / 2 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2 + 1 / (2 * s))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
        integral_integral_sk_replica_mono N 2 β h
          (Φ := fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|)
          (Ψ := fun σ => s / 2 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2 + 1 / (2 * s)) fun σ => hpt _
    _ = s / 2 * (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) + 1 / (2 * s) :=
        integral_integral_sk_replica_affine N 2 β h (s / 2) (1 / (2 * s)) _
    _ ≤ s / 2 * (K₁ / ((N : ℝ) + 1)) + 1 / (2 * s) := by
        have := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ s / 2)
        linarith only [this]
    _ = (K₁ + 1) / (2 * s) := by
        rw [← hs2]
        field_simp

end SpinGlasses
