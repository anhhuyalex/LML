/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenTheorem
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
import TauCeti.Analysis.Real.Sqrt
public import Aesop.BuiltinRules
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.WickFormula
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Hanen's theorem as a limit, and the moments of the limit law (Talagrand, Eq. (1.329)-(1.330))

`sk_spin_covariance_moment_approx` gives the moments of `√N(⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩)` with an explicit
error. Here
they are stated as limits, and the right-hand side is identified with the moments of the law
`β g ch⁻²Y₁ ch⁻²Y₂ / √(1 - β²α)` of Eq. (1.330) for independent standard Gaussians `g, z₁, z₂`.
Convergence in law is not claimed.

## Main declarations

* `SpinGlasses.tendsto_sqrt_pow_mul_integral_sk_covariance_pow`: the limit form of Eq. (1.329)
  under uniform replica symmetry of the full and the reduced parameters.
* `SpinGlasses.sk_hanen_limit`: the limit form of Eq. (1.329) for `4 β² < 1`.
* `SpinGlasses.integral_prod_gaussian_inv_cosh_sq_pow`: the moments of the displayed law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real

namespace SpinGlasses

/-- **Hanen's theorem as a limit, for uniformly replica symmetric parameters.** Under the
hypotheses of `sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric`, for
`(β, h, q) ∈ Θ` and any `k`, `(√(n+2))^k 𝔼(⟨σ₀σ₁⟩ - ⟨σ₀⟩⟨σ₁⟩)^k` in the system with `n + 2` spins
tends to `a_k (β²/(1 - β²α))^{k/2} (𝔼 ch^{-2k} Y)²`, where `a_k = 𝔼 g^k` and
`α = 1 - 2q + 𝔼 th⁴ Y`. -/
theorem tendsto_sqrt_pow_mul_integral_sk_covariance_pow
    {Θ Θ' : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    (hΘ' : IsUniformlyReplicaSymmetric Θ') (L : ℝ) (N₀ : ℕ)
    (hred : ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ N ≥ N₀, ∃ q' : ℝ,
      (β * √((N : ℝ) / ((N : ℝ) + 1)), h, q') ∈ Θ' ∧ |q - q'| ≤ L / ((N : ℝ) + 1))
    {β h q : ℝ} (hx : (β, h, q) ∈ Θ) (k : ℕ) :
    Tendsto (fun n : ℕ => √((n : ℝ) + 2) ^ k * ∫ g : FinPairs (n + 2) → ℝ,
        ((∫ σ, (σ 0 : ℝ) * (σ 1 : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (n + 2) β h g))) -
          (∫ σ, (σ 0 : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (n + 2) β h g))) *
          (∫ σ, (σ 1 : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (n + 2) β h g)))) ^ k
        ∂(Measure.pi fun _ : FinPairs (n + 2) => gaussianReal 0 1)) atTop
      (𝓝 ((∫ x : ℝ, x ^ k ∂gaussianReal 0 1) * √(β ^ 2 / (1 - β ^ 2 *
          ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1))) ^ k *
        (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2)) := by
  obtain ⟨K, -, hK⟩ := sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric
    hΘ hΘ' L N₀ hred k
  have hden := hΘ.one_sub_sq_mul_pos hx
  rw [integral_tanh_pow_mul_z_sqrt_eq] at hden
  set v : ℝ := β ^ 2 / (1 - β ^ 2 *
    ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)) with hv
  have hv0 : 0 ≤ v := div_nonneg (sq_nonneg β) hden.le
  set T : ℝ := ∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1
  -- the main term, rescaled
  have hmain (M : ℝ) (hM : 0 < M) :
      √M ^ k * ((∫ x : ℝ, x ^ k ∂gaussianReal 0 1) * (v / M) ^ (k / 2) * T ^ 2) =
        (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) * √v ^ k * T ^ 2 := by
    rcases Nat.even_or_odd' k with ⟨p, hp | hp⟩
    · have hsq {x : ℝ} (hx : 0 ≤ x) : √x ^ k = x ^ p := by rw [hp, pow_mul, Real.sq_sqrt hx]
      rw [hsq hM.le, hsq hv0, show k / 2 = p by omega, div_pow]
      field_simp
    · have ha : ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 = 0 := by
        rw [hp, integral_pow_gaussianReal_odd]
      simp [ha]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_const_div_sqrt_natCast_add K 2)
  have hM : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsqrt : √((n : ℝ) + 2) ^ k ≠ 0 := by positivity
  have hb := hK β h q hx (n + 1) 0 1 (by simp)
  simp only [Nat.cast_succ, add_assoc, one_add_one_eq_two] at hb
  rw [mul_comm ((n : ℝ) + 2), ← div_div, ← hv] at hb
  have hden' : ((n : ℝ) + 2) ^ (((k + 1 : ℕ) : ℝ) / 2) = √((n : ℝ) + 2) ^ k * √((n : ℝ) + 2) := by
    rw [← Real.sqrt_pow_eq_rpow hM.le, Real.sqrt_pow hM.le, pow_succ]
  rw [← hmain ((n : ℝ) + 2) hM, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  push_cast at hden' ⊢
  rw [hden', mul_div_assoc', mul_div_mul_left _ _ hsqrt]

/-- **Talagrand's Theorem 1.11.1 as a limit (Eq. (1.329)).** For `4 β² < 1`, a root `q` of
`q = 𝔼 th²(β√q z + h)`, any `k`, and the sites `0, 1` of the system with `n + 2` spins,
`(√(n+2))^k 𝔼(⟨σ₀σ₁⟩ - ⟨σ₀⟩⟨σ₁⟩)^k` tends to `a_k (β²/(1 - β²α))^{k/2} (𝔼 ch^{-2k} Y)²`,
where `α = 1 - 2q + 𝔼 th⁴`. For odd `k` both sides vanish: `a_k = 0`. -/
theorem sk_hanen_limit (β h q : ℝ) (hβ : 4 * β ^ 2 < 1)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂gaussianReal 0 1 = q) (k : ℕ) :
    Tendsto (fun n : ℕ =>
      (Real.sqrt ((n : ℝ) + 2)) ^ k *
      ∫ g : FinPairs (n + 1 + 1) → ℝ,
        (∫ σ : Fin (n + 1 + 1) → ℤˣ, (σ 0 : ℝ) * (σ 1 : ℝ)
            ∂(Measure.count.tilted fun σ : Fin (n + 1 + 1) → ℤˣ =>
              (Real.sqrt ((n : ℝ) + 2))⁻¹ * β *
                (∑ p : FinPairs (n + 1 + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
                h * ∑ i : Fin (n + 1 + 1), (σ i : ℝ)) -
          (∫ σ : Fin (n + 1 + 1) → ℤˣ, (σ 0 : ℝ)
              ∂(Measure.count.tilted fun σ : Fin (n + 1 + 1) → ℤˣ =>
                (Real.sqrt ((n : ℝ) + 2))⁻¹ * β *
                  (∑ p : FinPairs (n + 1 + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
                  h * ∑ i : Fin (n + 1 + 1), (σ i : ℝ))) *
          (∫ σ : Fin (n + 1 + 1) → ℤˣ, (σ 1 : ℝ)
              ∂(Measure.count.tilted fun σ : Fin (n + 1 + 1) → ℤˣ =>
                (Real.sqrt ((n : ℝ) + 2))⁻¹ * β *
                  (∑ p : FinPairs (n + 1 + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
                  h * ∑ i : Fin (n + 1 + 1), (σ i : ℝ)))) ^ k
        ∂(Measure.pi fun _ : FinPairs (n + 1 + 1) => gaussianReal 0 1))
      atTop
      (𝓝 ((∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
        (√(β ^ 2 / (1 - β ^ 2 *
          ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))) ^ k *
        (∫ z : ℝ, (Real.cosh (β * z * Real.sqrt q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2)) := by
  have hβ₀ : 4 * |β| ^ 2 < 1 := by rwa [sq_abs]
  have hΘ := isUniformlyReplicaSymmetric_of_sq_le |β| hβ₀
  have h1 := tendsto_sqrt_pow_mul_integral_sk_covariance_pow hΘ hΘ 1 0
    (fun b h q hx N _ => exists_reduced_parameters_of_sq_le |β| hβ₀ b h q hx N) (β := β)
    (h := h) (q := q)
    ⟨hfix, (sq_abs β).ge⟩ k
  simpa only [skGibbsEnergy_succ_eq, Nat.cast_succ, add_assoc, one_add_one_eq_two] using h1

/-- **The moments of the law (1.330).** For independent standard Gaussians `g, z₁, z₂` and
`Yᵢ = β zᵢ √q + h`, the `k`-th moment of `c g ch⁻²Y₁ ch⁻²Y₂` is
`a_k c^k (𝔼 ch^{-2k} Y)²`, where `a_k = 𝔼 g^k`. The constant `c` is arbitrary here; the law of
Eq. (1.330) has `c = β/√(1 - β²α)`, and `sk_hanen_limit` gives the matching limit of the moments
of the overlap fluctuation. -/
theorem integral_prod_gaussian_inv_cosh_sq_pow (β h q c : ℝ) (k : ℕ) :
    ∫ w : ℝ × ℝ × ℝ,
      (c * w.1 * ((Real.cosh (β * w.2.1 * Real.sqrt q + h) ^ 2)⁻¹) *
        ((Real.cosh (β * w.2.2 * Real.sqrt q + h) ^ 2)⁻¹)) ^ k
      ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) =
    (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) * c ^ k *
      (∫ z : ℝ, (Real.cosh (β * z * Real.sqrt q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2 := by
  let F : ℝ → ℝ := fun z => (Real.cosh (β * z * Real.sqrt q + h) ^ (2 * k))⁻¹
  have hint (w : ℝ × ℝ × ℝ) :
      (c * w.1 * ((Real.cosh (β * w.2.1 * Real.sqrt q + h) ^ 2)⁻¹) *
        ((Real.cosh (β * w.2.2 * Real.sqrt q + h) ^ 2)⁻¹)) ^ k =
      c ^ k * (w.1 ^ k * (F w.2.1 * F w.2.2)) := by
    simp only [F, mul_pow, inv_pow, ← pow_mul]
    ring
  simp_rw [hint]
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ k)
    (fun y : ℝ × ℝ => F y.1 * F y.2), integral_prod_mul F F]
  ring

end SpinGlasses
