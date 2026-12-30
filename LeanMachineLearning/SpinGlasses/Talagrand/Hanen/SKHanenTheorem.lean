/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.MomentPairing
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenCovarianceReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenLeadingShift
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenOddProduct
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenReducedEval
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Aesop.BuiltinRules
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.WickFormula
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenProductTaylor
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenReducedSystem
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Hanen's Theorem (Talagrand, Theorem 1.11.1, Eq. (1.329))

This module states Hanen's Theorem on the non-Gaussian limit of the two-spin overlap fluctuation:
for $\beta < 1/2$,
$$\mathbb E(\langle \sigma_1 \sigma_2 \rangle - \langle \sigma_1 \rangle \langle \sigma_2 \rangle)^k
= a(k) \left( \frac{\beta^2}{(N+1)(1 - \beta^2(1 - 2q + \hat q))} \right)^{k/2}
(\mathbb E \operatorname{ch}^{-2k} Y)^2 + O((N+1)^{-(k+1)/2}),$$
where $a(k) = \mathbb E g^k$ ($a(k) = (k-1)!!$ for $k$ even, $0$ for $k$ odd).

The expansion is proved for every uniformly replica symmetric set of parameters. The proof uses the
cavity method: the system with `N + 1` spins left after the removal of one spin has the inverse
temperature `β √((N+1)/(N+2))`, so this second set of parameters must also be uniformly replica
symmetric, with a fixed point at distance `O(1/N)`.

## Main declarations

* `SpinGlasses.sk_spin_covariance_odd_moment_le`,
  `SpinGlasses.sk_spin_covariance_even_moment_approx`: the two parities, for uniformly replica
  symmetric parameters.
* `SpinGlasses.sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric`: the theorem for
  uniformly replica symmetric parameters.
* `SpinGlasses.sk_spin_covariance_moment_approx`: Theorem 1.11.1, for `4 β² ≤ 4 β₀² < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- **Hanen's theorem, odd moments.** For odd `k = 2m + 1` the Gaussian moment `a(k)` vanishes, and
the `k`-th moment of `⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩` in the system with `N + 2` spins is `O((N+2)^{-(m+1)})`,
uniformly over a uniformly replica symmetric set that contains the parameters of the full and of
the reduced system. -/
theorem sk_spin_covariance_odd_moment_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (L : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qm : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)), h, qm) ∈ Θ → |q - qm| ≤ L / ((N : ℝ) + 2) →
      ∀ i₁ i₂ : Fin (N + 2), i₁ ≠ i₂ →
      |∫ g : FinPairs (N + 2) → ℝ,
          ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) -
            (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) *
            (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g)))) ^
              (2 * m + 1)
          ∂(Measure.pi fun _ : FinPairs (N + 2) => gaussianReal 0 1)| ≤
        K / ((N : ℝ) + 2) ^ (m + 1) := by
  obtain ⟨K, hK, hbound⟩ := sk_hanen_odd_spin_product_bound hΘ L (2 * (2 * m + 1)) m
  refine ⟨K, hK, fun β h q qm hx N hxm hqm i₁ i₂ hij => ?_⟩
  rw [integral_sk_covariance_pow_eq_skCavityPathMean N (2 * m + 1) β q h hij, abs_mul,
    abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (hbound β h q qm hx N hxm hqm (fun w => (finPair0 w, finPair1 w)) finPair_disjoint)

/-- **Hanen's theorem, even moments.** For even `k = 2p`, the `2p`-th moment of
`⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩` in the system with `N + 2` spins is
`a(2p) (β² / ((N+2) (1 - β² α)))^p (𝔼 ch^{-4p} Y)² + O((N+2)^{-(2p+1)/2})` with `a(2p) = 𝔼 g^{2p}`
and `α = 1 - 2q + 𝔼 th⁴ Y`, uniformly over a uniformly replica symmetric set that contains the
parameters of the full and of the reduced system. -/
theorem sk_spin_covariance_even_moment_approx {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (L : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qm : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)), h, qm) ∈ Θ → |q - qm| ≤ L / ((N : ℝ) + 2) →
      ∀ i₁ i₂ : Fin (N + 2), i₁ ≠ i₂ →
      |∫ g : FinPairs (N + 2) → ℝ,
          ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) -
            (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) *
            (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g)))) ^ (2 * p)
          ∂(Measure.pi fun _ : FinPairs (N + 2) => gaussianReal 0 1) -
        (∫ x : ℝ, x ^ (2 * p) ∂gaussianReal 0 1) *
          (β ^ 2 / (((N : ℝ) + 2) * (1 - β ^ 2 *
            ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))) ^ p *
          (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1) ^ 2| ≤
        K / ((N : ℝ) + 2) ^ (((2 * p + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨B, hB1, hB⟩ := hΘ.exists_bound
  obtain ⟨K1, hK1, hb1⟩ := sk_hanen_spin_product_taylor hΘ L (2 * (2 * p)) (2 * p)
  obtain ⟨K4, hK4, hb4⟩ := sk_hanen_reduced_full_rect_eval hΘ p (2 * (2 * p))
  obtain ⟨K5, hK5, hb5⟩ := sk_hanen_leading_term_shift hΘ L p
  set c : ℝ := (Fintype.card (Finpartition.Pairing (univ : Finset (Fin (2 * p)))) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨K1 + B ^ p * (c * (2 ^ (((2 * p + 1 : ℕ) : ℝ) / 2) * K4) + c * K5), by positivity,
    fun β h q qm hx N hxm hqm i₁ i₂ hij => ?_⟩
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [integral_sk_covariance_pow_eq_skCavityPathMean N (2 * p) β q h hij]
  -- the Taylor step
  have hT := hb1 β h q qm hx N hxm hqm (fun w => (finPair0 w, finPair1 w)) finPair_disjoint
  dsimp only at hT
  rw [show (2 * p + 1) / 2 = p by omega,
    show (((2 * p : ℕ) : ℝ) + 1) / 2 = ((2 * p + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at hT
  -- the derivative at the decoupled endpoint is a sum over the pairings
  have hder := sk_hanen_pairing_derivative_eq_sum (N + 1) p (2 * (2 * p)) β q h
    (fixedPoint_mem_Icc (hΘ.fixedPoint hx)) (fun w => (finPair0 w, finPair1 w))
    finPair0_ne_finPair1 finPair_disjoint (fun ρ => ∏ w : Fin (2 * p),
      ((ρ (finPair0 w) (Fin.last N) : ℝ) - (ρ (finPair1 w) (Fin.last N) : ℝ)))
  -- each pairing, evaluated in the reduced system
  have hE4 (P : Finpartition.Pairing (univ : Finset (Fin (2 * p)))) :=
    (hb4 β h _ q qm hxm N (inv_sqrt_mul_cavity_beta N β) P finPair0 finPair1
      finPair0_ne_finPair1 finPair_disjoint).trans
    (Real.div_rpow_le_rpow_mul_div_rpow hN hN2 two_pos.le
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity) hK4.le)
  have hE5 := hb5 β h _ q qm hx N rfl hxm hqm
  have hkey := abs_mul_sub_leading_le_of_taylor_and_pairing_bounds p (β ^ 2) B _
    ((2 : ℝ)⁻¹ ^ (2 * p)) c _ _ _ _ _ _ _ _ (sq_nonneg β) (hB hx).1
    (abs_integral_inv_cosh_pow_le_one (4 * p) fun z => β * z * √q + h) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hc0 hT hder
    (Finset.abs_sum_sub_card_mul_le_of_abs_sub_le _ _ _ hE4) hE5
  have hD := (hΘ.one_sub_sq_mul_pos hx).ne'
  rw [integral_tanh_pow_mul_z_sqrt_eq] at hD
  have hcard : c = ∫ x : ℝ, x ^ (2 * p) ∂gaussianReal 0 1 := by
    simpa using (Finpartition.Pairing.integral_pow_card_gaussianReal 1
      (univ : Finset (Fin (2 * p)))).symm
  rw [gaussian_moment_eq_rescaled_leading_bracket p ((N : ℝ) + 2) (β ^ 2) _ _ _ c _ hN2 hD rfl
    hcard]
  refine hkey.trans_eq ?_
  ring

/-- The moments of a spin covariance are bounded: `|𝔼 (⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩)^k| ≤ 2^k`. -/
theorem abs_integral_sk_covariance_pow_le (N k : ℕ) (β h : ℝ) (i₁ i₂ : Fin N) :
    |∫ g : FinPairs N → ℝ,
        ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g))) -
          (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g))) *
          (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ^ k
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤ 2 ^ k := by
  refine abs_integral_le_of_forall_abs_le _ fun g => ?_
  have : IsProbabilityMeasure (Measure.count.tilted (skGibbsEnergy N β h g)) :=
    isProbabilityMeasure_tilted .of_finite
  have hs (i : Fin N) (σ : Fin N → ℤˣ) : |(σ i : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) k
  rw [abs_mul, ← one_add_one_eq_two]
  refine add_le_add (abs_integral_le_of_forall_abs_le _ fun σ => ?_)
    ((mul_le_of_le_one_left (abs_nonneg _)
      (abs_integral_le_of_forall_abs_le _ fun σ => (hs i₁ σ).le)).trans
      (abs_integral_le_of_forall_abs_le _ fun σ => (hs i₂ σ).le))
  rw [abs_mul, hs, hs, one_mul]

/-- **Hanen's theorem in the system with `N + 2` spins, for either parity**, when the parameters of
the reduced system with `N + 1` spins belong to the same uniformly replica symmetric set. -/
theorem sk_spin_covariance_moment_approx_of_reduced_mem {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (L : ℝ) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q qm : ℝ, (β, h, q) ∈ Θ → ∀ N : ℕ,
      (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)), h, qm) ∈ Θ →
      |q - qm| ≤ L / ((N : ℝ) + 2) → ∀ i₁ i₂ : Fin (N + 2), i₁ ≠ i₂ →
      |∫ g : FinPairs (N + 2) → ℝ,
          ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) -
            (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g))) *
            (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 2) β h g)))) ^ k
          ∂(Measure.pi fun _ : FinPairs (N + 2) => gaussianReal 0 1) -
        (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
          (β ^ 2 / (((N : ℝ) + 2) * (1 - β ^ 2 *
            ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))) ^
              (k / 2) *
          (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2| ≤
        K / ((N : ℝ) + 2) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left p two_pos, ← mul_assoc]
    exact sk_spin_covariance_even_moment_approx hΘ L p
  · have hp : ((2 * p + 1 + 1 : ℕ) : ℝ) / 2 = (p + 1 : ℕ) := by push_cast; ring
    simp only [integral_pow_gaussianReal_odd, zero_mul, sub_zero, hp, Real.rpow_natCast]
    exact sk_spin_covariance_odd_moment_le hΘ L p

/-- **Hanen's theorem for uniformly replica symmetric parameters.** Let `Θ` and `Θ'` be uniformly
replica symmetric, and suppose that for `N ≥ N₀` and `(β, h, q) ∈ Θ` the reduced parameters
`(β √(N/(N+1)), h, q')` belong to `Θ'` for some `q'` with `|q - q'| ≤ L/(N+1)`. Then, uniformly
over `Θ`, the `k`-th moment of `⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩` in the system with `N + 1` spins is
`a(k) (β² / ((N+1) (1 - β² α)))^{k/2} (𝔼 ch^{-2k} Y)² + O((N+1)^{-(k+1)/2})`, where
`a(k) = 𝔼 g^k` and `α = 1 - 2q + 𝔼 th⁴ Y`. -/
theorem sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric
    {Θ Θ' : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    (hΘ' : IsUniformlyReplicaSymmetric Θ') (L : ℝ) (N₀ : ℕ)
    (hred : ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ N ≥ N₀, ∃ q' : ℝ,
      (β * √((N : ℝ) / ((N : ℝ) + 1)), h, q') ∈ Θ' ∧ |q - q'| ≤ L / ((N : ℝ) + 1)) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ (N : ℕ) (i₁ i₂ : Fin (N + 1)), i₁ ≠ i₂ →
      |∫ g : FinPairs (N + 1) → ℝ,
          ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) -
            (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) *
            (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)))) ^ k
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) -
        (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
          (β ^ 2 / (((N : ℝ) + 1) * (1 - β ^ 2 *
            ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))) ^
              (k / 2) *
          (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2| ≤
        K / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_spin_covariance_moment_approx_of_reduced_mem (hΘ.union hΘ') L k
  obtain ⟨A, hA1, hA⟩ := hΘ.exists_bound
  have hA0 : 0 < A := one_pos.trans_le hA1
  set a : ℝ := ∫ x : ℝ, x ^ k ∂gaussianReal 0 1
  set e : ℝ := ((k + 1 : ℕ) : ℝ) / 2 with he
  have he0 : 0 ≤ e := by positivity
  set C : ℝ := 2 ^ k + |a| * (A * A) ^ (k / 2)
  refine ⟨K + C * ((N₀ : ℝ) + 1) ^ e, by positivity, fun β h q hx N i₁ i₂ hij => ?_⟩
  rcases le_or_gt N₀ N with hN | hN
  · -- large systems
    obtain ⟨q', hq', hqq⟩ := hred β h q hx N hN
    cases N with
    | zero => exact absurd (Subsingleton.elim (α := Fin 1) i₁ i₂) hij
    | succ N =>
      simp only [Nat.cast_succ, add_assoc, one_add_one_eq_two] at hq' hqq ⊢
      refine (hbound β h q q' (.inl hx) N (.inr hq') hqq i₁ i₂ hij).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
  · -- small systems: both terms are bounded
    have hbd := hA hx
    rw [integral_tanh_pow_mul_z_sqrt_eq] at hbd
    have hJ := abs_integral_inv_cosh_pow_le_one (2 * k) fun z => β * z * √q + h
    have hD : |β ^ 2 / (((N : ℝ) + 1) * (1 - β ^ 2 *
        ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))| ≤ A * A := by
      have hpos := (inv_pos.2 hA0).trans_le hbd.2
      rw [abs_of_nonneg (by positivity), show A * A = A / A⁻¹ by rw [div_inv_eq_mul]]
      refine div_le_div₀ hA0.le hbd.1 (inv_pos.2 hA0) (hbd.2.trans ?_)
      exact le_mul_of_one_le_left hpos.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
    refine (abs_sub _ _).trans
      ((add_le_add (abs_integral_sk_covariance_pow_le (N + 1) k β h i₁ i₂) ?_).trans
        (show C ≤ _ from ?_))
    · rw [abs_mul, abs_mul, abs_pow, abs_pow]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hJ)).trans
        (by gcongr)
    · rw [le_div_iff₀ (by positivity)]
      refine le_add_of_nonneg_of_le hK.le ?_
      gcongr

/-- In Talagrand's range `4 β₀² < 1`, the parameters of the reduced system satisfy the hypothesis
of `sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric` with `L = 1` and `N₀ = 0`. -/
theorem exists_reduced_parameters_of_sq_le (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) (β h q : ℝ)
    (hx : (β, h, q) ∈ {x : ℝ × ℝ × ℝ |
      ∫ t, Real.tanh (x.1 * √x.2.2 * t + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 ∧
        x.1 ^ 2 ≤ β₀ ^ 2}) (N : ℕ) :
    ∃ q' : ℝ, (β * √((N : ℝ) / ((N : ℝ) + 1)), h, q') ∈ {x : ℝ × ℝ × ℝ |
      ∫ t, Real.tanh (x.1 * √x.2.2 * t + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 ∧
        x.1 ^ 2 ≤ β₀ ^ 2} ∧ |q - q'| ≤ 1 / ((N : ℝ) + 1) := by
  obtain ⟨q', -, hfix', hq'⟩ := exists_fixedPoint_cavity h q
    (by linarith only [hx.2, hβ₀, sq_nonneg β₀]) hx.1 (N := N)
  refine ⟨q', ⟨hfix', ?_⟩, hq'⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (mul_le_of_le_one_right (sq_nonneg β)
    ((div_le_one (by positivity)).2 (by linarith))).trans hx.2

/-- **Talagrand's Theorem 1.11.1 (A. Hanen, Eq. (1.329)).** Non-Gaussian limit of the two-spin
overlap fluctuation: for $\beta^2 \le \beta_0^2 < 1/4$, the $k$-th moment of
$\langle \sigma_1 \sigma_2 \rangle - \langle \sigma_1 \rangle \langle \sigma_2 \rangle$ is
$a(k) (\beta^2 / ((N+1)(1 - \beta^2(1 - 2q + \hat q))))^{k/2}$ times
$(\mathbb E \operatorname{ch}^{-2k} Y)^2$ up to $O((N+1)^{-(k+1)/2})$,
uniformly in the high-temperature regime. It is the case of Talagrand's range of parameters in
`sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric`. -/
theorem sk_spin_covariance_moment_approx (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ),
      (∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂gaussianReal 0 1 = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ (N : ℕ)
      (i₁ i₂ : Fin (N + 1)), i₁ ≠ i₂ →
      |∫ g : FinPairs (N + 1) → ℝ,
          ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) -
            (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) *
            (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)))) ^ k
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) -
        (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
          (β ^ 2 / (((N : ℝ) + 1) * (1 - β ^ 2 *
            ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))) ^
              (k / 2) *
          (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2| ≤
        K / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric
    (isUniformlyReplicaSymmetric_of_sq_le β₀ hβ₀) (isUniformlyReplicaSymmetric_of_sq_le β₀ hβ₀)
    1 0 (fun β h q hx N _ => exists_reduced_parameters_of_sq_le β₀ hβ₀ β h q hx N) k
  exact ⟨K, hK, fun β h q hfix hβ => hbound β h q ⟨hfix, hβ⟩⟩

end SpinGlasses
