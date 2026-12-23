/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LinearInequalities

/-!
# Intersections of random half-spaces with a ball or a sphere

Let `g k`, `k ∈ κ`, be independent vectors of i.i.d. standard Gaussian coordinates indexed by `ν`,
and let `N = card ν`. This file states the results of
`LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LinearInequalities` for the
half-spaces `{ρ | τ k ≤ N^{-1/2} g k ⬝ᵥ ρ}` and the ball or the sphere of radius of order `√N`,
which is the scaling of the perceptron. The thresholds `τ k` may depend on `k`.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_pi_not_forall_exists_le_exp`: let `card κ ≤ α N` and
  `∑ k, E (τ k + R z)₊² ≤ m N` with `m < R²`. With probability at least `1 - 4 exp (-c' N)`, for all
  `v` with `|v| ≤ c √N` at once there is `ρ` with `|ρ| ≤ R √N` and
  `τ k + δ + v k ≤ N^{-1/2} g k ⬝ᵥ ρ` for all `k`. The constants `δ, c, c' > 0` depend only on
  `α`, `m` and `R`.
* `ProbabilityTheory.exists_radius_forall_sum_integral_le`: for `α < 2` and thresholds with
  `∑ k, τ k² ≤ C N`, some radius `R` satisfies the hypothesis of the first result.
* `ProbabilityTheory.measureReal_pi_exists_sum_sq_eq_le_exp`: if `∑ k, E (τ k + z)₊² ≥ m N` with
  `m ≥ 1`, then the sphere of radius `√N` meets all the half-spaces with probability at most
  `4 exp (-(√m - 1)² N / (8 π²))`.

For a constant threshold `τ` the last result says that the sphere misses the intersection as soon as
`card κ / N ≥ α₀ > α(τ) = 1 / E (τ + z)₊²`. This is Conjecture 8.4.4 of Talagrand's book, and a
theorem of Stojnic.

## References

* M. Stojnic, *Another look at the Gardner problem*, arXiv:1306.3979 (2013).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 8.3 and 8.4.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace ProbabilityTheory

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- The law of independent vectors `g k`, `k ∈ κ`, of i.i.d. standard Gaussian coordinates. -/
local notation "gaussianVectors" => Measure.pi fun _ : κ => Measure.pi fun _ : ν => gaussianReal 0 1

/-- A matrix of independent standard Gaussian entries acts as a standard Gaussian operator. -/
theorem exists_isStandardGaussianOperator_pi :
    ∃ A : (κ → ν → ℝ) → EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ κ,
      IsStandardGaussianOperator A gaussianVectors ∧ ∀ g y k, A g y k = g k ⬝ᵥ y := by
  have hm : Measurable (WithLp.toLp 2 : (ν → ℝ) → EuclideanSpace ℝ ν) := WithLp.measurable_toLp 2 _
  have hlaw (k : κ) : HasLaw (fun g : κ → ν → ℝ => (WithLp.toLp 2 (g k) : EuclideanSpace ℝ ν))
      (stdGaussian (EuclideanSpace ℝ ν)) gaussianVectors := by
    refine ⟨(hm.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
    rw [← map_pi_eq_stdGaussian]
    refine (Measure.map_map hm (measurable_pi_apply k)).symm.trans (congrArg _ ?_)
    exact (measurePreserving_eval (fun _ : κ => Measure.pi fun _ : ν => gaussianReal 0 1) k).map_eq
  refine ⟨_, isStandardGaussianOperator_of_iIndepFun hlaw
    (iIndepFun_pi (X := fun _ : κ => WithLp.toLp 2) fun _ => hm.aemeasurable), fun g y k => ?_⟩
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Uniform solvability, explicit constants.** If `∑ k, E (τ k + R z)₊² ≤ ((1 - η) R)² N`, then
outside an event of probability at most `4 exp (-η² N / (18 π²))`, for all `v` with `|v| ≤ c √N` at
once some `ρ` with `|ρ| ≤ R √N` satisfies `τ k + δ + v k ≤ N^{-1/2} g k ⬝ᵥ ρ` for all `k`. Here `δ`
and `c` are nonnegative with `δ √(card κ) + c √N ≤ η R √N / 3`. -/
theorem measureReal_pi_not_forall_exists_le_exp {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (τ : κ → ℝ) (h : ∑ k, ∫ z, max (τ k + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤
      ((1 - η) * R) ^ 2 * Fintype.card ν) {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hδc : δ * √(Fintype.card κ) + c * √(Fintype.card ν) ≤ η * R * √(Fintype.card ν) / 3) :
    (gaussianVectors).real {g | ¬∀ v : κ → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * Fintype.card ν →
        ∃ ρ : ν → ℝ, ∑ i, ρ i ^ 2 ≤ R ^ 2 * Fintype.card ν ∧
          ∀ k, τ k + δ + v k ≤ (√(Fintype.card ν))⁻¹ * (g k ⬝ᵥ ρ)} ≤
      4 * Real.exp (-(η ^ 2 * Fintype.card ν) / (18 * Real.pi ^ 2)) := by
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ν)).eq_or_lt with hN | hN
  · rw [← hN]
    simpa using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨A, hA, hAg⟩ := exists_isStandardGaussianOperator_pi (κ := κ) (ν := ν)
  have key := hA.measureReal_not_forall_exists_norm_le_le_exp_finrank hR hη hη1 τ
    (by rwa [finrank_euclideanSpace])
  rw [finrank_euclideanSpace] at key
  refine (measureReal_mono fun g => ?_).trans key
  simp only [Set.mem_ofPred_eq]
  refine mt fun hall v hv => ?_
  have hsN : 0 < √(Fintype.card ν : ℝ) := Real.sqrt_pos.2 hN
  have hw : ‖(WithLp.toLp 2 fun k => δ + v k : EuclideanSpace ℝ κ)‖ ≤
      η * R * √(Fintype.card ν) / 3 := by
    have h1 : ‖(WithLp.toLp 2 fun _ => δ : EuclideanSpace ℝ κ)‖ = δ * √(Fintype.card κ) := by
      simp [EuclideanSpace.norm_eq, mul_comm, Real.sqrt_sq hδ]
    have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ κ)‖ ≤ c * √(Fintype.card ν) := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hN.le]
      simpa using hv
    exact (norm_add_le (WithLp.toLp 2 fun _ => δ : EuclideanSpace ℝ κ) (WithLp.toLp 2 v)).trans
      (by linarith)
  obtain ⟨y, hy, hyk⟩ := hall _ hw
  refine ⟨fun i => √(Fintype.card ν) * y i, ?_, fun k => ?_⟩
  · simp only [mul_pow, Real.sq_sqrt hN.le, ← Finset.mul_sum]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    simpa [EuclideanSpace.norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg y) hy 2
  · have h1 := hyk k
    rw [hAg] at h1
    have h2 : g k ⬝ᵥ (fun i => √(Fintype.card ν) * y i) = √(Fintype.card ν) * (g k ⬝ᵥ y) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, inv_mul_cancel_left₀ hsN.ne']
    simpa [add_assoc] using h1

/-- **Uniform solvability of a random system of linear inequalities.** Let `m < R²`. There
are `δ, c, c' > 0` such that the following holds in every dimension `N = card ν` and for all
thresholds `τ` with `card κ ≤ α N` and `∑ k, E (τ k + R z)₊² ≤ m N`. With probability at least
`1 - 4 exp (-c' N)`, for all `v` with `|v| ≤ c √N` at once there is `ρ` with `|ρ| ≤ R √N` and
`τ k + δ + v k ≤ N^{-1/2} g k ⬝ᵥ ρ` for all `k`. -/
theorem exists_forall_measureReal_pi_not_forall_exists_le_exp {α m R : ℝ}
    (hR : 0 < R) (hm : m < R ^ 2) :
    ∃ δ > 0, ∃ c > 0, ∃ c' > 0, ∀ (κ : Type*) (ν : Type*) [Fintype κ] [Fintype ν] (τ : κ → ℝ),
      (Fintype.card κ : ℝ) ≤ α * Fintype.card ν →
      ∑ k, ∫ z, max (τ k + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤ m * Fintype.card ν →
      (Measure.pi fun _ : κ => Measure.pi fun _ : ν => gaussianReal 0 1).real
        {g | ¬∀ v : κ → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * Fintype.card ν →
          ∃ ρ : ν → ℝ, ∑ i, ρ i ^ 2 ≤ R ^ 2 * Fintype.card ν ∧
            ∀ k, τ k + δ + v k ≤ (√(Fintype.card ν))⁻¹ * (g k ⬝ᵥ ρ)} ≤
        4 * Real.exp (-c' * Fintype.card ν) := by
  set η : ℝ := 1 - √(max m 0) / R
  have hη0 : 0 < η := by
    have : √(max m 0) < R := (Real.sqrt_lt' hR).2 (max_lt hm (by positivity))
    exact sub_pos.2 ((div_lt_one hR).2 this)
  have hη1 : η ≤ 1 := sub_le_self _ (by positivity)
  have hsq : ((1 - η) * R) ^ 2 = max m 0 := by
    rw [show (1 - η) * R = √(max m 0) by simp only [η]; field_simp; ring,
      Real.sq_sqrt (le_max_right _ _)]
  refine ⟨η * R / (6 * (√α + 1)), by positivity, η * R / 6, by positivity,
    η ^ 2 / (18 * Real.pi ^ 2), by positivity, fun κ ν _ _ τ hκ hτ => ?_⟩
  refine (measureReal_pi_not_forall_exists_le_exp hR hη0.le hη1 τ (hτ.trans ?_) (by positivity)
    (by positivity) ?_).trans_eq ?_
  · rw [hsq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · have h1 : √(Fintype.card κ : ℝ) ≤ (√α + 1) * √(Fintype.card ν) := by
      refine (Real.sqrt_le_sqrt hκ).trans ?_
      rw [Real.sqrt_mul' _ (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η * R / (6 * (√α + 1)))
    have h3 : η * R / (6 * (√α + 1)) * ((√α + 1) * √(Fintype.card ν)) =
        η * R * √(Fintype.card ν) / 6 := by
      field_simp
    linarith
  · congr 2
    ring

/-- The square of the positive part of an affine function of a standard Gaussian variable is
integrable. -/
theorem integrable_max_add_mul_sq_gaussianReal (a R : ℝ) :
    Integrable (fun z : ℝ => max (a + R * z) 0 ^ 2) (gaussianReal 0 1) := by
  have : MemLp (fun z : ℝ => a + R * z) 2 (gaussianReal 0 1) :=
    (memLp_const _).add ((memLp_id_gaussianReal 2).const_mul R)
  exact this.pos_part.integrable_sq

/-- The second moment of the positive part of a standard Gaussian variable is `1 / 2`. -/
theorem integral_max_sq_gaussianReal : ∫ z, max z 0 ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have h1 := integral_max_add_neg_mul_sq_gaussianReal 0 1
  have hint (a : ℝ) := integrable_max_add_mul_sq_gaussianReal 0 a
  have h2 : ∫ z, (max (0 + -1 * z) 0 ^ 2 + max (0 + 1 * z) 0 ^ 2) ∂gaussianReal 0 1 = 1 := by
    have h3 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at this
      simpa using this
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans h3
    rcases le_total z 0 with hz | hz <;> simp [hz]
  rw [integral_add (hint _) (hint _), h1] at h2
  simp only [zero_add, one_mul] at h2
  linarith

/-- For `R ≥ 0` and `d > 0`, `E (a + R z)₊² ≤ (1 + 1/d) a² + (1 + d) R² / 2`. -/
theorem integral_max_add_mul_sq_gaussianReal_le (a : ℝ) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    ∫ z, max (a + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤ (1 + d⁻¹) * a ^ 2 + (1 + d) * R ^ 2 / 2 := by
  have hi : Integrable (fun z : ℝ => max z 0 ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_max_add_mul_sq_gaussianReal 0 1
  have hle (z : ℝ) : max (a + R * z) 0 ^ 2 ≤
      (1 + d⁻¹) * a ^ 2 + (1 + d) * R ^ 2 * max z 0 ^ 2 := by
    set p := max z 0
    have h1 : max (a + R * z) 0 ≤ |a| + R * p := by
      refine max_le (add_le_add (le_abs_self a) (mul_le_mul_of_nonneg_left (le_max_left _ _) hR)) ?_
      have : 0 ≤ p := le_max_right _ _
      positivity
    refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans ?_
    have h2 : (1 + d⁻¹) * a ^ 2 + (1 + d) * R ^ 2 * p ^ 2 - (|a| + R * p) ^ 2 =
        d⁻¹ * (|a| - d * (R * p)) ^ 2 := by
      rw [← sq_abs a]
      field_simp
      ring
    linarith [mul_nonneg (inv_pos.2 hd).le (sq_nonneg (|a| - d * (R * p)))]
  refine (integral_mono (integrable_max_add_mul_sq_gaussianReal a R)
    ((integrable_const _).add (hi.const_mul _)) hle).trans_eq ?_
  rw [integral_add' (integrable_const _) (hi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_max_sq_gaussianReal]
  ring

/-- **Existence of a radius below density `2`.** Let `0 ≤ α < 2` and `C ≥ 0`. Some `R ≥ 1` and
`m < R²` satisfy `∑ k, E (τ k + R z)₊² ≤ m N` for every `N` and all thresholds `τ` with
`card κ ≤ α N` and `∑ k, τ k² ≤ C N`. -/
theorem exists_radius_forall_sum_integral_le {α C : ℝ} (hα : 0 ≤ α) (hα2 : α < 2) (hC : 0 ≤ C) :
    ∃ R ≥ 1, ∃ m < R ^ 2, ∀ (κ : Type*) [Fintype κ] (τ : κ → ℝ) (N : ℝ),
      (Fintype.card κ : ℝ) ≤ α * N → ∑ k, τ k ^ 2 ≤ C * N →
      ∑ k, ∫ z, max (τ k + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤ m * N := by
  obtain ⟨d, hd0, hd1, rfl⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ α = 2 * (1 - d) :=
    ⟨(2 - α) / 2, by linarith, by linarith, by ring⟩
  set B := (1 + d⁻¹) * C
  have hB : 0 ≤ B := by positivity
  set R := 1 + B / d ^ 2
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R, hR1, B + (1 - d ^ 2) * R ^ 2, ?_, fun κ _ τ N hκ hτ => ?_⟩
  · have h1 : d ^ 2 * R = d ^ 2 + B := by simp only [R]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ d ^ 2 * R), pow_pos hd0 2]
  have hpt (a : ℝ) : ∫ z, max (a + R * z) 0 ^ 2 ∂gaussianReal 0 1 ≤
      (1 + d⁻¹) * a ^ 2 + (1 + d) * R ^ 2 / 2 :=
    integral_max_add_mul_sq_gaussianReal_le a (by positivity) hd0
  calc ∑ k, ∫ z, max (τ k + R * z) 0 ^ 2 ∂gaussianReal 0 1
      ≤ ∑ k, ((1 + d⁻¹) * τ k ^ 2 + (1 + d) * R ^ 2 / 2) := Finset.sum_le_sum fun k _ => hpt _
    _ = (1 + d⁻¹) * ∑ k, τ k ^ 2 + Fintype.card κ * ((1 + d) * R ^ 2 / 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ (1 + d⁻¹) * (C * N) + 2 * (1 - d) * N * ((1 + d) * R ^ 2 / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hτ (by positivity))
        (mul_le_mul_of_nonneg_right hκ (by positivity))
    _ = (B + (1 - d ^ 2) * R ^ 2) * N := by ring

/-- **Infeasibility on the sphere.** If `∑ k, E (τ k + z)₊² ≥ m N` with `m ≥ 1`, then the
probability that some `ρ` with `|ρ|² = N` satisfies `τ k ≤ N^{-1/2} g k ⬝ᵥ ρ` for all `k` is at most
`4 exp (-(√m - 1)² N / (8 π²))`. -/
theorem measureReal_pi_exists_sum_sq_eq_le_exp (τ : κ → ℝ) {m : ℝ} (hm : 1 ≤ m)
    (h : m * Fintype.card ν ≤ ∑ k, ∫ z, max (τ k + z) 0 ^ 2 ∂gaussianReal 0 1) :
    (gaussianVectors).real {g | ∃ ρ : ν → ℝ, ∑ i, ρ i ^ 2 = Fintype.card ν ∧
        ∀ k, τ k ≤ (√(Fintype.card ν))⁻¹ * (g k ⬝ᵥ ρ)} ≤
      4 * Real.exp (-((√m - 1) ^ 2 * Fintype.card ν) / (8 * Real.pi ^ 2)) := by
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ν)).eq_or_lt with hN | hN
  · rw [← hN]
    simpa using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨A, hA, hAg⟩ := exists_isStandardGaussianOperator_pi (κ := κ) (ν := ν)
  have key := hA.measureReal_exists_norm_eq_one_le_exp_finrank τ (η := √m - 1)
    (sub_nonneg.2 (Real.one_le_sqrt.2 hm))
    (by rwa [finrank_euclideanSpace, add_sub_cancel, Real.sq_sqrt (by linarith)])
  rw [finrank_euclideanSpace] at key
  refine (measureReal_mono ?_).trans key
  rintro g ⟨ρ, hρ, hk⟩
  have hsN : 0 < √(Fintype.card ν : ℝ) := Real.sqrt_pos.2 hN
  refine ⟨WithLp.toLp 2 fun i => (√(Fintype.card ν))⁻¹ * ρ i, ?_, fun k => ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, hρ, inv_pow,
      Real.sq_sqrt hN.le]
    exact inv_mul_cancel₀ hN.ne'
  · rw [hAg]
    refine (hk k).trans_eq ?_
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The sphere is missed above Gardner's capacity.** Let `τ` be a real threshold and let
`α E (τ + z)₊² ≥ 1`. If `card κ ≥ α N`, then the probability that some `ρ` with `|ρ|² = N` satisfies
`τ ≤ N^{-1/2} g k ⬝ᵥ ρ` for all `k` is at most
`4 exp (-(√(α E (τ + z)₊²) - 1)² N / (8 π²))`. -/
theorem measureReal_pi_exists_sum_sq_eq_le_exp_of_capacity (τ : ℝ) {α : ℝ}
    (hα : 1 ≤ α * ∫ z, max (τ + z) 0 ^ 2 ∂gaussianReal 0 1)
    (hκ : α * Fintype.card ν ≤ Fintype.card κ) :
    (gaussianVectors).real {g | ∃ ρ : ν → ℝ, ∑ i, ρ i ^ 2 = Fintype.card ν ∧
        ∀ k, τ ≤ (√(Fintype.card ν))⁻¹ * (g k ⬝ᵥ ρ)} ≤
      4 * Real.exp (-((√(α * ∫ z, max (τ + z) 0 ^ 2 ∂gaussianReal 0 1) - 1) ^ 2 *
        Fintype.card ν) / (8 * Real.pi ^ 2)) := by
  refine measureReal_pi_exists_sum_sq_eq_le_exp (fun _ => τ) hα ?_
  have h0 : 0 ≤ ∫ z, max (τ + z) 0 ^ 2 ∂gaussianReal 0 1 := integral_nonneg fun z => sq_nonneg _
  simpa [mul_right_comm] using mul_le_mul_of_nonneg_right hκ h0

end ProbabilityTheory
