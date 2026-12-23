/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
import TauCeti.Probability.Distributions.Chi.Gaussian

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# The exponential moment in the theorem for hard constraints on the sphere is needed

The theorem `SpinGlasses.exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp` gives the
exponential rate of the uniform measure of the solutions `u` of `⟪S_k e + G_k, u⟫ ≥ κ`, `k < M`,
with an overlap `⟪e, u⟫` in an interval `I`. Its error probability is `K exp (-N / K)`, and it
assumes that `exp (c S²)` is integrable for some `c > 0`.

This file shows that such an error probability needs an assumption of this kind. Let all overlaps in
`I` be at least `x₀ > 0`, and let `exp (c S₋²)` be integrable for no `c > 0`, where `S₋` is the
negative part. Then the probability that there is no solution at all is larger than `K exp (-N / K)`
for arbitrarily large `N`, for every `K`. The reason is the first row alone: if `S_1 ≤ -(3 / x₀) √N`
and `‖G_1‖ ≤ 2 √N`, then it excludes all overlaps in `I`.

## Main results

* `SpinGlasses.frequently_lt_measureReal_hardConstraint_overlap_eq_empty`: the probability that
  there is no solution.
* `SpinGlasses.not_exists_measureReal_not_exp_le_uniformSphereMeasure_le`: no lower bound for the
  measure of the solutions holds with an exponentially small error probability.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace SpinGlasses

section OneRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}

/-- A row `g = s e + g'` with a large negative `s` excludes all overlaps that are at least `x₀`. -/
private theorem inner_lt_of_inner_le {x₀ κ a : ℝ} (hx₀ : 0 < x₀) (ha : 0 ≤ a) (hκ : -a < κ)
    {g u : E} (h1 : ⟪e, g⟫ ≤ -(3 / x₀ * a)) (h2 : ‖g - ⟪e, g⟫ • e‖ ≤ 2 * a) (hu : ‖u‖ = 1)
    (hx : x₀ ≤ ⟪e, u⟫) : ⟪g, u⟫ < κ := by
  have h3 : ⟪g, u⟫ = ⟪g - ⟪e, g⟫ • e, u⟫ + ⟪e, g⟫ * ⟪e, u⟫ := by
    rw [inner_sub_left, real_inner_smul_left]
    ring
  have h4 : ⟪g - ⟪e, g⟫ • e, u⟫ ≤ 2 * a :=
    (real_inner_le_norm _ _).trans (by rwa [hu, mul_one])
  have h5 : ⟪e, g⟫ * ⟪e, u⟫ ≤ -(3 / x₀ * a) * x₀ :=
    (mul_le_mul_of_nonneg_right h1 (hx₀.le.trans hx)).trans
      (mul_le_mul_of_nonpos_left hx (neg_nonpos.2 (by positivity)))
  have h6 : -(3 / x₀ * a) * x₀ = -(3 * a) := by field_simp
  linarith only [h3, h4, h5, h6, hκ]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A standard Gaussian vector in dimension `N` has norm at most `2 √N` with probability at least
one half. -/
private theorem half_le_measureReal_norm_le {N : ℕ} (hE : Module.finrank ℝ E = N) (hN : 0 < N) :
    1 / 2 ≤ (stdGaussian E).real {g | ‖g‖ ≤ 2 * √N} := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsq : ∫ g, ‖g‖ ^ 2 ∂stdGaussian E = N := by rw [Probability.integral_norm_sq_stdGaussian, hE]
  have hint : Integrable (fun g : E => ‖g‖ ^ 2) (stdGaussian E) :=
    .of_integral_ne_zero (hsq ▸ hN'.ne')
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g : E => sq_nonneg ‖g‖) hint (4 * N)
  have h2 : (stdGaussian E).real {g : E | 4 * (N : ℝ) ≤ ‖g‖ ^ 2} ≤ 1 / 4 := by
    rw [hsq] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (by positivity : (0 : ℝ) < 4 * N)
    ring
  have h3 : {g : E | ‖g‖ ≤ 2 * √N}ᶜ ⊆ {g : E | 4 * (N : ℝ) ≤ ‖g‖ ^ 2} := fun g hg => by
    have h4 := pow_le_pow_left₀ (by positivity) (not_le.1 (show ¬‖g‖ ≤ 2 * √N from hg)).le 2
    rw [mul_pow, Real.sq_sqrt hN'.le] at h4
    exact (by norm_num : (2 : ℝ) ^ 2 = 4) ▸ h4
  have h5 := measureReal_mono (μ := stdGaussian E) h3
  rw [probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))] at h5
  linarith only [h2, h5]

/-- The rows with a large negative component along `e` and a bounded orthogonal part form a
measurable set. -/
private theorem measurableSet_row (e : E) (a b : ℝ) :
    MeasurableSet {g : E | ⟪e, g⟫ ≤ a ∧ ‖g - ⟪e, g⟫ • e‖ ≤ b} := by
  have h1 : MeasurableSet {g : E | ⟪e, g⟫ ≤ a} := measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {g : E | ‖g - ⟪e, g⟫ • e‖ ≤ b} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

/-- The probability that one row excludes all overlaps that are at least `x₀`. -/
private theorem half_mul_le_measureReal_row (he : ‖e‖ = 1) {N : ℕ}
    (hE : Module.finrank ℝ E = N + 1) (hN : 0 < N) {ρ : Measure ℝ}
    (x₀ : ℝ) :
    1 / 2 * ρ.real (Iic (-(3 / x₀ * √N))) ≤
      ((ρ.prod (stdGaussian (ℝ ∙ e)ᗮ)).map fun p => p.1 • e + (p.2 : E)).real
        {g | ⟪e, g⟫ ≤ -(3 / x₀ * √N) ∧ ‖g - ⟪e, g⟫ • e‖ ≤ 2 * √N} := by
  have hF : Module.finrank ℝ (ℝ ∙ e)ᗮ = N := by
    have : Fact (Module.finrank ℝ E = N + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.1 (he ▸ one_ne_zero))
  have hin (p : ℝ × (ℝ ∙ e)ᗮ) : ⟪e, p.1 • e + (p.2 : E)⟫ = p.1 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 p.2.property]
    ring
  have hset : (fun p : ℝ × (ℝ ∙ e)ᗮ => p.1 • e + (p.2 : E)) ⁻¹'
      {g | ⟪e, g⟫ ≤ -(3 / x₀ * √N) ∧ ‖g - ⟪e, g⟫ • e‖ ≤ 2 * √N} =
        Iic (-(3 / x₀ * √N)) ×ˢ {g | ‖g‖ ≤ 2 * √N} := by
    ext p
    simp [hin]
  rw [map_measureReal_apply (by fun_prop) (measurableSet_row e _ _), hset,
    measureReal_prod_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (half_le_measureReal_norm_le hF hN) measureReal_nonneg

end OneRow

/-- Without an exponential moment of `S₋²` the tail of `S` at `-a √N` is larger than every
exponential bound for arbitrarily large `N`. -/
private theorem frequently_exp_lt_measureReal_Iic {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ c > 0, ¬Integrable (fun s => Real.exp (c * max (-s) 0 ^ 2)) ρ) {a η : ℝ} (ha : 0 < a)
    (hη : 0 < η) :
    ∃ᶠ N : ℕ in atTop, Real.exp (-(η * (N + 1))) < ρ.real (Iic (-(a * √N))) := by
  have h1 : ∃ᶠ t : ℝ in atTop, 1 * Real.exp (-(η / a ^ 2 * t)) <
      ρ.real {s | t ≤ max (-s) 0 ^ 2} := by
    refine fun h => hρ (η / a ^ 2 / 2) (by positivity) ?_
    exact integrable_exp_mul_of_eventually_measureReal_le (by fun_prop) (by positivity)
      (half_lt_self (by positivity)) (h.mono fun t ht => not_lt.1 ht)
  have h2 : Tendsto (fun t : ℝ => ⌊t / a ^ 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  refine h2.frequently ((h1.and_eventually (eventually_gt_atTop 0)).mono fun t ht => ?_)
  obtain ⟨ht, ht0⟩ := ht
  have hle : (⌊t / a ^ 2⌋₊ : ℝ) ≤ t / a ^ 2 := Nat.floor_le (by positivity)
  have hlt : t / a ^ 2 < ⌊t / a ^ 2⌋₊ + 1 := Nat.lt_floor_add_one _
  refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans_lt
    (((one_mul _).symm.trans_lt ht).trans_le (measureReal_mono fun s hs => ?_))
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlt.le hη.le
  · have h3 : a * √⌊t / a ^ 2⌋₊ ≤ √t := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
      exact (le_div_iff₀ (by positivity)).1 hle
    have h4 : √t ≤ max (-s) 0 := Real.sqrt_le_iff.2 ⟨le_max_right _ _, hs⟩
    rcases le_max_iff.1 h4 with h5 | h5
    · exact le_neg.1 (h3.trans h5)
    · exact absurd h5 (not_le.2 (Real.sqrt_pos.2 ht0))

section Sphere

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {E : ℕ → Type*} [∀ N, NormedAddCommGroup (E N)]
  [∀ N, InnerProductSpace ℝ (E N)] [∀ N, FiniteDimensional ℝ (E N)] [∀ N, MeasurableSpace (E N)]
  [∀ N, BorelSpace (E N)] {e : ∀ N, E N} {M : ℕ → ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {Q : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (Q N)] {r : ∀ N, Ω N → E N}
  (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) (he : ∀ N, ‖e N‖ = 1)
  (hM : ∀ᶠ N in atTop, 0 < M N)
  (hρ : ∀ c > 0, ¬Integrable (fun s => Real.exp (c * max (-s) 0 ^ 2)) ρ)
  (hr : ∀ N, Measurable (r N))
  (hQ : ∀ N, (Q N).map (r N) =
    (ρ.prod (stdGaussian (ℝ ∙ e N)ᗮ)).map fun p => p.1 • e N + (p.2 : E N))
  {I : Set ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀) (hI : ∀ x ∈ I, x₀ ≤ x) (κ : ℝ)

include hE he hM hρ hr hQ hx₀ hI

/-- **Without an exponential moment there is no solution with a probability that is not
exponentially small.** The dimension of `E N` is `N + 1`, and the rows `r N (ω k)`, `k < M N`, are
computed from independent data with the law `Q N`. Every row has the law of `S e + G`, where `S` has
the law `ρ`, and `G` is an independent standard Gaussian vector in the orthogonal complement of `e`.
Let `exp (c S₋²)` be integrable for no `c > 0`, and let all numbers in `I` be at least `x₀ > 0`. If
there is at least one row for all large `N`, then for every `K > 0` and arbitrarily large `N` the
probability that no point `u` of the unit sphere satisfies all constraints `κ ≤ ⟪r N (ω k), u⟫` and
`⟪e, u⟫ ∈ I` is larger than `K exp (-N / K)`. -/
theorem frequently_lt_measureReal_hardConstraint_overlap_eq_empty {K : ℝ} (hK : 0 < K) :
    ∃ᶠ N : ℕ in atTop, K * Real.exp (-N / K) < (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      {u : sphere (0 : E N) 1 | (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} = ∅} := by
  have hη : (0 : ℝ) < 1 / (2 * K) := by positivity
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * K * Real.exp (1 / (2 * K)) ≤ Real.exp (1 / (2 * K) * N) :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hη)).eventually_ge_atTop _
  have hκ : ∀ᶠ N : ℕ in atTop, -√(N : ℝ) < κ :=
    (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_lt_atBot κ
  refine ((frequently_exp_lt_measureReal_Iic hρ (a := 3 / x₀) (by positivity) hη).and_eventually
    (hlarge.and (hκ.and (hM.and (eventually_gt_atTop 0))))).mono ?_
  rintro N ⟨hN, h1, h2, h3, h4⟩
  have h5 : K * Real.exp (-N / K) ≤ 1 / 2 * Real.exp (-(1 / (2 * K) * (N + 1))) := by
    have h6 : Real.exp (-(1 / (2 * K) * (N + 1))) =
        Real.exp (1 / (2 * K) * N) * (Real.exp (-N / K) / Real.exp (1 / (2 * K))) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [h6]
    calc K * Real.exp (-N / K) = 1 / 2 * (2 * K * Real.exp (1 / (2 * K)) *
          (Real.exp (-N / K) / Real.exp (1 / (2 * K)))) := by field_simp
      _ ≤ _ := by gcongr
  refine h5.trans_lt ((mul_lt_mul_of_pos_left hN one_half_pos).trans_le
    ((half_mul_le_measureReal_row (he N) (hE N) h4 x₀).trans ?_))
  have hB := measurableSet_row (e N) (-(3 / x₀ * √N)) (2 * √N)
  rw [← hQ N, map_measureReal_apply (hr N) hB,
    ← (measurePreserving_eval (fun _ : Fin (M N) => Q N) ⟨0, h3⟩).measureReal_preimage
      (hr N hB).nullMeasurableSet]
  refine measureReal_mono fun ω hω => eq_empty_of_forall_notMem fun u hu => ?_
  exact (hu.1 ⟨0, h3⟩).not_gt (inner_lt_of_inner_le hx₀ (Real.sqrt_nonneg _) h2 hω.1 hω.2
    (norm_eq_of_mem_sphere u) (hI _ hu.2))

/-- **The exponential moment is needed.** In the setting of
`frequently_lt_measureReal_hardConstraint_overlap_eq_empty`, no lower bound `exp (N L)` for the
uniform measure of the solutions holds outside events of probability `K exp (-N / K)`. So the
conclusion of `exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp` fails for `ρ`. -/
theorem not_exists_measureReal_not_exp_le_uniformSphereMeasure_le (L : ℝ) :
    ¬∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬Real.exp (N * L) ≤ (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
        (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I}} ≤ K * Real.exp (-N / K) := by
  rintro ⟨K, hK, h⟩
  refine frequently_lt_measureReal_hardConstraint_overlap_eq_empty hE he hM hρ hr hQ hx₀ hI κ hK
    (h.mono fun N hN => not_lt.2 ((measureReal_mono fun ω hω => ?_).trans hN))
  rw [mem_ofPred_eq, show {u : sphere (0 : E N) 1 | (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧
    ⟪e N, (u : E N)⟫ ∈ I} = ∅ from hω, measureReal_empty]
  exact not_le.2 (Real.exp_pos _)

end Sphere

end SpinGlasses
