/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.LogSumExpLowerBound
import LeanMachineLearning.ForMathlib.Probability.IndependentSampleMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The mass of a random half-space

Let `G` be a probability measure and let `u` be a centered Gaussian process on the space of `G`. If
two independent points of `G` typically have a covariance which is smaller than the typical
variance, then `G {t | τ ≤ u t}` is unlikely to be small.

## Main declarations

* `ProbabilityTheory.IsGaussianProcess.measureReal_measureReal_le_le_rpow`: the general statement,
  with explicit constants.
* `ProbabilityTheory.measureReal_stdGaussian_measureReal_le_le_rpow`: the case of the linear forms
  `σ ↦ ⟪σ, g⟫ / √N` on a Euclidean space, where `g` is a standard Gaussian vector.
* `ProbabilityTheory.measureReal_stdGaussian_measureReal_le_le_const_mul_rpow`: the same with one
  constant `K = 4 exp (768 d⁴)`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.2, Proposition 8.2.6.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- There is a number of samples `n` with `16 log (1/ε) ≤ 3 log n` and `n² η ≤ 1 / 2`, if
`8 η ≤ ε¹²`. -/
theorem exists_nat_log_le_and_sq_mul_le {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η)
    (hη : 8 * η ≤ ε ^ 12) :
    ∃ n : ℕ, 0 < n ∧ 16 * Real.log ε⁻¹ ≤ 3 * Real.log n ∧ (n : ℝ) ^ 2 * η ≤ 1 / 2 := by
  have hx : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hx6 : 1 ≤ ε⁻¹ ^ 6 := one_le_pow₀ hx
  have hle : ε⁻¹ ^ 6 ≤ (⌈ε⁻¹ ^ 6⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨⌈ε⁻¹ ^ 6⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_nonneg hx]
  · have h1 : (⌈ε⁻¹ ^ 6⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 6 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ε⁻¹ ^ 6)]
    calc (⌈ε⁻¹ ^ 6⌉₊ : ℝ) ^ 2 * η ≤ (2 * ε⁻¹ ^ 6) ^ 2 * (ε ^ 12 / 8) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) (by linarith) hη0
            (by positivity)
      _ = 1 / 2 := by field_simp; norm_num

/-- The covariance of a jointly measurable process is a measurable function of the two points. -/
theorem measurable_integral_mul_process {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {u : T → Ω → ℝ}
    (hum : Measurable fun z : T × Ω => u z.1 z.2) :
    Measurable fun q : T × T => ∫ ω, u q.1 ω * u q.2 ω ∂P := by
  refine (StronglyMeasurable.integral_prod_right (f := fun (q : T × T) ω => u q.1 ω * u q.2 ω)
    (Measurable.stronglyMeasurable ?_)).measurable
  exact (hum.comp (by fun_prop : Measurable fun z : (T × T) × Ω => (z.1.1, z.2))).mul
    (hum.comp (by fun_prop : Measurable fun z : (T × T) × Ω => (z.1.2, z.2)))

/-- **Talagrand's Proposition 8.2.6 for a Gaussian process, with explicit constants.** Let `G` be a
probability measure on `T` and `u` a jointly measurable centered Gaussian process on `T`. Suppose
that the variance of `u t` is in `[b, d]` with `G`-probability at least `1 - η`, and that the
covariance of `u t` and `u t'` is at most `c` with `G ⊗ G`-probability at least `1 - η`, where
`0 ≤ c < b`. If `36 d ≤ (b - c) log (1/ε)`, `768 d τ² ≤ (b - c)² log (1/ε)` and `8 η ≤ ε¹²`, then
`G {t | τ ≤ u t} ≤ ε / 4` with probability at most `8 ε ^ ((b - c)² / (768 d²))`. -/
theorem IsGaussianProcess.measureReal_measureReal_le_le_rpow {T Ω : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] {G : Measure T} [IsProbabilityMeasure G] {P : Measure Ω}
    {u : T → Ω → ℝ} (hu : IsGaussianProcess u P) (hum : Measurable fun z : T × Ω => u z.1 z.2)
    (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0) {b c d ε τ η : ℝ} (hc0 : 0 ≤ c) (hcb : c < b) (hbd : b ≤ d)
    (hb : 1 - η ≤ G.real {t | b ≤ ∫ ω, u t ω ^ 2 ∂P ∧ ∫ ω, u t ω ^ 2 ∂P ≤ d})
    (hc : 1 - η ≤ (G.prod G).real {q | ∫ ω, u q.1 ω * u q.2 ω ∂P ≤ c}) (hε : 0 < ε)
    (hε1 : 36 * d ≤ (b - c) * Real.log ε⁻¹)
    (hτ : 768 * d * τ ^ 2 ≤ (b - c) ^ 2 * Real.log ε⁻¹) (hη : 8 * η ≤ ε ^ 12) :
    P.real {ω | G.real {t | τ ≤ u t ω} ≤ ε / 4} ≤ 8 * ε ^ ((b - c) ^ 2 / (768 * d ^ 2)) := by
  have := hu.isProbabilityMeasure
  have hl : 0 < Real.log ε⁻¹ :=
    pos_of_mul_pos_right (by linarith) (by linarith : (0 : ℝ) ≤ b - c)
  have hε2 : ε ≤ 1 := by
    rw [Real.log_inv] at hl
    exact ((Real.log_neg_iff hε).1 (by linarith)).le
  obtain ⟨n, hn, hn1, hn2⟩ := exists_nat_log_le_and_sq_mul_le hε hε2
    (by linarith [hb.trans measureReal_le_one]) hη
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvar : Measurable fun t => ∫ ω, u t ω ^ 2 ∂P :=
    ((hum.pow_const 2).stronglyMeasurable.integral_prod_right (ν := P)).measurable
  have hcov := measurable_integral_mul_process (P := P) hum
  have hB : MeasurableSet {t | b ≤ ∫ ω, u t ω ^ 2 ∂P ∧ ∫ ω, u t ω ^ 2 ∂P ≤ d} :=
    (measurableSet_le measurable_const hvar).inter (measurableSet_le hvar measurable_const)
  have hD : MeasurableSet {q : T × T | ∫ ω, u q.1 ω * u q.2 ω ∂P ≤ c} :=
    measurableSet_le hcov measurable_const
  have hQ := one_sub_le_measureReal_pi_forall_and_pairwise (ι := Fin n) hB hD hb hc
  rw [Fintype.card_fin] at hQ
  have hQm : MeasurableSet {t : Fin n → T |
      (∀ a, t a ∈ {t | b ≤ ∫ ω, u t ω ^ 2 ∂P ∧ ∫ ω, u t ω ^ 2 ∂P ≤ d}) ∧
      ∀ a a', a ≠ a' → (t a, t a') ∈ {q : T × T | ∫ ω, u q.1 ω * u q.2 ω ∂P ≤ c}} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun a => measurable_pi_apply a hB).inter (.iInter fun a =>
      .iInter fun a' => .iInter fun _ =>
        ((measurable_pi_apply a).prodMk (measurable_pi_apply a')) hD)
  refine (measureReal_measureReal_le_le_of_sample (ι := Fin n) (A := {z | τ ≤ u z.1 z.2})
    (measurableSet_le measurable_const hum) hQm (by linarith) hε fun t ht => ?_).trans_eq
      (by ring : 4 * (2 * ε ^ ((b - c) ^ 2 / (768 * d ^ 2))) = _)
  let L : (↥(Finset.univ : Finset (Fin n)) → ℝ) →L[ℝ] Fin n → ℝ :=
    .pi fun a => .proj ⟨a, Finset.mem_univ a⟩
  have hfin : HasGaussianLaw (fun ω a => u (t a) ω) P :=
    ((hu.comp_right t).hasGaussianLaw Finset.univ).map L
  exact measureReal_card_filter_le_le_rpow hfin (fun a => hu0 _) hc0 hcb (fun a => (ht.1 a).1)
    (fun a => (ht.1 a).2) ht.2 hε hε1 (by simpa using hn1) hτ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The linear forms `σ ↦ r ⟪σ, g⟫`, where `g` is a standard Gaussian vector, are a Gaussian
process. -/
theorem isGaussianProcess_mul_inner_stdGaussian (r : ℝ) :
    IsGaussianProcess (fun σ g : E => r * inner ℝ σ g) (stdGaussian E) where
  hasGaussianLaw I := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map
    (ContinuousLinearMap.pi fun σ : I => r • innerSL ℝ (σ : E))

/-- **Talagrand's Proposition 8.2.6 with explicit constants.** Let `G` be a probability measure on a
Euclidean space and `N > 0`. Suppose that `b N ≤ ‖σ‖² ≤ d N` with `G`-probability at least `1 - η`
and `⟪σ, σ'⟫ ≤ c N` with `G ⊗ G`-probability at least `1 - η`, where `0 ≤ c < b`. If
`36 d ≤ (b - c) log (1/ε)`, `768 d τ² ≤ (b - c)² log (1/ε)` and `8 η ≤ ε¹²`, then for a standard
Gaussian vector `g`, `G {σ | τ ≤ ⟪σ, g⟫ / √N} ≤ ε / 4` with probability at most
`8 ε ^ ((b - c)² / (768 d²))`. -/
theorem measureReal_stdGaussian_measureReal_le_le_rpow {G : Measure E} [IsProbabilityMeasure G]
    {N b c d ε τ η : ℝ} (hN : 0 < N) (hc0 : 0 ≤ c) (hcb : c < b) (hbd : b ≤ d)
    (hb : 1 - η ≤ G.real {σ | b * N ≤ ‖σ‖ ^ 2 ∧ ‖σ‖ ^ 2 ≤ d * N})
    (hc : 1 - η ≤ (G.prod G).real {q | inner ℝ q.1 q.2 ≤ c * N}) (hε : 0 < ε)
    (hε1 : 36 * d ≤ (b - c) * Real.log ε⁻¹)
    (hτ : 768 * d * τ ^ 2 ≤ (b - c) ^ 2 * Real.log ε⁻¹) (hη : 8 * η ≤ ε ^ 12) :
    (stdGaussian E).real {g | G.real {σ | τ ≤ (√N)⁻¹ * inner ℝ σ g} ≤ ε / 4} ≤
      8 * ε ^ ((b - c) ^ 2 / (768 * d ^ 2)) := by
  have hcov (σ σ' : E) : ∫ g, (√N)⁻¹ * inner ℝ σ g * ((√N)⁻¹ * inner ℝ σ' g) ∂stdGaussian E =
      inner ℝ σ σ' / N := by
    have h1 (g : E) : (√N)⁻¹ * inner ℝ σ g * ((√N)⁻¹ * inner ℝ σ' g) =
        N⁻¹ * (inner ℝ σ g * inner ℝ σ' g) := by
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hN.le]
    simp only [h1, integral_const_mul, integral_inner_mul_inner_stdGaussian]
    ring
  have hvar (σ : E) : ∫ g, ((√N)⁻¹ * inner ℝ σ g) ^ 2 ∂stdGaussian E = ‖σ‖ ^ 2 / N := by
    simp only [pow_two ((√N)⁻¹ * _), hcov, real_inner_self_eq_norm_sq]
  refine (isGaussianProcess_mul_inner_stdGaussian (√N)⁻¹).measureReal_measureReal_le_le_rpow
    (G := G) (by fun_prop)
    (fun σ => (integral_const_mul _ _).trans
      (mul_eq_zero_of_right _ (integral_strongDual_stdGaussian (innerSL ℝ σ))))
    hc0 hcb hbd ?_ ?_ hε hε1 hτ hη
  · simpa only [hvar, le_div_iff₀ hN, div_le_iff₀ hN] using hb
  · simpa only [hcov, div_le_iff₀ hN] using hc

/-- The hypotheses `K exp (-N / K) ≤ ε ≤ exp (-K τ²) / K` with `K = 4 exp (768 d⁴)` imply the
hypotheses of `measureReal_stdGaussian_measureReal_le_le_rpow` for `4 ε`. Here `x = b - c`. -/
theorem bounds_of_mul_exp_le_of_le_exp_div {N x d ε τ K : ℝ} (hK : K = 4 * Real.exp (768 * d ^ 4))
    (hd1 : 1 ≤ d) (hd : 1 ≤ d * x) (hN : 0 ≤ N) (hε1 : K * Real.exp (-(N / K)) ≤ ε)
    (hε2 : ε ≤ Real.exp (-(K * τ ^ 2)) / K) :
    36 * d ≤ x * Real.log (4 * ε)⁻¹ ∧ 768 * d * τ ^ 2 ≤ x ^ 2 * Real.log (4 * ε)⁻¹ ∧
      8 * Real.exp (-(N / d)) ≤ (4 * ε) ^ 12 := by
  have hd4 : d ≤ d ^ 4 := le_self_pow₀ hd1 (by norm_num)
  have hK1 : 4 * (768 * d ^ 4 + 1) ≤ K := by
    rw [hK]; exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)
  have hK0 : 0 < K := by linarith
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  have hlog : 768 * d ^ 4 + K * τ ^ 2 ≤ Real.log (4 * ε)⁻¹ := by
    have h1 : 4 * ε ≤ Real.exp (-(768 * d ^ 4 + K * τ ^ 2)) := by
      refine (mul_le_mul_of_nonneg_left hε2 (by norm_num)).trans_eq ?_
      rw [neg_add, Real.exp_add, Real.exp_neg (768 * d ^ 4), hK]
      field_simp
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp] at h2
    rw [Real.log_inv]
    linarith
  have hKτ : 0 ≤ K * τ ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log (4 * ε)⁻¹ := by linarith [pow_pos (by linarith : 0 < d) 4]
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_left (a := d) ?_ (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hd hl0
    have h2 : d ^ 2 ≤ d ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    linarith [sq_nonneg d]
  · refine le_of_mul_le_mul_left (a := d ^ 2) ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ hd : 1 ≤ (d * x) ^ 2) hl0
    have h2 : d ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right
      (by linarith : 768 * d ^ 3 ≤ K) (sq_nonneg τ)
    linarith [pow_pos (by linarith : 0 < d) 4]
  · have h1 : (4 * (K * Real.exp (-(N / K)))) ^ 12 ≤ (4 * ε) ^ 12 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 12
    refine le_trans ?_ h1
    rw [← mul_assoc, mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    · exact (by linarith : 8 ≤ 4 * K).trans (le_self_pow₀ (by linarith) (by norm_num))
    · have h2 : N / K ≤ N / (12 * d) :=
        div_le_div_of_nonneg_left hN (by linarith) (by linarith)
      have h3 : N / (12 * d) = N / d / 12 := by rw [div_div, mul_comm]
      push_cast
      linarith

/-- **Talagrand's Proposition 8.2.6.** Let `G` be a probability measure on a Euclidean space and
`N > 0`. Suppose that `b N ≤ ‖σ‖² ≤ d N` with `G`-probability at least `1 - exp (-N / d)` and
`⟪σ, σ'⟫ ≤ c N` with `G ⊗ G`-probability at least `1 - exp (-N / d)`, where `0 ≤ c < b ≤ d` and
`1 ≤ d (b - c)`. Then `K = 4 exp (768 d⁴)` has the following property: if
`K exp (-N / K) ≤ ε ≤ exp (-K τ²) / K`, then for a standard Gaussian vector `g` the measure
`G {σ | τ ≤ ⟪σ, g⟫ / √N}` is at most `ε` with probability at most `K ε ^ (1 / K)`. -/
theorem measureReal_stdGaussian_measureReal_le_le_const_mul_rpow {G : Measure E}
    [IsProbabilityMeasure G] {N b c d ε τ K : ℝ} (hK : K = 4 * Real.exp (768 * d ^ 4)) (hN : 0 < N)
    (hc0 : 0 ≤ c) (hcb : c < b) (hbd : b ≤ d) (hd : 1 ≤ d * (b - c))
    (hb : 1 - Real.exp (-(N / d)) ≤ G.real {σ | b * N ≤ ‖σ‖ ^ 2 ∧ ‖σ‖ ^ 2 ≤ d * N})
    (hc : 1 - Real.exp (-(N / d)) ≤ (G.prod G).real {q | inner ℝ q.1 q.2 ≤ c * N})
    (hε1 : K * Real.exp (-(N / K)) ≤ ε) (hε2 : ε ≤ Real.exp (-(K * τ ^ 2)) / K) :
    (stdGaussian E).real {g | G.real {σ | τ ≤ (√N)⁻¹ * inner ℝ σ g} ≤ ε} ≤ K * ε ^ (1 / K) := by
  have hd1 : 1 ≤ d := by nlinarith
  have hbc : 0 < b - c := sub_pos.2 hcb
  have hK1 : 4 * (768 * d ^ 4 + 1) ≤ K := by
    rw [hK]; exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)
  have hd4 : 1 ≤ d ^ 4 := one_le_pow₀ hd1
  have hK0 : 0 < K := by linarith
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  obtain ⟨h1, h2, h3⟩ := bounds_of_mul_exp_le_of_le_exp_div hK hd1 hd hN.le hε1 hε2
  have key := measureReal_stdGaussian_measureReal_le_le_rpow hN hc0 hcb hbd hb hc
    (by positivity : 0 < 4 * ε) h1 h2 h3
  rw [mul_div_cancel_left₀ ε (by norm_num : (4 : ℝ) ≠ 0)] at key
  have h4ε : 4 * ε ≤ 1 := by
    have h4 : Real.exp (-(K * τ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h5 := (le_div_iff₀ hK0).1 hε2
    nlinarith
  have hexp : 1 / K ≤ (b - c) ^ 2 / (768 * d ^ 2) := by
    rw [div_le_div_iff₀ hK0 (by positivity)]
    have h4 : 1 ≤ (d * (b - c)) ^ 2 := one_le_pow₀ hd
    have h5 := mul_le_mul_of_nonneg_left (by linarith : 768 * d ^ 4 ≤ K) (sq_nonneg (b - c))
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 768 * d ^ 2)
    linarith
  refine key.trans ?_
  have h7 := Real.rpow_le_rpow_of_exponent_ge (by positivity) h4ε hexp
  rw [Real.mul_rpow (z := 1 / K) (by norm_num) hε.le] at h7
  have h8 : (4 : ℝ) ^ (1 / K) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((div_le_one hK0).2 (by linarith))).trans_eq (Real.rpow_one 4)
  have h9 : 0 < ε ^ (1 / K) := Real.rpow_pos_of_pos hε _
  linarith [mul_le_mul_of_nonneg_right h8 h9.le,
    mul_le_mul_of_nonneg_right (by linarith : 32 ≤ K) h9.le]

end ProbabilityTheory
