/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import LeanMachineLearning.ForMathlib.Probability.CDFSeparation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConvexSmoothing
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionStrictConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondMomentGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The value of the recursion is strictly convex in the law of a monotone path

Let `V(q)` be the value of the recursion with the terminal function `f` at a monotone path
`q : (0, 1) → [0, T]`. It is a function of the law of `q`. This file proves that `V` is strictly
convex in this law, if `f` has bounded first and second derivatives and `f''` is bounded below by a
positive number on every bounded interval. If `f''` is continuous, this means `f'' > 0`. There is no
condition on the decay of `f''` at infinity.

If all paths stay below a number `v < T`, then the last part of the recursion replaces `f` by the
smoothing `x ↦ log 𝔼 exp f(x + √(T - v) G)`. If `f` is convex and Lipschitz, and not affine, this
smoothing satisfies the conditions above. So on such paths `V` is strictly convex without any
condition on the derivatives of `f`.

The recursion with `N` levels of the variance `T / N`, whose weights are the values of the
distribution function of the law, converges to `V(q)`. For finitely many levels the convexity has a
gain that does not depend on `N` (`SpinGlasses.parisiRecursion_combination_add_mul_abs_sub_le`). The
gain is positive because two different distribution functions differ by a positive number on an
interval (`ProbabilityTheory.exists_forall_mem_Ico_le_cdf_sub`).

## Main results

* `SpinGlasses.monotonePathRecursion_lt_of_map_eq`: the strict convexity.
* `SpinGlasses.monotonePathRecursion_lt_of_map_eq_of_convexOn`: the strict convexity on the paths
  that stay below the total variance, for every convex Lipschitz function that is not affine.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ T a b : ℝ}

/-- For a small step `u` the grid of the points `p u` has five points in `[t, t + s)` with distances
of at least `s / 10`. -/
private theorem exists_five_grid_points {t s u : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hu : 0 < u)
    (hus : u ≤ s / 10) : ∃ i₀ i₁ i₂ i₃ i₄ : ℕ, i₀ ≤ i₁ ∧ i₁ ≤ i₂ ∧ i₂ ≤ i₃ ∧ i₃ ≤ i₄ ∧
      i₄ * u < t + s ∧ t ≤ i₀ * u ∧ s / 10 ≤ i₁ * u - i₀ * u ∧ s / 10 ≤ i₂ * u - i₁ * u ∧
        s / 10 ≤ i₃ * u - i₂ * u ∧ s / 10 ≤ i₄ * u - i₃ * u := by
  have h (j : ℕ) : t + j * (s / 5) ≤ ⌈(t + j * (s / 5)) / u⌉₊ * u ∧
      ⌈(t + j * (s / 5)) / u⌉₊ * u < t + j * (s / 5) + s / 10 := by
    refine ⟨(div_le_iff₀ hu).1 (Nat.le_ceil _), ?_⟩
    have h1 := Nat.ceil_lt_add_one (a := (t + j * (s / 5)) / u) (by positivity)
    have h2 := mul_lt_mul_of_pos_right h1 hu
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h2
    linarith
  have hmono (j : ℕ) : ⌈(t + j * (s / 5)) / u⌉₊ ≤ ⌈(t + (j + 1 : ℕ) * (s / 5)) / u⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by push_cast; linarith) hu.le)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  refine ⟨_, _, _, _, _, hmono 0, hmono 1, hmono 2, hmono 3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    push_cast at h0 h1 h2 h3 h4 ⊢ <;> linarith

/-- The sum of the error terms of the `N` levels has the order `1 / N`, if the weights are at least
`e`. -/
private theorem sum_error_le (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hT : 0 ≤ T) (A : ℝ)
    {N : ℕ} (hN : N ≠ 0) {e : ℝ} (he : 0 < e) {ζ ζ' : ℕ → ℝ} (hζ : ∀ p < N, e ≤ ζ p)
    (hζ' : ∀ p < N, e ≤ ζ' p) : ∑ p ∈ Finset.range N, (a / (2 * ζ p) + b / (2 * ζ' p)) *
      (√(T / N) ^ 4 * A ^ 2) ≤ T ^ 2 * A ^ 2 / (2 * e) / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine (Finset.sum_le_card_nsmul _ _ (1 / (2 * e) * ((T / N) ^ 2 * A ^ 2))
    fun p hp => ?_).trans_eq ?_
  · rw [show √(T / N) ^ 4 = (√(T / N) ^ 2) ^ 2 by ring, Real.sq_sqrt (div_nonneg hT hN0.le)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hab, add_div]
    have h1 := hζ p (Finset.mem_range.1 hp)
    have h2 := hζ' p (Finset.mem_range.1 hp)
    gcongr
  · rw [Finset.card_range, nsmul_eq_mul]
    field_simp

/-- The total variance of `N` levels of the variance `T / N`. -/
private theorem sum_range_sqrt_div_sq (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) :
    ∑ _ ∈ Finset.range N, √(T / N) ^ 2 = T := by
  simp only [Real.sq_sqrt (div_nonneg hT N.cast_nonneg), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN : (N : ℝ) ≠ 0)]

/-- For `N` levels of the same variance one of the numbers `J i` of
`SpinGlasses.exists_mul_le_abs_weighted_second_moments` is not small, and the bound does not depend
on `N`. The terminal function satisfies `max (0, A - B cosh x) ≤ f''(x)`, and the weights satisfy
`ζ - ζ' ≥ d` at the levels in the interval `[t, t + s)`. -/
private theorem exists_le_abs_weighted_second_moments_of_sqrt_div (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {A B : ℝ} (hB : 0 ≤ B)
    (hAB : B * Real.exp ((1 ^ 2 / 2 + |1| * D) * T) < A)
    (h : ∀ x, max 0 (A - B * Real.cosh x) ≤ deriv (deriv f) x) {t s d : ℝ} (ht : 0 ≤ t)
    (hs : 0 < s) (hd : 0 ≤ d) (hT : t + s ≤ T) {N : ℕ} (hN : N ≠ 0) (hNs : T / N ≤ s / 10)
    {ζ ζ' ξ : ℕ → ℝ} (hξ : ∀ p < N, ξ p ∈ Icc (0 : ℝ) 1)
    (hdiff : ∀ p : ℕ, (p : ℝ) * (T / N) ∈ Ico t (t + s) → d ≤ ζ p - ζ' p) :
    ∃ i ≤ N, d * (A - B * Real.exp ((1 ^ 2 / 2 + |1| * D) * T)) ^ 2 * (s / 10) ^ 2 / 2 ≤
      |(∑ p ∈ Finset.Ico i N, (ζ p - ζ' p) * √(T / N) ^ 2) *
          parisiDerivSecondMoment f N ξ (fun _ => √(T / N)) i 0 +
        ∑ p ∈ Finset.range i, (ζ p - ζ' p) * √(T / N) ^ 2 *
          parisiDerivSecondMoment f N ξ (fun _ => √(T / N)) p 0| := by
  have hT0 : 0 < T := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hu : 0 < T / N := div_pos hT0 hN0
  have hsumI (m n : ℕ) (hmn : m ≤ n) : ∑ _ ∈ Finset.Ico m n, √(T / N) ^ 2 =
      n * (T / N) - m * (T / N) := by
    simp only [Real.sq_sqrt hu.le, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn,
      sub_mul]
  obtain ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, h4, h0, g1, g2, g3, g4⟩ :=
    exists_five_grid_points ht hs hu hNs
  have h4N : i₄ ≤ N := by
    have h5 : (i₄ : ℝ) * (T / N) ≤ N * (T / N) := by
      rw [mul_div_cancel₀ _ hN0.ne']
      linarith
    exact_mod_cast le_of_mul_le_mul_right h5 hu
  refine exists_mul_le_abs_weighted_second_moments (v := fun _ => √(T / N) ^ 2) hd (sq_nonneg _)
    (by positivity) (fun _ => sq_nonneg _) (fun p hp => ?_) h01 h12 h23 h34 h4N (fun p hp =>
      mul_le_mul_of_nonneg_right (hdiff p
        ⟨h0.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Ico.1 hp).1) hu.le),
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Ico.1 hp).2.le) hu.le).trans_lt
            h4⟩) (sq_nonneg _)) (by rwa [hsumI _ _ h01]) (by rwa [hsumI _ _ h12])
              (by rwa [hsumI _ _ h23]) (by rwa [hsumI _ _ h34])
  have h1 := mul_sq_le_parisiDerivSecondMoment_succ_sub (k := 1) hf hD hf' hD₂ hB
    (by simpa only [one_mul] using h) (fun _ => √(T / N)) hp hξ 0
  simp only [sum_range_sqrt_div_sq hT0.le hN, mul_zero, Real.cosh_zero, mul_one,
    max_eq_right (sub_pos.2 hAB).le] at h1
  rwa [mul_comm]

/-- The gain in the convexity for `N` levels of the same variance does not depend on `N`. The
weights are at least `e > 0`, and `ζ - ζ' ≥ d` at the levels in the interval `[t, t + s)`. -/
private theorem exists_pos_forall_parisiRecursion_add_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {t s d : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hd : 0 < d) (hT : t + s ≤ T) :
    ∃ G > 0, ∀ (N : ℕ), N ≠ 0 → T / N ≤ s / 10 → ∀ (e : ℝ), 0 < e → ∀ ζ ζ' : ℕ → ℝ,
      (∀ p < N, ζ p ∈ Icc e 1) → (∀ p < N, ζ' p ∈ Icc e 1) →
      (∀ p : ℕ, (p : ℝ) * (T / N) ∈ Ico t (t + s) → d ≤ ζ p - ζ' p) →
      parisiRecursion f N (fun p => a * ζ p + b * ζ' p) (fun _ => √(T / N)) 0 + G -
          T ^ 2 * (D₂ + D ^ 2) ^ 2 / (2 * e) / N ≤
        a * parisiRecursion f N ζ (fun _ => √(T / N)) 0 +
          b * parisiRecursion f N ζ' (fun _ => √(T / N)) 0 := by
  have hT0 : 0 < T := by linarith
  have hc : ConvexOn ℝ univ f := convexOn_univ_of_deriv2_nonneg hf hf' fun x => by
    obtain ⟨κ, hκ, hx⟩ := h |x|
    exact hκ.le.trans (hx x le_rfl)
  -- the growth of the second moments, with a constant that does not depend on `N`
  obtain ⟨A, B, hB, hAB, hgrowth⟩ := exists_max_sub_mul_cosh_le h
    (Real.exp ((1 ^ 2 / 2 + |1| * D) * T))
  have hη : 0 < (A - B * Real.exp ((1 ^ 2 / 2 + |1| * D) * T)) ^ 2 := pow_pos (sub_pos.2 hAB) 2
  obtain ⟨J, hJ0⟩ : ∃ J, d * (A - B * Real.exp ((1 ^ 2 / 2 + |1| * D) * T)) ^ 2 * (s / 10) ^ 2 / 2 =
    J := ⟨_, rfl⟩
  have hJpos : 0 < J := by rw [← hJ0]; positivity
  -- the change of the slope, whose loss is at most half of the gain
  obtain ⟨ε, hε, hslope⟩ := exists_pos_forall_affine_sub_le hf hf' h D (D * T)
    (show 0 < a * b * J / Real.exp ((1 ^ 2 / 2 + |1| * D) * T) by positivity)
  refine ⟨a * b * J * ε, by positivity, fun N hN hNs e he ζ ζ' hζ hζ' hdiff => ?_⟩
  have hsum := sum_range_sqrt_div_sq hT0.le hN
  have hpos' {ξ : ℕ → ℝ} (hξ : ∀ p < N, ξ p ∈ Icc e 1) (p : ℕ) (hp : p < N) : ξ p ∈ Ioc 0 1 :=
    ⟨he.trans_le (hξ p hp).1, (hξ p hp).2⟩
  obtain ⟨i, hi, hJ⟩ := exists_le_abs_weighted_second_moments_of_sqrt_div hf hD hf' hD₂ hB hAB
    hgrowth ht hs hd.le hT hN hNs (ξ := fun p => a * ζ p + b * ζ' p) (fun q hq =>
      (convex_Icc (0 : ℝ) 1) (Ioc_subset_Icc_self (hpos' hζ q hq))
        (Ioc_subset_Icc_self (hpos' hζ' q hq)) ha.le hb.le hab) hdiff
  have hgain := parisiRecursion_combination_add_mul_abs_sub_le (k := 1) (ε := ε)
    (Q := a * b * J / Real.exp ((1 ^ 2 / 2 + |1| * D) * T) * ε) hf hD hf' hD₂
    (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) (by positivity)
    (by simpa only [one_mul, abs_of_pos hε] using hslope) ha.le hb.le hab hi
    (fun _ => √(T / N)) (hpos' hζ) (hpos' hζ') 0 (by rw [hsum])
  simp only [hsum, mul_zero, Real.cosh_zero, mul_one] at hgain
  rw [mul_right_comm _ ε (Real.exp _), div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hgain
  have := mul_le_mul_of_nonneg_left (hJ0 ▸ hJ) (by positivity : 0 ≤ a * b * ε)
  linarith [sum_error_le ha hb hab hT0.le (D₂ + D ^ 2) hN he (fun p hp => (hζ p hp).1)
    fun p hp => (hζ' p hp).1]

open scoped PathLaw

/-- A value of the distribution function of a path, moved away from `0` by `e`. -/
private theorem IsMonotonePath.mix_mem_Icc {p : ℝ → ℝ} (hp : IsMonotonePath T p) {e : ℝ}
    (he1 : e ≤ 1) (x : ℝ) : (1 - e) * 𝓛[p].real (Iic x) + e ∈ Icc e 1 := by
  have := hp.isProbabilityMeasure_map
  have h2 : 0 ≤ 1 - e := by linarith
  exact ⟨le_add_of_nonneg_left (mul_nonneg h2 measureReal_nonneg),
    by linarith [mul_le_of_le_one_right h2 (measureReal_le_one (μ := 𝓛[p]) (s := Iic x))]⟩

/-- If the weights move away from `0` by `e`, the value of the recursion changes by `O(e)`. -/
private theorem IsMonotonePath.abs_parisiRecursion_mix_sub_le {p : ℝ → ℝ} (hp : IsMonotonePath T p)
    {K : ℝ≥0} (hf : LipschitzWith K f) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (N : ℕ) :
    |parisiRecursion f N (fun j => (1 - e) * 𝓛[p].real (Iic (j * (T / N))) + e)
        (fun _ => √(T / N)) 0 -
      parisiRecursion f N (fun j => 𝓛[p].real (Iic (j * (T / N)))) (fun _ => √(T / N)) 0| ≤
    K ^ 2 * T * e / 2 := by
  have := hp.isProbabilityMeasure_map
  have hT0 := hp.nonneg_total
  refine (abs_parisiRecursion_sub_weight_le hf _ (fun j _ => he.trans (hp.mix_mem_Icc he1 _).1)
    (fun j _ => measureReal_nonneg) 0).trans ?_
  rw [Real.sq_sqrt (div_nonneg hT0 N.cast_nonneg)]
  have hsum := Finset.sum_le_card_nsmul (Finset.range N) (fun j => T / N *
    |(1 - e) * 𝓛[p].real (Iic (j * (T / N))) + e - 𝓛[p].real (Iic (j * (T / N)))|) (T / N * e)
    fun j _ => by
      have h1 : 0 ≤ 𝓛[p].real (Iic (j * (T / N))) := measureReal_nonneg
      have h2 : 𝓛[p].real (Iic (j * (T / N))) ≤ 1 := measureReal_le_one
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (div_nonneg hT0 N.cast_nonneg) <;>
        linarith [mul_nonneg he h1, mul_le_of_le_one_right he h2]
  rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hsum
  have hNT : (N : ℝ) * (T / N) ≤ T := by
    rcases eq_or_ne (N : ℝ) 0 with h | h
    · simpa [h] using hT0
    · rw [mul_div_cancel₀ _ h]
  have h3 := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hNT he))
    (by positivity : 0 ≤ (K : ℝ) ^ 2 / 2)
  linarith

/-- The strict convexity if the distribution function of the law of `p` is larger than the one of
the law of `p'` on an interval. -/
private theorem monotonePathRecursion_lt_of_forall_mem_Ico (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q) (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p')
    (hlaw : ∀ x, 𝓛[q].real (Iic x) = a * 𝓛[p].real (Iic x) + b * 𝓛[p'].real (Iic x))
    {t s d : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hd : 0 < d) (hT : t + s ≤ T)
    (hle : ∀ x ∈ Ico t (t + s), d ≤ 𝓛[p].real (Iic x) - 𝓛[p'].real (Iic x)) :
    monotonePathRecursion f T q < a * monotonePathRecursion f T p +
      b * monotonePathRecursion f T p' := by
  have hT0 : 0 ≤ T := hq.nonneg_total
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  obtain ⟨G, hG, hgain⟩ := exists_pos_forall_parisiRecursion_add_le hf hD hf' hD₂ h ha hb hab ht
    hs (half_pos hd) hT
  obtain ⟨e, he0, he1, heG⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ D ^ 2 * T * e ≤ G / 2 := by
    refine ⟨min (1 / 2) (G / (2 * (D ^ 2 * T + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    linarith
  -- the weights are the values of the distribution functions, moved away from `0`
  have hmix {p : ℝ → ℝ} (hp : IsMonotonePath T p) (x : ℝ) := hp.mix_mem_Icc (by linarith : e ≤ 1) x
  have hclose {p : ℝ → ℝ} (hp : IsMonotonePath T p) (N : ℕ) :=
    hp.abs_parisiRecursion_mix_sub_le hL he0.le (by linarith : e ≤ 1) N
  simp only [Real.coe_toNNReal _ hD0] at hclose
  have hev : ∀ᶠ N : ℕ in atTop, parisiRecursion f N (fun j => 𝓛[q].real (Iic (j * (T / N))))
      (fun _ => √(T / N)) 0 + G / 2 - T ^ 2 * (D₂ + D ^ 2) ^ 2 / (2 * e) / N ≤
        a * parisiRecursion f N (fun j => 𝓛[p].real (Iic (j * (T / N)))) (fun _ => √(T / N)) 0 +
          b * parisiRecursion f N (fun j => 𝓛[p'].real (Iic (j * (T / N))))
            (fun _ => √(T / N)) 0 := by
    filter_upwards [eventually_ne_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat
      T).eventually_le_const (show 0 < s / 10 by positivity)] with N hN hNs
    have h1 := hgain N hN hNs e he0 _ _ (fun j _ => hmix hp (j * (T / N)))
      (fun j _ => hmix hp' (j * (T / N))) fun j hj => by
        have h2 := hle _ hj
        have h3 := mul_le_mul_of_nonneg_right he1 (hd.le.trans h2)
        linarith
    rw [show (fun j : ℕ => a * ((1 - e) * 𝓛[p].real (Iic (j * (T / N))) + e) +
      b * ((1 - e) * 𝓛[p'].real (Iic (j * (T / N))) + e)) = fun j : ℕ =>
        (1 - e) * 𝓛[q].real (Iic (j * (T / N))) + e from funext fun j => by
          rw [hlaw]; linear_combination e * hab] at h1
    have c0 := (abs_le.1 (hclose hq N)).1
    have c1 := mul_le_mul_of_nonneg_left (abs_le.1 (hclose hp N)).2 ha.le
    have c2 := mul_le_mul_of_nonneg_left (abs_le.1 (hclose hp' N)).2 hb.le
    have c3 : a * (D ^ 2 * T * e / 2) + b * (D ^ 2 * T * e / 2) = D ^ 2 * T * e / 2 := by
      linear_combination D ^ 2 * T * e / 2 * hab
    linarith
  have hlim := le_of_tendsto_of_tendsto (((hq.tendsto_parisiRecursion_measureReal_Iic hL).add_const
    (G / 2)).sub (tendsto_const_div_atTop_nhds_zero_nat (T ^ 2 * (D₂ + D ^ 2) ^ 2 / (2 * e))))
    (((hp.tendsto_parisiRecursion_measureReal_Iic hL).const_mul a).add
      ((hp'.tendsto_parisiRecursion_measureReal_Iic hL).const_mul b)) hev
  linarith

/-- **The value of the recursion is strictly convex in the law of the path.** Let the terminal
function `f` have bounded first and second derivatives, and let `f''` be bounded below by a positive
number on every bounded interval. If the law of the path `q` is the convex combination of the laws
of `p` and `p'` with positive coefficients `a` and `b`, and if these two laws are different, then
`V(q) < a V(p) + b V(p')`. -/
theorem monotonePathRecursion_lt_of_map_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x) (ha : 0 < a) (hb : 0 < b)
    {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q) (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) (hne : 𝓛[p] ≠ 𝓛[p']) :
    monotonePathRecursion f T q < a * monotonePathRecursion f T p +
      b * monotonePathRecursion f T p' := by
  have := hq.isProbabilityMeasure_map
  have := hp.isProbabilityMeasure_map
  have := hp'.isProbabilityMeasure_map
  have hreal (S : Set ℝ) : 𝓛[q].real S = a * 𝓛[p].real S + b * 𝓛[p'].real S := by
    have h := measureReal_eq_sum_of_eq_sum_smul (μ := 𝓛[q]) (s := .univ) (c := ![a, b])
      (ν := ![𝓛[p], 𝓛[p']]) (S := S) (by simp [Fin.forall_fin_two, ha.le, hb.le])
      (by rw [Fin.sum_univ_two]; exact hlaw) (by simp [Fin.forall_fin_two])
    rw [Fin.sum_univ_two] at h
    exact h
  have hab : a + b = 1 := by simpa using (hreal univ).symm
  have hsub {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 T) (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 T) {t u d : ℝ} (htu : t < u)
      (hd : 0 < d) (hle : ∀ x ∈ Ico t u, d ≤ cdf μ x - cdf ν x) : 0 ≤ t ∧ u ≤ T := by
    have h1 (x : ℝ) (hx : x ∈ Ico t u) : x ∈ Ico 0 T :=
      mem_Ico_of_cdf_lt_cdf hμ hν (sub_pos.1 (hd.trans_le (hle x hx)))
    exact ⟨(h1 t ⟨le_rfl, htu⟩).1, le_of_forall_lt fun c hc => (le_max_left c t).trans_lt
      (h1 _ ⟨le_max_right _ _, max_lt hc htu⟩).2⟩
  obtain ⟨t, u, d, htu, hd, hle | hle⟩ := exists_forall_mem_Ico_le_cdf_sub hne
  · obtain ⟨h0, hT⟩ := hsub hp.ae_map_mem_Icc hp'.ae_map_mem_Icc htu hd hle
    exact monotonePathRecursion_lt_of_forall_mem_Ico hf hD hf' hD₂ h ha hb hab hq hp hp'
      (fun x => hreal _) h0 (sub_pos.2 htu) hd (by linarith) (by
        simpa only [add_sub_cancel, cdf_eq_real] using hle)
  · obtain ⟨h0, hT⟩ := hsub hp'.ae_map_mem_Icc hp.ae_map_mem_Icc htu hd hle
    rw [add_comm]
    exact monotonePathRecursion_lt_of_forall_mem_Ico hf hD hf' hD₂ h hb ha
      ((add_comm _ _).trans hab) hq hp' hp (fun x => (hreal _).trans (add_comm _ _)) h0
      (sub_pos.2 htu) hd (by linarith) (by simpa only [add_sub_cancel, cdf_eq_real] using hle)

/-- **The activation can be replaced by its smoothing** for monotone paths with values at most
`T ≤ S`, where `S` is the total variance. -/
theorem monotonePathRecursion_eq_of_smoothing (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {q : ℝ → ℝ} (hq : IsMonotonePath T q) {S : ℝ} (hT : T ≤ S) :
    monotonePathRecursion f S q = monotonePathRecursion
      (fun x => Real.log (∫ ξ, Real.exp (f (x + √(S - T) * ξ)) ∂gaussianReal 0 1)) T q :=
  iInf_congr fun r => stepPathRecursion_eq_of_smoothing hf hO r.property.1
    (r.property.1.value_le_of_forall_stepPath_le fun u hu =>
      (r.property.2 u hu).trans (hq.mem_Icc u hu).2) hT

/-- **The value is strictly convex below the total variance** for every convex Lipschitz function
`f` that is not affine. There is no condition on derivatives, so `f` may be piecewise affine. The
paths `q`, `p` and `p'` have values in `[0, T]`, and the total variance `S` is larger than `T`. If
the law of `q` is the convex combination of the laws of `p` and `p'` with positive coefficients `a`
and `b`, and if these two laws are different, then `V(q) < a V(p) + b V(p')`. -/
theorem monotonePathRecursion_lt_of_map_eq_of_convexOn {K : ℝ≥0} (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hne : ¬∃ a c, ∀ x, f x = a * x + c) {S : ℝ} (hTS : T < S)
    (ha : 0 < a) (hb : 0 < b) {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q) (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) (hpp' : 𝓛[p] ≠ 𝓛[p']) :
    monotonePathRecursion f S q < a * monotonePathRecursion f S p +
      b * monotonePathRecursion f S p' := by
  have hm := hf.continuous.measurable
  have hO := hf.isBigO_one_add_abs
  have hs := (Real.sqrt_pos.2 (sub_pos.2 hTS)).ne'
  obtain ⟨h1, h2, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hm
      hf.abs_sub_le_mul_one_add_abs_sub hs
  rw [monotonePathRecursion_eq_of_smoothing hm hO hq hTS.le,
    monotonePathRecursion_eq_of_smoothing hm hO hp hTS.le,
    monotonePathRecursion_eq_of_smoothing hm hO hp' hTS.le]
  exact monotonePathRecursion_lt_of_map_eq h1 hD h2 hD₂
    (exists_pos_le_deriv_deriv_log_integral_exp_of_convexOn hf hconv hs hne) ha hb hq hp hp' hlaw
      hpp'

end SpinGlasses
