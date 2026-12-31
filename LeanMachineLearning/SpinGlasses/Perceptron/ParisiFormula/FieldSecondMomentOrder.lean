/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.TerminalVariationAtFixedSlope
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondVariation

/-!
# How the second moments of a field path depend on the path

Let `ρ p` be the second moments of the derivatives for the field functional `ℓ` of the Ising
perceptron. This file proves the two properties that give the concavity of `ℓ`.

* If one value `h j` of the path increases, then `ρ p` decreases for every `p < j`. This holds for
  every even convex terminal function (`SpinGlasses.stepPathDerivSecondMoment_le_of_eq_off`).
* If all the values `h 1, …, h k` increase by the same number, then every `ρ p` increases
  (`SpinGlasses.fieldDerivSecondMoment_le_of_add_const`).

In the paper these are the signs of the off-diagonal entries and of the row sums of the matrix of
the second derivatives of `-ℓ`. Here they are stated for the numbers `ρ p` themselves, so second
derivatives are not used.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Eqs. (3.13) and (3.16).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ T a : ℝ} {k : ℕ} {ζ q q' h h' : ℕ → ℝ}

/-- The variances of the two levels at the value `q (i + 1)` of a step path, if this value increases
to `q' (i + 1)`: the variance `q' (i + 1) - q (i + 1)` moves from the level `i + 1` to the level
`i`. -/
private theorem sq_sqrt_increment_of_eq_off (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q')
    (hT : q' k ≤ T) {i : ℕ} (hik : i + 1 ≤ k) (heq : ∀ p, p ≠ i + 1 → q' p = q p)
    (hle : q (i + 1) ≤ q' (i + 1)) :
    √(Function.update q' (k + 1) T (i + 1) - q' i) ^ 2 =
        √(Function.update q (k + 1) T (i + 1) - q i) ^ 2 + √(q' (i + 1) - q (i + 1)) ^ 2 ∧
      √(Function.update q (k + 1) T (i + 1 + 1) - q (i + 1)) ^ 2 =
        √(q' (i + 1) - q (i + 1)) ^ 2 +
          √(Function.update q' (k + 1) T (i + 1 + 1) - q' (i + 1)) ^ 2 := by
  have hnext : q' (i + 1) ≤ Function.update q' (k + 1) T (i + 1 + 1) := by
    rcases hik.eq_or_lt with rfl | hn
    · simpa using hT
    · rw [Function.update_of_ne (by omega)]
      exact h'.value_le_succ hn
  have hnext' : Function.update q' (k + 1) T (i + 1 + 1) =
      Function.update q (k + 1) T (i + 1 + 1) := by
    simp only [Function.update_apply, heq (i + 1 + 1) (by omega)]
  have := h.value_le_succ (p := i) (by omega)
  constructor
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), heq i (by omega),
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  · rw [← hnext', Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]
    ring

/-- **The second moments decrease if a later value of the path increases** (Eq. (3.13)), for an even
convex terminal function `f` with bounded first and second derivatives. -/
theorem stepPathDerivSecondMoment_le_of_eq_off (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) (hc : ConvexOn ℝ univ f)
    (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q') (hT : q' k ≤ T) {j p : ℕ} (hjk : j ≤ k)
    (heq : ∀ i, i ≠ j → q' i = q i) (hle : q j ≤ q' j) (hp : p < j) :
    stepPathDerivSecondMoment f T k ζ q' p ≤ stepPathDerivSecondMoment f T k ζ q p := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = i + 1 + n := ⟨k - (i + 1), by omega⟩
  let d : (ℕ → ℝ) → ℕ → ℝ := fun q p => √(Function.update q (i + 1 + n + 1) T (p + 1) - q p)
  let W := parisiRecursion f n (fun p => ζ (i + (2 + p))) fun p => d q (i + (2 + p))
  have hW : parisiRecursion f n (fun p => ζ (i + (2 + p))) (fun p => d q' (i + (2 + p))) = W :=
    parisiRecursion_congr f (fun _ _ => rfl) fun p _ => by
      simp only [d, Function.update_apply, heq (i + (2 + p)) (by omega),
        heq (i + (2 + p) + 1) (by omega)]
  have e : ∀ q₁, parisiRecursion f n (fun p => ζ (i + (2 + p))) (fun p => d q₁ (i + (2 + p))) = W →
      stepPathDerivSecondMoment f T (i + 1 + n) ζ q₁ p =
        parisiDerivSecondMoment (parisiRecursion W 2 (fun p => ζ (i + p)) fun p => d q₁ (i + p))
          i ζ (d q₁) p 0 := fun q₁ hq₁ => by
    rw [stepPathDerivSecondMoment_def, show i + 1 + n + 1 = i + (2 + n) by omega,
      parisiDerivSecondMoment_add_levels f (by omega) (2 + n), parisiRecursion_add_levels, ← hq₁]
    simp only [d, show i + 1 + n + 1 = i + (2 + n) by omega]
  have hd : ∀ p < i, d q' p = d q p := fun p hp => by
    simp only [d, Function.update_apply, heq p (by omega), heq (p + 1) (by omega)]
  obtain ⟨h1, h2⟩ := sq_sqrt_increment_of_eq_off h h' hT hjk heq hle
  obtain ⟨w1, w2, w3, w4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ n
    (fun p => ζ (i + (2 + p))) fun p => d q (i + (2 + p))
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hWe := parisiRecursion_neg hfe n (fun p => ζ (i + (2 + p))) fun p => d q (i + (2 + p))
  have hWc := convexOn_parisiRecursion hm hO hc (r := n) (ζ := fun p => ζ (i + (2 + p)))
    (fun p => d q (i + (2 + p))) fun p hp => h.weight_nonneg (by omega)
  have hWO := (w1.lipschitzWith_of_abs_deriv_le w2).isBigO_one_add_abs
  have hV : ∀ δ, ConvexOn ℝ univ (parisiRecursion W 2 (fun p => ζ (i + p)) δ) := fun δ =>
    convexOn_parisiRecursion w1.continuous.measurable hWO hWc δ fun p hp =>
      h.weight_nonneg (by omega)
  obtain ⟨v1, v2, v3, v4⟩ := parisiRecursion_derivative_bounds w1 w2 w3 w4 2
    (fun p => ζ (i + p)) fun p => d q' (i + p)
  obtain ⟨u1, u2, -⟩ := parisiRecursion_derivative_bounds w1 w2 w3 w4 2
    (fun p => ζ (i + p)) fun p => d q (i + p)
  rw [e q' hW, e q rfl, parisiDerivSecondMoment_congr _ (by omega) (fun _ _ => rfl) hd]
  exact parisiDerivSecondMoment_le_parisiDerivSecondMoment u1 u2 v1 v2 v3 v4
    (parisiRecursion_neg hWe 2 _ _) (hV _) (hV _) (fun x y hxy =>
      parisiRecursion_sub_le_of_move_variance (ζ := fun p => ζ (i + p)) (δ := fun p => d q (i + p))
        (δ' := fun p => d q' (i + p)) w1 w2 w3 w4 hWe hWc (h.weight_nonneg (by omega))
        (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))
          (by omega)) h1 h2 hxy) (fun p hp => h.weight_nonneg (by omega)) (fun _ _ => le_rfl)
    _ (by omega) 0

/-- **At a fixed slope, the second moments decrease if a later value of the path increases,** for a
terminal function with a positive second derivative. The starting points `x` and `y` are those with
the same slope before and after the change. The terminal function need not be even. -/
theorem parisiDerivSecondMoment_le_of_eq_off_of_deriv_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f)))
    (h0 : ∀ x, 0 < deriv (deriv f) x) (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q')
    (hT : q' k ≤ T) {j p : ℕ} (hjk : j ≤ k) (heq : ∀ i, i ≠ j → q' i = q i) (hle : q j ≤ q' j)
    (hp : p < j) {x y : ℝ}
    (hxy : deriv (parisiRecursion f (k + 1) ζ fun p =>
        √(Function.update q (k + 1) T (p + 1) - q p)) x =
      deriv (parisiRecursion f (k + 1) ζ fun p =>
        √(Function.update q' (k + 1) T (p + 1) - q' p)) y) :
    parisiDerivSecondMoment f (k + 1) ζ
        (fun p => √(Function.update q' (k + 1) T (p + 1) - q' p)) p y ≤
      parisiDerivSecondMoment f (k + 1) ζ
        (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) p x := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = i + 1 + n := ⟨k - (i + 1), by omega⟩
  let d : (ℕ → ℝ) → ℕ → ℝ := fun q p => √(Function.update q (i + 1 + n + 1) T (p + 1) - q p)
  let g := parisiRecursion f n (fun p => ζ (i + 2 + p)) fun p => d q (i + 2 + p)
  have hg : parisiRecursion f n (fun p => ζ (i + 2 + p)) (fun p => d q' (i + 2 + p)) = g :=
    parisiRecursion_congr f (fun _ _ => rfl) fun p _ => by
      simp only [d, Function.update_apply, heq (i + 2 + p) (by omega),
        heq (i + 2 + p + 1) (by omega)]
  have e : ∀ q₁, parisiRecursion f n (fun p => ζ (i + 2 + p)) (fun p => d q₁ (i + 2 + p)) = g →
      parisiRecursion f (i + 1 + n + 1) ζ (d q₁) = parisiRecursion g (i + 2) ζ (d q₁) ∧
        parisiDerivSecondMoment f (i + 1 + n + 1) ζ (d q₁) p =
          parisiDerivSecondMoment g (i + 2) ζ (d q₁) p := fun q₁ hq₁ => by
    rw [show i + 1 + n + 1 = i + 2 + n by omega, parisiRecursion_add_levels,
      parisiDerivSecondMoment_add_levels f (by omega) n, hq₁]
    exact ⟨rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ n
    (fun p => ζ (i + 2 + p)) fun p => d q (i + 2 + p)
  have gc : Continuous (deriv (deriv g)) :=
    (continuous_deriv_deriv_parisiRecursion hf hD hf' hD₂ hf'' n (fun p => ζ (i + 2 + p))
      (δ := fun _ : ℝ => fun p => d q (i + 2 + p)) continuous_const).comp
      (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => ((0 : ℝ), t))
  have gpos := deriv_deriv_parisiRecursion_pos hf hD hf' hD₂ h0 n
    (ζ := fun p => ζ (i + 2 + p)) (fun p => d q (i + 2 + p))
    fun p hp => h.weight_nonneg (by omega)
  obtain ⟨h1, h2⟩ := sq_sqrt_increment_of_eq_off h h' hT hjk heq hle
  change deriv (parisiRecursion f (i + 1 + n + 1) ζ (d q)) x =
    deriv (parisiRecursion f (i + 1 + n + 1) ζ (d q')) y at hxy
  change parisiDerivSecondMoment f (i + 1 + n + 1) ζ (d q') p y ≤
    parisiDerivSecondMoment f (i + 1 + n + 1) ζ (d q) p x
  rw [(e q rfl).1, (e q' hg).1] at hxy
  rw [(e q rfl).2, (e q' hg).2]
  have hd : ∀ p < i, d q p = d q' p := fun p hp => by
    simp only [d, Function.update_apply, heq p (by omega), heq (p + 1) (by omega)]
  exact parisiDerivSecondMoment_le_of_deriv_eq g1 g2 g3 g4 gc gpos (by omega)
    (fun q hq => h.weight_nonneg (by omega))
    (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))
    hd (by simp only [d]; linarith [sq_nonneg √(q' (i + 1) - q (i + 1))])
    (by simp only [d]; linarith) hxy

/-- The second moments of a field path decrease if a later value of the path increases
(Eq. (3.13)). -/
theorem fieldDerivSecondMoment_le_of_eq_off (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    {j p : ℕ} (hjk : j ≤ k) (heq : ∀ i, i ≠ j → h' i = h i) (hle : h j ≤ h' j) (hp : p < j) :
    fieldDerivSecondMoment k ζ h' p ≤ fieldDerivSecondMoment k ζ h p := by
  have hT : h k ≤ h' k := by
    rcases eq_or_ne k j with rfl | hk
    exacts [hle, (heq k hk).ge]
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (h' k / 2)
  rw [← stepPathDerivSecondMoment_log_cosh_sub hh (by omega),
    ← stepPathDerivSecondMoment_log_cosh_sub hh' (by omega)]
  exact stepPathDerivSecondMoment_le_of_eq_off h1 h2 h3 h4 (fun x => by simp only [Real.cosh_neg])
    (Real.convexOn_log_cosh.sub (concaveOn_const _ convex_univ)) hh hh' le_rfl hjk heq hle hp

/-- **The second moments of a field path increase if all the values of the path increase by the same
number** (Eq. (3.16)). Only the variance of the first level changes, and this level has the weight
`0`. -/
theorem fieldDerivSecondMoment_le_of_add_const (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    (ha : 0 ≤ a) (heq : ∀ i < k, h' (i + 1) = h (i + 1) + a) {p : ℕ} (hp : p < k) :
    fieldDerivSecondMoment k ζ h (p + 1) ≤ fieldDerivSecondMoment k ζ h' (p + 1) := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  refine parisiDerivSecondMoment_le_of_first_variance h1 h2 (fun x => by simp only [Real.cosh_neg])
    Real.convexOn_log_cosh hh.weight_zero (fun q hq => hh.weight_nonneg hq.le) ?_
    (fun q hq => ?_) hp
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [hh.value_zero, hh'.value_zero, heq 0 (by omega)]
    linarith
  · rw [heq (q + 1) hq, heq q (by omega), add_sub_add_right_eq_sub]

end SpinGlasses
