/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathSecondVariation
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# Paths with two values on two halves of the unit interval

For `0 ≤ a ≤ b`, consider the step path with the value `a` on `[0, 1/2)` and the value `b` on
`[1/2, 1)`. This file compares it with the constant path `(a + b) / 2`, for `a` and `b` near a
number `c`. The value of the recursion of a function `f` decreases by
`(b - a) ^ 2 / 16 (𝔼 F''(√c z) ^ 2 + o(1))` with `F x = log 𝔼 exp f(x + √(T - c) ξ)`. For the field
functional `ℓ` of the Ising perceptron, `F'' = 1 - tanh ^ 2`.

## Main declarations

* `SpinGlasses.twoValues`: the data of the path.
* `SpinGlasses.eventually_stepPathRecursion_two_values_le`: the second variation at a constant path.
* `SpinGlasses.eventually_isingFieldFunctional_two_values`: the same for the field functional, with
  the difference of the two values of its overlap path.
* `SpinGlasses.isingEntropy_two_values`: the entropy of this overlap path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {T D D₂ a b c x ε : ℝ}

/-- **The data of a path with two values:** the initial value `0`, the value `a` on the first
interval of a partition, and the value `b` after it. -/
noncomputable def twoValues (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a
  | _ + 2 => b

@[simp] theorem twoValues_zero (a b : ℝ) : twoValues a b 0 = 0 := rfl

@[simp] theorem twoValues_one (a b : ℝ) : twoValues a b 1 = a := rfl

@[simp] theorem twoValues_add_two (a b : ℝ) (p : ℕ) : twoValues a b (p + 2) = b := rfl

@[simp] theorem twoValues_two (a b : ℝ) : twoValues a b 2 = b := rfl

/-- The partition of the unit interval into two halves. -/
local notation "halves" => twoValues (1 / 2) 1

/-- A path with the value `a` on `[0, x)` and the value `b` on `[x, 1)` is a step path. -/
theorem isStepPath_twoValues_weight (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    IsStepPath 2 (twoValues x 1) (twoValues a b) where
  weight_zero := rfl
  weight_last := rfl
  strictMonoOn_weight := strictMonoOn_of_lt_add_one ordConnected_Iic fun p _ _ hp => by
    rcases p with _ | _ | p
    · simpa using hx.1
    · simpa using hx.2
    · exact absurd (mem_Iic.1 hp) (by omega)
  value_zero := rfl
  monotoneOn_value := monotoneOn_of_le_add_one ordConnected_Iic fun p _ _ hp => by
    rcases p with _ | _ | p
    · simpa using ha
    · simpa using hab
    · exact le_rfl

/-- A path with the values `0 ≤ a ≤ b` on the two halves of the unit interval is a step path. -/
theorem isStepPath_twoValues_one_half (ha : 0 ≤ a) (hab : a ≤ b) :
    IsStepPath 2 halves (twoValues a b) :=
  isStepPath_twoValues_weight ⟨one_half_pos, one_half_lt_one⟩ ha hab

/-- The value of the path on the two intervals. -/
theorem stepPath_twoValues_weight (x a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    stepPath 2 (twoValues x 1) (twoValues a b) u = if x ≤ u then b else a := by
  by_cases h : x ≤ u <;> simp [stepPath_def, Finset.sum_range_succ, hu, h]

/-- **The step path with one jump** from `0` to `b ≥ 0` at any point `x`. For `x ≤ 0` it is the
constant `b`, and for `1 ≤ x` it is `0`, on `[0, 1)`. -/
theorem exists_isStepPath_eq_ite_le (hb : 0 ≤ b) (x : ℝ) : ∃ (K : ℕ) (ξ g : ℕ → ℝ),
    IsStepPath K ξ g ∧ ∀ u ∈ Ico (0 : ℝ) 1, stepPath K ξ g u = if x ≤ u then b else 0 := by
  rcases le_or_gt x 0 with h0 | h0
  · exact ⟨1, _, _, isStepPath_const hb, fun u hu => by
      rw [ite_eq_left (h0.trans hu.1), stepPath_const _ hu.1]⟩
  rcases le_or_gt 1 x with h1 | h1
  · exact ⟨1, _, _, isStepPath_const le_rfl, fun u hu => by
      rw [ite_eq_right (not_le.2 (hu.2.trans_le h1)), stepPath_const _ hu.1]⟩
  · exact ⟨2, _, _, isStepPath_twoValues_weight ⟨h0, h1⟩ le_rfl hb, fun u hu =>
      stepPath_twoValues_weight _ _ _ hu.1⟩

/-- The path depends continuously on its two values. -/
private theorem continuous_two_values : Continuous fun z : ℝ × ℝ => (twoValues z.1 z.2) :=
  continuous_pi fun
    | 0 => continuous_const
    | 1 => continuous_fst
    | _ + 2 => continuous_snd

/-- The mean of the two values. -/
private theorem mergeValues_two_values (a b : ℝ) {p : ℕ} (hp : p < 3) :
    mergeValues halves 0 (twoValues a b) p = (twoValues ((a + b) / 2) ((a + b) / 2)) p := by
  interval_cases p <;> simp [mergeValues_def] <;> ring

/-- The recursion of the path with the mean value is the recursion of the constant path. -/
private theorem stepPathRecursion_mergeValues_two_values (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    stepPathRecursion f T 2 halves (mergeValues halves 0 (twoValues a b)) =
      stepPathRecursion f T 1 (fun p => p) (fun p => if p = 0 then 0 else (a + b) / 2) := by
  have h := (isStepPath_twoValues_one_half ha hab).mergeValues (j := 0) le_rfl
  have h0 : 0 ≤ (a + b) / 2 := by linarith
  refine stepPathRecursion_eq_of_ae_eq hf hO h (isStepPath_const h0) ?_ ?_
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  · rw [mergeValues_two_values a b (by norm_num)]
    rw [twoValues_two]
    linarith
  · simp only [one_ne_zero, ite_false]
    linarith
  · rw [stepPath_const _ hu.1.le, stepPath_def]
    refine Eq.trans ?_ ((stepPath_twoValues_weight (1 / 2) _ _ hu.1.le).trans
      (ite_self _))
    rw [stepPath_def]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.1 hp
    rw [mergeValues_two_values a b (by omega), mergeValues_two_values a b (by omega)]

/-- **The second variation of the recursion at a constant path.** Let `f` have a bounded first
derivative and a bounded continuous second derivative, and let
`M = 𝔼 F''(√c z) ^ 2` for `F x = log 𝔼 exp f(x + √(T - c) ξ)`. For `a ≤ b` near `c`, the path with
the values `a` and `b` on the two halves has a value that is smaller than the value of the constant
path `(a + b) / 2` by at least `(b - a) ^ 2 / 4 (M / 4 - ε)`. -/
theorem eventually_stepPathRecursion_two_values_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (T : ℝ)
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (c, c), 0 ≤ z.1 → z.1 ≤ z.2 → z.2 ≤ T →
      stepPathRecursion f T 2 halves (twoValues z.1 z.2) ≤
        stepPathRecursion f T 1 (fun p => p) (fun p => if p = 0 then 0 else (z.1 + z.2) / 2) -
          (z.2 - z.1) ^ 2 / 4 * ((∫ x, deriv (deriv fun x => Real.log (∫ y,
            Real.exp (f (x + √(T - c) * y)) ∂gaussianReal 0 1)) (√c * x) ^ 2 ∂gaussianReal 0 1) / 4
              - ε) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have h := eventually_abs_stepPathRecursion_sub_mergeValues_le hf hD hf' hD₂ hf'' T (k := 2)
    (j := 0) (ζ := halves) (q₀ := (twoValues c c)) le_rfl
    (isStepPath_twoValues_one_half hc le_rfl).strictMonoOn_weight (by simp) hε
  filter_upwards [(continuous_two_values.tendsto (c, c)).eventually h] with z hz h1 h2 h3
  have h4 := (abs_le.1 (hz (isStepPath_twoValues_one_half h1 h2) (by simpa using h3))).2
  rw [stepPathRecursion_mergeValues_two_values hL.continuous.measurable hL.isBigO_one_add_abs h1 h2
    h3, stepPathSecondDerivSecondMoment_of_two_intervals f T rfl rfl rfl (by simp)] at h4
  norm_num at h4 ⊢
  linarith

/-- **The difference of the two second moments near a constant path:** it is `(b - a) (M + o(1))`,
with the number `M` of `eventually_stepPathRecursion_two_values_le`. -/
theorem eventually_abs_stepPathDerivSecondMoment_two_values_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (T c : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (c, c), z.1 ≤ z.2 →
      |stepPathDerivSecondMoment f T 2 halves (twoValues z.1 z.2) 2 -
        stepPathDerivSecondMoment f T 2 halves (twoValues z.1 z.2) 1 -
          (z.2 - z.1) * ∫ x, deriv (deriv fun x => Real.log (∫ y,
            Real.exp (f (x + √(T - c) * y)) ∂gaussianReal 0 1)) (√c * x) ^ 2 ∂gaussianReal 0 1| ≤
        ε * (z.2 - z.1) := by
  have h := eventually_nhdsWithin_iff.1 ((stepPathDerivSecondMoment_succ_sub_isLittleO hf hD hf' hD₂
    hf'' T (k := 2) (p := 1) one_lt_two halves (q₀ := twoValues c c) rfl).def hε)
  filter_upwards [(continuous_two_values.tendsto (c, c)).eventually h] with z hz h1
  have h2 := hz h1
  rw [stepPathSecondDerivSecondMoment_of_two_intervals f T rfl rfl rfl rfl] at h2
  simpa only [Nat.reduceAdd, twoValues_one, twoValues_two, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 h1)] using h2

/-! ### The field functional -/

/-- The second derivative of the terminal functions of the field functional is continuous. -/
theorem continuous_deriv_deriv_log_cosh_sub_const (c : ℝ) :
    Continuous (deriv (deriv fun x => Real.log (Real.cosh x) - c)) := by
  have e : (deriv fun x => Real.log (Real.cosh x) - c) = Real.tanh := funext fun x =>
    ((Real.hasDerivAt_log_cosh x).sub_const _).deriv
  rw [e, funext fun x => (Real.hasDerivAt_tanh_one_sub_sq x).deriv]
  exact continuous_const.sub (Real.continuous_tanh.pow 2)

/-- The function `F x = log 𝔼 exp f(x + √(T - c) ξ)` for `f = log cosh - T / 2` has the second
derivative `1 - tanh ^ 2`. -/
theorem deriv_deriv_log_integral_exp_log_cosh_sub (hc : c ≤ T) (x : ℝ) :
    deriv (deriv fun x => Real.log (∫ y, Real.exp (Real.log (Real.cosh (x + √(T - c) * y)) - T / 2)
      ∂gaussianReal 0 1)) x = 1 - Real.tanh x ^ 2 := by
  have e : (deriv fun x => Real.log (Real.cosh x) - c / 2) = Real.tanh := funext fun x =>
    ((Real.hasDerivAt_log_cosh x).sub_const _).deriv
  simp only [log_integral_exp_log_cosh_sub hc]
  rw [e, (Real.hasDerivAt_tanh_one_sub_sq x).deriv]

/-- **The field functional of a path with two values near a constant path** `r`. Let
`B = 𝔼 (1 - tanh² (z √r)) ^ 2`. The value of `ℓ` is smaller than the value at the constant path
`(a + b) / 2` by at least `(b - a) ^ 2 / 4 (B / 4 - ε)`, and the two values of the overlap path
differ by `(b - a) (B ± ε)`. -/
theorem eventually_isingFieldFunctional_two_values {r : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r, r), 0 ≤ z.1 → z.1 ≤ z.2 →
      isingFieldFunctional 2 halves (twoValues z.1 z.2) ≤
          isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else (z.1 + z.2) / 2) -
            (z.2 - z.1) ^ 2 / 4 *
              ((∫ x, (1 - Real.tanh (x * √r) ^ 2) ^ 2 ∂gaussianReal 0 1) / 4 - ε) ∧
        |fieldDerivSecondMoment 2 halves (twoValues z.1 z.2) 2 -
          fieldDerivSecondMoment 2 halves (twoValues z.1 z.2) 1 -
            (z.2 - z.1) * ∫ x, (1 - Real.tanh (x * √r) ^ 2) ^ 2 ∂gaussianReal 0 1| ≤
          ε * (z.2 - z.1) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds ((r + 1) / 2)
  have h5 := continuous_deriv_deriv_log_cosh_sub_const ((r + 1) / 2)
  have h6 := eventually_stepPathRecursion_two_values_le h1 h2 h3 h4 h5 (r + 1) hr hε
  have h7 := eventually_abs_stepPathDerivSecondMoment_two_values_sub_le h1 h2 h3 h4 h5 (r + 1) r hε
  simp only [deriv_deriv_log_integral_exp_log_cosh_sub (le_add_of_nonneg_right zero_le_one),
    mul_comm √r] at h6 h7
  filter_upwards [h6, h7, (continuous_snd.tendsto (r, r)).eventually_lt_const (lt_add_one r)]
    with z hz hz' hz1 h8 h9
  have hs := isStepPath_twoValues_one_half h8 h9
  rw [isingFieldFunctional_eq_stepPathRecursion hs (T := r + 1) hz1.le,
    isingFieldFunctional_eq_stepPathRecursion (isStepPath_const (by linarith)) (T := r + 1)
      (by simp only [one_ne_zero, ite_false]; linarith)]
  refine ⟨hz h8 h9 hz1.le, ?_⟩
  rw [← stepPathDerivSecondMoment_log_cosh_sub hs (T := r + 1) le_rfl,
    ← stepPathDerivSecondMoment_log_cosh_sub hs (T := r + 1) one_le_two]
  exact hz' h9

/-- The integral of a function that is constant on the two halves of the unit interval. -/
private theorem integral_eq_of_two_values {g : ℝ → ℝ}
    (hg : ∀ u ∈ Ico (0 : ℝ) 1, g u = if 1 / 2 ≤ u then b else a) :
    ∫ u in (0 : ℝ)..1, g u = (a + b) / 2 := by
  have h1 : ∀ᵐ u : ℝ, u ∈ uIoc (0 : ℝ) (1 / 2) → g u = a := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with u hu hu'
    rw [uIoc_of_le (by norm_num)] at hu'
    rw [hg u ⟨hu'.1.le, by linarith [hu'.2]⟩, ite_eq_right (not_le.2 (lt_of_le_of_ne hu'.2 hu))]
  have h2 : ∀ᵐ u : ℝ, u ∈ uIoc (1 / 2 : ℝ) 1 → g u = b := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu hu'
    rw [uIoc_of_le (by norm_num)] at hu'
    rw [hg u ⟨by linarith [hu'.1], lt_of_le_of_ne hu'.2 hu⟩, ite_eq_left hu'.1.le]
  have i1 : IntervalIntegrable g volume 0 (1 / 2) :=
    (intervalIntegrable_const (c := a)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (h1.mono fun u hu hu' => (hu hu').symm))
  have i2 : IntervalIntegrable g volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := b)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (h2.mono fun u hu hu' => (hu hu').symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_congr_ae h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The overlap path of a field path with two values has two values. -/
theorem fieldOverlapPath_two_values (ζ : ℕ → ℝ) (a b : ℝ) :
    fieldOverlapPath 2 ζ (twoValues a b) = stepPath 2 ζ
      (twoValues (fieldDerivSecondMoment 2 ζ (twoValues a b) 1)
        (fieldDerivSecondMoment 2 ζ (twoValues a b) 2)) := by
  funext u
  simp [fieldOverlapPath_def, stepPath_def, Finset.sum_range_succ]

/-- **The entropy of the overlap path** `(ρ₁, ρ₂)` of the field path `(a, b)` is
`ℓ(a, b) + (a ρ₁ + b ρ₂) / 4`. -/
theorem isingEntropy_two_values (ha : 0 ≤ a) (hab : a ≤ b) :
    isingEntropy (stepPath 2 halves
      (twoValues (fieldDerivSecondMoment 2 halves (twoValues a b) 1)
        (fieldDerivSecondMoment 2 halves (twoValues a b) 2))) =
      ((isingFieldFunctional 2 halves (twoValues a b) +
        (a * fieldDerivSecondMoment 2 halves (twoValues a b) 1 +
          b * fieldDerivSecondMoment 2 halves (twoValues a b) 2) / 4 : ℝ) : EReal) := by
  have h := isingEntropy_fieldOverlapPath (isStepPath_twoValues_one_half ha hab)
  rw [fieldOverlapPath_two_values _ a b] at h
  rw [h, integral_eq_of_two_values (a := a * fieldDerivSecondMoment 2 halves (twoValues a b) 1)
    (b := b * fieldDerivSecondMoment 2 halves (twoValues a b) 2) fun u hu => by
      rw [stepPath_twoValues_weight _ _ _ hu.1, stepPath_twoValues_weight _ _ _ hu.1]
      split_ifs <;> rfl]
  congr 2
  ring

end SpinGlasses
