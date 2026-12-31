/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Complex.Trigonometric
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionLinear
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.VarianceConditionalMeans
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# A lower bound for the variance of a log-partition function

Consider the log-partition function `log ∫ exp (∑ₖ g k a k) dη` with independent symmetric
coefficients `g k`. Suppose that for every `k` there is a transformation `T k` of the space that
preserves `η`, changes the sign of `a k`, and multiplies every other `a j` by `1` or `-1`. For the
Edwards–Anderson model `T k` changes the sign of the spin at one end of the edge `k`. If the values
of `a k` are `t k` and `-t k`, and the functions `a j` with `j ≠ k` that change their sign have a
bounded total strength with a positive probability, then the variance is at least a constant times
the number of terms.

The proof computes the mean given one coefficient `u = g k`. Let `P` and `Q` be the parts of the
partition function without the term `k` where `a k` is `t k` and `-t k`. By symmetry the mean is
`½ 𝔼 log ((P + Q)² + 4 sinh² (t k u) P Q)` up to a constant, and `P / Q` is bounded above and below,
because `T k` exchanges the two parts.

## Main results

* `ProbabilityTheory.log_one_add_sq_sinh_div_cosh_sub_le`: the bound for fixed coefficients.
* `ProbabilityTheory.sum_variance_le_variance_log_integral_exp_sum_mul`: the lower bound.

## References

* S. Chatterjee, *Disorder chaos and multiple valleys in spin glasses*, arXiv:0907.3381, Theorem
  1.8: a lower bound for Gaussian couplings, with a different proof.
* M. Aizenman, J. Wehr, *Rounding effects of quenched randomness on first-order phase transitions*,
  Comm. Math. Phys. 130 (1990): lower bounds from the mean given one variable.
-/

public section

open MeasureTheory Function Real

namespace ProbabilityTheory

/-- If `P / Q` is between `exp (-2c)` and `exp (2c)`, then `(P + Q)² ≤ 4 P Q cosh² c`. -/
private lemma add_sq_le_mul_cosh_sq {P Q c : ℝ} (h1 : P ≤ exp (2 * c) * Q)
    (h2 : Q ≤ exp (2 * c) * P) : (P + Q) ^ 2 ≤ 4 * (P * Q) * cosh c ^ 2 := by
  have hE := exp_pos (2 * c)
  have h3 : 4 * cosh c ^ 2 = exp (2 * c) + (exp (2 * c))⁻¹ + 2 := by
    have h : exp c * exp (-c) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [← exp_neg, cosh_eq, show exp (2 * c) = exp c ^ 2 by rw [← exp_nsmul, nsmul_eq_mul]; simp,
      show exp (-(2 * c)) = exp (-c) ^ 2 by rw [← exp_nsmul, nsmul_eq_mul]; simp]
    linear_combination 2 * h
  have h4 : P ^ 2 + Q ^ 2 ≤ (exp (2 * c) + (exp (2 * c))⁻¹) * (P * Q) := by
    have h5 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have h6 : exp (2 * c) * (P ^ 2 + Q ^ 2) ≤ (exp (2 * c) ^ 2 + 1) * (P * Q) := by linarith
    calc P ^ 2 + Q ^ 2 = (exp (2 * c))⁻¹ * (exp (2 * c) * (P ^ 2 + Q ^ 2)) := by field_simp
      _ ≤ (exp (2 * c))⁻¹ * ((exp (2 * c) ^ 2 + 1) * (P * Q)) := by gcongr
      _ = _ := by field_simp
  linear_combination h4 - P * Q * h3

/-- The increment of `log (1 + b u)` is monotone in `b`. -/
private lemma log_one_add_div_sub_le {A B D U V : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 < D)
    (hV : 0 ≤ V) (hUV : V ≤ U) (h : A ≤ B * D) :
    log (1 + U / D) - log (1 + V / D) ≤ log (A + U * B) - log (A + V * B) := by
  have hU := hV.trans hUV
  have h1 : (1 + U / D) * (A + V * B) ≤ (A + U * B) * (1 + V / D) := by
    have h2 := mul_nonneg (sub_nonneg.2 hUV) (sub_nonneg.2 h)
    refine le_of_mul_le_mul_left ?_ hD
    calc D * ((1 + U / D) * (A + V * B)) = (D + U) * (A + V * B) := by field_simp
      _ ≤ (A + U * B) * (D + V) := by linarith
      _ = _ := by field_simp
  have h3 := log_le_log (by positivity) h1
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h3
  linarith

private lemma sq_sinh_mul_le (t : ℝ) {u v : ℝ} (huv : |v| ≤ |u|) :
    sinh (t * v) ^ 2 ≤ sinh (t * u) ^ 2 := by
  simp only [sq_le_sq, abs_sinh, sinh_le_sinh, abs_mul]
  exact mul_le_mul_of_nonneg_left huv (abs_nonneg t)

private lemma log_one_add_sq_sinh_div_le (t c : ℝ) {u v : ℝ} (huv : |v| ≤ |u|) :
    log (1 + (sinh (t * v) / cosh c) ^ 2) ≤ log (1 + (sinh (t * u) / cosh c) ^ 2) := by
  simp only [div_pow]
  exact log_le_log (by positivity) (by gcongr 1 + ?_ / _; exact sq_sinh_mul_le t huv)

section Deterministic

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {T : X → X} {b H : X → ℝ} {c t : ℝ}

/-- The part of the partition function where `b ≠ s` is at most `exp (2c)` times the part where
`b = s`. -/
private lemma setIntegral_exp_compl_le (hT : MeasurePreserving T η η) (hb : Measurable b)
    (hbt : ∀ x, b x = t ∨ b x = -t) (ht : t ≠ 0) (hbT : ∀ x, b (T x) = -b x)
    (hHi : Integrable (fun x => exp (H x)) η) (hHT : ∀ x, |H (T x) - H x| ≤ 2 * c) :
    ∫ x in {x | b x = t}ᶜ, exp (H x) ∂η ≤ exp (2 * c) * ∫ x in {x | b x = t}, exp (H x) ∂η ∧
      ∫ x in {x | b x = t}, exp (H x) ∂η ≤
        exp (2 * c) * ∫ x in {x | b x = t}ᶜ, exp (H x) ∂η := by
  have hm : MeasurableSet {x | b x = t} := hb (measurableSet_singleton t)
  have hiff (x : X) : b (T x) = t ↔ ¬ b x = t := by
    rw [hbT]
    rcases hbt x with h | h <;> rw [h]
    · simpa using fun h' : -t = t => ht (by linarith)
    · simpa using fun h' : -t = t => ht (by linarith)
  have key (A : Set X) (hA : MeasurableSet A) :
      ∫ x in A, exp (H x) ∂η ≤ exp (2 * c) * ∫ x in T ⁻¹' A, exp (H x) ∂η := by
    have h1 : ∫ x in A, exp (H x) ∂η = ∫ x in T ⁻¹' A, exp (H (T x)) ∂η := by
      conv_lhs => rw [← hT.map_eq]
      exact setIntegral_map hA (by rw [hT.map_eq]; exact hHi.aestronglyMeasurable) hT.aemeasurable
    rw [h1, ← integral_const_mul]
    refine integral_mono (hT.integrable_comp_of_integrable hHi).integrableOn
      (hHi.integrableOn.const_mul _) fun x => ?_
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [le_of_abs_le (hHT x)])
  have h1 : T ⁻¹' {x | b x = t}ᶜ = {x | b x = t} := by
    ext x
    simp [hiff]
  have h2 : T ⁻¹' {x | b x = t} = {x | b x = t}ᶜ := by
    ext x
    simp [hiff]
  exact ⟨by simpa only [h1] using key _ hm.compl, by simpa only [h2] using key _ hm⟩

/-- The two parts of the partition function with the additional energy `w b`. -/
private lemma integral_exp_mul_add_eq (hb : Measurable b) (hbt : ∀ x, b x = t ∨ b x = -t)
    (hHi : Integrable (fun x => exp (H x)) η) (w : ℝ) :
    ∫ x, exp (w * b x + H x) ∂η = exp (w * t) * (∫ x in {x | b x = t}, exp (H x) ∂η) +
      exp (-(w * t)) * ∫ x in {x | b x = t}ᶜ, exp (H x) ∂η := by
  have hm : MeasurableSet {x | b x = t} := hb (measurableSet_singleton t)
  have hi : Integrable (fun x => exp (w * b x + H x)) η := by
    refine (hHi.const_mul (exp (|w| * |t|))).mono' (Measurable.aestronglyMeasurable ?_ |>.mul
      hHi.aestronglyMeasurable |>.congr (.of_forall fun x => (exp_add (w * b x) (H x)).symm))
      (.of_forall fun x => ?_)
    · fun_prop
    · rw [norm_of_nonneg (exp_pos _).le, ← exp_add]
      have h3 : |b x| = |t| := by rcases hbt x with h | h <;> simp [h]
      have h4 := le_abs_self (w * b x)
      rw [abs_mul, h3] at h4
      exact exp_le_exp.2 (by linarith)
  rw [← integral_add_compl hm hi, ← integral_const_mul, ← integral_const_mul]
  refine congrArg₂ _ (setIntegral_congr_fun hm fun x hx => ?_)
    (setIntegral_congr_fun hm.compl fun x hx => ?_)
  · rw [show b x = t from hx, exp_add]
  · rw [(hbt x).resolve_left hx, exp_add, mul_neg]

/-- **The increments of a symmetrized log-partition function.** Let `b` have the values `t` and
`-t`, and let `T` preserve `η`, change the sign of `b`, and change `H` by at most `2c`. Then the
increment of `ℓ u + ℓ (-u)` with `ℓ u = log ∫ exp (u b + H) dη` from `v` to `u`, `|v| ≤ |u|`, is at
least that of `log (1 + sinh² (t u) / cosh² c)`. -/
theorem log_one_add_sq_sinh_div_cosh_sub_le [NeZero η] (hT : MeasurePreserving T η η)
    (hb : Measurable b) (hbt : ∀ x, b x = t ∨ b x = -t) (hbT : ∀ x, b (T x) = -b x)
    (hHi : Integrable (fun x => exp (H x)) η) (hHT : ∀ x, |H (T x) - H x| ≤ 2 * c) {u v : ℝ}
    (huv : |v| ≤ |u|) :
    log (1 + (sinh (t * u) / cosh c) ^ 2) - log (1 + (sinh (t * v) / cosh c) ^ 2) ≤
      (log (∫ x, exp (u * b x + H x) ∂η) + log (∫ x, exp (-u * b x + H x) ∂η)) -
        (log (∫ x, exp (v * b x + H x) ∂η) + log (∫ x, exp (-v * b x + H x) ∂η)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hb0 (x : X) : b x = 0 := by simpa using hbt x
    simp [hb0]
  have hm : MeasurableSet {x | b x = t} := hb (measurableSet_singleton t)
  obtain ⟨hQP, hPQ⟩ := setIntegral_exp_compl_le hT hb hbt ht hbT hHi hHT
  set P := ∫ x in {x | b x = t}, exp (H x) ∂η
  set Q := ∫ x in {x | b x = t}ᶜ, exp (H x) ∂η
  have hP0 : 0 ≤ P := integral_nonneg fun _ => (exp_pos _).le
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => (exp_pos _).le
  have hsum : 0 < P + Q := by
    rw [integral_add_compl hm hHi]
    exact integral_exp_pos hHi
  have hP : 0 < P := by
    refine hP0.lt_of_ne fun h => ?_
    rw [← h] at hQP hsum
    linarith
  have hQ : 0 < Q := by
    refine hQ0.lt_of_ne fun h => ?_
    rw [← h] at hPQ hsum
    linarith
  have hZ := integral_exp_mul_add_eq hb hbt hHi
  have hprod (w : ℝ) : log (∫ x, exp (w * b x + H x) ∂η) + log (∫ x, exp (-w * b x + H x) ∂η) =
      log ((P + Q) ^ 2 + sinh (t * w) ^ 2 * (4 * (P * Q))) := by
    rw [hZ, hZ, ← log_mul (by positivity) (by positivity)]
    congr 1
    have h1 : exp (w * t) * exp (-(w * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [sinh_eq, neg_mul, neg_neg, mul_comm t w]
    linear_combination (P ^ 2 + Q ^ 2 + 2 * (P * Q)) * h1
  rw [hprod, hprod, div_pow, div_pow]
  refine log_one_add_div_sub_le (by positivity) (by positivity) (pow_pos (cosh_pos c) 2)
    (sq_nonneg _) (sq_sinh_mul_le t huv) (add_sq_le_mul_cosh_sq hPQ hQP)

end Deterministic

section Random

variable {X K : Type*} [MeasurableSpace X] [Fintype K] [DecidableEq K] {η : Measure X}
  [IsFiniteMeasure η] [NeZero η] {a : K → X → ℝ} {A : K → ℝ} {μ : K → Measure ℝ}
  [∀ k, IsProbabilityMeasure (μ k)] [∀ k, (μ k).IsNegInvariant]

omit [MeasurableSpace X] in
private lemma sum_update_mul_eq (g : K → ℝ) (k : K) (w : ℝ) (x : X) :
    ∑ j, update g k w j * a j x = w * a k x + ∑ j with j ≠ k, g j * a j x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), update_self, Finset.filter_ne']
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj)])

omit [NeZero η] in
private lemma integrable_exp_sum_filter {k : K} (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ x ∂η, |a k x| ≤ A k) (g : K → ℝ) :
    Integrable (fun x => exp (∑ j with j ≠ k, g j * a j x)) η := by
  simpa only [sum_update_mul_eq, zero_mul, zero_add] using
    integrable_exp_sum_mul_of_ae_abs_le ha hA (update g k 0)

omit [MeasurableSpace X] in
/-- The transformation changes only the terms with the sign `-1`. -/
private lemma abs_sum_comp_sub_le {k : K} {T : X → X} {s : K → ℤˣ}
    (haT : ∀ j x, a j (T x) = (s j : ℤ) * a j x) (hA : ∀ k x, |a k x| ≤ A k) (g : K → ℝ) (x : X) :
    |∑ j with j ≠ k, g j * a j (T x) - ∑ j with j ≠ k, g j * a j x| ≤
      2 * ∑ j with j ≠ k ∧ s j = -1, |g j| * A j := by
  rw [← Finset.sum_sub_distrib, ← Finset.filter_filter, Finset.mul_sum,
    Finset.sum_filter fun j => s j = -1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rcases Int.units_eq_one_or (s j) with h | h
  · simp [haT, h]
  · rw [ite_eq_left h, haT, h]
    calc |g j * (((-1 : ℤˣ) : ℤ) * a j x) - g j * a j x| = 2 * (|g j| * |a j x|) := by
          rw [← abs_mul, ← abs_two, ← abs_mul, ← abs_neg]
          congr 1
          push_cast
          ring
      _ ≤ _ := by gcongr; exact hA j x

omit [NeZero η] in
/-- The mean of the log-partition function given one coefficient is an even function. -/
private lemma integral_log_integral_exp_update_neg (ha : ∀ k, Measurable (a k)) {k : K} {T : X → X}
    (hT : MeasurePreserving T η η) {s : K → ℤˣ} (hs : s k = -1)
    (haT : ∀ j x, a j (T x) = (s j : ℤ) * a j x) (hA : ∀ k x, |a k x| ≤ A k) (u : ℝ) :
    ∫ g, log (∫ x, exp (∑ j, update g k (-u) j * a j x) ∂η) ∂Measure.pi μ =
      ∫ g, log (∫ x, exp (∑ j, update g k u j * a j x) ∂η) ∂Measure.pi μ := by
  have hcont := continuous_log_integral_exp_sum_mul (η := η)
    (fun k => (ha k).aestronglyMeasurable) fun k => ae_of_all _ (hA k)
  have hL (g : K → ℝ) : ∫ x, exp (∑ j, (s j : ℤ) • g j * a j x) ∂η =
      ∫ x, exp (∑ j, g j * a j x) ∂η := by
    rw [← hT.integral_comp_of_aestronglyMeasurable (g := fun x => exp (∑ j, g j * a j x))
      (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (.of_forall fun x => congrArg exp (Finset.sum_congr rfl fun j _ => ?_))
    rw [haT, zsmul_eq_mul]
    ring
  have hc : Continuous fun g : K → ℝ =>
      log (∫ x, exp (∑ j, update g k (-u) j * a j x) ∂η) :=
    hcont.comp (by fun_prop : Continuous fun g : K → ℝ => update g k (-u))
  rw [← (measurePreserving_units_zsmul_pi μ s).integral_comp_of_aestronglyMeasurable
    hc.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun g => congrArg log ?_)
  rw [← hL (update g k u)]
  refine integral_congr_ae (.of_forall fun x => congrArg exp (Finset.sum_congr rfl fun j _ => ?_))
  rcases eq_or_ne j k with rfl | hj
  · simp [hs]
  · simp [hj]

/-- The bound for one coefficient `k`: the increments of the mean given `g k = u`. -/
private lemma mul_log_sub_le_integral_sub (ha : ∀ k, Measurable (a k)) (hA : ∀ k x, |a k x| ≤ A k)
    (hμ : ∀ k, Integrable (fun x => x) (μ k)) {k : K} {t : ℝ} (hat : ∀ x, a k x = t ∨ a k x = -t)
    {T : X → X} (hT : MeasurePreserving T η η) {s : K → ℤˣ} (hs : s k = -1)
    (haT : ∀ j x, a j (T x) = (s j : ℤ) * a j x) {c p : ℝ}
    (hp : p ≤ (Measure.pi μ).real {g | ∑ j with j ≠ k ∧ s j = -1, |g j| * A j ≤ c}) {u v : ℝ}
    (huv : |v| ≤ |u|) :
    p * (log (1 + (sinh (t * u) / cosh c) ^ 2) - log (1 + (sinh (t * v) / cosh c) ^ 2)) ≤
      2 * (∫ g, log (∫ x, exp (∑ j, update g k u j * a j x) ∂η) ∂Measure.pi μ -
        ∫ g, log (∫ x, exp (∑ j, update g k v j * a j x) ∂η) ∂Measure.pi μ) := by
  let L (g : K → ℝ) : ℝ := log (∫ x, exp (∑ j, g j * a j x) ∂η)
  let ψ (c w : ℝ) : ℝ := log (1 + (sinh (t * w) / cosh c) ^ 2)
  have hψ (c : ℝ) : 0 ≤ ψ c u - ψ c v := sub_nonneg.2 (log_one_add_sq_sinh_div_le t c huv)
  have ham (k : K) : AEStronglyMeasurable (a k) η := (ha k).aestronglyMeasurable
  have hAe (k : K) : ∀ᵐ x ∂η, |a k x| ≤ A k := ae_of_all _ (hA k)
  have hi (w : ℝ) : Integrable (fun g => L (update g k w)) (Measure.pi μ) := by
    have h1 : Integrable (fun g : K → ℝ => |w - g k| * A k) (Measure.pi μ) :=
      (((integrable_const w).sub (integrable_comp_eval (μ := μ) (i := k) (hμ k))).abs).mul_const _
    refine ((integrable_log_integral_exp_sum_mul ham hAe hμ).abs.add h1).mono'
      ((continuous_log_integral_exp_sum_mul ham hAe).comp
        (by fun_prop : Continuous fun g : K → ℝ => update g k w)).aestronglyMeasurable
      (.of_forall fun g => ?_)
    have h2 := abs_log_integral_exp_sum_mul_sub_le ham hAe (update g k w) g
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), update_self] at h2
    have h3 := abs_sub_abs_le_abs_sub (L (update g k w)) (L g)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  -- The pointwise bound.
  have hpt (g : K → ℝ) : {g : K → ℝ | ∑ j with j ≠ k ∧ s j = -1, |g j| * A j ≤ c}.indicator
      (fun _ => ψ c u - ψ c v) g ≤ L (update g k u) + L (update g k (-u)) -
        (L (update g k v) + L (update g k (-v))) := by
    have h1 (c : ℝ) (hc : ∑ j with j ≠ k ∧ s j = -1, |g j| * A j ≤ c) :
        ψ c u - ψ c v ≤ L (update g k u) + L (update g k (-u)) -
          (L (update g k v) + L (update g k (-v))) := by
      simp only [L, sum_update_mul_eq]
      exact log_one_add_sq_sinh_div_cosh_sub_le hT (ha k) hat (by simp [haT, hs])
        (integrable_exp_sum_filter ham hAe g)
        (fun x => (abs_sum_comp_sub_le haT hA g x).trans (by linarith)) huv
    by_cases hg : g ∈ {g : K → ℝ | ∑ j with j ≠ k ∧ s j = -1, |g j| * A j ≤ c}
    · rw [Set.indicator_of_mem hg]
      exact h1 c hg
    · rw [Set.indicator_of_notMem hg]
      exact (hψ _).trans (h1 _ le_rfl)
  have hS : MeasurableSet {g : K → ℝ | ∑ j with j ≠ k ∧ s j = -1, |g j| * A j ≤ c} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := integral_mono ((integrable_const (ψ c u - ψ c v)).indicator hS)
    (((hi u).add (hi (-u))).sub ((hi v).add (hi (-v)))) hpt
  rw [integral_sub' ((hi u).add (hi (-u))) ((hi v).add (hi (-v))), integral_add' (hi u) (hi (-u)),
    integral_add' (hi v) (hi (-v)), integral_indicator_const _ hS] at h
  have h1 := integral_log_integral_exp_update_neg (μ := μ) ha hT hs haT hA u
  have h2 := integral_log_integral_exp_update_neg (μ := μ) ha hT hs haT hA v
  have h3 := mul_le_mul_of_nonneg_right hp (hψ c)
  simp only [L, h1, h2, smul_eq_mul] at h
  linarith

/-- **A lower bound for the variance of a log-partition function** with independent symmetric
coefficients `g k`. For every `k` let `a k` have the values `t k` and `-t k`, and let `T k` be a
transformation that preserves `η`, changes the sign of `a k`, and multiplies `a j` by the sign
`s k j`. Let `p k ≥ 0` be at most the probability that `∑ |g j| A j`, over all `j ≠ k` with
`s k j = -1`, is at most `c k`. Then the variance is at least
`∑ₖ (p k / 2)² Var (log (1 + sinh² (t k g k) / cosh² (c k)))`. -/
theorem sum_variance_le_variance_log_integral_exp_sum_mul (ha : ∀ k, Measurable (a k))
    (hA : ∀ k x, |a k x| ≤ A k) (hμ : ∀ k, MemLp (fun x => x) 2 (μ k)) {t : K → ℝ}
    (hat : ∀ k x, a k x = t k ∨ a k x = -t k) {T : K → X → X}
    (hT : ∀ k, MeasurePreserving (T k) η η) {s : K → K → ℤˣ} (hs : ∀ k, s k k = -1)
    (haT : ∀ k j x, a j (T k x) = (s k j : ℤ) * a j x) {c p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp : ∀ k, p k ≤
      (Measure.pi μ).real {g | ∑ j with j ≠ k ∧ s k j = -1, |g j| * A j ≤ c k}) :
    ∑ k, (p k / 2) ^ 2 * Var[fun u => log (1 + (sinh (t k * u) / cosh (c k)) ^ 2); μ k] ≤
      Var[fun g : K → ℝ => log (∫ x, exp (∑ k, g k * a k x) ∂η); Measure.pi μ] := by
  have hL := (memLp_and_variance_log_integral_exp_sum_mul_le (fun k => (ha k).aestronglyMeasurable)
    (fun k => ae_of_all η (hA k)) hμ).1
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_variance_integral_update_le hL)
  have hφ : MemLp (fun u => ∫ g, log (∫ x, exp (∑ j, update g k u j * a j x) ∂η) ∂Measure.pi μ) 2
      (μ k) :=
    (ae_memLp_two_and_memLp_two_integral_prod_right (hL.comp_measurePreserving
      ((TauCeti.measurePreserving_update_prod_pi μ k).comp Measure.measurePreserving_swap))).2
  have hk (u v : ℝ) := mul_log_sub_le_integral_sub (u := u) (v := v) ha hA
    (fun k => (hμ k).integrable one_le_two) (hat k) (hT k) (hs k) (haT k) (hp k)
  rw [← variance_const_mul]
  refine ENNReal.toReal_mono hφ.evariance_ne_top ?_
  refine (evariance_le_mul_evariance_of_abs_sub_le (K := 1) (by fun_prop)
    hφ.aestronglyMeasurable.aemeasurable fun u v => ?_).trans_eq (by simp)
  simp only [NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg (hp0 k) zero_le_two)]
  rcases le_total |v| |u| with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (log_one_add_sq_sinh_div_le _ _ h))]
    exact le_trans (by linarith [hk u v h]) (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (∫ _, _ ∂_),
      abs_of_nonneg (sub_nonneg.2 (log_one_add_sq_sinh_div_le _ _ h))]
    exact le_trans (by linarith [hk v u h]) (le_abs_self _)

end Random

end ProbabilityTheory
