/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Quantile
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import LeanMachineLearning.ForMathlib.Probability.MartingaleLogSobolev
import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import LeanMachineLearning.ForMathlib.Probability.Moments.VarianceLevelSets
import LeanMachineLearning.ForMathlib.Probability.QuantileLevels
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint

/-!
# The spacing of the quantiles of a function of independent variables

Let `f` be a function on a product of finite probability spaces whose factors satisfy the
logarithmic Sobolev inequality `α Ent (g²) ≤ Var g` with `0 < α ≤ 1 / 2`. Let `v` be a bound for the
sum over the coordinates of the mean squared drops of `f` when one coordinate is resampled. If
`f > a` has probability at most `q ≤ 1 / 2` and `f ≥ b` has probability at least `δ`, then
`α δ (b - a)² log (1 / q) ≤ 4 v q`. So for `δ = q / 2` the distance between the quantiles of the
levels `1 - q` and `1 - q / 2` is at most of the order `√(v / log (1 / q))`, as for a normal
variable with variance `v`. The Efron–Stein inequality only gives the order `√v`.

The proof applies the improved Poincaré inequality of
`ProbabilityTheory.mul_variance_mul_log_le_sum_integral_sq` to `max (min f b) a`. This function
drops only at the points where `f > a`. If the rises of `f` are bounded instead of the drops, the
same argument applies to the negative of this function.

## Main results

* `ProbabilityTheory.mul_mul_sq_sub_mul_log_inv_le`: the inequality for two levels.
* `ProbabilityTheory.mul_mul_sq_sub_mul_log_inv_le_of_rise`: the same for bounded rises.
* `ProbabilityTheory.quantile_sub_quantile_le_sqrt`: the inequality for quantiles.
* `ProbabilityTheory.quantile_sub_quantile_le_sqrt_of_le_comp`: drops that are bounded by a function
  of the value.
* `ProbabilityTheory.quantile_sub_quantile_le_add_sqrt_of_rise`: bounded rises.
* `ProbabilityTheory.quantile_sub_quantile_two_pow_le_sqrt`: functions of independent signs.

## Implementation notes

In the book the function depends on independent signs, `q = 2⁻ᵏ` and the constant is `4`. The last
step of the proof there claims that `y log y ≤ 2 ^ (k - 1)` implies `y ≤ 2 ^ k / k`. This is false
for `2 ≤ k ≤ 13`, see `ProbabilityTheory.exists_mul_log_le_and_lt`. The sharper lower bound for the
variance in `ProbabilityTheory.measureReal_mul_measureReal_mul_sq_sub_le` repairs the proof and
gives the constant `√12`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 9.8, Exercises 9.4 and 9.5.
-/

public section

open Finset Function MeasureTheory
open Real (log)

namespace ProbabilityTheory

/-- **A gap in the book**: `y log y ≤ 2 ^ (k - 1)` does not imply `y ≤ 2 ^ k / k`. -/
theorem exists_mul_log_le_and_lt :
    ∃ y : ℝ, y * log y ≤ 2 ^ (2 - 1) ∧ (2 : ℝ) ^ 2 / 2 < y := by
  refine ⟨9 / 4, ?_, by norm_num⟩
  have h : log (9 / 4) = log 2 + log (9 / 8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  have h2 := Real.log_two_lt_d9
  rw [h]
  norm_num at h1 h2 ⊢
  linarith

/-- The computation with real numbers at the end of the proof. -/
private theorem mul_mul_mul_log_inv_le_of_mul_log_le {α δ D v q P V : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1 / 2) (hv : 0 < v) (hP : 0 < P) (hPq : P ≤ q) (hq : q < 1)
    (hV : δ * D / 2 ≤ V) (h : α * (V * log (V / (4 * v * P ^ 2))) ≤ v * P) :
    α * δ * D * log q⁻¹ ≤ 4 * v * q := by
  have hq0 : 0 < q := hP.trans_le hPq
  obtain ⟨L, hL⟩ : ∃ L, L = log q⁻¹ := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ Real.log_pos ((one_lt_inv₀ hq0).2 hq)
  rw [← hL]
  by_contra! hlt
  have h1 : 2 * (v * q) < α * L * V := by
    have := mul_le_mul_of_nonneg_left hV (mul_pos hα hL0).le
    linarith
  have hV0 : 0 < V := pos_of_mul_pos_right ((by positivity : 0 < 2 * (v * q)).trans h1)
    (by positivity)
  have h2 : 4 * (v * q) < L * V := by
    have := mul_le_mul_of_nonneg_right hα' (mul_pos hL0 hV0).le
    linarith
  have h3 : (q * L)⁻¹ ≤ V / (4 * v * P ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (4 * v * P ^ 2) ≤ 4 * v * q ^ 2 := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP.le hPq 2) (by positivity)
      _ = q * (4 * (v * q)) := by ring
      _ ≤ q * (L * V) := mul_le_mul_of_nonneg_left h2.le hq0.le
      _ = V * (q * L) := by ring
  have h4 : L / 2 ≤ log (V / (4 * v * P ^ 2)) := by
    refine le_trans ?_ (Real.log_le_log (by positivity) h3)
    have h5 := Real.log_le_sub_one_of_pos (half_pos hL0)
    rw [Real.log_div hL0.ne' two_ne_zero] at h5
    rw [mul_inv, Real.log_mul (by positivity) (by positivity), ← hL, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  have h6 : v * q < v * P := by
    calc v * q < α * (V * (L / 2)) := by linarith
      _ ≤ α * (V * log (V / (4 * v * P ^ 2))) := by gcongr
      _ ≤ v * P := h
  exact (lt_of_mul_lt_mul_left h6 hv.le).not_ge hPq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]

/-- The improved Poincaré inequality for a function `g` which drops only on a set `S`. -/
private theorem mul_variance_mul_log_le_of_drop {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {g : (∀ i, T i) → ℝ} {S : Set (∀ i, T i)} {v : ℝ}
    (hS : ∀ x ∉ S, ∀ i t, g x ≤ g (update x i t))
    (hv : ∀ x ∈ S, ∑ i, ∫ t, max (g x - g (update x i t)) 0 ^ 2 ∂π i ≤ v) :
    α * (Var[g; Measure.pi π] *
        log (Var[g; Measure.pi π] / (4 * v * (Measure.pi π).real S ^ 2))) ≤
      v * (Measure.pi π).real S := by
  set P := (Measure.pi π).real S
  set e : ι → ℝ := fun i ↦ ∫ x, ∫ t, max (g x - g (update x i t)) 0 ^ 2 ∂π i ∂Measure.pi π with he
  have hsum : ∑ i, e i ≤ v * P := by
    rw [he, ← integral_finsetSum _ fun i _ ↦ Integrable.of_finite]
    have h1 : ∫ x, S.indicator (fun _ ↦ v) x ∂Measure.pi π = v * P := by
      rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
    by_cases hx : x ∈ S
    · simpa [hx] using hv x hx
    · simp [hx, fun i t ↦ max_eq_right (sub_nonpos.2 (hS x hx i t))]
  have habs (i : ι) : (∫ x, |g x - ∫ t, g (update x i t) ∂π i| ∂Measure.pi π) ^ 2 ≤
      4 * (P * e i) := by
    set u : (∀ i, T i) → ℝ := fun x ↦ ∫ t, max (g x - g (update x i t)) 0 ∂π i
    have hu0 (x) : 0 ≤ u x := integral_nonneg fun t ↦ le_max_right _ _
    have h1 : ∫ x, |g x - ∫ t, g (update x i t) ∂π i| ∂Measure.pi π ≤
        2 * ∫ x, u x ∂Measure.pi π := by
      rw [← integral_integral_abs_sub_update]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
      have h2 : g x - ∫ t, g (update x i t) ∂π i = ∫ t, (g x - g (update x i t)) ∂π i := by
        rw [integral_sub Integrable.of_finite Integrable.of_finite]
        simp
      rw [h2]
      exact abs_integral_le_integral_abs
    have h3 : (∫ x, u x ∂Measure.pi π) ^ 2 ≤ P * e i := by
      refine (sq_integral_le_measureReal_ne_zero_mul_integral_sq .of_discrete).trans ?_
      refine mul_le_mul (measureReal_mono fun x hx ↦ ?_) ?_
        (integral_nonneg fun x ↦ sq_nonneg _) measureReal_nonneg
      · by_contra hxS
        exact hx (by simp [u, fun t ↦ max_eq_right (sub_nonpos.2 (hS x hxS i t))])
      · refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
        have h4 := variance_nonneg (fun t ↦ max (g x - g (update x i t)) 0) (π i)
        rw [variance_eq_sub .of_discrete] at h4
        exact sub_nonneg.1 h4
    calc _ ≤ (2 * ∫ x, u x ∂Measure.pi π) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg fun x ↦ abs_nonneg _) h1 2
      _ = 4 * (∫ x, u x ∂Measure.pi π) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine (mul_variance_mul_log_le_sum_integral_sq π hα h g (b := 4 * v * P ^ 2) ?_).trans ?_
  · calc _ ≤ ∑ i, 4 * (P * e i) := sum_le_sum fun i _ ↦ habs i
      _ = 4 * P * ∑ i, e i := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ 4 * P * (v * P) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  · refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ ?_) hsum
    simpa only [coordAverage_apply] using integral_sub_coordAverage_sq_eq_integral_sq_max π i g

omit [DecidableEq ι] in
/-- The variance of the function `f` cut off at the levels `a` and `b`. -/
private theorem le_variance_max_min {f : (∀ i, T i) → ℝ} {a b δ : ℝ} (hab : a < b)
    (hδ : 0 ≤ δ) (ha : (Measure.pi π).real {x | a < f x} ≤ 1 / 2)
    (hb : δ ≤ (Measure.pi π).real {x | b ≤ f x}) :
    δ * (b - a) ^ 2 / 2 ≤ Var[fun x ↦ max (min (f x) b) a; Measure.pi π] := by
  have hc : 1 / 2 ≤ (Measure.pi π).real {x | f x ≤ a} := by
    have h : {x | f x ≤ a} = {x | a < f x}ᶜ := by
      ext x
      simp
    rw [h, probReal_compl_eq_one_sub .of_discrete]
    linarith
  calc δ * (b - a) ^ 2 / 2 = 1 / 2 * δ * (b - a) ^ 2 := by ring
    _ ≤ _ := by gcongr
    _ ≤ _ := measureReal_mul_measureReal_mul_sq_sub_le_variance_max_min .of_discrete hab

/-- The common part of the proofs for drops and for rises: a function `g` which drops only on a set
`S` of probability at most `q`. -/
private theorem mul_mul_mul_log_inv_le_of_drop {α : ℝ} (hα : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {g : (∀ i, T i) → ℝ} {S : Set (∀ i, T i)} {v q δ D : ℝ} (hv0 : 0 ≤ v) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hS : ∀ x ∉ S, ∀ i t, g x ≤ g (update x i t))
    (hv : ∀ x ∈ S, ∑ i, ∫ t, max (g x - g (update x i t)) 0 ^ 2 ∂π i ≤ v)
    (hP : 0 < (Measure.pi π).real S) (hPq : (Measure.pi π).real S ≤ q) (hq : q < 1)
    (hV : δ * D / 2 ≤ Var[g; Measure.pi π]) :
    α * δ * D * log q⁻¹ ≤ 4 * v * q := by
  have hq0 : 0 < q := hP.trans_le hPq
  have hL : 0 ≤ log q⁻¹ := Real.log_nonneg ((one_le_inv₀ hq0).2 hq.le)
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [mul_assoc, mul_assoc]
    exact (mul_nonpos_of_nonpos_of_nonneg hα0 (by positivity)).trans (by positivity)
  -- the bound `v` may be zero, so it is replaced by `v + ε`
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h2 := mul_mul_mul_log_inv_le_of_mul_log_le hα0 hα (v := v + ε / (4 * q)) (by positivity) hP
    hPq hq hV (mul_variance_mul_log_le_of_drop π hα0.le h hS fun x hx ↦
      (hv x hx).trans (le_add_of_nonneg_right (by positivity)))
  refine h2.trans_eq ?_
  field_simp

/-- **Two upper levels of a function of independent variables are close** (Boucheron, Lugosi and
Massart, derivation of Theorem 9.8 and Exercise 9.5, there for independent signs). Let every factor
satisfy the logarithmic Sobolev inequality with constant `α ≤ 1 / 2`. Let `v` bound the sum of the
mean squared drops of `f` under resampling, at the points where `f > a` and where one change of a
coordinate can lead below `b`. If `ℙ (f > a) ≤ q ≤ 1 / 2` and `ℙ (f ≥ b) ≥ δ > 0`, then
`α δ (b - a)² log (1 / q) ≤ 4 v q`. -/
theorem mul_mul_sq_sub_mul_log_inv_le {α : ℝ} (hα : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {f : (∀ i, T i) → ℝ} {a b v q δ : ℝ} (hab : a < b) (hv0 : 0 ≤ v)
    (hv : ∀ x, a < f x → (∃ i t, f (update x i t) < b) →
      ∑ i, ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i ≤ v)
    (hδ : 0 < δ) (hq : q ≤ 1 / 2) (ha : (Measure.pi π).real {x | a < f x} ≤ q)
    (hb : δ ≤ (Measure.pi π).real {x | b ≤ f x}) :
    α * δ * (b - a) ^ 2 * log q⁻¹ ≤ 4 * v * q := by
  refine mul_mul_mul_log_inv_le_of_drop π hα h (g := fun x ↦ max (min (f x) b) a)
    (S := {x | a < f x}) hv0 hδ.le (sq_nonneg _) (fun x hx i t ↦
      (max_le ((min_le_left _ _).trans (not_lt.1 hx)) le_rfl).trans (le_max_right _ _))
    (fun x hx ↦ ?_) ((hδ.trans_le hb).trans_le (measureReal_mono fun x hx ↦ hab.trans_le hx)) ha
    (by linarith) (le_variance_max_min π hab hδ.le (ha.trans hq) hb)
  by_cases hx' : ∃ i t, f (update x i t) < b
  · exact (sum_le_sum fun i _ ↦ integral_mono Integrable.of_finite Integrable.of_finite
      fun t ↦ pow_le_pow_left₀ (le_max_right _ _)
        (max_max_min_sub_max_min_zero_le b a _ _) 2).trans (hv x hx hx')
  · push Not at hx'
    refine le_of_eq_of_le (sum_eq_zero fun i _ ↦ ?_) hv0
    have h1 (t : T i) : max (max (min (f x) b) a - max (min (f (update x i t)) b) a) 0 = 0 := by
      rw [min_eq_right (hx' i t)]
      exact max_eq_right (sub_nonpos.2 (max_le_max_right a (min_le_right _ _)))
    simp [h1]

/-- **Two upper levels of a function with small rises** (Boucheron, Lugosi and Massart,
Exercise 9.4, there for independent signs). Let `f` rise by at most `B` if one coordinate is
changed, and let `v` bound the sum of the mean squared rises of `f` under resampling, at the points
where `a - B < f < b`. If `ℙ (f > a - B) ≤ q ≤ 1 / 2` and `ℙ (f ≥ b) ≥ δ > 0`, then
`α δ (b - a)² log (1 / q) ≤ 4 v q`. -/
theorem mul_mul_sq_sub_mul_log_inv_le_of_rise {α : ℝ} (hα : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {f : (∀ i, T i) → ℝ} {a b v q δ B : ℝ} (hab : a < b) (hv0 : 0 ≤ v) (hB0 : 0 ≤ B)
    (hB : ∀ x i t, f (update x i t) ≤ f x + B)
    (hv : ∀ x, a - B < f x → f x < b →
      ∑ i, ∫ t, max (f (update x i t) - f x) 0 ^ 2 ∂π i ≤ v)
    (hδ : 0 < δ) (hq : q ≤ 1 / 2) (ha : (Measure.pi π).real {x | a - B < f x} ≤ q)
    (hb : δ ≤ (Measure.pi π).real {x | b ≤ f x}) :
    α * δ * (b - a) ^ 2 * log q⁻¹ ≤ 4 * v * q := by
  have ha' : (Measure.pi π).real {x | a < f x} ≤ 1 / 2 :=
    (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦
      (sub_le_self a hB0).trans_lt hx)).trans (ha.trans hq)
  refine mul_mul_mul_log_inv_le_of_drop π hα h (g := fun x ↦ -max (min (f x) b) a)
    (S := {x | a - B < f x}) hv0 hδ.le (sq_nonneg _) (fun x hx i t ↦ ?_) (fun x hx ↦ ?_)
    ((hδ.trans_le hb).trans_le (measureReal_mono fun x hx ↦
      (sub_le_self a hB0).trans_lt (hab.trans_le hx))) ha (by linarith) ?_
  · have h1 : f (update x i t) ≤ a := (hB x i t).trans (le_sub_iff_add_le.1 (not_lt.1 hx))
    exact neg_le_neg ((max_le ((min_le_left _ _).trans h1) le_rfl).trans (le_max_right _ _))
  · simp only [neg_sub_neg]
    rcases lt_or_ge (f x) b with hx' | hx'
    · exact (sum_le_sum fun i _ ↦ integral_mono Integrable.of_finite Integrable.of_finite
        fun t ↦ pow_le_pow_left₀ (le_max_right _ _)
          (max_max_min_sub_max_min_zero_le b a _ _) 2).trans (hv x hx hx')
    · refine le_of_eq_of_le (sum_eq_zero fun i _ ↦ ?_) hv0
      have h1 (t : T i) : max (max (min (f (update x i t)) b) a - max (min (f x) b) a) 0 = 0 := by
        rw [min_eq_right hx']
        exact max_eq_right (sub_nonpos.2 (max_le_max_right a (min_le_right _ _)))
      simp [h1]
  · rw [variance_fun_neg]
    exact le_variance_max_min π hab hδ.le ha' hb

/-- From the inequality for two levels to the distance of two quantiles. -/
private theorem sub_le_sqrt_of_mul_mul_sq_sub_le {α a b v q δ : ℝ} (hα0 : 0 < α) (hδ : 0 < δ)
    (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (h : a < b → α * δ * (b - a) ^ 2 * log q⁻¹ ≤ 4 * max v 0 * q) :
    b - a ≤ √(4 * v * q / (α * δ * log q⁻¹)) := by
  rcases le_or_gt b a with hba | hab
  · exact (sub_nonpos.2 hba).trans (Real.sqrt_nonneg _)
  have hL : 0 < log q⁻¹ := Real.log_pos ((one_lt_inv₀ hq0).2 (by linarith))
  have h1 := h hab
  rcases le_or_gt v 0 with hv | hv
  · rw [max_eq_right hv] at h1
    have : 0 < α * δ * (b - a) ^ 2 * log q⁻¹ := by have := sub_pos.2 hab; positivity
    linarith
  · rw [max_eq_left hv.le] at h1
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 ?_)
    linarith

/-- **The spacing of the quantiles of a function of independent variables** (Boucheron, Lugosi and
Massart, Theorem 9.8, there for independent signs, `q = 2⁻ᵏ` and `δ = q / 2`). The hypotheses are
those of `mul_mul_sq_sub_mul_log_inv_le`. -/
theorem quantile_sub_quantile_le_sqrt {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {f : (∀ i, T i) → ℝ} {v q δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (hv : ∀ x, ((Measure.pi π).map f).quantile (1 - q) < f x →
      (∃ i t, f (update x i t) < ((Measure.pi π).map f).quantile (1 - δ)) →
      ∑ i, ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i ≤ v) :
    ((Measure.pi π).map f).quantile (1 - δ) - ((Measure.pi π).map f).quantile (1 - q) ≤
      √(4 * v * q / (α * δ * log q⁻¹)) := by
  have hf : Measurable f := .of_discrete
  refine sub_le_sqrt_of_mul_mul_sq_sub_le hα0 hδ hq0 hq fun hab ↦
    mul_mul_sq_sub_mul_log_inv_le π hα h hab (le_max_right v 0)
      (fun x hx hx' ↦ (hv x hx hx').trans (le_max_left _ _)) hδ hq
      ((measureReal_quantile_map_lt_le hf.aemeasurable (by linarith)).trans_eq (sub_sub_cancel _ _))
      ((sub_sub_cancel _ _).symm.trans_le
        (one_sub_le_measureReal_quantile_map_le hf.aemeasurable (by linarith)))

/-- **The spacing of the quantiles for self-bounded drops** (Boucheron, Lugosi and Massart,
Exercise 9.5, there for independent signs): let `f` drop by at most `B` if one coordinate is
changed, and let the sum of the mean squared drops at `x` be at most `φ (f x)` for a nondecreasing
function `φ`. Then the distance of two upper quantiles is bounded with the value of `φ` at the
larger quantile plus `B`. -/
theorem quantile_sub_quantile_le_sqrt_of_le_comp {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {f : (∀ i, T i) → ℝ} {φ : ℝ → ℝ} {q δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 < q)
    (hq : q ≤ 1 / 2) (hφ : Monotone φ) (hB : ∀ x i t, f x - f (update x i t) ≤ B)
    (hv : ∀ x, ∑ i, ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i ≤ φ (f x)) :
    ((Measure.pi π).map f).quantile (1 - δ) - ((Measure.pi π).map f).quantile (1 - q) ≤
      √(4 * φ (((Measure.pi π).map f).quantile (1 - δ) + B) * q / (α * δ * log q⁻¹)) :=
  quantile_sub_quantile_le_sqrt π hα0 hα h hδ hδ1 hq0 hq fun x _ ⟨i, t, hit⟩ ↦
    (hv x).trans (hφ (by linarith [hB x i t]))

/-- **The spacing of the quantiles of a function with small rises** (Boucheron, Lugosi and Massart,
Exercise 9.4, there for independent signs): if `f` rises by at most `B` when one coordinate is
changed, and if the sum of the mean squared rises is at most `v`, then the distance of two upper
quantiles is at most `B` plus the bound of `quantile_sub_quantile_le_sqrt`. -/
theorem quantile_sub_quantile_le_add_sqrt_of_rise {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    {f : (∀ i, T i) → ℝ} {v q δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (hB0 : 0 ≤ B) (hB : ∀ x i t, f (update x i t) ≤ f x + B)
    (hv : ∀ x, ((Measure.pi π).map f).quantile (1 - q) < f x →
      f x < ((Measure.pi π).map f).quantile (1 - δ) →
      ∑ i, ∫ t, max (f (update x i t) - f x) 0 ^ 2 ∂π i ≤ v) :
    ((Measure.pi π).map f).quantile (1 - δ) - ((Measure.pi π).map f).quantile (1 - q) ≤
      B + √(4 * v * q / (α * δ * log q⁻¹)) := by
  have hf : Measurable f := .of_discrete
  have key := sub_le_sqrt_of_mul_mul_sq_sub_le (v := v)
    (a := ((Measure.pi π).map f).quantile (1 - q) + B)
    (b := ((Measure.pi π).map f).quantile (1 - δ)) hα0 hδ hq0 hq fun hab ↦
    mul_mul_sq_sub_mul_log_inv_le_of_rise π hα h hab (le_max_right v 0) hB0 hB
      (fun x hx hx' ↦ (hv x (by rwa [add_sub_cancel_right] at hx) hx').trans (le_max_left _ _))
      hδ hq (by
        rw [add_sub_cancel_right]
        exact (measureReal_quantile_map_lt_le hf.aemeasurable (by linarith)).trans_eq
          (sub_sub_cancel _ _))
      ((sub_sub_cancel _ _).symm.trans_le
        (one_sub_le_measureReal_quantile_map_le hf.aemeasurable (by linarith)))
  linarith

omit [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)] in
/-- **The spacing of the quantiles of a function of independent signs** (Boucheron, Lugosi and
Massart, Theorem 9.8, there with `4 √(v / k)`): if the sum of the squared drops of `f` when one sign
is changed is at most `v`, then the quantiles of the levels `1 - 2⁻ᵏ` and `1 - 2⁻⁽ᵏ⁺¹⁾` have a
distance of at most `√(12 v / k)`. -/
theorem quantile_sub_quantile_two_pow_le_sqrt (π : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)] (hπ : ∀ i, (π i).real {true} = 1 / 2)
    {f : (ι → Bool) → ℝ} {v : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hv : ∀ x, ((Measure.pi π).map f).quantile (1 - (2 ^ k)⁻¹) < f x →
      ∑ i, max (f x - f (update x i (!x i))) 0 ^ 2 ≤ v) :
    ((Measure.pi π).map f).quantile (1 - (2 ^ (k + 1))⁻¹) -
      ((Measure.pi π).map f).quantile (1 - (2 ^ k)⁻¹) ≤ √(12 * v / k) := by
  have hπ' (i) : (π i).real {false} = 1 / 2 := by
    have := probReal_singleton_true_eq_one_sub (μ := π i)
    linarith [hπ i]
  have hlog (i) (g : Bool → ℝ) : 1 / 2 * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i] := by
    simpa [hπ', Real.twoPointConstant_half] using
      (π i).twoPointConstant_mul_entropy_sq_le_variance g
  have hdrop (x) (i) : ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i =
      max (f x - f (update x i (!x i))) 0 ^ 2 / 2 := by
    simp [integral_update_bool_eq_half_add (hπ i) (fun y ↦ max (f x - f y) 0 ^ 2)]
  have hk0 : (0 : ℝ) < k := mod_cast Nat.pos_of_ne_zero hk
  have hq : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (le_self_pow₀ one_le_two hk)
  have h := quantile_sub_quantile_le_sqrt π (f := f) (v := v / 2) (δ := (2 ^ k)⁻¹ / 2)
    one_half_pos le_rfl hlog (by positivity) (by linarith) (by positivity) hq fun x hx _ ↦ by
      simp only [hdrop, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hv x hx) zero_le_two
  rw [show ((2 : ℝ) ^ k)⁻¹ / 2 = (2 ^ (k + 1))⁻¹ by rw [pow_succ, mul_inv, div_eq_mul_inv],
    inv_inv, Real.log_pow] at h
  have hk2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hcancel : 4 * (v / 2) * ((2 : ℝ) ^ k)⁻¹ / (1 / 2 * (2 ^ (k + 1))⁻¹ * (k * log 2)) =
      8 * (v / 2) / (1 / 2 * (k * log 2)) := by
    have := Real.log_pos one_lt_two
    field_simp
    ring
  rw [hcancel] at h
  refine h.trans ?_
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [Real.sqrt_eq_zero_of_nonpos]
    · exact Real.sqrt_nonneg _
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg one_half_pos.le (mul_nonneg hk0.le (Real.log_nonneg one_le_two)))
  · refine Real.sqrt_le_sqrt ?_
    have hl := Real.log_two_gt_d9
    rw [div_le_div_iff₀ (by positivity) hk0]
    have h1 : 8 ≤ 12 * log 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hv0 hk0).le
    linarith

end ProbabilityTheory
