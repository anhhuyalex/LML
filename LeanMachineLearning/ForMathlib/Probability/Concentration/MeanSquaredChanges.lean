/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import LeanMachineLearning.ForMathlib.Probability.Concentration.MeanSquaredDrops
import LeanMachineLearning.ForMathlib.Probability.MartingaleLogSobolev
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Functions with small mean squared changes

Let `f` be a function on a product of finite probability spaces whose factors satisfy the
logarithmic Sobolev inequality `α Ent (g²) ≤ Var g`. Suppose that at every point the sum over the
coordinates of the mean squared changes of `f`, when one coordinate is resampled, is at most `v`.
Then both tails of `f` are those of a normal variable with the variance `v / (4 α)`. If only the
drops of `f` are controlled, the upper tail has the variance `v / (2 α)`; see the file
`MeanSquaredDrops.lean`.

For independent fair signs `α = 1 / 2`, and resampling a sign changes it with probability `1 / 2`.
So if the sum of the squared changes of `f` under the change of one sign is at most `v`, then
`ℙ(f ≥ E f + t) ≤ exp (-2 t² / v)`. For monotone functions of biased signs the bias improves the
bound for the drops.

## Main results

* `ProbabilityTheory.mul_entropy_exp_pi_le_of_sq_sub_le`: the bound for the entropy of `exp (s f)`.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_sq_sub_le`: the bound for the exponential
  moments.
* `ProbabilityTheory.measureReal_integral_add_le_le_exp_of_flip_sq_sub_le`: independent fair signs.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_monotone`,
  `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_antitone`: monotone functions of independent
  biased signs.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 5.5 and 5.6.
-/

public section

open Finset Function MeasureTheory
open Real (exp sinh cosh)
open scoped NNReal

namespace ProbabilityTheory

/-- The change of `exp (s / 2)` between two points:
`(e^{a/2} - e^{b/2})² ≤ (a - b)² / 8 (e^a + e^b)`. With `d = (a - b) / 4` it is
`sinh² d ≤ d² cosh (2 d)`. -/
private theorem sq_exp_half_sub_exp_half_le (a b : ℝ) :
    (exp (a / 2) - exp (b / 2)) ^ 2 ≤ (a - b) ^ 2 / 8 * (exp a + exp b) := by
  set d := (a - b) / 4
  set m := (a + b) / 4
  have h1 : exp (a / 2) - exp (b / 2) = 2 * exp m * sinh d := by
    have ha : a / 2 = m + d := by ring
    have hb : b / 2 = m + -d := by ring
    simp only [Real.sinh_eq, ha, hb, Real.exp_add]
    ring
  have h2 : exp a + exp b = 2 * exp m ^ 2 * cosh (2 * d) := by
    have ha : a = 2 * m + 2 * d := by ring
    have hb : b = 2 * m + -(2 * d) := by ring
    rw [Real.cosh_eq, ← Real.exp_natCast_mul]
    nth_rw 1 [ha, hb]
    simp only [Real.exp_add]
    push_cast
    ring
  have h3 : sinh d ^ 2 ≤ d ^ 2 * cosh (2 * d) := by
    have h : sinh |d| ≤ |d| * cosh |d| := by
      rcases (abs_nonneg d).eq_or_lt with h | h
      · simp [← h]
      · exact (Real.sinh_lt_mul_cosh_of_pos h).le
    have h4 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (abs_nonneg d)) h 2
    simp only [mul_pow, sq_abs, Real.cosh_abs, ← Real.abs_sinh] at h4
    refine h4.trans ?_
    rw [Real.cosh_two_mul]
    nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (sinh d))]
  have h4 : a - b = 4 * d := by ring
  rw [h1, h2, h4]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (exp m))]

section FiniteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] {f : (∀ i, T i) → ℝ}

/-- **The entropy of `exp (s f)`, two-sided form.** If the factors satisfy `α Ent (g²) ≤ Var g`, and
the sum of the mean squared changes of `f` under resampling is at most `V`, then
`α Ent (exp (s f)) ≤ s² / 8 E[V exp (s f)]` for every real `s`. -/
theorem mul_entropy_exp_pi_le_of_sq_sub_le {α : ℝ} {V : (∀ i, T i) → ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    (hV : ∀ x, ∑ i, ∫ t, (f x - f (update x i t)) ^ 2 ∂π i ≤ V x) (s : ℝ) :
    α * (Measure.pi π).entropy (fun x ↦ exp (s * f x)) ≤
      s ^ 2 / 8 * ∫ x, V x * exp (s * f x) ∂Measure.pi π := by
  have hsq (x) : exp (s * f x / 2) ^ 2 = exp (s * f x) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have key := mul_entropy_sq_pi_le π hα h fun x ↦ exp (s * f x / 2)
  simp only [hsq, integral_sub_coordAverage_sq_eq_half_integral_sq_sub] at key
  refine key.trans ?_
  have hi (i : ι) : (∫ x, ∫ t, (exp (s * f x / 2) - exp (s * f (update x i t) / 2)) ^ 2 ∂π i
      ∂Measure.pi π) / 2 ≤
        ∫ x, s ^ 2 / 8 * (exp (s * f x) * ∫ t, (f x - f (update x i t)) ^ 2 ∂π i)
          ∂Measure.pi π := by
    have h1 : ∫ x, ∫ t, (exp (s * f x / 2) - exp (s * f (update x i t) / 2)) ^ 2 ∂π i
        ∂Measure.pi π ≤ ∫ x, ∫ t, (s ^ 2 / 8 * (exp (s * f x) * (f x - f (update x i t)) ^ 2) +
          s ^ 2 / 8 * (exp (s * f (update x i t)) * (f (update x i t) - f x) ^ 2)) ∂π i
          ∂Measure.pi π :=
      integral_mono .of_finite .of_finite fun x ↦ integral_mono .of_finite .of_finite fun t ↦
        (sq_exp_half_sub_exp_half_le _ _).trans_eq (by ring)
    have h2 := integral_integral_update_comm π i fun x y ↦
      s ^ 2 / 8 * (exp (s * f x) * (f x - f y) ^ 2)
    simp only [integral_add Integrable.of_finite Integrable.of_finite] at h1
    rw [← h2] at h1
    simp only [integral_const_mul] at h1 ⊢
    linarith
  refine (sum_le_sum fun i _ ↦ hi i).trans ?_
  rw [← integral_finsetSum _ fun i _ ↦ .of_finite, ← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun x ↦ ?_
  simp only [← mul_sum]
  calc _ ≤ s ^ 2 / 8 * (exp (s * f x) * V x) := by gcongr; exact hV x
    _ = _ := by ring

/-- **Concentration from small mean squared changes.** If the factors satisfy
`α Ent (g²) ≤ Var g`, and the sum of the mean squared changes of `f` under resampling is at most
`v`, then the upper tail of `f` is that of a normal variable with the variance `v / (4 α)`. The
condition does not change if `f` is replaced by `-f`, so the lower tail has the same bound. -/
theorem hasSubgammaMGF_sub_integral_pi_of_sq_sub_le {α v : ℝ≥0} (hα : α ≠ 0)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    (hv : ∀ x, ∑ i, ∫ t, (f x - f (update x i t)) ^ 2 ∂π i ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi π) (v / (4 * α)) 0
      (Measure.pi π) := by
  refine TauCeti.hasSubgammaMGF_zero_of_entropy_le .of_finite (fun _ _ ↦ .of_finite) fun t _ ↦ ?_
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hα)
  refine le_of_mul_le_mul_left
    ((mul_entropy_exp_pi_le_of_sq_sub_le π α.coe_nonneg h hv t).trans_eq ?_) hα'
  rw [integral_const_mul]
  push_cast
  field
end FiniteProduct

section Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (π : ι → Measure Bool)
  [∀ i, IsProbabilityMeasure (π i)] {f : (ι → Bool) → ℝ}

/-- **Concentration on the discrete cube.** If the sum of the squared changes of `f`, when one of
the independent fair signs is changed, is at most `v`, then `ℙ(f ≥ E f + t) ≤ exp (-2 t² / v)`. The
lower tail has the same bound, by the theorem for `-f`. -/
theorem measureReal_integral_add_le_le_exp_of_flip_sq_sub_le (hπ : ∀ i, (π i).real {true} = 1 / 2)
    {v : ℝ≥0} (hv : ∀ x, ∑ i, (f x - f (update x i (!x i))) ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi π).real {x | ∫ y, f y ∂Measure.pi π + t ≤ f x} ≤ exp (-(2 * t ^ 2 / v)) := by
  have hπ' (i) : (π i).real {false} = 1 / 2 := by
    have := probReal_singleton_true_eq_one_sub (μ := π i)
    linarith [hπ i]
  have hlog (i) (g : Bool → ℝ) :
      ((1 / 2 : ℝ≥0) : ℝ) * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i] := by
    simpa [hπ', Real.twoPointConstant_half] using
      (π i).twoPointConstant_mul_entropy_sq_le_variance g
  have hdrop (x) (i) : ∫ t, (f x - f (update x i t)) ^ 2 ∂π i =
      (f x - f (update x i (!x i))) ^ 2 / 2 := by
    simp [integral_update_bool_eq_half_add (hπ i) (fun y ↦ (f x - f y) ^ 2)]
  have key := (hasSubgammaMGF_sub_integral_pi_of_sq_sub_le π (f := f) (v := v / 2) (by simp) hlog
    fun x ↦ by
      simp only [hdrop, ← sum_div]
      push_cast
      exact div_le_div_of_nonneg_right (hv x) zero_le_two).measureReal_ge_le ht
  simp only [le_sub_iff_add_le'] at key
  refine key.trans_eq ?_
  push_cast
  congr 1
  rcases eq_or_ne (v : ℝ) 0 with h | h
  · simp [h]
  · field

/-- If changing the sign `i` from `b` to `!b` never decreases `f`, then a drop at the coordinate `i`
occurs only when the sign changes from `!b` to `b`, which gives the mean squared drop the factor
`π i {b}`. -/
private theorem hasSubgammaMGF_sub_integral_pi_of_le_update (b : Bool)
    (hf : ∀ x i, x i = b → f x ≤ f (update x i (!b))) {α v : ℝ≥0} (hα : α ≠ 0)
    (hπ : ∀ i, α ≤ Real.twoPointConstant ((π i).real {false}))
    (hv : ∀ x, ∑ i, (π i).real {b} * max (f x - f (update x i (!x i))) 0 ^ 2 ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi π) (v / (2 * α)) 0
      (Measure.pi π) := by
  refine hasSubgammaMGF_sub_integral_pi_of_drop_le π hα (fun i g ↦ ?_) fun x ↦
    (sum_le_sum fun i _ ↦ ?_).trans (hv x)
  · refine le_trans ?_ ((π i).twoPointConstant_mul_entropy_sq_le_variance g)
    exact mul_le_mul_of_nonneg_right (hπ i) (Measure.entropy_sq_nonneg_finite _ g)
  · have hsum (g : Bool → ℝ) : ∑ t, g t = g b + g (!b) := by cases b <;> simp [add_comm]
    rw [integral_fintype .of_finite, hsum]
    by_cases hb : x i = b
    · have h1 : max (f x - f (update x i (!b))) 0 = 0 := max_eq_right (sub_nonpos.2 (hf x i hb))
      have h2 : update x i b = x := by rw [← hb, update_eq_self]
      simp [h1, h2, hb]
    · have hb' : x i = !b := Bool.eq_not_of_ne hb
      have h2 : update x i (!b) = x := by rw [← hb', update_eq_self]
      simp [h2, hb']

/-- **Increasing functions of independent biased signs.** For an increasing `f` a drop at the
coordinate `i` occurs only when the sign changes from `true` to `false`, so the mean squared drop
has the additional factor `π i {false}`. Here `Real.twoPointConstant` is the constant of the
logarithmic Sobolev inequality of the two-point space, and the signs may have different laws. -/
theorem hasSubgammaMGF_sub_integral_pi_of_monotone (hf : Monotone f) {α v : ℝ≥0} (hα : α ≠ 0)
    (hπ : ∀ i, α ≤ Real.twoPointConstant ((π i).real {false}))
    (hv : ∀ x, ∑ i, (π i).real {false} * max (f x - f (update x i (!x i))) 0 ^ 2 ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi π) (v / (2 * α)) 0
      (Measure.pi π) :=
  hasSubgammaMGF_sub_integral_pi_of_le_update π false
    (fun _ _ hx ↦ hf (le_update_self_iff.2 (by simp [hx]))) hα hπ hv

/-- **Decreasing functions of independent biased signs.** As
`ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_monotone`, with the factor `π i {true}`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_antitone (hf : Antitone f) {α v : ℝ≥0} (hα : α ≠ 0)
    (hπ : ∀ i, α ≤ Real.twoPointConstant ((π i).real {false}))
    (hv : ∀ x, ∑ i, (π i).real {true} * max (f x - f (update x i (!x i))) 0 ^ 2 ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi π) (v / (2 * α)) 0
      (Measure.pi π) :=
  hasSubgammaMGF_sub_integral_pi_of_le_update π true
    (fun _ _ hx ↦ hf (update_le_self_iff.2 (by simp [hx]))) hα hπ hv

end Signs

end ProbabilityTheory
