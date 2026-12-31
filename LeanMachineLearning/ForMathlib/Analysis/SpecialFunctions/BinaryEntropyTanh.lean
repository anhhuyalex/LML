/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# The binary entropy at `(1 + tanh x) / 2`

The Legendre transform of `log cosh` is the entropy function of Talagrand's Section 4.1 (A.26):
`log 2 - binEntropy ((1 + tanh x) / 2) = x * tanh x - log (cosh x)`. For every `t` in `[-1, 1]`
and every `x` one has the Fenchel--Young inequality
`x t - log cosh x ≤ log 2 - binEntropy ((1 + t) / 2)`, and equality forces `t = tanh x`.
Both are the Gibbs variational principle for one spin with energy `x s`, `s ∈ {-1, 1}`, and the
trial law of magnetization `t`.

Together they give the **dual representation**
`binEntropy ((1 + t) / 2) = inf_y (y t + log (2 cosh y))` on `[-1, 1]`
(`Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh`), with the infimum attained exactly where
`t = -tanh y`: this is the extremum over the conjugate variable `m̂` in the "field-theoretic"
computation of Krzakala--Zdeborová, Section 1.5.
-/

@[expose] public section

namespace Real

/-- **Legendre identity for the entropy** (Talagrand, (A.26) and (4.27)): with `t = tanh x`,
`log 2 - binEntropy ((1 + t) / 2) = x t - log cosh x`. -/
theorem log_two_sub_binEntropy_tanh (x : ℝ) :
    Real.log 2 - Real.binEntropy ((1 + Real.tanh x) / 2) =
      x * Real.tanh x - Real.log (Real.cosh x) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : (1 + Real.tanh x) / 2 = Real.exp x / (2 * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]
    field_simp
    ring
  have h2 : 1 - (1 + Real.tanh x) / 2 = Real.exp (-x) / (2 * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]
    field_simp
    ring
  have hl1 : Real.log (Real.exp x / (2 * Real.cosh x)) =
      x - (Real.log 2 + Real.log (Real.cosh x)) := by
    rw [Real.log_div (Real.exp_pos x).ne' (by positivity), Real.log_mul (by norm_num) hc.ne',
      Real.log_exp]
  have hl2 : Real.log (Real.exp (-x) / (2 * Real.cosh x)) =
      -x - (Real.log 2 + Real.log (Real.cosh x)) := by
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_mul (by norm_num) hc.ne',
      Real.log_exp]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h2, h1,
    hl1, hl2, ← h1, ← h2]
  ring

open MeasureTheory ProbabilityTheory InformationTheory

/-- The Gibbs functional of one spin with energy `x s` under the two-point law `ℙ(s = 1) = p`. -/
private theorem oneSpin_gibbsFunctional (x : ℝ) (p : unitInterval) :
    ∫ s : ℤˣ, x * ((s : ℤ) : ℝ) ∂Ber((1 : ℤˣ), -1, p) +
        ∑ s, Real.negMulLog (Ber((1 : ℤˣ), -1, p).real {s}) =
      x * (2 * p - 1) + Real.binEntropy p := by
  rw [sum_negMulLog_real_bernoulliMeasure (by decide), integral_bernoulliMeasure]
  simp
  ring

/-- The log partition function of one spin with energy `x s`. -/
private theorem log_sum_exp_oneSpin (x : ℝ) :
    Real.log (∑ s : ℤˣ, Real.exp (x * ((s : ℤ) : ℝ))) = Real.log 2 + Real.log (Real.cosh x) := by
  simp_rw [mul_comm x]
  rw [Real.sum_units_int_exp_mul, Real.log_two_mul_cosh]

/-- **Fenchel--Young inequality for the entropy** (Talagrand, (A.26)): for `t ∈ [-1, 1]`,
`x t - log cosh x ≤ log 2 - binEntropy ((1 + t) / 2)`. -/
theorem mul_sub_log_cosh_le_log_two_sub_binEntropy {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    x * t - Real.log (Real.cosh x) ≤ Real.log 2 - Real.binEntropy ((1 + t) / 2) := by
  let p : unitInterval := ⟨(1 + t) / 2, by linarith [(abs_le.1 ht).1],
    by linarith [(abs_le.1 ht).2]⟩
  have hp : (p : ℝ) = (1 + t) / 2 := rfl
  have h := integral_add_sum_negMulLog_le_log_sum_exp Ber((1 : ℤˣ), -1, p)
    fun s => x * ((s : ℤ) : ℝ)
  rw [oneSpin_gibbsFunctional, log_sum_exp_oneSpin, hp,
    show x * (2 * ((1 + t) / 2) - 1) = x * t by ring] at h
  linarith

/-- Equality in the Fenchel--Young inequality holds only at `t = tanh x`. -/
theorem eq_tanh_of_mul_sub_log_cosh_eq {t : ℝ} (ht : |t| ≤ 1) {x : ℝ}
    (h : x * t - Real.log (Real.cosh x) = Real.log 2 - Real.binEntropy ((1 + t) / 2)) :
    t = Real.tanh x := by
  let p : unitInterval := ⟨(1 + t) / 2, by linarith [(abs_le.1 ht).1],
    by linarith [(abs_le.1 ht).2]⟩
  have hp : (p : ℝ) = (1 + t) / 2 := rfl
  have hQ : Ber((1 : ℤˣ), -1, p) = Measure.count.tilted fun s : ℤˣ => x * ((s : ℤ) : ℝ) := by
    refine (integral_add_sum_negMulLog_eq_log_sum_exp_iff _ _).1 ?_
    rw [oneSpin_gibbsFunctional, log_sum_exp_oneSpin, hp,
      show x * (2 * ((1 + t) / 2) - 1) = x * t by ring]
    linarith
  have h1 := congrArg (fun μ : Measure ℤˣ => μ.real {1}) hQ
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide),
    real_count_tilted_singleton, sum_units_int, hp] at h1
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at h1
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [eq_div_iff hpos.ne'] at h1
  field_simp
  linarith

/-- **Entropy at a stationary point of the dual problem**: if `t = -tanh y`, then
`binEntropy ((1 + t) / 2) = y t + log (2 cosh y)`. -/
theorem binEntropy_eq_mul_add_log_two_mul_cosh {t y : ℝ} (ht : t = -Real.tanh y) :
    Real.binEntropy ((1 + t) / 2) = y * t + Real.log (2 * Real.cosh y) := by
  have h := Real.log_two_sub_binEntropy_tanh (-y)
  rw [Real.tanh_neg, Real.cosh_neg, ← ht] at h
  rw [Real.log_two_mul_cosh]
  linarith

/-- **Weak duality for the entropy**: for `t ∈ [-1, 1]` and every `y`,
`binEntropy ((1 + t) / 2) ≤ y t + log (2 cosh y)`. This is
`Real.mul_sub_log_cosh_le_log_two_sub_binEntropy` at `x = -y`. -/
theorem binEntropy_le_mul_add_log_two_mul_cosh {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) :
    Real.binEntropy ((1 + t) / 2) ≤ y * t + Real.log (2 * Real.cosh y) := by
  have h := mul_sub_log_cosh_le_log_two_sub_binEntropy ht (-y)
  rw [Real.cosh_neg] at h
  rw [Real.log_two_mul_cosh]
  linarith

/-- **The two-point Gibbs variational inequality:** for `a, b > 0` and `s ∈ [0, 1]`,
`binEntropy s + s log a + (1 - s) log b ≤ log (a + b)`. It is the weak duality above, with
`y = (log b - log a) / 2`. -/
theorem binEntropy_add_mul_log_add_le_log_add {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy s + s * Real.log a + (1 - s) * Real.log b ≤ Real.log (a + b) := by
  have ht : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := binEntropy_le_mul_add_log_two_mul_cosh ht ((Real.log b - Real.log a) / 2)
  have hcosh : Real.log (2 * Real.cosh ((Real.log b - Real.log a) / 2)) =
      Real.log (a + b) - (Real.log a + Real.log b) / 2 := by
    have he : 2 * Real.cosh ((Real.log b - Real.log a) / 2) *
        Real.exp ((Real.log a + Real.log b) / 2) = a + b := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, add_mul, ← Real.exp_add, ← Real.exp_add,
        show (Real.log b - Real.log a) / 2 + (Real.log a + Real.log b) / 2 = Real.log b by ring,
        show -((Real.log b - Real.log a) / 2) + (Real.log a + Real.log b) / 2 = Real.log a by
          ring, Real.exp_log ha, Real.exp_log hb, add_comm]
    rw [← he, Real.log_mul (mul_ne_zero two_ne_zero (Real.cosh_pos _).ne') (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  rw [hcosh, show (1 + (2 * s - 1)) / 2 = s by ring] at h
  linear_combination h

/-- **Equality in the two-point Gibbs variational inequality** at `s = a / (a + b)`. -/
theorem binEntropy_div_add_add_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.binEntropy (a / (a + b)) + a / (a + b) * Real.log a +
      (1 - a / (a + b)) * Real.log b = Real.log (a + b) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h1 : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1]
  simp only [Real.negMulLog]
  rw [Real.log_div ha.ne' hab, Real.log_div hb.ne' hab]
  field_simp
  ring

/-- **Dual representation of the entropy** (Krzakala--Zdeborová, Section 1.5, after the saddle
point in `m̂`): for `t ∈ [-1, 1]`,
`binEntropy ((1 + t) / 2) = inf_y (y t + log (2 cosh y))`.
The infimum is attained at `y = -artanh t` when `|t| < 1`
(`Real.binEntropy_eq_mul_add_log_two_mul_cosh`), and is not attained at `t = ±1`, where both sides
are `0`. -/
theorem binEntropy_eq_iInf_mul_add_log_two_mul_cosh {t : ℝ} (ht : |t| ≤ 1) :
    Real.binEntropy ((1 + t) / 2) = ⨅ y : ℝ, (y * t + Real.log (2 * Real.cosh y)) := by
  have hbdd : BddBelow (Set.range fun y : ℝ => y * t + Real.log (2 * Real.cosh y)) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact binEntropy_le_mul_add_log_two_mul_cosh ht y⟩
  refine le_antisymm (le_ciInf (binEntropy_le_mul_add_log_two_mul_cosh ht)) ?_
  rcases ht.lt_or_eq with hlt | heq
  · have ht1 : t ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 hlt
    refine (ciInf_le hbdd (-Real.artanh t)).trans_eq ?_
    exact (binEntropy_eq_mul_add_log_two_mul_cosh
      (by rw [Real.tanh_neg, neg_neg, Real.tanh_artanh ht1])).symm
  · have h0 : Real.binEntropy ((1 + t) / 2) = 0 := by
      rcases (abs_eq zero_le_one).1 heq with rfl | rfl <;> norm_num
    rw [h0]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set w : ℝ := Real.log ε / 2 with hw_def
    have hw : Real.exp w ^ 2 = ε := by
      rw [sq, ← Real.exp_add, ← two_mul, hw_def, mul_div_cancel₀ _ two_ne_zero, Real.exp_log hε]
    have hcosh : Real.cosh (t * w) = Real.cosh w := by
      rw [← Real.cosh_abs (t * w), abs_mul, heq, one_mul, Real.cosh_abs]
    have hsq : t * t = 1 := by rw [← abs_mul_abs_self t, heq, one_mul]
    have hprod : Real.exp w * (2 * Real.cosh w) = ε + 1 := by
      rw [Real.cosh_eq, Real.exp_neg, ← hw]
      field_simp
    refine (ciInf_le hbdd (t * w)).trans ?_
    calc t * w * t + Real.log (2 * Real.cosh (t * w))
        = Real.log (Real.exp w * (2 * Real.cosh w)) := by
          rw [Real.log_mul (Real.exp_pos w).ne' (by positivity), Real.log_exp, hcosh]
          linear_combination w * hsq
      _ = Real.log (ε + 1) := by rw [hprod]
      _ ≤ 0 + ε := by
          have := Real.log_le_sub_one_of_pos (show 0 < ε + 1 by linarith)
          linarith

/-- Every number below the rate `log 2 - H ((1 + t) / 2)` of independent signs is below the bound
`θ t - log cosh θ` of Chernoff for some slope `θ`, which is nonnegative for `t ≥ 0`. -/
theorem exists_nonneg_lt_mul_sub_log_cosh {t a : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (h : a < Real.log 2 - Real.binEntropy ((1 + t) / 2)) :
    ∃ θ, 0 ≤ θ ∧ a < θ * t - Real.log (Real.cosh θ) := by
  rw [binEntropy_eq_iInf_mul_add_log_two_mul_cosh (abs_le.2 ⟨by linarith, ht⟩), lt_sub_comm] at h
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt h
  rw [Real.log_mul two_ne_zero (Real.cosh_pos y).ne'] at hy
  refine ⟨|y|, abs_nonneg y, ?_⟩
  rw [Real.cosh_abs]
  linarith [mul_le_mul_of_nonneg_right (neg_abs_le y) ht0]

/-- The rate `log 2 - H ((1 + t) / 2)` of independent signs is at most `t ^ 2`: a relative entropy
is at most the corresponding `χ²`-distance. -/
theorem log_two_sub_binEntropy_le_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.log 2 - Real.binEntropy ((1 + t) / 2) ≤ t ^ 2 := by
  have h (p : ℝ) (hp : 0 ≤ p) : p * (Real.log 2 + Real.log p) ≤ p * (2 * p - 1) := by
    rcases hp.eq_or_lt with rfl | hp
    · simp
    · rw [← Real.log_mul two_ne_zero hp.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have h3 := h ((1 + t) / 2) (by linarith)
  have h4 := h (1 - (1 + t) / 2) (by linarith)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

end Real
