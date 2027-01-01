/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.Poisson.MGF
import LeanMachineLearning.ForMathlib.Probability.Moments.CumulantMaximum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The expected maximum of variables with Poisson tails

Let `Z₁, …, Zₙ` have the upper Poisson moment bound `E exp (t Zᵢ) ≤ exp (m (e ^ t - 1))` for
`t ≥ 0`. Poisson and binomial variables with mean at most `m` have this property, and so has the
number of balls in one box if balls are thrown independently. The variables may be dependent. The
maximal inequality for cumulant generating functions gives `E maxᵢ Zᵢ ≤ m e ^ (1 + w)`, where `w`
solves `w e ^ w = (log n - m) / (m e)`. The function `w` of the right side is the Lambert function,
which is not needed for the statements.

## Main results

* `ProbabilityTheory.integral_sup'_le_mul_exp_of_hasPoissonUpperMGF`: the bound with `w`.
* `ProbabilityTheory.integral_sup'_le_two_mul_log_div_of_hasPoissonUpperMGF`,
  `ProbabilityTheory.integral_sup'_le_div_log_sub_log_log`: explicit bounds.
* `ProbabilityTheory.hasPoissonUpperMGF_card_filter_eq`: random allocations.
* `ProbabilityTheory.exp_three_le_and_div_log_sub_log_log_lt_one`: a counterexample to the range of
  the last explicit bound in the book.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 2.18, 2.19 and 2.20.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped Finset

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {s : Finset ι} {Z : ι → Ω → ℝ}
  {m w : ℝ}

/-- **The expected maximum of variables with Poisson tails**, for one value `l > 0` of the
parameter: `E maxᵢ Zᵢ ≤ (log |s| + m (e ^ l - 1)) / l`. The variables may be dependent. -/
theorem integral_sup'_le_of_hasPoissonUpperMGF [IsProbabilityMeasure μ] (hs : s.Nonempty)
    (hZ : ∀ i ∈ s, Integrable (Z i) μ) (h : ∀ i ∈ s, HasPoissonUpperMGF (Z i) m μ) {l : ℝ}
    (hl : 0 < l) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ (log #s + m * (exp l - 1)) / l :=
  integral_sup'_le_of_mgf_le hs hl hZ (fun i hi ↦ (h i hi).integrable_exp_mul hl.le)
    fun i hi ↦ (h i hi).mgf_le hl.le

/-- **The expected maximum of variables with Poisson tails**, for the best value of the parameter:
`E maxᵢ Zᵢ ≤ m e ^ (1 + w)` if `w e ^ w = (log |s| - m) / (m e)`, that is, if `w` is the value of
the Lambert function `W` at this number. -/
theorem integral_sup'_le_mul_exp_of_hasPoissonUpperMGF [IsProbabilityMeasure μ] (hs : s.Nonempty)
    (hZ : ∀ i ∈ s, Integrable (Z i) μ) (h : ∀ i ∈ s, HasPoissonUpperMGF (Z i) m μ)
    (hw : -1 < w) (hwm : m * exp 1 * (w * exp w) = log #s - m) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ m * exp (1 + w) := by
  have hl : 0 < 1 + w := by linarith
  refine (integral_sup'_le_of_hasPoissonUpperMGF hs hZ h hl).trans_eq ?_
  rw [div_eq_iff hl.ne', exp_add]
  linear_combination -hwm

/-- **The expected maximum of variables with Poisson tails**, an explicit bound:
`E maxᵢ Zᵢ ≤ 2 log |s| / log (1 + log |s| / m)`. -/
theorem integral_sup'_le_two_mul_log_div_of_hasPoissonUpperMGF [IsProbabilityMeasure μ]
    (hs : 1 < #s) (hZ : ∀ i ∈ s, Integrable (Z i) μ) (h : ∀ i ∈ s, HasPoissonUpperMGF (Z i) m μ)
    (hm : 0 < m) :
    ∫ ω, s.sup' (Finset.card_pos.1 (one_pos.trans hs)) (fun i ↦ Z i ω) ∂μ ≤
      2 * log #s / log (1 + log #s / m) := by
  have hL : 0 < log #s := log_pos (by exact_mod_cast hs)
  have h1 : 1 < 1 + log #s / m := lt_add_of_pos_right 1 (div_pos hL hm)
  refine (integral_sup'_le_of_hasPoissonUpperMGF _ hZ h (log_pos h1)).trans_eq ?_
  rw [exp_log (one_pos.trans h1), add_sub_cancel_left, mul_div_cancel₀ _ hm.ne', two_mul]

/-- **A lower bound for the Lambert function**: if `w e ^ w = z` with `z ≥ e`, then
`log z - log log z ≤ w`. -/
theorem log_sub_log_log_le_of_mul_exp_eq {z : ℝ} (hz : exp 1 ≤ z) (hw : w * exp w = z) :
    log z - log (log z) ≤ w := by
  have hz0 : 0 < z := (exp_pos 1).trans_le hz
  have hw0 : 0 < w := pos_of_mul_pos_left (hw ▸ hz0) (exp_pos w).le
  have hw1 : 1 ≤ w := by
    by_contra! h
    refine absurd (hw ▸ hz) (not_le.2 ?_)
    exact (mul_lt_of_lt_one_left (exp_pos w) h).trans (exp_lt_exp.2 h)
  have hl : log z = log w + w := by rw [← hw, log_mul hw0.ne' (exp_pos w).ne', log_exp]
  have h2 : log w ≤ log (log z) :=
    log_le_log hw0 (hl ▸ le_add_of_nonneg_left (log_nonneg hw1))
  linarith

/-- **The expected maximum of variables with Poisson tails**, in terms of
`z = (log |s| - m) / (m e)`: `E maxᵢ Zᵢ ≤ (log |s| - m) / (log z - log log z)` if `z ≥ e`. -/
theorem integral_sup'_le_div_log_sub_log_log [IsProbabilityMeasure μ] (hs : s.Nonempty)
    (hZ : ∀ i ∈ s, Integrable (Z i) μ) (h : ∀ i ∈ s, HasPoissonUpperMGF (Z i) m μ)
    (hm : 0 < m) {z : ℝ} (hzm : m * exp 1 * z = log #s - m) (hz : exp 1 ≤ z) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ (log #s - m) / (log z - log (log z)) := by
  have hz0 : 0 < z := (exp_pos 1).trans_le hz
  have hz1 : 1 ≤ log z := (le_log_iff_exp_le hz0).2 hz
  obtain ⟨w, hw, hwz⟩ : z ∈ (fun w ↦ w * exp w) '' Icc 0 z :=
    intermediate_value_Icc hz0.le (by fun_prop)
      ⟨by simpa using hz0.le, le_mul_of_one_le_right hz0.le (one_le_exp hz0.le)⟩
  have hw0 : 0 < w := pos_of_mul_pos_left (hz0.trans_eq hwz.symm) (exp_pos w).le
  refine (integral_sup'_le_mul_exp_of_hasPoissonUpperMGF hs hZ h (by linarith)
    (hwz.symm ▸ hzm)).trans ?_
  have hd : 0 < log z - log (log z) := by
    linarith [log_le_sub_one_of_pos (one_pos.trans_le hz1)]
  have h2 : m * exp (1 + w) = (log #s - m) / w := by
    rw [eq_div_iff hw0.ne', ← hzm, ← hwz, exp_add]
    ring
  rw [h2]
  refine div_le_div_of_nonneg_left ?_ hd (log_sub_log_log_le_of_mul_exp_eq hz hwz)
  rw [← hzm]
  positivity

/-- The bound `log (n / e) / (log z - log log z)` with `z = log (n / e) / e` is less than `1` for
`n = 46`, although `n ≥ e ^ 3` and `z > 1`. So it is not an upper bound for the expected maximum of
`n` Poisson variables with mean `1`, and the condition `z ≥ e` cannot be replaced by `n ≥ e ^ 3`. -/
theorem exp_three_le_and_div_log_sub_log_log_lt_one :
    exp 3 ≤ (46 : ℕ) ∧ 1 < log ((46 : ℕ) / exp 1) / exp 1 ∧
      log ((46 : ℕ) / exp 1) / (log (log ((46 : ℕ) / exp 1) / exp 1) -
        log (log (log ((46 : ℕ) / exp 1) / exp 1))) < 1 := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h3 : exp 3 ≤ 21 := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← exp_one_pow]
    exact (pow_le_pow_left₀ (exp_pos 1).le he'.le 3).trans (by norm_num)
  have hl : 3.8 ≤ log 46 := by
    rw [le_log_iff_exp_le (by norm_num)]
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    have h5 : ((5 : ℕ) : ℝ) * 3.8 = (19 : ℕ) := by norm_num
    rw [← exp_natCast_mul, h5, ← exp_one_pow]
    exact (pow_le_pow_left₀ (exp_pos 1).le he'.le 19).trans (by norm_num)
  have hu : log 46 ≤ 3.85 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (exp_pos _).le ?_
    have h20 : ((20 : ℕ) : ℝ) * 3.85 = (77 : ℕ) := by norm_num
    rw [← exp_natCast_mul, h20, ← exp_one_pow]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he.le 77)
  have hL : log ((46 : ℕ) / exp 1) = log 46 - 1 := by
    rw [log_div (by norm_num) (exp_pos 1).ne', log_exp, Nat.cast_ofNat]
  rw [hL]
  have hz : 1 < (log 46 - 1) / exp 1 := by
    rw [one_lt_div (exp_pos 1)]
    linarith
  have hz2 : (log 46 - 1) / exp 1 ≤ 1 + 1 / 20.5 := by
    rw [div_le_iff₀ (exp_pos 1)]
    norm_num
    linarith
  set z := (log 46 - 1) / exp 1
  have hz0 : 0 < log z := log_pos hz
  have h4 : log (log z) ≤ -2.95 := by
    rw [log_le_iff_le_exp hz0]
    refine ((log_le_sub_one_of_pos (one_pos.trans hz)).trans (sub_le_iff_le_add'.2 hz2)).trans ?_
    rw [exp_neg, one_div]
    refine inv_anti₀ (exp_pos _) ?_
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by norm_num) ?_
    rw [← exp_natCast_mul, show ((20 : ℕ) : ℝ) * 2.95 = (59 : ℕ) * 1 by norm_num, exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le he'.le 59).trans (by norm_num)
  refine ⟨h3.trans (by norm_num), hz, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- **Random allocations.** The number of independent variables `Y k` with the value `i` has Poisson
tails, with any parameter `m ≥ ∑ₖ P (Y k = i)`. For `n` balls that are thrown independently, this is
the number of balls in the box `i`. -/
theorem hasPoissonUpperMGF_card_filter_eq {κ β : Type*} [Fintype κ] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {Y : κ → Ω → β} (hind : iIndepFun Y μ)
    (hY : ∀ k, AEMeasurable (Y k) μ) {i : β} (hm : ∑ k, μ.real {ω | Y k ω = i} ≤ m) :
    HasPoissonUpperMGF (fun ω ↦ (#{k | Y k ω = i} : ℝ)) m μ := by
  have hf : Measurable (({i} : Set β).indicator (1 : β → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton i)
  have h := ((hind.comp (fun _ ↦ ({i} : Set β).indicator (1 : β → ℝ))
    fun _ ↦ hf).mgf_sum_le_prod_of_mem_Icc (s := Finset.univ)
    (fun k _ ↦ hf.comp_aemeasurable (hY k)) (fun k _ ↦ .of_forall fun ω ↦ by
      by_cases h : Y k ω = i <;> simp [h])).2.1 m ?_
  · convert h using 2 with ω
    simp only [Function.comp_apply, Set.indicator_apply, mem_singleton_iff, Pi.one_apply,
      Finset.sum_boole]
  · refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le hm
    have hs : NullMeasurableSet {ω | Y k ω = i} μ :=
      (hY k).nullMeasurableSet_preimage (measurableSet_singleton i)
    refine Eq.trans ?_ ((integral_indicator₀ (f := fun _ ↦ (1 : ℝ)) hs).trans (by simp))
    rfl

end ProbabilityTheory
