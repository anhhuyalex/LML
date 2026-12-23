/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

/-!
# The mean of an exponentially tilted law and the variance of a truncation

Let `P` be a probability measure, `Y` a random variable and `Q` the measure with density
proportional to `exp (c Y)` for `P`. The mean of `Y` is larger for `Q` than for `P` if `c > 0`, and
smaller if `c < 0`. For small `c` the difference is of order `c Var Y`. For a variable `Y` which is
not bounded this lower bound can fail, but it holds with the variance of a truncation of `Y`: if `g`
is `1`-Lipschitz, with an oscillation of at most `2 / |c|`, then
`c (E_Q Y - E_P Y) ≥ (c ^ 2 / 3) Var_P (g ∘ Y)`. No boundedness of `Y` is needed.

## Main results

* `Real.min_sq_four_div_three_le`: `min (w ^ 2) 4 / 3 ≤ w (exp w - 1)`;
* `ProbabilityTheory.sq_div_three_mul_variance_comp_le`: the lower bound for the difference of the
  means.
-/

public section

open MeasureTheory

/-- `w (exp w - 1)` is at least a multiple of `min (w ^ 2) 4`. -/
theorem Real.min_sq_four_div_three_le (w : ℝ) : min (w ^ 2) 4 / 3 ≤ w * (Real.exp w - 1) := by
  rcases le_total 0 w with hw | hw
  · have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.add_one_le_exp w) 1) hw
    nlinarith [min_le_left (w ^ 2) 4]
  -- for `w = -v` this is `v (1 - exp (-v)) ≥ v ^ 2 / (1 + v)`
  · have h1 : Real.exp w * (1 - w) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, neg_add_eq_sub] at this
    have h2 : w ^ 2 / (1 - w) ≤ w * (Real.exp w - 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by linarith)]
    rcases le_total (-2) w with h | h
    · nlinarith [min_le_left (w ^ 2) 4, sq_nonneg w]
    · nlinarith [min_le_right (w ^ 2) 4, sq_nonneg (w + 2)]

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
  {c r : ℝ} {g : ℝ → ℝ}

/-- If `Y` and `Y exp (c Y)` are integrable, then so is `exp (c Y)`, which is bounded where
`|Y| ≤ 1`. -/
theorem integrable_exp_mul_of_integrable_mul_exp_mul (hY : AEStronglyMeasurable Y P)
    (hYe : Integrable (fun ω => Y ω * Real.exp (c * Y ω)) P) :
    Integrable (fun ω => Real.exp (c * Y ω)) P := by
  refine ((integrable_const (Real.exp |c|)).add hYe.norm).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hY.const_mul c)) (.of_forall fun ω => ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  rcases le_total |Y ω| 1 with h | h
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) h
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (le_mul_of_one_le_left (Real.exp_pos _).le h)

/-- **The change of the mean under an exponential tilt.** If the density is written as
`exp (c (Y - y₀))`, then `c (E_Q Y - E_P Y)` is the mean for `P` of `w (exp w - 1)`, where
`w = c (Y - y₀)`. -/
private theorem exists_mul_integral_tilted_sub_eq (hY : Integrable Y P)
    (hYe : Integrable (fun ω => Y ω * Real.exp (c * Y ω)) P) (hc : c ≠ 0) :
    ∃ y₀ : ℝ, Integrable (fun ω => c * (Y ω - y₀) * (Real.exp (c * (Y ω - y₀)) - 1)) P ∧
      c * (∫ ω, Y ω ∂P.tilted (fun ω => c * Y ω) - ∫ ω, Y ω ∂P) =
        ∫ ω, c * (Y ω - y₀) * (Real.exp (c * (Y ω - y₀)) - 1) ∂P := by
  have hexp := integrable_exp_mul_of_integrable_mul_exp_mul hY.1 hYe
  have hZ := integral_exp_pos hexp
  set Z := ∫ ω, Real.exp (c * Y ω) ∂P with hZdef
  refine ⟨Real.log Z / c, ?_⟩
  have e : (fun ω => c * (Y ω - Real.log Z / c) * (Real.exp (c * (Y ω - Real.log Z / c)) - 1)) =
      fun ω => c / Z * (Y ω * Real.exp (c * Y ω)) - Real.log Z / Z * Real.exp (c * Y ω) -
        (c * Y ω - Real.log Z) := by
    ext ω
    rw [show c * (Y ω - Real.log Z / c) = c * Y ω - Real.log Z by field_simp, Real.exp_sub,
      Real.exp_log hZ]
    ring
  have i1 := (hYe.const_mul (c / Z)).sub (hexp.const_mul (Real.log Z / Z))
  have i2 := (hY.const_mul c).sub (integrable_const (Real.log Z))
  have e1 := integral_sub i1 i2
  have e2 := integral_sub (hYe.const_mul (c / Z)) (hexp.const_mul (Real.log Z / Z))
  have e3 := integral_sub (hY.const_mul c) (integrable_const (Real.log Z))
  have e4 : ∫ ω, Y ω ∂P.tilted (fun ω => c * Y ω) = (∫ ω, Y ω * Real.exp (c * Y ω) ∂P) / Z := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (.of_forall fun ω => by simp only [smul_eq_mul, ← hZdef]; ring)
  simp only [Pi.sub_apply] at e1
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hZdef, e4]
  field_simp
  ring

/-- **An exponential tilt moves the mean by at least the variance of a truncation.** Let `Q` have
density proportional to `exp (c Y)` for `P`, and let `g` be `1`-Lipschitz with
`|g x - g y| ≤ 2 r`, where `|c| r ≤ 1`. Then `c (E_Q Y - E_P Y) ≥ (c ^ 2 / 3) Var_P (g ∘ Y)`.

Write the density as `exp (c (Y - y₀))`. It has mean `1` for `P`, so the left side is the mean of
`w (exp w - 1)` for `w = c (Y - y₀)`. This is at least the mean of `min (w ^ 2) 4 / 3`, which is
at least `(c ^ 2 / 3)` times the mean of `(g Y - g y₀) ^ 2`. -/
theorem sq_div_three_mul_variance_comp_le (hY : Integrable Y P)
    (hYe : Integrable (fun ω => Y ω * Real.exp (c * Y ω)) P) (hg : LipschitzWith 1 g)
    (hgr : ∀ x y, |g x - g y| ≤ 2 * r) (hcr : |c| * r ≤ 1) :
    c ^ 2 / 3 * Var[fun ω => g (Y ω); P] ≤
      c * (∫ ω, Y ω ∂P.tilted (fun ω => c * Y ω) - ∫ ω, Y ω ∂P) := by
  have hr : 0 ≤ r := by linarith [(abs_nonneg _).trans (hgr 0 0)]
  have hgY : AEStronglyMeasurable (fun ω => g (Y ω)) P :=
    hg.continuous.comp_aestronglyMeasurable hY.1
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨y₀, hi, hmean⟩ := exists_mul_integral_tilted_sub_eq hY hYe hc
  have hsq (ω : Ω) : (g (Y ω) - g y₀) ^ 2 ≤ (2 * r) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgr _ _) 2
  have hgm := hgY.sub (aestronglyMeasurable_const (b := g y₀))
  have hb : Integrable (fun ω => (g (Y ω) - g y₀) ^ 2) P :=
    .of_bound (hgm.pow 2) ((2 * r) ^ 2) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq ω)
  have hvar : Var[fun ω => g (Y ω); P] ≤ ∫ ω, (g (Y ω) - g y₀) ^ 2 ∂P := by
    rw [← variance_sub_const hgY (g y₀)]
    exact variance_le_expectation_sq hgm
  rw [hmean]
  refine (mul_le_mul_of_nonneg_left hvar (by positivity)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hb.const_mul _) hi fun ω => ?_
  refine le_trans ?_ (Real.min_sq_four_div_three_le _)
  have h1 : (g (Y ω) - g y₀) ^ 2 ≤ (Y ω - y₀) ^ 2 := by
    have h := hg.dist_le_mul (Y ω) y₀
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact sq_le_sq.2 h
  have h3 : c ^ 2 * r ^ 2 ≤ 1 := by
    rw [← sq_abs c, ← mul_pow]
    exact pow_le_one₀ (by positivity) hcr
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (le_min ?_ ?_) (by norm_num)
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  · nlinarith [mul_le_mul_of_nonneg_left (hsq ω) (sq_nonneg c)]

end ProbabilityTheory
