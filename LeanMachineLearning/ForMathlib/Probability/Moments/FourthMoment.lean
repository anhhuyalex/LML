/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import Mathlib.Probability.Moments.Variance

/-!
# Low moments controlled by the fourth moment

Let `f` be a real random variable with a finite fourth moment under a probability measure `P`, and
write `ℓ = (E |f|⁴)^{1/4}` for its `L⁴` norm. Lyapunov's inequality bounds every lower absolute
moment by the corresponding power of `ℓ`, and the first three central moments follow:

* `integral_abs_pow_le_rpow_integral_abs_pow_four`: `E |f|^p ≤ ℓ^p` for `p ≤ 4`
  (`integral_norm_pow_le_rpow_integral_norm_pow_four`: the same for `f` in a normed group);
* `abs_integral_le_rpow_integral_abs_pow_four`: `|E f| ≤ ℓ`
  (`norm_integral_le_rpow_integral_norm_pow_four`: the same for `f` in a normed space);
* `integral_sub_integral_sq_le_rpow_integral_abs_pow_four`: `E (f − E f)² ≤ ℓ²`;
* `abs_integral_sub_integral_pow_three_le_rpow_integral_abs_pow_four`:
  `|E (f − E f)³| ≤ 8 ℓ³`.

These are the moment inputs of a third-order Taylor expansion in which the error is a fourth
moment, as in Talagrand's approximate integration by parts (*Spin Glasses*, Section 4.6).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}

/-- **Lyapunov's inequality with natural exponents up to four**, for `g` valued in any normed
group: `E ‖g‖^p ≤ ((E ‖g‖⁴)^{1/4})^p` for `p ≤ 4`. -/
theorem integral_norm_pow_le_rpow_integral_norm_pow_four {E : Type*} [NormedAddCommGroup E]
    {g : Ω → E} (hg : Integrable (fun x => ‖g x‖ ^ 4) P) {p : ℕ} (hp : p ≤ 4) :
    ∫ x, ‖g x‖ ^ p ∂P ≤ ((∫ x, ‖g x‖ ^ 4 ∂P) ^ (4⁻¹ : ℝ)) ^ p := by
  have hI0 : 0 ≤ ∫ x, ‖g x‖ ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have h := (integral_rpow_le_integral_rpow_rpow (f := fun x => ‖g x‖) (p := p) (q := 4)
    (μ := P) (Nat.cast_nonneg p) (by exact_mod_cast hp) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa only [Real.rpow_ofNat] using hg)).2
  simp only [Real.rpow_natCast, Real.rpow_ofNat] at h
  rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hI0, inv_mul_eq_div]
  exact h

/-- **Lyapunov's inequality with natural exponents up to four:** `E |f|^p ≤ ((E |f|⁴)^{1/4})^p`
for `p ≤ 4`. The real case of `integral_norm_pow_le_rpow_integral_norm_pow_four`. -/
theorem integral_abs_pow_le_rpow_integral_abs_pow_four
    (hf : Integrable (fun x => |f x| ^ 4) P) {p : ℕ} (hp : p ≤ 4) :
    ∫ x, |f x| ^ p ∂P ≤ ((∫ x, |f x| ^ 4 ∂P) ^ (4⁻¹ : ℝ)) ^ p := by
  simpa only [Real.norm_eq_abs] using integral_norm_pow_le_rpow_integral_norm_pow_four (g := f)
    (by simpa only [Real.norm_eq_abs] using hf) hp

/-- **The mean is at most the `L⁴` norm**, for `g` valued in any real normed space:
`‖E g‖ ≤ (E ‖g‖⁴)^{1/4}`. -/
theorem norm_integral_le_rpow_integral_norm_pow_four {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Ω → E} (hg : Integrable (fun x => ‖g x‖ ^ 4) P) :
    ‖∫ x, g x ∂P‖ ≤ (∫ x, ‖g x‖ ^ 4 ∂P) ^ (4⁻¹ : ℝ) := by
  calc ‖∫ x, g x ∂P‖ ≤ ∫ x, ‖g x‖ ^ 1 ∂P := by simpa using norm_integral_le_integral_norm g
    _ ≤ ((∫ x, ‖g x‖ ^ 4 ∂P) ^ (4⁻¹ : ℝ)) ^ 1 :=
        integral_norm_pow_le_rpow_integral_norm_pow_four hg (by norm_num)
    _ = _ := pow_one _

/-- **The mean is at most the `L⁴` norm:** `|E f| ≤ (E |f|⁴)^{1/4}`. The real case of
`norm_integral_le_rpow_integral_norm_pow_four`. -/
theorem abs_integral_le_rpow_integral_abs_pow_four (hf : Integrable (fun x => |f x| ^ 4) P) :
    |∫ x, f x ∂P| ≤ (∫ x, |f x| ^ 4 ∂P) ^ (4⁻¹ : ℝ) := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_rpow_integral_norm_pow_four (g := f)
    (by simpa only [Real.norm_eq_abs] using hf)

/-- **The variance is at most the squared `L⁴` norm:** `E (f − E f)² ≤ ((E |f|⁴)^{1/4})²`. -/
theorem integral_sub_integral_sq_le_rpow_integral_abs_pow_four (hf : MemLp f 4 P) :
    ∫ x, (f x - ∫ y, f y ∂P) ^ 2 ∂P ≤ ((∫ x, |f x| ^ 4 ∂P) ^ (4⁻¹ : ℝ)) ^ 2 := by
  have h4 : Integrable (fun x => |f x| ^ 4) P := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (by norm_num)
  have h2 : MemLp f 2 P := hf.mono_exponent (by norm_num)
  calc ∫ x, (f x - ∫ y, f y ∂P) ^ 2 ∂P = variance f P :=
        (variance_eq_integral h2.aemeasurable).symm
    _ ≤ ∫ x, f x ^ 2 ∂P := variance_le_expectation_sq h2.aestronglyMeasurable
    _ = ∫ x, |f x| ^ 2 ∂P := by simp only [sq_abs]
    _ ≤ _ := integral_abs_pow_le_rpow_integral_abs_pow_four h4 (by norm_num)

/-- **The third central moment is at most eight times the cubed `L⁴` norm:**
`|E (f − E f)³| ≤ 8 ((E |f|⁴)^{1/4})³`, from `|a − b|³ ≤ 4 (|a|³ + |b|³)`. -/
theorem abs_integral_sub_integral_pow_three_le_rpow_integral_abs_pow_four (hf : MemLp f 4 P) :
    |∫ x, (f x - ∫ y, f y ∂P) ^ 3 ∂P| ≤ 8 * ((∫ x, |f x| ^ 4 ∂P) ^ (4⁻¹ : ℝ)) ^ 3 := by
  have h4 : Integrable (fun x => |f x| ^ 4) P := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (by norm_num)
  have h3 : Integrable (fun x => |f x| ^ 3) P := by
    simpa only [Real.norm_eq_abs] using
      (hf.mono_exponent (by norm_num : ((3 : ℕ) : ENNReal) ≤ 4)).integrable_norm_pow
        (by norm_num)
  set m := ∫ y, f y ∂P
  set ℓ := (∫ x, |f x| ^ 4 ∂P) ^ (4⁻¹ : ℝ)
  have hm3 : |m| ^ 3 ≤ ℓ ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_rpow_integral_abs_pow_four h4) 3
  have hpt : ∀ x, |(f x - m) ^ 3| ≤ 4 * (|f x| ^ 3 + |m| ^ 3) := fun x => by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3).trans
      (add_pow_three_le (abs_nonneg _) (abs_nonneg _))
  calc |∫ x, (f x - m) ^ 3 ∂P| ≤ ∫ x, |(f x - m) ^ 3| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, 4 * (|f x| ^ 3 + |m| ^ 3) ∂P := integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) ((h3.add (integrable_const _)).const_mul _)
        (ae_of_all _ hpt)
    _ = 4 * (∫ x, |f x| ^ 3 ∂P + |m| ^ 3) := by
        rw [integral_const_mul, integral_add h3 (integrable_const _), integral_const]
        rw [probReal_univ, one_smul]
    _ ≤ 4 * (ℓ ^ 3 + ℓ ^ 3) := by
        gcongr
        exact integral_abs_pow_le_rpow_integral_abs_pow_four h4 (by norm_num)
    _ = 8 * ℓ ^ 3 := by ring

end ProbabilityTheory
