/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The characteristic function of `exp (-β n X)` for `X` uniform on `[0, 1]` and large `n`

Let `X` be uniform on `[0, 1]`. The substitution `x ↦ n x` gives
`E exp (i v e^{-β n X}) - 1 = n⁻¹ ∫₀ⁿ (exp (i v e^{-β x}) - 1) dx`.
For large `n` this is close to `n⁻¹ ψ(v)` with `ψ(v) = ∫₀^∞ (exp (i v e^{-β x}) - 1) dx`. The
function `ψ` is the exponent of the characteristic function of `∑ᵢ exp (-β ξᵢ)`, where the `ξᵢ` are
the points of a Poisson process of rate one on `[0, ∞)`. This file proves the bounds that are needed
to pass to this limit for weighted sums of independent copies.

## Main statements

* `ProbabilityTheory.norm_integral_Ioi_cexp_exp_neg_le`: `|∫_c^∞ (…) dx| ≤ |v| e^{-β c} / β`.
* `ProbabilityTheory.lipschitzWith_integral_Ioi_cexp_exp_neg`: `y ↦ ψ(s y)` is `|s| / β`-Lipschitz.
* `ProbabilityTheory.norm_charFun_map_exp_neg_mul_sub_one_le`: the characteristic function differs
  from `1` by at most `|v| / (β n)`.
* `ProbabilityTheory.norm_charFun_map_exp_neg_mul_sub_le`: its distance from `1 + n⁻¹ ψ(v)` is at
  most `n⁻¹ |v| e^{-β n} / β`.
-/

public section

open MeasureTheory Set

namespace Complex

/-- The map `a ↦ exp (i a)` on the real line is `1`-Lipschitz. -/
theorem norm_exp_ofReal_mul_I_sub_exp_ofReal_mul_I_le (a b : ℝ) :
    ‖exp ((a : ℂ) * I) - exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h : exp ((a : ℂ) * I) - exp ((b : ℂ) * I) =
      exp ((b : ℂ) * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]; push_cast; ring_nf
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end Complex

namespace ProbabilityTheory

variable {β : ℝ}

/-- The integrand of `ψ` is Lipschitz in `v`, with the integrable constant `e^{-β x}`. -/
private lemma norm_cexp_exp_neg_sub_le (v w x : ℝ) :
    ‖(Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1) -
      (Complex.exp (((w * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
      |v - w| * Real.exp (-β * x) := by
  rw [sub_sub_sub_cancel_right]
  refine (Complex.norm_exp_ofReal_mul_I_sub_exp_ofReal_mul_I_le _ _).trans_eq ?_
  rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma norm_cexp_exp_neg_le (v x : ℝ) :
    ‖Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
      |v| * Real.exp (-β * x) := by
  simpa using norm_cexp_exp_neg_sub_le (β := β) v 0 x

/-- For `β > 0` the function `x ↦ exp (i v e^{-β x}) - 1` is integrable on every half-line
`(c, ∞)`. -/
theorem integrableOn_Ioi_cexp_exp_neg (hβ : 0 < β) (v c : ℝ) :
    IntegrableOn (fun x : ℝ => Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1)
      (Ioi c) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ) c).const_mul |v|).mono'
    (by fun_prop) (ae_of_all _ fun x => norm_cexp_exp_neg_le v x)

private lemma integral_Ioi_mul_exp_neg_mul (hβ : 0 < β) (v c : ℝ) :
    ∫ x in Ioi c, |v| * Real.exp (-β * x) = |v| * Real.exp (-β * c) / β := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hβ), neg_div_neg_eq, mul_div_assoc]

/-- `|∫_c^∞ (exp (i v e^{-β x}) - 1) dx| ≤ |v| e^{-β c} / β`. -/
theorem norm_integral_Ioi_cexp_exp_neg_le (hβ : 0 < β) (v c : ℝ) :
    ‖∫ x in Ioi c, (Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
      |v| * Real.exp (-β * c) / β :=
  (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ) c).const_mul |v|)
    (ae_of_all _ fun x => norm_cexp_exp_neg_le v x)).trans_eq (integral_Ioi_mul_exp_neg_mul hβ v c)

/-- The function `y ↦ ∫₀^∞ (exp (i s y e^{-β x}) - 1) dx` is Lipschitz with constant `|s| / β`. -/
theorem lipschitzWith_integral_Ioi_cexp_exp_neg (hβ : 0 < β) (s : ℝ) :
    LipschitzWith (Real.toNNReal (|s| / β)) fun y : ℝ => ∫ x in Ioi (0 : ℝ),
      (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  simp only [← mul_assoc s]
  rw [dist_eq_norm, ← integral_sub (integrableOn_Ioi_cexp_exp_neg hβ _ 0)
    (integrableOn_Ioi_cexp_exp_neg hβ _ 0)]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ) 0).const_mul |s * y - s * z|)
    (ae_of_all _ fun x => norm_cexp_exp_neg_sub_le _ _ x)).trans_eq ?_
  rw [integral_Ioi_mul_exp_neg_mul hβ, Real.coe_toNNReal _ (by positivity), ← mul_sub]
  simp only [Real.dist_eq, abs_mul, mul_zero, Real.exp_zero]
  ring

/-- The law of the weight `exp (-γ X)` for `X` uniform on `[0, 1]`. -/
local notation "ρ[" γ "]" =>
  Measure.map (fun x : ℝ => Real.exp (-(γ * x))) (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- **The characteristic function of `exp (-β n X)`**, after the substitution `x ↦ n x`. -/
theorem charFun_map_exp_neg_mul_sub_one {n : ℝ} (hn : n ≠ 0) (v : ℝ) :
    charFun ρ[β * n] v - 1 = (n : ℂ)⁻¹ * ∫ x in (0 : ℝ)..n,
      (Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1) := by
  have h1 : charFun ρ[β * n] v =
      ∫ x in (0 : ℝ)..1, Complex.exp (((v * Real.exp (-β * (n * x)) : ℝ) : ℂ) * Complex.I) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast; ring_nf
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun x : ℝ =>
    Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1) hn
  rw [mul_zero, mul_one, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const, ← h1] at h2
  simpa using h2

/-- The characteristic function of `exp (-β n X)` differs from
`1 + n⁻¹ ∫₀^∞ (exp (i v e^{-β x}) - 1) dx` by at most `n⁻¹ |v| e^{-β n} / β`. -/
theorem norm_charFun_map_exp_neg_mul_sub_le (hβ : 0 < β) {n : ℝ} (hn : 0 < n) (v : ℝ) :
    ‖charFun ρ[β * n] v - 1 - (n : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ),
      (Complex.exp (((v * Real.exp (-β * x) : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
      n⁻¹ * (|v| * Real.exp (-β * n) / β) := by
  rw [charFun_map_exp_neg_mul_sub_one hn.ne', ← intervalIntegral.integral_interval_add_Ioi
    (integrableOn_Ioi_cexp_exp_neg hβ v 0) (integrableOn_Ioi_cexp_exp_neg hβ v n), ← mul_sub,
    sub_add_cancel_left]
  simp only [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le]
  exact mul_le_mul_of_nonneg_left (norm_integral_Ioi_cexp_exp_neg_le hβ v n) (by positivity)

/-- The characteristic function of `exp (-β n X)` differs from `1` by at most `|v| / (β n)`. -/
theorem norm_charFun_map_exp_neg_mul_sub_one_le (hβ : 0 < β) {n : ℝ} (hn : 0 < n) (v : ℝ) :
    ‖charFun ρ[β * n] v - 1‖ ≤ n⁻¹ * (|v| / β) := by
  have hexp := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ) 0).const_mul |v|
  simp only [charFun_map_exp_neg_mul_sub_one hn.ne', norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hn.le, intervalIntegral.integral_of_le hn.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∫ x in Ioc 0 n, |v| * Real.exp (-β * x) :=
        norm_integral_le_of_norm_le (((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ)
          0).mono_set Ioc_subset_Ioi_self).const_mul |v|)
          (ae_of_all _ fun x => norm_cexp_exp_neg_le v x)
    _ ≤ ∫ x in Ioi 0, |v| * Real.exp (-β * x) := setIntegral_mono_set hexp
        (ae_of_all _ fun x => by positivity) (.of_subset Ioc_subset_Ioi_self)
    _ = |v| / β := by
        rw [integral_Ioi_mul_exp_neg_mul hβ, mul_zero, Real.exp_zero, mul_one]

end ProbabilityTheory
