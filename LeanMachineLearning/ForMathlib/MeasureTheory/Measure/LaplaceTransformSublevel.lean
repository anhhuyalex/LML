/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The Laplace transform of a function and the measures of its sublevel sets

For a measure `μ` and a function `f`, the integral `∫ exp (-k f) dμ` and the numbers
`μ {f ≤ r}` determine each other on an exponential scale. The measure need not be finite, so the
results apply to Lebesgue measure on a Euclidean space and `f = ‖·‖²`.

## Main results

* `MeasureTheory.measure_le_le_exp_mul_lintegral_exp_neg`: Chebyshev's inequality,
  `μ {f ≤ r} ≤ exp (k r) ∫ exp (-k f) dμ` for `k ≥ 0`.
* `MeasureTheory.lintegral_exp_neg_le_of_forall_measure_le`: in the other direction,
  `∫ exp (-k f) dμ ≤ k / (k - k') sup_{r > 0} exp (-k' r) μ {f ≤ r}` for `f ≥ 0` and `0 ≤ k' < k`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

/-- **Chebyshev's inequality for sublevel sets**, for any measure. -/
theorem measure_le_le_exp_mul_lintegral_exp_neg (hf : AEMeasurable f μ) {k : ℝ} (hk : 0 ≤ k)
    (r : ℝ) :
    μ {x | f x ≤ r} ≤
      ENNReal.ofReal (Real.exp (k * r)) * ∫⁻ x, ENNReal.ofReal (Real.exp (-k * f x)) ∂μ := by
  rw [← lintegral_const_mul'' _ (by fun_prop)]
  refine (measure_mono fun x hx => ?_).trans
    ((one_mul _).ge.trans (mul_meas_ge_le_lintegral₀ (by fun_prop) 1))
  have h := mul_le_mul_of_nonneg_left (show f x ≤ r from hx) hk
  rw [mem_ofPred_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith only [h]))

/-- `exp (-k a)` is the integral of `k exp (-k r)` over `r ≥ a`. -/
private theorem lintegral_Ioi_indicator_mul_exp {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    ∫⁻ r in Ioi (0 : ℝ), (Ici a).indicator (fun r => ENNReal.ofReal (k * Real.exp (-k * r))) r =
      ENNReal.ofReal (Real.exp (-k * a)) := by
  have hint : IntegrableOn (fun r => k * Real.exp (-k * r)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) a).const_mul k
  have hval : ∫⁻ r in Ioi a, ENNReal.ofReal (k * Real.exp (-k * r)) =
      ENNReal.ofReal (k * (-Real.exp (-k * a) / -k)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => by positivity),
      integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hk)]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    setLIntegral_congr (t := Ioi a), hval]
  · congr 1
    field_simp
  · refine (ae_eq_set_inter Ioi_ae_eq_Ici.symm (.refl _ (Ioi 0))).trans ?_
    rw [inter_eq_left.2 (Ioi_subset_Ioi ha)]

/-- **The Laplace transform is bounded by the measures of the sublevel sets.** If `f ≥ 0` and
`exp (-k' r) μ {f ≤ r} ≤ C` for every `r > 0`, then `∫ exp (-k f) dμ ≤ k / (k - k') C` for every
`k > k'`. -/
theorem lintegral_exp_neg_le_of_forall_measure_le [SFinite μ] (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {k k' : ℝ} (hk : 0 < k) (hkk : k' < k) {C : ℝ≥0∞}
    (hC : ∀ r, 0 < r → ENNReal.ofReal (Real.exp (-k' * r)) * μ {x | f x ≤ r} ≤ C) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-k * f x)) ∂μ ≤ ENNReal.ofReal (k / (k - k')) * C := by
  have hd : 0 < k - k' := sub_pos.2 hkk
  have hm : MeasurableSet {p : Ω × ℝ | f p.1 ≤ p.2} :=
    measurableSet_le (hf.comp measurable_fst) measurable_snd
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x r => (Ici (f x)).indicator (fun r => ENNReal.ofReal (k * Real.exp (-k * r))) r)
    ((Measurable.indicator (f := fun p : Ω × ℝ => ENNReal.ofReal (k * Real.exp (-k * p.2)))
      (by fun_prop) hm).aemeasurable)
  simp only [lintegral_Ioi_indicator_mul_exp hk (hf0 _)] at hswap
  rw [hswap]
  have hint : IntegrableOn (fun r => k * Real.exp (-(k - k') * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).const_mul k
  calc ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x,
        (Ici (f x)).indicator (fun r => ENNReal.ofReal (k * Real.exp (-k * r))) r ∂μ
      ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (k * Real.exp (-(k - k') * r)) * C := by
        refine setLIntegral_mono (by fun_prop) fun r hr => ?_
        have e : (fun x => (Ici (f x)).indicator
            (fun r => ENNReal.ofReal (k * Real.exp (-k * r))) r) =
              {x | f x ≤ r}.indicator fun _ => ENNReal.ofReal (k * Real.exp (-k * r)) := rfl
        rw [e, lintegral_indicator_const (measurableSet_le hf measurable_const)]
        refine le_of_eq_of_le ?_ (mul_le_mul_right (hC r hr) _)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        ring_nf
    _ = ENNReal.ofReal (k / (k - k')) * C := by
        rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun r => by positivity), integral_const_mul,
          integral_exp_mul_Ioi (neg_neg_of_pos hd)]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

end MeasureTheory
