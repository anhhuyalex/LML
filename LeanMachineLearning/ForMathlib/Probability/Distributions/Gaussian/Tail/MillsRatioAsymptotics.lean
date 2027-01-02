/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.CellMoments
import TauCeti.Probability.Distributions.Gaussian.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.PositivePartSquare

/-!
# The inverse Mills ratio of a widely spread Gaussian variable

Let `A v = p v / P (ξ ≥ v)` be the inverse Mills ratio of a standard Gaussian variable `ξ` with
density `p`. It differs from the positive part of `v` by a bounded amount. So for large `x` the
second moment of `A (T √(1 + x) - √x z)`, for `z` standard Gaussian, is close to `x` times the
second moment of the positive part of `z + T`.

## Main results

* `ProbabilityTheory.max_zero_le_gaussianPDFReal_div_measureReal_Ici` and
  `ProbabilityTheory.exists_gaussianPDFReal_div_measureReal_Ici_le_max_add`: the comparison of
  the inverse Mills ratio with the positive part.
* `ProbabilityTheory.integral_max_sub_zero_sq_eq`: reflection of the positive part.
* `ProbabilityTheory.tendsto_integral_sq_inverse_mills_div_atTop`: the limit.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

/-- The inverse Mills ratio is at least the positive part. -/
theorem max_zero_le_gaussianPDFReal_div_measureReal_Ici (v : ℝ) : max v 0 ≤ mills v :=
  max_le ((le_div_iff₀ (measureReal_gaussianReal_Ici_pos v)).2
    (mul_measureReal_gaussianReal_Ici_le v)) (gaussianPDFReal_div_measureReal_Ici_nonneg v)

/-- The inverse Mills ratio exceeds the positive part by at most a constant. -/
theorem exists_gaussianPDFReal_div_measureReal_Ici_le_max_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, mills v ≤ max v 0 + C := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  refine ⟨C, hC0, fun v => ?_⟩
  rcases le_total v 0 with hv | hv
  · have h0 := hC 0
    rw [abs_zero, add_zero] at h0
    rw [max_eq_right hv, zero_add]
    exact (monotone_gaussianPDFReal_div_measureReal_Ici hv).trans h0
  · rw [max_eq_left hv, add_comm]
    exact (hC v).trans_eq (by rw [abs_of_nonneg hv])

/-- The standard Gaussian density at `a ≥ |v|` is at most the density at `v`. -/
private theorem gaussianPDFReal_zero_one_le_of_abs_le {v a : ℝ} (h : |v| ≤ a) :
    gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 v := by
  refine (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 (abs_nonneg v)
    ((abs_nonneg v).trans h) h).trans_eq ?_
  rcases abs_choice v with hv | hv <;> simp [hv, gaussianPDFReal]

/-- The first moment of the standard Gaussian law on the reflected half-line `(-∞, -a)`, about the
point `-c`. -/
private theorem setIntegral_Iio_neg_add_gaussianReal (a c : ℝ) :
    ∫ x in Iio (-a), (x + c) ∂gaussianReal 0 1 =
      -gaussianPDFReal 0 1 a + c * (gaussianReal 0 1).real (Ici a) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsym : (gaussianReal 0 1).real (Iic (-a)) = (gaussianReal 0 1).real (Ici a) := by
    conv_rhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici]
  have hpdfneg : gaussianPDFReal 0 1 (-a) = gaussianPDFReal 0 1 a := by simp [gaussianPDFReal]
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  simp_rw [show ∀ x : ℝ, x + c = (x - -a) + (c - a) from fun x => by ring]
  rw [integral_add (show Integrable (fun x : ℝ => x - -a) (gaussianReal 0 1) from
        hid.sub (integrable_const _)).integrableOn
      (integrableOn_const (measure_ne_top _ _)), setIntegral_Iic_sub_gaussianReal,
    setIntegral_const, cdf_eq_real, smul_eq_mul, hsym, hpdfneg]
  ring

/-- The reflected form of the upper bound: a weight equal to one on `[v, ∞)` and at most one has
`-mills v * E w ≤ E g w`. -/
private theorem neg_mills_mul_le_integral_id_mul_gaussianReal {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {v : ℝ} (hwv : ∀ x, v ≤ x → w x = 1) :
    -(mills v * ∫ x, w x ∂gaussianReal 0 1) ≤ ∫ x, x * w x ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1 with hγ
  set m : ℝ := mills v with hm
  have hmv : max v 0 ≤ m := max_zero_le_gaussianPDFReal_div_measureReal_Ici v
  have hid : Integrable (fun x : ℝ => x) γ := (memLp_id_gaussianReal 1).integrable le_rfl
  have hwi : Integrable w γ := .of_bound hw.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  have hxw : Integrable (fun x => x * w x) γ :=
    hid.mul_bdd (c := 1) hw.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  have hP : m * γ.real (Ici v) = gaussianPDFReal 0 1 v :=
    div_mul_cancel₀ _ (measureReal_gaussianReal_Ici_pos v).ne'
  have hIci (c : ℝ) (a : ℝ) : ∫ x in Ici a, (x + c) ∂γ = gaussianPDFReal 0 1 a + c * γ.real (Ici
      a) := by
    rw [integral_add hid.integrableOn (integrableOn_const (measure_ne_top _ _)),
      setIntegral_Ici_id_gaussianReal, setIntegral_const, smul_eq_mul, mul_comm]
  have hint (c : ℝ) : Integrable (fun x => (x + c) * w x) γ := by
    simpa only [add_mul] using hxw.fun_add (hwi.const_mul c)
  have hsplit (c : ℝ) : ∫ x, (x + c) * w x ∂γ = (∫ x, x * w x ∂γ) + c * ∫ x, w x ∂γ := by
    simp only [add_mul]
    rw [integral_add hxw (hwi.const_mul c), integral_const_mul]
  have hind (c : ℝ) (a : ℝ) : Integrable ((Ici a).indicator fun x => x + c) γ :=
    (hid.fun_add (integrable_const c)).indicator measurableSet_Ici
  set a : ℝ := max (-v) m with ha
  have hind' : Integrable ((Iio (-a)).indicator fun x => x + m) γ :=
    (hid.fun_add (integrable_const m)).indicator measurableSet_Iio
  have hle : ∫ x, ((Ici v).indicator (fun x => x + m) x +
      (Iio (-a)).indicator (fun x => x + m) x) ∂γ ≤ ∫ x, (x + m) * w x ∂γ := by
    refine integral_mono ((hind m v).fun_add hind') (hint m) fun x => ?_
    have hav : -a ≤ v := neg_le.1 (le_max_left _ _)
    by_cases hx : v ≤ x
    · simp [hx, hwv x hx, (hav.trans hx).not_gt]
    by_cases hx' : x < -a
    · have h0 : x + m ≤ 0 := by linarith [le_max_right (-v) m]
      simpa [hx, hx'] using (show x + m ≤ (x + m) * w x by nlinarith [hw1 x])
    · have h0 : 0 ≤ x + m ∨ w x = 0 := by
        rcases le_or_gt 0 (x + m) with h | h
        · exact .inl h
        · exact absurd (lt_min (not_le.1 hx) (by linarith : x < -m))
            (by rwa [show min v (-m) = -a by rw [ha, ← min_neg_neg, neg_neg]])
      rcases h0 with h0 | h0
      · simpa [hx, hx'] using mul_nonneg h0 (hw0 x)
      · simp [hx, hx', h0]
  rw [integral_add (hind m v) hind', integral_indicator measurableSet_Ici,
    integral_indicator measurableSet_Iio, hIci, setIntegral_Iio_neg_add_gaussianReal, ← hγ,
      hsplit] at hle
  have hpdf : gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 v :=
    gaussianPDFReal_zero_one_le_of_abs_le <| abs_le.2 ⟨by linarith [le_max_left (-v) m],
      (le_max_left v 0).trans (hmv.trans (le_max_right _ _))⟩
  have h1 : 0 ≤ m * γ.real (Ici a) := mul_nonneg ((le_max_right _ _).trans hmv) measureReal_nonneg
  linarith [gaussianPDFReal_nonneg 0 1 v]

/-- **The mean of a standard Gaussian reweighted by a soft half-line** is at most the inverse Mills
ratio in absolute value: if `1_[v, ∞) ≤ w ≤ 1`, then `|E g w(g)| ≤ (φ(v) / P(g ≥ v)) E w(g)`. The
indicator of `[v, ∞)` gives equality. The upper bound is
`integral_id_mul_div_integral_le_gaussianPDFReal_div`; the lower bound needs `w ≤ 1`. Talagrand,
*Mean Field Models for Spin Glasses*, Volume II, (9.68), has the weaker bound `L (v² + 1)` for the
square of the quotient. -/
theorem abs_integral_id_mul_gaussianReal_le_mills {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {v : ℝ} (hwv : ∀ x, v ≤ x → w x = 1) :
    |∫ x, x * w x ∂gaussianReal 0 1| ≤ mills v * ∫ x, w x ∂gaussianReal 0 1 := by
  have hwi : Integrable w (gaussianReal 0 1) := .of_bound hw.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  have hxw : Integrable (fun x => x * w x) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).mul_bdd (c := 1) hw.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  refine abs_le.2 ⟨neg_mills_mul_le_integral_id_mul_gaussianReal hw hw0 hw1 hwv, ?_⟩
  have hpos : 0 < ∫ x, w x ∂gaussianReal 0 1 := by
    refine (measureReal_gaussianReal_Ici_pos v).trans_le ?_
    rw [← integral_indicator_one measurableSet_Ici]
    exact integral_mono ((integrable_const 1).indicator measurableSet_Ici) hwi fun x =>
      indicator_le' (fun y hy => (hwv y hy).ge) (fun y _ => hw0 y) x
  exact (div_le_iff₀ hpos).1
    (integral_id_mul_div_integral_le_gaussianPDFReal_div hw0 hwv hwi hxw)

/-- Reflection: the positive parts of `T - z` and `z + T` have the same second moment. -/
theorem integral_max_sub_zero_sq_eq (T : ℝ) :
    ∫ z, max (T - z) 0 ^ 2 ∂(gaussianReal 0 1) = ∫ z, max (z + T) 0 ^ 2 ∂(gaussianReal 0 1) := by
  simpa [add_comm, sub_eq_add_neg] using integral_max_add_neg_mul_sq_gaussianReal T 1

/-- The argument of the inverse Mills ratio, with the factor `√x` taken out. -/
private theorem mul_sqrt_one_add_add_eq (T : ℝ) {x : ℝ} (hx : 0 < x) (z : ℝ) :
    T * Real.sqrt (1 + x) + -Real.sqrt x * z =
      Real.sqrt x * (T * Real.sqrt (1 + x⁻¹) - z) := by
  have h1 : Real.sqrt (1 + x) = Real.sqrt x * Real.sqrt (1 + x⁻¹) := by
    rw [← Real.sqrt_mul hx.le]
    congr 1
    field_simp
    ring
  rw [h1]
  ring

/-- The inverse Mills ratio at `√x w`, divided by `√x`, is close to the positive part of `w`. -/
private theorem inverse_mills_sqrt_mul_div_sqrt_bounds {C : ℝ}
    (hC : ∀ v, mills v ≤ max v 0 + C) {x : ℝ} (hx : 0 < x) (w : ℝ) :
    max w 0 ≤ mills (Real.sqrt x * w) / Real.sqrt x ∧
      mills (Real.sqrt x * w) / Real.sqrt x ≤ max w 0 + C / Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hmax : max (Real.sqrt x * w) 0 = max w 0 * Real.sqrt x := by
    rw [mul_comm (Real.sqrt x), max_mul_of_nonneg _ _ hs.le, zero_mul]
  constructor
  · rw [le_div_iff₀ hs, ← hmax]
    exact max_zero_le_gaussianPDFReal_div_measureReal_Ici _
  · rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne', ← hmax]
    exact hC _

/-- **The second moment of the inverse Mills ratio of a widely spread Gaussian variable.**
As `x → ∞`, `x⁻¹ 𝔼 A (T √(1 + x) - √x z) ^ 2 → 𝔼 (z + T)₊ ^ 2`. -/
theorem tendsto_integral_sq_inverse_mills_div_atTop (T : ℝ) :
    Tendsto (fun x => (∫ z, mills (T * Real.sqrt (1 + x) + -Real.sqrt x * z) ^ 2
      ∂(gaussianReal 0 1)) / x) atTop (𝓝 (∫ z, max (z + T) 0 ^ 2 ∂(gaussianReal 0 1))) := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le_max_add
  rw [← integral_max_sub_zero_sq_eq]
  set w : ℝ → ℝ → ℝ := fun x z => T * Real.sqrt (1 + x⁻¹) - z with hw
  have harg {x : ℝ} (hx : 0 < x) (z : ℝ) :
      T * Real.sqrt (1 + x) + -Real.sqrt x * z = Real.sqrt x * w x z :=
    mul_sqrt_one_add_add_eq T hx z
  have hbounds {x : ℝ} (hx : 0 < x) (z : ℝ) :=
    inverse_mills_sqrt_mul_div_sqrt_bounds hC hx (w x z)
  have heq : (fun x => ∫ z, (mills (Real.sqrt x * w x z) / Real.sqrt x) ^ 2 ∂(gaussianReal 0 1))
      =ᶠ[atTop] fun x => (∫ z, mills (T * Real.sqrt (1 + x) + -Real.sqrt x * z) ^ 2
        ∂(gaussianReal 0 1)) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [div_pow, Real.sq_sqrt hx.le, integral_div, harg hx]
  refine Tendsto.congr' heq ?_
  have hdom : Integrable (fun z => (|T| * 2 + |z| + C) ^ 2) (gaussianReal 0 1) := by
    have h : MemLp (fun z : ℝ => |T| * 2 + |z| + C) 2 (gaussianReal 0 1) :=
      ((memLp_const _).add (memLp_id_gaussianReal 2).abs).add (memLp_const C)
    exact h.integrable_sq
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun x => ?_) ?_ hdom (ae_of_all _ fun z => ?_)
  · have hmm := monotone_gaussianPDFReal_div_measureReal_Ici.measurable
    exact ((hmm.comp (by fun_prop : Measurable fun z => Real.sqrt x * w x z)).div_const
      _).pow_const 2 |>.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with x hx
    refine ae_of_all _ fun z => ?_
    have hx0 : 0 < x := one_pos.trans_le hx
    obtain ⟨h1, h2⟩ := hbounds hx0 z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ ((le_max_right _ _).trans h1) (h2.trans (add_le_add ?_ ?_)) 2
    · have h3 : Real.sqrt (1 + x⁻¹) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith only [inv_le_one_of_one_le₀ hx]
      refine max_le ?_ (by positivity)
      have h4 : T * Real.sqrt (1 + x⁻¹) ≤ |T| * 2 :=
        mul_le_mul (le_abs_self T) h3 (Real.sqrt_nonneg _) (abs_nonneg _)
      linarith only [h4, neg_abs_le z, hw]
    · exact div_le_self hC0 (Real.one_le_sqrt.2 hx)
  · have hwt : Tendsto (fun x => w x z) atTop (𝓝 (T - z)) := by
      have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + x⁻¹)) atTop (𝓝 1) := by
        have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
        rw [add_zero] at this
        simpa using this.sqrt
      simpa using (h1.const_mul T).sub_const z
    have hmax := hwt.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hCt : Tendsto (fun x => max (w x z) 0 + C / Real.sqrt x) atTop
        (𝓝 (max (T - z) 0)) := by
      simpa using hmax.add (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax hCt ?_ ?_).pow 2
    · filter_upwards [eventually_gt_atTop 0] with x hx using (hbounds hx z).1
    · filter_upwards [eventually_gt_atTop 0] with x hx using (hbounds hx z).2

end ProbabilityTheory
