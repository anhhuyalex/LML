/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MassTransfer

/-!
# The Parisi functional near a constant order parameter

The Parisi functional of a law `μ` on `[0, 1]` is the value of a recursion at the path `Cz ∘ q`,
where `q` is the quantile function of `μ`, minus `(Cy 1 - ∫ Cy dμ) / 2`. The second term is affine
in `μ`. This file studies the functional near the point mass at `c`, that is, near a
replica-symmetric order parameter. Let `g = oneJumpSecondMoment f (Cz 1) (Cz c)` be the second
moment of the derivative along the recursion of the constant path.

If the mass `e` is moved from `c` to `v`, then the derivative of the functional at `e = 0` is
`(Cy v - Cy c - ∫ g over [Cz c, Cz v]) / 2`. For a convex terminal function, the functional is at
least its value at the point mass plus the mean of these derivatives over `v`. The consequences for
minimizers are in `ReplicaSymmetricOrderParameter.lean`.

## Main results

* `SpinGlasses.parisiFunctionalOfLaw_dirac`, `SpinGlasses.parisiFunctionalOfLaw_two_values`: the
  values at laws with one and two atoms.
* `SpinGlasses.tendsto_parisiFunctionalOfLaw_mix_sub_div`: the derivative in the mass at `v`.
* `SpinGlasses.abs_parisiFunctionalOfLaw_mix_sub_le`: a bound of the difference quotients.
* `SpinGlasses.IsStepPath.parisiFunctionalOfLaw_dirac_add_le`: the tangent.

## References

* F. Toninelli, *About the Almeida-Thouless transition line in the Sherrington-Kirkpatrick
  mean-field spin glass model*, Europhys. Lett. 60, 2002.
* [M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II], Section 13.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f Cz Cy : ℝ → ℝ} {D D₂ x : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-! ### Laws with one and two atoms -/

/-- **The value at a point mass** is the value of the recursion at a constant path. -/
theorem parisiFunctionalOfLaw_dirac (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (c : Icc (0 : ℝ) 1) : parisiFunctionalOfLaw f Cz Cy (Measure.dirac c) =
      stepPathRecursion f (Cz 1) 1 (fun p => p) κ[Cz c] - (Cy 1 - Cy c) / 2 := by
  have h := (isStepPath_const c.property.1).parisiFunctionalOfLaw_eq hf hO hzm hz0 hCy
    (by simpa using c.property.2) (μ := Measure.dirac c)
    (by rw [Measure.map_dirac' measurable_subtypeVal]; simp)
  have e : (fun p => if p = 0 then 0 else Cz (κ[(c : ℝ)] p)) = κ[Cz c] := by
    funext p; split_ifs <;> simp_all
  rw [h, e]
  simp

/-- **The value at a law with two atoms** `a ≤ b` is the value of the recursion at a path with two
values. -/
theorem parisiFunctionalOfLaw_two_values (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    {a b : Icc (0 : ℝ) 1} (hab : a ≤ b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    parisiFunctionalOfLaw f Cz Cy
        (ENNReal.ofReal x • Measure.dirac a + ENNReal.ofReal (1 - x) • Measure.dirac b) =
      stepPathRecursion f (Cz 1) 2 (twoValues x 1) (twoValues (Cz a) (Cz b)) -
        (Cy 1 - (x * Cy a + (1 - x) * Cy b)) / 2 := by
  have : IsProbabilityMeasure (ENNReal.ofReal x • Measure.dirac a +
      ENNReal.ofReal (1 - x) • Measure.dirac b) :=
    isProbabilityMeasure_ofReal_smul_add hx.1.le (sub_nonneg.2 hx.2.le) (add_sub_cancel x 1)
  have h := (isStepPath_twoValues_weight hx a.property.1 hab).parisiFunctionalOfLaw_eq hf hO hzm hz0
    hCy b.property.2 (μ := ENNReal.ofReal x • Measure.dirac a +
      ENNReal.ofReal (1 - x) • Measure.dirac b) (by
        rw [Measure.map_add _ _ measurable_subtypeVal,
          Measure.map_smul _ measurable_subtypeVal.aemeasurable,
          Measure.map_smul _ measurable_subtypeVal.aemeasurable,
          Measure.map_dirac' measurable_subtypeVal, Measure.map_dirac' measurable_subtypeVal]
        simp [Finset.sum_range_succ])
  have e : (fun p => if p = 0 then 0 else Cz (twoValues (a : ℝ) b p)) =
      twoValues (Cz a) (Cz b) := by
    funext p
    rcases p with _ | _ | p <;> simp
  rw [h, e]
  simp [Finset.sum_range_succ]

/-! ### The derivative in the mass -/

/-- **The first variation at a point mass.** If the mass `e` is moved from `c` to `v`, then the
functional has the derivative `(Cy v - Cy c - ∫ g over [Cz c, Cz v]) / 2` at `e = 0`. -/
theorem tendsto_parisiFunctionalOfLaw_mix_sub_div (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hCy : ContinuousOn Cy (Icc 0 1)) (c v : Icc (0 : ℝ) 1) :
    Tendsto (fun e : ℝ => (parisiFunctionalOfLaw f Cz Cy
        (ENNReal.ofReal (1 - e) • Measure.dirac c + ENNReal.ofReal e • Measure.dirac v) -
          parisiFunctionalOfLaw f Cz Cy (Measure.dirac c)) / e) (𝓝[>] 0)
      (𝓝 ((Cy v - Cy c - ∫ s in Cz c..Cz v, oneJumpSecondMoment f (Cz 1) (Cz c) s) / 2)) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hCz (c : Icc (0 : ℝ) 1) : 0 ≤ Cz c ∧ Cz c ≤ Cz 1 :=
    ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) c.property c.property.1),
      hzm c.property (right_mem_Icc.2 zero_le_one) c.property.2⟩
  have hd := parisiFunctionalOfLaw_dirac hm hO hzm hz0 hCy c
  rcases le_total c v with hcv | hcv
  · have h := (tendsto_stepPathRecursion_two_values_sub_div_one_sub hf hD hf' hD₂ (hCz c).1
      (hzm c.property v.property hcv) (hCz v).2).add_const ((Cy v - Cy c) / 2)
    refine (h.congr' ?_).trans_eq (by congr 1; ring)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    have h2 := parisiFunctionalOfLaw_two_values hm hO hzm hz0 hCy hcv (x := 1 - e)
      ⟨by linarith [he.2], by linarith [he.1]⟩
    rw [sub_sub_cancel] at h2
    rw [h2, hd]
    field [he.1.ne']
  · have h := (tendsto_stepPathRecursion_two_values_sub_div hf hD hf' hD₂ (hCz v).1
      (hzm v.property c.property hcv) (hCz c).2).add_const ((Cy v - Cy c) / 2)
    refine (h.congr' ?_).trans_eq (by rw [intervalIntegral.integral_symm (Cz c)]; congr 1; ring)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    rw [add_comm (ENNReal.ofReal (1 - e) • _),
      parisiFunctionalOfLaw_two_values hm hO hzm hz0 hCy hcv he, hd]
    field [he.1.ne']

/-- **The change of the functional is at most proportional to the moved mass,** with a constant that
depends on the terminal function only through the bound `D` of its derivative. -/
theorem abs_parisiFunctionalOfLaw_mix_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hCy : ContinuousOn Cy (Icc 0 1)) (c v : Icc (0 : ℝ) 1) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    |parisiFunctionalOfLaw f Cz Cy
        (ENNReal.ofReal (1 - e) • Measure.dirac c + ENNReal.ofReal e • Measure.dirac v) -
          parisiFunctionalOfLaw f Cz Cy (Measure.dirac c)| ≤
      e * ((D ^ 2 * |Cz v - Cz c| + |Cy v - Cy c|) / 2) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hCz (c : Icc (0 : ℝ) 1) : 0 ≤ Cz c ∧ Cz c ≤ Cz 1 :=
    ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) c.property c.property.1),
      hzm c.property (right_mem_Icc.2 zero_le_one) c.property.2⟩
  have hd := parisiFunctionalOfLaw_dirac hm hO hzm hz0 hCy c
  have hI (q : ℝ → ℕ → ℝ) (x a b : ℝ) (p : ℕ) :
      |∫ s in a..b, stepPathDerivSecondMoment f (Cz 1) 2 (twoValues x 1) (q s) p| ≤
        D ^ 2 * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s =>
      stepPathDerivSecondMoment f (Cz 1) 2 (twoValues x 1) (q s) p) fun s _ => ?_
    rw [Real.norm_of_nonneg (stepPathDerivSecondMoment_nonneg _ _ _ _ _ _)]
    exact stepPathDerivSecondMoment_le hf hD _ _ _ _ _
  have key {I R d : ℝ} (hI : |I| ≤ D ^ 2 * |Cz v - Cz c|) (hR : |R| = |I|)
      (h : d = e * ((R + (Cy v - Cy c)) / 2)) :
      |d| ≤ e * ((D ^ 2 * |Cz v - Cz c| + |Cy v - Cy c|) / 2) := by
    rw [h, abs_mul, abs_of_pos he.1, abs_div, abs_two]
    have h1 := abs_add_le R (Cy v - Cy c)
    have h2 := he.1.le
    gcongr
    linarith
  rcases le_total c v with hcv | hcv
  · have h2 := parisiFunctionalOfLaw_two_values hm hO hzm hz0 hCy hcv (x := 1 - e)
      ⟨by linarith [he.2], by linarith [he.1]⟩
    have h3 := stepPathRecursion_two_values_sub_left hf hD hf' hD₂ (x := 1 - e)
      ⟨by linarith [he.2], by linarith [he.1]⟩ (hCz c).1 (hzm c.property v.property hcv) (hCz v).2
    rw [sub_sub_cancel] at h2 h3
    refine key (hI (fun s => twoValues (Cz c) s) (1 - e) (Cz c) (Cz v) 2) (abs_neg _) ?_
    rw [h2, hd]
    linear_combination h3
  · have h2 := parisiFunctionalOfLaw_two_values hm hO hzm hz0 hCy hcv he
    have h3 := stepPathRecursion_two_values_sub_right hf hD hf' hD₂ he (hCz v).1
      (hzm v.property c.property hcv) (hCz c).2
    refine key ((hI (fun s => twoValues s (Cz c)) e (Cz v) (Cz c) 1).trans_eq
      (by rw [abs_sub_comm])) rfl ?_
    rw [add_comm (ENNReal.ofReal (1 - e) • _), h2, hd]
    linear_combination h3

/-! ### The tangent -/

/-- **The tangent of the functional at a point mass:** for a convex terminal function, the value at
the law of a step path `q` is at least the value at the point mass at `c` plus the mean of the first
variations in the directions of the values of `q`. -/
theorem IsStepPath.parisiFunctionalOfLaw_dirac_add_le (hq : IsStepPath k ζ q) (hq1 : q k ≤ 1)
    (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hconv : ConvexOn ℝ univ f)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (c : Icc (0 : ℝ) 1) {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : μ.map (↑) = (volume.restrict (Ioo (0 : ℝ) 1)).map (stepPath k ζ q)) :
    parisiFunctionalOfLaw f Cz Cy (Measure.dirac c) +
        ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * ((Cy (q (p + 1)) - Cy c -
          ∫ s in Cz c..Cz (q (p + 1)), oneJumpSecondMoment f (Cz 1) (Cz c) s) / 2) ≤
      parisiFunctionalOfLaw f Cz Cy μ := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have h1 := (hq.comp_monotoneOn (hzm.mono (Icc_subset_Icc_right hq1)) hz0
    ).stepPathRecursion_const_sub_le hf hD hf' hD₂ hconv (T := Cz 1) (c := Cz c) (by
      rw [ite_eq_right (Nat.one_le_iff_ne_zero.1 hq.one_le)]
      exact hzm ⟨hq.value_nonneg le_rfl, hq1⟩ (right_mem_Icc.2 zero_le_one) hq1)
    ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) c.property c.property.1),
      hzm c.property (right_mem_Icc.2 zero_le_one) c.property.2⟩
  simp only [Nat.succ_ne_zero, ite_false] at h1
  have h2 := congrArg (· * Cy c) hq.sum_weight_sub
  simp only [Finset.sum_mul, one_mul] at h2
  rw [parisiFunctionalOfLaw_dirac hm hO hzm hz0 hCy,
    hq.parisiFunctionalOfLaw_eq hm hO hzm hz0 hCy hq1 (hμ.trans hq.map_stepPath)]
  simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, h2]
  linarith

end SpinGlasses
