/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedAverage
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Output channels with an additional loss of information

Let `f y s` be the density of an observation `y` with the input `s`. Suppose that `y` is not
recorded, but only a random function `z` of `y`, which has the density `g z y` given `y`. So `z` has
the density `∫ g z y f y s dν(y)` given `s`. If the channel `f` is regular and `g` has bounds
`0 < a ≤ g ≤ b`, then the new channel is regular. Its constants do not depend on `z`.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.garble`: the new channel is regular.

## References

No source found for the regularity. The comparison of a channel with a channel after a loss of
information goes back to D. Blackwell, *Equivalent comparisons of experiments*, Ann. Math. Statist.
24 (1953), 265--272.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory.IsRegularOutputChannel

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {ρ : Measure Z}
  {f : Y → ℝ → ℝ} {C m M : Y → ℝ} {g : Z → Y → ℝ} {a b : ℝ}

/-- The density `g z y f y s` is integrable, and its integral over `y` is between `a` and `b`. -/
private theorem integrable_and_integral_mem_Icc (hf : IsRegularOutputChannel ν f C m M)
    (hg : Measurable (Function.uncurry g)) (ha : 0 < a) (hab : ∀ z y, g z y ∈ Icc a b) (z : Z)
    (s : ℝ) : Integrable (fun y => g z y * f y s) ν ∧ ∫ y, g z y * f y s ∂ν ∈ Icc a b := by
  have hi : Integrable (fun y => g z y * f y s) ν :=
    (hf.integrable_density s).bdd_mul (c := b) hg.of_uncurry_left.aestronglyMeasurable
      (.of_forall fun y => by
        rw [norm_of_nonneg (ha.le.trans (hab z y).1)]
        exact (hab z y).2)
  have h (c : ℝ) : ∫ y, c * f y s ∂ν = c := by rw [integral_const_mul, hf.integral_eq_one, mul_one]
  refine ⟨hi, (h a).symm.trans_le ?_, le_of_le_of_eq ?_ (h b)⟩
  · exact integral_mono ((hf.integrable_density s).const_mul a) hi fun y =>
      mul_le_mul_of_nonneg_right (hab z y).1 (hf.density_pos y s).le
  · exact integral_mono hi ((hf.integrable_density s).const_mul b) fun y =>
      mul_le_mul_of_nonneg_right (hab z y).2 (hf.density_pos y s).le

/-- The density `g z y f y s`, multiplied by the bound `C y` of the derivatives, is integrable over
`y`. It is at most `b (C y * M y)`. -/
private theorem integrable_derivBound_mul_and_le (hf : IsRegularOutputChannel ν f C m M)
    (hg : Measurable (Function.uncurry g)) (ha : 0 < a) (hab : ∀ z y, g z y ∈ Icc a b) (z : Z)
    (s : ℝ) : Integrable (fun y => C y * (g z y * f y s)) ν ∧
      ∀ y, C y * (g z y * f y s) ≤ b * (C y * M y) := by
  have hg0 (y : Y) : 0 < g z y := ha.trans_le (hab z y).1
  have hle (y : Y) : C y * (g z y * f y s) ≤ b * (C y * M y) := by
    have hC := hf.derivBound_nonneg y
    calc C y * (g z y * f y s) ≤ C y * (b * M y) := by
          gcongr
          exacts [(hf.density_pos y s).le, (hg0 y).le.trans (hab z y).2, (hab z y).2,
            (hf.mem_Icc y s).2]
      _ = _ := by ring
  have h1 := hf.measurable_derivBound
  have h2 : Measurable (g z) := hg.of_uncurry_left
  have h3 : Measurable fun y => f y s := hf.measurable_density.of_uncurry_right
  refine ⟨(hf.integrable_derivBound_mul_upper.const_mul b).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun y => ?_), hle⟩
  rw [norm_of_nonneg (mul_nonneg (hf.derivBound_nonneg y)
    (mul_pos (hg0 y) (hf.density_pos y s)).le)]
  exact hle y

/-- **A loss of information keeps a regular channel regular.** The observation `y` of a regular
channel is replaced by a variable `z` with the density `g z y` given `y`, where `g` is between `a`
and `b`, and `a > 0`. The new channel has the density `∫ g z y f y s dν(y)`. -/
theorem garble [IsFiniteMeasure ρ] [SFinite ν] (hf : IsRegularOutputChannel ν f C m M)
    (hg : Measurable (Function.uncurry g)) (ha : 0 < a) (hab : ∀ z y, g z y ∈ Icc a b)
    (hg1 : ∀ y, ∫ z, g z y ∂ρ = 1) :
    IsRegularOutputChannel ρ (fun z s => ∫ y, g z y * f y s ∂ν)
      (fun _ => b / a * ∫ y, C y * M y ∂ν) (fun _ => a) fun _ => b := by
  have := hf.neZero
  have hfm := hf.measurable_density
  have hg0 (z : Z) (y : Y) : 0 < g z y := ha.trans_le (hab z y).1
  have hCM := hf.integrable_derivBound_mul_upper
  have hC := hf.integrable_derivBound_mul_and_le hg ha hab
  refine ⟨?_, measurable_const, measurable_const, measurable_const, fun z => ?_, fun _ => ha,
    fun z s => (hf.integrable_and_integral_mem_Icc hg ha hab z s).2, fun s => ?_,
    integrable_const _⟩
  · have h : Measurable fun p : (Z × ℝ) × Y => g p.1.1 p.2 * f p.2 p.1.2 :=
      (hg.comp (by fun_prop : Measurable fun p : (Z × ℝ) × Y => (p.1.1, p.2))).mul
        (hfm.comp (by fun_prop : Measurable fun p : (Z × ℝ) × Y => (p.2, p.1.2)))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  · refine .integral_real_of_dominated (fun y => (hf.hasLogBoundedDerivs y).const_mul (hg0 z y))
      (fun s => (hf.integrable_and_integral_mem_Icc hg ha hab z s).1) (fun s => (hC z s).1)
      (fun s => ⟨univ, Filter.univ_mem, _, hCM.const_mul b, fun y s _ => (hC z s).2 y⟩) fun s => ?_
    have hI : 0 ≤ ∫ y, C y * M y ∂ν := integral_nonneg fun y =>
      mul_nonneg (hf.derivBound_nonneg y) (hf.upper_pos y).le
    have hb : 0 ≤ b := ha.le.trans
      ((hf.integrable_and_integral_mem_Icc hg ha hab z s).2.1.trans
        (hf.integrable_and_integral_mem_Icc hg ha hab z s).2.2)
    calc ∫ y, C y * (g z y * f y s) ∂ν ≤ ∫ y, b * (C y * M y) ∂ν :=
          integral_mono (hC z s).1 (hCM.const_mul b) (hC z s).2
      _ = b / a * (∫ y, C y * M y ∂ν) * a := by
          rw [integral_const_mul]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hf.integrable_and_integral_mem_Icc hg ha hab z s).2.1 (by positivity)
  · have hgi (y : Y) : Integrable (fun z => g z y) ρ :=
      .of_integral_ne_zero ((hg1 y).trans_ne one_ne_zero)
    have hi : Integrable (fun p : Z × Y => g p.1 p.2 * f p.2 s) (ρ.prod ν) :=
      ((hf.integrable_density s).comp_snd ρ).bdd_mul (c := b) hg.aestronglyMeasurable
        (.of_forall fun p => by
          exact (norm_of_nonneg (hg0 _ _).le).trans_le (hab _ _).2)
    calc ∫ z, ∫ y, g z y * f y s ∂ν ∂ρ = ∫ y, ∫ z, g z y * f y s ∂ρ ∂ν :=
          integral_integral_swap hi
      _ = 1 := by simp only [integral_mul_const, hg1, one_mul, hf.integral_eq_one]

end ProbabilityTheory.IsRegularOutputChannel
