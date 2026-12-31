/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherTemperatureBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropySqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelatedAbsoluteValues
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound

/-!
# Activation functions with an energy on a shell around the field of the teacher

This file studies one family of activation functions for the perceptron with a teacher. The field of
the teacher is `z` and the field of the student is `y`. A pattern has a type `j ∈ ℕ`. Its energy
depends only on the type and on the distance `d = ||y| - |z||`: it is `- a j` if `r j ≤ d ≤ u j`, it
is `- L` if `d = 0`, and it is zero otherwise.

If `0 < r j`, then the distance zero is not in the shell. So the configurations `± τ`, where `τ` is
the teacher, have the energy `- L` for each pattern. At an overlap `s ∈ (-1, 1)` the distance is of
the order `√(1 - s ^ 2)`. If this number is much larger than `r j` and much smaller than `u j`, then
nearly all patterns of type `j` have the energy `- a j`. This gives a small variational value. The
sharp form of this statement uses the bound of the variational value by the value at a higher
temperature `1 / t`, where `t` is at least the entropy per spin at the overlap `s`.

The file `TeacherEndpointExample.lean` chooses the parameters. The resulting functions show that the
overlaps `± 1` and the continuity of the activation function at `± z` are needed in the Parisi
formula with a teacher.

## Main results

* `SpinGlasses.shellActivation`: the activation function.
* `SpinGlasses.integrable_shellActivation`: it is integrable at every overlap in `[-1, 1]` if the
  sum of `ν {j} a j u j` is finite.
* `SpinGlasses.teacherParisiValue_shellActivation_le`: the bound for the variational value.

## References

* No source is known for this family of functions.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology

namespace SpinGlasses

/-- The energy of a pattern of type `j` with the field `z` of the teacher and the field `y` of the
student. With `d = ||y| - |z||` it is `- a j` if `r j ≤ d ≤ u j`, and `- L` if `d = 0`. (If both
hold, it is the sum.) Otherwise it is zero. -/
noncomputable def shellActivation (a r u : ℕ → ℝ) (L : ℝ) (j : ℕ) (z y : ℝ) : ℝ :=
  (Icc (r j) (u j)).indicator (fun _ => -a j) |(|y| - |z|)| +
    ({0} : Set ℝ).indicator (fun _ => -L) |(|y| - |z|)|

variable {a r u : ℕ → ℝ} {L s t z b ρ v α : ℝ} {j : ℕ}

theorem shellActivation_def (a r u : ℕ → ℝ) (L : ℝ) (j : ℕ) (z y : ℝ) :
    shellActivation a r u L j z y = (Icc (r j) (u j)).indicator (fun _ => -a j) |(|y| - |z|)| +
      ({0} : Set ℝ).indicator (fun _ => -L) |(|y| - |z|)| := (rfl)

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : ℕ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-! ### The values of the function -/

theorem measurable_shellActivation (a r u : ℕ → ℝ) (L : ℝ) :
    Measurable fun x : ℕ × ℝ × ℝ => shellActivation a r u L x.1 x.2.1 x.2.2 :=
  measurable_from_prod_countable_right fun j => by
    have h : Measurable fun x : ℝ × ℝ => |(|x.2| - |x.1|)| := by fun_prop
    simp only [shellActivation_def]
    exact ((measurable_const.indicator measurableSet_Icc).comp h).add
      ((measurable_const.indicator (measurableSet_singleton 0)).comp h)

theorem shellActivation_nonpos (ha : 0 ≤ a j) (hL : 0 ≤ L) (z y : ℝ) :
    shellActivation a r u L j z y ≤ 0 :=
  add_nonpos (indicator_nonpos (fun _ _ => neg_nonpos.2 ha) _)
    (indicator_nonpos (fun _ _ => neg_nonpos.2 hL) _)

/-- On the shell the energy is at most `- a j`. -/
theorem shellActivation_le_neg {y : ℝ} (hL : 0 ≤ L) (h : |(|y| - |z|)| ∈ Icc (r j) (u j)) :
    shellActivation a r u L j z y ≤ -a j := by
  rw [shellActivation_def, indicator_of_mem h]
  exact add_le_of_nonpos_right (indicator_nonpos (fun _ _ => neg_nonpos.2 hL) _)

/-- If `|y| = |z|` and the inner radius is positive, then the energy is `- L`. -/
theorem shellActivation_of_abs_eq {y : ℝ} (hr : 0 < r j) (h : |y| = |z|) :
    shellActivation a r u L j z y = -L := by
  have h0 : (0 : ℝ) ∉ Icc (r j) (u j) := fun h0 => hr.not_ge h0.1
  simp [shellActivation_def, h, indicator_of_notMem h0]

/-- Inside the shell, but not at the distance zero, the energy vanishes. -/
theorem shellActivation_of_lt {y : ℝ} (h0 : |(|y| - |z|)| ≠ 0) (h : |(|y| - |z|)| < r j) :
    shellActivation a r u L j z y = 0 := by
  have h1 : |(|y| - |z|)| ∉ Icc (r j) (u j) := fun h1 => h.not_ge h1.1
  have h2 : |(|y| - |z|)| ∉ ({0} : Set ℝ) := h0
  rw [shellActivation_def, indicator_of_notMem h1, indicator_of_notMem h2, zero_add]

/-- For `L = 0` the function vanishes near the points `± z`. -/
theorem shellActivation_zero_eventuallyEq {y : ℝ} (hr : 0 < r j) (h : |y| = |z|) :
    shellActivation a r u 0 j z =ᶠ[𝓝 y] 0 := by
  have hc : ContinuousAt (fun y : ℝ => |(|y| - |z|)|) y := by fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const (by rwa [h, sub_self, abs_zero])] with x hx
  rcases eq_or_ne |(|x| - |z|)| 0 with h0 | h0
  · rw [shellActivation_of_abs_eq hr (sub_eq_zero.1 (abs_eq_zero.1 h0)), neg_zero, Pi.zero_apply]
  · exact shellActivation_of_lt h0 hx

/-! ### Integrability -/

/-- The mean energy of a shell is at most a constant times `v / √(1 - s²)`. -/
private theorem lintegral_enorm_shell_le (hb : 0 ≤ b) (hv : 0 < v) (hs : s ^ 2 < 1) (z : ℝ) :
    ∫⁻ y, ‖(Icc ρ v).indicator (fun _ => -b) |(|s * z + √(1 - s ^ 2) * y| - |z|)|‖ₑ
      ∂gaussianReal 0 1 ≤ ENNReal.ofReal (b * (4 * v / √(1 - s ^ 2))) := by
  set B := {y | |(|s * z + √(1 - s ^ 2) * y| - |z|)| < 2 * v}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) (by fun_prop)
  have hle (y : ℝ) : ‖(Icc ρ v).indicator (fun _ => -b)
      |(|s * z + √(1 - s ^ 2) * y| - |z|)|‖ₑ ≤ B.indicator (fun _ => ENNReal.ofReal b) y := by
    by_cases h : |(|s * z + √(1 - s ^ 2) * y| - |z|)| ∈ Icc ρ v
    · have hy : y ∈ B := h.2.trans_lt (by linarith)
      rw [indicator_of_mem h, indicator_of_mem hy, eNorm_neg, Real.eNorm_of_nonneg hb]
    · simp [indicator_of_notMem h]
  calc _ ≤ ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal b) y ∂gaussianReal 0 1 := lintegral_mono hle
    _ = ENNReal.ofReal b * ENNReal.ofReal ((gaussianReal 0 1).real B) := by
        rw [lintegral_indicator_const hB, ofReal_measureReal]
    _ ≤ ENNReal.ofReal b * ENNReal.ofReal (2 * (2 * v / √(1 - s ^ 2))) := by
        gcongr
        exact measureReal_abs_abs_add_mul_sub_abs_lt_le (Real.sqrt_pos.2 (by linarith))
          (by positivity) _ _
    _ = ENNReal.ofReal (b * (4 * v / √(1 - s ^ 2))) := by
        rw [← ENNReal.ofReal_mul hb]
        congr 1
        ring

/-- **The function is integrable at every overlap** in `[-1, 1]` if the sum of `ν {j} a j u j` is
finite, where `0 ≤ a j`, `0 < r j` and `0 < u j`. The law `ν` of the types is finite. -/
theorem integrable_shellActivation {ν : Measure ℕ} [IsFiniteMeasure ν] (ha : ∀ j, 0 ≤ a j)
    (hr : ∀ j, 0 < r j) (hu : ∀ j, 0 < u j) (hsum : Summable fun j => ν.real {j} * a j * u j)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    Integrable (uncurry atOverlap[shellActivation a r u L, s]) teacherLaw[ν] := by
  have hm := measurable_uncurry_overlap (measurable_shellActivation a r u L) s
  rcases eq_or_ne (s ^ 2) 1 with h1 | h1
  · refine (integrable_const (-L)).congr (ae_of_all _ fun x => ?_)
    have h3 : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, h1, Real.sqrt_one]
    exact (shellActivation_of_abs_eq (hr x.1.1) (by simp [h1, abs_mul, h3])).symm
  have hs2 : s ^ 2 < 1 := lt_of_le_of_ne ((sq_le_one_iff_abs_le_one s).2 (abs_le.2 hs)) h1
  have hd : Measurable fun x : (ℕ × ℝ) × ℝ => |(|s * x.1.2 + √(1 - s ^ 2) * x.2| - |x.1.2|)| := by
    fun_prop
  have hL : Integrable (fun x : (ℕ × ℝ) × ℝ => ({0} : Set ℝ).indicator (fun _ => -L)
      |(|s * x.1.2 + √(1 - s ^ 2) * x.2| - |x.1.2|)|) teacherLaw[ν] :=
    .of_bound
      ((measurable_const.indicator (measurableSet_singleton 0)).comp hd).aestronglyMeasurable
      ‖-L‖ (ae_of_all _ fun x => norm_indicator_le_norm_self (fun _ : ℝ => -L) _)
  have hm' : Measurable fun x : (ℕ × ℝ) × ℝ => (Icc (r x.1.1) (u x.1.1)).indicator
      (fun _ => -a x.1.1) |(|s * x.1.2 + √(1 - s ^ 2) * x.2| - |x.1.2|)| := by
    simpa only [uncurry_def, shellActivation_def, neg_zero, indicator_zero, add_zero] using
      measurable_uncurry_overlap (measurable_shellActivation a r u 0) s
  refine Integrable.add ⟨hm'.aestronglyMeasurable, ?_⟩ hL
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm'.eNorm.aemeasurable,
    lintegral_prod _ hm'.eNorm.lintegral_prod_right'.aemeasurable, lintegral_countable']
  refine lt_of_le_of_lt (tsum_le_tsum fun j => ?_)
    (hsum.mul_right (4 / √(1 - s ^ 2))).tsum_ofReal_lt_top
  calc _ ≤ (∫⁻ _z : ℝ, ENNReal.ofReal (a j * (4 * u j / √(1 - s ^ 2))) ∂gaussianReal 0 1) *
        ν {j} := by
        gcongr with z
        dsimp only
        exact lintegral_enorm_shell_le (ha j) (hu j) hs2 z
    _ = ENNReal.ofReal (ν.real {j} * a j * u j * (4 / √(1 - s ^ 2))) := by
        have h0 : 0 ≤ a j * (4 * u j / √(1 - s ^ 2)) :=
          mul_nonneg (ha j) (by have := hu j; positivity)
        rw [lintegral_const, measure_univ, mul_one]
        rw [← ofReal_measureReal, ← ENNReal.ofReal_mul h0]
        congr 1
        ring

/-! ### The bound for the variational value -/

/-- **The annealed mean of a function of the distance.** Let `g ≤ 0` be a function of the distance
`d = ||s z + √(1 - s²) G| - |z||` for a standard Gaussian variable `G`, with `g d ≤ - b` if
`ρ ≤ d ≤ v`. If `|z| ≤ 1`, `ρ / √(1 - s²) ≤ exp (- b) / 2` and
`1 - s² + √(1 - s²) √(2 b) ≤ v`, then the mean of `exp g` is at most `4 exp (- b)`. -/
private theorem integral_exp_comp_dist_le {g : ℝ → ℝ} (hg0 : ∀ d, g d ≤ 0)
    (hg : ∀ d ∈ Icc ρ v, g d ≤ -b) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hs : s ^ 2 < 1) (hz : |z| ≤ 1)
    (h1 : ρ / √(1 - s ^ 2) ≤ Real.exp (-b) / 2)
    (h2 : 1 - s ^ 2 + √(1 - s ^ 2) * √(2 * b) ≤ v) :
    ∫ y, Real.exp (g |(|s * z + √(1 - s ^ 2) * y| - |z|)|) ∂gaussianReal 0 1 ≤
      4 * Real.exp (-b) := by
  set A := {y | |(|s * z + √(1 - s ^ 2) * y| - |z|)| < ρ}
  set B := {y | v < |(|s * z + √(1 - s ^ 2) * y| - |z|)|}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) (by fun_prop)
  have hle (y : ℝ) : Real.exp (g |(|s * z + √(1 - s ^ 2) * y| - |z|)|) ≤
      Real.exp (-b) + A.indicator 1 y + B.indicator 1 y := by
    have h3 : 0 ≤ A.indicator (1 : ℝ → ℝ) y := indicator_nonneg (fun _ _ => zero_le_one) y
    have h4 : 0 ≤ B.indicator (1 : ℝ → ℝ) y := indicator_nonneg (fun _ _ => zero_le_one) y
    have h5 := Real.exp_pos (-b)
    have h6 := Real.exp_le_one_iff.2 (hg0 |(|s * z + √(1 - s ^ 2) * y| - |z|)|)
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, Pi.one_apply]
      linarith
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB, Pi.one_apply]
      linarith
    linarith [Real.exp_le_exp.2 (hg _ ⟨not_lt.1 hyA, not_lt.1 hyB⟩)]
  have hiA : Integrable (A.indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator hA
  have hiB : Integrable (B.indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator hB
  have h3 := measureReal_abs_abs_add_mul_sub_abs_lt_le (Real.sqrt_pos.2 (sub_pos.2 hs)) hρ (s * z) z
  have hs1 : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).1 hs.le
  have hs2 : s ^ 2 ≤ |s| :=
    (sq_abs s).symm.trans_le (pow_le_of_le_one (abs_nonneg s) hs1 two_ne_zero)
  have h4 := measureReal_lt_abs_abs_mul_add_mul_sub_abs_le (b := √(1 - s ^ 2)) (u := v) hs1 hz
    (Real.sqrt_nonneg (2 * b)) (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith)
  rw [Real.sq_sqrt (by positivity), show -(2 * b) / 2 = -b by ring] at h4
  calc _ ≤ ∫ y, (Real.exp (-b) + A.indicator 1 y + B.indicator 1 y) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun y => (Real.exp_pos _).le)
          (((integrable_const _).add hiA).add hiB) (ae_of_all _ hle)
    _ = Real.exp (-b) + (gaussianReal 0 1).real A + (gaussianReal 0 1).real B := by
        rw [integral_add (by exact (integrable_const _).add hiA) hiB,
          integral_add (integrable_const _) hiA, integral_indicator_one hA,
          integral_indicator_one hB]
        simp
    _ ≤ 4 * Real.exp (-b) := by linarith [Real.exp_pos (-b)]

/-- The mean of `log 𝔼 exp (t f)` for the shell activation `f`: only the patterns of type `j` with
`|z| ≤ 1` are used. -/
private theorem integral_log_integral_exp_mul_shellActivation_le {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L) (hr : 0 ≤ r j)
    (hs : s ^ 2 < 1) (ht : 0 ≤ t)
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1))
      atOverlap[fun j z y => t * shellActivation a r u L j z y, s])
    (h1 : r j / √(1 - s ^ 2) ≤ Real.exp (-(t * a j)) / 2)
    (h2 : 1 - s ^ 2 + √(1 - s ^ 2) * √(2 * (t * a j)) ≤ u j) :
    ∫ θ, Real.log (∫ y, Real.exp (t * atOverlap[shellActivation a r u L, s] θ y)
      ∂gaussianReal 0 1) ∂ν.prod (gaussianReal 0 1) ≤
        ν.real {j} * (gaussianReal 0 1).real (Icc (-1) 1) * (Real.log 4 - t * a j) := by
  have h0 (i : ℕ) (z y : ℝ) : t * shellActivation a r u L i z y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht (shellActivation_nonpos (ha i) hL z y)
  have hpos (θ : ℕ × ℝ) :
      0 < ∫ y, Real.exp (t * atOverlap[shellActivation a r u L, s] θ y) ∂gaussianReal 0 1 :=
    integral_exp_pos (.of_bound ((hf.measurable.of_uncurry_left (x := θ)).exp.aestronglyMeasurable)
      1 (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_one_iff.2 (h0 ..)))
  set S : Set (ℕ × ℝ) := {j} ×ˢ Icc (-1) 1
  have hS : MeasurableSet S := (measurableSet_singleton j).prod measurableSet_Icc
  calc _ ≤ ∫ θ, S.indicator (fun _ => Real.log 4 - t * a j) θ ∂ν.prod (gaussianReal 0 1) := by
        refine integral_mono hf.integrable_log ((integrable_const _).indicator hS) fun θ => ?_
        by_cases hθ : θ ∈ S
        · obtain ⟨i, z⟩ := θ
          obtain ⟨rfl : i = j, hz⟩ := hθ
          rw [indicator_of_mem (show (i, z) ∈ S from ⟨rfl, hz⟩)]
          have h3 := integral_exp_comp_dist_le (g := fun d => t *
              ((Icc (r i) (u i)).indicator (fun _ => -a i) d +
                ({0} : Set ℝ).indicator (fun _ => -L) d))
            (fun d => mul_nonpos_of_nonneg_of_nonpos ht (add_nonpos
              (indicator_nonpos (fun _ _ => neg_nonpos.2 (ha i)) _)
              (indicator_nonpos (fun _ _ => neg_nonpos.2 hL) _)))
            (fun d hd => by
              rw [indicator_of_mem hd, ← mul_neg]
              exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
                (indicator_nonpos (fun _ _ => neg_nonpos.2 hL) _)) ht)
            (mul_nonneg ht (ha i)) hr hs (abs_le.2 hz) h1 h2
          simp only [← shellActivation_def] at h3
          have h4 := Real.log_le_log (hpos (i, z)) h3
          rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
            ← sub_eq_add_neg] at h4
        · rw [indicator_of_notMem hθ]
          refine Real.log_nonpos (hpos θ).le ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun y => (Real.exp_pos _).le)
            (integrable_const 1) (ae_of_all _ fun y =>
              Real.exp_le_one_iff.2 (h0 ..))).trans_eq (by simp)
    _ = _ := by rw [integral_indicator_const _ hS, measureReal_prod_prod, smul_eq_mul]

/-- **The bound for the variational value.** Let `s ∈ (-1, 1)`, and let `t ∈ (0, 1]` be at least
`√(1 - s²)`, which is an upper bound for the entropy per spin at the overlap `s`. Let `j` be a type
whose shell contains nearly all distances: `r j / √(1 - s²) ≤ exp (- t a j) / 2` and
`1 - s² + √(1 - s²) √(2 t a j) ≤ u j`. Then the variational value is at most
`α ν {j} ℙ(|z| ≤ 1) (log 4 - t a j) / t + 1 - log 2`. Here `0 ≤ a i`, `0 ≤ L`, `0 ≤ r j`, `α > 0`,
and the function is integrable at every overlap in `[-1, 1]`. -/
theorem teacherParisiValue_shellActivation_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L) (hr : 0 ≤ r j)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1,
      Integrable (uncurry atOverlap[shellActivation a r u L, s]) teacherLaw[ν])
    (hα : 0 < α) (hs : s ∈ Ioo (-1) 1) (ht : √(1 - s ^ 2) ≤ t) (ht1 : t ≤ 1)
    (h1 : r j / √(1 - s ^ 2) ≤ Real.exp (-(t * a j)) / 2)
    (h2 : 1 - s ^ 2 + √(1 - s ^ 2) * √(2 * (t * a j)) ≤ u j) :
    teacherParisiValue ν (shellActivation a r u L) α s ≤
      α * (ν.real {j} * (gaussianReal 0 1).real (Icc (-1) 1) * (Real.log 4 - t * a j) / t) +
        1 - Real.log 2 := by
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  have ht0 : 0 < t := (Real.sqrt_pos.2 (sub_pos.2 hs2)).trans_le ht
  have hm := measurable_shellActivation a r u L
  have hm' := (measurable_uncurry_overlap hm s).const_mul t
  have hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1))
      atOverlap[fun j z y => t * shellActivation a r u L j z y, s] :=
    .of_integrable_exp hm' ((hi s (Ioo_subset_Icc_self hs)).const_mul t)
      (.of_bound hm'.exp.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_one_iff.2
          (mul_nonpos_of_nonneg_of_nonpos ht0.le (shellActivation_nonpos (ha _) hL _ _))))
  have h3 := teacherParisiValue_le_inv_mul_annealed hm measurable_zero (integrable_zero _ _ _)
    (fun j z y => shellActivation_nonpos (ha j) hL z y) hs
    ((isOpen_Ioo.eventually_mem hs).mono fun s hs => hi s (Ioo_subset_Icc_self hs)) hα ht0 ht1
  have h4 := mul_le_mul_of_nonneg_left
    (integral_log_integral_exp_mul_shellActivation_le ha hL hr hs2 ht0.le hf h1 h2) hα.le
  have h5 := (Real.binEntropy_one_add_div_two_le_sqrt s).trans ht
  refine h3.trans (sub_le_sub_right ?_ _)
  calc _ ≤ t⁻¹ * (α * (ν.real {j} * (gaussianReal 0 1).real (Icc (-1) 1) *
        (Real.log 4 - t * a j)) + t) := by gcongr
    _ = _ := by field_simp

end SpinGlasses
