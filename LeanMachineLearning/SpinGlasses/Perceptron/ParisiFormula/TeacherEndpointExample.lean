/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperTailsFormula
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherEndpointValues
import Mathlib.Probability.Distributions.Geometric
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# The overlaps `1` and `-1` are needed in the Parisi formula with a teacher

The theorem `tendsto_integral_abs_freeEnergy_sub_of_le` gives the limit of the free energy per spin
of a perceptron with a teacher as the largest of three numbers: the supremum of the variational
value `teacherParisiValue ν f α s` over the overlaps `s ∈ (-1, 1)`, and the values
`α 𝔼 f θ z (± z) - log 2` of the two configurations `± τ`. This file gives an example in which the
last two numbers are larger than the supremum, by as much as we like. So they cannot be left out.

In the example a pattern has the type `j ∈ ℕ` with probability `2 ^ (-j - 1)`. Its energy is
`-C 2 ^ j` if the distance between `|y|` and `|z|` is in an interval `[r j, u j]`, and zero
otherwise. Since `r j > 0`, the teacher has the energy zero. For an overlap `s ∈ (-1, 1)` let `j` be
the number with `8 ^ (-j - 1) < 1 - s ^ 2 ≤ 8 ^ (-j)`. Then the distance is in `[r j, u j]` with a
probability so close to one that the annealed mean of the exponential of the energy is at most
`4 exp (-C 2 ^ j)`. These patterns alone lower the variational value by a multiple of `C`. The
energy is integrable at every overlap, because `∑ j, u j` is finite.

## Main results

* `SpinGlasses.exists_teacherParisiValue_le_and_tendsto_freeEnergy`: for every number `K` there is
  an activation function `f ≤ 0` that satisfies all conditions of the Parisi formula, for which the
  variational value is at most `-K - log 2` at every overlap in `(-1, 1)`, while the free energy per
  spin converges to `-log 2`.

## References

* No source is known for this example.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {r u a s t z σ : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : ℕ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-- For a standard Gaussian variable `G` the number `c + σ G` is in `(-r, r)` with probability at
most `r / σ`. -/
private theorem measureReal_abs_add_mul_lt_le (hσ : 0 < σ) (hr : 0 ≤ r) (c : ℝ) :
    (gaussianReal 0 1).real {y | |c + σ * y| < r} ≤ r / σ := by
  have hsub : {y | |c + σ * y| < r} ⊆ Metric.closedBall (-c / σ) (r / σ) := fun y hy => by
    have h : y - -c / σ = (c + σ * y) / σ := by
      field_simp
      ring
    rw [Metric.mem_closedBall, Real.dist_eq, h]
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (le_of_lt hy) hσ.le
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans
    ((TauCeti.Probability.gaussianReal_closedBall_le 0 one_ne_zero _ _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) ?_))))
  rw [NNReal.coe_one, mul_one]
  exact Real.sqrt_le_one.2 ((div_le_one Real.pi_pos).2 Real.two_le_pi)

/-- The absolute values `|c + σ G|` and `|z|` differ by less than `r` with probability at most
`2 r / σ`. -/
private theorem measureReal_abs_abs_sub_abs_lt_le (hσ : 0 < σ) (hr : 0 ≤ r) (c z : ℝ) :
    (gaussianReal 0 1).real {y | |(|c + σ * y| - |z|)| < r} ≤ 2 * (r / σ) := by
  have hsub : {y | |(|c + σ * y| - |z|)| < r} ⊆
      {y | |(c - |z|) + σ * y| < r} ∪ {y | |(c + |z|) + σ * y| < r} := by
    intro y hy
    rw [mem_ofPred_eq] at hy
    rcases abs_cases (c + σ * y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hy
    · refine Or.inl ?_
      rw [mem_ofPred_eq]
      convert hy using 2
      ring
    · refine Or.inr ?_
      rw [mem_ofPred_eq, ← abs_neg]
      convert hy using 2
      ring
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ r / σ + r / σ := add_le_add (measureReal_abs_add_mul_lt_le hσ hr _)
        (measureReal_abs_add_mul_lt_le hσ hr _)
    _ = 2 * (r / σ) := by ring

/-- For `|z| ≤ 1` the absolute values `|s z + √(1 - s²) G|` and `|z|` differ by more than
`1 - s² + √(1 - s²) t` with probability at most `2 exp (-t² / 2)`. -/
private theorem measureReal_lt_abs_abs_sub_abs_le (hs : s ^ 2 ≤ 1) (hz : |z| ≤ 1) (ht : 0 ≤ t)
    (hu : 1 - s ^ 2 + √(1 - s ^ 2) * t ≤ u) :
    (gaussianReal 0 1).real {y | u < |(|s * z + √(1 - s ^ 2) * y| - |z|)|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have htail := (hasSubgaussianMGF_id_gaussianReal 1).measureReal_abs_ge_le ht
  refine (measureReal_mono (s₂ := {y | t ≤ |id y|}) fun y hy => ?_).trans (by simpa using htail)
  rw [mem_ofPred_eq] at hy
  by_contra hty
  have hty' : |y| < t := by simpa using hty
  have hs1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h1 : |(|s * z + √(1 - s ^ 2) * y| - |s * z|)| ≤ √(1 - s ^ 2) * |y| := by
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : |(|s * z| - |z|)| ≤ 1 - s ^ 2 := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (by nlinarith [abs_nonneg z]), ← sq_abs s]
    nlinarith [abs_nonneg z, abs_nonneg s]
  have h3 := abs_sub_le |s * z + √(1 - s ^ 2) * y| |s * z| |z|
  have h4 := mul_le_mul_of_nonneg_left hty'.le (Real.sqrt_nonneg (1 - s ^ 2))
  linarith

/-- The annealed mean of `exp f` for the function `f` with the value `-a` on a shell. -/
private theorem integral_exp_shell_le (hr : 0 ≤ r) (hs : s ^ 2 < 1) (hz : |z| ≤ 1)
    (ht : 0 ≤ t) (hu : 1 - s ^ 2 + √(1 - s ^ 2) * t ≤ u) :
    ∫ y, Real.exp ((Icc r u).indicator (fun _ => -a) |(|s * z + √(1 - s ^ 2) * y| - |z|)|)
      ∂gaussianReal 0 1 ≤
      Real.exp (-a) + 2 * (r / √(1 - s ^ 2)) + 2 * Real.exp (-t ^ 2 / 2) := by
  set A := {y | |(|s * z + √(1 - s ^ 2) * y| - |z|)| < r}
  set B := {y | u < |(|s * z + √(1 - s ^ 2) * y| - |z|)|}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) (by fun_prop)
  have hle (y : ℝ) : Real.exp ((Icc r u).indicator (fun _ => -a)
      |(|s * z + √(1 - s ^ 2) * y| - |z|)|) ≤
      Real.exp (-a) + A.indicator 1 y + B.indicator 1 y := by
    have h1 : 0 ≤ A.indicator (1 : ℝ → ℝ) y := indicator_nonneg (fun _ _ => zero_le_one) y
    have h2 : 0 ≤ B.indicator (1 : ℝ → ℝ) y := indicator_nonneg (fun _ _ => zero_le_one) y
    by_cases h : |(|s * z + √(1 - s ^ 2) * y| - |z|)| ∈ Icc r u
    · rw [indicator_of_mem h]
      linarith
    · rw [indicator_of_notMem h, Real.exp_zero]
      have h3 := Real.exp_pos (-a)
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA, Pi.one_apply]
        linarith
      · have hyB : y ∈ B := lt_of_not_ge fun hy => h ⟨not_lt.1 hyA, hy⟩
        rw [indicator_of_mem hyB, Pi.one_apply]
        linarith
  have hiA : Integrable (A.indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator hA
  have hiB : Integrable (B.indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator hB
  calc _ ≤ ∫ y, (Real.exp (-a) + A.indicator 1 y + B.indicator 1 y) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun y => (Real.exp_pos _).le)
          (((integrable_const _).add hiA).add hiB) (ae_of_all _ hle)
    _ = Real.exp (-a) + (gaussianReal 0 1).real A + (gaussianReal 0 1).real B := by
        rw [integral_add (by exact (integrable_const _).add hiA) hiB,
          integral_add (integrable_const _) hiA,
          integral_indicator_one hA,
          integral_indicator_one hB]
        simp
    _ ≤ _ := by
        gcongr
        · exact measureReal_abs_abs_sub_abs_lt_le (Real.sqrt_pos.2 (by linarith)) hr _ _
        · exact measureReal_lt_abs_abs_sub_abs_le hs.le hz ht hu

/-- The mean energy of a shell is at most a constant times `u / √(1 - s²)`. -/
private theorem lintegral_enorm_shell_le (ha : 0 ≤ a) (hu : 0 < u) (hs : s ^ 2 < 1) (z : ℝ) :
    ∫⁻ y, ‖(Icc r u).indicator (fun _ => -a) |(|s * z + √(1 - s ^ 2) * y| - |z|)|‖ₑ
      ∂gaussianReal 0 1 ≤ ENNReal.ofReal (a * (4 * u / √(1 - s ^ 2))) := by
  set B := {y | |(|s * z + √(1 - s ^ 2) * y| - |z|)| < 2 * u}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) (by fun_prop)
  have hle (y : ℝ) : ‖(Icc r u).indicator (fun _ => -a)
      |(|s * z + √(1 - s ^ 2) * y| - |z|)|‖ₑ ≤ B.indicator (fun _ => ENNReal.ofReal a) y := by
    by_cases h : |(|s * z + √(1 - s ^ 2) * y| - |z|)| ∈ Icc r u
    · have hy : y ∈ B := h.2.trans_lt (by linarith)
      rw [indicator_of_mem h, indicator_of_mem hy, eNorm_neg, Real.eNorm_of_nonneg ha]
    · simp [indicator_of_notMem h]
  calc _ ≤ ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal a) y ∂gaussianReal 0 1 := lintegral_mono hle
    _ = ENNReal.ofReal a * ENNReal.ofReal ((gaussianReal 0 1).real B) := by
        rw [lintegral_indicator_const hB, ofReal_measureReal]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (2 * (2 * u / √(1 - s ^ 2))) := by
        gcongr
        exact measureReal_abs_abs_sub_abs_lt_le (Real.sqrt_pos.2 (by linarith)) (by positivity) _ _
    _ = ENNReal.ofReal (a * (4 * u / √(1 - s ^ 2))) := by
        rw [← ENNReal.ofReal_mul ha]
        congr 1
        ring

/-- **One shell for the overlaps in one interval.** For `8⁻¹ ^ (j + 1) < 1 - s² ≤ 8⁻¹ ^ j` and
`|z| ≤ 1` the annealed mean of `exp f` is at most `4 exp (-C 2 ^ j)`, if `f` is `-C 2 ^ j` on the
shell with the radii `exp (-C 2 ^ j) / (2 * 8 ^ (j + 1))` and `(1 + √(2 C)) / 2 ^ j`. -/
private theorem integral_exp_shell_le_four_mul_exp {C : ℝ} (hC : 0 ≤ C) {j : ℕ}
    (h1 : (8⁻¹ : ℝ) ^ (j + 1) < 1 - s ^ 2) (h2 : 1 - s ^ 2 ≤ (8⁻¹ : ℝ) ^ j) (hz : |z| ≤ 1) :
    ∫ y, Real.exp ((Icc (Real.exp (-(C * 2 ^ j)) / (2 * 8 ^ (j + 1)))
      ((1 + √(2 * C)) / 2 ^ j)).indicator (fun _ => -(C * 2 ^ j))
        |(|s * z + √(1 - s ^ 2) * y| - |z|)|) ∂gaussianReal 0 1 ≤
          4 * Real.exp (-(C * 2 ^ j)) := by
  have h0 : 0 < 1 - s ^ 2 := lt_trans (by positivity) h1
  have hsq : 1 - s ^ 2 ≤ √(1 - s ^ 2) :=
    Real.le_sqrt_of_sq_le (pow_le_of_le_one h0.le (by linarith [sq_nonneg s]) two_ne_zero)
  have hu : 1 - s ^ 2 + √(1 - s ^ 2) * √(2 * (C * 2 ^ j)) ≤ (1 + √(2 * C)) / 2 ^ j := by
    rw [add_div]
    refine add_le_add (h2.trans ?_) ?_
    · rw [one_div, ← inv_pow]
      gcongr
      norm_num
    · rw [← Real.sqrt_mul h0.le]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc (1 - s ^ 2) * (2 * (C * 2 ^ j)) ≤ 8⁻¹ ^ j * (2 * (C * 2 ^ j)) := by gcongr
        _ = 2 * C * (8⁻¹ * 2) ^ j := by rw [mul_pow]; ring
        _ = (√(2 * C) / 2 ^ j) ^ 2 := by
          have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow, Real.sq_sqrt (by positivity), h4, div_eq_mul_inv]
          norm_num [← inv_pow]
  have hr : Real.exp (-(C * 2 ^ j)) / (2 * 8 ^ (j + 1)) / √(1 - s ^ 2) ≤
      Real.exp (-(C * 2 ^ j)) / 2 := by
    rw [div_le_iff₀ (h0.trans_le hsq), ← div_div, div_eq_mul_inv _ ((8 : ℝ) ^ (j + 1)), ← inv_pow]
    gcongr
    exact h1.le.trans hsq
  have h3 := integral_exp_shell_le (a := C * 2 ^ j)
    (r := Real.exp (-(C * 2 ^ j)) / (2 * 8 ^ (j + 1))) (by positivity) (by linarith) hz
    (Real.sqrt_nonneg _) hu
  rw [Real.sq_sqrt (by positivity), show -(2 * (C * 2 ^ j)) / 2 = -(C * 2 ^ j) by ring] at h3
  linarith

/-- The activation function of the example: for a pattern of type `j` it has the value `-C 2 ^ j` if
`|y|` and `|z|` differ by a number between two radii, and is zero otherwise. -/
private noncomputable def shells (C : ℝ) (j : ℕ) (z y : ℝ) : ℝ :=
  (Icc (Real.exp (-(C * 2 ^ j)) / (2 * 8 ^ (j + 1))) ((1 + √(2 * C)) / 2 ^ j)).indicator
    (fun _ => -(C * 2 ^ j)) |(|y| - |z|)|

private theorem shells_def (C : ℝ) (j : ℕ) (z y : ℝ) : shells C j z y =
    (Icc (Real.exp (-(C * 2 ^ j)) / (2 * 8 ^ (j + 1))) ((1 + √(2 * C)) / 2 ^ j)).indicator
      (fun _ => -(C * 2 ^ j)) |(|y| - |z|)| := rfl

private theorem measurable_shells (C : ℝ) :
    Measurable fun x : ℕ × ℝ × ℝ => shells C x.1 x.2.1 x.2.2 :=
  measurable_from_prod_countable_right fun j => by
    simp only [shells_def]
    exact (measurable_const.indicator measurableSet_Icc).comp
      (show Measurable fun x : ℝ × ℝ => |(|x.2| - |x.1|)| by fun_prop)

private theorem shells_nonpos {C : ℝ} (hC : 0 ≤ C) (j : ℕ) (z y : ℝ) : shells C j z y ≤ 0 :=
  indicator_nonpos (fun _ _ => neg_nonpos.2 (by positivity)) _

/-- The function vanishes near the points `± z`. -/
private theorem shells_eventuallyEq_zero (C : ℝ) (j : ℕ) {z y : ℝ} (hy : |y| = |z|) :
    shells C j z =ᶠ[𝓝 y] 0 := by
  have hc : ContinuousAt (fun y : ℝ => |(|y| - |z|)|) y := by fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const (by
    rw [hy, sub_self, abs_zero]
    exact show 0 < Real.exp (-(C * 2 ^ j)) / (2 * 8 ^ (j + 1)) by positivity)] with x hx
  rw [shells_def]
  exact indicator_of_notMem (fun h : _ ∈ Icc _ _ => hx.not_ge h.1) _

/-- The function is integrable at every overlap: the shells have summable widths. -/
private theorem integrable_shells {C : ℝ} (hC : 0 ≤ C) {ν : Measure ℕ}
    (hν : ∀ j, ν {j} = ENNReal.ofReal ((1 / 2) ^ j * (1 / 2))) (hs : s ∈ Icc (-1 : ℝ) 1) :
    Integrable (uncurry atOverlap[shells C, s]) teacherLaw[ν] := by
  have hm := measurable_uncurry_overlap (measurable_shells C) s
  rcases eq_or_ne (s ^ 2) 1 with h1 | h1
  · refine (integrable_zero _ _ _).congr (ae_of_all _ fun x => ?_)
    have h2 : |s * x.1.2 + √(1 - s ^ 2) * x.2| = |x.1.2| := by
      have h3 : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, h1, Real.sqrt_one]
      simp [h1, abs_mul, h3]
    exact (shells_eventuallyEq_zero C x.1.1 h2).eq_of_nhds.symm
  have hs2 : s ^ 2 < 1 := lt_of_le_of_ne ((sq_le_one_iff_abs_le_one s).2 (abs_le.2 hs)) h1
  have hsum : Summable fun j : ℕ => C * (2 * (1 + √(2 * C)) / √(1 - s ^ 2)) * (1 / 2 : ℝ) ^ j :=
    summable_geometric_two.mul_left _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_prod _ hm.eNorm.lintegral_prod_right'.aemeasurable, lintegral_countable']
  refine lt_of_le_of_lt (tsum_le_tsum fun j => ?_) hsum.tsum_ofReal_lt_top
  calc _ ≤ (∫⁻ _z : ℝ, ENNReal.ofReal (C * 2 ^ j * (4 * ((1 + √(2 * C)) / 2 ^ j) / √(1 - s ^ 2)))
        ∂gaussianReal 0 1) * ν {j} := by
        gcongr with z
        simp only [uncurry_apply_pair, shells_def]
        exact lintegral_enorm_shell_le (a := C * 2 ^ j) (u := (1 + √(2 * C)) / 2 ^ j)
          (by positivity) (by positivity) hs2 z
    _ = ENNReal.ofReal (C * (2 * (1 + √(2 * C)) / √(1 - s ^ 2)) * (1 / 2) ^ j) := by
        simp only [lintegral_const, measure_univ, mul_one, hν]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        norm_num

/-- The annealed value of the function is at most `(log 4 - C) ℙ(|z| ≤ 1) / 2` at every overlap in
`(-1, 1)`. -/
private theorem integral_log_integral_exp_shells_le {C : ℝ} (hC : Real.log 4 ≤ C) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν {j} = ENNReal.ofReal ((1 / 2) ^ j * (1 / 2)))
    (hs : s ^ 2 < 1) (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1))
      atOverlap[shells C, s]) :
    ∫ θ, Real.log (∫ y, Real.exp (atOverlap[shells C, s] θ y) ∂gaussianReal 0 1)
      ∂ν.prod (gaussianReal 0 1) ≤
        (Real.log 4 - C) * ((gaussianReal 0 1).real (Icc (-1) 1) / 2) := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC0 := h4.trans hC
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (x := 1 - s ^ 2) (y := (8⁻¹ : ℝ))
    (by linarith) (by linarith [sq_nonneg s]) (by norm_num) (by norm_num)
  have hpos (θ : ℕ × ℝ) : 0 < ∫ y, Real.exp (atOverlap[shells C, s] θ y) ∂gaussianReal 0 1 :=
    integral_exp_pos (.of_bound ((hf.measurable.of_uncurry_left (x := θ)).exp.aestronglyMeasurable)
      1 (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_one_iff.2 (shells_nonpos hC0 ..)))
  set S : Set (ℕ × ℝ) := {j} ×ˢ Icc (-1) 1
  have hS : MeasurableSet S := (measurableSet_singleton j).prod measurableSet_Icc
  calc _ ≤ ∫ θ, S.indicator (fun _ => Real.log 4 - C * 2 ^ j) θ ∂ν.prod (gaussianReal 0 1) := by
        refine integral_mono hf.integrable_log ((integrable_const _).indicator hS) fun θ => ?_
        by_cases hθ : θ ∈ S
        · obtain ⟨i, z⟩ := θ
          obtain ⟨rfl : i = j, hz⟩ := hθ
          rw [indicator_of_mem (show (i, z) ∈ S from ⟨rfl, hz⟩)]
          have h := Real.log_le_log (hpos (i, z))
            (integral_exp_shell_le_four_mul_exp hC0 hj1 hj2 (abs_le.2 hz))
          rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
            ← sub_eq_add_neg] at h
        · rw [indicator_of_notMem hθ]
          refine Real.log_nonpos (hpos θ).le ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun y => (Real.exp_pos _).le)
            (integrable_const 1) (ae_of_all _ fun y =>
              Real.exp_le_one_iff.2 (shells_nonpos hC0 ..))).trans_eq (by simp)
    _ = (Real.log 4 * (1 / 2) ^ j - C * (2 * (1 / 2)) ^ j) *
          ((gaussianReal 0 1).real (Icc (-1) 1) / 2) := by
        have hj : ν.real {j} = (1 / 2) ^ j * (1 / 2) := by
          rw [measureReal_def, hν, ENNReal.toReal_ofReal (by positivity)]
        rw [integral_indicator_const _ hS, measureReal_prod_prod, hj, smul_eq_mul]
        simp only [mul_pow]
        ring
    _ ≤ _ := by
        rw [mul_one_div_cancel two_ne_zero, one_pow, mul_one]
        gcongr
        exact mul_le_of_le_one_right h4 (pow_le_one₀ (by norm_num) (by norm_num))

/-- The variational value of the function is at most `α (log 4 - C) ℙ(|z| ≤ 1) / 2` at every overlap
in `(-1, 1)`. -/
private theorem teacherParisiValue_shells_le {α C : ℝ} (hC : Real.log 4 ≤ C) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν {j} = ENNReal.ofReal ((1 / 2) ^ j * (1 / 2)))
    (hα : 0 < α) (hs : s ∈ Ioo (-1) 1) :
    teacherParisiValue ν (shells C) α s ≤
      α * ((Real.log 4 - C) * ((gaussianReal 0 1).real (Icc (-1) 1) / 2)) := by
  have hC0 : 0 ≤ C := (Real.log_nonneg (by norm_num)).trans hC
  have hm := measurable_uncurry_overlap (measurable_shells C) s
  have hf := IsIntegrableActivation.of_integrable_exp hm
    (integrable_shells hC0 hν (Ioo_subset_Icc_self hs))
    (.of_bound hm.exp.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_one_iff.2 (shells_nonpos hC0 ..)))
  have h := mul_le_mul_of_nonneg_left (integral_log_integral_exp_shells_le hC hν
    ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)) hf) hα.le
  linarith [teacherParisiValue_le_annealed hf hα hs,
    Real.binEntropy_le_log_two (p := (1 + s) / 2)]

/-- **The values at the overlaps `± 1` are needed.** For every load `α > 0` and every number `K`
there are a law `ν` of the types and an activation function `f ≤ 0` with these properties:

* `f` is integrable at every overlap in `[-1, 1]`, and `f j z` is continuous at `z` and at `-z`;
* the variational value `teacherParisiValue ν f α s` is at most `-K - log 2` for every overlap
  `s ∈ (-1, 1)`;
* if `M N / N → α`, then the free energy per spin converges to `-log 2` in `L¹`.

So the limit in `tendsto_integral_abs_freeEnergy_sub_of_le` is not the supremum over the overlaps in
`(-1, 1)`: only the two configurations `± τ` contribute. -/
theorem exists_teacherParisiValue_le_and_tendsto_freeEnergy {α : ℝ} (hα : 0 < α) (K : ℝ) :
    ∃ (ν : Measure ℕ) (f : ℕ → ℝ → ℝ → ℝ), IsProbabilityMeasure ν ∧
      Measurable (fun x : ℕ × ℝ × ℝ => f x.1 x.2.1 x.2.2) ∧ (∀ j z y, f j z y ≤ 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) ∧
      (∀ j z, ContinuousAt (f j z) z ∧ ContinuousAt (f j z) (-z)) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s ≤ -K - Real.log 2) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) → ∀ τ : ∀ N, Fin N → ℤˣ,
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
          -Real.log 2| ∂Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) atTop (𝓝 0) := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hq : 0 < (gaussianReal 0 1).real (Icc (-1) 1) :=
    ENNReal.toReal_pos (fun h => by
      have h' := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
      norm_num [Real.volume_Icc] at h') (measure_ne_top _ _)
  set q := (gaussianReal 0 1).real (Icc (-1) 1)
  set C := Real.log 4 + 2 * (|K| + Real.log 2) / (α * q) with hC
  have hC4 : Real.log 4 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC0 := h4.trans hC4
  set p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : p ≠ 0 := fun h => by simpa [p] using congr_arg Subtype.val h
  set ν := geometricMeasure p
  have hν (j : ℕ) : ν {j} = ENNReal.ofReal ((1 / 2) ^ j * (1 / 2)) := by
    rw [geometricMeasure_singleton hp]
    norm_num [p]
  have hi (s) (hs : s ∈ Icc (-1 : ℝ) 1) := integrable_shells hC0 hν hs
  have hc (j : ℕ) (z : ℝ) : ContinuousAt (shells C j z) z ∧ ContinuousAt (shells C j z) (-z) :=
    ⟨continuousAt_const.congr (shells_eventuallyEq_zero C j rfl).symm,
      continuousAt_const.congr (shells_eventuallyEq_zero C j (abs_neg z)).symm⟩
  have hP (s) (hs : s ∈ Ioo (-1 : ℝ) 1) :
      teacherParisiValue ν (shells C) α s ≤ -|K| - Real.log 2 := by
    refine (teacherParisiValue_shells_le hC4 hν hα hs).trans_eq ?_
    rw [hC]
    field_simp
    ring
  refine ⟨ν, shells C, inferInstance, measurable_shells C, shells_nonpos hC0, hi, hc,
    fun s hs => (hP s hs).trans (by linarith [le_abs_self K]), fun M hM τ => ?_⟩
  have h0 {t : ℝ} (ht : |t| = 1) :
      ∫ θ, shells C θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun θ =>
      (shells_eventuallyEq_zero C θ.1 (by rw [abs_mul, ht, one_mul])).eq_of_nhds)
  have hsup : ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (shells C) α s ≤ -Real.log 2 := by
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨0, by norm_num⟩
    exact ciSup_le fun s => (hP s s.property).trans (by linarith [abs_nonneg K])
  have h := tendsto_integral_abs_freeEnergy_sub_of_le (a := 0) (measurable_shells C)
    measurable_zero (integrable_zero _ _ _) (shells_nonpos hC0) hi (ae_of_all _ fun θ => hc _ _)
    hα hM τ
  have h1 := h0 (t := 1) (by simp)
  have h2 := h0 (t := -1) (by simp)
  simp only [one_mul] at h1
  simp only [neg_one_mul] at h2
  rwa [h1, h2, mul_zero, zero_sub, max_self, max_eq_right hsup] at h

end SpinGlasses
