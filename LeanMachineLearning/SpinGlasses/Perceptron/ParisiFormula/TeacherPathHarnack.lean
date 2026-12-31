/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathExtension
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionHarnack
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Analysis.Real.Sqrt
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# The value of a path at two overlaps with the teacher

At the overlap `s` with the teacher the recursion of a pattern with the field `z` of the teacher
starts from `s z`, and the residual path is `(p - s²) / (1 - s²)`. A change of the overlap moves
only the point after the first step, by a small amount in mean square. This file compares the values
of one path at two overlaps `s` and `t`, without regularity of the activation function: the path `q`
at the overlap `t` is compared with the path `u ↦ q (u / (1 - ε))` at the overlap `s`, which has
the value `1` from the weight `1 - ε` on. The error is
`((t - s)² + |s² - t²|) / (2 ε (1 - ∫₀¹ q))`, for a path with values at least `s²` and `t²`.

## Main results

* `SpinGlasses.integral_stepPathRecursion_residual`: for an activation without a teacher, the mean
  value of the residual path is the value of the path.
* `SpinGlasses.stepPathRecursion_overlap_le_add_sq`: the comparison for one pattern and one step
  path.
* `SpinGlasses.monotonePathRecursion_antitone_of_integrable`,
  `SpinGlasses.IsIntegrableActivation.integral_monotonePathRecursion_antitone`: the value is
  nonincreasing in the path.
* `SpinGlasses.teacherEnergyValue_le_add_div_integral`: the comparison of the mean values for every
  monotone path.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology

namespace SpinGlasses

variable {f : ℝ → ℝ} {k : ℕ} {ζ p : ℕ → ℝ} {s t : ℝ}

/-- **The value of a step path that ends at `1`,** for the function `y ↦ f (b + c y)`: it is the
recursion of `f` from the point `b`, without the last level, which has the variance `0`. -/
theorem stepPathRecursion_comp_add_mul (f : ℝ → ℝ) (b c : ℝ) (h : IsStepPath k ζ p)
    (h1 : p k = 1) : stepPathRecursion (fun y => f (b + c * y)) 1 k ζ p =
      parisiRecursion f k ζ (fun i => c * √(p (i + 1) - p i)) b := by
  rw [stepPathRecursion_eq_parisiRecursion _ _ h, h1]
  simp [parisiRecursion_comp_add_mul]

/-- **The residual path at an overlap `s` with** `s² ≤ p 1` is a step path. -/
theorem IsStepPath.residual (h : IsStepPath k ζ p) (hs : s ^ 2 < 1) (hp : s ^ 2 ≤ p 1) :
    IsStepPath k ζ fun i => if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2) where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := rfl
  monotoneOn_value := fun i hi j hj hij => by
    have hd := sub_pos.2 hs
    rcases i.eq_zero_or_pos with rfl | hi0
    · rcases j.eq_zero_or_pos with rfl | hj0
      · exact le_rfl
      · simp only [ite_true, hj0.ne', ite_false]
        have := h.monotoneOn_value (mem_Iic.2 h.one_le) hj hj0
        exact div_nonneg (by linarith) hd.le
    · simp only [hi0.ne', (hi0.trans_le hij).ne', ite_false]
      have := h.monotoneOn_value hi hj hij
      gcongr

/-- The rescaled increments of the residual path: the first one is `p 1 - s²`, and the others are
the increments of `p`. -/
theorem sqrt_one_sub_sq_mul_sqrt_residual_sub (hs : s ^ 2 < 1) (i : ℕ) :
    √(1 - s ^ 2) * √((p (i + 1) - s ^ 2) / (1 - s ^ 2) -
      if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) =
        √(p (i + 1) - if i = 0 then s ^ 2 else p i) := by
  have hd := sub_pos.2 hs
  rw [← Real.sqrt_mul hd.le]
  congr 1
  split_ifs <;> field_simp <;> ring

/-- The rescaled increments of the residual path, with the total variance `1` at the end: they are
the increments of `p` with the last value `1`, except that the first one is `p 1 - s²`. -/
theorem sqrt_one_sub_sq_mul_sqrt_update_residual_sub (hs : s ^ 2 < 1) (i : ℕ) :
    √(1 - s ^ 2) * √(update (fun i => if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) (k + 1) 1
      (i + 1) - if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) =
        √(update p (k + 1) 1 (i + 1) - if i = 0 then s ^ 2 else p i) := by
  have hd := sub_pos.2 hs
  rw [← Real.sqrt_mul hd.le]
  congr 1
  rcases eq_or_ne i k with rfl | hik
  · simp only [update_self]
    split_ifs <;> field_simp <;> ring
  · have : i + 1 ≠ k + 1 := by omega
    simp only [update_of_ne this, Nat.succ_ne_zero, ite_false]
    split_ifs <;> field_simp <;> ring

/-- **The value of a path at an overlap,** as the recursion of `f` from the field `s z` of the
teacher. The first level has the variance `p 1 - s²`. -/
theorem stepPathRecursion_residual (f : ℝ → ℝ) (k : ℕ) (ζ p : ℕ → ℝ) (hs : s ^ 2 < 1) (z : ℝ) :
    stepPathRecursion (fun y => f (s * z + √(1 - s ^ 2) * y)) 1 k ζ
      (fun i => if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) = parisiRecursion f (k + 1) ζ
        (fun i => √(update p (k + 1) 1 (i + 1) - if i = 0 then s ^ 2 else p i)) (s * z) := by
  rw [stepPathRecursion_def, parisiRecursion_comp_add_mul, mul_zero, add_zero]
  simp only [sqrt_one_sub_sq_mul_sqrt_update_residual_sub hs]

/-- **The mean value of a path at an overlap, for an activation without a teacher.** Let `p` be a
step path with `s² ≤ p 1`, and let the terminal function `f` be bounded. The mean over the field `z`
of the teacher of the value of the residual path at the overlap `s` is the value of `p`. -/
theorem integral_stepPathRecursion_residual (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (h : IsStepPath k ζ p) (hs : s ^ 2 < 1) (hs' : s ^ 2 ≤ p 1) :
    ∫ z, stepPathRecursion (fun y => f (s * z + √(1 - s ^ 2) * y)) 1 k ζ
      (fun i => if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) ∂gaussianReal 0 1 =
        stepPathRecursion f 1 k ζ p := by
  have h1 := h.one_le
  have hA := measurable_parisiRecursion hf k (fun i => ζ (i + 1))
    fun i => √(update p (k + 1) 1 (i + 1 + 1) - p (i + 1))
  have hconv := (integrable_and_integral_comp_add_mul_prod_gaussianReal hA (x := 0) (a := s)
    (b := √(p 1 - s ^ 2)) (c := √(p 1))
    (by rw [Real.sq_sqrt ((sq_nonneg s).trans hs'), Real.sq_sqrt (sub_nonneg.2 hs')]; ring)
    (.of_bound (hA.comp (by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun y => abs_parisiRecursion_le hf hC k _ _ _))).2
  simp only [stepPathRecursion_residual f k ζ p hs, stepPathRecursion_def, parisiRecursion_succ,
    h.weight_zero, logMeanExp_zero, h.value_zero, Nat.succ_ne_zero, ite_true, ite_false, zero_add,
    sub_zero, update_of_ne (by omega : 1 ≠ k + 1)] at hconv ⊢
  exact hconv

/-- **The value of one path at two overlaps with the teacher.** Let `p` be a step path with values
at most `1` and with `s², t² ≤ p 1`, and let `0 < ε < 1`. The path `p` is compressed to `[0, 1 - ε)`
and followed by the value `1`. For a pattern with the field `z` of the teacher, the value of the new
path at the overlap `s` is at most the value of `p` at the overlap `t`, plus
`((t - s)² z² + (√(p 1 - t²) - √(p 1 - s²))²) / (2 ε (1 - ∫₀¹ p))`. -/
theorem stepPathRecursion_overlap_le_add_sq (hf : Measurable f) (z : ℝ) (h : IsStepPath k ζ p)
    (hp : p k ≤ 1) (hint : ∫ u in (0 : ℝ)..1, stepPath k ζ p u < 1) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ^ 2 < 1) (ht : t ^ 2 < 1) (hs' : s ^ 2 ≤ p 1)
    (ht' : t ^ 2 ≤ p 1)
    (hi : Integrable (fun y => f (t * z + √(1 - t ^ 2) * y)) (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f (t * z + √(1 - t ^ 2) * y))) (gaussianReal 0 1))
    (hi' : Integrable (fun y => f (s * z + √(1 - s ^ 2) * y)) (gaussianReal 0 1))
    (he' : Integrable (fun y => Real.exp (f (s * z + √(1 - s ^ 2) * y))) (gaussianReal 0 1)) :
    stepPathRecursion (fun y => f (s * z + √(1 - s ^ 2) * y)) 1 (k + 1)
        (fun i => if i ≤ k then (1 - ε) * ζ i else 1)
        (fun i => if i = 0 then 0 else ((if i ≤ k then p i else 1) - s ^ 2) / (1 - s ^ 2)) ≤
      stepPathRecursion (fun y => f (t * z + √(1 - t ^ 2) * y)) 1 k ζ
        (fun i => if i = 0 then 0 else (p i - t ^ 2) / (1 - t ^ 2)) +
          ((t - s) ^ 2 * z ^ 2 + (√(p 1 - t ^ 2) - √(p 1 - s ^ 2)) ^ 2) /
            (2 * ε * (1 - ∫ u in (0 : ℝ)..1, stepPath k ζ p u)) := by
  have hsq {u : ℝ} (hu : u ^ 2 ≤ p 1) (i : ℕ) (hi : i < k + 1) :
      √(update p (k + 1) 1 (i + 1) - if i = 0 then u ^ 2 else p i) ^ 2 =
        (update p (k + 1) 1 (i + 1) - p i) - if i = 0 then u ^ 2 else 0 := by
    rcases eq_or_ne i 0 with rfl | hi0
    · have h1 := h.one_le
      rw [update_of_ne (by omega)]
      simpa [h.value_zero] using Real.sq_sqrt (sub_nonneg.2 hu)
    · simpa [hi0] using Real.sq_sqrt (h.increment_nonneg hp hi)
  have hsum {u : ℝ} (hu : u ^ 2 ≤ p 1) (hu1 : u ^ 2 < 1) : √(∑ i ∈ Finset.range (k + 1),
      √(update p (k + 1) 1 (i + 1) - if i = 0 then u ^ 2 else p i) ^ 2) = √(1 - u ^ 2) := by
    rw [Finset.sum_congr rfl fun i hi => hsq hu i (Finset.mem_range.1 hi),
      Finset.sum_sub_distrib, h.sum_increment]
    simp
  have hW : ∑ i ∈ Finset.range (k + 1),
      ζ i * √(update p (k + 1) 1 (i + 1) - if i = 0 then t ^ 2 else p i) ^ 2 =
        1 - ∫ u in (0 : ℝ)..1, stepPath k ζ p u := by
    rw [← h.sum_weight_mul_increment]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hsq ht' i (Finset.mem_range.1 hi)]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [h.weight_zero]
    · simp [hi0]
  have hext := h.extend (sub_pos.2 hε.2) (sub_lt_self 1 hε.1) hp
  have hL : stepPathRecursion (fun y => f (s * z + √(1 - s ^ 2) * y)) 1 (k + 1)
      (fun i => if i ≤ k then (1 - ε) * ζ i else 1)
      (fun i => if i = 0 then 0 else ((if i ≤ k then p i else 1) - s ^ 2) / (1 - s ^ 2)) =
        parisiRecursion f (k + 1) (fun i => (1 - ε) * ζ i)
          (fun i => √(update p (k + 1) 1 (i + 1) - if i = 0 then s ^ 2 else p i)) (s * z) := by
    rw [stepPathRecursion_comp_add_mul f _ _ (hext.residual hs (by simpa [h.one_le] using hs'))
      (by simp [div_self (sub_pos.2 hs).ne'])]
    refine congrFun (parisiRecursion_congr f (fun i hi => ite_eq_left (Nat.lt_succ_iff.1 hi))
      fun i hi => ?_) _
    have hi := Nat.lt_succ_iff.1 hi
    simp only [Nat.succ_ne_zero, ite_false]
    rw [sqrt_one_sub_sq_mul_sqrt_residual_sub (p := fun i => if i ≤ k then p i else 1) hs]
    rcases hi.eq_or_lt with rfl | hik
    · simp
    · simp [hi, Nat.succ_le_of_lt hik, hik.ne]
  rw [stepPathRecursion_residual f k ζ p ht, hL]
  refine (parisiRecursion_one_sub_mul_le_add_sq hf h.weight_zero
    (fun i hi => ⟨h.weight_pos i.succ_pos (Nat.succ_le_of_lt hi),
      h.weight_le_one (Nat.succ_le_of_lt hi)⟩) hε (fun i _ => by simp)
    (hW ▸ sub_pos.2 hint) (by simpa only [hsum ht' ht] using hi)
    (by simpa only [hsum ht' ht] using he) (by simpa only [hsum hs' hs] using hi')
    (by simpa only [hsum hs' hs] using he')).trans_eq ?_
  have h1 := h.one_le
  rw [hW, update_of_ne (by omega : 0 + 1 ≠ k + 1)]
  simp only [ite_true, zero_add, ← sub_mul, mul_pow]

/-! ### Monotone paths -/

/-- The value at a monotone path is nonincreasing in the path. -/
theorem monotonePathRecursion_antitone_of_integrable {T : ℝ} {q q' : ℝ → ℝ} (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hq : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ q u) (hq' : ∀ u ∈ Ioo (0 : ℝ) 1, q' u ≤ T)
    (hle : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ q' u) :
    monotonePathRecursion f T q' ≤ monotonePathRecursion f T q := by
  have := nonempty_stepPath_le hq
  exact le_ciInf fun r => monotonePathRecursion_le_stepPathRecursion hf hfi hfe hq' r.property.1
    fun u hu => (r.property.2 u hu).trans (hle u hu)

/-- The mean value at a monotone path is nonincreasing in the path. -/
theorem IsIntegrableActivation.integral_monotonePathRecursion_antitone {Θ : Type*}
    [MeasurableSpace Θ] {ν : Measure Θ} [SFinite ν] {F : Θ → ℝ → ℝ}
    (h : IsIntegrableActivation ν F) {q q' : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hq' : IsMonotonePath 1 q') (hle : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ q' u) :
    ∫ θ, monotonePathRecursion (F θ) 1 q' ∂ν ≤ ∫ θ, monotonePathRecursion (F θ) 1 q ∂ν :=
  integral_mono_ae (h.integrable_monotonePathRecursion hq') (h.integrable_monotonePathRecursion hq)
    (h.ae_integrable_sqrt_one.mono fun _ hθ => monotonePathRecursion_antitone_of_integrable
      h.measurable.of_uncurry_left hθ.1 hθ.2 (fun u hu => (hq.mem_Icc u hu).1)
        (fun u hu => (hq'.mem_Icc u hu).2) hle)

/-- The residual path of a step path with values at least `s²`, as a function on `(0, 1)`. -/
theorem stepPath_residual_eq_max (h : IsStepPath k ζ p) (hs : s ^ 2 < 1) (hp : s ^ 2 ≤ p 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stepPath k ζ (fun i => if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) u =
      max ((stepPath k ζ p u - s ^ 2) / (1 - s ^ 2)) 0 := by
  obtain ⟨i, hi, hiu⟩ := h.exists_mem_Ico ⟨hu.1.le, hu.2⟩
  have h1 := h.monotoneOn_value (mem_Iic.2 h.one_le) (mem_Iic.2 (Nat.succ_le_of_lt hi))
    (Nat.succ_le_succ i.zero_le)
  rw [(h.residual hs hp).stepPath_of_mem_Ico hi hiu, h.stepPath_of_mem_Ico hi hiu,
    max_eq_left (div_nonneg (by linarith) (sub_pos.2 hs).le), ite_eq_right (Nat.succ_ne_zero i)]

section Teacher

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {ε : ℝ} {q : ℝ → ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The mean value of the recursion at the overlap `s` with the teacher, for the path `q`. -/
local notation "teacherEnergyValue[" ν ", " f ", " s ", " q "]" =>
  ∫ θ, monotonePathRecursion (atOverlap[f, s] θ) 1 (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0)
    ∂Measure.prod ν (gaussianReal 0 1)

/-- The mean value of a step path at an overlap, with the residual step path. -/
private theorem teacherEnergyValue_stepPath
    (hs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (h : IsStepPath k ζ p) (hs1 : s ^ 2 < 1) (hp : s ^ 2 ≤ p 1) (hk : p k ≤ 1) :
    teacherEnergyValue[ν, f, s, stepPath k ζ p] = ∫ θ, stepPathRecursion (atOverlap[f, s] θ) 1 k ζ
      (fun i => if i = 0 then 0 else (p i - s ^ 2) / (1 - s ^ 2)) ∂ν.prod (gaussianReal 0 1) := by
  have h1 := h.residual hs1 hp
  have h2 : (if k = 0 then 0 else (p k - s ^ 2) / (1 - s ^ 2)) ≤ 1 := by
    rw [ite_eq_right (Nat.one_le_iff_ne_zero.1 h.one_le)]
    exact (div_le_one (sub_pos.2 hs1)).2 (by linarith)
  have h3 := h1.isMonotonePath h2
  have h4 := (h.isMonotonePath hk).max_sub_div hs1
  rw [← hs.integral_monotonePathRecursion_stepPath h1 h2]
  exact le_antisymm
    (hs.integral_monotonePathRecursion_antitone h3 h4 fun u hu =>
      (stepPath_residual_eq_max h hs1 hp hu).le)
    (hs.integral_monotonePathRecursion_antitone h4 h3 fun u hu =>
      (stepPath_residual_eq_max h hs1 hp hu).ge)

/-- The comparison of the mean values of one step path at two overlaps. -/
private theorem integral_stepPathRecursion_overlap_le
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hft : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t])
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (h : IsStepPath k ζ p)
    (hp : p k ≤ 1) (hint : ∫ u in (0 : ℝ)..1, stepPath k ζ p u < 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hs : s ^ 2 < 1) (ht : t ^ 2 < 1) (hs' : s ^ 2 ≤ p 1) (ht' : t ^ 2 ≤ p 1) :
    teacherEnergyValue[ν, f, s, fun u => if u < 1 - ε then stepPath k ζ p (u / (1 - ε)) else 1] ≤
      teacherEnergyValue[ν, f, t, stepPath k ζ p] + ((t - s) ^ 2 + |s ^ 2 - t ^ 2|) /
        (2 * ε * (1 - ∫ u in (0 : ℝ)..1, stepPath k ζ p u)) := by
  have hext := h.extend (sub_pos.2 hε.2) (sub_lt_self 1 hε.1) hp
  have hs'' : s ^ 2 ≤ if 1 ≤ k then p 1 else 1 := by simpa [h.one_le] using hs'
  have hv := teacherEnergyValue_stepPath hfs hext hs hs'' (by simp)
  simp only [h.stepPath_extend (sub_pos.2 hε.2)] at hv
  rw [hv, teacherEnergyValue_stepPath hft h ht ht' hp]
  set W := 2 * ε * (1 - ∫ u in (0 : ℝ)..1, stepPath k ζ p u)
  have hW : 0 < W := mul_pos (mul_pos two_pos hε.1) (sub_pos.2 hint)
  have hone {u : ℝ} (hu : u ^ 2 < 1) {q : ℕ → ℝ} {j : ℕ} (hj : j ≠ 0) (hq : q j ≤ 1) :
      (if j = 0 then 0 else (q j - u ^ 2) / (1 - u ^ 2)) ≤ 1 := by
    rw [ite_eq_right hj]
    exact (div_le_one (sub_pos.2 hu)).2 (sub_le_sub_right hq _)
  have hi := hft.integrable_stepPathRecursion (h.residual ht ht')
    (hone ht (Nat.one_le_iff_ne_zero.1 h.one_le) hp)
  have hz : Integrable (fun θ : Θ × ℝ => (t - s) ^ 2 * θ.2 ^ 2 + |s ^ 2 - t ^ 2|)
      (ν.prod (gaussianReal 0 1)) :=
    (((memLp_id_gaussianReal 2).integrable_sq.comp_snd ν).const_mul _).add (integrable_const _)
  have hsq : (√(p 1 - t ^ 2) - √(p 1 - s ^ 2)) ^ 2 ≤ |s ^ 2 - t ^ 2| := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_sqrt_sub_sqrt_le (p 1 - t ^ 2) (p 1 - s ^ 2)) 2
    rwa [sq_abs, Real.sq_sqrt (abs_nonneg _), sub_sub_sub_cancel_left] at h2
  have e : ∫ θ : Θ × ℝ, ((t - s) ^ 2 * θ.2 ^ 2 + |s ^ 2 - t ^ 2|) / W ∂ν.prod (gaussianReal 0 1) =
      ((t - s) ^ 2 + |s ^ 2 - t ^ 2|) / W := by
    rw [integral_div, integral_add (hz.sub (integrable_const _) |>.congr
      (ae_of_all _ fun _ => add_sub_cancel_right _ _)) (integrable_const _)]
    simp [integral_const_mul, integral_fun_snd (fun z : ℝ => z ^ 2),
      integral_sq_gaussianReal_zero_one]
  rw [← e, ← integral_add hi (hz.div_const W)]
  refine integral_mono_ae (hfs.integrable_stepPathRecursion (hext.residual hs hs'')
    (hone hs (q := fun i => if i ≤ k then p i else 1) k.succ_ne_zero (by simp)))
    (hi.add (hz.div_const W)) ?_
  filter_upwards [hfs.integrable.prod_right_ae, hfs.ae_integrable_exp,
    hft.integrable.prod_right_ae, hft.ae_integrable_exp] with θ k1 k2 k3 k4
  have hm : Measurable (f θ.1 θ.2) :=
    hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (stepPathRecursion_overlap_le_add_sq hm θ.2 h hp hint hε hs ht hs' ht' k3 k4 k1
    k2).trans ?_
  gcongr

/-- The path that is equal to `Q (u / a)` for `u < a` and to `1` from the weight `a` on is a
monotone path. -/
theorem IsMonotonePath.ite_div {Q : ℝ → ℝ} (hQ : IsMonotonePath 1 Q) {a : ℝ} (ha : 0 < a) :
    IsMonotonePath 1 fun u => if u < a then Q (u / a) else 1 where
  monotoneOn u hu v hv huv := by
    have h1 {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (hwa : w < a) : w / a ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hw.1 ha, (div_lt_one ha).2 hwa⟩
    beta_reduce
    split_ifs with h2 h3 h3
    · exact hQ.monotoneOn (h1 hu h2) (h1 hv h3) (div_le_div_of_nonneg_right huv ha.le)
    · exact (hQ.mem_Icc _ (h1 hu h2)).2
    · exact absurd (huv.trans_lt h3) h2
    · exact le_rfl
  mem_Icc u hu := by
    split_ifs with h2
    · exact hQ.mem_Icc _ ⟨div_pos hu.1 ha, (div_lt_one ha).2 h2⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-- **The mean value of a monotone path at two overlaps with the teacher.** Let `f` satisfy the
integrability conditions at the overlaps `s` and `t`, with `s², t² < 1`. Let `q` be a monotone path
with values in `[0, 1]`, with `s², t² ≤ q` on `(0, 1)` and `∫₀¹ q < 1`, and let `0 < ε < 1`. At the
overlap `s`, the mean value of the path that is equal to `q (u / (1 - ε))` on `(0, 1 - ε)` and to
`1` on `[1 - ε, 1)` is at most the mean value of `q` at the overlap `t`, plus
`((t - s)² + |s² - t²|) / (2 ε (1 - ∫₀¹ q))`. The error does not depend on `f`. -/
theorem teacherEnergyValue_le_add_div_integral
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfs : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hft : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t])
    (hs : s ^ 2 < 1) (ht : t ^ 2 < 1) (hq : IsMonotonePath 1 q)
    (hsq : ∀ u ∈ Ioo (0 : ℝ) 1, s ^ 2 ≤ q u) (htq : ∀ u ∈ Ioo (0 : ℝ) 1, t ^ 2 ≤ q u)
    (hint : ∫ u in (0 : ℝ)..1, q u < 1) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    teacherEnergyValue[ν, f, s, fun u => if u < 1 - ε then q (u / (1 - ε)) else 1] ≤
      teacherEnergyValue[ν, f, t, q] +
        ((t - s) ^ 2 + |s ^ 2 - t ^ 2|) / (2 * ε * (1 - ∫ u in (0 : ℝ)..1, q u)) := by
  have ha : 0 < 1 - ε := sub_pos.2 hε.2
  obtain ⟨ξ, -, P, -, hP, -, hlim⟩ := hq.exists_seq_isStepPath
  have hM (n : ℕ) := (hP n).1.isMonotonePath (hP n).2.1
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_integral_abs_sub hM hq hlim
  -- the first value of a step path above `q`
  have h1 (n : ℕ) {R : ℝ} (hR : ∀ u ∈ Ioo (0 : ℝ) 1, R ≤ q u) : R ≤ P n 1 := by
    have h1 := (hP n).1.weight_pos one_pos (hP n).1.one_le
    have h2 := (hP n).1.weight_le_one (hP n).1.one_le
    have h3 : ξ n 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine (hR _ h3).trans (((hP n).2.2 _ h3).trans_eq ((hP n).1.stepPath_of_mem_Ico
      (Nat.succ_pos n) ⟨?_, ?_⟩))
    · rw [(hP n).1.weight_zero]; linarith
    · rw [zero_add]; linarith
  have hI : Tendsto (fun n => ∫ u in (0 : ℝ)..1, stepPath (n + 1) (ξ n) (P n) u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, q u)) := hq.tendsto_integral hM hlim
  have hquasi : QuasiMeasurePreserving (fun u : ℝ => (1 - ε)⁻¹ * u) :=
    ⟨by fun_prop, by
      rw [Real.map_volume_mul_left (inv_ne_zero ha.ne')]
      exact Measure.smul_absolutelyContinuous⟩
  refine le_of_tendsto_of_tendsto (hfs.isPathContinuous_integral_monotonePathRecursion
    (fun n => ((hM (φ n)).ite_div ha).max_sub_div hs) ((hq.ite_div ha).max_sub_div hs) ?_)
    (((tendsto_const_nhds (x := (t - s) ^ 2 + |s ^ 2 - t ^ 2|)).div
      (((hI.comp hφ.tendsto_atTop).const_sub 1).const_mul (2 * ε))
        (mul_pos (mul_pos two_pos hε.1) (sub_pos.2 hint)).ne').const_add _) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo] at hae ⊢
    filter_upwards [hquasi.ae hae] with u hu hu1
    split_ifs with h2
    · rw [div_eq_inv_mul]
      exact (((hu (div_eq_inv_mul u (1 - ε) ▸ ⟨div_pos hu1.1 ha, (div_lt_one ha).2 h2⟩)).sub_const
        _).div_const _).max tendsto_const_nhds
    · exact tendsto_const_nhds
  · filter_upwards [(hI.comp hφ.tendsto_atTop).eventually_lt_const hint] with n hn
    refine (integral_stepPathRecursion_overlap_le hfs hft hf (hP _).1 (hP _).2.1 hn hε hs ht
      (h1 _ hsq) (h1 _ htq)).trans (add_le_add_left (hft.integral_monotonePathRecursion_antitone
        (hq.max_sub_div ht) ((hM _).max_sub_div ht) fun u hu => ?_) _)
    have := sub_pos.2 ht
    gcongr
    exact (hP _).2.2 u hu

end Teacher

end SpinGlasses
