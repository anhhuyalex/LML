/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogKernelIntegral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.LogMeanExpQuadratic
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The path recursion for a quadratic function

For the function `f y = b y² / 2` with `b ≥ 0` the recursion of a monotone path `q` has an explicit
value. Let `D t = 1 - b ∫ (1 - max (q u) t) du`. In terms of the distribution function `x` of the
path this is `1 - b ∫ x(s) ds` over `[t, 1]`. If `D 0 > 0`, which means `b (1 - ∫ q) < 1`, then the
value is `(b / 2) ∫ 1 / D(t) dt` over `[0, 1]`. This is explicit for a path with two values, and in
particular for a constant path. For the constant path `c` it is
`b c / (2 (1 - b (1 - c))) - log (1 - b (1 - c)) / 2`.

For `b ≥ 1` the function `exp f` is not integrable for the standard Gaussian law, and the recursion
of `f` is infinite at some paths. So the statements are about bounded functions `g n ≤ f` that
converge to `f`. The values for `g n` converge to the explicit value if `D 0 > 0`, and they tend to
infinity otherwise.

## Main definitions

* `SpinGlasses.quadraticPathDenom`: the function `D`.
* `SpinGlasses.quadraticPathValue`: the explicit value.

## Main results

* `SpinGlasses.quadraticPathValue_twoValues`: the value of a path with two values.
* `SpinGlasses.IsMonotonePath.tendsto_monotonePathRecursion_half_mul_sq`: convergence for
  `D 0 > 0`.
* `SpinGlasses.IsMonotonePath.tendsto_monotonePathRecursion_half_mul_sq_atTop`: divergence
  for `D 0 ≤ 0`.
* `SpinGlasses.IsMonotonePath.monotonePathRecursion_half_mul_sq`: the recursion of `b y² / 2`
  itself, for `b < 1`.
* `SpinGlasses.quadraticPathValue_const`: the value of a constant path, and
  `SpinGlasses.hasDerivWithinAt_quadraticPathValue_const`, its derivative.
* `SpinGlasses.IsMonotonePath.tendsto_quadraticPathValue`: continuity of the explicit value.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618.
* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, equation (1.15).

Both give the limit of the free energy by other formulas. No source was found for the formula on
this page.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

/-- **The denominator of a path** `q` for the function `b y² / 2`:
`D t = 1 - b ∫ (1 - max (q u) t) du` over `[0, 1]`. -/
noncomputable def quadraticPathDenom (b : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - b * ∫ u in (0 : ℝ)..1, (1 - max (q u) t)

/-- **The value of a path** `q` for the function `b y² / 2`: the number `(b / 2) ∫ 1 / D(t) dt` over
`[0, 1]`, where `D` is `quadraticPathDenom b q`. -/
noncomputable def quadraticPathValue (b : ℝ) (q : ℝ → ℝ) : ℝ :=
  b / 2 * ∫ t in (0 : ℝ)..1, (quadraticPathDenom b q t)⁻¹

variable {a b m v : ℝ} {D : ℝ → ℝ} {q q' : ℝ → ℝ} {ι : Type*} {l : Filter ι}
  {g : ι → ℝ → ℝ} {C : ι → ℝ}

theorem quadraticPathDenom_def (b : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    quadraticPathDenom b q t = 1 - b * ∫ u in (0 : ℝ)..1, (1 - max (q u) t) := rfl

theorem quadraticPathValue_def (b : ℝ) (q : ℝ → ℝ) :
    quadraticPathValue b q = b / 2 * ∫ t in (0 : ℝ)..1, (quadraticPathDenom b q t)⁻¹ := rfl

/-! ### The recursion with finitely many levels -/

/-- One level of the recursion, in terms of the denominators `A` and `A - b z (v - u)`. -/
private theorem logMeanExp_quadratic_level {z u v A C x : ℝ} (huv : u ≤ v) (hA : 0 < A)
    (hu : 0 < A - b * z * (v - u)) :
    Integrable (fun y => b / A / 2 * (x + √(v - u) * y) ^ 2 + C) (gaussianReal 0 1) ∧
    Integrable (fun y => Real.exp (z * (b / A / 2 * (x + √(v - u) * y) ^ 2 + C)))
      (gaussianReal 0 1) ∧
    logMeanExp (fun y => b / A / 2 * (x + √(v - u) * y) ^ 2 + C) (gaussianReal 0 1) z =
      b / (A - b * z * (v - u)) / 2 * x ^ 2 +
        (b / 2 * (∫ t in u..v, (A - b * z * (v - t))⁻¹) + C) := by
  have hs : √(v - u) ^ 2 = v - u := Real.sq_sqrt (sub_nonneg.2 huv)
  have e : 1 - b / A * z * √(v - u) ^ 2 = (A - b * z * (v - u)) / A := by
    rw [hs]
    field_simp
  have h : b / A * z * √(v - u) ^ 2 < 1 := by
    rw [← sub_pos, e]
    positivity
  obtain ⟨h1, h2, h3⟩ := logMeanExp_half_mul_sq_add_gaussianReal (C := C) (x := x) h
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [e, div_div_div_cancel_right₀ hA.ne', add_assoc]
  congr 2
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [ite_true, hs, mul_zero, zero_mul, sub_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [ite_eq_right hz]
  rw [← inv_div A, Real.log_inv, ← Real.mul_integral_inv_sub_mul hA hu]
  field_simp

/-- If `D` is affine on `[u, v]` with the slope `c ≥ 0` and positive at `u`, then `1 / D` is
integrable on `[u, v]`. -/
private theorem intervalIntegrable_inv_and_integral_eq {c u v : ℝ} (huv : u ≤ v) (hc : 0 ≤ c)
    (hu : 0 < D v - c * (v - u)) (hD : ∀ t ∈ Icc u v, D t = D v - c * (v - t)) :
    IntervalIntegrable (fun t => (D t)⁻¹) volume u v ∧
      ∫ t in u..v, (D t)⁻¹ = ∫ t in u..v, (D v - c * (v - t))⁻¹ := by
  have hcongr : EqOn (fun t => (D t)⁻¹) (fun t => (D v - c * (v - t))⁻¹) (uIcc u v) :=
    fun t ht => by simp only [hD t (uIcc_of_le huv ▸ ht)]
  refine ⟨ContinuousOn.intervalIntegrable (ContinuousOn.congr
    (fun t ht => ContinuousAt.continuousWithinAt ?_) hcongr),
    intervalIntegral.integral_congr hcongr⟩
  rw [uIcc_of_le huv] at ht
  exact ContinuousAt.inv₀ (by fun_prop)
    (by nlinarith [ht.1, ht.2] : 0 < D v - c * (v - t)).ne'

section Levels

variable [l.IsCountablyGenerated]

/-- **The recursion for a quadratic function, on all levels.** Let `D` be positive at the points
`q 0 ≤ … ≤ q r` with `D (q r) = 1`, and let `D` be affine on `[q p, q (p + 1)]` with the slope
`b ζ p`. Let `b ≥ 0`, and let the functions `g n` converge pointwise to `y ↦ b y² / 2` with
`0 ≤ g n y ≤ b y² / 2`. Then the values of the recursion with the variances `q (p + 1) - q p` are
at most `b x² / (2 D (q 0)) + b / 2 ∫ 1 / D`, and they converge to this number. -/
private theorem tendsto_parisiRecursion_half_mul_sq (hb : 0 ≤ b)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n y, 0 ≤ g n y) (hgb : ∀ n y, g n y ≤ b / 2 * y ^ 2)
    (hgt : ∀ y, Tendsto (g · y) l (𝓝 (b / 2 * y ^ 2))) (r : ℕ) : ∀ {ζ q : ℕ → ℝ},
    (∀ p < r, 0 ≤ ζ p) → (∀ p < r, q p ≤ q (p + 1)) → D (q r) = 1 →
    (∀ p < r, ∀ t ∈ Icc (q p) (q (p + 1)), D t = D (q (p + 1)) - b * ζ p * (q (p + 1) - t)) →
    (∀ p ≤ r, 0 < D (q p)) → ∀ x,
      (∀ n, parisiRecursion (g n) r ζ (fun p => √(q (p + 1) - q p)) x ∈
        Icc 0 (b / D (q 0) / 2 * x ^ 2 + b / 2 * ∫ t in q 0..q r, (D t)⁻¹)) ∧
      IntervalIntegrable (fun t => (D t)⁻¹) volume (q 0) (q r) ∧
      Tendsto (fun n => parisiRecursion (g n) r ζ (fun p => √(q (p + 1) - q p)) x) l
        (𝓝 (b / D (q 0) / 2 * x ^ 2 + b / 2 * ∫ t in q 0..q r, (D t)⁻¹)) := by
  induction r with
  | zero =>
    intro ζ q _ _ hD _ _ x
    simp only [parisiRecursion_zero, intervalIntegral.integral_same, hD, div_one, mul_zero,
      add_zero]
    exact ⟨fun n => ⟨hg0 n x, hgb n x⟩, .refl, hgt x⟩
  | succ r ih =>
    intro ζ q hζ hq hD hDq hD0 x
    have ih := ih (ζ := fun p => ζ (p + 1)) (q := fun p => q (p + 1))
      (fun p hp => hζ _ (by omega)) (fun p hp => hq _ (by omega)) hD
      (fun p hp => hDq _ (by omega)) (fun p hp => hD0 _ (by omega))
    have h01 : q 0 ≤ q 1 := hq 0 (by omega)
    have hz : 0 ≤ ζ 0 := hζ 0 (by omega)
    have h0 := hDq 0 (by omega) (q 0) ⟨le_rfl, h01⟩
    have hD0' : 0 < D (q 1) - b * ζ 0 * (q 1 - q 0) := h0 ▸ hD0 0 (by omega)
    set C := b / 2 * ∫ t in q 1..q (r + 1), (D t)⁻¹ with hC
    obtain ⟨i1, i2, i3⟩ := logMeanExp_quadratic_level (C := C) (x := x) h01 (hD0 1 (by omega)) hD0'
    rw [← h0] at i3
    obtain ⟨hint, hval⟩ := intervalIntegrable_inv_and_integral_eq h01 (mul_nonneg hb hz) hD0'
      (hDq 0 (by omega))
    have hint' := (ih 0).2.1
    have e : b / D (q 0) / 2 * x ^ 2 + b / 2 * ∫ t in q 0..q (r + 1), (D t)⁻¹ =
        logMeanExp (fun y => b / D (q 1) / 2 * (x + √(q 1 - q 0) * y) ^ 2 + C) (gaussianReal 0 1)
          (ζ 0) := by
      rw [i3, ← hval, ← intervalIntegral.integral_add_adjacent_intervals hint hint', hC]
      ring
    rw [e]
    let R (n : ι) : ℝ → ℝ := parisiRecursion (g n) r (fun p => ζ (p + 1))
      fun p => √(q (p + 1 + 1) - q (p + 1))
    have hm (n : ι) : Measurable fun y => R n (x + √(q 1 - q 0) * y) :=
      (measurable_parisiRecursion (hg n) r _ _).comp (by fun_prop)
    have hle (n : ι) (y : ℝ) := (ih (x + √(q 1 - q 0) * y)).1 n
    have hie (n : ι) : Integrable (fun y => Real.exp (ζ 0 * R n (x + √(q 1 - q 0) * y)))
        (gaussianReal 0 1) :=
      i2.mono' ((hm n).const_mul _).exp.aestronglyMeasurable (.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (hle n y).2 hz)
    have hi (n : ι) : Integrable (fun y => R n (x + √(q 1 - q 0) * y)) (gaussianReal 0 1) :=
      i1.mono' (hm n).aestronglyMeasurable (.of_forall fun y => by
        rw [Real.norm_of_nonneg (hle n y).1]
        exact (hle n y).2)
    exact ⟨fun n => ⟨le_logMeanExp_of_ae_le (fun _ => hi n) (hie n) (.of_forall fun y =>
      (hle n y).1), logMeanExp_le_logMeanExp (fun _ => hi n) (hie n) (fun _ => i1) i2
        (.of_forall fun y => (hle n y).2)⟩, hint.trans hint',
      tendsto_logMeanExp_of_dominated (.of_forall fun n => (hm n).aestronglyMeasurable)
        (fun _ => i1) i2
        (.of_forall fun n => .of_forall fun y => (abs_of_nonneg (hle n y).1).trans_le (hle n y).2)
        (.of_forall fun n => .of_forall fun y =>
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle n y).2 hz))
        i2 (.of_forall fun y => (ih _).2.2)⟩

end Levels

/-! ### The denominator of a path -/

/-- The maximum of a monotone path and a constant is integrable. -/
theorem IsMonotonePath.intervalIntegrable_max_const (h : IsMonotonePath 1 q) (t : ℝ) :
    IntervalIntegrable (fun u => max (q u) t) volume 0 1 :=
  ⟨h.intervalIntegrable.1.sup (integrable_const t), h.intervalIntegrable.2.sup (integrable_const t)⟩

/-- The denominator in terms of the integral of `max (q u) t`. -/
theorem IsMonotonePath.quadraticPathDenom_eq (b : ℝ) (h : IsMonotonePath 1 q) (t : ℝ) :
    quadraticPathDenom b q t = 1 - b * (1 - ∫ u in (0 : ℝ)..1, max (q u) t) := by
  rw [quadraticPathDenom_def, intervalIntegral.integral_sub intervalIntegrable_const
    (h.intervalIntegrable_max_const t)]
  simp

/-- The denominator at `0` is `1 - b (1 - ∫ q)`. -/
theorem IsMonotonePath.quadraticPathDenom_zero (h : IsMonotonePath 1 q) :
    quadraticPathDenom b q 0 = 1 - b * (1 - ∫ u in (0 : ℝ)..1, q u) := by
  rw [h.quadraticPathDenom_eq, intervalIntegral.integral_congr_Ioo_of_le (g := q) zero_le_one
    fun u hu => max_eq_left (h.mem_Icc u hu).1]

/-- The denominator at `1` is `1`. -/
theorem IsMonotonePath.quadraticPathDenom_one (h : IsMonotonePath 1 q) :
    quadraticPathDenom b q 1 = 1 := by
  have e : ∫ u in (0 : ℝ)..1, (1 - max (q u) 1) = ∫ u in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu => by
      simp only [max_eq_right (h.mem_Icc u hu).2, sub_self]
  simp [quadraticPathDenom_def, e]

/-- For `b ≥ 0` the denominator is nondecreasing and Lipschitz with the constant `b`. -/
theorem IsMonotonePath.quadraticPathDenom_sub_mem_Icc (hb : 0 ≤ b) (h : IsMonotonePath 1 q)
    {s t : ℝ} (hst : s ≤ t) :
    quadraticPathDenom b q t - quadraticPathDenom b q s ∈ Icc 0 (b * (t - s)) := by
  have e : quadraticPathDenom b q t - quadraticPathDenom b q s =
      b * ∫ u in (0 : ℝ)..1, (max (q u) t - max (q u) s) := by
    rw [h.quadraticPathDenom_eq, h.quadraticPathDenom_eq, intervalIntegral.integral_sub
      (h.intervalIntegrable_max_const t) (h.intervalIntegrable_max_const s)]
    ring
  have hi : IntervalIntegrable (fun u => max (q u) t - max (q u) s) volume 0 1 :=
    (h.intervalIntegrable_max_const _).sub
      (h.intervalIntegrable_max_const _)
  rw [e]
  constructor
  · exact mul_nonneg hb (intervalIntegral.integral_nonneg zero_le_one fun u _ =>
      sub_nonneg.2 (max_le_max_left _ hst))
  · refine mul_le_mul_of_nonneg_left ?_ hb
    simpa using intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
      (fun u _ => show _ ≤ t - s by
        rcases le_total (q u) s with h' | h'
        · rw [max_eq_right h', max_eq_right (h'.trans hst)]
        · rw [max_eq_left h']
          rcases le_total (q u) t with h'' | h''
          · rw [max_eq_right h'']; linarith
          · rw [max_eq_left h'']; linarith)

/-- The denominators of two monotone paths differ by at most `b ∫ |q - q'|`. -/
theorem IsMonotonePath.abs_quadraticPathDenom_sub_le (hb : 0 ≤ b) (h : IsMonotonePath 1 q)
    (h' : IsMonotonePath 1 q') (t : ℝ) :
    |quadraticPathDenom b q t - quadraticPathDenom b q' t| ≤
      b * ∫ u in (0 : ℝ)..1, |q u - q' u| := by
  have hi := (h.intervalIntegrable_max_const t).sub (h'.intervalIntegrable_max_const t)
  have e : quadraticPathDenom b q t - quadraticPathDenom b q' t =
      b * ∫ u in (0 : ℝ)..1, (max (q u) t - max (q' u) t) := by
    rw [h.quadraticPathDenom_eq, h'.quadraticPathDenom_eq, intervalIntegral.integral_sub
      (h.intervalIntegrable_max_const t) (h'.intervalIntegrable_max_const t)]
    ring
  rw [e, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hi.abs
      (h.intervalIntegrable.sub h'.intervalIntegrable).abs
        fun u _ => abs_max_sub_max_le_abs _ _ _)) hb

/-- **The denominator of a step path is affine between two values of the path,** with the slope
`b ζ p` on `[q p, q (p + 1)]`. The last interval is `[q k, 1]`. -/
theorem IsStepPath.quadraticPathDenom_eq {k : ℕ} {ζ q : ℕ → ℝ} (h : IsStepPath k ζ q)
    (hk : q k ≤ 1) {p : ℕ} (hp : p ≤ k) {t : ℝ}
    (ht : t ∈ Icc (q p) (Function.update q (k + 1) 1 (p + 1))) :
    quadraticPathDenom b (stepPath k ζ q) t =
      quadraticPathDenom b (stepPath k ζ q) (Function.update q (k + 1) 1 (p + 1)) -
        b * ζ p * (Function.update q (k + 1) 1 (p + 1) - t) := by
  have hm := h.isMonotonePath hk
  set v := Function.update q (k + 1) 1 (p + 1) with hv
  have hz : ζ p ∈ Icc (0 : ℝ) 1 := h.weight_mem_Icc p (by omega)
  have e : ∫ u in (0 : ℝ)..1, (max (stepPath k ζ q u) v - max (stepPath k ζ q u) t) =
      ζ p * (v - t) := by
    have hi : IntervalIntegrable (fun u => max (stepPath k ζ q u) v - max (stepPath k ζ q u) t)
        volume 0 1 := (hm.intervalIntegrable_max_const _).sub (hm.intervalIntegrable_max_const _)
    have h1 : ∫ u in (0 : ℝ)..ζ p, (max (stepPath k ζ q u) v - max (stepPath k ζ q u) t) =
        ∫ u in (0 : ℝ)..ζ p, (v - t) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hz.1 fun u hu => ?_
      rcases p with _ | j
      · exact absurd (hu.1.trans hu.2) (by simp [h.weight_zero])
      have hj : j < k := by omega
      have hle : stepPath k ζ q u ≤ q (j + 1) := by
        rw [← h.stepPath_of_mem_Ico hj (u := max u (ζ j)) ⟨le_max_right _ _, max_lt hu.2
          (h.strictMonoOn_weight (mem_Iic.2 hj.le) (mem_Iic.2 hp) j.lt_succ_self)⟩]
        exact h.monotone_stepPath (le_max_left _ _)
      simp only [max_eq_right (hle.trans ht.1), max_eq_right (hle.trans (ht.1.trans ht.2))]
    have h2 : ∫ u in ζ p..1, (max (stepPath k ζ q u) v - max (stepPath k ζ q u) t) =
        ∫ u in ζ p..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hz.2 fun u hu => ?_
      have hpk : p < k := lt_of_le_of_ne hp fun e =>
        absurd (hu.1.trans hu.2) (by simp [e, h.weight_last])
      have hle : v ≤ stepPath k ζ q u := by
        rw [hv, Function.update_of_ne (by omega), ← h.stepPath_of_mem_Ico hpk
          ⟨le_rfl, h.strictMonoOn_weight (mem_Iic.2 hp) (mem_Iic.2 hpk) p.lt_succ_self⟩]
        exact h.monotone_stepPath hu.1.le
      simp only [max_eq_left hle, max_eq_left (ht.2.trans hle), sub_self]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ζ p)
      (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hz)))
      (hi.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hz))),
      h1, h2]
    simp [mul_sub]
  have e' := intervalIntegral.integral_sub (hm.intervalIntegrable_max_const v)
    (hm.intervalIntegrable_max_const t)
  rw [hm.quadraticPathDenom_eq, hm.quadraticPathDenom_eq]
  linear_combination b * e' - b * e

/-- If the denominator is positive at `0`, then it is at least this number at all `t ≥ 0`. -/
theorem IsMonotonePath.quadraticPathDenom_pos (hb : 0 ≤ b) (h : IsMonotonePath 1 q)
    (h0 : 0 < quadraticPathDenom b q 0) {t : ℝ} (ht : 0 ≤ t) :
    quadraticPathDenom b q 0 ≤ quadraticPathDenom b q t ∧ 0 < quadraticPathDenom b q t :=
  have h1 := sub_nonneg.1 (h.quadraticPathDenom_sub_mem_Icc hb ht).1
  ⟨h1, h0.trans_le h1⟩

/-- The denominator is continuous. -/
theorem IsMonotonePath.continuous_quadraticPathDenom (hb : 0 ≤ b) (h : IsMonotonePath 1 q) :
    Continuous (quadraticPathDenom b q) := by
  refine (LipschitzWith.of_le_add_mul b.toNNReal fun s t => ?_).continuous
  rw [Real.coe_toNNReal b hb, Real.dist_eq]
  rcases le_total s t with hst | hst
  · have h1 := h.quadraticPathDenom_sub_mem_Icc hb hst
    have h2 := mul_nonneg hb (abs_nonneg (s - t))
    linarith [h1.1]
  · have := h.quadraticPathDenom_sub_mem_Icc hb hst
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    linarith [this.2]

/-! ### The value of a path -/

/-- The denominator depends only on the values of the path almost everywhere on `(0, 1)`. -/
theorem quadraticPathDenom_congr_ae (b : ℝ) (h : q =ᵐ[volume.restrict (Ioo 0 1)] q') :
    quadraticPathDenom b q = quadraticPathDenom b q' := by
  funext t
  simp only [quadraticPathDenom_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact congrArg (fun x => 1 - b * x) (integral_congr_ae (h.fun_comp fun x => 1 - max x t))

/-- The value depends only on the values of the path almost everywhere on `(0, 1)`. -/
theorem quadraticPathValue_congr_ae (b : ℝ) (h : q =ᵐ[volume.restrict (Ioo 0 1)] q') :
    quadraticPathValue b q = quadraticPathValue b q' := by
  rw [quadraticPathValue_def, quadraticPathValue_def, quadraticPathDenom_congr_ae b h]

/-- The denominator of a constant path. -/
theorem quadraticPathDenom_const (b c t : ℝ) :
    quadraticPathDenom b (fun _ => c) t = 1 - b * (1 - max c t) := by
  simp [quadraticPathDenom_def]

/-- The denominator of a path with the values `a` on `[0, m)` and `v` on `[m, 1)`. -/
theorem quadraticPathDenom_twoValues (hm : m ∈ Icc (0 : ℝ) 1) (a b v t : ℝ) :
    quadraticPathDenom b (stepPath 2 (twoValues m 1) (twoValues a v)) t =
      1 - b * (1 - m * max a t - (1 - m) * max v t) := by
  have h1 : EqOn (fun u => 1 - max (stepPath 2 (twoValues m 1) (twoValues a v) u) t)
      (fun _ => 1 - max a t) (Ioo 0 m) := fun u hu => by
    simp only [stepPath_twoValues_weight m a v hu.1.le, ite_eq_right (not_le.2 hu.2)]
  have h2 : EqOn (fun u => 1 - max (stepPath 2 (twoValues m 1) (twoValues a v) u) t)
      (fun _ => 1 - max v t) (Ioo m 1) := fun u hu => by
    simp only [stepPath_twoValues_weight m a v (hm.1.trans hu.1.le), ite_eq_left hu.1.le]
  rw [quadraticPathDenom_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_congr_uIoo (uIoo_of_le hm.1 ▸ h1)).2 intervalIntegrable_const)
      ((intervalIntegrable_congr_uIoo (uIoo_of_le hm.2 ▸ h2)).2 intervalIntegrable_const),
    intervalIntegral.integral_congr_Ioo_of_le hm.1 h1,
    intervalIntegral.integral_congr_Ioo_of_le hm.2 h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The value of a path with two values.** Let `D a = 1 - b (1 - m a - (1 - m) v)` and
`D v = 1 - b (1 - v)` be positive. The value of the path with the values `a` on `[0, m)` and `v` on
`[m, 1)` is `b a / (2 D a) + log (D v / D a) / (2 m) - log (D v) / 2`. -/
theorem quadraticPathValue_twoValues (hm : m ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hav : a ≤ v)
    (hv : v ≤ 1) (hDa : 0 < 1 - b * (1 - m * a - (1 - m) * v)) (hDv : 0 < 1 - b * (1 - v)) :
    quadraticPathValue b (stepPath 2 (twoValues m 1) (twoValues a v)) =
      b * a / (2 * (1 - b * (1 - m * a - (1 - m) * v))) +
        Real.log ((1 - b * (1 - v)) / (1 - b * (1 - m * a - (1 - m) * v))) / (2 * m) -
        Real.log (1 - b * (1 - v)) / 2 := by
  set D := quadraticPathDenom b (stepPath 2 (twoValues m 1) (twoValues a v)) with hD
  have hDt (t : ℝ) : D t = 1 - b * (1 - m * max a t - (1 - m) * max v t) :=
    quadraticPathDenom_twoValues ⟨hm.1.le, hm.2.le⟩ a b v t
  have e1 : 1 - b * (1 - v) - b * m * (v - a) = 1 - b * (1 - m * a - (1 - m) * v) := by ring
  rw [← e1] at hDa ⊢
  have hpos {A c u w t : ℝ} (hA : 0 < A) (hu : 0 < A - c * (w - u)) (ht : t ∈ Icc u w) :
      A - c * (w - t) ≠ 0 := by
    rcases le_total 0 c with h | h
    · nlinarith [mul_le_mul_of_nonneg_left ht.1 h]
    · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 ht.2)]
  have h1 : EqOn (fun t => (D t)⁻¹) (fun _ => (1 - b * (1 - v) - b * m * (v - a))⁻¹)
      (uIcc 0 a) := fun t ht => by
    rw [uIcc_of_le ha] at ht
    simp only [hDt, max_eq_left ht.2, max_eq_left (ht.2.trans hav), e1]
  have h2 : EqOn (fun t => (D t)⁻¹) (fun t => (1 - b * (1 - v) - b * m * (v - t))⁻¹)
      (uIcc a v) := fun t ht => by
    rw [uIcc_of_le hav] at ht
    simp only [hDt, max_eq_right ht.1, max_eq_left ht.2]
    ring_nf
  have h3 : EqOn (fun t => (D t)⁻¹) (fun t => (1 - b * (1 - t))⁻¹) (uIcc v 1) := fun t ht => by
    rw [uIcc_of_le hv] at ht
    simp only [hDt, max_eq_right ht.1, max_eq_right (hav.trans ht.1)]
    ring_nf
  have i2 : IntervalIntegrable (fun t => (1 - b * (1 - v) - b * m * (v - t))⁻¹) volume a v :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
      hpos hDv hDa (uIcc_of_le hav ▸ ht))
  have i3 : IntervalIntegrable (fun t => (1 - b * (1 - t))⁻¹) volume v 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
      hpos one_pos hDv (uIcc_of_le hv ▸ ht))
  have j1 := (intervalIntegrable_congr (h1.mono uIoc_subset_uIcc)).2
    (intervalIntegrable_const (μ := volume))
  have j2 := (intervalIntegrable_congr (h2.mono uIoc_subset_uIcc)).2 i2
  have j3 := (intervalIntegrable_congr (h3.mono uIoc_subset_uIcc)).2 i3
  have k2 := Real.mul_integral_inv_sub_mul hDv hDa
  have k3 := Real.mul_integral_inv_sub_mul one_pos hDv
  rw [one_div, Real.log_inv] at k3
  rw [quadraticPathValue_def, ← intervalIntegral.integral_add_adjacent_intervals (j1.trans j2) j3,
    ← intervalIntegral.integral_add_adjacent_intervals j1 j2, intervalIntegral.integral_congr h1,
    intervalIntegral.integral_congr h2, intervalIntegral.integral_congr h3, ← k2]
  have hm0 := hm.1.ne'
  generalize (∫ t in v..1, (1 - b * (1 - t))⁻¹) = I at k3 ⊢
  generalize (∫ t in a..v, (1 - b * (1 - v) - b * m * (v - t))⁻¹) = J
  generalize 1 - b * (1 - v) - b * m * (v - a) = Da
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have e2 : b * m * J / (2 * m) = b * J / 2 := by field_simp
  rw [e2]
  linear_combination (1 / 2) * k3

/-- **The value of a constant path** `c ∈ [0, 1]` with `b (1 - c) < 1`. This is the pattern term of
the replica-symmetric formula of Amit, Gutfreund and Sompolinsky at the overlap `c`, without the
terms of a retrieved pattern. -/
theorem quadraticPathValue_const {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hb : b * (1 - c) < 1) :
    quadraticPathValue b (fun _ => c) =
      b * c / (2 * (1 - b * (1 - c))) - Real.log (1 - b * (1 - c)) / 2 := by
  have hpos : 0 < 1 - b * (1 - c) := sub_pos.2 hb
  have e : 1 - 1 / 2 * c - (1 - 1 / 2) * c = 1 - c := by ring
  have h := quadraticPathValue_twoValues (m := 1 / 2) ⟨one_half_pos, one_half_lt_one⟩ hc.1 le_rfl
    hc.2 (by rwa [e]) hpos
  rw [e, div_self hpos.ne', Real.log_one, zero_div, add_zero] at h
  rw [← h]
  refine quadraticPathValue_congr_ae b ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  rw [stepPath_twoValues_weight _ _ _ hu.1.le, ite_self]

/-- **The derivative of the value at constant paths** `c ∈ [0, 1]` with `b (1 - c) < 1` is
`-L² c / 2`, where `L = b / (1 - b (1 - c))`. -/
theorem hasDerivWithinAt_quadraticPathValue_const {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hb : b * (1 - c) < 1) :
    HasDerivWithinAt (fun v => quadraticPathValue b fun _ => v)
      (-((b / (1 - b * (1 - c))) ^ 2 * c) / 2) (Icc 0 1) c := by
  have h : 0 < 1 - b * (1 - c) := sub_pos.2 hb
  have hd : HasDerivAt (fun v => 1 - b * (1 - v)) b c := by
    simpa using (((hasDerivAt_id c).const_sub 1).const_mul b).const_sub 1
  have h1 := (((hasDerivAt_id c).const_mul b).fun_div (hd.const_mul 2) (by positivity)).fun_sub
    ((hd.log h.ne').div_const 2)
  have h2 : ∀ᶠ v in 𝓝 c, 0 < 1 - b * (1 - v) := hd.continuousAt.eventually_const_lt h
  refine (h1.congr_deriv ?_).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (quadraticPathValue_const hc hb)
  · simp only [id]; field_simp; ring
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with v hv h3
    exact quadraticPathValue_const hv (sub_pos.1 h3)

/-- The explicit value is continuous for the convergence of monotone paths in mean, at every path
with a positive denominator. -/
theorem IsMonotonePath.tendsto_quadraticPathValue (hb : 0 ≤ b) (h : IsMonotonePath 1 q)
    (h0 : 0 < quadraticPathDenom b q 0) {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsMonotonePath 1 (p n))
    (hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |p n u - q u|) atTop (𝓝 0)) :
    Tendsto (fun n => quadraticPathValue b (p n)) atTop (𝓝 (quadraticPathValue b q)) := by
  have hD (t : ℝ) : Tendsto (fun n => quadraticPathDenom b (p n) t) atTop
      (𝓝 (quadraticPathDenom b q t)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hp n).abs_quadraticPathDenom_sub_le hb h t) (by simpa using hlim.const_mul b))
  have hc (n : ℕ) := (hp n).continuous_quadraticPathDenom hb
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (quadraticPathDenom b q 0 / 2)⁻¹)
    (.of_forall fun n => (hc n).measurable.inv.aestronglyMeasurable) ?_ intervalIntegrable_const
    (.of_forall fun t ht => ?_)).const_mul _
  · filter_upwards [(hD 0).eventually_const_lt (half_lt_self h0)] with n hn
    refine .of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    obtain ⟨h1, h2⟩ := (hp n).quadraticPathDenom_pos hb ((half_pos h0).trans hn) ht.1.le
    rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.2 h2.le)]
    exact inv_anti₀ (half_pos h0) (hn.le.trans h1)
  · rw [uIoc_of_le zero_le_one] at ht
    exact (hD t).inv₀ (h.quadraticPathDenom_pos hb h0 ht.1.le).2.ne'

/-- The explicit value is at least `log (1 + b / d) / 2`, where `d` is the denominator at `0`. So it
is large if `d` is small. -/
theorem IsMonotonePath.half_log_le_quadraticPathValue (hb : 0 < b) (h : IsMonotonePath 1 q)
    (h0 : 0 < quadraticPathDenom b q 0) :
    Real.log (1 + b / quadraticPathDenom b q 0) / 2 ≤ quadraticPathValue b q := by
  set d := quadraticPathDenom b q 0
  have e : ∫ t in (0 : ℝ)..1, (d + b * t)⁻¹ = b⁻¹ * Real.log (1 + b / d) := by
    have h1 := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1)
      (f := fun x : ℝ => x⁻¹) b d
    simp only [mul_zero, add_zero, mul_one] at h1
    rw [integral_inv_of_pos h0 (by positivity), add_div, div_self h0.ne'] at h1
    rw [← h1, inv_mul_cancel_left₀ hb.ne']
  have hc : ∫ t in (0 : ℝ)..1, (d + b * t)⁻¹ ≤ ∫ t in (0 : ℝ)..1, (quadraticPathDenom b q t)⁻¹ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (ContinuousOn.intervalIntegrable fun t ht => ?_)
      (ContinuousOn.intervalIntegrable fun t ht => ?_) fun t ht => ?_
    · rw [uIcc_of_le zero_le_one] at ht
      have := mul_nonneg hb.le ht.1
      exact (ContinuousAt.inv₀ (by fun_prop) (by positivity)).continuousWithinAt
    · rw [uIcc_of_le zero_le_one] at ht
      exact ((h.continuous_quadraticPathDenom hb.le).continuousAt.inv₀
        (h.quadraticPathDenom_pos hb.le h0 ht.1).2.ne').continuousWithinAt
    · refine inv_anti₀ (h.quadraticPathDenom_pos hb.le h0 ht.1).2 ?_
      have := (h.quadraticPathDenom_sub_mem_Icc hb.le ht.1).2
      rw [sub_zero] at this
      linarith
  have := mul_le_mul_of_nonneg_left (e ▸ hc) (half_pos hb).le
  rw [quadraticPathValue_def]
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- **Paths with a large value.** Let `q` be a monotone path with `quadraticPathDenom b q 0 ≤ 0`.
Then there are paths `p ≥ q` with a positive denominator and an arbitrarily large value. They are
the convex combinations of `q` and the constant path `1`. -/
theorem IsMonotonePath.exists_le_lt_quadraticPathValue (hb : 0 ≤ b) (h : IsMonotonePath 1 q)
    (h0 : quadraticPathDenom b q 0 ≤ 0) (A : ℝ) : ∃ p, IsMonotonePath 1 p ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ p u) ∧ 0 < quadraticPathDenom b p 0 ∧
        A < quadraticPathValue b p := by
  rw [h.quadraticPathDenom_zero, sub_nonpos] at h0
  set m := ∫ u in (0 : ℝ)..1, q u with hm
  have hm1 := h.integral_mem_Icc
  have hb1 : 1 ≤ b := h0.trans (mul_le_of_le_one_right hb (by linarith [hm1.1]))
  set d := Real.exp (-(2 * |A| + 2)) with hd
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg A])
  set s := (1 - d) / (b * (1 - m)) with hs
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hd1) (zero_le_one.trans h0)
  have hs1 : s ≤ 1 := (div_le_one (one_pos.trans_le h0)).2 (by linarith)
  have hp : IsMonotonePath 1 fun u => 1 - s * (1 - q u) := by
    refine ⟨fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · have := mul_le_mul_of_nonneg_left (h.monotoneOn hu hv huv) hs0
      linarith
    · have hq := h.mem_Icc u hu
      constructor <;> nlinarith [hq.1, hq.2]
  have hD : quadraticPathDenom b (fun u => 1 - s * (1 - q u)) 0 = d := by
    have h1 : ∫ u in (0 : ℝ)..1, (1 - s * (1 - q u)) = 1 - s * (1 - m) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((intervalIntegrable_const.sub h.intervalIntegrable).const_mul s),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const h.intervalIntegrable, ← hm]
      simp
    have h2 : s * (b * (1 - m)) = 1 - d := div_mul_cancel₀ _ (one_pos.trans_le h0).ne'
    rw [hp.quadraticPathDenom_zero, h1]
    linear_combination -h2
  have hW : A < quadraticPathValue b fun u => 1 - s * (1 - q u) := by
    refine lt_of_lt_of_le ?_ (hp.half_log_le_quadraticPathValue (one_pos.trans_le hb1) (hD ▸ hd0))
    rw [hD]
    have h1 : d⁻¹ ≤ 1 + b / d := by
      rw [div_eq_mul_inv]
      have := le_mul_of_one_le_left (inv_nonneg.2 hd0.le) hb1
      linarith
    have h2 := Real.log_le_log (inv_pos.2 hd0) h1
    rw [hd, Real.log_inv, Real.log_exp, ← hd] at h2
    linarith [le_abs_self A]
  refine ⟨_, hp, fun u hu => ?_, hD ▸ hd0, hW⟩
  nlinarith [(h.mem_Icc u hu).2]

/-! ### Functions that converge to the quadratic function -/

section Limit

variable [l.IsCountablyGenerated]

/-- **The recursion of a step path for a quadratic function.** Let `b ≥ 0`, and let the functions
`g n` converge pointwise to `y ↦ b y² / 2` with `0 ≤ g n y ≤ b y² / 2`.
If the denominator of the path is positive at `0`, then the values of the recursion for `g n` are at
most `quadraticPathValue` and converge to it. For `b ≥ 1` the exponential of the limit function is
not integrable for the standard Gaussian law, so this is not a case of the dominated convergence
theorem `tendsto_parisiRecursion_of_dominated`. -/
theorem IsStepPath.tendsto_stepPathRecursion_half_mul_sq (hb : 0 ≤ b)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n y, 0 ≤ g n y) (hgb : ∀ n y, g n y ≤ b / 2 * y ^ 2)
    (hgt : ∀ y, Tendsto (g · y) l (𝓝 (b / 2 * y ^ 2)))
    {k : ℕ} {ζ q : ℕ → ℝ} (h : IsStepPath k ζ q) (hk : q k ≤ 1)
    (h0 : 0 < quadraticPathDenom b (stepPath k ζ q) 0) :
    (∀ n, stepPathRecursion (g n) 1 k ζ q ≤ quadraticPathValue b (stepPath k ζ q)) ∧
      Tendsto (fun n => stepPathRecursion (g n) 1 k ζ q) l
        (𝓝 (quadraticPathValue b (stepPath k ζ q))) := by
  have hm := h.isMonotonePath hk
  set q' := Function.update q (k + 1) 1 with hq'
  have e (p : ℕ) (hp : p ≤ k) : q' p = q p := Function.update_of_ne (by omega) _ _
  have el : q' (k + 1) = 1 := Function.update_self _ _ _
  have hmono (p : ℕ) (hp : p < k + 1) : q' p ≤ q' (p + 1) := by
    rcases (Nat.lt_succ_iff.1 hp).eq_or_lt with rfl | hp'
    · rwa [el, e _ le_rfl]
    · rw [e p hp'.le, e (p + 1) hp']
      exact h.value_le_succ hp'
  have hnn (p : ℕ) (hp : p ≤ k + 1) : 0 ≤ q' p := by
    rcases hp.eq_or_lt with rfl | hp'
    · rw [el]; exact zero_le_one
    · rw [e p (by omega)]; exact h.value_nonneg (by omega)
  have key := tendsto_parisiRecursion_half_mul_sq (D := quadraticPathDenom b (stepPath k ζ q)) hb hg
    hg0 hgb hgt (k + 1) (ζ := ζ) (q := q') (fun p hp => (h.weight_mem_Icc p hp).1) hmono
    (by rw [el, hm.quadraticPathDenom_one]) (fun p hp t ht => h.quadraticPathDenom_eq hk (by omega)
      (by rwa [e p (by omega)] at ht))
    (fun p hp => (hm.quadraticPathDenom_pos hb h0 (hnn p hp)).2) 0
  have ec (n : ι) : stepPathRecursion (g n) 1 k ζ q =
      parisiRecursion (g n) (k + 1) ζ (fun p => √(q' (p + 1) - q' p)) 0 := by
    rw [stepPathRecursion_def]
    exact congrFun (parisiRecursion_congr _ (fun p _ => rfl) fun p hp => by rw [e p (by omega)]) 0
  simp only [ec, quadraticPathValue_def]
  rw [el, e 0 (by omega), h.value_zero] at key
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at key
  exact ⟨fun n => (key.1 n).2, key.2.2⟩

/-- **The recursion of a monotone path for a quadratic function.** Let `b ≥ 0`, and let the
functions `g n` converge pointwise to `y ↦ b y² / 2` with `0 ≤ g n y ≤ b y² / 2`.
Let each `g n` be bounded. If the denominator of the path is positive at `0`, then the values for
`g n` are at most `quadraticPathValue` and converge to it. -/
theorem IsMonotonePath.tendsto_monotonePathRecursion_half_mul_sq (hb : 0 ≤ b)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n y, 0 ≤ g n y) (hgb : ∀ n y, g n y ≤ b / 2 * y ^ 2)
    (hgC : ∀ n y, g n y ≤ C n) (hgt : ∀ y, Tendsto (g · y) l (𝓝 (b / 2 * y ^ 2)))
    (h : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0) :
    (∀ n, monotonePathRecursion (g n) 1 q ≤ quadraticPathValue b q) ∧
      Tendsto (fun n => monotonePathRecursion (g n) 1 q) l (𝓝 (quadraticPathValue b q)) := by
  have hgO (n : ι) : g n =O[⊤] fun x => 1 + |x| := isBigO_one_add_abs_of_forall_abs_le
    fun y => (abs_of_nonneg (hg0 n y)).trans_le (hgC n y)
  obtain ⟨ζ, -, p, -, hp, -, hlim⟩ := h.exists_seq_isStepPath
  have hpm (m : ℕ) := (hp m).1.isMonotonePath (hp m).2.1
  have hW := h.tendsto_quadraticPathValue hb h0 hpm hlim
  have hD : ∀ᶠ m in atTop, 0 < quadraticPathDenom b (stepPath (m + 1) (ζ m) (p m)) 0 := by
    have : Tendsto (fun m => quadraticPathDenom b (stepPath (m + 1) (ζ m) (p m)) 0) atTop
        (𝓝 (quadraticPathDenom b q 0)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun m => (hpm m).abs_quadraticPathDenom_sub_le hb h 0) (by simpa using hlim.const_mul b))
    exact this.eventually_const_lt h0
  have hle (n : ι) : monotonePathRecursion (g n) 1 q ≤ quadraticPathValue b q := by
    refine le_of_tendsto_of_tendsto (tendsto_stepPathRecursion_monotonePathRecursion (hg n) (hgO n)
      h (fun m => (hp m).1) (fun m => (hp m).2.1) hlim) hW ?_
    filter_upwards [hD] with m hm
    exact ((hp m).1.tendsto_stepPathRecursion_half_mul_sq hb hg hg0 hgb hgt
      (hp m).2.1 hm).1 n
  refine ⟨hle, tendsto_order.2 ⟨fun a ha => ?_,
    fun a ha => .of_forall fun n => (hle n).trans_lt ha⟩⟩
  obtain ⟨m, hm, hma⟩ := (hD.and (hW.eventually_const_lt ha)).exists
  filter_upwards [((hp m).1.tendsto_stepPathRecursion_half_mul_sq hb hg hg0 hgb hgt
    (hp m).2.1 hm).2.eventually_const_lt hma] with n hn
  have hi := integrable_mul_and_integrable_exp_of_isBigO (hg n) (hgO n) √1
  exact hn.trans_le (stepPathRecursion_le_monotonePathRecursion (hg n) hi.1 hi.2
    (fun u hu => (h.mem_Icc u hu).1) (hp m).1 (hp m).2.1 (hp m).2.2)

/-- **The recursion diverges at paths without a positive denominator.** Let `b ≥ 0`, and let the
functions `g n` converge pointwise to `y ↦ b y² / 2` with `0 ≤ g n y ≤ b y² / 2`.
Let each `g n` be bounded. If the denominator of the path is at most `0` at `0`, then the values for
`g n` tend to infinity. -/
theorem IsMonotonePath.tendsto_monotonePathRecursion_half_mul_sq_atTop (hb : 0 ≤ b)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n y, 0 ≤ g n y) (hgb : ∀ n y, g n y ≤ b / 2 * y ^ 2)
    (hgC : ∀ n y, g n y ≤ C n) (hgt : ∀ y, Tendsto (g · y) l (𝓝 (b / 2 * y ^ 2)))
    (h : IsMonotonePath 1 q) (h0 : quadraticPathDenom b q 0 ≤ 0) :
    Tendsto (fun n => monotonePathRecursion (g n) 1 q) l atTop := by
  have hgO (n : ι) : g n =O[⊤] fun x => 1 + |x| := isBigO_one_add_abs_of_forall_abs_le
    fun y => (abs_of_nonneg (hg0 n y)).trans_le (hgC n y)
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨p, hp, hqp, hp0, hA⟩ := h.exists_le_lt_quadraticPathValue hb h0 A
  filter_upwards [(hp.tendsto_monotonePathRecursion_half_mul_sq hb hg hg0 hgb hgC hgt
    hp0).2.eventually_const_lt hA] with n hn
  have hi := integrable_mul_and_integrable_exp_of_isBigO (hg n) (hgO n) √1
  refine hn.le.trans (monotonePathRecursion_le_of_forall_integral_le (hg n) hi.1 hi.2 h hp
    fun t ht => ?_)
  refine intervalIntegral.integral_mono_on_of_le_Ioo ht.2
    (h.intervalIntegrable.mono_set ?_) (hp.intervalIntegrable.mono_set ?_) fun u hu => ?_
  · rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1
  · rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1
  · exact hqp u ⟨ht.1.trans_lt hu.1, hu.2⟩

end Limit

/-- **The recursion for a quadratic function with an integrable exponential.** Let `0 ≤ b < 1`. The
value of the recursion for `y ↦ b y² / 2` at a monotone path `q` is `quadraticPathValue b q`. The
condition `b < 1` says that `exp (b G² / 2)` is integrable for a standard Gaussian variable `G`. -/
theorem IsMonotonePath.monotonePathRecursion_half_mul_sq (hb : 0 ≤ b) (hb1 : b < 1)
    (h : IsMonotonePath 1 q) :
    monotonePathRecursion (fun y => b / 2 * y ^ 2) 1 q = quadraticPathValue b q := by
  have hm : Measurable fun y : ℝ => b / 2 * y ^ 2 := by fun_prop
  have hi := integrable_and_integrable_exp_half_mul_sq hb1
  have hi' : Integrable (fun y => b / 2 * (√1 * y) ^ 2) (gaussianReal 0 1) := by simpa using hi.1
  have he' : Integrable (fun y => Real.exp (b / 2 * (√1 * y) ^ 2)) (gaussianReal 0 1) := by
    simpa using hi.2
  have hD {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) : 0 < quadraticPathDenom b p 0 := by
    rw [hp.quadraticPathDenom_zero]
    nlinarith [mul_nonneg hb hp.integral_mem_Icc.1]
  obtain ⟨ζ, -, p, -, hp, -, hlim⟩ := h.exists_seq_isStepPath
  have hpm (n : ℕ) := (hp n).1.isMonotonePath (hp n).2.1
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_integral_abs_sub hpm h hlim
  have key (n : ℕ) : monotonePathRecursion (fun y => b / 2 * y ^ 2) 1
      (stepPath (n + 1) (ζ n) (p n)) = quadraticPathValue b (stepPath (n + 1) (ζ n) (p n)) := by
    rw [monotonePathRecursion_stepPath_of_integrable hm hi' he' (hp n).1 (hp n).2.1]
    exact tendsto_nhds_unique tendsto_const_nhds
      ((hp n).1.tendsto_stepPathRecursion_half_mul_sq (l := (atTop : Filter ℕ))
        (g := fun _ y => b / 2 * y ^ 2) hb (fun _ => hm) (fun _ y => by positivity)
          (fun _ _ => le_rfl) (fun _ => tendsto_const_nhds) (hp n).2.1 (hD (hpm n))).2
  exact tendsto_nhds_unique_of_eventuallyEq
    (isPathContinuous_monotonePathRecursion_of_integrable hm hi' he' (fun n => hpm (φ n)) h hae)
    ((h.tendsto_quadraticPathValue hb (hD h) hpm hlim).comp hφ.tendsto_atTop)
    (.of_forall fun k => key (φ k))

end SpinGlasses
