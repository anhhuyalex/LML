/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ExpSqVariance
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral

/-!
# Exponential moments of a log-Lipschitz density with respect to a Gaussian

Let `Y` be a probability density with respect to `𝒩(0, v)` with `Y y ≤ Y x exp (L |y - x|)`
(Talagrand, (6.175)). The pointwise bound `Y x ≤ Y 0 exp (L |x|)` and `Y 0 ≤ exp (L c)` give only
`∫ exp (a |x|) Y x ≤ exp (O (L²))`, which is useless against a Poisson `L`. Splitting at
`|x| = 4 v (1 + L)` gives the sharper linear-exponential bound
`∫ exp (a |x|) Y x ≤ K exp (K L)` (`exists_integral_exp_mul_abs_mul_le`): this is the content of
Talagrand's Lemma 6.7.3 (there through Markov's inequality) before averaging over the disorder.

## Main declarations

* `ProbabilityTheory.le_exp_of_integral_eq_one_of_le_mul_exp`: `Y 0 ≤ exp (2 L exp (v / 2))`.
* `ProbabilityTheory.integrable_and_integral_exp_mul_abs_mul_le`: the explicit bound.
* `ProbabilityTheory.exists_integral_exp_mul_abs_mul_le`: the bound `K exp (K L)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

variable {v : ℝ≥0}

/-- The first absolute moment of `𝒩(0, v)` is at most `2 exp (v / 2)`. -/
theorem integrable_abs_and_integral_abs_gaussianReal_le :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) ∧
      ∫ x, |x| ∂(gaussianReal 0 v) ≤ 2 * Real.exp (v / 2) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1)
  have e1 : ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 v) = Real.exp (v / 2) := by
    simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
  have e2 : ∫ x, Real.exp ((-1) * x) ∂(gaussianReal 0 v) = Real.exp (v / 2) := by
    simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (-1)
  have hb : ∀ x : ℝ, |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := fun x => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      have := Real.add_one_le_exp x
      have := Real.exp_pos (-x)
      simp only [neg_mul, one_mul]
      linarith
    · rw [abs_of_nonpos h]
      have := Real.add_one_le_exp (-x)
      have := Real.exp_pos x
      simp only [neg_mul, one_mul]
      linarith
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
    (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg x)]; exact hb x)
  refine ⟨hi, ?_⟩
  calc ∫ x, |x| ∂(gaussianReal 0 v)
      ≤ ∫ x, (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 v) :=
        integral_mono hi (h1.add h2) hb
    _ = 2 * Real.exp (v / 2) := by
        rw [integral_add h1 h2, e1, e2]
        ring


section Density

variable {X : Type*} [MeasurableSpace X] {γ : Measure X} {Y : X → ℝ}
  {w : X → X → ℝ}

/-- A function with `Y y ≤ Y x * w x y` for a nonnegative weight `w` and integral one against a
measure is nonnegative: a negative value at one point would make `Y` negative
everywhere, hence of negative integral. -/
theorem nonneg_of_integral_eq_one_of_le_mul (hw : ∀ x y, 0 ≤ w x y)
    (hY1 : ∫ x, Y x ∂γ = 1) (hlip : ∀ x y, Y y ≤ Y x * w x y) (x : X) : 0 ≤ Y x := by
  by_contra hx
  have hneg : ∀ y, Y y ≤ 0 := fun y =>
    (hlip x y).trans (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hx).le (hw x y))
  have := integral_nonpos hneg (μ := γ)
  linarith

end Density

section LogLipschitzDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {γ : Measure X}
  [IsProbabilityMeasure γ] {Y : X → ℝ} {L : ℝ}

/-- **A log-Lipschitz probability density is bounded at every point by the mean distance.** Let
`Y` be a density of integral one for a probability measure `γ` on a pseudometric space with
`Y y ≤ Y x exp (L dist y x)` and `L ≥ 0`. If `dist · x₀` is `γ`-integrable, then
`Y x₀ ≤ exp (L ∫ dist x x₀ ∂γ)`: the density cannot be tiny where `γ` puts its mass (Jensen's
inequality for `exp`). No measurability or sign hypothesis on `Y` is needed. -/
theorem le_exp_mul_integral_dist_of_integral_eq_one_of_le_mul_exp (hL : 0 ≤ L) (x₀ : X)
    (hdist : Integrable (fun x => dist x x₀) γ) (hY1 : ∫ x, Y x ∂γ = 1)
    (hlip : ∀ x y, Y y ≤ Y x * Real.exp (L * dist y x)) :
    Y x₀ ≤ Real.exp (L * ∫ x, dist x x₀ ∂γ) := by
  have hY0 := nonneg_of_integral_eq_one_of_le_mul (fun _ _ => (Real.exp_pos _).le) hY1 hlip
  have hYi : Integrable Y γ := by
    by_contra h
    rw [integral_undef h] at hY1
    exact zero_ne_one hY1
  have hEi : Integrable (fun x => Real.exp (-(L * dist x x₀))) γ :=
    Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg).comp_aestronglyMeasurable hdist.aestronglyMeasurable) 1
      (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hL dist_nonneg)))
  have hJ : Real.exp (-(L * ∫ x, dist x x₀ ∂γ)) ≤ ∫ x, Real.exp (-(L * dist x x₀)) ∂γ := by
    have h := ConvexOn.map_integral_le (μ := γ) (f := fun x => -(L * dist x x₀))
      convexOn_exp Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => trivial)
      (hdist.const_mul L |>.neg) hEi
    simpa [integral_neg, integral_const_mul] using h
  have h1 : ∀ x, Real.exp (-(L * dist x x₀)) * Y x₀ ≤ Y x := fun x => by
    have h := hlip x x₀
    rw [dist_comm] at h
    calc Real.exp (-(L * dist x x₀)) * Y x₀
        ≤ Real.exp (-(L * dist x x₀)) * (Y x * Real.exp (L * dist x x₀)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Y x := by rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
  have h2 : (∫ x, Real.exp (-(L * dist x x₀)) ∂γ) * Y x₀ ≤ 1 := by
    rw [← integral_mul_const, ← hY1]
    exact integral_mono (hEi.mul_const _) hYi h1
  have h4 : Real.exp (-(L * ∫ x, dist x x₀ ∂γ)) * Y x₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hJ (hY0 x₀)).trans h2
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h4
  simpa using h4

/-- A probability density `Y` for `𝒩(0, v)` with `Y y ≤ Y x exp (L |y - x|)` is bounded at the
origin by `exp (2 L exp (v / 2))`: the density cannot be tiny where the Gaussian puts its mass. -/
theorem le_exp_of_integral_eq_one_of_le_mul_exp {Y : ℝ → ℝ} (hL : 0 ≤ L)
    (hY1 : ∫ x, Y x ∂gaussianReal 0 v = 1)
    (hlip : ∀ x y, Y y ≤ Y x * Real.exp (L * |y - x|)) :
    Y 0 ≤ Real.exp (L * (2 * Real.exp (v / 2))) := by
  obtain ⟨habs, hmom⟩ := integrable_abs_and_integral_abs_gaussianReal_le (v := v)
  have h := le_exp_mul_integral_dist_of_integral_eq_one_of_le_mul_exp (γ := gaussianReal 0 v)
    hL 0 (by simpa [Real.dist_eq] using habs) hY1
    (fun x y => by simpa [Real.dist_eq] using hlip x y)
  refine h.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hL))
  simpa [Real.dist_eq] using hmom

/-- The exponent bound behind `integrable_and_integral_exp_mul_abs_mul_le`: completing the
square in `L`. -/
private theorem exponent_le_of_nonneg {w a L c : ℝ} (hw : 0 < w) (hL : 0 ≤ L) :
    L * c - (4 * w * (1 + L)) ^ 2 / (4 * w) + (a + L) ^ 2 * w ≤
      c ^ 2 / (8 * w) + 2 * a ^ 2 * w := by
  have key : 2 * w * (L - c / (4 * w)) ^ 2 = 2 * w * L ^ 2 - L * c + c ^ 2 / (8 * w) := by
    field_simp
    ring
  have h1 : (4 * w * (1 + L)) ^ 2 / (4 * w) = 4 * w * (1 + L) ^ 2 := by
    field_simp
  have h2 : 0 ≤ 2 * w * (L - c / (4 * w)) ^ 2 := by positivity
  rw [h1]
  nlinarith [sq_nonneg (a - L), sq_nonneg L, mul_nonneg hw.le (sq_nonneg (a - L)),
    mul_nonneg hw.le (sq_nonneg L), mul_nonneg hw.le hL]

/-- **Exponential moment of a log-Lipschitz Gaussian density.** If `Y` is a probability density
with respect to `𝒩(0, v)` and `Y y ≤ Y x exp (L |y - x|)`, then `∫ exp (a |x|) Y x` is at most
`exp (4 v a (1 + L)) + 2 √2 exp (c² / (8 v) + 2 a² v)`, where `c = 2 exp (v / 2)`: the
dependence on the Lipschitz constant `L` is only exponential-linear, although the pointwise bound
`Y x ≤ Y 0 exp (L |x|)` alone gives `exp (L²)`. -/
theorem integrable_and_integral_exp_mul_abs_mul_le {Y : ℝ → ℝ} (hv : v ≠ 0) {a : ℝ}
    (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hY1 : ∫ x, Y x ∂gaussianReal 0 v = 1)
    (hlip : ∀ x y, Y y ≤ Y x * Real.exp (L * |y - x|)) :
    Integrable (fun x => Real.exp (a * |x|) * Y x) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (a * |x|) * Y x ∂gaussianReal 0 v ≤
        Real.exp (4 * v * a * (1 + L)) + 2 * Real.sqrt 2 *
          Real.exp ((2 * Real.exp (v / 2)) ^ 2 / (8 * v) + 2 * a ^ 2 * v) := by
  have hw : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hYi : Integrable Y (gaussianReal 0 v) := by
    by_contra h
    rw [integral_undef h] at hY1
    exact zero_ne_one hY1
  have hY0 := nonneg_of_integral_eq_one_of_le_mul (γ := gaussianReal 0 v)
    (fun _ _ => (Real.exp_pos _).le) hY1 fun x y => by simpa [Real.dist_eq] using hlip x y
  have hY00 := le_exp_of_integral_eq_one_of_le_mul_exp hL hY1 hlip
  set y : ℝ := 4 * v * (1 + L) with hy
  have hy0 : 0 ≤ y := by positivity
  set b : ℝ := a + L with hb
  set l : ℝ := 1 / (4 * v) with hl
  have hlv : l * v = 1 / 4 := by rw [hl]; field_simp
  have hG : ∀ c : ℝ, Integrable (fun x : ℝ => Real.exp (l * x ^ 2 + c * x)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (l * x ^ 2 + c * x) ∂gaussianReal 0 v = Real.sqrt 2 * Real.exp (c ^ 2 * v) := by
    intro c
    obtain ⟨h1, h2⟩ := integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero
      (v := v) (l := l) (by rw [hlv]; norm_num) c
    refine ⟨h1, ?_⟩
    rw [h2, hlv]
    have : Real.sqrt (1 - 2 * (1 / 4)) = (Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 2 * (1 / 4) = 2⁻¹ by norm_num, Real.sqrt_inv]
    rw [this, inv_inv]
    congr 2
    field_simp
    norm_num
    ring
  set Bf : ℝ → ℝ := fun x => Real.exp (a * y) * Y x + Y 0 * Real.exp (-y ^ 2 / (4 * v)) *
    (Real.exp (l * x ^ 2 + b * x) + Real.exp (l * x ^ 2 + (-b) * x)) with hBf
  have hBfi : Integrable Bf (gaussianReal 0 v) :=
    (hYi.const_mul _).add ((((hG b).1.add (hG (-b)).1).const_mul _))
  have hpt : ∀ x, Real.exp (a * |x|) * Y x ≤ Bf x := fun x => by
    have hnn : 0 ≤ Y 0 * Real.exp (-y ^ 2 / (4 * v)) *
        (Real.exp (l * x ^ 2 + b * x) + Real.exp (l * x ^ 2 + (-b) * x)) :=
      mul_nonneg (mul_nonneg (hY0 0) (Real.exp_pos _).le)
        (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    rcases le_or_gt |x| y with h | h
    · have : Real.exp (a * |x|) * Y x ≤ Real.exp (a * y) * Y x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ha)) (hY0 x)
      simp only [hBf]
      linarith
    · have h1 : Y x ≤ Y 0 * Real.exp (L * |x|) := by
        simpa using hlip 0 x
      have h2 : Real.exp (a * |x|) * Y x ≤ Y 0 * Real.exp (b * |x|) := by
        calc Real.exp (a * |x|) * Y x ≤ Real.exp (a * |x|) * (Y 0 * Real.exp (L * |x|)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Y 0 * Real.exp (b * |x|) := by
              rw [mul_left_comm, ← Real.exp_add, hb]; ring_nf
      have hb0 : 0 ≤ b := add_nonneg ha hL
      have h3 : Real.exp (b * |x|) ≤ Real.exp (b * x) + Real.exp ((-b) * x) := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          linarith [Real.exp_pos ((-b) * x)]
        · rw [abs_of_nonpos hx]
          have : b * -x = (-b) * x := by ring
          rw [this]
          linarith [Real.exp_pos (b * x)]
      have hx2 : y ^ 2 ≤ x ^ 2 := by
        have := pow_le_pow_left₀ hy0 h.le 2
        simpa [sq_abs] using this
      have hk : ∀ c : ℝ, Real.exp (c * x) ≤
          Real.exp (-y ^ 2 / (4 * v)) * Real.exp (l * x ^ 2 + c * x) := fun c => by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ l * x ^ 2 - y ^ 2 / (4 * v) := by
          rw [hl, one_div, ← div_eq_inv_mul]
          exact sub_nonneg.2 (div_le_div_of_nonneg_right hx2 (by positivity))
        have e : -y ^ 2 / (4 * v) = -(y ^ 2 / (4 * v)) := by ring
        rw [e]
        linarith
      have h4 : Y 0 * Real.exp (b * |x|) ≤ Y 0 * (Real.exp (-y ^ 2 / (4 * v)) *
          (Real.exp (l * x ^ 2 + b * x) + Real.exp (l * x ^ 2 + (-b) * x))) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (hY0 0)
        rw [mul_add]
        exact add_le_add (hk b) (hk (-b))
      have h5 : 0 ≤ Real.exp (a * y) * Y x := mul_nonneg (Real.exp_pos _).le (hY0 x)
      simp only [hBf]
      nlinarith [h2, h4]
  have hint : Integrable (fun x => Real.exp (a * |x|) * Y x) (gaussianReal 0 v) :=
    hBfi.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hYi.aestronglyMeasurable)
      (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hY0 x))]
      exact hpt x)
  refine ⟨hint, (integral_mono hint hBfi hpt).trans ?_⟩
  have hInt : ∫ x, Bf x ∂gaussianReal 0 v = Real.exp (a * y) +
      Y 0 * Real.exp (-y ^ 2 / (4 * v)) * (2 * Real.sqrt 2 * Real.exp (b ^ 2 * v)) := by
    have hI1 : Integrable (fun x => Real.exp (a * y) * Y x) (gaussianReal 0 v) :=
      hYi.const_mul _
    have hI2 : Integrable (fun x => Y 0 * Real.exp (-y ^ 2 / (4 * v)) *
        (Real.exp (l * x ^ 2 + b * x) + Real.exp (l * x ^ 2 + (-b) * x))) (gaussianReal 0 v) :=
      ((hG b).1.add (hG (-b)).1).const_mul _
    simp only [hBf]
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
      integral_add (hG b).1 (hG (-b)).1, (hG b).2, (hG (-b)).2, hY1]
    ring_nf
  rw [hInt]
  have hey : Real.exp (a * y) = Real.exp (4 * v * a * (1 + L)) := by
    congr 1; rw [hy]; ring
  rw [hey]
  refine add_le_add le_rfl ?_
  have hexp := exponent_le_of_nonneg (w := v) (a := a) (L := L) (c := 2 * Real.exp (v / 2)) hw hL
  calc Y 0 * Real.exp (-y ^ 2 / (4 * v)) * (2 * Real.sqrt 2 * Real.exp (b ^ 2 * v))
      ≤ Real.exp (L * (2 * Real.exp (v / 2))) * Real.exp (-y ^ 2 / (4 * v)) *
          (2 * Real.sqrt 2 * Real.exp (b ^ 2 * v)) := by
        gcongr
    _ = 2 * Real.sqrt 2 * Real.exp (L * (2 * Real.exp (v / 2)) - y ^ 2 / (4 * v) + b ^ 2 * v) := by
        have : -y ^ 2 / (4 * v) = -(y ^ 2 / (4 * v)) := by ring
        rw [this, Real.exp_neg, Real.exp_add, Real.exp_sub]
        ring
    _ ≤ _ := by
        gcongr

/-- **Exponential moment of a log-Lipschitz Gaussian density, linear-exponential form.** For
`𝒩(0, v)` and `a ≥ 0` there is a constant `K` such that every probability density `Y` with
`Y y ≤ Y x exp (L |y - x|)` has `∫ exp (a |x|) Y x ≤ K exp (K L)`. -/
theorem exists_integral_exp_mul_abs_mul_le (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Y : ℝ → ℝ} {L : ℝ}, 0 ≤ L →
      ∫ x, Y x ∂gaussianReal 0 v = 1 → (∀ x y, Y y ≤ Y x * Real.exp (L * |y - x|)) →
      Integrable (fun x => Real.exp (a * |x|) * Y x) (gaussianReal 0 v) ∧
        ∫ x, Real.exp (a * |x|) * Y x ∂gaussianReal 0 v ≤ K * Real.exp (K * L) := by
  set K₂ : ℝ := 2 * Real.sqrt 2 *
    Real.exp ((2 * Real.exp (v / 2)) ^ 2 / (8 * v) + 2 * a ^ 2 * v) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hw : (0 : ℝ) ≤ v := v.coe_nonneg
  have h4 : 0 ≤ 4 * (v : ℝ) * a := by positivity
  refine ⟨Real.exp (4 * v * a) + K₂ + 4 * v * a, by positivity,
    fun {Y L} hL hY1 hlip => ?_⟩
  obtain ⟨hi, hle⟩ := integrable_and_integral_exp_mul_abs_mul_le hv ha hL hY1 hlip
  refine ⟨hi, hle.trans ?_⟩
  have hK : 4 * (v : ℝ) * a ≤ Real.exp (4 * v * a) + K₂ + 4 * v * a := by
    linarith [Real.exp_pos (4 * (v : ℝ) * a)]
  have e1 : 1 ≤ Real.exp (4 * (v : ℝ) * a * L) := Real.one_le_exp (by positivity)
  have e2 : Real.exp (4 * (v : ℝ) * a * L) ≤
      Real.exp ((Real.exp (4 * v * a) + K₂ + 4 * v * a) * L) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (4 * v * a * (1 + L)) + K₂
      = Real.exp (4 * v * a) * Real.exp (4 * v * a * L) + K₂ := by
        rw [mul_add, mul_one, Real.exp_add]
    _ ≤ (Real.exp (4 * v * a) + K₂) * Real.exp (4 * v * a * L) := by nlinarith
    _ ≤ _ := by
        refine mul_le_mul (by linarith) e2 (by positivity) (by positivity)

end LogLipschitzDensity

end ProbabilityTheory
