/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExpContinuity

/-!
# The variance of a function of small Gaussian noise under a tilted law

Let `y` have the standard Gaussian law tilted by `exp (t U(x + δ y))`, with a Lipschitz function
`U`. The variance of `g(x + δ y)` is `δ² Q`, where `Q` is a continuous function of `x`, of `δ` and
of a parameter of `U` and `g`. At `δ = 0` the value of `Q` is `g'(x)²`.

## Main declarations

* `ProbabilityTheory.continuous_integral_tilted_gaussianReal_of_abs_le_exp`: joint continuity of the
  tilted means of functions with exponential growth in `y`.
* `ProbabilityTheory.abs_integral_tilted_gaussianReal_le`: a bound of these means that is uniform in
  the starting point.
* `ProbabilityTheory.exists_continuous_variance_tilted_gaussianReal_eq`: the variance quotient.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace ProbabilityTheory

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] {U g g' : P → ℝ → ℝ}
  {δ : P → ℝ} {K : ℝ≥0} {C D S w : ℝ}

/-- Numerators of the tilted means are continuous. -/
private theorem continuous_integral_mul_exp_gaussianReal_of_abs_le_exp {W : P × ℝ → ℝ → ℝ}
    (hU : Continuous fun z : P × ℝ => U z.1 z.2) (hL : ∀ p, LipschitzWith K (U p))
    (hW : Continuous W.uncurry) (hC : ∀ z y, |W z y| ≤ C * Real.exp (w * |y|)) (hδ : Continuous δ)
    (t : ℝ) : Continuous fun z : P × ℝ =>
      ∫ y, W z y * Real.exp (t * U z.1 (z.2 + δ z.1 * y)) ∂gaussianReal 0 1 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hF : Continuous fun a : (P × ℝ) × ℝ =>
      W a.1 a.2 * Real.exp (t * U a.1.1 (a.1.2 + δ a.1.1 * a.2)) :=
    hW.mul (Real.continuous_exp.comp (continuous_const.mul (hU.comp
      (by fun_prop : Continuous fun a : (P × ℝ) × ℝ => (a.1.1, a.1.2 + δ a.1.1 * a.2)))))
  have hB : ∀ᶠ p in 𝓝 z₀.1, |δ p| ≤ |δ z₀.1| + 1 :=
    (hδ.abs.continuousAt.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  set c := |U z₀.1 z₀.2| + 1 + K
  set v := (K : ℝ) * (|δ z₀.1| + 1)
  refine continuousAt_of_dominated
    (bound := fun y => C * Real.exp (|t| * c) * Real.exp ((w + |t| * v) * |y|))
    (.of_forall fun z => (hF.comp (by fun_prop : Continuous fun y : ℝ => (z, y))
      ).aestronglyMeasurable) ?_ ((integrable_exp_mul_abs_gaussianReal _).const_mul _)
    (ae_of_all _ fun y => (hF.comp (by fun_prop : Continuous fun z : P × ℝ => (z, y))
      ).continuousAt)
  filter_upwards [eventually_abs_comp_add_mul_le (x₀ := z₀.2) hU.continuousAt (.of_forall hL) hB]
    with z hz
  refine ae_of_all _ fun y => ?_
  have h1 : t * U z.1 (z.2 + δ z.1 * y) ≤ |t| * (c + v * |y|) :=
    calc _ ≤ |t| * |U z.1 (z.2 + δ z.1 * y)| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ _ := by gcongr; exact (hz y).trans_eq (by ring)
  calc ‖W z y * Real.exp (t * U z.1 (z.2 + δ z.1 * y))‖
      = |W z y| * Real.exp (t * U z.1 (z.2 + δ z.1 * y)) := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ C * Real.exp (w * |y|) * Real.exp (|t| * (c + v * |y|)) :=
        mul_le_mul (hC z y) (Real.exp_le_exp.2 h1) (Real.exp_pos _).le
          ((abs_nonneg _).trans (hC z y))
    _ = _ := by rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]; ring_nf

/-- **Joint continuity of the tilted means of functions of exponential growth.** The function
`W z` may depend on the parameter and on the starting point. -/
theorem continuous_integral_tilted_gaussianReal_of_abs_le_exp {W : P × ℝ → ℝ → ℝ}
    (hU : Continuous fun z : P × ℝ => U z.1 z.2) (hL : ∀ p, LipschitzWith K (U p))
    (hW : Continuous W.uncurry) (hC : ∀ z y, |W z y| ≤ C * Real.exp (w * |y|)) (hδ : Continuous δ)
    (t : ℝ) : Continuous fun z : P × ℝ =>
      ∫ y, W z y ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y) := by
  have h := continuous_integral_mul_exp_gaussianReal_of_abs_le_exp (W := fun _ _ => 1) (C := 1)
    (w := 0) hU hL continuous_const (by simp) hδ t
  simp only [one_mul] at h
  simp only [integral_tilted_eq_div]
  exact (continuous_integral_mul_exp_gaussianReal_of_abs_le_exp hU hL hW hC hδ t).div h fun z =>
    (integral_exp_pos ((hL z.1).integrable_exp_mul_gaussianReal t z.2 (δ z.1))).ne'

/-- The weight of the tilted law differs from its value at the starting point by an exponential
function of `|y|`. -/
private theorem abs_mul_comp_add_mul_sub_le {u : ℝ → ℝ} (hu : LipschitzWith K u) {s : ℝ}
    (hs : |s| ≤ S) (t x y : ℝ) : |t * u (x + s * y) - t * u x| ≤ |t| * K * S * |y| := by
  have h := hu.dist_le_mul (x + s * y) x
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul] at h
  calc _ = |t| * |u (x + s * y) - u x| := by rw [← mul_sub, abs_mul]
    _ ≤ |t| * (K * (S * |y|)) := by gcongr; exact h.trans (by gcongr)
    _ = _ := by ring

/-- **A bound of the tilted means of functions of exponential growth** that is uniform in the
starting point `x` and in the standard deviation `s` with `|s| ≤ S`. -/
theorem abs_integral_tilted_gaussianReal_le {u W : ℝ → ℝ} (hu : LipschitzWith K u)
    (hW : Measurable W) (hC : ∀ y, |W y| ≤ C * Real.exp (w * |y|)) {s : ℝ} (hs : |s| ≤ S)
    (t x : ℝ) : |∫ y, W y ∂(gaussianReal 0 1).tilted fun y => t * u (x + s * y)| ≤
      C * (∫ y, Real.exp ((w + |t| * K * S) * |y|) ∂gaussianReal 0 1) /
        ∫ y, Real.exp (-(|t| * K * S * |y|)) ∂gaussianReal 0 1 := by
  have hum := hu.continuous.measurable
  have hle : ∀ y, ‖W y‖ * Real.exp (|t| * K * S * |y|) ≤
      C * Real.exp ((w + |t| * K * S) * |y|) := fun y => by
    rw [Real.norm_eq_abs, add_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC y) (Real.exp_pos _).le
  have hi := (integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (w + |t| * K * S)).const_mul C
  have hgb : Integrable (fun y => ‖W y‖ * Real.exp (|t| * K * S * |y|)) (gaussianReal 0 1) :=
    hi.mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle y)
  have h := norm_integral_exp_smul_div_le_of_abs_sub_le (μ := gaussianReal 0 1) (g := W)
    hW.aestronglyMeasurable (u := fun y => t * u (x + s * y)) (by fun_prop) (t * u x)
    (ae_of_all _ fun y => abs_mul_comp_add_mul_sub_le hu hs t x y)
    (integrable_exp_mul_abs_gaussianReal _) hgb
  have hpos : 0 < ∫ y, Real.exp (t * u (x + s * y)) ∂gaussianReal 0 1 :=
    integral_exp_pos (hu.integrable_exp_mul_gaussianReal t x s)
  rw [integral_tilted_eq_div, abs_div, abs_of_pos hpos]
  simp only [smul_eq_mul, mul_comm (Real.exp _), Real.norm_eq_abs] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (integral_nonneg fun _ => (Real.exp_pos _).le))
  rw [← integral_const_mul]
  exact integral_mono hgb hi hle

/-- Functions of exponential growth are integrable for the tilted laws. -/
theorem integrable_tilted_gaussianReal_of_abs_le_exp {u W : ℝ → ℝ} (hu : LipschitzWith K u)
    (hW : Measurable W) (hC : ∀ y, |W y| ≤ C * Real.exp (w * |y|)) (t x s : ℝ) :
    Integrable W ((gaussianReal 0 1).tilted fun y => t * u (x + s * y)) := by
  have hum := hu.continuous.measurable
  rw [integrable_tilted_iff (hu.integrable_exp_mul_gaussianReal t x s)]
  refine ((integrable_exp_mul_abs_gaussianReal (|t| * K * |s| + w)).const_mul
    (Real.exp (t * u x) * C)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  have h := le_of_abs_le (abs_mul_comp_add_mul_sub_le hu le_rfl t x y (s := s))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  calc _ ≤ Real.exp (t * u x + |t| * K * |s| * |y|) * (C * Real.exp (w * |y|)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hC y) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [add_mul, Real.exp_add, Real.exp_add]; ring

omit [FirstCountableTopology P] in
/-- The difference quotient `W` with `g(x + δ y) = g(x) + δ W(y)` is jointly continuous and it has
linear growth in `y`. -/
private theorem exists_continuous_difference_quotient
    (hg : ∀ p x, HasDerivAt (g p) (g' p x) x) (hg' : Continuous fun z : P × ℝ => g' z.1 z.2)
    (hD : ∀ p x, |g' p x| ≤ D) (hδ : Continuous δ) :
    ∃ W : P × ℝ → ℝ → ℝ, Continuous W.uncurry ∧ (∀ z y, |W z y| ≤ D * |y|) ∧
      (∀ z y, g z.1 (z.2 + δ z.1 * y) = g z.1 z.2 + δ z.1 * W z y) ∧
      ∀ z, δ z.1 = 0 → ∀ y, W z y = g' z.1 z.2 * y := by
  refine ⟨fun z y => y * ∫ τ in (0 : ℝ)..1, g' z.1 (z.2 + τ * (δ z.1 * y)), ?_, fun z y => ?_,
    fun z y => ?_, fun z hz y => ?_⟩
  · refine continuous_snd.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f :=
        fun (a : (P × ℝ) × ℝ) τ => g' a.1.1 (a.1.2 + τ * (δ a.1.1 * a.2))) ?_ 0 1)
    exact hg'.comp (by fun_prop : Continuous fun b : ((P × ℝ) × ℝ) × ℝ =>
      (b.1.1.1, b.1.1.2 + b.2 * (δ b.1.1.1 * b.1.2)))
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := D)
      (f := fun τ => g' z.1 (z.2 + τ * (δ z.1 * y))) fun τ _ => hD _ _
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg y)
  · have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (f := g z.1) (f' := g' z.1)
      (z₀ := z.2) (z₁ := δ z.1 * y) (by
        simp only [smul_eq_mul]
        exact (hg'.comp (by fun_prop :
          Continuous fun τ : ℝ => (z.1, z.2 + τ * (δ z.1 * y)))).continuousOn) fun τ _ => hg _ _
    simp only [smul_eq_mul] at h
    rw [← mul_assoc, h, add_sub_cancel]
  · simp [hz, mul_comm]

/-- The variance of an affine function of an observable. -/
private theorem integral_sq_sub_sq_integral_add_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {W : ℝ → ℝ} (h1 : Integrable W ν) (h2 : Integrable (fun y => W y ^ 2) ν) (a s : ℝ) :
    ∫ y, (a + s * W y) ^ 2 ∂ν - (∫ y, (a + s * W y) ∂ν) ^ 2 =
      s ^ 2 * (∫ y, W y ^ 2 ∂ν - (∫ y, W y ∂ν) ^ 2) := by
  have e : ∀ y, (a + s * W y) ^ 2 = a ^ 2 + (2 * a * s * W y + s ^ 2 * W y ^ 2) := fun y => by ring
  simp only [e]
  have h3 : Integrable (fun y => 2 * a * s * W y + s ^ 2 * W y ^ 2) ν :=
    (h1.const_mul _).add (h2.const_mul _)
  rw [integral_add (integrable_const _) h3, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- **The variance of a function of small Gaussian noise.** Let `U p` be Lipschitz and let `g p`
have a bounded derivative, both jointly continuous in the parameter, and let `δ` be continuous and
bounded. Then the variance of `g(x + δ y)` for the law of `y` tilted by `exp (t U(x + δ y))` is
`δ² Q`, with a bounded continuous function `Q` of the parameter and of `x`. Where `δ = 0`, the value
of `Q` is `g'(x)²`. -/
theorem exists_continuous_variance_tilted_gaussianReal_eq
    (hU : Continuous fun z : P × ℝ => U z.1 z.2) (hL : ∀ p, LipschitzWith K (U p))
    (hg : ∀ p x, HasDerivAt (g p) (g' p x) x) (hg' : Continuous fun z : P × ℝ => g' z.1 z.2)
    (hD : ∀ p x, |g' p x| ≤ D) (hδ : Continuous δ) (hS : ∀ p, |δ p| ≤ S) (t : ℝ) :
    ∃ (Q : P × ℝ → ℝ) (C : ℝ), Continuous Q ∧ (∀ z, |Q z| ≤ C) ∧
      (∀ z, (∫ y, g z.1 (z.2 + δ z.1 * y) ^ 2
          ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y)) -
        (∫ y, g z.1 (z.2 + δ z.1 * y)
          ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y)) ^ 2 =
            δ z.1 ^ 2 * Q z) ∧ ∀ z, δ z.1 = 0 → Q z = g' z.1 z.2 ^ 2 := by
  obtain ⟨W, hWc, hWb, hgW, hW0⟩ := exists_continuous_difference_quotient hg hg' hD hδ
  have hWm : ∀ z, Measurable (W z) := fun z =>
    (hWc.comp (by fun_prop : Continuous fun y : ℝ => (z, y))).measurable
  have h1 : ∀ z y, |W z y| ≤ D * Real.exp (1 * |y|) := fun z y => by
    rw [one_mul]
    exact (hWb z y).trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |y|])
      ((abs_nonneg _).trans (hD z.1 0)))
  have h2 : ∀ z y, |W z y ^ 2| ≤ D ^ 2 * Real.exp (2 * |y|) := fun z y => by
    rw [abs_pow, two_mul, Real.exp_add, ← sq, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [one_mul] using h1 z y) 2
  have hc2 : Continuous (Function.uncurry fun z y => W z y ^ 2) := hWc.pow 2
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ z, |∫ y, W z y
      ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y)| ≤ C₁ :=
    ⟨_, fun z => abs_integral_tilted_gaussianReal_le (hL z.1) (hWm z) (h1 z) (hS z.1) t z.2⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, ∀ z, |∫ y, W z y ^ 2
      ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y)| ≤ C₂ :=
    ⟨_, fun z => abs_integral_tilted_gaussianReal_le (hL z.1) ((hWm z).pow_const 2) (h2 z)
      (hS z.1) t z.2⟩
  refine ⟨fun z => (∫ y, W z y ^ 2
      ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y)) -
        (∫ y, W z y ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y)) ^ 2,
    C₂ + C₁ ^ 2,
    (continuous_integral_tilted_gaussianReal_of_abs_le_exp hU hL hc2 h2 hδ t).sub
      ((continuous_integral_tilted_gaussianReal_of_abs_le_exp hU hL hWc h1 hδ t).pow 2),
    fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · refine (abs_sub _ _).trans (add_le_add (hC₂ z) ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC₁ z) 2
  · have := isProbabilityMeasure_tilted
      ((hL z.1).integrable_exp_mul_gaussianReal (m := 0) (v := 1) t z.2 (δ z.1))
    simp only [hgW]
    exact integral_sq_sub_sq_integral_add_mul
      (integrable_tilted_gaussianReal_of_abs_le_exp (hL z.1) (hWm z) (h1 z) t z.2 (δ z.1))
      (integrable_tilted_gaussianReal_of_abs_le_exp (hL z.1) ((hWm z).pow_const 2) (h2 z) t z.2
        (δ z.1)) _ _
  · have h0 : ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    simp only [hz, hW0 z hz, zero_mul, add_zero, tilted_const, mul_pow, integral_const_mul,
      integral_sq_gaussianReal_zero_one]
    rw [integral_const_mul, h0]
    ring

end ProbabilityTheory
