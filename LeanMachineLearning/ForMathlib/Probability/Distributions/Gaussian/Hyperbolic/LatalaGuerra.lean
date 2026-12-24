/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Latała–Guerra lemma (Talagrand, Appendix A.14, Proposition A.14.1)

Let `φ` be a bounded increasing odd function with `φ'' < 0` on `(0, ∞)`.  Then for every `h` the
function `Ψ(x) = 𝔼 φ(s √x z + h)² / x` is strictly decreasing on `(0, ∞)` and tends to `0` at
infinity (`s = 1` in the book; `s = 0` needs `h ≠ 0`).

Regularity at zero is not automatic from the book's hypotheses (the odd extension of
`√y / (1 + √y)` is bounded, increasing and concave on `(0, ∞)` but has no derivative at `0`), so
we assume `φ` is globally `C¹`.  Two of the book's hypotheses are weakened or dropped:
* instead of `φ'' < 0` on `(0, ∞)` we only assume that `φ'` is strictly decreasing on `[0, ∞)`
  (`strictAntiOn_deriv_Ici` derives this from the book's hypothesis); the sign of
  `y φ'(y) - φ(y)` then comes from the mean value theorem instead of from `ψ' = y φ''`;
* "increasing" is not assumed in the Gaussian part: a bounded function that is concave on
  `[0, ∞)` is nondecreasing there (`monotone_of_abs_le`).
The proof follows the book: `x² Ψ'(x) = 𝔼 φ(Y)(Y φ'(Y) - φ(Y)) - h 𝔼 φ(Y) φ'(Y)` with
`Y = √x z + h`; the first term is negative because `y φ'(y) - φ(y)` has the sign opposite to `y`,
and the second is nonpositive by the symmetrization `integral_odd_comp_affine_nonneg`.
Differentiation under the integral uses `0 ≤ φ' ≤ φ'(0)`, derived from concavity; the
differentiation lemma itself holds for any finite measure with a first moment, and the vanishing
at infinity for any finite measure.

## Main declarations

* `LatalaGuerra.integral_odd_comp_affine_nonneg`: the Gaussian symmetrization with `sinh`.
* `LatalaGuerra.monotone_of_abs_le`: bounded, odd and strictly concave on `[0, ∞)` implies
  increasing.
* `LatalaGuerra.mul_mul_deriv_sub_self_neg`: `φ(y) (y φ'(y) - φ(y)) < 0` for `y ≠ 0`.
* `LatalaGuerra.integral_mul_deriv_mul_id_lt`: the key inequality
  `w 𝔼[φ(Y) φ'(Y) z] < 𝔼 φ(Y)²` for `Y = w z + h`, `w ≠ 0`.
* `LatalaGuerra.strictAntiOn_integral_sq_comp_sqrt_div`: strict decrease of `Ψ`.
* `LatalaGuerra.tendsto_integral_sq_comp_sqrt_div_atTop`: `Ψ(x) → 0`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Appendix A.14.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace LatalaGuerra

/-- `c · sinh (c x)` has the sign of `x`. -/
theorem mul_sinh_mul_nonneg {c x : ℝ} (hx : 0 ≤ x) : 0 ≤ c * Real.sinh (c * x) := by
  rcases le_total 0 c with hc | hc
  · exact mul_nonneg hc (Real.sinh_nonneg_iff.2 (mul_nonneg hc hx))
  · exact mul_nonneg_of_nonpos_of_nonpos hc
      (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonpos_of_nonneg hc hx))

/-- For an odd bounded measurable `G`, only the odd part of the density `exp (a u - a² / 2)` of the
shifted Gaussian contributes: `𝔼 G(z + a) = 𝔼 G(z) sinh (a z) exp (-a² / 2)`. -/
private theorem integral_odd_comp_add_eq_integral_mul_sinh {G : ℝ → ℝ} (hGm : Measurable G) {B : ℝ}
    (hB : ∀ y, |G y| ≤ B) (hodd : ∀ y, G (-y) = -G y) (a : ℝ) :
    ∫ z, G (z + a) ∂(gaussianReal 0 1) =
      ∫ u, G u * Real.sinh (a * u) * Real.exp (-(a ^ 2 / 2)) ∂(gaussianReal 0 1) := by
  have hexp (b u : ℝ) :
      Real.exp (b * u - b ^ 2 / 2) = Real.exp (b * u) * Real.exp (-(b ^ 2 / 2)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hint (b : ℝ) : Integrable (fun u => G u * Real.exp (b * u - b ^ 2 / 2))
      (gaussianReal 0 1) := by
    simp only [hexp]
    exact ((integrable_exp_mul_gaussianReal b).mul_const _).bdd_mul hGm.aestronglyMeasurable
      (ae_of_all _ fun u => by simpa using hB u)
  rw [integral_gaussianReal_add_const_eq G a]
  set H : ℝ → ℝ := fun u => G u * Real.exp (a * u - a ^ 2 / 2) with hH
  have hneg : ∫ u, H (-u) ∂(gaussianReal 0 1) = ∫ u, H u ∂(gaussianReal 0 1) := by
    have := (Homeomorph.neg ℝ).measurableEmbedding.integral_map (μ := gaussianReal 0 1) H
    rw [show (Homeomorph.neg ℝ : ℝ → ℝ) = fun x => -x from rfl, gaussianReal_map_neg,
      neg_zero] at this
    exact this.symm
  have hHi' : Integrable (fun u => H (-u)) (gaussianReal 0 1) := by
    refine (hint (-a)).neg.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [hH, hodd, Pi.neg_apply]
    ring_nf
  have h2 : ∫ u, H u ∂(gaussianReal 0 1) = ∫ u, (H u + H (-u)) / 2 ∂(gaussianReal 0 1) := by
    rw [integral_div, integral_add (hint a) hHi', hneg]; ring
  rw [h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [hH, hodd, Real.sinh_eq, hexp, mul_neg]
  ring

/-- **The symmetrization of Proposition A.14.1:** for a bounded measurable odd `g` with
`g ≥ 0` on `[0, ∞)`, `w ≠ 0` and every `h`, `h 𝔼 g(w z + h) ≥ 0`. -/
theorem integral_odd_comp_affine_nonneg {g : ℝ → ℝ} (hgm : Measurable g) {B : ℝ}
    (hB : ∀ y, |g y| ≤ B) (hodd : ∀ y, g (-y) = -g y) (hpos : ∀ y, 0 ≤ y → 0 ≤ g y)
    {w : ℝ} (hw : w ≠ 0) (h : ℝ) :
    0 ≤ h * ∫ z, g (w * z + h) ∂(gaussianReal 0 1) := by
  set a : ℝ := h / w with ha
  set G : ℝ → ℝ := fun u => g (w * u) with hG
  have e1 : ∀ z, g (w * z + h) = G (z + a) := fun z => by
    simp only [hG, ha]; congr 1; field_simp
  simp only [e1]
  rw [integral_odd_comp_add_eq_integral_mul_sinh (G := G)
    (hgm.comp (measurable_const_mul w)) (fun y => hB _)
    (fun y => by simp only [hG, mul_neg, hodd]) a, ← integral_const_mul]
  refine integral_nonneg fun u => ?_
  have hau : a * u = h / w ^ 2 * (w * u) := by simp only [ha]; field_simp
  have hmain : 0 ≤ G u * (h / w ^ 2 * Real.sinh (h / w ^ 2 * (w * u))) := by
    rcases le_total 0 (w * u) with hx | hx
    · exact mul_nonneg (hpos _ hx) (mul_sinh_mul_nonneg hx)
    · have h1 : G u ≤ 0 := by
        have := hpos (-(w * u)) (by linarith)
        simp only [hG]; rw [hodd] at this; linarith
      have h2 : h / w ^ 2 * Real.sinh (h / w ^ 2 * (w * u)) ≤ 0 := by
        have := mul_sinh_mul_nonneg (c := h / w ^ 2) (x := -(w * u)) (by linarith)
        rw [mul_neg, Real.sinh_neg] at this
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  rw [hau]
  calc 0 ≤ w ^ 2 * Real.exp (-(a ^ 2 / 2)) *
        (G u * (h / w ^ 2 * Real.sinh (h / w ^ 2 * (w * u)))) :=
        mul_nonneg (by positivity) hmain
    _ = h * (G u * Real.sinh (h / w ^ 2 * (w * u)) * Real.exp (-(a ^ 2 / 2))) := by
        field_simp

section Deterministic

variable {φ : ℝ → ℝ}

/-- The derivative of an odd function is even. -/
theorem deriv_neg_eq_of_odd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hodd : ∀ y, f (-y) = -f y) (y : ℝ) : deriv f (-y) = deriv f y := by
  have h : deriv f y = deriv (fun x => -f (-x)) y := by
    congr 1; funext x; rw [hodd, neg_neg]
  rw [h]
  change deriv f (-y) = deriv (-(fun x => f (-x))) y
  rw [deriv.neg, deriv_comp_neg, neg_neg]

/-- **From the book's hypothesis to the one used here:** if `φ'` has a derivative `φ₂ y < 0` at
every `y > 0`, then `φ'` is strictly decreasing on `[0, ∞)`.  The rest of the file only assumes
the conclusion (strict concavity of `φ` on `[0, ∞)`), which needs no second derivative. -/
theorem strictAntiOn_deriv_Ici {φ₂ : ℝ → ℝ} (hc1 : ContDiff ℝ 1 φ)
    (hφ₂ : ∀ y, 0 < y → HasDerivAt (deriv φ) (φ₂ y) y) (hneg : ∀ y, 0 < y → φ₂ y < 0) :
    StrictAntiOn (deriv φ) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (hc1.continuous_deriv le_rfl).continuousOn
    fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hφ₂ y hy).deriv]
  exact hneg y hy

/-- **A bounded concave function is nondecreasing:** if `φ` is `C¹` and bounded, and `φ'` is
strictly decreasing on `[0, ∞)`, then `φ' ≥ 0` on `[0, ∞)`.  (If `φ'(y) < 0`, the mean value
theorem gives `φ(t) ≤ φ(y) + φ'(y) (t - y) → -∞`.) -/
theorem deriv_nonneg_of_abs_le (hc1 : ContDiff ℝ 1 φ) (hconc : StrictAntiOn (deriv φ) (Ici 0))
    {B : ℝ} (hB : ∀ y, |φ y| ≤ B) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ deriv φ y := by
  by_contra! hd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hL : 0 < (2 * B + 1) / -deriv φ y := div_pos (by linarith) (by linarith)
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ (lt_add_of_pos_right y hL)
    hc1.continuous.continuousOn fun x _ => (hc1.differentiable one_ne_zero x).differentiableWithinAt
  have hlt : deriv φ c < deriv φ y :=
    hconc (show y ∈ Ici (0 : ℝ) from hy) (show c ∈ Ici (0 : ℝ) from hy.trans hc.1.le) hc.1
  rw [add_sub_cancel_left, eq_div_iff hL.ne'] at hcd
  have hmul : deriv φ c * ((2 * B + 1) / -deriv φ y) ≤
      deriv φ y * ((2 * B + 1) / -deriv φ y) := mul_le_mul_of_nonneg_right hlt.le hL.le
  have hdy : deriv φ y * ((2 * B + 1) / -deriv φ y) = -(2 * B + 1) := by
    field_simp [hd.ne]
  linarith [abs_le.1 (hB y), abs_le.1 (hB (y + (2 * B + 1) / -deriv φ y))]

/-- **Bounded, odd and strictly concave on `[0, ∞)` implies increasing.**  This is why the book's
hypothesis "increasing" is not needed in the Gaussian part of this file. -/
theorem monotone_of_abs_le (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y)
    (hconc : StrictAntiOn (deriv φ) (Ici 0)) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) : Monotone φ :=
  monotone_of_deriv_nonneg (hc1.differentiable one_ne_zero) fun y => by
    rcases le_total 0 y with hy | hy
    · exact deriv_nonneg_of_abs_le hc1 hconc hB hy
    · rw [← deriv_neg_eq_of_odd hodd y]
      exact deriv_nonneg_of_abs_le hc1 hconc hB (neg_nonneg.2 hy)

/-- `φ' > 0` on `[0, ∞)` for an increasing `φ` whose derivative is strictly decreasing on
`[0, ∞)`. -/
theorem deriv_pos_of_nonneg (hc1 : ContDiff ℝ 1 φ) (hm : Monotone φ)
    (hconc : StrictAntiOn (deriv φ) (Ici 0)) {y : ℝ} (hy : 0 ≤ y) : 0 < deriv φ y := by
  have h1 := hconc (show y ∈ Ici (0 : ℝ) from hy)
    (show y + 1 ∈ Ici (0 : ℝ) from by simp only [mem_Ici]; linarith) (by linarith)
  have h2 : 0 ≤ deriv φ (y + 1) :=
    ((hc1.differentiable one_ne_zero) (y + 1)).hasDerivAt.nonneg_of_monotone hm
  linarith

/-- For an increasing odd `φ` whose derivative is strictly decreasing on `[0, ∞)`,
`0 ≤ φ' ≤ φ'(0)` everywhere. -/
theorem deriv_mem_Icc (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y) (hm : Monotone φ)
    (hconc : StrictAntiOn (deriv φ) (Ici 0)) (y : ℝ) : deriv φ y ∈ Icc 0 (deriv φ 0) := by
  refine ⟨((hc1.differentiable one_ne_zero) y).hasDerivAt.nonneg_of_monotone hm, ?_⟩
  rcases le_total 0 y with hy | hy
  · exact hconc.antitoneOn self_mem_Ici (show y ∈ Ici (0 : ℝ) from hy) hy
  · rw [← deriv_neg_eq_of_odd hodd y]
    exact hconc.antitoneOn self_mem_Ici
      (show -y ∈ Ici (0 : ℝ) from by simp only [mem_Ici]; linarith) (by linarith)

/-- `φ > 0` on `(0, ∞)` for an increasing odd `φ` whose derivative is strictly decreasing on
`[0, ∞)`. -/
theorem apply_pos_of_pos (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y) (hm : Monotone φ)
    (hconc : StrictAntiOn (deriv φ) (Ici 0)) {y : ℝ} (hy : 0 < y) : 0 < φ y := by
  have h := strictMonoOn_of_deriv_pos (convex_Ici 0) hc1.continuous.continuousOn
    (f := φ) fun x hx => by
      rw [interior_Ici] at hx
      exact deriv_pos_of_nonneg hc1 hm hconc (le_of_lt hx)
  have := h self_mem_Ici (show y ∈ Ici (0 : ℝ) from hy.le) hy
  rwa [Function.Odd.map_zero hodd] at this

/-- `φ ≠ 0` away from zero. -/
theorem apply_ne_zero (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y) (hm : Monotone φ)
    (hconc : StrictAntiOn (deriv φ) (Ici 0)) {y : ℝ} (hy : y ≠ 0) : φ y ≠ 0 := by
  rcases lt_or_gt_of_ne hy with h | h
  · have := apply_pos_of_pos hc1 hodd hm hconc (neg_pos.2 h)
    rw [hodd] at this
    linarith
  · exact (apply_pos_of_pos hc1 hodd hm hconc h).ne'

/-- `y φ'(y) - φ(y) < 0` for `y > 0` when `φ(0) = 0` and `φ'` is strictly decreasing on
`[0, ∞)`: by the mean value theorem `φ(y) = y φ'(c)` with `0 < c < y`, and `φ'(c) > φ'(y)`.
(The book differentiates `ψ(y) = y φ'(y) - φ(y)`, which needs `φ''`.) -/
theorem mul_deriv_sub_self_neg (hc1 : ContDiff ℝ 1 φ) (h0 : φ 0 = 0)
    (hconc : StrictAntiOn (deriv φ) (Ici 0)) {y : ℝ} (hy : 0 < y) :
    y * deriv φ y - φ y < 0 := by
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ hy hc1.continuous.continuousOn
    fun x _ => (hc1.differentiable one_ne_zero x).differentiableWithinAt
  rw [h0, sub_zero, sub_zero, eq_div_iff hy.ne'] at hcd
  have hlt : deriv φ y < deriv φ c :=
    hconc (show c ∈ Ici (0 : ℝ) from hc.1.le) (show y ∈ Ici (0 : ℝ) from hy.le) hc.2
  rw [← hcd]
  calc y * deriv φ y - deriv φ c * y = y * (deriv φ y - deriv φ c) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hy (sub_neg.2 hlt)

/-- **The sign computation of Proposition A.14.1:** `φ(y) (y φ'(y) - φ(y)) < 0` for `y ≠ 0`. -/
theorem mul_mul_deriv_sub_self_neg (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y)
    (hm : Monotone φ) (hconc : StrictAntiOn (deriv φ) (Ici 0)) {y : ℝ} (hy : y ≠ 0) :
    φ y * (y * deriv φ y - φ y) < 0 := by
  have h0 : φ 0 = 0 := Function.Odd.map_zero hodd
  rcases lt_or_gt_of_ne hy with h | h
  · have h1 := apply_pos_of_pos hc1 hodd hm hconc (neg_pos.2 h)
    have h2 := mul_deriv_sub_self_neg hc1 h0 hconc (neg_pos.2 h)
    rw [hodd] at h1
    rw [hodd, deriv_neg_eq_of_odd hodd] at h2
    nlinarith only [h1, h2]
  · exact mul_neg_of_pos_of_neg (apply_pos_of_pos hc1 hodd hm hconc h)
      (mul_deriv_sub_self_neg hc1 h0 hconc h)

end Deterministic

section Gaussian

variable {φ : ℝ → ℝ} {B : ℝ}

/-- `φ φ'` is continuous, bounded by `B φ'(0)`, odd and nonnegative on `[0, ∞)`: the hypotheses of
the symmetrization `integral_odd_comp_affine_nonneg`. -/
theorem mul_integral_mul_deriv_comp_affine_nonneg (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y)
    (hB : ∀ y, |φ y| ≤ B) (hconc : StrictAntiOn (deriv φ) (Ici 0)) {w : ℝ} (hw : w ≠ 0) (h : ℝ) :
    0 ≤ h * ∫ z, φ (w * z + h) * deriv φ (w * z + h) ∂(gaussianReal 0 1) := by
  have hm := monotone_of_abs_le hc1 hodd hconc hB
  refine integral_odd_comp_affine_nonneg (g := fun y => φ y * deriv φ y)
    (hc1.continuous.mul (hc1.continuous_deriv le_rfl)).measurable (B := B * deriv φ 0)
    (fun y => ?_) (fun y => ?_) (fun y hy => ?_) hw h
  · have h1 := deriv_mem_Icc hc1 hodd hm hconc y
    rw [abs_mul, abs_of_nonneg h1.1]
    exact mul_le_mul (hB y) h1.2 h1.1 ((abs_nonneg _).trans (hB y))
  · simp only [hodd, deriv_neg_eq_of_odd hodd]; ring
  · have h0 : 0 ≤ φ y := by
      have := hm hy
      rwa [Function.Odd.map_zero hodd] at this
    exact mul_nonneg h0 (deriv_mem_Icc hc1 hodd hm hconc y).1

/-- The mean of `φ(Y) (Y φ'(Y) - φ(Y))` for `Y = w z + h` exists and is negative. -/
private theorem integral_mul_mul_deriv_sub_self_comp_affine_neg (hc1 : ContDiff ℝ 1 φ)
    (hodd : ∀ y, φ (-y) = -φ y) (hB : ∀ y, |φ y| ≤ B) (hconc : StrictAntiOn (deriv φ) (Ici 0))
    {w : ℝ} (hw : w ≠ 0) (h : ℝ) :
    Integrable (fun z => φ (w * z + h) * ((w * z + h) * deriv φ (w * z + h) - φ (w * z + h)))
        (gaussianReal 0 1) ∧
      ∫ z, φ (w * z + h) * ((w * z + h) * deriv φ (w * z + h) - φ (w * z + h))
        ∂(gaussianReal 0 1) < 0 := by
  have hm := monotone_of_abs_le hc1 hodd hconc hB
  set D : ℝ := deriv φ 0
  set f₁ : ℝ → ℝ := fun y => φ y * (y * deriv φ y - φ y) with hf₁
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (deriv_mem_Icc hc1 hodd hm hconc 0).1
  have hφc : Continuous φ := hc1.continuous
  have hf₁c : Continuous fun z : ℝ => f₁ (w * z + h) := by simp only [hf₁]; fun_prop
  have hf₁b : ∀ y, |f₁ y| ≤ B * (D * |y| + B) := fun y => by
    have h1 := deriv_mem_Icc hc1 hodd hm hconc y
    simp only [hf₁]
    rw [abs_mul]
    refine mul_le_mul (hB y) ((abs_sub _ _).trans ?_) (abs_nonneg _) hB0
    rw [abs_mul, abs_of_nonneg h1.1, mul_comm |y|]
    exact add_le_add (mul_le_mul_of_nonneg_right h1.2 (abs_nonneg _)) (hB y)
  have hIf : Integrable (fun z : ℝ => f₁ (w * z + h)) (gaussianReal 0 1) := by
    refine ((integrable_abs_id_gaussianReal.const_mul (B * D * |w|)).add
      (integrable_const (B * (D * |h| + B)))).mono' hf₁c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (hf₁b _).trans ?_)
    have : |w * z + h| ≤ |w| * |z| + |h| := by
      rw [← abs_mul]; exact abs_add_le _ _
    simp only [Pi.add_apply]
    nlinarith only [this, mul_nonneg hB0 hD0]
  refine ⟨hIf, ?_⟩
  have hpos : 0 < ∫ z : ℝ, -f₁ (w * z + h) ∂(gaussianReal 0 1) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := if h = 0 then 1 else 0)
      hf₁c.neg hIf.neg (fun z => ?_) ?_
    · by_cases hz : w * z + h = 0
      · simp only [hf₁, hz, Pi.zero_apply]
        nlinarith only [mul_self_nonneg (φ 0)]
      · exact neg_nonneg.2 (mul_mul_deriv_sub_self_neg hc1 hodd hm hconc hz).le
    · have hx : w * (if h = 0 then (1 : ℝ) else 0) + h ≠ 0 := by
        split_ifs with hh
        · simpa [hh] using hw
        · simpa using hh
      exact neg_ne_zero.2 (mul_mul_deriv_sub_self_neg hc1 hodd hm hconc hx).ne
  rw [integral_neg] at hpos
  linarith

/-- **The key inequality of Proposition A.14.1:** for `w ≠ 0` and `Y = w z + h`,
`w 𝔼[φ(Y) φ'(Y) z] < 𝔼 φ(Y)²`.  (This is `x² Ψ'(x) < 0` for `Ψ(x) = 𝔼 φ(√x z + h)²/x`.)
Monotonicity of `φ` is not assumed: it follows from boundedness (`monotone_of_abs_le`). -/
theorem integral_mul_deriv_mul_id_lt (hc1 : ContDiff ℝ 1 φ) (hodd : ∀ y, φ (-y) = -φ y)
    (hB : ∀ y, |φ y| ≤ B) (hconc : StrictAntiOn (deriv φ) (Ici 0)) {w : ℝ} (hw : w ≠ 0) (h : ℝ) :
    w * ∫ z, φ (w * z + h) * deriv φ (w * z + h) * z ∂(gaussianReal 0 1) <
      ∫ z, φ (w * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  have hm := monotone_of_abs_le hc1 hodd hconc hB
  have hφc : Continuous φ := hc1.continuous
  have hYc : Continuous fun z : ℝ => w * z + h := by fun_prop
  set g : ℝ → ℝ := fun y => φ y * deriv φ y with hg
  have hgm : AEStronglyMeasurable (fun z => g (w * z + h)) (gaussianReal 0 1) :=
    ((hφc.mul (hc1.continuous_deriv le_rfl)).comp hYc).aestronglyMeasurable
  have hgb : ∀ z, ‖g (w * z + h)‖ ≤ B * deriv φ 0 := fun z => by
    have h1 := deriv_mem_Icc hc1 hodd hm hconc (w * z + h)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1]
    exact mul_le_mul (hB _) h1.2 h1.1 ((abs_nonneg _).trans (hB 0))
  have hIg : Integrable (fun z : ℝ => g (w * z + h)) (gaussianReal 0 1) :=
    .of_bound hgm _ (.of_forall hgb)
  have hIa : Integrable (fun z : ℝ => g (w * z + h) * z) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).bdd_mul hgm (.of_forall hgb)
  have hIsq : Integrable (fun z : ℝ => φ (w * z + h) ^ 2) (gaussianReal 0 1) :=
    .of_bound ((hφc.comp hYc).pow 2).aestronglyMeasurable (B ^ 2) (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2)
  obtain ⟨hIf, hneg⟩ :=
    integral_mul_mul_deriv_sub_self_comp_affine_neg hc1 hodd hB hconc hw h
  have hsym : 0 ≤ h * ∫ z, g (w * z + h) ∂(gaussianReal 0 1) :=
    mul_integral_mul_deriv_comp_affine_nonneg hc1 hodd hB hconc hw h
  have hmain : w * ∫ z : ℝ, g (w * z + h) * z ∂(gaussianReal 0 1) -
      ∫ z : ℝ, φ (w * z + h) ^ 2 ∂(gaussianReal 0 1) =
      ∫ z, φ (w * z + h) * ((w * z + h) * deriv φ (w * z + h) - φ (w * z + h))
          ∂(gaussianReal 0 1) - h * ∫ z : ℝ, g (w * z + h) ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul, ← integral_sub (hIa.const_mul w) hIsq, ← integral_const_mul,
      ← integral_sub hIf (hIg.const_mul h)]
    exact integral_congr_ae (.of_forall fun z => by simp only [hg]; ring)
  change w * ∫ z : ℝ, g (w * z + h) * z ∂(gaussianReal 0 1) < _
  linarith

/-- **Parameter derivative of the mean of `φ²`** (differentiation under the integral, dominated by
`2 B D |z|`): for a `C¹` function with `|φ| ≤ B`, `|φ'| ≤ D`, and any finite measure `μ` on `ℝ`
with `∫ |z| dμ < ∞`, `(d/dw) ∫ φ(w z + h)² dμ = ∫ 2 φ(Y) φ'(Y) z dμ` with `Y = w z + h`.  No
oddness or concavity is used; the Gaussian is the case `μ = gaussianReal 0 1`. -/
theorem hasDerivAt_integral_sq_comp_affine {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hc1 : ContDiff ℝ 1 φ) (hB : ∀ y, |φ y| ≤ B) {D : ℝ} (hD : ∀ y, |deriv φ y| ≤ D)
    (hz : Integrable (fun z : ℝ => |z|) μ) (h w : ℝ) :
    HasDerivAt (fun v => ∫ z, φ (v * z + h) ^ 2 ∂μ)
      (∫ z, 2 * (φ (w * z + h) * deriv φ (w * z + h)) * z ∂μ) w := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hφc : Continuous φ := hc1.continuous
  have hf : ∀ y, HasDerivAt (fun y => φ y ^ 2) (2 * (φ y * deriv φ y)) y := fun y => by
    refine (((hc1.differentiable one_ne_zero) y).hasDerivAt.pow 2).congr_deriv ?_
    push_cast
    ring
  refine hasDerivAt_integral_comp_mul_add (C₁ := 2 * (B * D)) hf (fun y => ?_) hz h w
    ((integrable_const (B ^ 2)).mono'
      (by fun_prop : Continuous fun z : ℝ => φ (w * z + h) ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := mul_le_mul (hB y) (hD y) (abs_nonneg _) hB0
  nlinarith only [this]

/-- For `F(x) = 𝔼 φ(s √x z + h)²` one has `x F'(x) < F(x)` at every `x > 0`: this is the sign of the
derivative of `F(x) / x`.  The integral on the left is `F'(x)` as computed by the chain rule. -/
private theorem mul_deriv_integral_sq_comp_sqrt_lt (hc1 : ContDiff ℝ 1 φ)
    (hodd : ∀ y, φ (-y) = -φ y) (hB : ∀ y, |φ y| ≤ B) (hconc : StrictAntiOn (deriv φ) (Ici 0))
    {s h x : ℝ} (hsh : s ≠ 0 ∨ h ≠ 0) (hx : 0 < x) :
    x * ((∫ z, 2 * (φ (s * Real.sqrt x * z + h) * deriv φ (s * Real.sqrt x * z + h)) * z
        ∂(gaussianReal 0 1)) * (s * (1 / (2 * Real.sqrt x)))) <
      ∫ z, φ (s * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  have hm := monotone_of_abs_le hc1 hodd hconc hB
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have e : ∫ z, 2 * (φ (s * Real.sqrt x * z + h) * deriv φ (s * Real.sqrt x * z + h)) * z
      ∂(gaussianReal 0 1) =
      2 * ∫ z, φ (s * Real.sqrt x * z + h) * deriv φ (s * Real.sqrt x * z + h) * z
        ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e]
  by_cases hs : s = 0
  · subst hs
    have hh : h ≠ 0 := hsh.resolve_left (by simp)
    have hpos : 0 < ∫ z, φ (0 * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1) := by
      simp only [zero_mul, zero_add, integral_const, smul_eq_mul]
      simpa using pow_pos (abs_pos.2 (apply_ne_zero hc1 hodd hm hconc hh)) 2
    simpa using hpos
  · have hw : s * Real.sqrt x ≠ 0 := mul_ne_zero hs hsx.ne'
    have hlt := integral_mul_deriv_mul_id_lt hc1 hodd hB hconc hw h
    generalize (∫ z, φ (s * Real.sqrt x * z + h) * deriv φ (s * Real.sqrt x * z + h) * z
      ∂(gaussianReal 0 1)) = J at hlt ⊢
    have e2 : x * (2 * J * (s * (1 / (2 * Real.sqrt x)))) = s * Real.sqrt x * J := by
      have hne : Real.sqrt x ≠ 0 := hsx.ne'
      calc x * (2 * J * (s * (1 / (2 * Real.sqrt x))))
          = (Real.sqrt x * Real.sqrt x) * (2 * J * (s * (1 / (2 * Real.sqrt x)))) := by
            rw [hxx]
        _ = s * Real.sqrt x * J := by field_simp
    rw [e2]
    exact hlt

/-- **Proposition A.14.1 (Latała–Guerra lemma).** Let `φ` be globally `C¹`, bounded and odd, with
`φ'` strictly decreasing on `[0, ∞)` (implied by the book's `φ'' < 0` on `(0, ∞)`, see
`strictAntiOn_deriv_Ici`).  If `s ≠ 0` or `h ≠ 0`, then `x ↦ 𝔼 φ(s √x z + h)² / x` is strictly
decreasing on `(0, ∞)`.  The book's hypothesis "increasing" is not needed: it follows from the
others (`monotone_of_abs_le`). -/
theorem strictAntiOn_integral_sq_comp_sqrt_div (hc1 : ContDiff ℝ 1 φ)
    (hodd : ∀ y, φ (-y) = -φ y) (hB : ∀ y, |φ y| ≤ B) (hconc : StrictAntiOn (deriv φ) (Ici 0))
    (s h : ℝ) (hsh : s ≠ 0 ∨ h ≠ 0) :
    StrictAntiOn (fun x : ℝ => (∫ z, φ (s * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1)) / x)
      (Ioi 0) := by
  have hm := monotone_of_abs_le hc1 hodd hconc hB
  have hD : ∀ y, |deriv φ y| ≤ deriv φ 0 := fun y => by
    have h1 := deriv_mem_Icc hc1 hodd hm hconc y
    rw [abs_of_nonneg h1.1]
    exact h1.2
  have hkey := fun x hx => mul_deriv_integral_sq_comp_sqrt_lt hc1 hodd hB hconc hsh (x := x) hx
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ =>
      (∫ z, φ (s * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1)) / y)
      ((((∫ z, 2 * (φ (s * Real.sqrt y * z + h) * deriv φ (s * Real.sqrt y * z + h)) * z
        ∂(gaussianReal 0 1)) * (s * (1 / (2 * Real.sqrt y)))) * y -
        (∫ z, φ (s * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1)) * 1) / y ^ 2) y := by
    intro y hy
    have h2 : HasDerivAt (fun y : ℝ => s * Real.sqrt y) (s * (1 / (2 * Real.sqrt y))) y :=
      (Real.hasDerivAt_sqrt (ne_of_gt hy)).const_mul s
    have h3 := (hasDerivAt_integral_sq_comp_affine (μ := gaussianReal 0 1) hc1 hB hD
      integrable_abs_id_gaussianReal h (s * Real.sqrt y)).comp y h2
    exact h3.div (hasDerivAt_id y) (ne_of_gt hy)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ioi] at hy
  rw [(hd y hy).deriv]
  have hy2 : 0 < y ^ 2 := by have : (0 : ℝ) < y := hy; positivity
  apply div_neg_of_neg_of_pos _ hy2
  nlinarith only [hkey y hy]

/-- **Proposition A.14.1, vanishing at infinity**, for any finite measure and any random variable:
if `|φ| ≤ B`, then `∫ φ(s √x Z + h)² dμ / x → 0` as `x → ∞`.  Only boundedness is used; the book's
case is `μ = gaussianReal 0 1`, `Z = id`. -/
theorem tendsto_integral_sq_comp_sqrt_div_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Z : Ω → ℝ) (hB : ∀ y, |φ y| ≤ B) (s h : ℝ) :
    Tendsto (fun x : ℝ => (∫ ω, φ (s * Real.sqrt x * Z ω + h) ^ 2 ∂μ) / x) atTop (nhds 0) := by
  have hup : Tendsto (fun x : ℝ => B ^ 2 * μ.real univ / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (integral_nonneg fun z => sq_nonneg _) hx.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine div_le_div_of_nonneg_right ?_ hx.le
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω => φ (s * Real.sqrt x * Z ω + h) ^ 2) (C := B ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2)
    exact (le_abs_self _).trans this

end Gaussian

end LatalaGuerra
