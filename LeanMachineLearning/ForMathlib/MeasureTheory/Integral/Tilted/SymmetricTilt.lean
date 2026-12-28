/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAssociation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# Symmetric measures in a field

Let `ν` be a measure on `ℝ` that is invariant under `z ↦ -z`, and let `g` be an even function. The
tilted measure with the exponent `g z + x z` describes a symmetric variable in the field `x`. For the
means of even functions the exponent can be replaced by the even exponent `g z + log cosh (x z)`. An
odd function `φ z` has to be replaced by `φ z tanh (x z)`. This reduces statements about fields
`x ≥ 0` to monotonicity in `|z|`, and the association inequality for tilted measures applies.

## Main results

* `Real.cosh_mul_cosh_le_cosh_mul_cosh`: `cosh (t x) / cosh (s x)` increases with `|x|`.
* `MeasureTheory.integral_tilted_add_mul_of_even`, `MeasureTheory.integral_tilted_add_mul_of_odd`:
  the even exponent.
* `MeasureTheory.antitoneOn_integral_tilted_add_mul`: the mean of an even function that decreases
  on `[0, ∞)` is a decreasing function of the field `x ≥ 0`.
* `MeasureTheory.integral_tilted_add_mul_le`: the comparison of the means of two odd functions under
  two tilts.
-/

public section

open MeasureTheory Set

namespace Real

/-- For `0 ≤ s ≤ t` the quotient `cosh (t x) / cosh (s x)` increases with `|x|`. -/
theorem cosh_mul_cosh_le_cosh_mul_cosh {s t x y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hxy : |x| ≤ |y|) :
    cosh (t * x) * cosh (s * y) ≤ cosh (t * y) * cosh (s * x) := by
  have h (a b : ℝ) : 2 * (cosh a * cosh b) = cosh (a + b) + cosh (a - b) := by
    rw [cosh_add, cosh_sub]; ring
  wlog hx : 0 ≤ x generalizing x
  · simpa using this (x := -x) (by simpa using hxy) (by linarith)
  wlog hy : 0 ≤ y generalizing y
  · simpa using this (y := -y) (by simpa using hxy) (by linarith)
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at hxy
  have h1 := mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hxy)
  have h2 := mul_nonneg hs hx
  have h3 := mul_nonneg hs hy
  have h4 := mul_nonneg (sub_nonneg.2 hst) hx
  have h5 := mul_nonneg (sub_nonneg.2 hst) hy
  have h6 : cosh (t * x + s * y) ≤ cosh (t * y + s * x) :=
    cosh_le_cosh.2 (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  have h7 : cosh (t * x - s * y) ≤ cosh (t * y - s * x) := by
    have h8 := mul_nonneg hs (sub_nonneg.2 hxy)
    refine cosh_le_cosh.2 ?_
    rw [abs_of_nonneg (show 0 ≤ t * y - s * x by linarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith [h (t * x) (s * y), h (t * y) (s * x)]

end Real

namespace MeasureTheory

variable {ν : Measure ℝ} [ν.IsNegInvariant] {φ ψ g g₁ g₂ : ℝ → ℝ} {x y : ℝ}

/-- The integral for the exponent `g z + x z` with an even `g`, symmetrized. -/
private theorem two_mul_integral_mul_exp_add_mul (hg : ∀ z, g (-z) = g z)
    (hi : Integrable (fun z => φ z * Real.exp (g z + x * z)) ν) :
    2 * ∫ z, φ z * Real.exp (g z + x * z) ∂ν =
      ∫ z, (φ z * Real.exp (x * z) + φ (-z) * Real.exp (-(x * z))) * Real.exp (g z) ∂ν := by
  have hi' := hi.comp_neg
  have e : ∫ z, φ (-z) * Real.exp (g (-z) + x * -z) ∂ν = ∫ z, φ z * Real.exp (g z + x * z) ∂ν :=
    integral_neg_eq_self (fun z => φ z * Real.exp (g z + x * z)) ν
  rw [two_mul]
  nth_rewrite 2 [← e]
  rw [← integral_add hi hi']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hg, Real.exp_add, mul_neg]
  ring

/-- For a symmetric measure and even functions `φ` and `g`, the exponent `g z + x z` can be replaced
by the even exponent `g z + log cosh (x z)`. -/
theorem integral_mul_exp_add_mul_of_even (hφ : ∀ z, φ (-z) = φ z) (hg : ∀ z, g (-z) = g z)
    (hi : Integrable (fun z => φ z * Real.exp (g z + x * z)) ν) :
    ∫ z, φ z * Real.exp (g z + x * z) ∂ν =
      ∫ z, φ z * Real.exp (g z + Real.log (Real.cosh (x * z))) ∂ν := by
  have h := two_mul_integral_mul_exp_add_mul hg hi
  have e : ∫ z, (φ z * Real.exp (x * z) + φ (-z) * Real.exp (-(x * z))) * Real.exp (g z) ∂ν =
      2 * ∫ z, φ z * Real.exp (g z + Real.log (Real.cosh (x * z))) ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hφ, Real.exp_add, Real.exp_log (Real.cosh_pos _)]
    rw [Real.cosh_eq]
    ring
  linarith

/-- For a symmetric measure, an odd function `φ` and an even function `g`, the exponent `g z + x z`
can be replaced by `g z + log cosh (x z)` if `φ z` is replaced by `φ z tanh (x z)`. -/
theorem integral_mul_exp_add_mul_of_odd (hφ : ∀ z, φ (-z) = -φ z) (hg : ∀ z, g (-z) = g z)
    (hi : Integrable (fun z => φ z * Real.exp (g z + x * z)) ν) :
    ∫ z, φ z * Real.exp (g z + x * z) ∂ν =
      ∫ z, φ z * Real.tanh (x * z) * Real.exp (g z + Real.log (Real.cosh (x * z))) ∂ν := by
  have h := two_mul_integral_mul_exp_add_mul hg hi
  have e : ∫ z, (φ z * Real.exp (x * z) + φ (-z) * Real.exp (-(x * z))) * Real.exp (g z) ∂ν =
      2 * ∫ z, φ z * Real.tanh (x * z) *
        Real.exp (g z + Real.log (Real.cosh (x * z))) ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hc := (Real.cosh_pos (x * z)).ne'
    have hs : Real.tanh (x * z) * Real.cosh (x * z) = Real.sinh (x * z) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc]
    simp only [hφ, Real.exp_add, Real.exp_log (Real.cosh_pos _)]
    rw [show 2 * (φ z * Real.tanh (x * z) * (Real.exp (g z) * Real.cosh (x * z))) =
      2 * φ z * Real.exp (g z) * (Real.tanh (x * z) * Real.cosh (x * z)) by ring, hs, Real.sinh_eq]
    ring
  linarith

/-- For a symmetric measure and even functions `φ` and `g`, the mean of `φ` under the tilt by
`g z + x z` is its mean under the even tilt by `g z + log cosh (x z)`. -/
theorem integral_tilted_add_mul_of_even (hφ : ∀ z, φ (-z) = φ z) (hg : ∀ z, g (-z) = g z)
    (he : Integrable (fun z => Real.exp (g z + x * z)) ν)
    (hi : Integrable (fun z => φ z * Real.exp (g z + x * z)) ν) :
    ∫ z, φ z ∂ν.tilted (fun z => g z + x * z) =
      ∫ z, φ z ∂ν.tilted fun z => g z + Real.log (Real.cosh (x * z)) := by
  have h := integral_mul_exp_add_mul_of_even (φ := fun _ => 1) (fun _ => rfl) hg
    (by simpa only [one_mul] using he)
  simp only [one_mul] at h
  rw [integral_tilted_eq_div, integral_tilted_eq_div, h, integral_mul_exp_add_mul_of_even hφ hg hi]

/-- For a symmetric measure, an odd function `φ` and an even function `g`, the mean of `φ` under the
tilt by `g z + x z` is the mean of `φ z tanh (x z)` under the even tilt by `g z + log cosh (x z)`. -/
theorem integral_tilted_add_mul_of_odd (hφ : ∀ z, φ (-z) = -φ z) (hg : ∀ z, g (-z) = g z)
    (he : Integrable (fun z => Real.exp (g z + x * z)) ν)
    (hi : Integrable (fun z => φ z * Real.exp (g z + x * z)) ν) :
    ∫ z, φ z ∂ν.tilted (fun z => g z + x * z) =
      ∫ z, φ z * Real.tanh (x * z) ∂ν.tilted fun z => g z + Real.log (Real.cosh (x * z)) := by
  have h := integral_mul_exp_add_mul_of_even (φ := fun _ => 1) (fun _ => rfl) hg
    (by simpa only [one_mul] using he)
  simp only [one_mul] at h
  rw [integral_tilted_eq_div, integral_tilted_eq_div, h, integral_mul_exp_add_mul_of_odd hφ hg hi]

/-- Integrability for the exponent `g z + log cosh (x z)`. -/
theorem integrable_mul_exp_add_log_cosh (hg : ∀ z, g (-z) = g z)
    (hi : Integrable (fun z => φ z * Real.exp (g z + x * z)) ν)
    (hi' : Integrable (fun z => φ (-z) * Real.exp (g z + x * z)) ν) :
    Integrable (fun z => φ z * Real.exp (g z + Real.log (Real.cosh (x * z)))) ν := by
  refine ((hi.add hi'.comp_neg).div_const 2).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, neg_neg, hg, Real.exp_add, Real.exp_log (Real.cosh_pos _), mul_neg]
  rw [Real.cosh_eq]
  ring

/-- **The mean of an even function decreases with the field.** Let `ν` be a symmetric measure, let
`g` be even, and let `φ` be even and decreasing on `[0, ∞)`. Then the mean of `φ` under the tilt by
`g z + x z` is a decreasing function of `x ≥ 0`. -/
theorem antitoneOn_integral_tilted_add_mul (hφ : ∀ z, φ (-z) = φ z) (hg : ∀ z, g (-z) = g z)
    (hanti : AntitoneOn φ (Ici 0)) (he : ∀ x, Integrable (fun z => Real.exp (g z + x * z)) ν)
    (hi : ∀ x, Integrable (fun z => φ z * Real.exp (g z + x * z)) ν) :
    AntitoneOn (fun x => ∫ z, φ z ∂ν.tilted fun z => g z + x * z) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [integral_tilted_add_mul_of_even hφ hg (he x) (hi x),
    integral_tilted_add_mul_of_even hφ hg (he y) (hi y), ← neg_le_neg_iff, ← integral_neg,
    ← integral_neg]
  have he' (x : ℝ) : Integrable (fun z => Real.exp (g z + Real.log (Real.cosh (x * z)))) ν := by
    simpa only [one_mul] using integrable_mul_exp_add_log_cosh (φ := fun _ => 1) hg
      (by simpa only [one_mul] using he x) (by simpa only [one_mul] using he x)
  have hi' (x : ℝ) : Integrable (fun z => -φ z)
      (ν.tilted fun z => g z + Real.log (Real.cosh (x * z))) :=
    ((integrable_tilted_iff (he' x) _).2 (by
      simpa only [smul_eq_mul, mul_comm] using integrable_mul_exp_add_log_cosh hg (hi x)
        (by simpa only [hφ] using hi x))).neg
  refine integral_tilted_le_integral_tilted (he' x) (he' y) (hi' x) (hi' y) fun a b => ?_
  have key {a b : ℝ} (hab : |a| ≤ |b|) : φ b ≤ φ a ∧
      Real.log (Real.cosh (y * a)) + Real.log (Real.cosh (x * b)) ≤
        Real.log (Real.cosh (y * b)) + Real.log (Real.cosh (x * a)) := by
    have e (a : ℝ) : φ |a| = φ a := by
      rcases abs_choice a with h | h <;> rw [h]
      exact hφ a
    refine ⟨by simpa only [e] using hanti (abs_nonneg a) (abs_nonneg b) hab, ?_⟩
    rw [← Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne',
      ← Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    exact Real.log_le_log (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (Real.cosh_mul_cosh_le_cosh_mul_cosh hx hxy hab)
  rcases le_total |a| |b| with hab | hab
  · obtain ⟨h1, h2⟩ := key hab
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := key hab
    exact mul_nonneg (by linarith) (by linarith)

/-- **Comparison of two even tilts in a field.** Let `ν` be a symmetric measure, let `g₁` and `g₂` be
even with `g₂ - g₁` increasing on `[0, ∞)`, and let `φ` and `ψ` be odd with `0 ≤ φ ≤ ψ` on `[0, ∞)`,
where `φ` is increasing. For a field `x ≥ 0` the mean of `φ` under the tilt by `g₁ z + x z` is at
most the mean of `ψ` under the tilt by `g₂ z + x z`. -/
theorem integral_tilted_add_mul_le (hφ : ∀ z, φ (-z) = -φ z) (hψ : ∀ z, ψ (-z) = -ψ z)
    (hg₁ : ∀ z, g₁ (-z) = g₁ z) (hg₂ : ∀ z, g₂ (-z) = g₂ z) (hφm : MonotoneOn φ (Ici 0))
    (hφψ : ∀ z, 0 ≤ z → φ z ≤ ψ z) (hgm : MonotoneOn (fun z => g₂ z - g₁ z) (Ici 0)) (hx : 0 ≤ x)
    (he₁ : Integrable (fun z => Real.exp (g₁ z + x * z)) ν)
    (he₂ : Integrable (fun z => Real.exp (g₂ z + x * z)) ν)
    (hi₁ : Integrable (fun z => φ z * Real.exp (g₁ z + x * z)) ν)
    (hi₂ : Integrable (fun z => φ z * Real.exp (g₂ z + x * z)) ν)
    (hi₃ : Integrable (fun z => ψ z * Real.exp (g₂ z + x * z)) ν) :
    ∫ z, φ z ∂ν.tilted (fun z => g₁ z + x * z) ≤ ∫ z, ψ z ∂ν.tilted fun z => g₂ z + x * z := by
  have hφ0 : φ 0 = 0 := by linarith [hφ 0, congrArg φ (neg_zero (G := ℝ))]
  have ht : Continuous fun z => Real.tanh (x * z) := Real.continuous_tanh.comp (by fun_prop)
  have he {g : ℝ → ℝ} (hg : ∀ z, g (-z) = g z)
      (h : Integrable (fun z => Real.exp (g z + x * z)) ν) :
      Integrable (fun z => Real.exp (g z + Real.log (Real.cosh (x * z)))) ν := by
    simpa only [one_mul] using integrable_mul_exp_add_log_cosh (φ := fun _ => 1) hg
      (by simpa only [one_mul] using h) (by simpa only [one_mul] using h)
  have hi {g χ : ℝ → ℝ} (hg : ∀ z, g (-z) = g z) (hχ : ∀ z, χ (-z) = -χ z)
      (h : Integrable (fun z => Real.exp (g z + x * z)) ν)
      (h' : Integrable (fun z => χ z * Real.exp (g z + x * z)) ν) :
      Integrable (fun z => χ z * Real.tanh (x * z))
        (ν.tilted fun z => g z + Real.log (Real.cosh (x * z))) := by
    refine (integrable_tilted_iff (he hg h) _).2 ?_
    refine ((integrable_mul_exp_add_log_cosh hg h' (by
      simpa only [hχ, neg_mul] using h'.fun_neg)).mul_bdd (c := 1) ht.aestronglyMeasurable
        (ae_of_all _ fun z => (Real.abs_tanh_lt_one _).le)).congr (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul]
    ring
  rw [integral_tilted_add_mul_of_odd hφ hg₁ he₁ hi₁, integral_tilted_add_mul_of_odd hψ hg₂ he₂ hi₃]
  have htm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      0 ≤ Real.tanh (x * a) ∧ Real.tanh (x * a) ≤ Real.tanh (x * b) :=
    ⟨Real.tanh_nonneg_iff.2 (mul_nonneg hx ha),
      Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hab hx)⟩
  -- products of two odd functions are even
  have e {χ : ℝ → ℝ} (hχ : ∀ z, χ (-z) = -χ z) (a : ℝ) :
      χ |a| * Real.tanh (x * |a|) = χ a * Real.tanh (x * a) := by
    rcases abs_choice a with h | h <;> rw [h]
    rw [hχ, mul_neg, Real.tanh_neg, neg_mul_neg]
  have e' (a : ℝ) : g₂ |a| - g₁ |a| = g₂ a - g₁ a := by
    rcases abs_choice a with h | h <;> rw [h]
    rw [hg₁, hg₂]
  have key {a b : ℝ} (hab : |a| ≤ |b|) :
      φ a * Real.tanh (x * a) ≤ φ b * Real.tanh (x * b) ∧ g₂ a - g₁ a ≤ g₂ b - g₁ b := by
    rw [← e hφ a, ← e hφ b, ← e' a, ← e' b]
    have h1 := htm (abs_nonneg a) hab
    refine ⟨mul_le_mul (hφm (abs_nonneg a) (abs_nonneg b) hab) h1.2 h1.1 ?_,
      hgm (abs_nonneg a) (abs_nonneg b) hab⟩
    exact hφ0 ▸ hφm self_mem_Ici (abs_nonneg b) (abs_nonneg b)
  refine (integral_tilted_le_integral_tilted (he hg₁ he₁) (he hg₂ he₂) (hi hg₁ hφ he₁ hi₁)
    (hi hg₂ hφ he₂ hi₂) fun a b => ?_).trans
      (integral_mono (hi hg₂ hφ he₂ hi₂) (hi hg₂ hψ he₂ hi₃) fun z => ?_)
  · rcases le_total |a| |b| with hab | hab
    · obtain ⟨h1, h2⟩ := key hab
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · obtain ⟨h1, h2⟩ := key hab
      exact mul_nonneg (by linarith) (by linarith)
  · dsimp only
    rw [← e hφ z, ← e hψ z]
    exact mul_le_mul_of_nonneg_right (hφψ _ (abs_nonneg z)) (htm (abs_nonneg z) le_rfl).1

end MeasureTheory
