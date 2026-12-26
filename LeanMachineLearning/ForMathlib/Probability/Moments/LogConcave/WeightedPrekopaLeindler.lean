/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import LeanMachineLearning.ForMathlib.Analysis.Convex.PrekopaLeindler

/-!
# The Prékopa--Leindler inequality for a density `exp (-H)` on a convex set

Let `C` be a convex set in a finite-dimensional space, `H` a potential, and suppose that the
convexity defect of `H` at the weight `s` is at least `G`:
`G x y ≤ s H x + (1 - s) H y - H (s x + (1 - s) y)` for `x, y ∈ C`. If
`u x ^ s * v y ^ (1 - s) ≤ exp (G x y) * w (s x + (1 - s) y)`, then
`(∫ u dμ) ^ s * (∫ v dμ) ^ (1 - s) ≤ ∫ w dμ`, both for the density `exp (-H)` on `C` and for the
normalized probability measure. The defect of a strongly convex potential is quadratic in `x - y`,
and this is how curvature enters concentration, transportation and logarithmic Sobolev inequalities.

## Main results

* `MeasureTheory.lintegral_rpow_mul_lintegral_rpow_le_of_gap`: the unnormalized form.
* `MeasureTheory.lintegral_tilted_rpow_mul_lintegral_tilted_rpow_le_of_gap`: the normalized form.
* `MeasureTheory.lintegral_exp_rpow_mul_lintegral_exp_rpow_le_of_strongConvexOn`: the form for a
  strongly convex potential and exponential functions.

## References

* S. G. Bobkov, M. Ledoux, *From Brunn-Minkowski to Brascamp-Lieb and to logarithmic Sobolev
  inequalities*, Geom. Funct. Anal. 10 (2000), 1028-1052.
-/

open Set
open scoped ENNReal

public section

namespace MeasureTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E} {H : E → ℝ} {G : E → E → ℝ} {s : ℝ}
  {u v w : E → ℝ≥0∞}

/-- **Prékopa--Leindler for a density `exp (-H)` on a convex set**, at the weight `s ∈ (0, 1)`. The
function `G` is a lower bound for the convexity defect of `H`. Neither `u` nor `v` needs to be
measurable. -/
theorem lintegral_rpow_mul_lintegral_rpow_le_of_gap (hs0 : 0 < s) (hs1 : s < 1)
    (hCn : NullMeasurableSet C μ₀) (hC : Convex ℝ C)
    (hW : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-H x))) (μ₀.restrict C))
    (hgap : ∀ x ∈ C, ∀ y ∈ C, G x y ≤ s * H x + (1 - s) * H y - H (s • x + (1 - s) • y))
    (hw : AEMeasurable w (μ₀.restrict C))
    (huv : ∀ x ∈ C, ∀ y ∈ C, u x ^ s * v y ^ (1 - s) ≤
      ENNReal.ofReal (Real.exp (G x y)) * w (s • x + (1 - s) • y)) :
    (∫⁻ x in C, u x * ENNReal.ofReal (Real.exp (-H x)) ∂μ₀) ^ s *
        (∫⁻ y in C, v y * ENNReal.ofReal (Real.exp (-H y)) ∂μ₀) ^ (1 - s) ≤
      ∫⁻ x in C, w x * ENNReal.ofReal (Real.exp (-H x)) ∂μ₀ := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have key := lintegral_prekopa_leindler_addHaar μ₀ hs0.le hs1.le
    (U := C.indicator fun x => u x * ENNReal.ofReal (Real.exp (-H x)))
    (V := C.indicator fun x => v x * ENNReal.ofReal (Real.exp (-H x)))
    (W := C.indicator fun x => w x * ENNReal.ofReal (Real.exp (-H x)))
    ((aemeasurable_indicator_iff₀ hCn).2 (hw.mul hW)) fun x y => by
      by_cases hx : x ∈ C
      swap
      · simp [hx, ENNReal.zero_rpow_of_pos hs0]
      by_cases hy : y ∈ C
      swap
      · simp [hy, ENNReal.zero_rpow_of_pos h1s]
      rw [indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem (hC hx hy hs0.le h1s.le (by ring))]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ h1s.le,
        mul_mul_mul_comm]
      have h2 : ENNReal.ofReal (Real.exp (-H x)) ^ s * ENNReal.ofReal (Real.exp (-H y)) ^ (1 - s) =
          ENNReal.ofReal (Real.exp (-(s * H x + (1 - s) * H y))) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos
          (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      rw [h2]
      refine (mul_le_mul_left (huv x hx y hy) _).trans ?_
      rw [mul_right_comm, mul_comm _ (w _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      gcongr
      linarith [hgap x hx y hy]
  rwa [lintegral_indicator₀ hCn, lintegral_indicator₀ hCn, lintegral_indicator₀ hCn] at key

/-- **Prékopa--Leindler for the probability measure with density proportional to `exp (-H)`** on a
convex set, at the weight `s ∈ (0, 1)`. If `exp (-H)` is not integrable on `C`, then the measure is
zero in Lean and the statement is trivial. -/
theorem lintegral_tilted_rpow_mul_lintegral_tilted_rpow_le_of_gap (hs0 : 0 < s) (hs1 : s < 1)
    (hCn : NullMeasurableSet C μ₀) (hC : Convex ℝ C)
    (hgap : ∀ x ∈ C, ∀ y ∈ C, G x y ≤ s * H x + (1 - s) * H y - H (s • x + (1 - s) • y))
    (hw : AEMeasurable w (μ₀.restrict C))
    (huv : ∀ x ∈ C, ∀ y ∈ C, u x ^ s * v y ^ (1 - s) ≤
      ENNReal.ofReal (Real.exp (G x y)) * w (s • x + (1 - s) • y)) :
    (∫⁻ x, u x ∂(μ₀.restrict C).tilted fun x => -H x) ^ s *
        (∫⁻ y, v y ∂(μ₀.restrict C).tilted fun x => -H x) ^ (1 - s) ≤
      ∫⁻ x, w x ∂(μ₀.restrict C).tilted fun x => -H x := by
  rcases eq_or_ne ((μ₀.restrict C).tilted fun x => -H x) 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos hs0]
  have hint : Integrable (fun x => Real.exp (-H x)) (μ₀.restrict C) :=
    by_contra fun h => h0 (tilted_of_not_integrable h)
  have : NeZero (μ₀.restrict C) := ⟨fun h => h0 (by rw [h, tilted_zero_measure])⟩
  have hZ : 0 < ∫ x in C, Real.exp (-H x) ∂μ₀ := integral_exp_pos hint
  -- The normalizing constant is absorbed in the potential.
  set b := Real.log (∫ x in C, Real.exp (-H x) ∂μ₀)
  have hd (x : E) : Real.exp (-H x) / ∫ x in C, Real.exp (-H x) ∂μ₀ = Real.exp (-(H x + b)) := by
    rw [neg_add, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log hZ]
  have hl (f : E → ℝ≥0∞) : ∫⁻ x, f x ∂(μ₀.restrict C).tilted (fun x => -H x) =
      ∫⁻ x in C, f x * ENNReal.ofReal (Real.exp (-(H x + b))) ∂μ₀ := by
    rw [lintegral_tilted]
    exact lintegral_congr fun x => by rw [hd, mul_comm]
  simp only [hl]
  refine lintegral_rpow_mul_lintegral_rpow_le_of_gap (H := fun x => H x + b) hs0 hs1 hCn hC ?_
    (fun x hx y hy => (hgap x hx y hy).trans_eq (by ring)) hw huv
  exact ((hint.div_const _).aemeasurable.congr (ae_of_all _ hd)).ennreal_ofReal

section StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E}
  {H : E → ℝ} {m s : ℝ} {a b g : E → ℝ}

/-- The Prékopa--Leindler inequality for a strongly convex potential and exponentials: if
`s a x + (1 - s) b y ≤ g (s x + (1 - s) y) + s (1 - s) m ‖x - y‖² / 2`, then
`(∫ exp a dμ) ^ s * (∫ exp b dμ) ^ (1 - s) ≤ ∫ exp g dμ`. -/
theorem lintegral_exp_rpow_mul_lintegral_exp_rpow_le_of_strongConvexOn (hH : StrongConvexOn C m H)
    (hs0 : 0 < s) (hs1 : s < 1) (hg : Measurable g)
    (h : ∀ x y, s * a x + (1 - s) * b y ≤
      s * (1 - s) * (m / 2 * ‖x - y‖ ^ 2) + g (s • x + (1 - s) • y)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a x)) ∂(μ₀.restrict C).tilted fun x => -H x) ^ s *
        (∫⁻ x, ENNReal.ofReal (Real.exp (b x)) ∂(μ₀.restrict C).tilted fun x => -H x) ^ (1 - s) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(μ₀.restrict C).tilted fun x => -H x := by
  refine lintegral_tilted_rpow_mul_lintegral_tilted_rpow_le_of_gap
    (G := fun x y => s * (1 - s) * (m / 2 * ‖x - y‖ ^ 2)) hs0 hs1 (hH.1.nullMeasurableSet μ₀) hH.1
    (fun x hx y hy => ?_) hg.exp.ennreal_ofReal.aemeasurable fun x _ y _ => ?_
  · have := hH.2 hx hy hs0.le (sub_nonneg.2 hs1.le) (by ring)
    simp only [smul_eq_mul] at this
    linarith
  · simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [h x y]))

end StrongConvexOn

end MeasureTheory

end
