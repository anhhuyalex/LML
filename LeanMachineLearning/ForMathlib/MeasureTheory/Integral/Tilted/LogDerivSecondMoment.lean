/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Integral.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# The second moment of a logarithmic derivative under a tilted measure

Let `w` be a function with values in `[m, M]` for `m > 0`. The tilted measure
`μ.tilted (log w)` has the density `w / ∫ w`. For a function `g` such as the derivative of `w` in a
parameter, `g / w` is the derivative of `log w`. Its second moment under the tilted measure is
between `∫ g² / M²` and `∫ g² / m²`. So for `w` close to `1` the second moment is close to `∫ g²`.

## Main results

* `MeasureTheory.integral_div_sq_tilted_log_mem_Icc`: the two bounds.
* `MeasureTheory.integral_integral_div_sq_tilted_log_mem_Icc`: the bounds for a tilted measure that
  depends on a second variable, after the mean over this variable.
-/

public section

open MeasureTheory Set

namespace MeasureTheory

/-- **The second moment of a logarithmic derivative under the tilted measure.** Let `w` have values
in `[m, M]` with `m > 0`. The mean of `(g / w)²` for the probability measure with the density `w`,
up to a factor, is between `∫ g² / M²` and `∫ g² / m²`. -/
theorem integral_div_sq_tilted_log_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w g : Ω → ℝ} {m M : ℝ} (hm : 0 < m)
    (hw : AEStronglyMeasurable w μ) (hwm : ∀ x, w x ∈ Icc m M)
    (hg : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, (g x / w x) ^ 2 ∂μ.tilted (fun x => Real.log (w x)) ∈
      Icc ((∫ x, g x ^ 2 ∂μ) / M ^ 2) ((∫ x, g x ^ 2 ∂μ) / m ^ 2) := by
  have hp (x : Ω) : 0 < w x := hm.trans_le (hwm x).1
  have hM : 0 < M := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hp x).trans_le (hwm x).2
  have hi : Integrable w μ := .of_mem_Icc m M hw.aemeasurable (ae_of_all _ hwm)
  have hN1 : m ≤ ∫ x, w x ∂μ := by
    simpa using integral_mono (integrable_const m) hi fun x => (hwm x).1
  have hN2 : ∫ x, w x ∂μ ≤ M := by
    simpa using integral_mono hi (integrable_const M) fun x => (hwm x).2
  have e (x : Ω) : (g x / w x) ^ 2 * w x = g x ^ 2 / w x := by
    have := (hp x).ne'
    field_simp
  have hle (x : Ω) : g x ^ 2 / w x ≤ g x ^ 2 / m :=
    div_le_div_of_nonneg_left (sq_nonneg _) hm (hwm x).1
  have hi2 : Integrable (fun x => g x ^ 2 / w x) μ :=
    (hg.div_const m).mono' (hg.aemeasurable.div hw.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hp x).le)]; exact hle x)
  have h0 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h1 : (∫ x, g x ^ 2 ∂μ) / M ≤ ∫ x, g x ^ 2 / w x ∂μ := by
    rw [← integral_div]
    exact integral_mono (hg.div_const M) hi2 fun x =>
      div_le_div_of_nonneg_left (sq_nonneg _) (hp x) (hwm x).2
  have h2 : ∫ x, g x ^ 2 / w x ∂μ ≤ (∫ x, g x ^ 2 ∂μ) / m := by
    rw [← integral_div]
    exact integral_mono hi2 (hg.div_const m) hle
  rw [integral_tilted_eq_div]
  simp only [Real.exp_log (hp _), e]
  rw [sq, sq, ← div_div, ← div_div]
  exact ⟨div_le_div₀ ((div_nonneg h0 hM.le).trans h1) h1 (hm.trans_le hN1) hN2,
    div_le_div₀ (div_nonneg h0 hm.le) h2 hm hN1⟩

/-- **The same bounds for a mean over a second variable:** the measure of `y` is tilted by
`w (x, ·)`, and `x` has the law `ν`. -/
theorem integral_integral_div_sq_tilted_log_mem_Icc {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {ν : Measure Ω'} {μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {w g : Ω' × Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hw : Measurable w) (hwm : ∀ p, w p ∈ Icc m M) (hg : Measurable g)
    (hi : Integrable (fun p => g p ^ 2) (ν.prod μ)) :
    ∫ x, ∫ y, (g (x, y) / w (x, y)) ^ 2 ∂μ.tilted (fun y => Real.log (w (x, y))) ∂ν ∈
      Icc ((∫ p, g p ^ 2 ∂ν.prod μ) / M ^ 2) ((∫ p, g p ^ 2 ∂ν.prod μ) / m ^ 2) := by
  have hx : ∀ᵐ x ∂ν, ∫ y, (g (x, y) / w (x, y)) ^ 2 ∂μ.tilted (fun y => Real.log (w (x, y))) ∈
      Icc ((∫ y, g (x, y) ^ 2 ∂μ) / M ^ 2) ((∫ y, g (x, y) ^ 2 ∂μ) / m ^ 2) := by
    filter_upwards [hi.prod_right_ae] with x hx
    exact integral_div_sq_tilted_log_mem_Icc hm
      (hw.comp measurable_prodMk_left).aestronglyMeasurable (fun y => hwm _) hx
  have hi' := hi.integral_prod_left
  have hme : Measurable fun x =>
      ∫ y, (g (x, y) / w (x, y)) ^ 2 ∂μ.tilted (fun y => Real.log (w (x, y))) := by
    simp only [integral_tilted_eq_div]
    exact ((((hg.div hw).pow_const 2).mul hw.log.exp).stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable.div
        (hw.log.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hi2 : Integrable (fun x => ∫ y, (g (x, y) / w (x, y)) ^ 2
      ∂μ.tilted (fun y => Real.log (w (x, y)))) ν := by
    refine (hi'.div_const (m ^ 2)).mono' hme.aestronglyMeasurable ?_
    filter_upwards [hx] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hx.2
  rw [integral_prod _ hi, ← integral_div, ← integral_div]
  exact ⟨integral_mono_ae (hi'.div_const _) hi2 (hx.mono fun _ h => h.1),
    integral_mono_ae hi2 (hi'.div_const _) (hx.mono fun _ h => h.2)⟩

end MeasureTheory
