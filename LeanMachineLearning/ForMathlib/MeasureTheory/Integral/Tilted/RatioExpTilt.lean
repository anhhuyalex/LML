/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Moments.Tilted
public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential

/-!
# A bounded exponential tilt moves a ratio of integrals little

Let `V ≥ 0` and `|U| ≤ Q V`, and let `|W| ≤ S`. Multiplying both `U` and `V` by `exp W` changes the
ratio `∫ U / ∫ V` by at most `Q (exp (2 S) - 1) ≤ 2 Q S exp (2 S)` (Talagrand, Exercise 6.3.5).
With `V = 1` this says that tilting a probability measure by a potential bounded by `S` moves the
average of an observable bounded by `Q` by at most `Q (exp (2 S) - 1)`.

The measure is arbitrary; for a Gibbs average the ratio `∫ U / ∫ V` is a ratio of two Gibbs
averages, since the normalizations cancel.

## Main declarations

* `MeasureTheory.abs_integral_mul_exp_div_sub_le`: the ratio bound `Q (exp (2 S) - 1)`.
* `MeasureTheory.abs_integral_mul_exp_div_sub_le_mul_exp`: the book's form `2 Q S exp (2 S)`.
* `MeasureTheory.abs_integral_tilted_sub_integral_le_mul_integral_abs`: the tilted-measure form
  for integrable observables.
* `MeasureTheory.abs_integral_tilted_sub_integral_le_mul`: the case of bounded observables.
* `MeasureTheory.abs_integral_tilted_sub_integral_tilted_le_mul_integral_abs`: two tilts by nearby
  potentials.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Exercise 6.3.5.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `|U| ≤ Q V` with `V ≥ 0` almost everywhere and `∫ V > 0`, then `Q ≥ 0`. -/
theorem nonneg_of_ae_abs_le_mul {U V : α → ℝ} {Q : ℝ} (hV0 : ∀ᵐ x ∂μ, 0 ≤ V x)
    (hUV : ∀ᵐ x ∂μ, |U x| ≤ Q * V x) (hB : 0 < ∫ x, V x ∂μ) : 0 ≤ Q := by
  by_contra hQ
  push Not at hQ
  have hV : ∫ x, V x ∂μ = 0 := integral_eq_zero_of_ae (by
    filter_upwards [hV0, hUV] with x h0 h1
    refine le_antisymm (le_of_not_gt fun hv => ?_) h0
    exact absurd (mul_neg_of_neg_of_pos hQ hv) (not_lt.2 ((abs_nonneg _).trans h1)))
  exact hB.ne' hV

/-- An almost-everywhere bound `|W| ≤ S` for a nonzero measure forces `S ≥ 0`. -/
theorem nonneg_of_ae_abs_le [NeZero μ] {W : α → ℝ} {S : ℝ} (hWS : ∀ᵐ x ∂μ, |W x| ≤ S) :
    0 ≤ S :=
  let ⟨x, hx⟩ := hWS.exists
  (abs_nonneg (W x)).trans hx

/-- If `U - r V` has the integral zero, a constant may be subtracted from the factor `E` in
`∫ (U - r V) E`. -/
private theorem integral_sub_mul_mul_sub_const {U V E : α → ℝ} {r : ℝ} (hU : Integrable U μ)
    (hV : Integrable V μ) (hUE : Integrable (fun x => U x * E x) μ)
    (hVE : Integrable (fun x => V x * E x) μ) (h : ∫ x, U x ∂μ = r * ∫ x, V x ∂μ) (c : ℝ) :
    ∫ x, (U x - r * V x) * (E x - c) ∂μ = (∫ x, U x * E x ∂μ) - r * ∫ x, V x * E x ∂μ := by
  have h0 : ∫ x, U x - r * V x ∂μ = 0 := by
    rw [integral_sub hU (hV.const_mul r), integral_const_mul, h, sub_self]
  have h1 : ∫ x, U x * E x - r * (V x * E x) ∂μ =
      (∫ x, U x * E x ∂μ) - r * ∫ x, V x * E x ∂μ := by
    rw [integral_sub hUE (hVE.const_mul r), integral_const_mul]
  have i1 : Integrable (fun x => U x * E x - r * (V x * E x)) μ := hUE.sub (hVE.const_mul r)
  have i2 : Integrable (fun x => c * (U x - r * V x)) μ := (hU.sub (hV.const_mul r)).const_mul c
  have h2 (x : α) : (U x - r * V x) * (E x - c) =
      U x * E x - r * (V x * E x) - c * (U x - r * V x) := by ring
  simp_rw [h2]
  rw [integral_sub i1 i2, h1, integral_const_mul, h0]
  ring

/-- **A bounded tilt moves a ratio of integrals little.** If `V ≥ 0` is integrable with
`∫ V > 0`, `|U| ≤ Q V` and `|W| ≤ S` almost everywhere, then
`|∫ U e^W / ∫ V e^W - ∫ U / ∫ V| ≤ Q (e^{2S} - 1)`. -/
theorem abs_integral_mul_exp_div_sub_le {U V W : α → ℝ} {Q S : ℝ}
    (hU : AEStronglyMeasurable U μ) (hVi : Integrable V μ) (hW : AEMeasurable W μ)
    (hV0 : ∀ᵐ x ∂μ, 0 ≤ V x) (hUV : ∀ᵐ x ∂μ, |U x| ≤ Q * V x) (hWS : ∀ᵐ x ∂μ, |W x| ≤ S)
    (hB : 0 < ∫ x, V x ∂μ) :
    |(∫ x, U x * exp (W x) ∂μ) / (∫ x, V x * exp (W x) ∂μ) -
        (∫ x, U x ∂μ) / (∫ x, V x ∂μ)| ≤ Q * (exp (2 * S) - 1) := by
  have : NeZero μ := ⟨fun h => by simp [h] at hB⟩
  have hS := nonneg_of_ae_abs_le hWS
  have hQ := nonneg_of_ae_abs_le_mul hV0 hUV hB
  have hUi : Integrable U μ := (hVi.const_mul Q).mono' hU hUV
  have hbdd : ∀ᵐ x ∂μ, ‖exp (W x)‖ ≤ exp S := hWS.mono fun x hx =>
    (Real.norm_of_nonneg (exp_pos _).le).trans_le (exp_le_exp.2 (le_of_abs_le hx))
  have hVe := hVi.mul_bdd hW.exp.aestronglyMeasurable hbdd
  have hUe := hUi.mul_bdd hW.exp.aestronglyMeasurable hbdd
  set B := ∫ x, V x ∂μ
  set A := ∫ x, V x * exp (W x) ∂μ
  set r := (∫ x, U x ∂μ) / B
  have hr : |r| ≤ Q := by
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hUi.abs (hVi.const_mul Q) hUV)
  have hA : B ≤ exp S * A := by
    rw [← integral_const_mul]
    refine integral_mono_ae hVi (hVe.const_mul _) ?_
    filter_upwards [hV0, hWS] with x h0 h1
    rw [mul_left_comm, ← exp_add]
    exact le_mul_of_one_le_right h0 (one_le_exp (by linarith [neg_le_of_abs_le h1]))
  have hA0 : 0 < A := pos_of_mul_pos_right (hB.trans_le hA) (exp_pos _).le
  -- `U - r V` has the integral zero, so that `cosh S` may be subtracted from `exp W`
  have hdiff : ∫ x, (U x - r * V x) * (exp (W x) - cosh S) ∂μ =
      (∫ x, U x * exp (W x) ∂μ) - r * A :=
    integral_sub_mul_mul_sub_const hUi hVi hUe hVe (div_mul_cancel₀ _ hB.ne').symm _
  have hnum : |(∫ x, U x * exp (W x) ∂μ) - r * A| ≤ 2 * Q * sinh S * B := by
    rw [← hdiff, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hVi.const_mul _) ?_
    filter_upwards [hV0, hUV, hWS] with x h0 h1 h2
    have h3 : |U x - r * V x| ≤ 2 * Q * V x := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg h0]
      linarith [mul_le_mul_of_nonneg_right hr h0])
    have h4 : |exp (W x) - cosh S| ≤ sinh S := abs_le.2
      ⟨by linarith [cosh_sub_sinh S, exp_le_exp.2 (neg_le_of_abs_le h2)],
        by linarith [cosh_add_sinh S, exp_le_exp.2 (le_of_abs_le h2)]⟩
    exact (abs_mul_le_mul_of_abs_le h3 h4).trans_eq (by ring)
  have hdiv : (∫ x, U x * exp (W x) ∂μ) / A - r = ((∫ x, U x * exp (W x) ∂μ) - r * A) / A := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
  have hexp : exp (2 * S) - 1 = 2 * sinh S * exp S := by
    rw [sinh_eq, two_mul, exp_add, exp_neg]; field_simp
  calc _ ≤ 2 * Q * sinh S * (exp S * A) :=
        hnum.trans <| mul_le_mul_of_nonneg_left hA <| mul_nonneg (by positivity)
          (Real.sinh_nonneg_iff.2 hS)
    _ = _ := by rw [hexp]; ring

/-- **Talagrand, Exercise 6.3.5.** Under the hypotheses of `abs_integral_mul_exp_div_sub_le`,
`|∫ U e^W / ∫ V e^W - ∫ U / ∫ V| ≤ 2 Q S e^{2S}`. -/
theorem abs_integral_mul_exp_div_sub_le_mul_exp {U V W : α → ℝ} {Q S : ℝ}
    (hU : AEStronglyMeasurable U μ) (hVi : Integrable V μ) (hW : AEMeasurable W μ)
    (hV0 : ∀ᵐ x ∂μ, 0 ≤ V x) (hUV : ∀ᵐ x ∂μ, |U x| ≤ Q * V x) (hWS : ∀ᵐ x ∂μ, |W x| ≤ S)
    (hB : 0 < ∫ x, V x ∂μ) :
    |(∫ x, U x * exp (W x) ∂μ) / (∫ x, V x * exp (W x) ∂μ) -
        (∫ x, U x ∂μ) / (∫ x, V x ∂μ)| ≤ 2 * Q * S * exp (2 * S) := by
  refine (abs_integral_mul_exp_div_sub_le hU hVi hW hV0 hUV hWS hB).trans ?_
  have hQ := nonneg_of_ae_abs_le_mul hV0 hUV hB
  have h := exp_sub_exp_le_exp_mul_sub (2 * S) 0
  rw [exp_zero, sub_zero] at h
  calc Q * (exp (2 * S) - 1) ≤ Q * (exp (2 * S) * (2 * S)) := mul_le_mul_of_nonneg_left h hQ
    _ = 2 * Q * S * exp (2 * S) := by ring

/-- **A bounded tilt moves the average of an integrable observable little.** For a probability
measure `μ` and a potential with `|W| ≤ S`, the density of `μ.tilted W` is within
`e^{2S} - 1` of one, so `|∫ Y d(μ.tilted W) - ∫ Y dμ| ≤ (e^{2S} - 1) ∫ |Y| dμ`. -/
theorem abs_integral_tilted_sub_integral_le_mul_integral_abs [IsProbabilityMeasure μ]
    {Y W : α → ℝ} {S : ℝ} (hY : Integrable Y μ) (hW : AEMeasurable W μ)
    (hWS : ∀ᵐ x ∂μ, |W x| ≤ S) :
    |∫ x, Y x ∂(μ.tilted W) - ∫ x, Y x ∂μ| ≤ (exp (2 * S) - 1) * ∫ x, |Y x| ∂μ := by
  have hS := nonneg_of_ae_abs_le hWS
  have hle : ∀ᵐ x ∂μ, exp (W x) ≤ exp S := by
    filter_upwards [hWS] with x hx using exp_le_exp.2 (le_of_abs_le hx)
  have hge : ∀ᵐ x ∂μ, exp (-S) ≤ exp (W x) := by
    filter_upwards [hWS] with x hx using exp_le_exp.2 (neg_le_of_abs_le hx)
  have hWe : Integrable (fun x => exp (W x)) μ :=
    .of_bound hW.exp.aestronglyMeasurable (exp S)
      (hle.mono fun x hx => by rwa [norm_of_nonneg (exp_pos _).le])
  set Z := ∫ x, exp (W x) ∂μ with hZ
  have hZge : exp (-S) ≤ Z := by
    simpa using integral_mono_ae (integrable_const (exp (-S))) hWe hge
  have hZle : Z ≤ exp S := by simpa using integral_mono_ae hWe (integrable_const (exp S)) hle
  have hZ0 : 0 < Z := (exp_pos _).trans_le hZge
  have hdens : ∀ᵐ x ∂μ, |exp (W x) / Z - 1| ≤ exp (2 * S) - 1 := by
    have h2 : exp (2 * S) = exp S / exp (-S) := by rw [← exp_sub]; ring_nf
    have h3 : exp (-(2 * S)) = exp (-S) / exp S := by rw [← exp_sub]; ring_nf
    have hsum : 2 ≤ exp (2 * S) + exp (-(2 * S)) := by
      linarith [add_one_le_exp (2 * S), add_one_le_exp (-(2 * S))]
    filter_upwards [hle, hge] with x h1 h0
    have hup : exp (W x) / Z ≤ exp (2 * S) := h2 ▸ div_le_div₀ (exp_pos _).le h1 (exp_pos _) hZge
    have hlo : exp (-(2 * S)) ≤ exp (W x) / Z := h3 ▸ div_le_div₀ (exp_pos _).le h0 hZ0 hZle
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hYe : Integrable (fun x => (exp (W x) / Z - 1) * Y x) μ :=
    hY.bdd_mul ((hW.exp.div_const Z).sub_const 1).aestronglyMeasurable
      (hdens.mono fun x hx => (norm_eq_abs _).trans_le hx)
  have htilt : ∫ x, Y x ∂(μ.tilted W) = ∫ x, ((exp (W x) / Z - 1) * Y x + Y x) ∂μ := by
    rw [integral_tilted]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul, ← hZ]; ring)
  rw [htilt, integral_add hYe hY, add_sub_cancel_right, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hYe.abs (hY.abs.const_mul _) ?_)
  filter_upwards [hdens] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- **A bounded tilt moves an average little.** For a probability measure `ν`, a potential with
`|W| ≤ S` and an observable with `|Y| ≤ Q`,
`|∫ Y d(ν.tilted W) - ∫ Y dν| ≤ Q (e^{2S} - 1)`. -/
theorem abs_integral_tilted_sub_integral_le_mul [IsProbabilityMeasure μ] {Y W : α → ℝ} {Q S : ℝ}
    (hY : AEStronglyMeasurable Y μ) (hW : AEMeasurable W μ) (hYQ : ∀ᵐ x ∂μ, |Y x| ≤ Q)
    (hWS : ∀ᵐ x ∂μ, |W x| ≤ S) :
    |∫ x, Y x ∂(μ.tilted W) - ∫ x, Y x ∂μ| ≤ Q * (exp (2 * S) - 1) := by
  have hYi : Integrable Y μ := .of_bound hY Q
    (hYQ.mono fun x hx => (norm_eq_abs _).trans_le hx)
  have hQ : ∫ x, |Y x| ∂μ ≤ Q := by
    simpa using integral_mono_ae hYi.abs (integrable_const Q) hYQ
  have hS := nonneg_of_ae_abs_le hWS
  refine (abs_integral_tilted_sub_integral_le_mul_integral_abs hYi hW hWS).trans ?_
  rw [mul_comm Q]
  exact mul_le_mul_of_nonneg_left hQ (sub_nonneg.2 (one_le_exp (by linarith)))

/-- **Two tilts by nearby potentials, for an integrable observable**: if `|ψ₁ - ψ₂| ≤ δ`, the
averages of `Y` differ by at most `(exp (2δ) - 1)` times the `ν.tilted ψ₂`-average of `|Y|`. -/
theorem abs_integral_tilted_sub_integral_tilted_le_mul_integral_abs {ν : Measure α}
    [IsProbabilityMeasure ν] {ψ₁ ψ₂ Y : α → ℝ}
    (hψ₁ : Measurable ψ₁) (hψ₂ : Measurable ψ₂) (hint : Integrable (fun a => exp (ψ₂ a)) ν)
    (hY : Integrable Y (ν.tilted ψ₂)) {δ : ℝ} (hψ : ∀ a, |ψ₁ a - ψ₂ a| ≤ δ) :
    |∫ a, Y a ∂(ν.tilted ψ₁) - ∫ a, Y a ∂(ν.tilted ψ₂)| ≤
      (exp (2 * δ) - 1) * ∫ a, |Y a| ∂(ν.tilted ψ₂) := by
  have := isProbabilityMeasure_tilted hint
  have h : ν.tilted ψ₁ = (ν.tilted ψ₂).tilted (ψ₁ - ψ₂) := by
    rw [tilted_tilted hint, add_sub_cancel]
  rw [h]
  exact abs_integral_tilted_sub_integral_le_mul_integral_abs hY (hψ₁.sub hψ₂).aemeasurable
    (ae_of_all _ hψ)

end MeasureTheory
