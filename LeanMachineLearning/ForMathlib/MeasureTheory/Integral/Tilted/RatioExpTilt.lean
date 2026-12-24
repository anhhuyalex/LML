/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Tilted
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

/-- **A bounded tilt moves a ratio of integrals little.** If `V ≥ 0` is integrable with
`∫ V > 0`, `|U| ≤ Q V` and `|W| ≤ S` almost everywhere, then
`|∫ U e^W / ∫ V e^W - ∫ U / ∫ V| ≤ Q (e^{2S} - 1)`. -/
theorem abs_integral_mul_exp_div_sub_le {U V W : α → ℝ} {Q S : ℝ}
    (hU : AEStronglyMeasurable U μ) (hVi : Integrable V μ) (hW : AEMeasurable W μ)
    (hV0 : ∀ᵐ x ∂μ, 0 ≤ V x) (hUV : ∀ᵐ x ∂μ, |U x| ≤ Q * V x) (hWS : ∀ᵐ x ∂μ, |W x| ≤ S)
    (hB : 0 < ∫ x, V x ∂μ) :
    |(∫ x, U x * exp (W x) ∂μ) / (∫ x, V x * exp (W x) ∂μ) -
        (∫ x, U x ∂μ) / (∫ x, V x ∂μ)| ≤ Q * (exp (2 * S) - 1) := by
  set B := ∫ x, V x ∂μ
  set A := ∫ x, V x * exp (W x) ∂μ
  have hUi : Integrable U μ := (hVi.const_mul Q).mono' hU (by
    filter_upwards [hUV] with x hx using (Real.norm_eq_abs _).trans_le hx)
  have hexp_le : ∀ᵐ x ∂μ, exp (W x) ≤ exp S := by
    filter_upwards [hWS] with x hx using exp_le_exp.2 (le_of_abs_le hx)
  have hexp_ge : ∀ᵐ x ∂μ, exp (-S) ≤ exp (W x) := by
    filter_upwards [hWS] with x hx using exp_le_exp.2 (neg_le_of_abs_le hx)
  have hVe : Integrable (fun x => V x * exp (W x)) μ :=
    (hVi.mul_const (exp S)).mono' (hVi.aestronglyMeasurable.mul hW.exp.aestronglyMeasurable) (by
      filter_upwards [hV0, hexp_le] with x h0 h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left h1 h0)
  have hUe : Integrable (fun x => U x * exp (W x)) μ :=
    ((hVi.mul_const (exp S)).const_mul Q).mono' (hU.mul hW.exp.aestronglyMeasurable) (by
      filter_upwards [hUV, hexp_le] with x h0 h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      calc |U x| * exp (W x) ≤ Q * V x * exp S :=
            mul_le_mul h0 h1 (exp_pos _).le ((abs_nonneg _).trans h0)
        _ = Q * (V x * exp S) := by ring)
  have hA_ge : exp (-S) * B ≤ A := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hVi.const_mul _) hVe ?_
    filter_upwards [hV0, hexp_ge] with x h0 h1
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 h0
  have hA_le : A ≤ exp S * B := by
    rw [← integral_const_mul]
    refine integral_mono_ae hVe (hVi.const_mul _) ?_
    filter_upwards [hV0, hexp_le] with x h0 h1
    rw [mul_comm (exp S)]; exact mul_le_mul_of_nonneg_left h1 h0
  have hA : 0 < A := (mul_pos (exp_pos _) hB).trans_le hA_ge
  -- the difference of the ratios as one integral
  have hdiff : (∫ x, U x * exp (W x) ∂μ) / A - (∫ x, U x ∂μ) / B =
      (∫ x, U x * (B * exp (W x) - A) ∂μ) / (A * B) := by
    have : ∫ x, U x * (B * exp (W x) - A) ∂μ =
        B * ∫ x, U x * exp (W x) ∂μ - A * ∫ x, U x ∂μ := by
      have h1 : (fun x => U x * (B * exp (W x) - A)) =
          fun x => B * (U x * exp (W x)) - U x * A := by funext x; ring
      rw [h1, integral_sub (hUe.const_mul B) (hUi.mul_const A), integral_const_mul,
        integral_mul_const]
      ring
    rw [this]; field_simp
  -- each factor `B e^W - A` is at most `(e^S - e^{-S}) B`
  have hfac : ∀ᵐ x ∂μ, |B * exp (W x) - A| ≤ (exp S - exp (-S)) * B := by
    filter_upwards [hexp_le, hexp_ge] with x h1 h2
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [hB.le]
  have hnum : |∫ x, U x * (B * exp (W x) - A) ∂μ| ≤ Q * ((exp S - exp (-S)) * B) * B := by
    have hR : Q * ((exp S - exp (-S)) * B) * B =
        ∫ x, Q * ((exp S - exp (-S)) * B) * V x ∂μ := by rw [integral_const_mul]
    rw [hR]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
    · exact ((hUe.const_mul B).sub (hUi.mul_const A)).abs.congr
        (ae_of_all _ fun x => by simp only [Pi.sub_apply]; congr 1; ring)
    · exact hVi.const_mul _
    · filter_upwards [hUV, hfac] with x h0 h1
      rw [abs_mul]
      calc |U x| * |B * exp (W x) - A| ≤ (Q * V x) * ((exp S - exp (-S)) * B) :=
            mul_le_mul h0 h1 (abs_nonneg _) ((abs_nonneg _).trans h0)
        _ = Q * ((exp S - exp (-S)) * B) * V x := by ring
  -- `Q ≥ 0` and `S ≥ 0` follow from `∫ V > 0`
  have : NeZero μ := ⟨fun h => by simp [B, h] at hB⟩
  have hS := nonneg_of_ae_abs_le hWS
  have hQ := nonneg_of_ae_abs_le_mul hV0 hUV hB
  have hexp2 : exp (2 * S) - 1 = exp S * (exp S - exp (-S)) := by
    rw [two_mul, exp_add, exp_neg]; field_simp
  have hgap : 0 ≤ exp S - exp (-S) := by
    rw [sub_nonneg, exp_le_exp]; linarith
  rw [hdiff, abs_div, abs_of_pos (mul_pos hA hB), div_le_iff₀ (mul_pos hA hB)]
  refine hnum.trans ?_
  rw [hexp2]
  have h1 : exp S * (exp (-S) * B) = B := by rw [← mul_assoc, ← exp_add]; simp
  calc Q * ((exp S - exp (-S)) * B) * B = Q * (exp S - exp (-S)) * (exp S * (exp (-S) * B)) * B :=
        by rw [h1]; ring
    _ ≤ Q * (exp S - exp (-S)) * (exp S * A) * B := by
        gcongr
    _ = Q * (exp S * (exp S - exp (-S))) * (A * B) := by ring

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
