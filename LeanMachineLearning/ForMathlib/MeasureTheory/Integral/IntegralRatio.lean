/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ratios of integrals

Elementary bounds used for ratios of Gibbs integrals `⟨f'⟩ / ⟨f⟩`, stated for any measure.

## Main declarations

* `MeasureTheory.norm_inv_integral_smul_integral_le`: if `‖u‖ ≤ Q v` with `u` valued in any real
  normed space, `v` real, and `Q ≥ 0`, then `‖(∫ v)⁻¹ • ∫ u‖ ≤ Q` (no integrability needed).
  `MeasureTheory.abs_integral_div_integral_le` is its real form `|∫ u / ∫ v| ≤ Q`.
* `MeasureTheory.norm_inv_integral_smul_integral_smul_le`: the average of `f` with a weight `w ≥ 0`
  is bounded by any bound of `‖f‖`;
  `MeasureTheory.abs_integral_mul_div_integral_le` is its real form.
* `MeasureTheory.norm_inv_integral_smul_integral_sub_le`: the distance of two ratios of integrals
  is at most the two ratios of the differences of the numerators and of the denominators.
* `MeasureTheory.integral_norm_smul_integral_smul_sum_le`: the mean norm of a scalar multiple of an
  integral is subadditive in the integrand.
-/

@[expose] public section

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If `‖u‖ ≤ Q v` almost everywhere, with `u` valued in a real normed space and `Q ≥ 0`, then
`‖(∫ v)⁻¹ • ∫ u‖ ≤ Q`. No integrability is needed (a non-integrable `v` has integral `0`, and a
non-integrable `u` has integral `0`), nor completeness of `E`. -/
theorem norm_inv_integral_smul_integral_le {u : α → E} {v : α → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (huv : ∀ᵐ x ∂μ, ‖u x‖ ≤ Q * v x) :
    ‖(∫ x, v x ∂μ)⁻¹ • ∫ x, u x ∂μ‖ ≤ Q := by
  by_cases hv : ¬ Integrable v μ
  · rw [integral_undef hv, inv_zero, zero_smul, norm_zero]; exact hQ
  rw [not_not] at hv
  have h : ‖∫ x, u x ∂μ‖ ≤ Q * ∫ x, v x ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hv.const_mul Q) huv
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  rcases (abs_nonneg (∫ x, v x ∂μ)).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, zero_mul]; exact hQ
  · rw [inv_mul_le_iff₀ h0, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hQ)

/-- The real form of `norm_inv_integral_smul_integral_le`: if `|u| ≤ Q v` almost everywhere and
`Q ≥ 0`, then `|∫ u / ∫ v| ≤ Q`. -/
theorem abs_integral_div_integral_le {u v : α → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (huv : ∀ᵐ x ∂μ, |u x| ≤ Q * v x) : |(∫ x, u x ∂μ) / ∫ x, v x ∂μ| ≤ Q := by
  have h := norm_inv_integral_smul_integral_le (μ := μ) (u := u) hQ huv
  rwa [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div] at h

/-- **A weighted average is bounded by any bound of the function.** For a weight `w ≥ 0` and a
function `f` with `‖f‖ ≤ C`, valued in a real normed space, `‖(∫ w)⁻¹ • ∫ w • f‖ ≤ C`. If `w` is not
integrable, the average is `0`. -/
theorem norm_inv_integral_smul_integral_smul_le {w : α → ℝ} (hw : 0 ≤ᵐ[μ] w) {f : α → E} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖(∫ x, w x ∂μ)⁻¹ • ∫ x, w x • f x ∂μ‖ ≤ C := by
  refine norm_inv_integral_smul_integral_le hC ?_
  filter_upwards [hw, hf] with x h1 h2
  rw [norm_smul, Real.norm_of_nonneg h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 h1

/-- The real form of `norm_inv_integral_smul_integral_smul_le`, as a quotient: if `w ≥ 0` and
`|f| ≤ C`, then `|∫ f w / ∫ w| ≤ C`. -/
theorem abs_integral_mul_div_integral_le {w f : α → ℝ} (hw : 0 ≤ᵐ[μ] w) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : |(∫ x, f x * w x ∂μ) / ∫ x, w x ∂μ| ≤ C := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, mul_comm (w _), inv_mul_eq_div] using
    norm_inv_integral_smul_integral_smul_le (f := f) hw hC hf

/-- **Comparison of two ratios of integrals.** For integrable `f, g ≥ 0`, `‖g'‖ ≤ g` and `g ≤ Q f`,
the ratios `∫ f' / ∫ f` and `∫ g' / ∫ g` are at distance at most
`‖∫ (f' - g')‖ / ∫ f + |∫ (f - g)| / ∫ f`. -/
theorem norm_inv_integral_smul_integral_sub_le {f g : α → ℝ} {f' g' : α → E} {Q : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hf' : Integrable f' μ) (hg' : Integrable g' μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg'g : ∀ᵐ x ∂μ, ‖g' x‖ ≤ g x) (hgf : ∀ᵐ x ∂μ, g x ≤ Q * f x) :
    ‖(∫ x, f x ∂μ)⁻¹ • ∫ x, f' x ∂μ - (∫ x, g x ∂μ)⁻¹ • ∫ x, g' x ∂μ‖ ≤
      ‖(∫ x, f x ∂μ)⁻¹ • ∫ x, (f' x - g' x) ∂μ‖ + ‖(∫ x, f x ∂μ)⁻¹ • ∫ x, (f x - g x) ∂μ‖ := by
  have hv : ‖∫ x, g' x ∂μ‖ ≤ ∫ x, g x ∂μ := norm_integral_le_of_norm_le hg hg'g
  have h0 : ∫ x, f x ∂μ = 0 → ∫ x, g x ∂μ = 0 := fun h => by
    refine le_antisymm ?_ ((norm_nonneg _).trans hv)
    simpa [integral_const_mul, h] using integral_mono_ae hg (hf.const_mul Q) hgf
  rw [norm_sub_rev, integral_sub hf' hg', integral_sub hf hg]
  refine (norm_inv_smul_sub_inv_smul_le_norm_add_abs (integral_nonneg_of_ae hf0) hv h0).trans_eq ?_
  rw [smul_eq_mul, Real.norm_eq_abs, div_eq_inv_mul]

/-- **The mean norm of a scaled integral is subadditive in the integrand.** For a random scalar `a`
and a random weight `w`, the mean of `‖a ∫ w c ∑_v G v‖` is at most `|c|` times the sum of the means
of `‖a ∫ w G v‖`. -/
theorem integral_norm_smul_integral_smul_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (c : ℝ) (a : Ω → ℝ) (w : Ω → α → ℝ) {G : ι → α → E}
    (hG : ∀ i ∈ s, ∀ ω, Integrable (fun x => w ω x • G i x) μ)
    (hi : ∀ i ∈ s, Integrable (fun ω => ‖a ω • ∫ x, w ω x • G i x ∂μ‖) P) :
    ∫ ω, ‖a ω • ∫ x, w ω x • c • ∑ i ∈ s, G i x ∂μ‖ ∂P ≤
      |c| * ∑ i ∈ s, ∫ ω, ‖a ω • ∫ x, w ω x • G i x ∂μ‖ ∂P := by
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((integrable_finsetSum _ hi).const_mul _) (.of_forall fun ω => ?_)
  have h : ∫ x, w ω x • c • ∑ i ∈ s, G i x ∂μ = c • ∑ i ∈ s, ∫ x, w ω x • G i x ∂μ := by
    rw [← integral_finsetSum _ fun i hi => hG i hi ω, ← integral_smul]
    exact integral_congr_ae (.of_forall fun x => by simp only [Finset.smul_sum, smul_comm c])
  simp only [h, smul_comm (a ω) c, norm_smul c, Real.norm_eq_abs c, Finset.smul_sum (r := a ω)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg c)

end MeasureTheory
