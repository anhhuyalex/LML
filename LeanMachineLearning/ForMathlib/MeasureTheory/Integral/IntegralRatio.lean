/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ratios of integrals

Elementary bounds used for ratios of Gibbs integrals `⟨f'⟩ / ⟨f⟩`, stated for any measure.

## Main declarations

* `MeasureTheory.norm_inv_integral_smul_integral_le`: if `‖u‖ ≤ Q v` with `u` valued in any real
  normed space, `v` real, and `Q ≥ 0`, then `‖(∫ v)⁻¹ • ∫ u‖ ≤ Q` (no integrability needed).
* `MeasureTheory.norm_inv_integral_smul_integral_smul_le`: the average of `f` with a weight `w ≥ 0`
  is bounded by any bound of `‖f‖`.
* `MeasureTheory.norm_inv_integral_smul_integral_sub_le`: the distance of two ratios of integrals
  is at most the two ratios of the differences of the numerators and of the denominators.
* `MeasureTheory.tendsto_integral_mul_div_integral`: a weighted average converges when the weights
  and the functions converge and are dominated.
* `MeasureTheory.integral_norm_smul_integral_smul_sum_le`: the mean norm of a scalar multiple of an
  integral is subadditive in the integrand.
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped Topology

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

/-- **Dominated convergence for a weighted average.** If bounded weights `w i ≥ 0` converge to
`w' > 0` and the functions `F i`, dominated by an integrable `g`, converge to `F'`, then
`∫ w i F i / ∫ w i → ∫ w' F' / ∫ w'`. -/
theorem tendsto_integral_mul_div_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {w F : ι → α → ℝ} {w' F' g : α → ℝ} {C : ℝ}
    (hg : Integrable g μ) (hwm : ∀ i, AEStronglyMeasurable (w i) μ)
    (hFm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hw : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ w i x ∧ w i x ≤ C)
    (hF : ∀ᶠ i in l, ∀ᵐ x ∂μ, |F i x| ≤ g x)
    (hwl : ∀ᵐ x ∂μ, Tendsto (fun i => w i x) l (𝓝 (w' x)))
    (hFl : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (F' x))) (hw' : ∀ᵐ x ∂μ, 0 < w' x) :
    Tendsto (fun i => (∫ x, w i x * F i x ∂μ) / ∫ x, w i x ∂μ) l
      (𝓝 ((∫ x, w' x * F' x ∂μ) / ∫ x, w' x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖w i x‖ ≤ C := hw.mono fun i hi => hi.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have hnum : Tendsto (fun i => ∫ x, w i x * F i x ∂μ) l (𝓝 (∫ x, w' x * F' x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * g x)
      (.of_forall fun i => (hwm i).mul (hFm i)) ?_ (hg.const_mul C) ?_
    · filter_upwards [hw, hF] with i hi hFi
      filter_upwards [hi, hFi] with x h1 h2
      rw [norm_mul, Real.norm_of_nonneg h1.1]
      exact mul_le_mul h1.2 h2 (norm_nonneg _) (h1.1.trans h1.2)
    · filter_upwards [hwl, hFl] with x h1 h2 using h1.mul h2
  have hden : Tendsto (fun i => ∫ x, w i x ∂μ) l (𝓝 (∫ x, w' x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C) (.of_forall hwm) hbound
      (integrable_const C) hwl
  refine hnum.div hden ?_
  have hi : Integrable w' μ := by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae l hwm hwl) C ?_
    obtain ⟨u, hu⟩ := l.exists_seq_tendsto
    have hae : ∀ᵐ x ∂μ, ∀ n, (∀ᵐ y ∂μ, ‖w (u n) y‖ ≤ C) → ‖w (u n) x‖ ≤ C :=
      ae_all_iff.2 fun n => eventually_imp_distrib_left.2 id
    filter_upwards [hwl, hae] with x hx hn
    exact le_of_tendsto (hx.comp hu).norm ((hu.eventually hbound).mono hn)
  refine (integral_pos_iff_support_of_nonneg_ae (hw'.mono fun x hx => hx.le) hi).2
    (pos_iff_ne_zero.2 fun h0 => hμ ?_) |>.ne'
  refine Measure.measure_univ_eq_zero.1 (measure_mono_null_ae ?_ h0)
  filter_upwards [hw'] with x hx _
  exact hx.ne'

end MeasureTheory
