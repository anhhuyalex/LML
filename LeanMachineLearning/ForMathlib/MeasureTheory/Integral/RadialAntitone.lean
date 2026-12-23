/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Radially nonincreasing functions

Two nonnegative-direction facts about functions which are nonincreasing in the norm: their
convolution is maximal at the origin (the Hardy–Littlewood inequality for a translate), and hence
the mean of such a function under a centred Gaussian only decreases when the Gaussian is shifted.

## Main results

* `MeasureTheory.integral_mul_comp_sub_le_integral_mul`: `∫ f y * g (y - x) ≤ ∫ f y * g y` for `f`
  and `g` nonincreasing in the norm;
* `MeasureTheory.integral_mul_comp_sub_le_of_norm_le`: in a Euclidean space the whole convolution
  `x ↦ ∫ f y * g (y - x)` is nonincreasing in the norm;
* `ProbabilityTheory.integral_comp_add_gaussianReal_le_of_abs_le`: `x ↦ 𝔼 w (G + x)` is
  nonincreasing in `|x|`, for a centred Gaussian `G`;
* `ProbabilityTheory.integral_comp_add_gaussianReal_le`: `𝔼 w (G + x) ≤ 𝔼 w G` for a centred
  Gaussian `G`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MeasureTheory

/-- **A symmetric nonincreasing function correlates best with an unshifted one**: if `f` and `g`
are nonincreasing functions of the norm, then `∫ f y * g (y - x) ≤ ∫ f y * g y` for every `x`. -/
theorem integral_mul_comp_sub_le_integral_mul {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E] {μ : Measure E}
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : E → ℝ} (hf : ∀ y z, ‖y‖ ≤ ‖z‖ → f z ≤ f y)
    (hg : ∀ y z, ‖y‖ ≤ ‖z‖ → g z ≤ g y) (x : E) (h1 : Integrable (fun y => f y * g y) μ)
    (h2 : Integrable (fun y => f y * g (y - x)) μ) :
    ∫ y, f y * g (y - x) ∂μ ≤ ∫ y, f y * g y ∂μ := by
  have heven : ∀ y, g (-y) = g y := fun y =>
    le_antisymm (hg _ _ (norm_neg y).ge) (hg _ _ (norm_neg y).le)
  set D := fun y => f y * g y - f y * g (y - x) with hD
  have hDi : Integrable D μ := h1.sub h2
  have hmp := Measure.measurePreserving_sub_left μ x
  have hemb : MeasurableEmbedding fun y : E => x - y :=
    (MeasurableEquiv.subLeft x).measurableEmbedding
  have hDi' : Integrable (fun y => D (x - y)) μ := (hmp.integrable_comp_emb hemb).2 hDi
  have hsum : 0 ≤ ∫ y, (D y + D (x - y)) ∂μ := by
    refine integral_nonneg fun y => ?_
    have e1 : g (x - y - x) = g y := by rw [sub_sub_cancel_left, heven]
    have e2 : g (x - y) = g (y - x) := by rw [← neg_sub, heven]
    have key : D y + D (x - y) = (f y - f (x - y)) * (g y - g (y - x)) := by
      simp only [hD, e1, e2]
      ring
    rw [Pi.zero_apply, key]
    have hn : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    rcases le_total ‖y‖ ‖x - y‖ with h | h
    · exact mul_nonneg (sub_nonneg.2 (hf _ _ h)) (sub_nonneg.2 (hg _ _ (h.trans_eq hn)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf _ _ h))
        (sub_nonpos.2 (hg _ _ (hn.symm.trans_le h)))
  rw [integral_add hDi hDi', hmp.integral_comp hemb D] at hsum
  have h0 : ∫ y, D y ∂μ = ∫ y, f y * g y ∂μ - ∫ y, f y * g (y - x) ∂μ := integral_sub h1 h2
  linarith

/-- The reflection of a Euclidean space at the bisecting hyperplane of two points `x` and `x'` with
`‖x‖ ≤ ‖x'‖`. It exchanges the distances to the two points, and it moves the points that are nearer
to `x` away from the origin. -/
private theorem exists_bisector_reflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x x' : E} (hx : ‖x‖ ≤ ‖x'‖) :
    ∃ (ρ : E ≃ₗᵢ[ℝ] E) (m : E), (∀ y, ‖m - ρ (y - m) - x‖ = ‖y - x'‖) ∧
      (∀ y, ‖m - ρ (y - m) - x'‖ = ‖y - x‖) ∧ ∀ y, 0 ≤ (‖m - ρ (y - m)‖ ^ 2 - ‖y‖ ^ 2) *
        (‖y - x'‖ ^ 2 - ‖y - x‖ ^ 2) := by
  set d := x' - x with hd
  set m := (2⁻¹ : ℝ) • (x + x') with hm
  have hxm : x = m - (2⁻¹ : ℝ) • d := by rw [hm, hd]; module
  have hxm' : x' = m + (2⁻¹ : ℝ) • d := by rw [hm, hd]; module
  set ρ := (ℝ ∙ d).reflection with hρ
  have hρd : ρ d = d :=
    (ℝ ∙ d).reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self d)
  set R : E → E := fun y => m - ρ (y - m) with hR
  have hRx (y : E) : ‖R y - x‖ = ‖y - x'‖ := by
    rw [show R y - x = -ρ (y - x') by
      rw [hR, hxm']; simp only [map_sub, map_add, map_smul, hρd]; rw [hxm]; module,
      norm_neg, ρ.norm_map]
  have hRx' (y : E) : ‖R y - x'‖ = ‖y - x‖ := by
    rw [show R y - x' = -ρ (y - x) by
      rw [hR, hxm]; simp only [map_sub, map_smul, hρd]; rw [hxm']; module,
      norm_neg, ρ.norm_map]
  have hmd : 0 ≤ inner ℝ m d := by
    have h : inner ℝ m d = (‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2 := by
      rw [hm, hd, inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x' x]
      simp only [conj_trivial]
      ring
    rw [h]
    linarith [pow_le_pow_left₀ (norm_nonneg x) hx 2]
  -- the two differences of norms have the same sign
  refine ⟨ρ, m, hRx, hRx', fun y => ?_⟩
  change 0 ≤ (‖R y‖ ^ 2 - ‖y‖ ^ 2) * (‖y - x'‖ ^ 2 - ‖y - x‖ ^ 2)
  obtain ⟨c, hc⟩ : ∃ c, inner ℝ d (y - m) = c * ‖d‖ ^ 2 ∧ R y = y - (2 * c) • d := by
    refine ⟨inner ℝ d (y - m) / ‖d‖ ^ 2, ?_, ?_⟩
    · rcases eq_or_ne d 0 with h | h
      · simp [h]
      · rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h))]
    · simp only [hR, hρ, Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      module
  have e1 : ‖R y‖ ^ 2 - ‖y‖ ^ 2 = -(4 * c) * inner ℝ m d := by
    have h := hc.1
    rw [inner_sub_right] at h
    rw [hc.2, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm d y, real_inner_comm d m]
    linear_combination (-(4 * c)) * h
  have e2 : ‖y - x'‖ ^ 2 - ‖y - x‖ ^ 2 = -(2 * c) * ‖d‖ ^ 2 := by
    rw [show y - x' = (y - m) - (2⁻¹ : ℝ) • d by rw [hxm']; module,
      show y - x = (y - m) + (2⁻¹ : ℝ) • d by nth_rw 1 [hxm]; module, norm_sub_sq_real,
      norm_add_sq_real, inner_smul_right, real_inner_comm d (y - m), hc.1]
    ring
  rw [e1, e2, show -(4 * c) * inner ℝ m d * (-(2 * c) * ‖d‖ ^ 2) =
    8 * (c ^ 2 * ‖d‖ ^ 2 * inner ℝ m d) by ring]
  positivity

/-- **The convolution of two radially nonincreasing functions is radially nonincreasing:** if `f`
and `g` are nonincreasing functions of the norm, then so is `x ↦ ∫ f y * g (y - x)`. The proof
reflects the space at the bisecting hyperplane of the two points. -/
theorem integral_mul_comp_sub_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : ∀ y z, ‖y‖ ≤ ‖z‖ → f z ≤ f y) (hg : ∀ y z, ‖y‖ ≤ ‖z‖ → g z ≤ g y)
    {x x' : E} (hx : ‖x‖ ≤ ‖x'‖) (h1 : Integrable fun y => f y * g (y - x))
    (h2 : Integrable fun y => f y * g (y - x')) :
    ∫ y, f y * g (y - x') ≤ ∫ y, f y * g (y - x) := by
  obtain ⟨ρ, m, hRx, hRx', hsign⟩ := exists_bisector_reflection hx
  set R : E → E := fun y => m - ρ (y - m)
  change ∀ y, ‖R y - x‖ = ‖y - x'‖ at hRx
  change ∀ y, ‖R y - x'‖ = ‖y - x‖ at hRx'
  have hmp : MeasurePreserving R volume volume :=
    (Measure.measurePreserving_sub_left volume m).comp
      (ρ.measurePreserving.comp (measurePreserving_sub_right volume m))
  have hemb : MeasurableEmbedding R :=
    ((MeasurableEquiv.subRight m).trans (ρ.toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.subLeft m))).measurableEmbedding
  have heq (φ : E → ℝ) (hφ : ∀ y z, ‖y‖ ≤ ‖z‖ → φ z ≤ φ y) {y z : E} (h : ‖y‖ = ‖z‖) :
      φ y = φ z := le_antisymm (hφ _ _ h.ge) (hφ _ _ h.le)
  set D := fun y => f y * g (y - x) - f y * g (y - x') with hD
  have hDi : Integrable D := h1.sub h2
  have hDi' : Integrable fun y => D (R y) := (hmp.integrable_comp_emb hemb).2 hDi
  have hsum : 0 ≤ ∫ y, (D y + D (R y)) := by
    refine integral_nonneg fun y => ?_
    have key : D y + D (R y) = (f y - f (R y)) * (g (y - x) - g (y - x')) := by
      simp only [hD, heq g hg (hRx y), heq g hg (hRx' y)]
      ring
    rw [Pi.zero_apply, key]
    have hle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 ↔ a ≤ b := sq_le_sq₀ ha hb
    rcases eq_or_ne ‖y‖ ‖R y‖ with h | h
    · rw [heq f hf h, sub_self, zero_mul]
    rcases lt_or_gt_of_ne h with h | h
    · refine mul_nonneg (sub_nonneg.2 (hf _ _ h.le)) (sub_nonneg.2 (hg _ _
        ((hle (norm_nonneg _) (norm_nonneg _)).1 (sub_nonneg.1 ?_))))
      exact nonneg_of_mul_nonneg_right (hsign y)
        (sub_pos.2 (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf _ _ h.le)) (sub_nonpos.2 (hg _ _
        ((hle (norm_nonneg _) (norm_nonneg _)).1 (sub_nonpos.1 ?_))))
      exact nonpos_of_mul_nonneg_right (hsign y)
        (sub_neg.2 (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero))
  rw [integral_add hDi hDi', hmp.integral_comp hemb D] at hsum
  have h0 : ∫ y, D y = (∫ y, f y * g (y - x)) - ∫ y, f y * g (y - x') := integral_sub h1 h2
  linarith

end MeasureTheory

namespace ProbabilityTheory

/-- The density of a centred Gaussian is nonincreasing in the absolute value. -/
theorem gaussianPDFReal_zero_le_of_abs_le (v : ℝ≥0) {y z : ℝ} (h : |y| ≤ |z|) :
    gaussianPDFReal 0 v z ≤ gaussianPDFReal 0 v y := by
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (div_le_div_of_nonneg_right
    (neg_le_neg (sq_le_sq.2 h)) (by positivity))) (by positivity)

/-- **The Gaussian mean of a symmetric nonincreasing function around `x` is nonincreasing in
`|x|`.** -/
theorem integral_comp_add_gaussianReal_le_of_abs_le (v : ℝ≥0) {w : ℝ → ℝ}
    (hw : ∀ y z, |y| ≤ |z| → w z ≤ w y) (hwm : Measurable w) {C : ℝ} (hC : ∀ y, |w y| ≤ C)
    {x x' : ℝ} (hx : |x| ≤ |x'|) :
    ∫ h, w (h + x') ∂gaussianReal 0 v ≤ ∫ h, w (h + x) ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hw x x' hx
  have hshift (x : ℝ) : ∫ h, w (h + x) ∂gaussianReal 0 v =
      ∫ y, w y * gaussianPDFReal 0 v (y - x) := by
    rw [integral_gaussianReal_eq_integral_smul hv,
      ← integral_add_right_eq_self (fun y => w y * gaussianPDFReal 0 v (y - x)) x]
    simp only [add_sub_cancel_right, mul_comm (w _), smul_eq_mul]
  have hint (x : ℝ) : Integrable fun y => w y * gaussianPDFReal 0 v (y - x) :=
    ((integrable_gaussianPDFReal 0 v).comp_sub_right x).bdd_mul (c := C)
      hwm.aestronglyMeasurable (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hC y))
  rw [hshift, hshift]
  exact integral_mul_comp_sub_le_of_norm_le hw
    (fun y z h => gaussianPDFReal_zero_le_of_abs_le v h) hx (hint x) (hint x')

/-- **Shifting a centred Gaussian lowers the mean of a symmetric nonincreasing function**
(Anderson's inequality on the line). -/
theorem integral_comp_add_gaussianReal_le (v : ℝ≥0) {w : ℝ → ℝ}
    (hw : ∀ y z, |y| ≤ |z| → w z ≤ w y) (hwm : Measurable w) {C : ℝ} (hC : ∀ y, |w y| ≤ C)
    (x : ℝ) : ∫ h, w (h + x) ∂gaussianReal 0 v ≤ ∫ h, w h ∂gaussianReal 0 v := by
  simpa using integral_comp_add_gaussianReal_le_of_abs_le v hw hwm hC (x := 0) (x' := x) (by simp)

end ProbabilityTheory
