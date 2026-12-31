/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Moments.Desymmetrization
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherContraction
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Empirical processes of Lipschitz functions of centered variables

Let `f t i`, `t : T`, be centered functions, and let the increments and the absolute values of
`h t i` be at most `K` times those of `f t i`; for example `h t i = φ ∘ f t i` for a `K`-Lipschitz
function `φ` with `φ 0 = 0`. Then for independent points `z i`
`𝔼 ⨆ t, |∑ i, (h t i (z i) - 𝔼 h t i (z i))| ≤ 8 K 𝔼 ⨆ t, |∑ i, f t i (z i)|`.
The proof inserts random signs, applies the contraction principle and removes the signs.

## Main results

* `ProbabilityTheory.integral_iSup_abs_sum_sub_integral_le_of_abs_sub_le`: the bound for real
  integrals.
* `ProbabilityTheory.lintegral_iSup_enorm_sum_sub_integral_le_of_abs_sub_le`: the bound in `ℝ≥0∞`.
* `ProbabilityTheory.lintegral_iSup_enorm_sum_sq_sub_integral_le`: the squares of functions bounded
  by `M`, with the factor `16 M`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), proof of Theorem 13.20.
-/

public section

open MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] [MeasurableSpace Z] (μ : ι → Measure Z)
  [∀ i, IsProbabilityMeasure (μ i)] [Countable T] {f h : T → ι → Z → ℝ} {F : ι → Z → ℝ} {K : ℝ}

/-- The sum of the envelopes is integrable. -/
private theorem integrable_sum_envelope (hF : ∀ i, Integrable (F i) (μ i)) :
    Integrable (fun z : ι → Z ↦ ∑ i, F i (z i)) (Measure.pi μ) :=
  integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (hF i)

omit [∀ i, IsProbabilityMeasure (μ i)] [Countable T] in
/-- The sums are almost surely bounded by the sum of the envelopes. -/
private theorem ae_abs_sum_eval_le (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    ∀ᵐ z : ι → Z ∂Measure.pi μ, ∀ t, |∑ i, f t i (z i)| ≤ ∑ i, F i (z i) :=
  ae_abs_sum_le_sum (g := fun t i (z : ι → Z) ↦ f t i (z i)) (F := fun i z ↦ F i (z i))
    fun i _ ↦ (Measure.ae_pi_of_ae hf).mono fun _ hz ↦ hz i

/-- The supremum of the absolute values of the sums is integrable. -/
private theorem integrable_iSup_abs_sum_eval (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    Integrable (fun z : ι → Z ↦ ⨆ t, |∑ i, f t i (z i)|) (Measure.pi μ) :=
  integrable_iSup_abs_sum (g := fun t i (z : ι → Z) ↦ f t i (z i))
    (fun t i _ ↦ ((hfm t i).comp (measurable_pi_apply i)).aemeasurable)
    (fun i _ ↦ integrable_comp_eval (hF i))
    fun i _ ↦ (Measure.ae_pi_of_ae hf).mono fun _ hz ↦ hz i

/-- The bound for the supremum without absolute values. -/
private theorem integral_iSup_sum_sub_integral_le [Nonempty T]
    (hhm : ∀ t i, Measurable (h t i)) (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) (hK : 0 ≤ K)
    (hhf : ∀ i, ∀ᵐ x ∂μ i, ∀ s t, |h s i x - h t i x| ≤ K * |f s i x - f t i x|)
    (hh0 : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ K * |f t i x|) :
    ∫ z, ⨆ t, ∑ i, (h t i (z i) - ∫ x, h t i x ∂μ i) ∂Measure.pi μ ≤
      4 * K * ∫ z, ⨆ t, |∑ i, f t i (z i)| ∂Measure.pi μ := by
  classical
  have hKm (t : T) (i : ι) : Measurable fun x ↦ K * f t i x := (hfm t i).const_mul K
  have hKF (i : ι) : Integrable (fun x ↦ K * F i x) (μ i) := (hF i).const_mul K
  have hKf (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |K * f t i x| ≤ K * F i x := (hf i).mono fun x hx t ↦ by
    rw [abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (hx t) hK
  have h := integral_comp_iSup_sum_sub_integral_le_of_abs_sub_le μ hhm hKF hKf
    (fun i ↦ (hhf i).mono fun x hx s t ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg hK]; exact hx s t)
    (fun i ↦ (hh0 i).mono fun x hx t ↦ by rw [abs_mul, abs_of_nonneg hK]; exact hx t)
    (convexOn_id convex_univ) monotone_id
    fun σ ↦ (integrable_iSup_sum_labelSign_mul μ hKm hKF hKf σ).const_mul 2
  refine h.trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ (4 * K * ∫ z, ⨆ t, |∑ i, f t i (z i)| ∂Measure.pi μ)
    fun σ _ ↦ ?_).trans_eq (by simp)
  have h1 := integral_iSup_abs_sum_labelSign_mul_le μ hKm hKF hKf
    (fun t i ↦ by rw [integral_const_mul, h0, mul_zero]) σ
  simp only [← Finset.mul_sum, abs_mul, abs_of_nonneg hK, ← Real.mul_iSup_of_nonneg hK,
    integral_const_mul] at h1
  have hσ (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |labelSign (σ i) * (K * f t i x)| ≤ K * F i x :=
    (hKf i).mono fun x hx t ↦ by rw [abs_mul, abs_labelSign, one_mul]; exact hx t
  have h2 : ∫ z, ⨆ t, ∑ i, labelSign (σ i) * (K * f t i (z i)) ∂Measure.pi μ ≤
      ∫ z, ⨆ t, |∑ i, labelSign (σ i) * (K * f t i (z i))| ∂Measure.pi μ := by
    refine integral_mono_ae (integrable_iSup_sum_labelSign_mul μ hKm hKF hKf σ)
      (integrable_iSup_abs_sum_eval μ (fun t i ↦ (hKm t i).const_mul _) hKF hσ) ?_
    filter_upwards [ae_abs_sum_eval_le μ hσ] with z hz
    exact ciSup_mono ⟨_, forall_mem_range.2 hz⟩ fun t ↦ le_abs_self _
  simp only [id_eq, integral_const_mul]
  linarith

omit [Countable T] in
/-- The supremum of the absolute values is at most the sum of two suprema over the family with an
additional zero. -/
private theorem iSup_abs_le_iSup_option_add {a : T → ℝ} (ha : BddAbove (range fun t ↦ |a t|)) :
    ⨆ t, |a t| ≤ (⨆ o : Option T, o.elim 0 a) + ⨆ o : Option T, -o.elim 0 a := by
  obtain ⟨C, hC⟩ := ha
  have hb (o : Option T) : |o.elim 0 a| ≤ max C 0 := by
    cases o with
    | none => simp
    | some t => exact (forall_mem_range.1 hC t).trans (le_max_left _ _)
  have h1 := le_ciSup (f := fun o : Option T ↦ o.elim 0 a)
    ⟨_, forall_mem_range.2 fun o ↦ (abs_le.1 (hb o)).2⟩
  have h2 := le_ciSup (f := fun o : Option T ↦ -o.elim 0 a)
    ⟨_, forall_mem_range.2 fun o ↦ neg_le.1 (abs_le.1 (hb o)).1⟩
  have h1' := h1 none
  have h2' := h2 none
  simp only [Option.elim_none, neg_zero] at h1' h2'
  refine Real.iSup_le (fun t ↦ abs_le.2 ⟨?_, ?_⟩) (add_nonneg h1' h2')
  · linarith [h2 (some t), show -(some t).elim 0 a = -a t from rfl]
  · linarith [h1 (some t), show (some t).elim 0 a = a t from rfl]

omit [Countable T] in
/-- An additional zero does not change the supremum of the absolute values. -/
private theorem iSup_option_abs_le {a : T → ℝ} (ha : BddAbove (range fun t ↦ |a t|)) :
    ⨆ o : Option T, |o.elim 0 a| ≤ ⨆ t, |a t| := by
  refine ciSup_le fun o ↦ ?_
  cases o with
  | none => simpa using Real.iSup_nonneg fun t ↦ abs_nonneg (a t)
  | some t => exact le_ciSup ha t

omit [Fintype ι] [∀ i, IsProbabilityMeasure (μ i)] [Countable T] in
/-- The centered sums are almost surely bounded by the sum of the envelopes and their means. -/
private theorem ae_abs_sub_integral_le (hF : ∀ i, Integrable (F i) (μ i))
    (hh : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x) :
    ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x - ∫ y, h t i y ∂μ i| ≤ F i x + ∫ y, F i y ∂μ i := by
  refine fun i ↦ (hh i).mono fun x hx t ↦ (abs_sub _ _).trans (add_le_add (hx t) ?_)
  exact norm_integral_le_of_norm_le (f := h t i) (hF i) ((hh i).mono fun y hy ↦ hy t)

/-- The bound for the supremum of the sums with a sign `s`, over the family with an additional
zero. -/
private theorem integral_iSup_option_mul_le (hhm : ∀ t i, Measurable (h t i))
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) (hK : 0 ≤ K)
    (hhf : ∀ i, ∀ᵐ x ∂μ i, ∀ s t, |h s i x - h t i x| ≤ K * |f s i x - f t i x|)
    (hh0 : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ K * |f t i x|) {s : ℝ} (hs : |s| = 1) :
    Integrable (fun z ↦ ⨆ o : Option T, s * o.elim 0 fun t ↦
        ∑ i, (h t i (z i) - ∫ x, h t i x ∂μ i)) (Measure.pi μ) ∧
      ∫ z, ⨆ o : Option T, s * o.elim 0 (fun t ↦ ∑ i, (h t i (z i) - ∫ x, h t i x ∂μ i))
        ∂Measure.pi μ ≤ 4 * K * ∫ z, ⨆ t, |∑ i, f t i (z i)| ∂Measure.pi μ := by
  classical
  set f' : Option T → ι → Z → ℝ := fun o i x ↦ o.elim 0 fun t ↦ f t i x
  set h' : Option T → ι → Z → ℝ := fun o i x ↦ s * o.elim 0 fun t ↦ h t i x
  have heq (z : ι → Z) (o : Option T) :
      s * o.elim 0 (fun t ↦ ∑ i, (h t i (z i) - ∫ x, h t i x ∂μ i)) =
        ∑ i, (h' o i (z i) - ∫ x, h' o i x ∂μ i) := by
    cases o <;> simp [h', integral_const_mul, Finset.mul_sum, mul_sub]
  have hh'm (o : Option T) (i : ι) : Measurable (h' o i) := by
    rcases o with _ | t
    exacts [by simp [h'], (hhm t i).const_mul s]
  have hf'm (o : Option T) (i : ι) : Measurable (f' o i) := by
    rcases o with _ | t
    exacts [measurable_const, hfm t i]
  have hF' (i : ι) : Integrable (fun x ↦ |F i x|) (μ i) := (hF i).abs
  have hf'F (i : ι) : ∀ᵐ x ∂μ i, ∀ o, |f' o i x| ≤ |F i x| := (hf i).mono fun x hx o ↦ by
    cases o with
    | none => simp [f']
    | some t => exact (hx t).trans (le_abs_self _)
  have hh'0 (i : ι) : ∀ᵐ x ∂μ i, ∀ o, |h' o i x| ≤ K * |f' o i x| := (hh0 i).mono fun x hx o ↦ by
    cases o with
    | none => simp [h', f']
    | some t => simpa [h', f', abs_mul, hs] using hx t
  have hh'F (i : ι) : ∀ᵐ x ∂μ i, ∀ o, |h' o i x| ≤ K * |F i x| := by
    filter_upwards [hh'0 i, hf'F i] with x h1 h2 o using
      (h1 o).trans (mul_le_mul_of_nonneg_left (h2 o) hK)
  have hh'f (i : ι) : ∀ᵐ x ∂μ i, ∀ o p, |h' o i x - h' p i x| ≤ K * |f' o i x - f' p i x| := by
    filter_upwards [hh0 i, hhf i] with x hx hxs o p
    simp only [h', f', ← mul_sub, abs_mul, hs, one_mul]
    rcases o with _ | t <;> rcases p with _ | u
    · simp
    · simpa using hx u
    · simpa using hx t
    · exact hxs t u
  simp only [heq]
  constructor
  · exact integrable_comp_iSup_sum_sub_integral μ hh'm (fun i ↦ (hF' i).const_mul K)
      hh'F (convexOn_id convex_univ) monotone_id fun σ ↦ (integrable_iSup_sum_labelSign_mul μ hh'm
        (fun i ↦ (hF' i).const_mul K) hh'F σ).const_mul 2
  · refine (integral_iSup_sum_sub_integral_le μ hh'm hf'm hF' hf'F (fun o i ↦ ?_) hK hh'f
      hh'0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · cases o with
      | none => simp [f']
      | some t => exact h0 t i
    · refine integral_mono_ae (integrable_iSup_abs_sum_eval μ hf'm hF' hf'F)
        (integrable_iSup_abs_sum_eval μ hfm hF hf) ?_
      filter_upwards [ae_abs_sum_eval_le μ hf] with z hz
      have h3 (o : Option T) : ∑ i, f' o i (z i) = o.elim 0 fun t ↦ ∑ i, f t i (z i) := by
        cases o <;> simp [f']
      simp only [h3]
      exact iSup_option_abs_le ⟨_, forall_mem_range.2 hz⟩

/-- **Empirical processes of Lipschitz functions of centered variables**: let the `f t i` be
centered with integrable envelopes, and let the increments and the absolute values of `h t i` be at
most `K` times those of `f t i`. Then for independent points `z i`
`𝔼 ⨆ t, |∑ i, (h t i (z i) - 𝔼 h t i (z i))| ≤ 8 K 𝔼 ⨆ t, |∑ i, f t i (z i)|`. -/
theorem integral_iSup_abs_sum_sub_integral_le_of_abs_sub_le (hhm : ∀ t i, Measurable (h t i))
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) (hK : 0 ≤ K)
    (hhf : ∀ i, ∀ᵐ x ∂μ i, ∀ s t, |h s i x - h t i x| ≤ K * |f s i x - f t i x|)
    (hh0 : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ K * |f t i x|) :
    ∫ z, ⨆ t, |∑ i, (h t i (z i) - ∫ x, h t i x ∂μ i)| ∂Measure.pi μ ≤
      8 * K * ∫ z, ⨆ t, |∑ i, f t i (z i)| ∂Measure.pi μ := by
  have hone (s : ℝ) (hs : |s| = 1) := integral_iSup_option_mul_le μ hhm hfm hF hf h0 hK hhf hh0 hs
  have hhF (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ K * F i x := by
    filter_upwards [hh0 i, hf i] with x h1 h2 t
    exact (h1 t).trans (mul_le_mul_of_nonneg_left (h2 t) hK)
  have hb := ae_abs_sum_eval_le μ (f := fun t i x ↦ h t i x - ∫ y, h t i y ∂μ i)
    (ae_abs_sub_integral_le μ (fun i ↦ (hF i).const_mul K) hhF)
  obtain ⟨hA, hA'⟩ := hone 1 abs_one
  obtain ⟨hB, hB'⟩ := hone (-1) (by simp)
  refine (integral_mono_of_nonneg (ae_of_all _ fun z ↦ Real.iSup_nonneg fun t ↦ abs_nonneg _)
    (hA.add hB) (hb.mono fun z hz ↦ ?_)).trans ?_
  · simpa only [Pi.add_apply, one_mul, neg_one_mul] using
      iSup_abs_le_iSup_option_add ⟨_, forall_mem_range.2 hz⟩
  · rw [integral_add' hA hB]
    linarith

/-- The bound for the lower integrals in `ℝ≥0∞`. -/
theorem lintegral_iSup_enorm_sum_sub_integral_le_of_abs_sub_le (hhm : ∀ t i, Measurable (h t i))
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) (hK : 0 ≤ K)
    (hhf : ∀ i, ∀ᵐ x ∂μ i, ∀ s t, |h s i x - h t i x| ≤ K * |f s i x - f t i x|)
    (hh0 : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ K * |f t i x|) :
    ∫⁻ z, ⨆ t, ‖∑ i, (h t i (z i) - ∫ x, h t i x ∂μ i)‖ₑ ∂Measure.pi μ ≤
      ENNReal.ofReal (8 * K) * ∫⁻ z, ⨆ t, ‖∑ i, f t i (z i)‖ₑ ∂Measure.pi μ := by
  have hhF (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ K * F i x := by
    filter_upwards [hh0 i, hf i] with x h1 h2 t
    exact (h1 t).trans (mul_le_mul_of_nonneg_left (h2 t) hK)
  have hsum {g : T → ι → Z → ℝ} (hg : ∀ t i, Measurable (g t i)) (t : T) :
      AEMeasurable (fun z : ι → Z ↦ ∑ i, g t i (z i)) (Measure.pi μ) :=
    (Finset.measurable_sum _ fun i _ ↦ (hg t i).comp (measurable_pi_apply i)).aemeasurable
  have hKF (i : ι) := (hF i).const_mul K
  rw [lintegral_iSup_enorm_eq_ofReal_integral
      (hsum (g := fun t i x ↦ h t i x - ∫ y, h t i y ∂μ i) fun t i ↦ (hhm t i).sub_const _)
      (integrable_sum_envelope μ fun i ↦ (hKF i).add (integrable_const (∫ y, K * F i y ∂μ i)))
      (ae_abs_sum_eval_le μ (ae_abs_sub_integral_le μ hKF hhF)),
    lintegral_iSup_enorm_eq_ofReal_integral (hsum hfm) (integrable_sum_envelope μ hF)
      (ae_abs_sum_eval_le μ hf), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (integral_iSup_abs_sum_sub_integral_le_of_abs_sub_le μ hhm hfm hF hf h0 hK hhf hh0)

/-- **The empirical process of the squares of a bounded centered class**: if `|f t i| ≤ M` and the
`f t i` are centered, then for independent points `z i`
`𝔼 ⨆ t, |∑ i, (f t i (z i) ^ 2 - 𝔼 f t i (z i) ^ 2)| ≤ 16 M 𝔼 ⨆ t, |∑ i, f t i (z i)|`. -/
theorem lintegral_iSup_enorm_sum_sq_sub_integral_le {M : ℝ} (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ M) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) (hM : 0 ≤ M) :
    ∫⁻ z, ⨆ t, ‖∑ i, (f t i (z i) ^ 2 - ∫ x, f t i x ^ 2 ∂μ i)‖ₑ ∂Measure.pi μ ≤
      ENNReal.ofReal (16 * M) * ∫⁻ z, ⨆ t, ‖∑ i, f t i (z i)‖ₑ ∂Measure.pi μ := by
  have h := lintegral_iSup_enorm_sum_sub_integral_le_of_abs_sub_le μ
    (h := fun t i x ↦ f t i x ^ 2) (K := 2 * M) (fun t i ↦ (hfm t i).pow_const 2) hfm
    (fun i ↦ integrable_const M) hf h0 (by positivity)
    (fun i ↦ (hf i).mono fun x hx s t ↦ ?_) fun i ↦ (hf i).mono fun x hx t ↦ ?_
  · rwa [← mul_assoc, show (8 : ℝ) * 2 = 16 by norm_num] at h
  · rw [sq_sub_sq, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    linarith [hx s, hx t]
  · rw [sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hx t).trans (by linarith)) (abs_nonneg _)

end ProbabilityTheory
