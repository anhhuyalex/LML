/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimCovering
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralExpMarkov
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralISupRange
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The Vapnik–Chervonenkis inequality

Let `z i` be independent and let `f t i` be functions with values in `[a i, b i]`. On a sample `z`
only the vectors `(f t i (z i))_i` matter. Let `N z` be the number of different vectors. Then the
largest deviation `⨆ t, |∑ i, (f t i (z i) - 𝔼 f t i)|` is at least `y` with probability at most
`2 𝔼 N exp (-y ^ 2 / (2 ∑ i, (b i - a i) ^ 2))`.

The proof is symmetrization for the exponential function: with random signs, a union bound over the
`N z` vectors is possible, because the sample is fixed.

For a class `C` of sets, `N z` is the number of traces `z ⁻¹' A`, `A ∈ C`. The book has the
exponent `-n ε ^ 2 / 8` for the deviation `ε` of the empirical measure. Here it is
`-n ε ^ 2 / 2`: the functions are centered at the middle of their range before the symmetrization.

## Main results

* `ProbabilityTheory.lintegral_exp_iSup_abs_sum_sub_integral_le`: the exponential moment.
* `ProbabilityTheory.measure_le_iSup_abs_sum_sub_integral_le`: the tail bound for functions.
* `ProbabilityTheory.measure_le_iSup_abs_measureReal_empirical_sub_le`: the tail bound for sets.
* `ProbabilityTheory.two_mul_exp_neg_two_lt_measureReal_abs_indicator_sub`: one step of the hint in
  the book is false.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 12.1.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {T ι : Type*} [Fintype ι]

/-- If every upper bound of the numbers `u t` is at least `x`, then `exp x` is at most the supremum
of the numbers `exp (u t)`, which may be infinite. -/
theorem ofReal_exp_le_iSup_ofReal_exp [Nonempty T] {u : T → ℝ} {x : ℝ}
    (h : ∀ L, (∀ t, u t ≤ L) → x ≤ L) :
    ENNReal.ofReal (exp x) ≤ ⨆ t, ENNReal.ofReal (exp (u t)) := by
  rcases eq_or_ne (⨆ t, ENNReal.ofReal (exp (u t))) ∞ with htop | hfin
  · exact le_top.trans_eq htop.symm
  have h1 (t : T) : exp (u t) ≤ (⨆ t, ENNReal.ofReal (exp (u t))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 (le_iSup (fun t ↦ ENNReal.ofReal (exp (u t))) t)
  have hs0 := (exp_pos _).trans_le (h1 (Classical.arbitrary T))
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, ← le_log_iff_exp_le hs0]
  exact h _ fun t ↦ (le_log_iff_exp_le hs0).2 (h1 t)

/-- **The exponential moment of the largest signed sum**: a union bound over the different
vectors. -/
theorem lintegral_exp_iSup_abs_sum_labelSign_mul_le [Nonempty T] (w : T → ι → ℝ) {V lam : ℝ}
    (hw : ∀ t, ∑ i, w t i ^ 2 ≤ V) (hlam : 0 ≤ lam) :
    ∫⁻ σ : ι → Bool, ENNReal.ofReal (exp (lam * ⨆ t, |∑ i, labelSign (σ i) * w t i|))
      ∂(Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)) ≤
      ((range w).encard : ℝ≥0∞) * ENNReal.ofReal (2 * exp (lam ^ 2 * V / 2)) := by
  have hV : 0 ≤ V := (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans (hw (Classical.arbitrary T))
  refine (lintegral_mono fun σ ↦ ?_).trans (lintegral_iSup_comp_le_encard_range_mul w
    (g := fun q σ ↦ ENNReal.ofReal (exp (lam * |∑ i, labelSign (σ i) * q i|)))
    (fun t ↦ (measurable_of_finite _).aemeasurable) (by simp [exp_pos]) fun t ↦ ?_)
  · rw [Real.mul_iSup_of_nonneg hlam]
    exact ofReal_exp_le_iSup_ofReal_exp fun L hL ↦ ciSup_le hL
  have hsub := (hasSubgaussianMGF_sum_labelSign_mul (w t)).mono (Real.toNNReal_le_toNNReal (hw t))
  rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hsub.mgf_le lam
  have h2 := hsub.mgf_le (-lam)
  rw [coe_toNNReal V hV, mgf] at h1 h2
  have h3 : exp (lam ^ 2 * V / 2) = exp (V * lam ^ 2 / 2) := by rw [mul_comm]
  rw [neg_sq] at h2
  rw [h3]
  refine (integral_mono .of_finite (.of_finite : Integrable (fun σ : ι → Bool ↦
    exp (lam * ∑ i, labelSign (σ i) * w t i) + exp (-lam * ∑ i, labelSign (σ i) * w t i)) _)
    fun σ ↦ ?_).trans ?_
  · rcases abs_choice (∑ i, labelSign (σ i) * w t i) with h | h
    · simp only [h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · simp only [h, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  · rw [integral_add .of_finite .of_finite]
    linarith

variable {Z : Type*} [MeasurableSpace Z] {f : T → ι → Z → ℝ}

/-- The exponential of the largest sum of bounded functions is integrable. -/
private theorem integrable_exp_iSup_abs_sum_mul [Countable T] [Nonempty T] (μ : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (μ i)] {g : T → ι → Z → ℝ} (hgm : ∀ t i, Measurable (g t i))
    {B : ι → ℝ} (hg : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |g t i x| ≤ B i) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun z ↦ exp (lam * ⨆ t, |∑ i, g t i (z i)|)) (Measure.pi μ) := by
  have hm : Measurable fun z : ι → Z ↦ ⨆ t, |∑ i, g t i (z i)| :=
    .iSup fun t ↦ by have := hgm t; fun_prop
  refine .of_mem_Icc 0 (exp (lam * ∑ i, B i)) (hm.const_mul lam).exp.aemeasurable
    ((Measure.ae_pi_of_ae hg).mono fun z hz ↦ ⟨(exp_pos _).le, ?_⟩)
  refine exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun t ↦ ?_) hlam)
  exact Finset.abs_sum_le_sum_of_abs_le _ fun i _ ↦ hz i t

/-- **The exponential moment of the largest deviation**, by symmetrization: if `|f t i| ≤ B i`, then
`𝔼 exp (lam ⨆ t, |∑ i, (f t i (z i) - 𝔼 f t i)|)` is at most `2 exp (2 lam ^ 2 ∑ i, B i ^ 2)` times
the mean number of different vectors `(f t i (z i))_i`. -/
theorem lintegral_exp_iSup_abs_sum_sub_integral_le [Countable T] [Nonempty T] (μ : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i)) {B : ι → ℝ}
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ B i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ z, ENNReal.ofReal (exp (lam * ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)|)) ∂Measure.pi μ ≤
      (∫⁻ z, ((range fun t i ↦ f t i (z i)).encard : ℝ≥0∞) ∂Measure.pi μ) *
        ENNReal.ofReal (2 * exp (2 * lam ^ 2 * ∑ i, B i ^ 2)) := by
  classical
  have hae := Measure.ae_pi_of_ae hf
  have hint (σ : ι → Bool) : Integrable
      (fun z ↦ exp (lam * (2 * ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|))) (Measure.pi μ) := by
    simp only [← mul_assoc lam]
    refine integrable_exp_iSup_abs_sum_mul μ (g := fun t i x ↦ labelSign (σ i) * f t i x)
      (fun t i ↦ (hfm t i).const_mul _) (B := B) (fun i ↦ (hf i).mono fun x hx t ↦ ?_)
      (mul_nonneg hlam zero_le_two)
    rw [abs_mul, abs_labelSign, one_mul]
    exact hx t
  have hcint : Integrable (fun z ↦ exp (lam * ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)|))
      (Measure.pi μ) := by
    refine integrable_exp_iSup_abs_sum_mul μ (g := fun t i x ↦ f t i x - ∫ x, f t i x ∂μ i)
      (fun t i ↦ (hfm t i).sub_const _) (B := fun i ↦ B i + B i)
      (fun i ↦ (hf i).mono fun x hx t ↦ (abs_sub _ _).trans (add_le_add (hx t) ?_)) hlam
    have h := norm_integral_le_of_norm_le_const (μ := μ i) (f := f t i) (C := B i)
      ((hf i).mono fun x hx ↦ hx t)
    simpa using h
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ exp (lam * x) :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ lam)
  have hmono : Monotone fun x : ℝ ↦ exp (lam * x) := fun x x' h ↦
    exp_le_exp.2 (mul_le_mul_of_nonneg_left h hlam)
  have hsym := integral_comp_iSup_abs_sum_sub_integral_le μ hfm (F := fun i _ ↦ B i)
    (fun i ↦ integrable_const _) hf hconv hmono hint
  have hQ := integral_pi_uniformOn_bool (ι := ι) fun σ ↦
    ∫ z, exp (lam * (2 * ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|)) ∂Measure.pi μ
  rw [smul_eq_mul] at hQ
  rw [← ofReal_integral_eq_lintegral_ofReal hcint (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  refine (ENNReal.ofReal_le_ofReal (hsym.trans_eq hQ.symm)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal .of_finite
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (exp_pos _).le)]
  simp only [ofReal_integral_eq_lintegral_ofReal (hint _) (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  rw [lintegral_lintegral_swap, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  · refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
    have h := lintegral_exp_iSup_abs_sum_labelSign_mul_le (fun t i ↦ f t i (z i))
      (V := ∑ i, B i ^ 2) (fun t ↦ Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 ((hz i t).trans
        (le_abs_self _))) (mul_nonneg hlam zero_le_two)
    simp only [← mul_assoc lam]
    refine h.trans_eq ?_
    congr 4
    ring
  · refine (measurable_from_prod_countable_right fun σ ↦ ?_).aemeasurable
    have : Measurable fun z : ι → Z ↦ ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)| :=
      .iSup fun t ↦ by have := hfm t; fun_prop
    exact (by fun_prop : Measurable fun z : ι → Z ↦ ENNReal.ofReal
      (exp (lam * (2 * ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|))))

/-- **The Vapnik–Chervonenkis inequality for functions** with values in `[a i, b i]`: the largest
deviation is at least `y` with probability at most `2 exp (-y ^ 2 / (2 ∑ i, (b i - a i) ^ 2))` times
the mean number of different vectors `(f t i (z i))_i`. -/
theorem measure_le_iSup_abs_sum_sub_integral_le [Countable T] [Nonempty T] (μ : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i)) {a b : ι → ℝ}
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, f t i x ∈ Icc (a i) (b i)) {y : ℝ} (hy : 0 ≤ y) :
    Measure.pi μ {z | y ≤ ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)|} ≤
      (∫⁻ z, ((range fun t i ↦ f t i (z i)).encard : ℝ≥0∞) ∂Measure.pi μ) *
        ENNReal.ofReal (2 * exp (-(y ^ 2 / (2 * ∑ i, (b i - a i) ^ 2)))) := by
  set V := ∑ i, (b i - a i) ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- the centres of the intervals do not change the deviations or the number of values
  have hfi (t : T) (i : ι) : Integrable (f t i) (μ i) := .of_mem_Icc (a i) (b i)
    (hfm t i).aemeasurable ((hf i).mono fun x hx ↦ hx t)
  have hgf (t : T) (i : ι) (x : Z) : (f t i x - (a i + b i) / 2) -
      ∫ x, (f t i x - (a i + b i) / 2) ∂μ i = f t i x - ∫ x, f t i x ∂μ i := by
    rw [integral_sub (hfi t i) (integrable_const _)]
    simp
  have hN (z : ι → Z) : (range fun t i ↦ f t i (z i) - (a i + b i) / 2).encard =
      (range fun t i ↦ f t i (z i)).encard := by
    have h : (range fun t i ↦ f t i (z i) - (a i + b i) / 2) =
        (fun v i ↦ v i - (a i + b i) / 2) '' range fun t i ↦ f t i (z i) := by
      rw [← range_comp]
      rfl
    rw [h]
    exact Function.Injective.encard_image (fun v v' h ↦ funext fun i ↦
      sub_left_injective (congrFun h i)) _
  have h := lintegral_exp_iSup_abs_sum_sub_integral_le μ
    (f := fun t i x ↦ f t i x - (a i + b i) / 2) (fun t i ↦ (hfm t i).sub_const _)
    (B := fun i ↦ (b i - a i) / 2) (fun i ↦ (hf i).mono fun x hx t ↦
      abs_le.2 ⟨by linarith [(hx t).1], by linarith [(hx t).2]⟩) (lam := y / V) (by positivity)
  simp only [hgf, hN] at h
  have hm : Measurable fun z : ι → Z ↦ ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| :=
    .iSup fun t ↦ by have := hfm t; fun_prop
  refine (measure_le_mul_ofReal_exp_neg (a := y / V * y)
    (hm.const_mul (y / V)).exp.ennreal_ofReal.aemeasurable (by positivity) h
    (ae_of_all _ fun z hz ↦ ENNReal.ofReal_le_ofReal
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left hz (by positivity))))).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  simp only [div_pow, ← Finset.sum_div, ← hV]
  congr 4
  rcases eq_or_ne V 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

section Sets

variable {X : Type*} {C : Set (Set X)}

/-- On a sample `z`, the indicators of the sets in `C` have as many different value vectors as there
are traces `z ⁻¹' A`. -/
theorem encard_range_indicator {κ : Type*} (z : κ → X) :
    (range fun (A : C) i ↦ A.val.indicator (1 : X → ℝ) (z i)).encard =
      ((fun A : Set X ↦ z ⁻¹' A) '' C).encard := by
  have h : (range fun (A : C) i ↦ A.val.indicator (1 : X → ℝ) (z i)) =
      (fun (s : Set κ) ↦ s.indicator (1 : κ → ℝ)) '' ((fun A : Set X ↦ z ⁻¹' A) '' C) := by
    ext v
    simp only [mem_range, mem_image, Subtype.exists, exists_prop, exists_exists_and_eq_and]
    rfl
  rw [h]
  refine Function.Injective.encard_image (fun s s' h ↦ ?_) _
  ext i
  have h1 := congrFun h i
  by_cases h2 : i ∈ s <;> by_cases h3 : i ∈ s' <;> simp [h2, h3] at h1 ⊢

variable [MeasurableSpace X]

/-- The number of points of a sample in a measurable set, by the empirical measure. -/
theorem sum_indicator_eq_card_mul_empiricalFiniteMeasure (z : ι → X) {A : Set X}
    (hA : MeasurableSet A) :
    ∑ i, A.indicator (1 : X → ℝ) (z i) =
      (Fintype.card ι : ℝ) * (Probability.empiricalFiniteMeasure z : Measure X).real A := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · rw [measureReal_def, empiricalFiniteMeasure_apply_toReal z hA,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- **The Vapnik–Chervonenkis inequality**: for `n` independent points with law `μ`, the largest
deviation of the empirical measure on a countable class `C` of sets is at least `ε` with probability
at most `2 exp (-n ε ^ 2 / 2)` times the mean number of traces of `C` on the sample. -/
theorem measure_le_iSup_abs_measureReal_empirical_sub_le [Nonempty ι] (μ : Measure X)
    [IsProbabilityMeasure μ] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : ι ↦ μ) {z | ε ≤ ⨆ A : C,
        |(Probability.empiricalFiniteMeasure z : Measure X).real A - μ.real A|} ≤
      (∫⁻ z : ι → X, (((fun A : Set X ↦ z ⁻¹' A) '' C).encard : ℝ≥0∞) ∂Measure.pi fun _ ↦ μ) *
        ENNReal.ofReal (2 * exp (-(Fintype.card ι * ε ^ 2 / 2))) := by
  have := hC.to_subtype
  have := hne.to_subtype
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := measure_le_iSup_abs_sum_sub_integral_le (fun _ : ι ↦ μ)
    (f := fun (A : C) _ ↦ A.val.indicator 1)
    (fun A _ ↦ measurable_one.indicator (hm A.val A.property)) (a := fun _ ↦ 0) (b := fun _ ↦ 1)
    (fun _ ↦ ae_of_all _ fun x A ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) x,
      indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩) (y := Fintype.card ι * ε) (by positivity)
  simp only [encard_range_indicator, Finset.sum_sub_distrib] at h
  have h1 (z : ι → X) : (⨆ A : C, |∑ i, A.val.indicator (1 : X → ℝ) (z i) -
      ∑ _i : ι, ∫ x, A.val.indicator (1 : X → ℝ) x ∂μ|) = Fintype.card ι * ⨆ A : C,
        |(Probability.empiricalFiniteMeasure z : Measure X).real A - μ.real A| := by
    rw [Real.mul_iSup_of_nonneg hn.le]
    refine iSup_congr fun A ↦ ?_
    rw [sum_indicator_eq_card_mul_empiricalFiniteMeasure z (hm A.val A.property),
      integral_indicator_one (hm A.val A.property), ← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_sub]
  simp only [h1, mul_le_mul_iff_right₀ hn] at h
  refine h.trans_eq ?_
  congr 4
  simp
  field_simp

/-- **The Vapnik–Chervonenkis inequality and the VC dimension**: if the countable class `C` has VC
dimension at most `d ≤ n`, then the largest deviation of the empirical measure of `n` points is at
least `ε` with probability at most `2 (e n / d) ^ d exp (-n ε ^ 2 / 2)`. -/
theorem measure_le_iSup_abs_measureReal_empirical_sub_le_of_vcDimSet_le [Nonempty ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (hC : C.Countable) (hne : C.Nonempty)
    (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) (hd : d ≤ Fintype.card ι)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : ι ↦ μ) {z | ε ≤ ⨆ A : C,
        |(Probability.empiricalFiniteMeasure z : Measure X).real A - μ.real A|} ≤
      ENNReal.ofReal (2 * (exp 1 / d * Fintype.card ι) ^ d *
        exp (-(Fintype.card ι * ε ^ 2 / 2))) := by
  refine (measure_le_iSup_abs_measureReal_empirical_sub_le μ hC hne hm hε).trans ?_
  rw [mul_comm (2 : ℝ) ((_ : ℝ) ^ d), mul_assoc,
    ENNReal.ofReal_mul (p := (exp 1 / d * Fintype.card ι) ^ d) (by positivity)]
  refine mul_le_mul_left ((lintegral_mono fun z ↦
    encard_image_preimage_le_of_vcDimSet_le hvc hd z).trans_eq ?_) _
  simp

end Sets

/-- **A step of the hint in the book is false.** The hint bounds the probability that two empirical
measures of `n` points differ by `ε` on a class `C` by `2 𝔼 N exp (-2 n ε ^ 2)`, where `N` is the
number of traces on both samples. For one set of probability `1 / 2`, one point and `ε = 1`, the
probability is `1 / 2` and the bound is `2 exp (-2) < 0.28`. -/
theorem two_mul_exp_neg_two_lt_measureReal_abs_indicator_sub :
    2 * exp (-2) < ((uniformOn (univ : Set Bool)).prod (uniformOn (univ : Set Bool))).real
      {p | 1 ≤ |({true} : Set Bool).indicator (1 : Bool → ℝ) p.1 -
        ({true} : Set Bool).indicator (1 : Bool → ℝ) p.2|} := by
  have h : {p : Bool × Bool | 1 ≤ |({true} : Set Bool).indicator (1 : Bool → ℝ) p.1 -
      ({true} : Set Bool).indicator (1 : Bool → ℝ) p.2|} =
        ({true} ×ˢ {false}) ∪ ({false} ×ˢ {true}) := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  have hb (b : Bool) : (uniformOn (univ : Set Bool)).real {b} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
    simp
  rw [h, measureReal_union (by simp) (by measurability), measureReal_prod_prod,
    measureReal_prod_prod]
  simp only [hb]
  have h1 := exp_one_gt_d9
  have h2 : exp (-2) = (exp 1 * exp 1)⁻¹ := by
    rw [← exp_add, ← exp_neg]
    norm_num
  rw [h2, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

end ProbabilityTheory
