/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSwapCoords
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralExpMarkov
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralISupRange
import LeanMachineLearning.ForMathlib.Probability.Concentration.VapnikChervonenkis
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Exp.Jensen
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments

/-!
# Relative deviations of empirical sums

Let `S t = ∑ i, f t i (z i)` for independent `z i` and functions `f t i` with values in `[0, 1]`.
The variance of `S t` is at most its mean. So the deviation of `S t` should be compared with the
square root of the mean. This file bounds the exponential moment of the supremum over `t` of
`(S t - 𝔼 S t) ^ 2 / (S t + 𝔼 S t)`.

The function `x ↦ (x - a) ^ 2 / (x + a)` is convex on `[0, ∞)`. So the mean `𝔼 S t` can be replaced
by the sum for an independent second sample. If the two samples are exchanged at random indices,
then the sum of the two sums does not change, and their difference is a signed sum with the
variance proxy `∑ i, (f t i (z i) - f t i (z' i)) ^ 2`, which is at most the sum of the two sums.

One bound for the symmetric denominator gives the inequalities for both relative deviations
`(P A - Pₙ A) / √(P A)` and `(Pₙ A - P A) / √(Pₙ A)`.

## Main results

* `ProbabilityTheory.lintegral_iSup_exp_sq_sum_sub_div_le`: the exponential moment.
* `ProbabilityTheory.measure_le_iSup_le_of_le_sqrt_sq_sub_div_add`: the tail bound for functions.
* `ProbabilityTheory.measure_le_iSup_abs_sub_div_sqrt_add_le`,
  `ProbabilityTheory.measure_le_iSup_sub_div_sqrt_measureReal_le`,
  `ProbabilityTheory.measure_le_iSup_sub_div_sqrt_empirical_le`: the tail bounds for sets.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 12.3 and 12.4, there with the constant `2` in place of `√2`.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {T ι : Type*} [Fintype ι]

/-- The supporting line of the convex function `x ↦ (x - a) ^ 2 / (x + a)`. -/
private theorem linear_le_sq_sub_div_add {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (r : ℝ) :
    2 * r * (x - a) - r ^ 2 * (x + a) ≤ (x - a) ^ 2 / (x + a) := by
  rcases (add_nonneg hx ha).eq_or_lt with h | h
  · have h1 : x = 0 := by linarith
    have h2 : a = 0 := by linarith
    simp [h1, h2]
  · rw [le_div_iff₀ h]
    nlinarith [sq_nonneg (x - a - r * (x + a))]

/-- The difference of two nonnegative numbers relative to the larger one. -/
private theorem sub_div_sqrt_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) / √p ≤ √(2 * ((p - q) ^ 2 / (p + q))) := by
  rcases le_or_gt p q with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sqrt_nonneg _)).trans (sqrt_nonneg _)
  have hp0 : 0 < p := hq.trans_lt h
  refine le_sqrt_of_sq_le ?_
  rw [div_pow, sq_sqrt hp, ← mul_div_assoc, div_le_div_iff₀ hp0 (by positivity)]
  nlinarith [sq_nonneg (p - q)]

/-- **Jensen's inequality for the relative deviation.** -/
private theorem exp_mul_sq_sub_div_add_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hX : Integrable X P)
    (hX0 : 0 ≤ᵐ[P] X) :
    ENNReal.ofReal (exp (c * ((a - ∫ ω, X ω ∂P) ^ 2 / (a + ∫ ω, X ω ∂P)))) ≤
      ∫⁻ ω, ENNReal.ofReal (exp (c * ((a - X ω) ^ 2 / (a + X ω)))) ∂P := by
  set m := ∫ ω, X ω ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hX0
  set r := (m - a) / (m + a) with hr
  have hmr : (a - m) ^ 2 / (a + m) = 2 * r * (m - a) - r ^ 2 * (m + a) := by
    rcases (add_nonneg hm0 ha).eq_or_lt with h | h
    · simp [hr, ← h, add_comm a m]
    · rw [hr, add_comm a m]
      field_simp
      ring
  have hL : Integrable (fun ω ↦ 2 * r * (X ω - a) - r ^ 2 * (X ω + a)) P := by fun_prop
  have hLm : ∫ ω, (2 * r * (X ω - a) - r ^ 2 * (X ω + a)) ∂P = (a - m) ^ 2 / (a + m) := by
    rw [hmr, integral_sub (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
      integral_sub hX (by fun_prop), integral_add hX (by fun_prop)]
    simp [hm]
  have hJ := ofReal_mul_exp_integral_mul_div_le_lintegral (μ := P)
    (g := fun _ ↦ 1) (f := fun ω ↦ c * (2 * r * (X ω - a) - r ^ 2 * (X ω + a)))
    (ae_of_all _ fun _ ↦ zero_le_one) (by simpa using hL.const_mul c)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul, div_one,
    integral_const_mul, hLm] at hJ
  refine hJ.trans (lintegral_mono_ae (hX0.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc))))
  rw [sub_sq_comm a, add_comm a]
  exact linear_le_sq_sub_div_add ha hω r

/-- **Two samples with random exchanges**: the self-normalized difference of the sums has a
bounded exponential moment. -/
private theorem lintegral_exp_sq_sum_sub_div_le {u v : ι → ℝ} (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (hc2 : 2 * c < 1) :
    ∫⁻ σ : ι → Bool, ENNReal.ofReal (exp (c *
      (((∑ i, if σ i then u i else v i) - ∑ i, if σ i then v i else u i) ^ 2 /
        ((∑ i, if σ i then u i else v i) + ∑ i, if σ i then v i else u i))))
      ∂(Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)) ≤
      ENNReal.ofReal ((1 - 2 * c) ^ (-1 / 2 : ℝ)) := by
  set s := ∑ i, (u i + v i) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ add_nonneg (hu i).1 (hv i).1
  have hsq : ∑ i, (u i - v i) ^ 2 ≤ s := Finset.sum_le_sum fun i _ ↦ by
    nlinarith [(hu i).1, (hu i).2, (hv i).1, (hv i).2, mul_nonneg (hu i).1 (hv i).1]
  have hsub := (hasSubgaussianMGF_sum_labelSign_mul fun i ↦ u i - v i).mono
    (Real.toNNReal_le_toNNReal hsq)
  have hcs : 2 * ((s.toNNReal : ℝ≥0) : ℝ) * (c / s) ≤ 2 * c := by
    rw [coe_toNNReal s hs0]
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hc
    · exact le_of_eq (by field_simp)
  have hpt (σ : ι → Bool) : c *
      (((∑ i, if σ i then u i else v i) - ∑ i, if σ i then v i else u i) ^ 2 /
        ((∑ i, if σ i then u i else v i) + ∑ i, if σ i then v i else u i)) =
      c / s * (∑ i, labelSign (σ i) * (u i - v i)) ^ 2 := by
    have h1 : (∑ i, if σ i then u i else v i) - (∑ i, if σ i then v i else u i) =
        ∑ i, labelSign (σ i) * (u i - v i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp
    have h2 : (∑ i, if σ i then u i else v i) + (∑ i, if σ i then v i else u i) = s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp [add_comm]
    rw [h1, h2]
    ring
  simp only [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsub.integrable_exp_mul_sq (hcs.trans_lt hc2))
    (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((hsub.integral_exp_mul_sq_le (div_nonneg hc hs0)
    (hcs.trans_lt hc2)).trans ?_)
  exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

variable {Z : Type*} [MeasurableSpace Z] {f : T → ι → Z → ℝ}

/-- **The exponential moment of relative deviations**: for `f t i` with values in `[0, 1]`, sums
`S t = ∑ i, f t i (z i)` and `2 c < 1`, the mean of `⨆ t, exp (c (S t - 𝔼 S t) ^ 2 / (S t + 𝔼 S t))`
is at most `(1 - 2 c) ^ (-1 / 2)` times the mean number of different value vectors on two
independent samples. -/
theorem lintegral_iSup_exp_sq_sum_sub_div_le [Countable T] (μ : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, f t i x ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (hc2 : 2 * c < 1) :
    ∫⁻ z, ⨆ t, ENNReal.ofReal (exp (c *
      ((∑ i, f t i (z i) - ∑ i, ∫ x, f t i x ∂μ i) ^ 2 /
        (∑ i, f t i (z i) + ∑ i, ∫ x, f t i x ∂μ i)))) ∂Measure.pi μ ≤
      (∫⁻ p, ((range fun t ↦ ((fun i ↦ f t i (p.1 i)), fun i ↦ f t i (p.2 i))).encard : ℝ≥0∞)
        ∂(Measure.pi μ).prod (Measure.pi μ)) * ENNReal.ofReal ((1 - 2 * c) ^ (-1 / 2 : ℝ)) := by
  have hae := Measure.ae_pi_of_ae hf
  set g : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (exp (c *
    ((∑ i, q.1 i - ∑ i, q.2 i) ^ 2 / (∑ i, q.1 i + ∑ i, q.2 i)))) with hg
  have hgm : Measurable g := by fun_prop
  set H : (ι → Z) × (ι → Z) → ℝ≥0∞ :=
    fun p ↦ ⨆ t, g ((fun i ↦ f t i (p.1 i)), fun i ↦ f t i (p.2 i)) with hH
  have hHm : Measurable H := .iSup fun t ↦ hgm.comp (by fun_prop)
  have hmean (t : T) : ∫ z, ∑ i, f t i (z i) ∂Measure.pi μ = ∑ i, ∫ x, f t i x ∂μ i := by
    have hi (i : ι) : Integrable (f t i) (μ i) := .of_bound (hfm t i).aestronglyMeasurable 1
      ((hf i).mono fun x hx ↦ abs_le.2 ⟨by linarith [(hx t).1], (hx t).2⟩)
    rw [integral_finsetSum _ fun i _ ↦ integrable_comp_eval (hi i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_comp_eval (hi i).aestronglyMeasurable
  have hX (t : T) : Integrable (fun z : ι → Z ↦ ∑ i, f t i (z i)) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_eval
      (.of_bound (hfm t i).aestronglyMeasurable 1
        ((hf i).mono fun x hx ↦ abs_le.2 ⟨by linarith [(hx t).1], (hx t).2⟩))
  have hC : ENNReal.ofReal ((1 - 2 * c) ^ (-1 / 2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (rpow_pos_of_pos (by linarith) _)).ne'
  calc _ ≤ ∫⁻ z, ∫⁻ z', H (z, z') ∂Measure.pi μ ∂Measure.pi μ := by
        refine lintegral_mono_ae (hae.mono fun z hz ↦ iSup_le fun t ↦ ?_)
        rw [← hmean t]
        refine (exp_mul_sq_sub_div_add_le_integral (Finset.sum_nonneg fun i _ ↦ (hz i t).1) hc
          (hX t) (hae.mono fun z' hz' ↦ Finset.sum_nonneg fun i _ ↦ (hz' i t).1)).trans ?_
        exact lintegral_mono fun z' ↦
          le_iSup (fun t ↦ g ((fun i ↦ f t i (z i)), fun i ↦ f t i (z' i))) t
    _ = ∫⁻ p, H p ∂(Measure.pi μ).prod (Measure.pi μ) := (lintegral_prod _ hHm.aemeasurable).symm
    _ = ∫⁻ p, ∫⁻ σ, H (swapCoords σ p) ∂(Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool))
          ∂(Measure.pi μ).prod (Measure.pi μ) := (lintegral_lintegral_swapCoords μ hHm _).symm
    _ ≤ ∫⁻ p, ((range fun t ↦ ((fun i ↦ f t i (p.1 i)), fun i ↦ f t i (p.2 i))).encard : ℝ≥0∞) *
          ENNReal.ofReal ((1 - 2 * c) ^ (-1 / 2 : ℝ)) ∂(Measure.pi μ).prod (Measure.pi μ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
          Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
        refine le_trans (le_of_eq ?_) (lintegral_iSup_comp_le_encard_range_mul
          (Q := Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool))
          (fun t ↦ ((fun i ↦ f t i (p.1 i)), fun i ↦ f t i (p.2 i)))
          (g := fun q σ ↦ g ((fun i ↦ if σ i then q.1 i else q.2 i),
            fun i ↦ if σ i then q.2 i else q.1 i))
          (fun t ↦ (measurable_of_finite _).aemeasurable) hC fun t ↦ ?_)
        · simp only [hH, swapCoords_fst, swapCoords_snd, apply_ite]
        · exact lintegral_exp_sq_sum_sub_div_le (fun i ↦ hp1 i t) (fun i ↦ hp2 i t) hc hc2
    _ = _ := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

/-- **Relative deviations of a class of functions** with values in `[0, 1]`: if `G t` is at most
`√(k (S t - 𝔼 S t) ^ 2 / (S t + 𝔼 S t))`, then the supremum of `G t` is at least `y` with
probability at most `√2 exp (-y ^ 2 / (4 k))` times the mean number of different value vectors on
two samples. -/
theorem measure_le_iSup_le_of_le_sqrt_sq_sub_div_add [Countable T] [Nonempty T] (μ : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, f t i x ∈ Icc (0 : ℝ) 1) {G : T → (ι → Z) → ℝ} {k y : ℝ}
    (hk : 0 < k) (hy : 0 ≤ y)
    (hG : ∀ᵐ z ∂Measure.pi μ, ∀ t, G t z ≤ √(k * ((∑ i, f t i (z i) - ∑ i, ∫ x, f t i x ∂μ i) ^ 2 /
        (∑ i, f t i (z i) + ∑ i, ∫ x, f t i x ∂μ i)))) :
    Measure.pi μ {z | y ≤ ⨆ t, G t z} ≤
      (∫⁻ p, ((range fun t ↦ ((fun i ↦ f t i (p.1 i)), fun i ↦ f t i (p.2 i))).encard : ℝ≥0∞)
        ∂(Measure.pi μ).prod (Measure.pi μ)) * ENNReal.ofReal (√2 * exp (-(y ^ 2 / (4 * k)))) := by
  have hm := lintegral_iSup_exp_sq_sum_sub_div_le μ hfm hf (c := 1 / 4) (by norm_num) (by norm_num)
  set R : T → (ι → Z) → ℝ := fun t z ↦ (∑ i, f t i (z i) - ∑ i, ∫ x, f t i x ∂μ i) ^ 2 /
        (∑ i, f t i (z i) + ∑ i, ∫ x, f t i x ∂μ i) with hR
  have h2 : ((1 : ℝ) - 2 * (1 / 4)) ^ (-1 / 2 : ℝ) = √2 := by
    rw [sqrt_eq_rpow, show (1 : ℝ) - 2 * (1 / 4) = 2⁻¹ by norm_num, inv_rpow zero_le_two,
      ← rpow_neg zero_le_two]
    norm_num
  rw [h2] at hm
  refine (measure_le_mul_ofReal_exp_neg (a := 1 / 4 * (y ^ 2 / k)) (AEMeasurable.iSup fun t ↦
    (by fun_prop : Measurable fun z ↦ ENNReal.ofReal (exp (1 / 4 * R t z))).aemeasurable)
      (sqrt_nonneg 2) hm ?_).trans_eq ?_
  · filter_upwards [hG, Measure.ae_pi_of_ae hf] with z hz hz1 hy'
    have hR0 (t : T) : 0 ≤ R t z := div_nonneg (sq_nonneg _) (add_nonneg
      (Finset.sum_nonneg fun i _ ↦ (hz1 i t).1) (Finset.sum_nonneg fun i _ ↦
        integral_nonneg_of_ae ((hf i).mono fun x hx ↦ (hx t).1)))
    refine ofReal_exp_le_iSup_ofReal_exp fun L hL ↦ ?_
    have hL0 : 0 ≤ L := (mul_nonneg (by norm_num) (hR0 (Classical.arbitrary T))).trans (hL _)
    have h4 : y ≤ √(k * (4 * L)) := hy'.trans (ciSup_le fun t ↦ (hz t).trans
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [hL t]) hk.le)))
    have h5 := (div_le_iff₀' hk).2 ((le_sqrt hy (by positivity)).1 h4)
    linarith
  · congr 4
    field_simp

section Sets

variable {X : Type*} {C : Set (Set X)}

/-- The number of pairs of value vectors on two samples is the number of traces on the joint
sample. -/
private theorem encard_range_indicator_prod {κ : Type*} (p : (κ → X) × (κ → X)) :
    (range fun A : C ↦ ((fun i ↦ A.val.indicator (1 : X → ℝ) (p.1 i)),
      fun i ↦ A.val.indicator (1 : X → ℝ) (p.2 i))).encard =
      ((fun A : Set X ↦ Sum.elim p.1 p.2 ⁻¹' A) '' C).encard := by
  rw [← encard_range_indicator, ← (Equiv.sumArrowEquivProdArrow κ κ ℝ).injective.encard_image,
    ← range_comp]
  rfl

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The tail bound for a function `φ` of the two masses of a set that is at most the symmetric
relative deviation. -/
private theorem measure_le_iSup_relative_le [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ p q, 0 ≤ p → 0 ≤ q → φ p q ≤ √(2 * ((q - p) ^ 2 / (q + p)))) :
    Measure.pi (fun _ : ι ↦ μ) {z | ε ≤ ⨆ A : C,
        φ (μ.real A) ((Probability.empiricalFiniteMeasure z : Measure X).real A)} ≤
      (∫⁻ p : (ι → X) × (ι → X), (((fun A : Set X ↦ Sum.elim p.1 p.2 ⁻¹' A) '' C).encard : ℝ≥0∞)
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) *
        ENNReal.ofReal (√2 * exp (-(Fintype.card ι * ε ^ 2 / 8))) := by
  have := hC.to_subtype
  have := hne.to_subtype
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := measure_le_iSup_le_of_le_sqrt_sq_sub_div_add (fun _ : ι ↦ μ)
    (f := fun (A : C) _ ↦ A.val.indicator 1)
    (fun A _ ↦ measurable_one.indicator (hm A.val A.property))
    (fun _ ↦ ae_of_all _ fun x A ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) x,
      indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩)
    (G := fun A z ↦ φ (μ.real A) ((Probability.empiricalFiniteMeasure z : Measure X).real A))
    (k := 2 / Fintype.card ι) (y := ε) (by positivity) hε (ae_of_all _ fun z A ↦ ?_)
  · simp only [encard_range_indicator_prod] at h
    refine h.trans_eq ?_
    congr 4
    field_simp
    ring
  · refine (hφ _ _ measureReal_nonneg measureReal_nonneg).trans_eq ?_
    rw [sum_indicator_eq_card_mul_empiricalFiniteMeasure z (hm A.val A.property),
      integral_indicator_one (hm A.val A.property)]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_sub, ← mul_add, mul_pow]
    congr 1
    rcases eq_or_ne ((Probability.empiricalFiniteMeasure z : Measure X).real A + μ.real A) 0
      with h0 | h0
    · rw [h0]
      simp
    · field_simp

/-- **Relative deviations, symmetric form**: for the empirical measure `Pₙ` of `n` independent
points with law `P`, the supremum over `A ∈ C` of `|Pₙ A - P A| / √((Pₙ A + P A) / 2)` is at least
`ε` with probability at most `√2 exp (-n ε ^ 2 / 8)` times the mean number of traces of `C` on `2 n`
points. -/
theorem measure_le_iSup_abs_sub_div_sqrt_add_le [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : ι ↦ μ) {z | ε ≤ ⨆ A : C,
        |(Probability.empiricalFiniteMeasure z : Measure X).real A - μ.real A| /
          √(((Probability.empiricalFiniteMeasure z : Measure X).real A + μ.real A) / 2)} ≤
      (∫⁻ p : (ι → X) × (ι → X), (((fun A : Set X ↦ Sum.elim p.1 p.2 ⁻¹' A) '' C).encard : ℝ≥0∞)
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) *
        ENNReal.ofReal (√2 * exp (-(Fintype.card ι * ε ^ 2 / 8))) := by
  refine measure_le_iSup_relative_le μ hC hne hm hε (φ := fun p q ↦ |q - p| / √((q + p) / 2))
    fun p q hp hq ↦ le_of_eq ?_
  rw [← sqrt_sq_eq_abs, ← sqrt_div (sq_nonneg _)]
  rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc]

/-- **The Vapnik–Chervonenkis inequality for the relative deviation** `(P A - Pₙ A) / √(P A)`
(Boucheron, Lugosi and Massart, Exercise 12.3). -/
theorem measure_le_iSup_sub_div_sqrt_measureReal_le [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : ι ↦ μ) {z | ε ≤ ⨆ A : C,
        (μ.real A - (Probability.empiricalFiniteMeasure z : Measure X).real A) / √(μ.real A)} ≤
      (∫⁻ p : (ι → X) × (ι → X), (((fun A : Set X ↦ Sum.elim p.1 p.2 ⁻¹' A) '' C).encard : ℝ≥0∞)
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) *
        ENNReal.ofReal (√2 * exp (-(Fintype.card ι * ε ^ 2 / 8))) :=
  measure_le_iSup_relative_le μ hC hne hm hε (φ := fun p q ↦ (p - q) / √p) fun p q hp hq ↦ by
    rw [sub_sq_comm, add_comm]
    exact sub_div_sqrt_le hp hq

/-- **The Vapnik–Chervonenkis inequality for the relative deviation** `(Pₙ A - P A) / √(Pₙ A)`
(Boucheron, Lugosi and Massart, Exercise 12.4). -/
theorem measure_le_iSup_sub_div_sqrt_empirical_le [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : ι ↦ μ) {z | ε ≤ ⨆ A : C,
        ((Probability.empiricalFiniteMeasure z : Measure X).real A - μ.real A) /
          √((Probability.empiricalFiniteMeasure z : Measure X).real A)} ≤
      (∫⁻ p : (ι → X) × (ι → X), (((fun A : Set X ↦ Sum.elim p.1 p.2 ⁻¹' A) '' C).encard : ℝ≥0∞)
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) *
        ENNReal.ofReal (√2 * exp (-(Fintype.card ι * ε ^ 2 / 8))) :=
  measure_le_iSup_relative_le μ hC hne hm hε (φ := fun p q ↦ (q - p) / √q) fun _ _ hp hq ↦
    sub_div_sqrt_le hq hp

end Sets

end ProbabilityTheory
