/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Changes of variables for one-dimensional Gaussians

Affine substitutions and exponential tilts of the real Gaussian law `gaussianReal`.

* **Tilt (Cameron–Martin in dimension one).** Tilting `N(0, 1)` by the density `exp (a g)` gives
  `exp (a² / 2) • N(a, 1)` (`ProbabilityTheory.gaussianReal_withDensity_exp_mul`). Equivalently,
  for `z ~ N(0, 1)` and `f` valued in any real normed space,
  `𝔼 f(z + a) = 𝔼 [exp(a z - a²/2) • f(z)]`
  (`ProbabilityTheory.integral_gaussianReal_add_const_eq_smul`).
* **Rescaling.** The substitution `t = √a z` turns a standard Gaussian expectation into a Lebesgue
  integral (`integral_gaussianReal_eq_sqrt_mul_integral`); this is the change of variable in
  Talagrand's proof of Lemma 4.1.2.
* **Centered rescaling.** `N(0, v)` is the image of `N(0, 1)` under `y ↦ √v * y`
  (`ProbabilityTheory.gaussianReal_zero_eq_map_sqrt_mul`).
* **Sign symmetry.** A centered Gaussian integral of `F (a z)` depends only on `|a|`
  (`ProbabilityTheory.integral_gaussianReal_abs_mul`), and a nondegenerate centered Gaussian gives
  the half-line `[0, ∞)` mass `1 / 2` (`ProbabilityTheory.gaussianReal_Ici_zero`).
* **Shifted odd functions.** If `ψ` is odd and positive on `(0, ∞)`, then `𝔼 ψ (h + m) > 0` for
  `h ~ N(0, v)` and `m > 0` (`ProbabilityTheory.integral_comp_add_gaussianReal_pos_of_odd`).
* The standard Gaussian charges every nonempty open set (an `IsOpenPosMeasure` instance).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Exponential tilt and shift -/

/-- The pointwise density identity behind exponential tilting: completing the square. -/
theorem gaussianPDF_zero_one_mul_exp (a x : ℝ) :
    gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (a * x)) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * gaussianPDF a 1 x := by
  simp only [gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have he : a * x + (-(x - 0) ^ 2 / (2 * (1 : ℝ))) =
      a ^ 2 / 2 + (-(x - a) ^ 2 / (2 * (1 : ℝ))) := by ring
  simp only [NNReal.coe_one, mul_one] at *
  calc
    _ = (√(2 * Real.pi))⁻¹ * Real.exp (a * x + (-(x - 0) ^ 2 / 2)) := by
        rw [Real.exp_add]; ring
    _ = (√(2 * Real.pi))⁻¹ * Real.exp (a ^ 2 / 2 + (-(x - a) ^ 2 / 2)) := by rw [he]
    _ = _ := by rw [Real.exp_add]; ring

/-- Exponential tilting of a standard Gaussian, before normalizing: the resulting
measure has mean `a` and total mass `exp (a²/2)`. -/
theorem gaussianReal_withDensity_exp_mul (a : ℝ) :
    (gaussianReal 0 1).withDensity (fun g => ENNReal.ofReal (Real.exp (a * g))) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) • gaussianReal a 1 := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : NNReal) ≠ 0),
    gaussianReal_of_var_ne_zero a (one_ne_zero : (1 : NNReal) ≠ 0)]
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hs,
    smul_eq_mul, ← lintegral_const_mul _ (by fun_prop : Measurable (gaussianPDF a 1))]
  exact setLIntegral_congr_fun hs fun x _ => gaussianPDF_zero_one_mul_exp a x

/-- **Gaussian shift as a change of density:** `𝔼 f(z + a) = 𝔼 [e^{a z - a²/2} • f(z)]` for
`z ~ N(0, 1)`, for `f` valued in any real normed space. Proved from the tilt
`gaussianReal_withDensity_exp_mul`, since `z + a ~ N(a, 1)`. -/
theorem integral_gaussianReal_add_const_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) (a : ℝ) :
    ∫ z, f (z + a) ∂(gaussianReal 0 1) =
      ∫ u, Real.exp (a * u - a ^ 2 / 2) • f u ∂(gaussianReal 0 1) := by
  have hN : gaussianReal a 1 = ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) •
      (gaussianReal 0 1).withDensity (fun g => ENNReal.ofReal (Real.exp (a * g))) := by
    rw [gaussianReal_withDensity_exp_mul, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]
  rw [← (measurableEmbedding_addRight a).integral_map f, gaussianReal_map_add_const, zero_add, hN,
    integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_smul, ← Real.exp_add]
  ring_nf

/-- **Gaussian shift as a change of density:** `𝔼 f(z + a) = 𝔼 [f(z) e^{a z - a²/2}]` for
`z ~ N(0, 1)`. -/
theorem integral_gaussianReal_add_const_eq (f : ℝ → ℝ) (a : ℝ) :
    ∫ z, f (z + a) ∂(gaussianReal 0 1) =
      ∫ u, f u * Real.exp (a * u - a ^ 2 / 2) ∂(gaussianReal 0 1) := by
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using integral_gaussianReal_add_const_eq_smul f a

/-- Every nonempty open set has positive standard Gaussian measure. -/
instance : (gaussianReal 0 1).IsOpenPosMeasure :=
  ⟨fun _ hU hne h0 =>
    (hU.measure_pos volume hne).ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)⟩

/-! ### Sign symmetry -/

/-- A centered Gaussian integral of a function of a scaled variable depends only on
the absolute value of the scale. This holds for arbitrary variance and Banach-valued functions. -/
theorem integral_gaussianReal_abs_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : NNReal) (F : ℝ → E) (a : ℝ) :
    ∫ z : ℝ, F (|a| * z) ∂gaussianReal 0 v =
      ∫ z : ℝ, F (a * z) ∂gaussianReal 0 v := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
  · rw [abs_of_neg (lt_of_not_ge ha)]
    have hm : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 v) (gaussianReal 0 v) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    have h := hm.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (fun z => F (a * z))
    simpa only [neg_mul, mul_neg] using h

/-- **A nondegenerate centered Gaussian charges the nonnegative half-line with mass `1 / 2`.**
By sign symmetry `Iio 0` and `Ioi 0` have the same mass, and a single point is null. -/
theorem gaussianReal_Ici_zero {v : NNReal} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Ici 0) = 2⁻¹ := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hneg : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have hIio : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Ici 0) := by
    calc gaussianReal 0 v (Set.Iio 0)
        = ((gaussianReal 0 v).map (fun x : ℝ => -x)) (Set.Iio 0) := by rw [hneg]
      _ = gaussianReal 0 v (Set.Ioi 0) := by
        rw [Measure.map_apply measurable_neg measurableSet_Iio]
        congr 1
        ext x
        simp
      _ = gaussianReal 0 v (Set.Ici 0) := Ioi_ae_eq_Ici.measure_eq
  have h1 : gaussianReal 0 v (Set.Ici 0) + gaussianReal 0 v (Set.Ici 0) = 1 := by
    nth_rewrite 2 [← hIio]
    rw [← Set.compl_Ici, measure_add_measure_compl measurableSet_Ici, measure_univ]
  rw [← two_mul] at h1
  calc gaussianReal 0 v (Set.Ici 0)
      = 2⁻¹ * (2 * gaussianReal 0 v (Set.Ici 0)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = 2⁻¹ := by rw [h1, mul_one]

/-- **The mean of an odd function under a shifted centered Gaussian has the sign of the shift.** Let
`ψ` be odd and positive on `(0, ∞)`, let `h ~ N(0, v)` and `m > 0`. If `ψ (h + m)` is integrable,
then `𝔼 ψ (h + m) > 0`. The variance can be zero. -/
theorem integral_comp_add_gaussianReal_pos_of_odd {ψ : ℝ → ℝ} (hodd : ∀ x, ψ (-x) = -ψ x)
    (hpos : ∀ x, 0 < x → 0 < ψ x) {v : ℝ≥0} {m : ℝ} (hm : 0 < m)
    (hint : Integrable (fun h => ψ (h + m)) (gaussianReal 0 v)) :
    0 < ∫ h, ψ (h + m) ∂gaussianReal 0 v := by
  have he := (measurableEmbedding_addRight m).integral_map (μ := gaussianReal 0 v) ψ
  have hi := (measurableEmbedding_addRight m).integrable_map_iff (μ := gaussianReal 0 v) (g := ψ)
  rw [gaussianReal_map_add_const, zero_add] at he hi
  rw [← he]
  have hint' : Integrable ψ (gaussianReal m v) := hi.2 hint
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hpos m hm
  -- the density of `N(m, v)` is larger at `x` than at `-x`, for `x > 0`
  let p := gaussianPDFReal m v
  have hp : ∀ x, 0 < x → p (-x) < p x := fun x hx => by
    simp only [p, gaussianPDFReal]
    have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    gcongr _ * Real.exp (-?_ / _)
    nlinarith [mul_pos hx hm]
  have h1 : Integrable (fun x => p x * ψ x) := by
    rw [gaussianReal_of_var_ne_zero m hv] at hint'
    have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).1 hint'
    simpa only [toReal_gaussianPDF, smul_eq_mul] using this
  have h2 : Integrable (fun x => p (-x) * ψ x) := by
    simpa [hodd] using h1.comp_neg.neg
  have h3 : ∫ x, p (-x) * ψ x = -∫ x, p x * ψ x := by
    rw [← integral_neg_eq_self, ← integral_neg]
    simp [hodd]
  have h4 : 0 < ∫ x, (p x - p (-x)) * ψ x := by
    have hx : ∀ x, x ≠ 0 → 0 < (p x - p (-x)) * ψ x := fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · have h5 := hp (-x) (by linarith)
        have h6 := hpos (-x) (by linarith)
        rw [neg_neg] at h5
        rw [hodd] at h6
        nlinarith
      · exact mul_pos (sub_pos.2 (hp x h)) (hpos x h)
    refine (integral_pos_iff_support_of_nonneg (fun x => ?_) ?_).2 ?_
    · rcases eq_or_ne x 0 with rfl | h
      · simp
      · exact (hx x h).le
    · exact (h1.sub h2).congr (ae_of_all _ fun x => (sub_mul _ _ _).symm)
    · refine lt_of_lt_of_le (b := volume (Set.Ioi (0 : ℝ))) (by simp) (measure_mono fun x h => ?_)
      exact (hx x (ne_of_gt h)).ne'
  simp only [sub_mul] at h4
  rw [integral_sub h1 h2, h3] at h4
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  linarith

/-- **A centered Gaussian is a rescaled standard Gaussian:** `N(0, v)` is the image of `N(0, 1)`
under `y ↦ √v * y`. -/
theorem gaussianReal_zero_eq_map_sqrt_mul (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun y : ℝ => Real.sqrt v * y) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg).symm

end ProbabilityTheory

/-! ### Rescaling -/

open ProbabilityTheory

/-- **Substitution `t = √a z` in a standard Gaussian integral**, for a function with values in any
real Banach space. -/
theorem integral_gaussianReal_eq_sqrt_mul_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : 0 < a) (F : ℝ → E) :
    ∫ x, F x ∂gaussianReal 0 1 =
      √(a / (2 * Real.pi)) • ∫ z, Real.exp (-(a * z ^ 2 / 2)) • F (√a * z) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hcomp := Measure.integral_comp_mul_left (fun x => gaussianPDFReal 0 1 x • F x) (√a)
  rw [abs_of_pos (inv_pos.2 hsa)] at hcomp
  have h1 : ∫ x, gaussianPDFReal 0 1 x • F x =
      √a • ∫ x, gaussianPDFReal 0 1 (√a * x) • F (√a * x) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ hsa.ne', one_smul]
  rw [h1, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_smul]
  have h2 : (√a * z) ^ 2 = a * z ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  rw [h2, Real.sqrt_div ha.le, div_eq_mul_inv]
  congr 1
  rw [show -(a * z ^ 2) * (2 : ℝ)⁻¹ = -(a * z ^ 2 / 2) by ring]
  ring
