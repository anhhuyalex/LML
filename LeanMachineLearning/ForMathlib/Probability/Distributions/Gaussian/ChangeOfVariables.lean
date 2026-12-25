/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ReflectionOrder
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Support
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
  (`ProbabilityTheory.integral_gaussianReal_abs_mul`), also if `F` contains an independent variable
  (`ProbabilityTheory.integral_prod_gaussianReal_abs_mul`).
* **Reflection.** A centered Gaussian law, moved to the right, gives more
  mass to a set on the positive side than to its mirror image
  (`ProbabilityTheory.neg_map_add_gaussianReal_restrict_le`).
* The standard Gaussian charges every nonempty open set (an `IsOpenPosMeasure` instance).
-/

@[expose] public section

open MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Adding independent nondegenerate Gaussian noise to any real law produces a law absolutely
continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_add_mul_prod_gaussianReal (μ : Measure ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    (μ.prod (gaussianReal 0 1)).map (fun q => q.1 + σ * q.2) ≪ volume := by
  have hnoise : (gaussianReal 0 1).map (fun z => σ * z) ≪ volume := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact gaussianReal_absolutelyContinuous 0
      (fun h => pow_ne_zero 2 hσ (congrArg NNReal.toReal h))
  have hlaw : (μ.prod (gaussianReal 0 1)).map (fun q => q.1 + σ * q.2) =
      μ ∗ ((gaussianReal 0 1).map (fun z => σ * z)) := by
    calc
      _ = (((μ.map id).prod ((gaussianReal 0 1).map (fun z => σ * z))).map
          (fun q => q.1 + q.2)) := by
        rw [Measure.map_prod_map _ _ measurable_id (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = _ := by rw [Measure.map_id]; rfl
  rw [hlaw]
  exact Measure.conv_absolutelyContinuous hnoise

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

/-- **Normalized exponential tilting of a standard Gaussian** (Cameron--Martin in one dimension):
the density `exp (a g - a² / 2)` turns `N(0, 1)` into `N(a, 1)`. -/
theorem gaussianReal_withDensity_exp_mul_sub (a : ℝ) :
    (gaussianReal 0 1).withDensity (fun g => ENNReal.ofReal (Real.exp (a * g - a ^ 2 / 2))) =
      gaussianReal a 1 := by
  have h : (fun g : ℝ => ENNReal.ofReal (Real.exp (a * g - a ^ 2 / 2))) =
      fun g => ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) * ENNReal.ofReal (Real.exp (a * g)) := by
    ext g
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  rw [h]
  change (gaussianReal 0 1).withDensity
    (ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) • fun g => ENNReal.ofReal (Real.exp (a * g))) = _
  rw [withDensity_smul _ (by fun_prop), gaussianReal_withDensity_exp_mul, smul_smul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one, one_smul]

/-- **Gaussian shift as a change of density:** `𝔼 f(z + a) = 𝔼 [e^{a z - a²/2} • f(z)]` for
`z ~ N(0, 1)`, for `f` valued in any real normed space. Proved from the tilt
`gaussianReal_withDensity_exp_mul`, since `z + a ~ N(a, 1)`. -/
theorem integral_gaussianReal_add_const_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) (a : ℝ) :
    ∫ z, f (z + a) ∂(gaussianReal 0 1) =
      ∫ u, Real.exp (a * u - a ^ 2 / 2) • f u ∂(gaussianReal 0 1) := by
  rw [← (measurableEmbedding_addRight a).integral_map f, gaussianReal_map_add_const, zero_add,
    ← gaussianReal_withDensity_exp_mul_sub a,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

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

/-- The mean of a function of an independent variable and of a scaled centered Gaussian variable
depends only on the absolute value of the scale. The function need not be measurable. -/
theorem integral_prod_gaussianReal_abs_mul {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure X) [SFinite ν] (v : NNReal)
    (F : X → ℝ → E) (a : ℝ) :
    ∫ p : X × ℝ, F p.1 (|a| * p.2) ∂(ν.prod (gaussianReal 0 v)) =
      ∫ p : X × ℝ, F p.1 (a * p.2) ∂(ν.prod (gaussianReal 0 v)) := by
  rcases abs_choice a with h | h
  · rw [h]
  rw [h]
  have h := ((MeasurePreserving.id ν).prod
    (Measure.measurePreserving_neg (gaussianReal 0 v))).integral_comp
    ((MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
      fun p : X × ℝ => F p.1 (a * p.2)
  rw [← h]
  simp

/-- The mean belongs to the support of a centered Gaussian law, also for the variance `0`. -/
theorem zero_mem_support_gaussianReal (v : ℝ≥0) : 0 ∈ (gaussianReal 0 v).support := by
  refine (Measure.mem_support_iff_forall 0).2 fun U hU => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp [mem_of_mem_nhds hU]
  · exact pos_iff_ne_zero.2 fun h => (Measure.measure_pos_of_mem_nhds volume hU).ne'
      (gaussianReal_absolutelyContinuous' 0 hv h)

/-- **A centered Gaussian law, moved to the right,** gives to every set on the positive side at
least the mass of its mirror image. -/
theorem neg_map_add_gaussianReal_restrict_le (v : ℝ≥0) {m : ℝ} (hm : 0 ≤ m) :
    ((gaussianReal 0 v).map (· + m)).neg.restrict (Set.Ioi 0) ≤
      ((gaussianReal 0 v).map (· + m)).restrict (Set.Ioi 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have : (Measure.dirac (-m)).restrict (Set.Ioi (0 : ℝ)) = 0 := by
      rw [Measure.restrict_eq_zero]
      simp [hm]
    simpa [Measure.neg_def, Measure.map_dirac, this] using Measure.zero_le _
  · rw [gaussianReal_of_var_ne_zero 0 hv]
    refine Measure.neg_map_add_restrict_le_of_antitoneOn (measurable_gaussianPDF 0 v)
      (fun x => by simp [gaussianPDF, gaussianPDFReal]) (fun x hx y hy hxy => ?_) hm
    simp only [gaussianPDF, gaussianPDFReal, sub_zero]
    have := Set.mem_Ici.1 hx
    gcongr

/-- **A centered Gaussian is a rescaled standard Gaussian:** `N(0, v)` is the image of `N(0, 1)`
under `y ↦ √v * y`. -/
theorem gaussianReal_zero_eq_map_sqrt_mul (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun y : ℝ => Real.sqrt v * y) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg).symm


/-! ### Shifts of product Gaussians -/

section PiShift

variable {ι : Type*} [Fintype ι]

/-- Shifting an i.i.d. standard Gaussian vector coordinatewise by `c` is the product of the shifted
Gaussian laws. -/
theorem pi_gaussianReal_map_add_vec (c : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => z + c) =
      Measure.pi fun j => (gaussianReal 0 1).map (· + c j) := by
  have hprob (j : ι) : IsProbabilityMeasure ((gaussianReal 0 1).map (· + c j)) :=
    ⟨by rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ]; simp⟩
  have := Measure.pi_map_pi (X := fun _ : ι => ℝ) (Y := fun _ : ι => ℝ)
    (μ := fun _ : ι => gaussianReal 0 1) (f := fun j x => x + c j)
    fun j => (measurable_add_const (c j)).aemeasurable
  exact this

/-- The product of unit-variance Gaussians with means `c` is the i.i.d. standard Gaussian shifted
by `c`. -/
theorem pi_gaussianReal_one_eq_map_add (c : ι → ℝ) :
    (Measure.pi fun j => gaussianReal (c j) 1) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map fun z j => c j + z j := by
  have hfun : (fun z j => c j + z j) = fun z : ι → ℝ => z + c :=
    funext fun z => funext fun j => add_comm _ _
  rw [hfun, pi_gaussianReal_map_add_vec]
  exact congrArg Measure.pi (funext fun k => by rw [gaussianReal_map_add_const, zero_add]) |>.symm

end PiShift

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
