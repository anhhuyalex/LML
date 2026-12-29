/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# The exponential of a Gaussian square

`𝔼 exp (l g² + c g) = (1 - 2 l)^{-1/2} exp (c² / (2 (1 - 2 l)))` for a standard Gaussian `g` and
`l < 1 / 2` (completing the square in the density), its case `c = 0`, its image under `x ↦ √v x`
for a Gaussian of variance `v` (`integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero`), and
the bound
`𝔼 exp (l g²) ≤ 2` for a centred Gaussian `g` of variance `v` with `l v ≤ 1 / 4`, also for
`g = ∑ i, w i x i` a linear combination of independent standard Gaussians, including
coefficients `w_b` drawn from an independent law
(`integral_exp_mul_sq_sum_pi_gaussianReal_prod_le_two`). For `n` independent
standard Gaussians, `𝔼 exp (t ∑ xᵢ²) ≤ exp (2 t n)` when `0 ≤ t ≤ 1/4`
(`integrable_exp_mul_sum_sq_pi_gaussianReal_and_le`), and the same for the entries of a Gaussian
matrix (`integrable_exp_mul_sum_sum_sq_pi_pi_gaussianReal_and_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The standard Gaussian density times `exp (l x²)` is a multiple of `exp (-(1/2 - l) x²)`. -/
theorem gaussianPDFReal_zero_one_mul_exp_sq (l x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (l * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - l) * x ^ 2) := by
  rw [gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

/-- **Completing the square:** for `l ≠ 1 / 2`, the standard Gaussian density times
`exp (l x² + c x)` is a multiple of a Gaussian bump centred at `c / (1 - 2 l)`. -/
theorem gaussianPDFReal_zero_one_mul_exp_sq_add_mul {l : ℝ} (hl : l ≠ 1 / 2) (c x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (l * x ^ 2 + c * x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (c ^ 2 / (4 * (1 / 2 - l))) *
        Real.exp (-(1 / 2 - l) * (x - c / (2 * (1 / 2 - l))) ^ 2) := by
  have hu : 1 / 2 - l ≠ 0 := sub_ne_zero.2 hl.symm
  have h1 : 1 - 2 * l ≠ 0 := fun h => hu (by linarith)
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Gaussian exponential of a quadratic:** for `l < 1 / 2`,
`∫ exp (l x² + c x) d𝒩(0, 1) = (√(1 - 2 l))⁻¹ exp (c² / (2 (1 - 2 l)))`. -/
theorem integral_exp_mul_sq_add_mul_gaussianReal {l : ℝ} (hl : l < 1 / 2) (c : ℝ) :
    ∫ x, Real.exp (l * x ^ 2 + c * x) ∂(gaussianReal 0 1) =
      (Real.sqrt (1 - 2 * l))⁻¹ * Real.exp (c ^ 2 / (2 * (1 - 2 * l))) := by
  have h1 : 0 < 1 - 2 * l := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one_mul_exp_sq_add_mul hl.ne]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun x : ℝ => Real.exp (-(1 / 2 - l) * x ^ 2)) (c / (2 * (1 / 2 - l))), integral_gaussian]
  have e : Real.pi / (1 / 2 - l) = (2 * Real.pi) * (1 - 2 * l)⁻¹ := by field_simp
  rw [e, show (2 * Real.pi) * (1 - 2 * l)⁻¹ = (2 * Real.pi) / (1 - 2 * l) from
    (div_eq_mul_inv _ _).symm, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have e2 : c ^ 2 / (4 * (1 / 2 - l)) = c ^ 2 / (2 * (1 - 2 * l)) := by
    field_simp
    ring
  rw [e2]
  field_simp

/-- `exp (l x² + c x)` is integrable against the standard Gaussian for `l < 1 / 2`. -/
theorem integrable_exp_mul_sq_add_mul_gaussianReal {l : ℝ} (hl : l < 1 / 2) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (l * x ^ 2 + c * x)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_zero_one_mul_exp_sq_add_mul hl.ne]
  exact ((integrable_exp_neg_mul_sq (by linarith)).comp_sub_right _).const_mul _

/-- **Gaussian square exponential moment:** for `l < 1 / 2`,
`∫ exp (l x²) d𝒩(0, 1) = (√(1 - 2 l))⁻¹` (the case `c = 0` of
`integral_exp_mul_sq_add_mul_gaussianReal`). -/
theorem integral_exp_mul_sq_gaussianReal {l : ℝ} (hl : l < 1 / 2) :
    ∫ x, Real.exp (l * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 - 2 * l))⁻¹ := by
  simpa using integral_exp_mul_sq_add_mul_gaussianReal hl 0

/-- `exp (l x²)` is integrable against the standard Gaussian for `l < 1 / 2`. -/
theorem integrable_exp_mul_sq_gaussianReal {l : ℝ} (hl : l < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (l * x ^ 2)) (gaussianReal 0 1) := by
  simpa using integrable_exp_mul_sq_add_mul_gaussianReal hl 0

/-- **Gaussian smoothing of a quadratic function:** for `b s² < 1`,
`log 𝔼 exp (b (x + s G)² / 2) = b x² / (2 (1 - b s²)) - log (1 - b s²) / 2`. -/
theorem log_integral_exp_half_mul_sq_gaussianReal {b s : ℝ} (h : b * s ^ 2 < 1)
    (x : ℝ) : Real.log (∫ y, Real.exp (b / 2 * (x + s * y) ^ 2) ∂gaussianReal 0 1) =
      b / (2 * (1 - b * s ^ 2)) * x ^ 2 - Real.log (1 - b * s ^ 2) / 2 := by
  have h1 : 0 < 1 - b * s ^ 2 := sub_pos.2 h
  have e (y : ℝ) : Real.exp (b / 2 * (x + s * y) ^ 2) = Real.exp (b / 2 * x ^ 2) *
      Real.exp (b * s ^ 2 / 2 * y ^ 2 + b * x * s * y) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [e]
  rw [integral_const_mul, integral_exp_mul_sq_add_mul_gaussianReal (by linarith),
    show 1 - 2 * (b * s ^ 2 / 2) = 1 - b * s ^ 2 by ring]
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne']
  simp only [Real.log_exp, Real.log_inv, Real.log_sqrt h1.le]
  field_simp
  ring

/-- **Gaussian integral of the exponential of a quadratic**, for variance `v`:
`𝔼 exp (l g² + c g) = (1 - 2 l v)^{-1/2} exp (c² v / (2 (1 - 2 l v)))` for `g ~ 𝒩(0, v)` and
`l v < 1 / 2`. -/
theorem integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero {v : ℝ≥0} {l : ℝ}
    (hlv : l * v < 1 / 2) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (l * x ^ 2 + c * x)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (l * x ^ 2 + c * x) ∂(gaussianReal 0 v) =
        (Real.sqrt (1 - 2 * (l * v)))⁻¹ *
          Real.exp (c ^ 2 * v / (2 * (1 - 2 * (l * v)))) := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v :=
    (gaussianReal_zero_eq_map_sqrt_mul v).symm
  have hm : AEMeasurable (fun x : ℝ => Real.sqrt v * x) (gaussianReal 0 1) :=
    (measurable_id.const_mul _).aemeasurable
  have hg : Continuous fun x : ℝ => Real.exp (l * x ^ 2 + c * x) := by fun_prop
  have e : (fun x => Real.exp (l * (Real.sqrt v * x) ^ 2 + c * (Real.sqrt v * x))) =
      fun x => Real.exp ((l * v) * x ^ 2 + (c * Real.sqrt v) * x) := by
    funext x
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
    ring_nf
  rw [← hmap, integrable_map_measure hg.aestronglyMeasurable hm,
    integral_map hm hg.aestronglyMeasurable, e]
  refine ⟨by simpa only [Function.comp_def, e] using
    integrable_exp_mul_sq_add_mul_gaussianReal hlv _, ?_⟩
  rw [integral_exp_mul_sq_add_mul_gaussianReal hlv, mul_pow, Real.sq_sqrt v.coe_nonneg]

/-- For `g ~ 𝒩(0, v)` and `l v ≤ 1 / 4`, `𝔼 exp (l g²)` is finite and at most `2`. -/
theorem integral_exp_mul_sq_gaussianReal_le_two {l : ℝ} {v : ℝ≥0} (hlv : l * v ≤ 1 / 4) :
    Integrable (fun x : ℝ => Real.exp (l * x ^ 2)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (l * x ^ 2) ∂(gaussianReal 0 v) ≤ 2 := by
  obtain ⟨h1, h2⟩ := integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero
    (hlv.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)) 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at h1 h2
  refine ⟨h1, h2.trans_le ?_⟩
  have h : 1 / 2 ≤ Real.sqrt (1 - 2 * (l * v)) := Real.le_sqrt_of_sq_le (by linarith)
  exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)

/-- **The law of one linear form:** `a ⬝ᵥ ξ ∼ 𝒩(0, a ⬝ᵥ a)` for `ξ` a vector of i.i.d. standard
Gaussians. Tau Ceti's lemma of the same name has general means and variances. -/
theorem map_dotProduct_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Measure.map (fun ξ : ι → ℝ => a ⬝ᵥ ξ) (Measure.pi fun _ : ι => gaussianReal 0 1) =
      gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  refine (TauCeti.Probability.map_dotProduct_pi_gaussianReal a 0 1).trans ?_
  rw [dotProduct_zero, dotProduct, Real.toNNReal_sum_of_nonneg fun i _ => mul_self_nonneg _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ext
  simp [sq, mul_self_nonneg]

/-- `𝔼 exp (l (∑ i, w i x i)²) ≤ 2` for independent standard Gaussians `x i` and
`l ∑ i, w i² ≤ 1 / 4`. -/
theorem integral_exp_mul_sq_sum_pi_gaussianReal_le_two {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {l : ℝ} (hlw : l * ∑ i, w i ^ 2 ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (l * (∑ i, w i * x i) ^ 2))
        (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ x, Real.exp (l * (∑ i, w i * x i) ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        ≤ 2 := by
  have hs : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := integral_exp_mul_sq_gaussianReal_le_two (l := l) (v := (w ⬝ᵥ w).toNNReal)
    (by simpa only [dotProduct, ← sq, Real.coe_toNNReal _ hs] using hlw)
  rw [← map_dotProduct_pi_gaussianReal] at h
  simp only [dotProduct] at h
  have hm : AEMeasurable (fun x : ι → ℝ => ∑ i, w i * x i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _).aemeasurable
  have hg : Continuous fun x : ℝ => Real.exp (l * x ^ 2) := by fun_prop
  rw [integrable_map_measure hg.aestronglyMeasurable hm,
    integral_map hm hg.aestronglyMeasurable] at h
  exact h

/-- `𝔼 exp (l (∑ i, w_b i x i)²) ≤ 2` for independent standard Gaussians `x i` when the
coefficients `w_b` depend measurably on an independent variable `b` with any probability law and
`l ∑ i, w_b i² ≤ 1 / 4`. -/
theorem integral_exp_mul_sq_sum_pi_gaussianReal_prod_le_two {ι β : Type*} [Fintype ι]
    [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] {w : β → ι → ℝ}
    (hw : ∀ i, Measurable fun b => w b i) {l : ℝ} (hlw : ∀ b, l * ∑ i, w b i ^ 2 ≤ 1 / 4) :
    Integrable (fun z : (ι → ℝ) × β => Real.exp (l * (∑ i, w z.2 i * z.1 i) ^ 2))
        ((Measure.pi fun _ : ι => gaussianReal 0 1).prod ν) ∧
      ∫ z, Real.exp (l * (∑ i, w z.2 i * z.1 i) ^ 2)
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod ν) ≤ 2 := by
  set F : (ι → ℝ) × β → ℝ := fun z => Real.exp (l * (∑ i, w z.2 i * z.1 i) ^ 2)
  have hFm : Measurable F :=
    (((Finset.measurable_sum _ fun i _ => ((hw i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)).pow_const 2).const_mul _).exp
  have hFq (b : β) := integral_exp_mul_sq_sum_pi_gaussianReal_le_two (w b) (hlw b)
  have hFi : Integrable F ((Measure.pi fun _ : ι => gaussianReal 0 1).prod ν) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun b => (hFq b).1, ?_⟩
    refine Integrable.of_bound
      (hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) 2
      (ae_of_all _ fun b => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans_le (hFq b).2
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  refine ⟨hFi, ?_⟩
  rw [integral_prod_symm _ hFi]
  refine (integral_mono hFi.integral_prod_right (integrable_const 2) fun b =>
    (hFq b).2).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- The exponential moment of `t ‖x‖²` for i.i.d. standard Gaussians: for `0 ≤ t ≤ 1/4` it is
finite and at most `exp (2 t n)`, `n` the number of coordinates. -/
theorem integrable_exp_mul_sum_sq_pi_gaussianReal_and_le {ι : Type*} [Fintype ι] {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (t * ∑ i, x i ^ 2))
        (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        Real.exp (2 * t * Fintype.card ι) := by
  have ht2 : t < 1 / 2 := by linarith
  have e : ∀ x : ι → ℝ, Real.exp (t * ∑ i, x i ^ 2) = ∏ i, Real.exp (t * x i ^ 2) :=
    fun x => by rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [e]
  refine ⟨Integrable.fintype_prod (f := fun _ : ι => fun y : ℝ => Real.exp (t * y ^ 2))
    fun _ => integrable_exp_mul_sq_gaussianReal ht2, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun _ : ι => fun y : ℝ => Real.exp (t * y ^ 2)),
    integral_exp_mul_sq_gaussianReal ht2, Finset.prod_const, Finset.card_univ]
  have h1 : (Real.sqrt (1 - 2 * t))⁻¹ ≤ Real.exp (2 * t) := by
    have hlow : Real.exp (-(4 * t)) ≤ 1 - 2 * t := by
      have h2 : Real.exp (-(4 * t)) ≤ (1 + 4 * t)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (4 * t)])
      refine h2.trans ?_
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have h3 : Real.exp (-(2 * t)) ≤ Real.sqrt (1 - 2 * t) := by
      refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hlow)
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have := inv_anti₀ (Real.exp_pos _) h3
    rwa [Real.exp_neg, inv_inv] at this
  refine (pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) h1 _).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- The exponential moment of `t ∑ₖ ∑ᵢ gₖᵢ²` for a matrix `g` of independent standard Gaussians: for
`0 ≤ t ≤ 1/4` it is finite and at most `exp (2 t m n)`, where `m n` is the number of entries. -/
theorem integrable_exp_mul_sum_sum_sq_pi_pi_gaussianReal_and_le {κ ι : Type*} [Fintype κ]
    [Fintype ι] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    Integrable (fun g : κ → ι → ℝ => Real.exp (t * ∑ k, ∑ i, g k i ^ 2))
        (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ g : κ → ι → ℝ, Real.exp (t * ∑ k, ∑ i, g k i ^ 2)
          ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) ≤
        Real.exp (2 * t * (Fintype.card κ * Fintype.card ι)) := by
  have h := integrable_exp_mul_sum_sq_pi_gaussianReal_and_le (ι := κ × ι) ht0 ht
  have hc := measurePreserving_curry_symm fun (_ : κ) (_ : ι) => gaussianReal 0 1
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at h
  exact ⟨hc.integrable_comp_of_integrable h.1, (hc.integral_comp' _).trans_le h.2⟩

end ProbabilityTheory
