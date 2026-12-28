/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# A bounded variable in a Gaussian field

Let `X` be a bounded random variable and `G` an independent standard Gaussian variable. The mean of
`exp ((x + s G) X)` over `G` is `exp (x X + s² X² / 2)`. So the Gaussian field gives the law of `X`
a quadratic tilt. For a symmetric `X` this file computes the second derivative at `x = 0` of the
logarithm of the mean over both variables.

## Main results

* `ProbabilityTheory.integral_exp_cgf_comp_add_mul_gaussianReal`: the mean over both variables.
* `ProbabilityTheory.deriv_deriv_log_integral_exp_cgf_gaussianReal`: the second derivative at `0`.
* `ProbabilityTheory.monotone_integral_tilted_mul_self`: the mean of a bounded variable `Y` for the
  law with the density proportional to `exp (c Y)` increases with `c`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {A B : ℝ}

/-- **The mean of a bounded variable increases with the tilt:** `c ↦ 𝔼[X exp (c X)] / 𝔼[exp (c X)]`
is a nondecreasing function. -/
theorem monotone_integral_tilted_mul_self (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B) : Monotone fun c => ∫ ω, X ω ∂μ.tilted fun ω => c * X ω := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp [monotone_const]
  have hin (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
    simp [TauCeti.integrableExpSet_eq_univ_of_mem_Icc hX hb]
  simp only [fun c => integral_tilted_mul_self (hin c)]
  exact monotone_of_deriv_nonneg (fun t => (analyticAt_cgf (hin t)).deriv.differentiableAt)
    fun t => (deriv_deriv_cgf_mem_Icc_of_ae_mem_Icc hX hb t).1

/-- **A bounded variable in a Gaussian field:** `𝔼 exp ((x + s G) X) = 𝔼 exp (x X + s² X² / 2)`
for an independent standard Gaussian variable `G`. The mean over `X` on the left side is written as
the exponential of the cumulant generating function. -/
theorem integral_exp_cgf_comp_add_mul_gaussianReal [NeZero μ] (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B) (x s : ℝ) :
    ∫ y, Real.exp (cgf X μ (x + s * y)) ∂gaussianReal 0 1 =
      ∫ ω, Real.exp (x * X ω + s ^ 2 / 2 * X ω ^ 2) ∂μ := by
  have hi (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    have h : t ∈ integrableExpSet X μ := by
      simp [TauCeti.integrableExpSet_eq_univ_of_mem_Icc hX hb]
    exact h
  have hM : ∀ᵐ ω ∂μ, |X ω| ≤ max |A| |B| := hb.mono fun ω h => abs_le_max_abs_abs h.1 h.2
  set M := max |A| |B|
  have hdom : Integrable (fun y : ℝ => Real.exp (|x| * M) * Real.exp (|s| * M * |y|))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_gaussianReal _).const_mul _
  have hprod : Integrable (fun p : ℝ × Ω => Real.exp ((x + s * p.1) * X p.2))
      ((gaussianReal 0 1).prod μ) := by
    refine (hdom.comp_fst μ).mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hM] with p hp
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    calc |x + s * p.1| * |X p.2| ≤ (|x| + |s| * |p.1|) * M := by
          gcongr
          · exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ = _ := by ring
  simp only [exp_cgf (hi _), mgf]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e (y : ℝ) : Real.exp ((x + s * y) * X ω) = Real.exp (x * X ω) * Real.exp (s * X ω * y) := by
    rw [← Real.exp_add]; ring_nf
  simp only [e]
  rw [integral_const_mul, Real.exp_add]
  congr 1
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * X ω)
  simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
  rw [h]
  ring_nf

omit [IsFiniteMeasure μ] in
/-- A symmetric variable has mean `0` under a tilt that depends only on its square. -/
private theorem integral_tilted_sq_eq_zero (hsymm : IdentDistrib X (fun ω => -X ω) μ μ) (c : ℝ) :
    ∫ ω, X ω ∂μ.tilted (fun ω => c * X ω ^ 2) = 0 := by
  rw [integral_tilted_eq_div, div_eq_zero_iff]
  left
  have h := (hsymm.comp (u := fun x : ℝ => x * Real.exp (c * x ^ 2)) (by fun_prop)).integral_eq
  simp only [Function.comp_def, neg_sq, neg_mul, integral_neg] at h
  linarith

/-- **The curvature at `0` for a symmetric bounded variable in a Gaussian field.** Let
`F x = log 𝔼 exp (β (x + s G) X)`, with a bounded symmetric variable `X` and an independent standard
Gaussian variable `G`. Then `F'' 0 = β² 𝔼[X² exp ((β s)² X² / 2)] / 𝔼[exp ((β s)² X² / 2)]`. -/
theorem deriv_deriv_log_integral_exp_cgf_gaussianReal [NeZero μ] (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ) (β s : ℝ) :
    deriv (deriv fun x => Real.log (∫ y, Real.exp (cgf X μ (β * (x + s * y))) ∂gaussianReal 0 1))
        0 = β ^ 2 * ∫ ω, X ω ^ 2 ∂μ.tilted fun ω => (β * s) ^ 2 / 2 * X ω ^ 2 := by
  set c := (β * s) ^ 2 / 2 with hc
  have hsq : ∀ᵐ ω ∂μ, X ω ^ 2 ∈ Icc 0 (max |A| |B| ^ 2) := hb.mono fun ω h =>
    ⟨sq_nonneg _, sq_le_sq' (abs_le.1 (abs_le_max_abs_abs h.1 h.2)).1
      (abs_le.1 (abs_le_max_abs_abs h.1 h.2)).2⟩
  have hZ : Integrable (fun ω => Real.exp (c * X ω ^ 2)) μ := by
    have h : c ∈ integrableExpSet (fun ω => X ω ^ 2) μ := by
      simp [TauCeti.integrableExpSet_eq_univ_of_mem_Icc (hX.pow_const 2) hsq]
    exact h
  set ν := μ.tilted fun ω => c * X ω ^ 2 with hν
  have hP : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hZ
  have hac : ν ≪ μ := tilted_absolutelyContinuous _ _
  have hXν : AEMeasurable X ν := hX.mono_ac hac
  have hbν : ∀ᵐ ω ∂ν, X ω ∈ Icc A B := hac.ae_le hb
  have hin (t : ℝ) : t ∈ interior (integrableExpSet X ν) := by
    simp [TauCeti.integrableExpSet_eq_univ_of_mem_Icc hXν hbν]
  have e (x : ℝ) : Real.log (∫ y, Real.exp (cgf X μ (β * (x + s * y))) ∂gaussianReal 0 1) =
      cgf X ν (β * x) + Real.log (∫ ω, Real.exp (c * X ω ^ 2) ∂μ) := by
    have h := integral_exp_cgf_comp_add_mul_gaussianReal hX hb (β * x) (β * s)
    simp only [← mul_assoc, mul_add] at h ⊢
    have h1 : mgf X ν (β * x) ≠ 0 := (mgf_pos (interior_subset (hin _))).ne'
    have h2 : mgf X ν (β * x) = (∫ ω, Real.exp (β * x * X ω + c * X ω ^ 2) ∂μ) /
        ∫ ω, Real.exp (c * X ω ^ 2) ∂μ := by
      rw [mgf, hν, integral_tilted_eq_div]
      simp only [← Real.exp_add]
    rw [h, cgf, ← Real.log_mul h1 (integral_exp_pos hZ).ne']
    rw [h2, div_mul_cancel₀ _ (integral_exp_pos hZ).ne']
  have hd (x : ℝ) : HasDerivAt (fun x => β * x) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have h1 : (deriv fun x => cgf X ν (β * x) + Real.log (∫ ω, Real.exp (c * X ω ^ 2) ∂μ)) =
      fun x => deriv (cgf X ν) (β * x) * β := funext fun x =>
    (((analyticAt_cgf (hin _)).differentiableAt.hasDerivAt.comp x (hd x)).add_const _).deriv
  have h2 : HasDerivAt (fun x => deriv (cgf X ν) (β * x) * β)
      (deriv (deriv (cgf X ν)) (β * 0) * β * β) 0 :=
    ((analyticAt_cgf (hin (β * 0))).deriv.differentiableAt.hasDerivAt.comp 0 (hd 0)).mul_const β
  rw [funext e, h1, h2.deriv]
  have h3 := variance_tilted_mul (hin 0)
  simp only [zero_mul, tilted_const, iteratedDeriv_succ, iteratedDeriv_zero] at h3
  rw [mul_zero, ← h3, variance_eq_sub (memLp_of_bounded hbν hXν.aestronglyMeasurable 2),
    integral_tilted_sq_eq_zero hsymm c]
  simp only [Pi.pow_apply]
  ring

end ProbabilityTheory
