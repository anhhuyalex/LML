/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshTaylor
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianShiftVarianceTaylor
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSumGaussianComparison
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# Exponential weights with a random sign field

Let `γ` be a probability measure, `A` a real function, `V` a vector-valued function with coordinates
`k ∈ κ`, and `x` a vector of independent uniform signs which is independent of `γ`. This file
expands the mean over `x` of the weight `∫ exp (A + ∑ k, x k V k - c) dγ` with
`c = ∫ ∑ k, V k ^ 2 / 2`. The weight is close to `1`, with an error of second order in `A`, in the
fluctuations of `∑ k, V k ^ 2` and in the overlap `∑ k, V k V' k` of two replicas.

## Main results

* `Real.abs_prod_cosh_sub_exp_le`: `∏ cosh (v k)` compared with `exp (∑ v k ^ 2 / 2)`.
* `ProbabilityTheory.abs_integral_pi_sign_mul_integral_exp_sub_le`: the mean over the signs of the
  centred weight, times a function of a second sum of the signs.
* `ProbabilityTheory.integral_pi_sign_sq_integral_exp_sub_one_le`: the second moment of the
  distance of this weight to `1`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 10.5 and 10.6. The book
  uses a smart path instead.
-/

public section

open MeasureTheory Set

namespace Real

/-- `|exp t - 1 - t| ≤ t² exp |t| / 2`. -/
theorem abs_exp_sub_one_sub_le_sq_mul_exp_abs (t : ℝ) :
    |exp t - 1 - t| ≤ exp |t| / 2 * t ^ 2 := by
  have h := norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (f := exp) (f' := exp) (x₀ := 0)
    (x := t) (L := exp |t|) (fun s _ => (hasDerivAt_exp s).hasDerivWithinAt) fun s hs => by
      have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
      rw [exp_zero, sub_zero, mul_comm]
      exact (abs_exp_sub_one_le_abs_mul_exp_abs s).trans (by gcongr)
  simpa using h

/-- `∏ cosh (v k) ≤ exp (∑ v k ^ 2 / 2)`. -/
theorem prod_cosh_le_exp_sum_sq {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    ∏ k, cosh (v k) ≤ exp ((∑ k, v k ^ 2) / 2) := by
  rw [Finset.sum_div, exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ => (cosh_pos _).le) fun k _ => cosh_le_exp_half_sq _

/-- `∏ cosh (v k)` is close to `exp (∑ v k ^ 2 / 2)`, with a relative error of order four. -/
theorem abs_prod_cosh_sub_exp_le {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    |∏ k, cosh (v k) - exp ((∑ k, v k ^ 2) / 2)| ≤
      exp ((∑ k, v k ^ 2) / 2) * ((∑ k, v k ^ 4) / 12) := by
  have h1 := prod_cosh_le_exp_sum_sq v
  have h2 : exp ((∑ k, v k ^ 2) / 2 - (∑ k, v k ^ 4) / 12) ≤ ∏ k, cosh (v k) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ => (exp_pos _).le) fun k _ => ?_
    have h := (abs_le.1 (abs_log_cosh_add_sub_taylor_le 0 (v k))).1
    simp only [zero_add, cosh_zero, log_one, tanh_zero] at h
    rw [← le_log_iff_exp_le (cosh_pos _)]
    linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
  rw [exp_sub, div_eq_mul_inv, ← exp_neg] at h2
  have h3 := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg ((∑ k, v k ^ 4) / 12))
    (exp_pos ((∑ k, v k ^ 2) / 2)).le
  linarith

end Real

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

/-- The algebra of `abs_integral_pi_sign_mul_exp_sub_taylor_le`. -/
private theorem abs_exp_mul_sub_taylor_le {I P Φᵤ Φ Φ' K R a u q e₀ E S S₄ : ℝ} (hK : 0 ≤ K)
    (hΦᵤ : |Φᵤ| ≤ K) (hΦ : |Φ| ≤ K) (hΦ' : |Φ'| ≤ K)
    (h1 : |I - P * Φᵤ| ≤ P * (K * (3 + R ^ 2 + R ^ 4) * S₄))
    (h2 : |Φᵤ - Φ - u * Φ'| ≤ K / 2 * u ^ 2) (hP : P ≤ Real.exp (q / 2))
    (hP' : |P - Real.exp (q / 2)| ≤ Real.exp (q / 2) * (S / 12))
    (he : Real.exp e₀ * Real.exp (q / 2) = Real.exp a) (hE : Real.exp |a| ≤ E) (hS : 0 ≤ S)
    (hS₄ : S ≤ S₄) :
    |Real.exp e₀ * I - ((1 + a) * Φ + u * Φ')| ≤
      K * (E * (4 + R ^ 2 + R ^ 4)) * (a ^ 2 + u ^ 2 + S₄) := by
  have h0 := Real.exp_pos e₀
  have hE' : Real.exp a ≤ E := (Real.exp_le_exp.2 (le_abs_self a)).trans hE
  have hE0 : 0 < E := (Real.exp_pos a).trans_le hE'
  have hS0 : 0 ≤ S₄ := hS.trans hS₄
  have e1 : |Real.exp e₀ * (I - P * Φᵤ)| ≤ E * (K * (3 + R ^ 2 + R ^ 4) * S₄) := by
    rw [abs_mul, abs_of_pos h0]
    calc _ ≤ Real.exp e₀ * (P * (K * (3 + R ^ 2 + R ^ 4) * S₄)) := by gcongr
      _ ≤ Real.exp e₀ * (Real.exp (q / 2) * (K * (3 + R ^ 2 + R ^ 4) * S₄)) := by gcongr
      _ = Real.exp a * (K * (3 + R ^ 2 + R ^ 4) * S₄) := by rw [← mul_assoc, he]
      _ ≤ _ := by gcongr
  have e2 : |Real.exp e₀ * (P - Real.exp (q / 2)) * Φᵤ| ≤ E * S₄ * K := by
    rw [abs_mul, abs_mul, abs_of_pos h0]
    have : Real.exp e₀ * |P - Real.exp (q / 2)| ≤ E * S₄ := by
      calc _ ≤ Real.exp e₀ * (Real.exp (q / 2) * (S / 12)) := by gcongr
        _ = Real.exp a * (S / 12) := by rw [← mul_assoc, he]
        _ ≤ _ := by gcongr; linarith
    gcongr
  have e3 : |Real.exp a * (Φᵤ - Φ - u * Φ')| ≤ E * (K / 2 * u ^ 2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos a)]
    gcongr
  have e4 : |(Real.exp a - 1) * (u * Φ')| ≤ |a| * E * (|u| * K) := by
    rw [abs_mul, abs_mul]
    gcongr
    exact (Real.abs_exp_sub_one_le_abs_mul_exp_abs a).trans (by gcongr)
  have e5 : |(Real.exp a - 1 - a) * Φ| ≤ E / 2 * a ^ 2 * K := by
    rw [abs_mul]
    gcongr
    exact (Real.abs_exp_sub_one_sub_le_sq_mul_exp_abs a).trans (by gcongr)
  have e6 : |a| * |u| ≤ a ^ 2 / 2 + u ^ 2 / 2 := by
    nlinarith [sq_nonneg (|a| - |u|), sq_abs a, sq_abs u]
  have e7 := mul_le_mul_of_nonneg_left e6 (mul_nonneg hK hE0.le)
  have e8 : Real.exp e₀ * I - ((1 + a) * Φ + u * Φ') = Real.exp e₀ * (I - P * Φᵤ) +
      Real.exp e₀ * (P - Real.exp (q / 2)) * Φᵤ + Real.exp a * (Φᵤ - Φ - u * Φ') +
      (Real.exp a - 1) * (u * Φ') + (Real.exp a - 1 - a) * Φ := by
    rw [← he]
    ring
  rw [e8]
  have e9 : 0 ≤ K * E * (3 + R ^ 2 + R ^ 4) * (a ^ 2 + u ^ 2) := by positivity
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)) e4))
    e5).trans ?_)
  linarith

/-- The pointwise second-order expansion. -/
private theorem abs_integral_pi_sign_mul_exp_sub_taylor_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    {K : ℝ} (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K) {b v : κ → ℝ} {R A c : ℝ}
    (hA : |A| ≤ R) (hv : ∑ k, v k ^ 2 ≤ R ^ 2) (hc0 : 0 ≤ c) (hc : c ≤ R ^ 2) (y : ℝ) :
    |∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
          Real.exp (A + ∑ k, ((x k : ℤ) : ℝ) * v k - c / 2)
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
        ((1 + (A + (∑ k, v k ^ 2 - c) / 2)) *
            ∫ g, φ (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1 +
          (∑ k, b k * v k) *
            ∫ g, iteratedDeriv 1 φ (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1)| ≤
      K * (Real.exp (R + R ^ 2) * (4 + R ^ 2 + R ^ 4)) *
        ((A + (∑ k, v k ^ 2 - c) / 2) ^ 2 + (∑ k, b k * v k) ^ 2 +
          ∑ k, (b k ^ 4 + v k ^ 4)) := by
  set u := ∑ k, b k * v k
  set q := ∑ k, v k ^ 2
  set a := A + (q - c) / 2 with ha
  set s := √(∑ k, b k ^ 2)
  set S₄ := ∑ k, (b k ^ 4 + v k ^ 4)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by norm_num) 0)
  have hR0 : 0 ≤ R := (abs_nonneg A).trans hA
  have hq0 : 0 ≤ q := by positivity
  have haR : |a| ≤ R + R ^ 2 := by
    have := abs_le.1 hA
    exact abs_le.2 ⟨by linarith [sq_nonneg R], by linarith [sq_nonneg R]⟩
  have heR : Real.exp |a| ≤ Real.exp (R + R ^ 2) := Real.exp_le_exp.2 haR
  have hvR : ∀ k, |v k| ≤ R := fun k => abs_le_of_sq_le_sq
    ((Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)).trans hv) hR0
  have hb : ∀ i ≤ 4, ∀ z, |∫ g, iteratedDeriv i φ (z + s * g) ∂gaussianReal 0 1| ≤ K :=
    fun i hi z => by
      simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
        (f := fun g => iteratedDeriv i φ (z + s * g)) (.of_forall fun g => hK i hi (z + s * g))
  have hb0 := hb 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hb0
  -- the signs
  have h1 := abs_integral_pi_sign_mul_exp_sub_le hφ hK hvR (a := b) y
  have h2 := abs_integral_gaussianReal_comp_add_sub_sub_le hφ hK y s u
  -- the weight
  have he : Real.exp (A - c / 2) * Real.exp (q / 2) = Real.exp a := by
    rw [← Real.exp_add, ha]
    ring_nf
  have h3 : ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
      Real.exp (A + ∑ k, ((x k : ℤ) : ℝ) * v k - c / 2)
      ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) =
      Real.exp (A - c / 2) * ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
        Real.exp (∑ k, ((x k : ℤ) : ℝ) * v k)
        ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [add_sub_right_comm A, Real.exp_add]
    ring
  rw [h3]
  exact abs_exp_mul_sub_taylor_le hK0 (hb0 _) (hb0 _) (hb 1 (by norm_num) _) h1 h2
    (Real.prod_cosh_le_exp_sum_sq v) (Real.abs_prod_cosh_sub_exp_le v) he heR
    (by positivity) (Finset.sum_le_sum fun k _ =>
      le_add_of_nonneg_left (by positivity : 0 ≤ b k ^ 4))

/-- A continuous function of a measurable map with values in a compact set is integrable. -/
theorem _root_.MeasureTheory.integrable_comp_of_ae_mem_isCompact {𝓧 E : Type*}
    [MeasurableSpace 𝓧] {γ : Measure 𝓧} [IsFiniteMeasure γ] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {S : Set E} (hS : IsCompact S) {Z : 𝓧 → E}
    (hZ : AEMeasurable Z γ) (hZS : ∀ᵐ ω ∂γ, Z ω ∈ S) {f : E → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (Z ω)) γ := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact .of_bound (hf.measurable.comp_aemeasurable hZ).aestronglyMeasurable C
    (hZS.mono fun ω hω => hC _ hω)

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {γ : Measure 𝓧} [IsProbabilityMeasure γ] {A : 𝓧 → ℝ}
  {V : 𝓧 → κ → ℝ} {R : ℝ}

omit [IsProbabilityMeasure γ] in
/-- Continuous functions of bounded fields are integrable. -/
theorem integrable_comp_of_forall_field_le [IsFiniteMeasure γ] (hA : AEMeasurable A γ)
    (hV : AEMeasurable V γ) (hAR : ∀ ω, |A ω| ≤ R) (hVR : ∀ ω, ∑ k, V ω k ^ 2 ≤ R ^ 2)
    {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) : Integrable (fun ω => f (A ω, V ω)) γ := by
  refine integrable_comp_of_ae_mem_isCompact (Z := fun ω => (A ω, V ω))
    (isCompact_Icc.prod (isCompact_univ_pi fun _ : κ => isCompact_Icc)) (hA.prodMk hV)
    (S := Icc (-R) R ×ˢ univ.pi fun _ => Icc (-R) R)
    (.of_forall fun ω => ⟨abs_le.1 (hAR ω), fun k _ => ?_⟩) hf
  exact abs_le.1 (abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun k => V ω k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans (hVR ω)) ((abs_nonneg _).trans (hAR ω)))

/-- **The mean over the signs of a centred exponential weight.** -/
theorem abs_integral_pi_sign_mul_integral_exp_sub_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    {K : ℝ} (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i φ y| ≤ K) (hA : AEMeasurable A γ)
    (hV : AEMeasurable V γ) (hAR : ∀ ω, |A ω| ≤ R) (hVR : ∀ ω, ∑ k, V ω k ^ 2 ≤ R ^ 2)
    (hA0 : ∫ ω, A ω ∂γ = 0) (hV0 : ∀ k, ∫ ω, V ω k ∂γ = 0) (b : κ → ℝ) (y : ℝ) :
    |∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
          ∫ ω, Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k - (∫ ω', ∑ k, V ω' k ^ 2 ∂γ) / 2) ∂γ
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) -
        ∫ g, φ (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1| ≤
      K * (Real.exp (R + R ^ 2) * (4 + R ^ 2 + R ^ 4)) *
        ∫ ω, ((A ω + (∑ k, V ω k ^ 2 - ∫ ω', ∑ k, V ω' k ^ 2 ∂γ) / 2) ^ 2 +
          (∑ k, b k * V ω k) ^ 2 + ∑ k, (b k ^ 4 + V ω k ^ 4)) ∂γ := by
  set c := ∫ ω', ∑ k, V ω' k ^ 2 ∂γ
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le hA hV hAR
      hVR hf
  have hc0 : 0 ≤ c := integral_nonneg fun ω => by positivity
  have hV2 : Integrable (fun ω => ∑ k, V ω k ^ 2) γ :=
    hI (f := fun p => ∑ k, p.2 k ^ 2) (by fun_prop)
  have hc : c ≤ R ^ 2 := by simpa using integral_mono hV2 (integrable_const (R ^ 2)) hVR
  have hc' : ∫ ω', ∑ k, V ω' k ^ 2 ∂γ = c := rfl
  clear_value c
  have hi (x : κ → ℤˣ) : Integrable (fun ω => φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
      Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k - c / 2)) γ :=
    hI (f := fun p => φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
      Real.exp (p.1 + ∑ k, ((x k : ℤ) : ℝ) * p.2 k - c / 2)) (by fun_prop)
  -- exchange the two integrals
  have e1 : ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
        ∫ ω, Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k - c / 2) ∂γ
        ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) =
      ∫ ω, ∫ x, φ (y + ∑ k, ((x k : ℤ) : ℝ) * b k) *
        Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k - c / 2)
        ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) ∂γ := by
    simp only [← integral_const_mul]
    exact (integral_integral_swap_of_finite _ hi).symm
  have hVk (k : κ) : Integrable (fun ω => V ω k) γ := hI (f := fun p => p.2 k) (by fun_prop)
  -- the linear terms have mean zero
  set Φ := ∫ g, φ (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1
  set Φ' := ∫ g, iteratedDeriv 1 φ (y + √(∑ k, b k ^ 2) * g) ∂gaussianReal 0 1
  have e2 : ∫ ω, ((1 + (A ω + (∑ k, V ω k ^ 2 - c) / 2)) * Φ + (∑ k, b k * V ω k) * Φ') ∂γ =
      Φ := by
    have i1 : Integrable A γ := hI (f := fun p => p.1) (by fun_prop)
    have i2 : Integrable (fun ω => (∑ k, V ω k ^ 2 - c) / 2) γ :=
      (hV2.sub (integrable_const c)).div_const 2
    have i3 : Integrable (fun ω => A ω + (∑ k, V ω k ^ 2 - c) / 2) γ := i1.add i2
    have h1 : ∫ ω, (1 + (A ω + (∑ k, V ω k ^ 2 - c) / 2)) ∂γ = 1 := by
      rw [integral_add (integrable_const 1) i3, integral_add i1 i2, integral_div, integral_sub hV2
          (integrable_const c), hA0, hc']
      simp
    have h2 : ∫ ω, ∑ k, b k * V ω k ∂γ = 0 := by
      simp [integral_finsetSum _ fun k _ => (hVk k).const_mul (b k), integral_const_mul, hV0]
    rw [integral_add (hI (f := fun p => (1 + (p.1 + (∑ k, p.2 k ^ 2 - c) / 2)) * Φ) (by fun_prop))
      (hI (f := fun p => (∑ k, b k * p.2 k) * Φ') (by fun_prop)), integral_mul_const,
      integral_mul_const, h1, h2]
    ring
  rw [e1, ← e2, ← integral_sub, ← integral_const_mul, ← Real.norm_eq_abs]
  · exact norm_integral_le_of_norm_le (hI (f := fun p => K * (Real.exp (R + R ^ 2) *
      (4 + R ^ 2 + R ^ 4)) * ((p.1 + (∑ k, p.2 k ^ 2 - c) / 2) ^ 2 + (∑ k, b k * p.2 k) ^ 2 +
        ∑ k, (b k ^ 4 + p.2 k ^ 4))) (by fun_prop)) (.of_forall fun ω =>
      abs_integral_pi_sign_mul_exp_sub_taylor_le hφ hK (hAR ω) (hVR ω) hc0 hc y)
  · exact integrable_integral_of_finite _ hi
  · exact hI (f := fun p => (1 + (p.1 + (∑ k, p.2 k ^ 2 - c) / 2)) * Φ +
      (∑ k, b k * p.2 k) * Φ') (by fun_prop)

/-- The square of the centred exponential weight is the weight of two replicas. -/
private theorem sq_integral_exp_eq_integral_prod (c : ℝ) (x : κ → ℤˣ) :
    (∫ ω, Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k - c / 2) ∂γ) ^ 2 =
      ∫ p, Real.exp (A p.1 + A p.2 + ∑ k, ((x k : ℤ) : ℝ) * (V p.1 k + V p.2 k) - 2 * c / 2)
        ∂(γ.prod γ) := by
  rw [sq, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [← Real.exp_add, mul_add, Finset.sum_add_distrib]
  ring_nf

/-- The sum of two vectors of length at most `R` has length at most `2 R`. -/
private theorem sum_add_sq_le_two_mul_sq {a b : κ → ℝ} {R : ℝ} (ha : ∑ k, a k ^ 2 ≤ R ^ 2)
    (hb : ∑ k, b k ^ 2 ≤ R ^ 2) : ∑ k, (a k + b k) ^ 2 ≤ (2 * R) ^ 2 := by
  calc ∑ k, (a k + b k) ^ 2 ≤ ∑ k, (2 * a k ^ 2 + 2 * b k ^ 2) :=
        Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (a k - b k)]
    _ ≤ (2 * R) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith

/-- For a centred random vector, the mean squared length of the sum of two replicas. -/
private theorem integral_prod_sum_add_sq_eq (hVk : ∀ k, Integrable (fun ω => V ω k) γ)
    (hV2 : Integrable (fun ω => ∑ k, V ω k ^ 2) γ) (hV0 : ∀ k, ∫ ω, V ω k ∂γ = 0) :
    ∫ p, ∑ k, (V p.1 k + V p.2 k) ^ 2 ∂(γ.prod γ) = 2 * ∫ ω, ∑ k, V ω k ^ 2 ∂γ := by
  have i3 : Integrable (fun p : 𝓧 × 𝓧 => ∑ k, 2 * (V p.1 k * V p.2 k)) (γ.prod γ) :=
    integrable_finsetSum _ fun k _ => ((hVk k).mul_prod (hVk k)).const_mul 2
  have h (p : 𝓧 × 𝓧) : ∑ k, (V p.1 k + V p.2 k) ^ 2 =
      ∑ k, V p.1 k ^ 2 + ∑ k, V p.2 k ^ 2 + ∑ k, 2 * (V p.1 k * V p.2 k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have i1 := hV2.comp_fst γ
  have i2 := hV2.comp_snd γ
  simp_rw [h]
  have i4 : Integrable (fun p : 𝓧 × 𝓧 => ∑ k, V p.1 k ^ 2 + ∑ k, V p.2 k ^ 2) (γ.prod γ) :=
    i1.add i2
  rw [integral_add i4 i3, integral_add i1 i2,
    integral_fun_fst (f := fun ω => ∑ k, V ω k ^ 2),
    integral_fun_snd (f := fun ω => ∑ k, V ω k ^ 2),
    integral_finsetSum _ fun k _ => ((hVk k).mul_prod (hVk k)).const_mul 2]
  have hz (k : κ) : ∫ p, V p.1 k * V p.2 k ∂(γ.prod γ) = 0 := by
    rw [integral_prod_mul (fun ω => V ω k) fun ω => V ω k, hV0, zero_mul]
  simp only [integral_const_mul, hz]
  simp
  ring

omit [IsProbabilityMeasure γ] in
/-- The error of two replicas in terms of the error of one. -/
private theorem integral_prod_sq_add_quartic_le [IsProbabilityMeasure γ] (hA : AEMeasurable A γ)
    (hV : AEMeasurable V γ) (hAR : ∀ ω, |A ω| ≤ R) (hVR : ∀ ω, ∑ k, V ω k ^ 2 ≤ R ^ 2) (c : ℝ) :
    ∫ p, ((A p.1 + A p.2 + (∑ k, (V p.1 k + V p.2 k) ^ 2 - 2 * c) / 2) ^ 2 +
        ∑ k, (V p.1 k + V p.2 k) ^ 4) ∂(γ.prod γ) ≤
      16 * ∫ ω, ((A ω + (∑ k, V ω k ^ 2 - c) / 2) ^ 2 + ∑ k, V ω k ^ 4) ∂γ +
        3 * ∫ p, (∑ k, V p.1 k * V p.2 k) ^ 2 ∂(γ.prod γ) := by
  set E : 𝓧 → ℝ := fun ω => (A ω + (∑ k, V ω k ^ 2 - c) / 2) ^ 2 + ∑ k, V ω k ^ 4 with hE
  have hEi : Integrable E γ := integrable_comp_of_forall_field_le hA hV hAR hVR
    (f := fun p => (p.1 + (∑ k, p.2 k ^ 2 - c) / 2) ^ 2 + ∑ k, p.2 k ^ 4) (by fun_prop)
  have hB : Integrable (fun p : 𝓧 × 𝓧 => (∑ k, V p.1 k * V p.2 k) ^ 2) (γ.prod γ) := by
    have hVi (k : κ) := (integrable_comp_of_forall_field_le hA hV hAR hVR
      (f := fun p => p.2 k) (by fun_prop)).aestronglyMeasurable
    refine .of_bound ((Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hVi k).comp_fst.mul (hVi k).comp_snd).pow 2) (R ^ 2 * R ^ 2) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul (hVR p.1) (hVR p.2) (by positivity) (sq_nonneg R))
  have hF := ((hEi.comp_fst γ).const_mul 8).add ((hEi.comp_snd γ).const_mul 8)
  refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) (hF.add (hB.const_mul 3))
    (.of_forall fun p => ?_)).trans_eq ?_
  · have h1 : ∑ k, (V p.1 k + V p.2 k) ^ 2 =
        ∑ k, V p.1 k ^ 2 + ∑ k, V p.2 k ^ 2 + 2 * ∑ k, V p.1 k * V p.2 k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k, (V p.1 k + V p.2 k) ^ 4 ≤ 8 * ∑ k, V p.1 k ^ 4 + 8 * ∑ k, V p.2 k ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h : 0 ≤ (V p.1 k - V p.2 k) ^ 2 *
        (5 * (V p.1 k + V p.2 k) ^ 2 + 2 * (V p.1 k ^ 2 + V p.2 k ^ 2)) := by positivity
      linarith
    simp only [Pi.add_apply, hE, h1]
    set a := A p.1 + (∑ k, V p.1 k ^ 2 - c) / 2
    set a' := A p.2 + (∑ k, V p.2 k ^ 2 - c) / 2
    set d := ∑ k, V p.1 k * V p.2 k
    have h3 : A p.1 + A p.2 + (∑ k, V p.1 k ^ 2 + ∑ k, V p.2 k ^ 2 + 2 * d - 2 * c) / 2 =
        a + a' + d := by
      simp only [a, a']
      ring
    rw [h3]
    linarith [sq_nonneg (a - a'), sq_nonneg (a - d), sq_nonneg (a' - d), sq_nonneg a, sq_nonneg a']
  · rw [integral_add' hF (hB.const_mul 3), integral_add' ((hEi.comp_fst γ).const_mul 8)
      ((hEi.comp_snd γ).const_mul 8), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fun_fst, integral_fun_snd]
    simp only [probReal_univ, one_smul]
    ring

/-- The constant `exp (R + R²) (4 + R² + R⁴)` is at least one and increases if `R` is doubled. -/
theorem one_le_exp_mul_quartic_and_le {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ Real.exp (R + R ^ 2) * (4 + R ^ 2 + R ^ 4) ∧
      Real.exp (R + R ^ 2) * (4 + R ^ 2 + R ^ 4) ≤
        Real.exp (2 * R + (2 * R) ^ 2) * (4 + (2 * R) ^ 2 + (2 * R) ^ 4) := by
  have h : R ≤ 2 * R := by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) ?_, by gcongr⟩
  linarith [sq_nonneg R, sq_nonneg (R ^ 2), show R ^ 4 = (R ^ 2) ^ 2 by ring]

/-- **The second moment over the signs of a centred exponential weight.** -/
theorem integral_pi_sign_sq_integral_exp_sub_one_le (hA : AEMeasurable A γ)
    (hV : AEMeasurable V γ) (hAR : ∀ ω, |A ω| ≤ R) (hVR : ∀ ω, ∑ k, V ω k ^ 2 ≤ R ^ 2)
    (hA0 : ∫ ω, A ω ∂γ = 0) (hV0 : ∀ k, ∫ ω, V ω k ∂γ = 0) :
    ∫ x, (∫ ω, Real.exp (A ω + ∑ k, ((x k : ℤ) : ℝ) * V ω k -
          (∫ ω', ∑ k, V ω' k ^ 2 ∂γ) / 2) ∂γ - 1) ^ 2
          ∂(Measure.pi fun _ : κ => uniformOn (univ : Set ℤˣ)) ≤
      18 * (Real.exp (2 * R + (2 * R) ^ 2) * (4 + (2 * R) ^ 2 + (2 * R) ^ 4)) *
        (∫ ω, ((A ω + (∑ k, V ω k ^ 2 - ∫ ω', ∑ k, V ω' k ^ 2 ∂γ) / 2) ^ 2 +
          ∑ k, V ω k ^ 4) ∂γ + ∫ p, (∑ k, V p.1 k * V p.2 k) ^ 2 ∂(γ.prod γ)) := by
  set c := ∫ ω', ∑ k, V ω' k ^ 2 ∂γ with hc
  have hI {f : ℝ × (κ → ℝ) → ℝ} (hf : Continuous f) := integrable_comp_of_forall_field_le hA hV hAR
      hVR hf
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hAR (nonempty_of_isProbabilityMeasure γ).some)
  have hV2 : Integrable (fun ω => ∑ k, V ω k ^ 2) γ :=
    hI (f := fun p => ∑ k, p.2 k ^ 2) (by fun_prop)
  have hAi : Integrable A γ := hI (f := fun p => p.1) (by fun_prop)
  have hVk (k : κ) : Integrable (fun ω => V ω k) γ := hI (f := fun p => p.2 k) (by fun_prop)
  have hK : ∀ i ≤ 4, ∀ y : ℝ, |iteratedDeriv i (fun _ : ℝ => (1 : ℝ)) y| ≤ 1 := fun i _ y => by
    rw [iteratedDeriv_const]
    split_ifs <;> simp
  -- one replica
  have h1 := abs_integral_pi_sign_mul_integral_exp_sub_le contDiff_const hK hA hV hAR hVR hA0 hV0
    0 0
  -- two replicas
  have h2c := integral_prod_sum_add_sq_eq (γ := γ) hVk hV2 hV0
  have h2 := abs_integral_pi_sign_mul_integral_exp_sub_le (γ := γ.prod γ) (R := 2 * R)
    (A := fun p => A p.1 + A p.2) (V := fun p k => V p.1 k + V p.2 k) contDiff_const hK
    (hA.comp_fst.add hA.comp_snd) (hV.comp_fst.add hV.comp_snd)
    (fun p => (abs_add_le _ _).trans (by linarith [hAR p.1, hAR p.2]))
    (fun p => sum_add_sq_le_two_mul_sq (hVR p.1) (hVR p.2))
    (by rw [integral_add (hAi.comp_fst γ) (hAi.comp_snd γ), integral_fun_fst, integral_fun_snd]
        simp [hA0])
    (fun k => by
      rw [integral_add ((hVk k).comp_fst γ) ((hVk k).comp_snd γ),
        integral_fun_fst (f := fun ω => V ω k), integral_fun_snd (f := fun ω => V ω k)]
      simp [hV0]) 0 0
  rw [h2c] at h2
  simp only [one_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one, ← sq_integral_exp_eq_integral_prod, ← hc] at h1 h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero] at h1 h2
  -- the errors
  set E : 𝓧 → ℝ := fun ω => (A ω + (∑ k, V ω k ^ 2 - c) / 2) ^ 2 + ∑ k, V ω k ^ 4
  have hE0 : 0 ≤ ∫ ω, E ω ∂γ := integral_nonneg fun ω => by positivity
  set B := ∫ p, (∑ k, V p.1 k * V p.2 k) ^ 2 ∂(γ.prod γ)
  have hB0 : 0 ≤ B := integral_nonneg fun p => sq_nonneg _
  have h3 := integral_prod_sq_add_quartic_le hA hV hAR hVR c
  have h4 := (one_le_exp_mul_quartic_and_le hR0).2
  set C₁ := Real.exp (R + R ^ 2) * (4 + R ^ 2 + R ^ 4)
  set C₂ := Real.exp (2 * R + (2 * R) ^ 2) * (4 + (2 * R) ^ 2 + (2 * R) ^ 4)
  have hC₂ : 0 ≤ C₂ := by positivity
  rw [integral_sub_sq_eq_variance_add .of_discrete, variance_eq_sub .of_discrete]
  simp only [Pi.pow_apply]
  have h6 := mul_le_mul_of_nonneg_left h3 hC₂
  have h7 := mul_le_mul_of_nonneg_right h4 hE0
  have h8 := mul_nonneg hC₂ hB0
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

end ProbabilityTheory
