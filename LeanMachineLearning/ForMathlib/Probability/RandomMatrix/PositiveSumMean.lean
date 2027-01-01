/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.RandomMatrix.Concentration.LaplaceTransform
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BennettSqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.RandomMatrix.Concentration.Chernoff

/-!
# The mean of the norm of a sum of independent positive matrices

Let `Y i` be independent random positive semidefinite `d × d` matrices with `‖Y i‖ ≤ a`, and let
`S = ∑ i, Y i`. Then

`√(𝔼 ‖S‖) ≤ √‖𝔼 S‖ + √(a log d / 2)`.

So `𝔼 ‖S‖ ≤ 2 ‖𝔼 S‖ + a log d`, and `𝔼 ‖S‖ ≤ ‖𝔼 S‖ + √(2 a log d 𝔼 ‖S‖)`. The exponential moments of
`‖S‖ / a` are at most `d` times the ones of a Poisson variable with the mean `‖𝔼 S‖ / a`. This is
the matrix Chernoff bound, which Tau Ceti states for the tail of the largest eigenvalue.

## Main results

* `ProbabilityTheory.integral_exp_mul_norm_sum_le_of_nonneg`: the exponential moments.
* `ProbabilityTheory.sqrt_integral_norm_sum_le_of_nonneg`: the bound for the mean.
* `ProbabilityTheory.integral_norm_sum_le_of_nonneg`: its two consequences.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.32.
* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Section 5.
-/

public section

open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω ι n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]
  {Y : ι → Ω → Matrix n n ℂ} {a : ℝ}

/-- **Exponential moments of the norm of a sum of positive matrices.** For independent positive
semidefinite `d × d` matrices `Y i` with `‖Y i‖ ≤ a`, and `θ ≥ 0`,
`𝔼 exp (θ ‖∑ i, Y i‖) ≤ d exp ((exp (θ a) - 1) / a ‖∑ i, 𝔼 Y i‖)`. -/
theorem integral_exp_mul_norm_sum_le_of_nonneg [Nonempty n] (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ ‖Y i ω‖ ≤ a)
    (ha : 0 ≤ a) (s : Finset ι) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ Real.exp (θ * ‖∑ i ∈ s, Y i ω‖)) μ ∧
      ∫ ω, Real.exp (θ * ‖∑ i ∈ s, Y i ω‖) ∂μ ≤
        Fintype.card n * Real.exp ((Real.exp (θ * a) - 1) / a * ‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖) := by
  have := hind.isProbabilityMeasure
  have hY' (i : ι) : ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ a • 1 := (hY i).mono fun ω hω ↦
    ⟨hω.1, by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap _ ha hω.1).1 hω.2⟩
  have hH (i : ι) : ∀ᵐ ω ∂μ, (θ • Y i ω).IsHermitian := (hY i).mono fun ω hω ↦
    Matrix.IsHermitian.smul (Matrix.nonneg_iff_posSemidef.1 hω.1).isHermitian (IsSelfAdjoint.all _)
  have hind' : iIndepFun (fun i ω ↦ θ • Y i ω) μ :=
    hind.comp (fun _ A ↦ θ • A) fun _ ↦ by fun_prop
  have hm (i : ι) : AEMeasurable (fun ω ↦ θ • Y i ω) μ := (hYm i).const_smul θ
  have hexp (i : ι) := TauCeti.Probability.integrable_exp_smul (hYm i) (hY' i) θ
  have hsum (ω : Ω) : θ • ∑ i ∈ s, Y i ω = 0 + ∑ i ∈ s, θ • Y i ω := by
    rw [zero_add, Finset.smul_sum]
  have hi := hind'.integrable_re_trace_exp_add_sum hm hH hexp Matrix.isHermitian_zero s
  have hle := hind'.integral_re_trace_exp_add_sum_le hm hH hexp Matrix.isHermitian_zero s
  simp only [← hsum] at hi hle
  -- the norm of a positive matrix is its largest eigenvalue
  have hpt : ∀ᵐ ω ∂μ, Real.exp (θ * ‖∑ i ∈ s, Y i ω‖) ≤
      RCLike.re (NormedSpace.exp (θ • ∑ i ∈ s, Y i ω)).trace := by
    filter_upwards [(ae_ball_iff s.countable_toSet).2 fun i _ ↦ hY i] with ω hω
    have h0 : 0 ≤ ∑ i ∈ s, Y i ω := Finset.sum_nonneg fun i hi ↦ (hω i hi).1
    have h1 : 0 ≤ θ • ∑ i ∈ s, Y i ω := smul_nonneg hθ h0
    have h2 := (Matrix.nonneg_iff_posSemidef.1 h1).isHermitian.exp_le_re_trace_exp
      (CStarAlgebra.norm_mem_spectrum_of_nonneg _ h1)
    rwa [norm_smul, Real.norm_of_nonneg hθ] at h2
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (θ * ‖∑ i ∈ s, Y i ω‖)) μ :=
    (((Finset.aemeasurable_fun_sum s fun i _ ↦ hYm i).norm.const_mul
      θ).exp).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (θ * ‖∑ i ∈ s, Y i ω‖)) μ :=
    hi.mono' hmeas (hpt.mono fun ω hω ↦ by rwa [Real.norm_eq_abs, Real.abs_exp])
  refine ⟨hint, (integral_mono_ae hint hi hpt).trans (hle.trans ?_)⟩
  rw [zero_add]
  have hE : 0 ≤ ∑ i ∈ s, ∫ ω, Y i ω ∂μ := Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((hY i).mono fun ω hω ↦ hω.1)
  have hc : 0 ≤ (Real.exp (θ * a) - 1) / a :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ ha))) ha
  have hcum : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • Y i ω) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) ((Real.exp (θ * a) - 1) / a * ‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖) := by
    refine (Finset.sum_le_sum fun i _ ↦
      TauCeti.Probability.cfc_log_integral_exp_smul_le (hYm i) (hY' i) θ).trans ?_
    rw [← Finset.smul_sum, map_mul, ← Algebra.smul_def]
    exact smul_le_smul_of_nonneg_left (IsSelfAdjoint.of_nonneg hE).le_algebraMap_norm_self hc
  have hsa : IsSelfAdjoint (∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • Y i ω) ∂μ)) :=
    isSelfAdjoint_sum s fun i _ ↦ cfc_predicate Real.log _
  exact (Matrix.isHermitian_iff_isSelfAdjoint.2 hsa).re_trace_exp_le_card_mul_exp
    ((le_algebraMap_iff_spectrum_le hsa).1 hcum)

/-- **The mean of the norm of a sum of positive matrices.** For independent positive semidefinite
`d × d` matrices `Y i` with `‖Y i‖ ≤ a`, and `S = ∑ i, Y i`,
`√(𝔼 ‖S‖) ≤ √‖𝔼 S‖ + √(a log d / 2)`. -/
theorem sqrt_integral_norm_sum_le_of_nonneg (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ ‖Y i ω‖ ≤ a)
    (s : Finset ι) :
    √(∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ) ≤
      √‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖ + √(a * Real.log (Fintype.card n) / 2) := by
  have := hind.isProbabilityMeasure
  rcases isEmpty_or_nonempty n with hn | hn
  · have h0 (A : Matrix n n ℂ) : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    simp only [h0, integral_zero, Real.sqrt_zero, zero_add]
    exact Real.sqrt_nonneg _
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · simp only [Finset.sum_empty, norm_zero, integral_zero, Real.sqrt_zero, zero_add]
    exact Real.sqrt_nonneg _
  have ha : 0 ≤ a := by
    obtain ⟨ω, hω⟩ := (hY i₀).exists
    exact (norm_nonneg _).trans hω.2
  have hS : Integrable (fun ω ↦ ‖∑ i ∈ s, Y i ω‖) μ := (integrable_finsetSum s fun i _ ↦
    .of_bound (hYm i).aestronglyMeasurable a ((hY i).mono fun ω hω ↦ hω.2)).norm
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  -- the case `a > 0`
  have key {c : ℝ} (hc : 0 < c) (hac : a ≤ c) : √(∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ) ≤
      √‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖ + √(c * Real.log (Fintype.card n) / 2) := by
    have h1 := Real.sqrt_le_sqrt_add_sqrt_of_forall_mul_le
      (z := (∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ) / c) (m := ‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖ / c)
      (L := Real.log (Fintype.card n)) (by positivity) fun θ hθ ↦ by
        obtain ⟨hint, hle⟩ := integral_exp_mul_norm_sum_le_of_nonneg hind hYm
          (fun i ↦ (hY i).mono fun ω hω ↦ ⟨hω.1, hω.2.trans hac⟩) hc.le s
            (div_nonneg hθ.le hc.le : 0 ≤ θ / c)
        have h2 := (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (ae_of_all _ fun _ ↦ Set.mem_univ _) (hS.const_mul (θ / c)) hint).trans hle
        rw [integral_const_mul, div_mul_cancel₀ _ hc.ne'] at h2
        nth_rw 1 [← Real.exp_log hd] at h2
        rw [← Real.exp_add, Real.exp_le_exp] at h2
        refine le_of_eq_of_le (by ring) (h2.trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg c)
    rw [mul_add, ← Real.sqrt_mul hc.le, ← Real.sqrt_mul hc.le, ← Real.sqrt_mul hc.le] at h2
    rwa [mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne', ← mul_div_assoc] at h2
  rcases ha.eq_or_lt with rfl | ha
  · have h0 : ∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(ae_ball_iff s.countable_toSet).2 fun i _ ↦ hY i] with ω hω
      rw [Finset.sum_eq_zero fun i hi ↦ norm_le_zero_iff.1 (hω i hi).2, norm_zero, Pi.zero_apply]
    rw [h0, Real.sqrt_zero]
    positivity
  · exact key ha le_rfl

/-- **The mean of the norm of a sum of positive matrices** (Boucheron, Lugosi and Massart, Exercise
13.32, with better constants). For independent positive semidefinite `d × d` matrices `Y i` with
`‖Y i‖ ≤ a`, and `S = ∑ i, Y i`, `𝔼 ‖S‖ ≤ ‖𝔼 S‖ + √(2 a log d 𝔼 ‖S‖)` and
`𝔼 ‖S‖ ≤ 2 ‖𝔼 S‖ + a log d`. -/
theorem integral_norm_sum_le_of_nonneg (hind : iIndepFun Y μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hY : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ ‖Y i ω‖ ≤ a)
    (ha : 0 ≤ a) (s : Finset ι) :
    ∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ ≤ ‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖ +
        √(2 * a * Real.log (Fintype.card n) * ∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ) ∧
      ∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ ≤
        2 * ‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖ + a * Real.log (Fintype.card n) := by
  have h := sqrt_integral_norm_sum_le_of_nonneg hind hYm hY s
  have hL : 0 ≤ Real.log (Fintype.card n) := Real.log_natCast_nonneg _
  set z := ∫ ω, ‖∑ i ∈ s, Y i ω‖ ∂μ
  have hz : 0 ≤ z := integral_nonneg fun _ ↦ norm_nonneg _
  set m := ‖∑ i ∈ s, ∫ ω, Y i ω ∂μ‖
  have hm : 0 ≤ m := norm_nonneg _
  set l := a * Real.log (Fintype.card n) / 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have hz2 := Real.sq_sqrt hz
  have hm2 := Real.sq_sqrt hm
  have hl2 := Real.sq_sqrt hl0
  have hzm := Real.sqrt_nonneg z
  constructor
  · have h1 : √(2 * a * Real.log (Fintype.card n) * z) = 2 * √l * √z := by
      have h : 2 * a * Real.log (Fintype.card n) * z = 2 ^ 2 * l * z := by
        rw [hl]
        ring
      rw [h, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [h1]
    rcases le_total √z √m with h2 | h2
    · have := (Real.sqrt_le_sqrt_iff hm).1 h2
      linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg l)) hzm]
    · have h3 := mul_le_mul (sub_le_iff_le_add'.2 h) (add_le_add_right h2 √z)
        (by positivity) (Real.sqrt_nonneg l)
      linarith
  · have h1 := pow_le_pow_left₀ hzm h 2
    have h2 := add_sq_le (a := √m) (b := √l)
    linarith

end ProbabilityTheory
