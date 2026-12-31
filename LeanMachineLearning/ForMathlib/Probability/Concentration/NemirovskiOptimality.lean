/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Concentration.Nemirovski
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MaximumSumSquares
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SupNormMean
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The optimal constant in Nemirovski's inequality

For standard Gaussian vectors `x i` in `ℝ^d` and `n → ∞`, the ratio of `𝔼 ‖∑ i ≤ n, x i‖∞ ^ 2` and
`𝔼 max_j ∑ i ≤ n, x i j ^ 2` converges to the second moment of the largest absolute value of `d`
independent standard Gaussians. This number is asymptotic to `2 log d`, as is the constant
`2 (1 + log (2 d))` of Nemirovski's inequality for symmetric vectors.

## Main results

* `ProbabilityTheory.integral_norm_sq_le_of_forall_nemirovski`: the lower bound for the constant.
* `ProbabilityTheory.tendsto_nemirovski_constant_div`: the optimal constant for independent
  symmetric vectors in `ℝ^d` is asymptotic to `2 log d`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 11.2.
-/

public section

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

/-- For independent standard Gaussian vectors, `(∑ i ≤ n, x i) / √n` is a standard Gaussian
vector. -/
private theorem measurePreserving_sum_div_sqrt {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun (x : Fin n → κ → ℝ) j ↦ ∑ i, (√n)⁻¹ * x i j)
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have h1 : MeasurePreserving (fun z : Fin n → ℝ ↦ ∑ i, (√n)⁻¹ * z i)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [TauCeti.Probability.map_sum_mul_pi_gaussianReal fun _ : Fin n ↦ (√(n : ℝ))⁻¹]
    simp [Real.sq_sqrt hn'.le, hn'.ne']
  exact (measurePreserving_pi (fun _ : κ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (fun _ ↦ gaussianReal 0 1) fun _ ↦ h1).comp
      (measurePreserving_pi_pi_swap fun _ _ ↦ gaussianReal 0 1)

/-- The weak variance of `n` independent standard Gaussian vectors, with the integral of a real
function. -/
private theorem lintegral_iSup_sum_sq_gaussian_le (n : ℕ) :
    ∫⁻ x : Fin n → κ → ℝ, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2)
        ∂Measure.pi (fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (∫ x : κ → Fin n → ℝ, ⨆ j, ∑ i, x j i ^ 2
        ∂Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rw [ofReal_integral_eq_lintegral_ofReal integrable_iSup_sum_sq_gaussian (ae_of_all _ fun x ↦
    Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    ← (measurePreserving_pi_pi_swap fun (_ : Fin n) (_ : κ) ↦ gaussianReal 0 1).lintegral_comp
      (by fun_prop)]
  exact lintegral_mono fun x ↦ iSup_le fun j ↦ ENNReal.ofReal_le_ofReal
    (le_ciSup (f := fun j ↦ ∑ i, x i j ^ 2) (Set.finite_range _).bddAbove j)

/-- **A lower bound for the constant in Nemirovski's inequality.** If the inequality holds with the
constant `K` for all finite families of independent standard Gaussian vectors in `ℝ^d`, then `K` is
at least the second moment of the largest absolute value of `d` independent standard Gaussians. -/
theorem integral_norm_sq_le_of_forall_nemirovski {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, ∫⁻ x : Fin n → κ → ℝ, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2)
        ∂Measure.pi (fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal K * ∫⁻ x : Fin n → κ → ℝ, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2)
        ∂Measure.pi (fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)) :
    ∫ g : κ → ℝ, ‖g‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ K := by
  set a := ∫ g : κ → ℝ, ‖g‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 (g : κ → ℝ) : ‖g‖ = 0 := by rw [Subsingleton.elim g 0, norm_zero]
    simpa [a, h0] using hK0
  set S : ℕ → ℝ := fun n ↦ ∫ x : κ → Fin n → ℝ, ⨆ j, ∑ i, x j i ^ 2
    ∂Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1
  have hS0 (n : ℕ) : 0 ≤ S n := integral_nonneg fun x ↦
    Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hbound (n : ℕ) (hn : 0 < n) : a ≤ K * (S n / n) := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hscale (x : Fin n → κ → ℝ) : ENNReal.ofReal (‖fun j ↦ ∑ i, (√n)⁻¹ * x i j‖ ^ 2) ≤
        ENNReal.ofReal (n : ℝ)⁻¹ * ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) := by
      obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ |∑ i, (√n)⁻¹ * x i j|
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hj) 2)).trans ?_
      have hsq : |∑ i, (√n)⁻¹ * x i j| ^ 2 = (n : ℝ)⁻¹ * (∑ i, x i j) ^ 2 := by
        rw [sq_abs, ← Finset.mul_sum, mul_pow]
        rw [inv_pow, Real.sq_sqrt hn'.le]
      rw [hsq, ENNReal.ofReal_mul (inv_nonneg.2 hn'.le)]
      exact mul_le_mul_right (le_iSup (fun j ↦ ENNReal.ofReal ((∑ i, x i j) ^ 2)) j) _
    have hmp := measurePreserving_sum_div_sqrt (κ := κ) hn
    have h1 : ENNReal.ofReal a ≤ ENNReal.ofReal
        ((n : ℝ)⁻¹ * (K * S n)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (memLp_norm_pi_gaussianReal κ).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _), ← hmp.lintegral_comp (by fun_prop),
        ENNReal.ofReal_mul (inv_nonneg.2 hn'.le), ENNReal.ofReal_mul hK0]
      refine (lintegral_mono hscale).trans ?_
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul_right ((hK n).trans
        (mul_le_mul_right (lintegral_iSup_sum_sq_gaussian_le n) _)) _
    refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.2 hn'.le)
      (mul_nonneg hK0 (hS0 n)))).1 h1).trans_eq ?_
    rw [inv_mul_eq_div, mul_div_assoc]
  have hlim : Tendsto (fun n : ℕ ↦ K * (S n / n)) atTop (𝓝 K) := by
    have h := tendsto_integral_iSup_sum_sq_gaussian_div (l := atTop) (κ := fun _ : ℕ ↦ κ)
      (ι := fun n : ℕ ↦ Fin n) (by simpa using tendsto_natCast_atTop_atTop) le_rfl
      (by simpa using tendsto_const_div_atTop_nhds_zero_nat (Real.log (Fintype.card κ)))
    simpa only [Fintype.card_fin, mul_one] using h.const_mul K
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hbound)

/-- **The optimal constant in Nemirovski's inequality is asymptotic to `2 log d`.** Here `C d` is
the smallest constant for finite families of independent symmetric random vectors in `ℝ^d`. -/
theorem tendsto_nemirovski_constant_div {C : ℕ → ℝ}
    (hC : ∀ d, IsGLB {K : ℝ | 0 ≤ K ∧ ∀ (n : ℕ) (μ : Fin n → Measure (Fin d → ℝ)),
      (∀ i, IsProbabilityMeasure (μ i)) → (∀ i, (μ i).IsNegInvariant) →
        ∫⁻ x, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) ∂Measure.pi μ ≤
          ENNReal.ofReal K * ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Measure.pi μ} (C d)) :
    Tendsto (fun d : ℕ ↦ C d / (2 * log d)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun d : ℕ ↦ 2 * log d) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  have hcard : Tendsto (fun d : ℕ ↦ Fintype.card (Fin d)) atTop atTop :=
    tendsto_id.congr fun d ↦ (Fintype.card_fin d).symm
  have hlow := tendsto_integral_norm_sq_pi_gaussianReal_div hcard
  have hup : Tendsto (fun d : ℕ ↦ 1 + (2 * (1 + log 2)) / (2 * log d)) atTop (𝓝 1) := by
    simpa using (hlog.const_div_atTop (2 * (1 + log 2))).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 0] with d hd
    rw [Fintype.card_fin]
    refine div_le_div_of_nonneg_right ((hC d).2 fun K hK ↦ ?_) hd.le
    exact integral_norm_sq_le_of_forall_nemirovski hK.1 fun n ↦
      hK.2 n _ (fun _ ↦ inferInstance) fun _ ↦ inferInstance
  · filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with d hd hd0
    have h0 : 0 ≤ log (2 * d : ℝ) := by exact_mod_cast Real.log_natCast_nonneg (2 * d)
    have h1 : C d ≤ 2 * (1 + log (2 * d)) := (hC d).1 ⟨by positivity, fun n μ _ _ ↦ by
      simpa using lintegral_iSup_sq_sum_le_of_measurePreserving_zsmul
        (measurePreserving_units_zsmul_pi μ)⟩
    rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hd0.ne')] at h1
    rw [one_add_div hd.ne']
    exact div_le_div_of_nonneg_right (by linarith) hd.le

end ProbabilityTheory
