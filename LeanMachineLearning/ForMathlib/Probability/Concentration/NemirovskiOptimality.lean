/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Concentration.Nemirovski
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.DiagonalQuadraticForm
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

/-- The weak variance of `n` independent standard Gaussian vectors in `ℝ^d` is at most
`n + d √(2 n)`. -/
private theorem lintegral_iSup_sum_sq_gaussian_le (n : ℕ) :
    ∫⁻ x : Fin n → κ → ℝ, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2)
        ∂Measure.pi (fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (n + Fintype.card κ * √(2 * n)) := by
  set P : Measure (Fin n → κ → ℝ) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp (j : κ) : MeasurePreserving (fun (x : Fin n → κ → ℝ) i ↦ x i j) P
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) j
  have hsq : MemLp (fun y : ℝ ↦ y ^ 2) 2 (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
      simpa only [← pow_mul, id_eq] using
        (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_pow
  have hL : MemLp (fun z : Fin n → ℝ ↦ ∑ i, (z i ^ 2 - 1)) 2
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    memLp_finsetSum _ fun i _ ↦ (hsq.sub (memLp_const 1)).comp_measurePreserving
      (measurePreserving_eval _ i)
  have hdev (j : κ) : ∫⁻ x, ENNReal.ofReal |∑ i, (x i j ^ 2 - 1)| ∂P ≤
      ENNReal.ofReal √(2 * n) := by
    rw [(hmp j).lintegral_comp (f := fun z ↦ ENNReal.ofReal |∑ i, (z i ^ 2 - 1)|) (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (hL.integrable one_le_two).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le
      ((sq_integral_abs_le_integral_sq hL.integrable_sq).trans_eq ?_))
    simpa using integral_sq_sum_mul_sq_sub_one_pi_gaussianReal fun _ : Fin n ↦ (1 : ℝ)
  have hle (x : Fin n → κ → ℝ) : ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ≤
      ENNReal.ofReal n + ∑ j, ENNReal.ofReal |∑ i, (x i j ^ 2 - 1)| := iSup_le fun j ↦ by
    have h1 : ∑ i, x i j ^ 2 = n + ∑ i, (x i j ^ 2 - 1) := by simp
    rw [h1]
    exact (ENNReal.ofReal_le_ofReal (add_le_add_right (le_abs_self _) _)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add_right (Finset.single_le_sum
        (f := fun j ↦ ENNReal.ofReal |∑ i, (x i j ^ 2 - 1)|) (fun _ _ ↦ zero_le)
          (Finset.mem_univ j)) _))
  calc ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂P
      ≤ ∫⁻ x, (ENNReal.ofReal n + ∑ j, ENNReal.ofReal |∑ i, (x i j ^ 2 - 1)|) ∂P :=
        lintegral_mono hle
    _ = ENNReal.ofReal n + ∑ j, ∫⁻ x, ENNReal.ofReal |∑ i, (x i j ^ 2 - 1)| ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun j _ ↦ by fun_prop]
        simp
    _ ≤ ENNReal.ofReal n + ∑ _j : κ, ENNReal.ofReal √(2 * n) := by
        gcongr with j; exact hdev j
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _,
          ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)]
        simp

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
  have hbound (n : ℕ) (hn : 0 < n) : a ≤ K * (1 + Fintype.card κ * √2 / √n) := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hscale (x : Fin n → κ → ℝ) : ENNReal.ofReal (‖fun j ↦ ∑ i, (√n)⁻¹ * x i j‖ ^ 2) ≤
        ENNReal.ofReal (n : ℝ)⁻¹ * ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) := by
      rcases isEmpty_or_nonempty κ with hκ | hκ
      · simp [Subsingleton.elim (fun j : κ ↦ ∑ i, (√n)⁻¹ * x i j) 0]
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
        ((n : ℝ)⁻¹ * (K * (n + Fintype.card κ * √(2 * n)))) := by
      rw [ofReal_integral_eq_lintegral_ofReal (memLp_norm_pi_gaussianReal κ).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _), ← hmp.lintegral_comp (by fun_prop),
        ENNReal.ofReal_mul (inv_nonneg.2 hn'.le), ENNReal.ofReal_mul hK0]
      refine (lintegral_mono hscale).trans ?_
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul_right ((hK n).trans
        (mul_le_mul_right (lintegral_iSup_sum_sq_gaussian_le n) _)) _
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1).trans_eq ?_
    have h2 : √(n : ℝ) / n = 1 / √n := Real.sqrt_div_self'
    rw [Real.sqrt_mul zero_le_two]
    calc (n : ℝ)⁻¹ * (K * (n + Fintype.card κ * (√2 * √n)))
        = K * ((n : ℝ)⁻¹ * n + Fintype.card κ * √2 * (√n / n)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hn'.ne', h2, mul_one_div]
  have hlim : Tendsto (fun n : ℕ ↦ K * (1 + Fintype.card κ * √2 / √n)) atTop (𝓝 K) := by
    have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
      (Fintype.card κ * √2)
    simpa using (h.const_add 1).const_mul K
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
