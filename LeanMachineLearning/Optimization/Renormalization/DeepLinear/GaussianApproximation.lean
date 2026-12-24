/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LaplaceTransformVariance
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BatchCovariance
public import TauCeti.Probability.Moments.Variance

/-!
# Gaussian approximation of a deep linear network at finite width

Let `z a j` be the output `j` of a deep linear network on the input `a` of a finite batch, with
Gaussian weights and biases. The characteristic function of the joint law of all outputs is compared
with that of the centred Gaussian law with the same covariance. The error is of order `∑ 1 / n` over
the hidden widths `n`, for any depth, and it always has the same sign.

## Main definitions

* `NeuralNetwork.linearFormVariance`: the variance of the linear form `∑ a, ∑ j, t a j * z a j`.

## Main results

* `NeuralNetwork.MLPShape.integral_cos_eval_linear_sub_mem_Icc`: with `U` the variance of the
  linear form and hidden widths `n`, the difference of the characteristic functions lies between
  `0` and `U² / 8 * (∏ (1 + 2 / n) - 1)`.
* `NeuralNetwork.MLPShape.abs_integral_cos_eval_linear_sub_le`: a bound that is linear in `U`.
* `NeuralNetwork.MLPShape.integral_cexp_eval_linear`: the characteristic function is real.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace NeuralNetwork

variable {A : Type*} [Fintype A]

section LinearForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The variance of the linear form `∑ a, ∑ j, t a j * z a j` in the outputs `z` of a deep linear
network with `h` hidden layers on the batch `D`. -/
def linearFormVariance (p : ℕ → InitHyperparams) (h : ℕ) (D : A → ι → ℝ) (t : A → κ → ℝ) : ℝ :=
  ∑ j, ∑ a, ∑ b, t a j * t b j * layerVariance p (normalizedGram D a b) 1 h

theorem linearFormVariance_def (p : ℕ → InitHyperparams) (h : ℕ) (D : A → ι → ℝ)
    (t : A → κ → ℝ) : linearFormVariance p h D t =
      ∑ j, ∑ a, ∑ b, t a j * t b j * layerVariance p (normalizedGram D a b) 1 h := rfl

/-- The variance of the linear form as a sum of squares. -/
theorem linearFormVariance_eq (p : ℕ → InitHyperparams) (h : ℕ) (D : A → ι → ℝ)
    (t : A → κ → ℝ) : linearFormVariance p h D t =
      layerVariance p 0 1 h * ∑ j, (∑ a, t a j) ^ 2 +
        (∏ i ∈ Finset.range (h + 1), ((p i).weightVariance : ℝ)) *
          ∑ j, (∑ i, (∑ a, t a j * D a i) ^ 2) / Fintype.card ι := by
  rw [linearFormVariance_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (∑ a, t a j) ^ 2 = ∑ a, ∑ b, t a j * t b j := by rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ i, (∑ a, t a j * D a i) ^ 2) = ∑ a, ∑ b, t a j * t b j * ∑ i, D a i * D b i := by
    have h3 (i : ι) : (∑ a, t a j * D a i) ^ 2 =
        ∑ a, ∑ b, t a j * t b j * (D a i * D b i) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [h3, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, h2, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [layerVariance_one p (normalizedGram D a b), normalizedGram_apply]
  ring

theorem linearFormVariance_nonneg (p : ℕ → InitHyperparams) (h : ℕ) (D : A → ι → ℝ)
    (t : A → κ → ℝ) : 0 ≤ linearFormVariance p h D t := by
  have h0 := layerVariance_nonneg (p := p) (r := 1) le_rfl h fun _ _ => zero_le_one
  rw [linearFormVariance_eq]
  positivity

/-- The law of the mean square of a linear combination of the outputs of one layer. -/
theorem map_meanSq_sum_mul_preactivation (p : InitHyperparams) (D : A → ι → ℝ) (u : A → ℝ) :
    (layerGaussianInit p ι κ).map (fun q =>
      (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) / Fintype.card κ) =
      ((chiSquaredMeasure (Fintype.card κ)).map (· / (Fintype.card κ : ℝ))).map fun r =>
        (p.biasVariance * (∑ a, u a) ^ 2 +
          p.weightVariance * ((∑ i, (∑ a, u a * D a i) ^ 2) / Fintype.card ι)) * r := by
  have h := congrArg (fun μ => μ.map fun y : κ → ℝ => (∑ j, y j ^ 2 : ℝ) / Fintype.card κ)
    (map_sum_mul_preactivation_layerGaussianInit (κ := κ) p D u)
  have hm : Measurable fun (q : LayerParams ι κ) (j : κ) =>
      ∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) j := by
    simp only [sum_mul_preactivation]
    fun_prop
  rw [Measure.map_map (by fun_prop) hm, map_sum_sq_div_card_pi_gaussianReal] at h
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine h.trans ?_
  congr 1
  ext r
  simp [Real.norm_eq_abs, sq_abs]

/-- The mean square of a linear combination of the outputs of one layer is square integrable. -/
theorem memLp_two_meanSq_sum_mul_preactivation (p : InitHyperparams) (D : A → ι → ℝ) (u : A → ℝ) :
    MemLp (fun q : LayerParams ι κ =>
      (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) / Fintype.card κ) 2
      (layerGaussianInit p ι κ) := by
  have hm : Measurable fun q : LayerParams ι κ =>
      (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) /
        (Fintype.card κ : ℝ) := by
    simp only [sum_mul_preactivation]
    fun_prop
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (integrable_map_measure (g := fun y : ℝ => y ^ 2) (by fun_prop) hm.aemeasurable).1 ?_
  rw [map_meanSq_sum_mul_preactivation, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, mul_pow] using
    (integrable_div_pow_chiSquaredMeasure (Nat.cast_nonneg (Fintype.card κ)) 2).const_mul _

/-- The mean of the mean square of a linear combination of the outputs of one layer. -/
theorem integral_meanSq_sum_mul_preactivation [Nonempty κ] (p : InitHyperparams) (D : A → ι → ℝ)
    (u : A → ℝ) :
    ∫ q, (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) / Fintype.card κ
        ∂layerGaussianInit p ι κ =
      p.biasVariance * (∑ a, u a) ^ 2 +
        p.weightVariance * ((∑ i, (∑ a, u a * D a i) ^ 2) / Fintype.card ι) := by
  have hm : Measurable fun q : LayerParams ι κ =>
      (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) /
        (Fintype.card κ : ℝ) := by
    simp only [sum_mul_preactivation]
    fun_prop
  have h1 := integral_div_pow_chiSquaredMeasure
    (Nat.cast_pos.2 (Fintype.card_pos (α := κ)) : (0 : ℝ) < Fintype.card κ) 1
  rw [← integral_map (f := fun y : ℝ => y) hm.aemeasurable (by fun_prop),
    map_meanSq_sum_mul_preactivation, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), integral_const_mul]
  simp only [pow_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, zero_div, add_zero] at h1
  rw [h1, mul_one]

/-- The variance of the mean square of a linear combination of the outputs of one layer. -/
theorem variance_meanSq_sum_mul_preactivation (p : InitHyperparams) (D : A → ι → ℝ) (u : A → ℝ) :
    Var[fun q : LayerParams ι κ =>
        (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) / Fintype.card κ;
        layerGaussianInit p ι κ] =
      2 / Fintype.card κ * (p.biasVariance * (∑ a, u a) ^ 2 +
        p.weightVariance * ((∑ i, (∑ a, u a * D a i) ^ 2) / Fintype.card ι)) ^ 2 := by
  have hm : Measurable fun q : LayerParams ι κ =>
      (∑ i, (∑ a, u a * (DenseLayer.ofParams q).preactivation (D a) i) ^ 2) /
        (Fintype.card κ : ℝ) := by
    simp only [sum_mul_preactivation]
    fun_prop
  have h1 := variance_div_chiSquaredMeasure (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  have h2 := variance_map (X := fun y : ℝ => y) (by fun_prop) hm.aemeasurable (μ :=
    layerGaussianInit p ι κ)
  refine h2.symm.trans ?_
  rw [map_meanSq_sum_mul_preactivation, variance_map (by fun_prop) (by fun_prop),
    variance_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]
  rw [variance_const_mul, h1, mul_comm]

/-! ### One step of the recursion -/

section Step

variable (p : ℕ → InitHyperparams) (h : ℕ) (D : A → ι → ℝ)
variable {κ' : Type*} [Fintype κ'] (t' : A → κ' → ℝ)

/-- The variance of a linear form of a network in terms of the network without its first layer. -/
theorem linearFormVariance_succ : linearFormVariance p (h + 1) D t' =
    layerVariance (fun l => p (l + 1)) 0 1 h * ∑ j, (∑ a, t' a j) ^ 2 +
      (∏ i ∈ Finset.range (h + 1), ((p (i + 1)).weightVariance : ℝ)) *
        ∑ j, ((p 0).biasVariance * (∑ a, t' a j) ^ 2 +
          (p 0).weightVariance * ((∑ i, (∑ a, t' a j * D a i) ^ 2) / Fintype.card ι)) := by
  rw [linearFormVariance_eq, layerVariance_one_succ, layerVariance_one,
    Finset.prod_range_succ' _ (h + 1), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The variance of a linear form given the outputs of the first layer is square integrable. -/
theorem memLp_two_linearFormVariance_preactivation :
    MemLp (fun q : LayerParams ι κ => linearFormVariance (fun l => p (l + 1)) h
      (fun a => (DenseLayer.ofParams q).preactivation (D a)) t') 2
      (layerGaussianInit (p 0) ι κ) := by
  simp only [linearFormVariance_eq]
  exact (memLp_const _).add ((memLp_finsetSum _ fun j _ =>
    memLp_two_meanSq_sum_mul_preactivation (p 0) D fun a => t' a j).const_mul _)

/-- The mean of the variance of a linear form given the outputs of the first layer. -/
theorem integral_linearFormVariance_preactivation [Nonempty κ] :
    ∫ q : LayerParams ι κ, linearFormVariance (fun l => p (l + 1)) h
        (fun a => (DenseLayer.ofParams q).preactivation (D a)) t' ∂layerGaussianInit (p 0) ι κ =
      linearFormVariance p (h + 1) D t' := by
  have hint := fun j => (memLp_two_meanSq_sum_mul_preactivation (κ := κ) (p 0) D
    fun a => t' a j).integrable one_le_two
  simp only [linearFormVariance_eq (fun l => p (l + 1))]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => hint j).const_mul _),
    integral_const, integral_const_mul, integral_finsetSum _ fun j _ => hint j, probReal_univ,
    one_smul, linearFormVariance_succ]
  simp only [integral_meanSq_sum_mul_preactivation (κ := κ) (p 0) D]

/-- The variance of a linear form given the outputs of the first layer of width `k` has relative
fluctuations of order `√(2 / k)`, uniformly in the linear form. -/
theorem variance_linearFormVariance_preactivation_le :
    Var[fun q : LayerParams ι κ => linearFormVariance (fun l => p (l + 1)) h
        (fun a => (DenseLayer.ofParams q).preactivation (D a)) t'; layerGaussianInit (p 0) ι κ] ≤
      2 / Fintype.card κ * linearFormVariance p (h + 1) D t' ^ 2 := by
  have hv := variance_sum_le_mul_sq_sum (P := layerGaussianInit (p 0) ι κ) (s := Finset.univ)
    (fun j _ => memLp_two_meanSq_sum_mul_preactivation (κ := κ) (p 0) D fun a => t' a j)
    (v := fun j => (p 0).biasVariance * (∑ a, t' a j) ^ 2 +
      (p 0).weightVariance * ((∑ i, (∑ a, t' a j * D a i) ^ 2) / Fintype.card ι))
    (fun j _ => by positivity)
    fun j _ => (variance_meanSq_sum_mul_preactivation (κ := κ) (p 0) D fun a => t' a j).le
  have h0 := layerVariance_nonneg (p := fun l => p (l + 1)) (r := 1) le_rfl h
    fun _ _ => zero_le_one
  simp only [linearFormVariance_eq (fun l => p (l + 1))]
  rw [variance_const_add ((memLp_finsetSum _ fun j _ => memLp_two_meanSq_sum_mul_preactivation
    (κ := κ) (p 0) D fun a => t' a j).aestronglyMeasurable.const_mul _),
    variance_const_mul, linearFormVariance_succ]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
  rw [mul_left_comm, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2

end Step

end LinearForm

/-! ### Averaging the error -/

section Averaging

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U φ : Ω → ℝ}

theorem one_le_prod_one_add_div (L : List ℕ) : 1 ≤ (L.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons k L ih =>
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ih

/-- Averaging the quadratic error bound: if `φ` exceeds `exp (-U / 2)` by at most
`U² / 8 * (C - 1)` and the variance of `U` is at most `c (𝔼 U)²`, then `𝔼 φ` exceeds
`exp (-𝔼 U / 2)` by at most `(𝔼 U)² / 8 * ((1 + c) * C - 1)`. -/
theorem integral_sub_exp_neg_mem_Icc_of_mem_Icc (hU : MemLp U 2 P) (hU0 : 0 ≤ᵐ[P] U)
    (hφ : Integrable φ P) {C c : ℝ} (hC : 1 ≤ C)
    (h : ∀ ω, φ ω - Real.exp (-(U ω / 2)) ∈ Set.Icc 0 (U ω ^ 2 / 8 * (C - 1)))
    (hc : variance U P ≤ c * (∫ ω, U ω ∂P) ^ 2) :
    ∫ ω, φ ω ∂P - Real.exp (-((∫ ω, U ω ∂P) / 2)) ∈
      Set.Icc 0 ((∫ ω, U ω ∂P) ^ 2 / 8 * ((1 + c) * C - 1)) := by
  have hV : MemLp (fun ω => U ω / 2) 2 P := by
    simpa only [div_eq_mul_inv, mul_comm] using hU.const_mul (2 : ℝ)⁻¹
  have hV0 : 0 ≤ᵐ[P] fun ω => U ω / 2 := hU0.mono fun ω hω => div_nonneg hω zero_le_two
  have he := integrable_exp_neg_of_nonneg hV.aestronglyMeasurable hV0
  have h1 := integral_exp_neg_sub_exp_neg_integral_mem_Icc hV hV0
  have hvar : variance (fun ω => U ω / 2) P = variance U P / 4 := by
    simp only [div_eq_inv_mul, variance_const_mul]
    norm_num
  have h2 : ∫ ω, U ω ^ 2 ∂P = variance U P + (∫ ω, U ω ∂P) ^ 2 := by
    rw [variance_eq_sub hU]
    simp
  have h3 : ∫ ω, φ ω ∂P - ∫ ω, Real.exp (-(U ω / 2)) ∂P ∈
      Set.Icc 0 ((∫ ω, U ω ^ 2 ∂P) / 8 * (C - 1)) := by
    rw [← integral_sub hφ he, ← integral_div, ← integral_mul_const]
    exact ⟨integral_nonneg fun ω => (h ω).1, integral_mono (hφ.sub he)
      ((hU.integrable_sq.div_const 8).mul_const _) fun ω => (h ω).2⟩
  rw [integral_div, hvar] at h1
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_right hc (show 0 ≤ C by linarith)
  constructor
  · linarith [h1.1, h3.1]
  · have h5 := h1.2
    have h6 := h3.2
    linear_combination h5 + h6 + h4 / 8

/-- Averaging the linear error bound: if `φ` differs from `exp (-U / 2)` by at most `U / 2 * s` and
the variance of `U` is at most `c (𝔼 U)²`, then `𝔼 φ` differs from `exp (-𝔼 U / 2)` by at most
`𝔼 U / 2 * (√c + s)`. -/
theorem abs_integral_sub_exp_neg_le (hU : MemLp U 2 P) (hU0 : 0 ≤ᵐ[P] U) (hφ : Integrable φ P)
    {s c : ℝ} (h : ∀ ω, |φ ω - Real.exp (-(U ω / 2))| ≤ U ω / 2 * s)
    (hc : variance U P ≤ c * (∫ ω, U ω ∂P) ^ 2) :
    |∫ ω, φ ω ∂P - Real.exp (-((∫ ω, U ω ∂P) / 2))| ≤ (∫ ω, U ω ∂P) / 2 * (√c + s) := by
  have hV : MemLp (fun ω => U ω / 2) 2 P := by
    simpa only [div_eq_mul_inv, mul_comm] using hU.const_mul (2 : ℝ)⁻¹
  have hV0 : 0 ≤ᵐ[P] fun ω => U ω / 2 := hU0.mono fun ω hω => div_nonneg hω zero_le_two
  have hi := hU.integrable one_le_two
  have hm := integral_nonneg_of_ae hU0
  have he := integrable_exp_neg_of_nonneg hV.aestronglyMeasurable hV0
  have h1 := abs_integral_exp_neg_sub_exp_neg_integral_le (hV.integrable one_le_two) hV0
  have h2 := TauCeti.integral_abs_sub_integral_le_sqrt_variance hV
  have hvar : variance (fun ω => U ω / 2) P = variance U P / 4 := by
    simp only [div_eq_inv_mul, variance_const_mul]
    norm_num
  have h3 : √(variance U P / 4) ≤ √c * ((∫ ω, U ω ∂P) / 2) := by
    rw [← Real.sqrt_sq (div_nonneg hm zero_le_two), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by linear_combination hc / 4)
  have h4 : |∫ ω, φ ω ∂P - ∫ ω, Real.exp (-(U ω / 2)) ∂P| ≤ (∫ ω, U ω ∂P) / 2 * s := by
    rw [← integral_sub hφ he, ← integral_div, ← integral_mul_const]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hφ.sub he).abs ((hi.div_const 2).mul_const s) h)
  rw [hvar] at h2
  rw [integral_div] at h1
  simp only [integral_div] at h1 h2
  have h5 := abs_sub_le (∫ ω, φ ω ∂P) (∫ ω, Real.exp (-(U ω / 2)) ∂P)
    (Real.exp (-((∫ ω, U ω ∂P) / 2)))
  linear_combination h5 + h4 + h1 + h2 + h3

end Averaging

namespace MLPShape

variable {m n : ℕ}

theorem measurable_sum_mul_eval_linear (S : MLPShape m n) (D : A → Fin m → ℝ)
    (t : A → Fin n → ℝ) : Measurable fun θ => ∑ a, ∑ j, t a j * S.eval id θ (D a) j :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp ((S.measurable_eval measurable_id).comp
      (measurable_id.prodMk measurable_const))).const_mul _

/-- The characteristic function of the outputs on a batch is real, because their law is
symmetric. -/
theorem integral_cexp_eval_linear (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (D : A → Fin m → ℝ) (t : A → Fin n → ℝ) :
    ∫ θ, Complex.exp ((∑ a, ∑ j, t a j * S.eval id θ (D a) j : ℝ) * Complex.I)
        ∂S.gaussianInit (S.layerwiseHyperparams p) =
      (∫ θ, Real.cos (∑ a, ∑ j, t a j * S.eval id θ (D a) j)
        ∂S.gaussianInit (S.layerwiseHyperparams p) : ℝ) := by
  have hm := S.measurable_sum_mul_eval_linear D t
  have hsin : ∫ θ, Real.sin (∑ a, ∑ j, t a j * S.eval id θ (D a) j)
      ∂S.gaussianInit (S.layerwiseHyperparams p) = 0 :=
    S.integral_eval_linear_eq_zero_of_odd p D (F := fun z => Real.sin (∑ a, ∑ j, t a j * z a j))
      (Continuous.stronglyMeasurable (by fun_prop)) fun z => by
        simp [Finset.sum_neg_distrib]
  have hc : Integrable (fun θ => ((Real.cos (∑ a, ∑ j, t a j * S.eval id θ (D a) j) : ℝ) : ℂ))
      (S.gaussianInit (S.layerwiseHyperparams p)) :=
    (Integrable.of_bound (Real.measurable_cos.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun θ => Real.abs_cos_le_one _)).ofReal
  have hs : Integrable (fun θ => ((Real.sin (∑ a, ∑ j, t a j * S.eval id θ (D a) j) : ℝ) : ℂ))
      (S.gaussianInit (S.layerwiseHyperparams p)) :=
    (Integrable.of_bound (Real.measurable_sin.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun θ => Real.abs_sin_le_one _)).ofReal
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [integral_add hc (hs.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, hsin]
  simp

/-- Without hidden layers the linear form is a Gaussian variable. -/
theorem integral_cos_eval_linear_output (p : ℕ → InitHyperparams) (D : A → Fin m → ℝ)
    (t : A → Fin n → ℝ) :
    ∫ θ, Real.cos (∑ a, ∑ j, t a j * (output : MLPShape m n).eval id θ (D a) j)
        ∂output.gaussianInit ((output : MLPShape m n).layerwiseHyperparams p) =
      Real.exp (-(linearFormVariance p 0 D t / 2)) := by
  have h1 (q : LayerParams (Fin m) (Fin n)) :
      ∑ a, ∑ j, t a j * (DenseLayer.ofParams q).preactivation (D a) j =
        ∑ j, ((∑ a, t a j) * q.2 j + ∑ i, q.1 j i * ∑ a, t a j * D a i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_mul_preactivation (fun a => t a j) D q j
  have h2 := integral_cos_gaussianReal 0 (∑ j, ((p 0).biasVariance * ‖∑ a, t a j‖₊ ^ 2 +
    (p 0).weightVariance * ((∑ i, ‖∑ a, t a j * D a i‖₊ ^ 2) / Fintype.card (Fin m)))) 1
  rw [← map_sum_bias_add_weight_layerGaussianInit, integral_map (by fun_prop) (by fun_prop)] at h2
  simp only [one_mul, ← h1, one_pow, mul_one, Real.cos_zero] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rw [linearFormVariance_eq, layerVariance_zero]
    congr 1
    simp [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

theorem integrable_cos_eval_linear_hidden {k : ℕ} (tail : MLPShape k n) (p : ℕ → InitHyperparams)
    (D : A → Fin m → ℝ) (t : A → Fin n → ℝ) :
    Integrable (fun q : LayerParams (Fin m) (Fin k) × tail.Params => Real.cos (∑ a, ∑ j, t a j *
      tail.eval id q.2 ((DenseLayer.ofParams q.1).preactivation (D a)) j))
      ((layerGaussianInit (p 0) (Fin m) (Fin k)).prod
        (tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))) :=
  Integrable.of_bound (Real.measurable_cos.comp
    ((hidden tail).measurable_sum_mul_eval_linear D t)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)

/-- The characteristic function of a network as a mean over its first layer. -/
theorem integral_cos_eval_linear_hidden {k : ℕ} (tail : MLPShape k n) (p : ℕ → InitHyperparams)
    (D : A → Fin m → ℝ) (t : A → Fin n → ℝ) :
    ∫ θ, Real.cos (∑ a, ∑ j, t a j * (hidden tail).eval id θ (D a) j)
        ∂(hidden tail).gaussianInit ((hidden tail).layerwiseHyperparams p) =
      ∫ q, (∫ θ, Real.cos (∑ a, ∑ j, t a j *
          tail.eval id θ ((DenseLayer.ofParams q).preactivation (D a)) j)
            ∂tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))
        ∂layerGaussianInit (p 0) (Fin m) (Fin k) :=
  integral_prod (μ := layerGaussianInit (p 0) (Fin m) (Fin k))
    (ν := tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))
    (fun q => Real.cos (∑ a, ∑ j, t a j *
      tail.eval id q.2 ((DenseLayer.ofParams q.1).preactivation (D a)) j))
    (integrable_cos_eval_linear_hidden tail p D t)

/-- The mean over the first layer of the characteristic function of the remaining network exists. -/
theorem integrable_integral_cos_eval_linear {k : ℕ} (tail : MLPShape k n) (p : ℕ → InitHyperparams)
    (D : A → Fin m → ℝ) (t : A → Fin n → ℝ) :
    Integrable (fun q => ∫ θ, Real.cos (∑ a, ∑ j, t a j *
      tail.eval id θ ((DenseLayer.ofParams q).preactivation (D a)) j)
        ∂tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))
      (layerGaussianInit (p 0) (Fin m) (Fin k)) :=
  (integrable_cos_eval_linear_hidden tail p D t).integral_prod_left

/-- **Gaussian approximation of the outputs on a batch at finite width.** Let `U` be the variance of
the linear form `∑ a, ∑ j, t a j * z a j` in the outputs. The characteristic function at `t` is at
least `exp (-U / 2)`, its value for the Gaussian law with the same covariance. It exceeds this value
by at most `U² / 8 * (∏ (1 + 2 / n) - 1)`, where `n` runs over the hidden widths. -/
theorem integral_cos_eval_linear_sub_mem_Icc (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (hS : ∀ k ∈ S.hiddenWidths, 0 < k) (D : A → Fin m → ℝ) (t : A → Fin n → ℝ) :
    ∫ θ, Real.cos (∑ a, ∑ j, t a j * S.eval id θ (D a) j)
        ∂S.gaussianInit (S.layerwiseHyperparams p) -
          Real.exp (-(linearFormVariance p S.hiddenWidths.length D t / 2)) ∈
      Set.Icc 0 (linearFormVariance p S.hiddenWidths.length D t ^ 2 / 8 *
        ((S.hiddenWidths.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod - 1)) := by
  induction S generalizing p with
  | output =>
    rw [integral_cos_eval_linear_output, hiddenWidths_output, List.length_nil, sub_self]
    simp
  | @hidden m n k tail ih =>
    have : Nonempty (Fin k) := ⟨⟨0, hS k (by simp)⟩⟩
    have hv := variance_linearFormVariance_preactivation_le (κ := Fin k) p
      tail.hiddenWidths.length D t
    rw [← integral_linearFormVariance_preactivation (κ := Fin k)] at hv
    have hstep := integral_sub_exp_neg_mem_Icc_of_mem_Icc
      (memLp_two_linearFormVariance_preactivation (κ := Fin k) p tail.hiddenWidths.length D t)
      (ae_of_all _ fun q => linearFormVariance_nonneg _ _ _ t)
      (integrable_integral_cos_eval_linear tail p D t)
      (one_le_prod_one_add_div tail.hiddenWidths)
      (fun q => ih (fun l => p (l + 1)) (fun k hk => hS k (List.mem_cons_of_mem _ hk))
        (fun a => (DenseLayer.ofParams q).preactivation (D a)) t)
      hv
    rw [integral_linearFormVariance_preactivation, ← integral_cos_eval_linear_hidden] at hstep
    simpa [Fintype.card_fin] using hstep

/-- **A bound on the Gaussian approximation that is linear in the variance `U`** of the linear form.
It is better than `integral_cos_eval_linear_sub_mem_Icc` when `U` is large. -/
theorem abs_integral_cos_eval_linear_sub_le (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (hS : ∀ k ∈ S.hiddenWidths, 0 < k) (D : A → Fin m → ℝ) (t : A → Fin n → ℝ) :
    |∫ θ, Real.cos (∑ a, ∑ j, t a j * S.eval id θ (D a) j)
        ∂S.gaussianInit (S.layerwiseHyperparams p) -
          Real.exp (-(linearFormVariance p S.hiddenWidths.length D t / 2))| ≤
      linearFormVariance p S.hiddenWidths.length D t / 2 *
        (S.hiddenWidths.map fun k : ℕ => √(2 / (k : ℝ))).sum := by
  induction S generalizing p with
  | output =>
    rw [integral_cos_eval_linear_output, hiddenWidths_output, List.length_nil, sub_self]
    simp
  | @hidden m n k tail ih =>
    have : Nonempty (Fin k) := ⟨⟨0, hS k (by simp)⟩⟩
    have hv := variance_linearFormVariance_preactivation_le (κ := Fin k) p
      tail.hiddenWidths.length D t
    rw [← integral_linearFormVariance_preactivation (κ := Fin k)] at hv
    have hstep := abs_integral_sub_exp_neg_le
      (memLp_two_linearFormVariance_preactivation (κ := Fin k) p tail.hiddenWidths.length D t)
      (ae_of_all _ fun q => linearFormVariance_nonneg _ _ _ t)
      (integrable_integral_cos_eval_linear tail p D t)
      (fun q => ih (fun l => p (l + 1)) (fun k hk => hS k (List.mem_cons_of_mem _ hk))
        (fun a => (DenseLayer.ofParams q).preactivation (D a)) t)
      hv
    rw [integral_linearFormVariance_preactivation, ← integral_cos_eval_linear_hidden] at hstep
    simpa [Fintype.card_fin] using hstep

end MLPShape

end NeuralNetwork

end

end
