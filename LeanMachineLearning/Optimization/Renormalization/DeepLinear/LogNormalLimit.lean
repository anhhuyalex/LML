/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInDistributionProd
import LeanMachineLearning.ForMathlib.Probability.Distributions.ChiSquaredLog
import LeanMachineLearning.ForMathlib.Probability.Distributions.LogProductGaussianLimit
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ComplexProdOneAdd
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import LeanMachineLearning.ForMathlib.Probability.Distributions.ChiSquaredMean
import Mathlib.Probability.Independence.InfinitePi

/-!
# The log-normal limit of deep linear networks

When the depth grows together with the widths, the output of a deep linear network on one input is
not Gaussian in the limit. If the hidden widths `n` tend to infinity uniformly and `∑ 1 / n → r`,
then the random variance of the output, divided by its mean, tends to the log-normal law `exp s`
with `s ∼ N(-r, 2 r)`. For `r = 0` this is the Gaussian limit.

The moments of the output converge too, see
`NeuralNetwork.MLPShape.tendsto_integral_prod_eval_linear_even`. They do not determine the limit,
because a log-normal law is not determined by its moments.

## Main results

* `NeuralNetwork.tendstoInDistribution_sum_log_layerFactorLaw`: the limit of the logarithm of the
  product of the factors.
* `NeuralNetwork.MLPShape.tendstoInDistribution_eval_linear_logNormal`: the limit of the output.
* `NeuralNetwork.MLPShape.tendstoInDistribution_log_meanSq_eval_linear`: the limit of the logarithm
  of the mean square of the output when the output dimension grows as well.

## References

* B. Hanin, M. Nica, *Products of many large random matrices and gradients in deep neural networks*,
  arXiv:1812.05994v1, Theorem 1. The theorem there allows weights that are not Gaussian and contains
  a rate of convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped NNReal Topology

namespace NeuralNetwork

/-- The first `h` factors are independent with laws `χ²_{w j} / w j`. -/
theorem map_fin_layerFactorLaw (w : ℕ → ℕ) (h : ℕ) :
    (layerFactorLaw w).map (fun r (j : Fin h) => r j) =
      Measure.pi fun j : Fin h => (chiSquaredMeasure (w j)).map (· / (w j : ℝ)) := by
  rw [layerFactorLaw_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

variable {I : Type*} {l : Filter I} {h : I → ℕ} {w : I → ℕ → ℕ} {r : ℝ≥0}

/-- The limit theorem for the factors when all widths are positive. -/
private theorem tendstoInDistribution_sum_log_layerFactorLaw_of_pos [l.IsCountablyGenerated]
    (h0 : ∀ i j, 0 < w i j) (hw : ∀ N, ∀ᶠ i in l, ∀ j < h i, N ≤ w i j)
    (hr : Tendsto (fun i => ∑ j ∈ Finset.range (h i), (w i j : ℝ)⁻¹) l (𝓝 r)) :
    TendstoInDistribution (fun i x => ∑ j ∈ Finset.range (h i), Real.log (x j)) l
      (fun s : ℝ => s) (fun i => layerFactorLaw (w i)) (gaussianReal (-r) (2 * r)) := by
  have hc (i : I) (j : Fin (h i)) : (0 : ℝ) < w i j := Nat.cast_pos.2 (h0 i j)
  have hr' : Tendsto (fun i => ∑ j : Fin (h i), (w i j : ℝ)⁻¹) l (𝓝 r) := by
    simpa only [← Fin.sum_univ_eq_sum_range (fun j => (w _ j : ℝ)⁻¹)] using hr
  have hsq : Tendsto (fun i => ∑ j : Fin (h i), ((w i j : ℝ)⁻¹) ^ 2) l (𝓝 0) := by
    refine (tendsto_sum_norm_sq_zero (z := fun i (j : Fin (h i)) => (w i j : ℝ)⁻¹)
      (C := r + 1) (fun ε hε => ?_) ?_).congr fun i => by simp
    · obtain ⟨N, hN, hN0⟩ := ((tendsto_inv_atTop_nhds_zero_nat.eventually_le_const hε).and
        (eventually_gt_atTop 0)).exists
      filter_upwards [hw N] with i hi j
      rw [norm_inv, Real.norm_natCast]
      have : (N : ℝ) ≤ w i j := Nat.cast_le.2 (hi j j.isLt)
      exact le_trans (by gcongr) hN
    · filter_upwards [hr'.eventually_le_const (lt_add_one (r : ℝ))] with i hi
      simpa using hi
  have hlim := tendstoInDistribution_sum_log_pi (l := l) (v := 2 * r)
    (fun i (j : Fin (h i)) => (chiSquaredMeasure (w i j)).map (· / (w i j : ℝ)))
    (fun i j => (ae_map_iff (by fun_prop) measurableSet_Ioi).2
      (ae_pos_div_chiSquaredMeasure (hc i j)))
    (fun i j => (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      (by simpa using memLp_div_chiSquaredMeasure (hc i j).le four_ne_zero))
    (fun i j => by
      rw [integral_map (by fun_prop) (by fun_prop)]
      simpa using integral_div_pow_chiSquaredMeasure (hc i j) 1)
    (by
      refine (hr'.const_mul 2).congr fun i => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_map (by fun_prop) (by fun_prop),
        integral_div_sub_one_sq_chiSquaredMeasure (hc i j), div_eq_mul_inv])
    (by
      refine squeeze_zero (fun i => Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
        Even.pow_nonneg (by decide) _) (fun i => ?_) (by simpa using hsq.const_mul 60)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_map (by fun_prop) (by fun_prop),
        integral_div_sub_one_pow_four_chiSquaredMeasure (hc i j)]
      have h1 : (1 : ℝ) ≤ w i j := Nat.one_le_cast.2 (h0 i j)
      have h2 : 48 / (w i j : ℝ) ^ 3 ≤ 48 / (w i j : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ h1 (by norm_num))
      exact (add_le_add_right h2 _).trans_eq (by ring))
  refine hlim.congr_map (fun i => Measurable.aemeasurable (by fun_prop)) (by fun_prop)
    (Eventually.of_forall fun i => ?_) ?_
  · rw [← map_fin_layerFactorLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    exact Fin.sum_univ_eq_sum_range (fun j => Real.log (x j)) (h i)
  · congr 2
    push_cast
    ring

/-- **The logarithm of the product of the factors is asymptotically Gaussian.** If the widths tend
to infinity uniformly and `∑ 1 / w → r`, then `∑ log r_j` tends in distribution to `N(-r, 2 r)`. -/
theorem tendstoInDistribution_sum_log_layerFactorLaw [l.IsCountablyGenerated]
    (hw : ∀ N, ∀ᶠ i in l, ∀ j < h i, N ≤ w i j)
    (hr : Tendsto (fun i => ∑ j ∈ Finset.range (h i), (w i j : ℝ)⁻¹) l (𝓝 r)) :
    TendstoInDistribution (fun i x => ∑ j ∈ Finset.range (h i), Real.log (x j)) l
      (fun s : ℝ => s) (fun i => layerFactorLaw (w i)) (gaussianReal (-r) (2 * r)) := by
  have hmax : ∀ᶠ i in l, ∀ j < h i, max 1 (w i j) = w i j := by
    filter_upwards [hw 1] with i hi j hj using max_eq_right (hi j hj)
  refine (tendstoInDistribution_sum_log_layerFactorLaw_of_pos (l := l) (h := h) (r := r)
    (w := fun i j => max 1 (w i j)) (fun i j => by positivity) (fun N => ?_)
    (hr.congr' ?_)).congr_map (fun i => Measurable.aemeasurable (by fun_prop)) (by fun_prop) ?_ rfl
  · filter_upwards [hw N] with i hi j hj using (hi j hj).trans (le_max_right _ _)
  · filter_upwards [hmax] with i hi
    exact Finset.sum_congr rfl fun j hj => by rw [hi j (Finset.mem_range.1 hj)]
  · filter_upwards [hmax] with i hi
    have hF : Measurable fun x : Fin (h i) → ℝ => ∑ j, Real.log (x j) := by fun_prop
    have h1 (u : ℕ → ℕ) : (layerFactorLaw u).map
        (fun x => ∑ j ∈ Finset.range (h i), Real.log (x j)) =
          (Measure.pi fun j : Fin (h i) => (chiSquaredMeasure (u j)).map (· / (u j : ℝ))).map
            fun x => ∑ j, Real.log (x j) := by
      rw [← map_fin_layerFactorLaw, Measure.map_map hF (by fun_prop)]
      congr 1
      ext x
      exact (Fin.sum_univ_eq_sum_range (fun j => Real.log (x j)) (h i)).symm
    rw [h1, h1]
    congr 3 with j
    simp only [hi j j.isLt]

namespace MLPShape

variable {m : I → ℕ} (p : I → ℕ → InitHyperparams) (x : ∀ i, Fin (m i) → ℝ) {v : ℝ}

/-- **The log-normal limit of the output.** There are no biases, the hidden widths `k` tend to
infinity uniformly with `∑ 1 / k → r`, and the variance at infinite width tends to `v`. Then the
output on one input tends in distribution to `√(v exp s) • g`, where `s ∼ N(-r, 2 r)` and `g` is an
independent standard Gaussian vector. The depth may stay bounded; then `r = 0`. -/
theorem tendstoInDistribution_eval_linear_logNormal [l.IsCountablyGenerated] {n : ℕ}
    (S : ∀ i, MLPShape (m i) n) (hp : ∀ i, ∀ j < (S i).depth, (p i j).biasVariance = 0)
    (hS : ∀ N, ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths, N ≤ k)
    (hr : Tendsto (fun i => ((S i).hiddenWidths.map fun k : ℕ => (k : ℝ)⁻¹).sum) l (𝓝 r))
    (hv : Tendsto (fun i => (∏ j ∈ Finset.range (S i).depth, ((p i j).weightVariance : ℝ)) *
      ((∑ j, x i j ^ 2) / m i)) l (𝓝 v)) :
    TendstoInDistribution (fun i θ => (S i).eval id θ (x i)) l
      (fun (z : ℝ × (Fin n → ℝ)) j => √(v * Real.exp z.1) * z.2 j)
      (fun i => (S i).gaussianInit ((S i).layerwiseHyperparams (p i)))
      ((gaussianReal (-r) (2 * r)).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  set w : I → ℕ → ℕ := fun i j => (S i).hiddenWidths.getD j 0 with hwdef
  set c : I → ℝ := fun i => (∏ j ∈ Finset.range (S i).depth, ((p i j).weightVariance : ℝ)) *
    ((∑ j, x i j ^ 2) / m i)
  have hget (i : I) (j : ℕ) (hj : j < (S i).hiddenWidths.length) :
      (S i).hiddenWidths[j] = w i j := (List.getD_eq_getElem _ _ hj).symm
  have hlog := tendstoInDistribution_sum_log_layerFactorLaw (l := l) (r := r) (w := w)
    (h := fun i => (S i).hiddenWidths.length) (fun N => by
      filter_upwards [hS N] with i hi j hj
      rw [← hget i j hj]
      exact hi _ (List.getElem_mem hj)) (hr.congr fun i => by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (w i j : ℝ)⁻¹)]
      refine (Fin.sum_univ_fun_getElem (S i).hiddenWidths fun k : ℕ => (k : ℝ)⁻¹).symm.trans ?_
      exact Finset.sum_congr rfl fun j _ => by rw [← hget i j j.isLt])
  have hjoint := ((hlog.prodMap (tendstoInDistribution_const (l := l)
    (μ' := Measure.pi fun _ : Fin n => gaussianReal 0 1) aemeasurable_id)).const_prodMk hv)
    |>.continuous_comp (g := fun (z : ℝ × ℝ × (Fin n → ℝ)) (j : Fin n) =>
      √(z.1 * Real.exp z.2.1) * z.2.2 j) (by fun_prop)
  refine hjoint.congr_map (fun i => ((S i).measurable_eval measurable_id |>.comp
    (measurable_id.prodMk measurable_const)).aemeasurable) (by fun_prop) ?_ rfl
  filter_upwards [hS 1] with i hi
  refine ((Measure.map_congr ?_).trans ((S i).map_eval_linear_gaussianInit (p i) (x i) (w i)
    (hget i)).symm)
  have hpos := (Measure.quasiMeasurePreserving_fst (μ := layerFactorLaw (w i))
    (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)).ae (ae_pos_layerFactorLaw (w i))
  filter_upwards [hpos] with z hz
  ext j
  have hdepth := (S i).depth_eq_length_hiddenWidths_add_one
  have hexp : Real.exp (∑ j ∈ Finset.range (S i).hiddenWidths.length, Real.log (z.1 j)) =
      ∏ j ∈ Finset.range (S i).hiddenWidths.length, z.1 j := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j hj => Real.exp_log (hz j ?_)
    have hj' := Finset.mem_range.1 hj
    rw [← hget i j hj']
    exact hi _ (List.getElem_mem hj')
  rw [layerVariance_eq_prod _ _ _ fun j hj => hp i j (by omega)]
  simp only [Function.comp_apply, hexp, c, hdepth, id_eq]

/-- **The log-normal limit of the mean square of the output.** Now the output dimension `n` grows
too, and all widths `k` after the input tend to infinity uniformly with `∑ 1 / k → r`. If the
variance at infinite width tends to `v > 0`, then the logarithm of the mean square of the output
tends in distribution to `log v + s` with `s ∼ N(-r, 2 r)`. -/
theorem tendstoInDistribution_log_meanSq_eval_linear [l.IsCountablyGenerated] {n : I → ℕ}
    (S : ∀ i, MLPShape (m i) (n i)) (hp : ∀ i, ∀ j < (S i).depth, (p i j).biasVariance = 0)
    (hS : ∀ N, ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths ++ [n i], N ≤ k)
    (hr : Tendsto (fun i => (((S i).hiddenWidths ++ [n i]).map fun k : ℕ => (k : ℝ)⁻¹).sum) l
      (𝓝 r))
    (hv : Tendsto (fun i => (∏ j ∈ Finset.range (S i).depth, ((p i j).weightVariance : ℝ)) *
      ((∑ j, x i j ^ 2) / m i)) l (𝓝 v)) (hv0 : 0 < v) :
    TendstoInDistribution (fun i θ => Real.log ((∑ j, (S i).eval id θ (x i) j ^ 2) / (n i : ℝ))) l
      (fun s => Real.log v + s) (fun i => (S i).gaussianInit ((S i).layerwiseHyperparams (p i)))
      (gaussianReal (-r) (2 * r)) := by
  set w : I → ℕ → ℕ := fun i j => ((S i).hiddenWidths ++ [n i]).getD j 0 with hwdef
  set c : I → ℝ := fun i => (∏ j ∈ Finset.range (S i).depth, ((p i j).weightVariance : ℝ)) *
    ((∑ j, x i j ^ 2) / m i)
  have hdepth (i : I) := (S i).depth_eq_length_hiddenWidths_add_one
  have hget (i : I) (j : ℕ) (hj : j < ((S i).hiddenWidths ++ [n i]).length) :
      ((S i).hiddenWidths ++ [n i])[j] = w i j := (List.getD_eq_getElem _ _ hj).symm
  have hlog := tendstoInDistribution_sum_log_layerFactorLaw (l := l) (r := r) (w := w)
    (h := fun i => ((S i).hiddenWidths ++ [n i]).length) (fun N => by
      filter_upwards [hS N] with i hi j hj
      rw [← hget i j hj]
      exact hi _ (List.getElem_mem hj)) (hr.congr fun i => by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (w i j : ℝ)⁻¹)]
      refine (Fin.sum_univ_fun_getElem ((S i).hiddenWidths ++ [n i])
        fun k : ℕ => (k : ℝ)⁻¹).symm.trans ?_
      exact Finset.sum_congr rfl fun j _ => by rw [← hget i j j.isLt])
  have hjoint := (hlog.const_prodMk (hv.log hv0.ne')).continuous_comp
    (g := fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  have hmeas (i : I) : Measurable fun θ => (∑ j, (S i).eval id θ (x i) j ^ 2) / (n i : ℝ) := by
    have h := (S i).measurable_eval measurable_id |>.comp
      (measurable_id.prodMk (measurable_const (a := x i)))
    exact (Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp h).pow_const 2).div_const _
  refine hjoint.congr_map (fun i => (hmeas i).log.aemeasurable) (by fun_prop) ?_ rfl
  filter_upwards [hS 1, hv.eventually_const_lt hv0] with i hi hci
  have hlaw := congrArg (Measure.map Real.log) ((S i).map_meanSq_eval_linear_gaussianInit (p i)
    (x i) (w i) (fun j hj => by
      rw [← hget i j (by simp; omega), List.getElem_append_left hj]) (by simp [hwdef]))
  rw [Measure.map_map Real.measurable_log (hmeas i),
    Measure.map_map Real.measurable_log (by fun_prop)] at hlaw
  refine (Measure.map_congr ?_).trans hlaw.symm
  filter_upwards [ae_pos_layerFactorLaw (w i)] with y hy
  have hpos : ∀ j ∈ Finset.range ((S i).hiddenWidths ++ [n i]).length, y j ≠ 0 := fun j hj => by
    refine (hy j ?_).ne'
    rw [← hget i j (Finset.mem_range.1 hj)]
    exact hi _ (List.getElem_mem _)
  simp only [Function.comp_apply]
  have hsplit : ∏ j ∈ Finset.range ((S i).hiddenWidths ++ [n i]).length, y j =
      (∏ j ∈ Finset.range (S i).hiddenWidths.length, y j) * y (S i).hiddenWidths.length := by
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  have hvar := layerVariance_eq_prod (p := p i) (q := (∑ j, x i j ^ 2) / m i) (r := y)
    (S i).hiddenWidths.length fun j hj => hp i j (by have := hdepth i; omega)
  rw [← hdepth i] at hvar
  rw [← Real.log_prod hpos, ← Real.log_mul hci.ne' (Finset.prod_ne_zero_iff.2 hpos)]
  refine congrArg Real.log ?_
  rw [hsplit, hvar, mul_assoc _ (∏ j ∈ _, y j)]

end MLPShape

end NeuralNetwork

end

end
