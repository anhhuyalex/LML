/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.ChiSquaredLog
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.DepthLimits
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import Aesop.BuiltinRules
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.ChiSquaredMean
import LeanMachineLearning.ForMathlib.Probability.ProductMeasure

/-!
# Deep linear networks of bounded width and large depth

At bounded width the typical size of the output and its moments behave differently when the depth
tends to infinity. The product of the factors `r l ∼ χ²_n / n` of the hidden layers has mean one,
but it tends to zero almost surely, at an exponential rate. So at the critical weight variance
`C_W = 1` the output tends to zero in probability, although its covariance does not change with the
depth and its moments of order at least four tend to infinity.

For equal widths `n` the exact rate is `ψ(n / 2) - log (n / 2) < 0`, where `ψ` is the digamma
function.

## Main results

* `NeuralNetwork.ae_tendsto_pow_mul_prod_layerFactorLaw`: the product of the factors tends to zero
  exponentially fast, for all widths between `1` and `N`.
* `NeuralNetwork.ae_tendsto_sum_log_layerFactorLaw_atBot`: its logarithm tends to `-∞`.
* `NeuralNetwork.ae_tendsto_sum_log_div_layerFactorLaw`: the exponential rate for equal widths.
* `NeuralNetwork.ae_tendsto_layerVariance_zero`, `NeuralNetwork.ae_tendsto_layerVariance_atTop`: the
  almost sure threshold in the weight variance.
* `NeuralNetwork.MLPShape.tendstoInDistribution_eval_linear_zero_of_bounded`: the output tends to
  zero in distribution for bounded widths and `C_W ≤ 1`.
* `NeuralNetwork.MLPShape.tendsto_zero_and_moment_atTop`: the output tends to zero while the moments
  of order at least four diverge.

## References

* B. Hanin, M. Nica, *Products of many large random matrices and gradients in deep neural networks*,
  arXiv:1812.05994v1, Section 1.1. The display there for bounded widths has the limit `+∞` for the
  logarithm. The limit is `-∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped NNReal Topology

namespace NeuralNetwork

/-! ### Widths between `1` and `N` -/

/-- The mean of `√(χ²_n / n)` is bounded away from one for `1 ≤ n ≤ N`. -/
theorem exists_integral_sqrt_div_chiSquaredMeasure_le (N : ℕ) : ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    ∀ n : ℕ, 0 < n → n ≤ N → ∫ x, √(x / n) ∂chiSquaredMeasure n ≤ b := by
  induction N with
  | zero => exact ⟨1 / 2, by norm_num, fun n h0 h1 => absurd h1 h0.not_ge⟩
  | succ N ih =>
    obtain ⟨b, hb, h⟩ := ih
    refine ⟨max b (∫ x, √(x / (N + 1 : ℕ)) ∂chiSquaredMeasure (N + 1 : ℕ)),
      ⟨lt_max_of_lt_left hb.1, max_lt hb.2 (integral_sqrt_div_chiSquaredMeasure_lt_one
        (Nat.cast_pos.2 N.succ_pos))⟩, fun n h0 hn => ?_⟩
    rcases hn.lt_or_eq with h1 | rfl
    · exact (h n h0 (Nat.lt_succ_iff.1 h1)).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- The square root of the product of the first factors is integrable. -/
theorem integrable_prod_sqrt_layerFactorLaw (w : ℕ → ℕ) (h : ℕ) :
    Integrable (fun r => ∏ j ∈ Finset.range h, √(r j)) (layerFactorLaw w) := by
  refine (integrable_sqrt_layerVariance_pow w (fun _ => ⟨0, 1⟩) 1 h 1).congr ?_
  filter_upwards [ae_nonneg_layerFactorLaw w] with r h0
  rw [layerVariance_eq_prod _ _ h fun _ _ => rfl, pow_one]
  simp only [NNReal.coe_one, Finset.prod_const_one, one_mul]
  exact Real.sqrt_prod _ fun j _ => h0 j

/-- **The product of the factors tends to zero exponentially fast** when the widths stay between `1`
and `N`. The rate depends only on `N`. -/
theorem ae_tendsto_pow_mul_prod_layerFactorLaw (N : ℕ) : ∃ C : ℝ, 1 < C ∧ ∀ w : ℕ → ℕ,
    (∀ j, 0 < w j) → (∀ j, w j ≤ N) → ∀ᵐ r ∂layerFactorLaw w,
      Tendsto (fun h => C ^ h * ∏ j ∈ Finset.range h, r j) atTop (𝓝 0) := by
  obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ := exists_integral_sqrt_div_chiSquaredMeasure_le N
  refine ⟨b⁻¹, (one_lt_inv₀ hb0).2 hb1, fun w hw0 hwN => ?_⟩
  have hint (h : ℕ) : Integrable (fun r => √b⁻¹ ^ h * ∏ j ∈ Finset.range h, √(r j))
      (layerFactorLaw w) := (integrable_prod_sqrt_layerFactorLaw w h).const_mul _
  have hle (h : ℕ) : ∫ r, √b⁻¹ ^ h * ∏ j ∈ Finset.range h, √(r j) ∂layerFactorLaw w ≤ √b ^ h := by
    rw [integral_const_mul, layerFactorLaw_def, integral_prod_infinitePi _ _
      (φ := fun _ x => √x) fun _ => by fun_prop]
    calc _ ≤ √b⁻¹ ^ h * ∏ j ∈ Finset.range h, b := by
          gcongr with j _
          rw [integral_map (by fun_prop) (by fun_prop)]
          exact hb _ (hw0 j) (hwN j)
      _ = √b ^ h := by
          rw [Finset.prod_const, Finset.card_range, ← mul_pow]
          congr 1
          rw [Real.sqrt_inv, inv_mul_eq_div, Real.div_sqrt]
  have hs : Summable fun h : ℕ => √b ^ h :=
    summable_geometric_of_lt_one (Real.sqrt_nonneg b)
      ((Real.sqrt_lt' one_pos).2 (by simpa using hb1))
  have hae := (ae_summable_and_integrable_tsum_of_nonneg (fun h r => by positivity) hint
    (hs.of_nonneg_of_le (fun h => integral_nonneg fun r => by positivity) hle)).1
  filter_upwards [hae, ae_nonneg_layerFactorLaw w] with r hr h0
  have h1 := hr.tendsto_atTop_zero.pow 2
  rw [zero_pow two_ne_zero] at h1
  refine h1.congr fun h => ?_
  have e : (√b⁻¹ ^ h) ^ 2 = b⁻¹ ^ h := by
    rw [← pow_mul, mul_comm h, pow_mul, Real.sq_sqrt (inv_nonneg.2 hb0.le)]
  rw [mul_pow, e, ← Finset.prod_pow]
  exact congrArg _ (Finset.prod_congr rfl fun j _ => Real.sq_sqrt (h0 j))

/-- For widths between `1` and `N` the product of the factors tends to zero almost surely, although
its mean is one. -/
theorem ae_tendsto_prod_layerFactorLaw_zero {w : ℕ → ℕ} {N : ℕ} (hw0 : ∀ j, 0 < w j)
    (hwN : ∀ j, w j ≤ N) :
    ∀ᵐ r ∂layerFactorLaw w, Tendsto (fun h => ∏ j ∈ Finset.range h, r j) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := ae_tendsto_pow_mul_prod_layerFactorLaw N
  filter_upwards [h w hw0 hwN, ae_nonneg_layerFactorLaw w] with r hr h0
  exact squeeze_zero (fun h => Finset.prod_nonneg fun j _ => h0 j) (fun h =>
    le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => h0 j) (one_le_pow₀ hC.le)) hr

/-- **For bounded widths the logarithm of the product of the factors tends to `-∞`** almost
surely. -/
theorem ae_tendsto_sum_log_layerFactorLaw_atBot {w : ℕ → ℕ} {N : ℕ} (hw0 : ∀ j, 0 < w j)
    (hwN : ∀ j, w j ≤ N) : ∀ᵐ r ∂layerFactorLaw w,
      Tendsto (fun h => ∑ j ∈ Finset.range h, Real.log (r j)) atTop atBot := by
  filter_upwards [ae_tendsto_prod_layerFactorLaw_zero hw0 hwN, ae_pos_layerFactorLaw w]
    with r hr h0
  have h1 : Tendsto (fun h => ∏ j ∈ Finset.range h, r j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall fun h =>
      Finset.prod_pos fun j _ => h0 j (hw0 j)⟩
  refine (Real.tendsto_log_nhdsGT_zero.comp h1).congr fun h => ?_
  exact Real.log_prod fun j _ => (h0 j (hw0 j)).ne'

/-! ### Equal widths -/

/-- **The exponential rate for equal widths.** Almost surely the mean of the logarithms of the first
`h` factors tends to `ψ(n / 2) - log (n / 2)`, which is negative. -/
theorem ae_tendsto_sum_log_div_layerFactorLaw {n : ℕ} (hn : 0 < n) :
    ∀ᵐ r ∂layerFactorLaw fun _ => n,
      Tendsto (fun h : ℕ => (∑ j ∈ Finset.range h, Real.log (r j)) / h) atTop
        (𝓝 (Real.digamma (n / 2) - Real.log (n / 2))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set ν : Measure ℝ := (chiSquaredMeasure n).map (· / (n : ℝ)) with hν
  have hev (j : ℕ) : MeasurePreserving (fun r : ℕ → ℝ => r j) (layerFactorLaw fun _ => n) ν :=
    measurePreserving_eval_infinitePi (fun _ => ν) j
  have hint : Integrable Real.log ν := by
    rw [hν, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact integrable_log_div_chiSquaredMeasure hn'
  have hid (j : ℕ) : IdentDistrib (fun r : ℕ → ℝ => Real.log (r j)) (fun r => Real.log (r 0))
      (layerFactorLaw fun _ => n) (layerFactorLaw fun _ => n) :=
    (IdentDistrib.mk (hev j).aemeasurable (hev 0).aemeasurable
      ((hev j).map_eq.trans (hev 0).map_eq.symm)).comp Real.measurable_log
  have hind : iIndepFun (fun (j : ℕ) (r : ℕ → ℝ) => Real.log (r j)) (layerFactorLaw fun _ => n) :=
    iIndepFun_infinitePi (X := fun _ x => Real.log x) fun _ => Real.measurable_log
  have h := strong_law_ae_real (fun j (r : ℕ → ℝ) => Real.log (r j))
    ((hev 0).integrable_comp_of_integrable hint) (fun i j hij => hind.indepFun hij) hid
  have hmean : ∫ r, Real.log (r 0) ∂(layerFactorLaw fun _ => n) =
      Real.digamma (n / 2) - Real.log (n / 2) := by
    refine ((hev 0).hasLaw.integral_comp (f := Real.log) (by fun_prop)).trans ?_
    rw [hν, integral_map (by fun_prop) (by fun_prop)]
    exact integral_log_div_chiSquaredMeasure hn'
  rwa [hmean] at h

section Threshold

variable {q : InitHyperparams} {n : ℕ} {s : ℝ}

/-- The logarithm of the variance after `h` layers, divided by `h`. -/
private theorem layerVariance_eq_exp (hq : q.biasVariance = 0) (hC : 0 < (q.weightVariance : ℝ))
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (h : ℕ) (hh : 0 < h) :
    layerVariance (fun _ => q) s r h = q.weightVariance * s * Real.exp (h *
      (Real.log q.weightVariance + (∑ j ∈ Finset.range h, Real.log (r j)) / h)) := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have hweight : Real.exp (h * Real.log q.weightVariance) = (q.weightVariance : ℝ) ^ h := by
    rw [Real.exp_natCast_mul, Real.exp_log hC]
  have hfactor : Real.exp (∑ j ∈ Finset.range h, Real.log (r j)) = ∏ j ∈ Finset.range h, r j := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => Real.exp_log (hr j)
  have hexp : Real.exp (h * (Real.log q.weightVariance +
      (∑ j ∈ Finset.range h, Real.log (r j)) / h)) =
        (q.weightVariance : ℝ) ^ h * ∏ j ∈ Finset.range h, r j := by
    have hsplit : h * (Real.log q.weightVariance + (∑ j ∈ Finset.range h, Real.log (r j)) / h) =
        h * Real.log q.weightVariance + ∑ j ∈ Finset.range h, Real.log (r j) := by field_simp
    rw [hsplit, Real.exp_add, hweight, hfactor]
  rw [layerVariance_eq_prod _ _ h fun _ _ => hq, hexp, Finset.prod_const, Finset.card_range]
  ring

/-- **Below the threshold** `C_W exp (ψ(n / 2) - log (n / 2)) < 1` the variance of the output tends
to zero almost surely with the depth. The threshold for `C_W` is larger than one. -/
theorem ae_tendsto_layerVariance_zero (hq : q.biasVariance = 0) (hn : 0 < n)
    (hC : (q.weightVariance : ℝ) * Real.exp (Real.digamma (n / 2) - Real.log (n / 2)) < 1) :
    ∀ᵐ r ∂layerFactorLaw fun _ => n,
      Tendsto (fun h => layerVariance (fun _ => q) s r h) atTop (𝓝 0) := by
  rcases q.weightVariance.coe_nonneg.eq_or_lt with h0 | h0
  · refine ae_of_all _ fun r => tendsto_const_nhds.congr fun h => ?_
    simp [layerVariance_eq_prod _ _ h fun _ _ => hq, ← h0]
  · filter_upwards [ae_tendsto_sum_log_div_layerFactorLaw hn, ae_pos_layerFactorLaw _] with r hr hr0
    have hneg : Real.log q.weightVariance + (Real.digamma (n / 2) - Real.log (n / 2)) < 0 := by
      rw [← Real.log_exp (Real.digamma (n / 2) - Real.log (n / 2)),
        ← Real.log_mul h0.ne' (Real.exp_ne_zero _)]
      exact Real.log_neg (by positivity) hC
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_neg hneg
      (hr.const_add (Real.log q.weightVariance)))).const_mul (q.weightVariance * s)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h hh
    exact (layerVariance_eq_exp hq h0 (fun j => hr0 j hn) h hh).symm

/-- **Above the threshold** the variance of the output tends to infinity almost surely with the
depth, if the input is not zero. -/
theorem ae_tendsto_layerVariance_atTop (hq : q.biasVariance = 0) (hn : 0 < n) (hs : 0 < s)
    (hC : 1 < (q.weightVariance : ℝ) * Real.exp (Real.digamma (n / 2) - Real.log (n / 2))) :
    ∀ᵐ r ∂layerFactorLaw fun _ => n,
      Tendsto (fun h => layerVariance (fun _ => q) s r h) atTop atTop := by
  have h0 : 0 < (q.weightVariance : ℝ) :=
    pos_of_mul_pos_left (one_pos.trans hC) (Real.exp_pos _).le
  filter_upwards [ae_tendsto_sum_log_div_layerFactorLaw hn, ae_pos_layerFactorLaw _] with r hr hr0
  have hpos : 0 < Real.log q.weightVariance + (Real.digamma (n / 2) - Real.log (n / 2)) := by
    rw [← Real.log_exp (Real.digamma (n / 2) - Real.log (n / 2)),
      ← Real.log_mul h0.ne' (Real.exp_ne_zero _)]
    exact Real.log_pos hC
  refine ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_pos hpos
    (hr.const_add (Real.log q.weightVariance)))).const_mul_atTop (mul_pos h0 hs)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (layerVariance_eq_exp hq h0 (fun j => hr0 j hn) h hh).symm

end Threshold

namespace MLPShape

variable {I : Type*} {l : Filter I} {m n : ℕ} (S : I → MLPShape m n) (x : Fin m → ℝ)

/-- If the random variance tends to zero almost surely along the layers, then the output tends to
zero in distribution. The shapes have the first hidden widths `w 0, w 1, …`, and their depth tends
to infinity. -/
theorem tendstoInDistribution_eval_linear_zero [l.IsCountablyGenerated] (p : ℕ → InitHyperparams)
    {w : ℕ → ℕ}
    (hw : ∀ i, ∀ (j : ℕ) (hj : j < (S i).hiddenWidths.length), (S i).hiddenWidths[j] = w j)
    (hd : Tendsto (fun i => (S i).hiddenWidths.length) l atTop)
    (hV : ∀ᵐ r ∂layerFactorLaw w,
      Tendsto (fun h => layerVariance p ((∑ i, x i ^ 2) / m) r h) atTop (𝓝 0)) :
    TendstoInDistribution (fun i θ => (S i).eval id θ x) l (fun _ => 0)
      (fun i => (S i).gaussianInit ((S i).layerwiseHyperparams p))
      ((layerFactorLaw w).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  have hlim : ∀ᵐ z ∂(layerFactorLaw w).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1),
      Tendsto (fun i j => √(layerVariance p ((∑ i, x i ^ 2) / m) z.1 (S i).hiddenWidths.length) *
        z.2 j) l (𝓝 (0 : Fin n → ℝ)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hV] with z hz
    refine tendsto_pi_nhds.2 fun j => ?_
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (hz.comp hd)).mul_const (z.2 j)
  refine (tendstoInDistribution_of_ae_tendsto (fun i => Measurable.aemeasurable (by fun_prop))
    (by fun_prop) hlim).congr_map (fun i => ((S i).measurable_eval measurable_id |>.comp
    (measurable_id.prodMk measurable_const)).aemeasurable) (by fun_prop) ?_ rfl
  exact Eventually.of_forall fun i => ((S i).map_eval_linear_gaussianInit p x w (hw i)).symm

/-- **Bounded widths and large depth.** Without biases, with weight variances at most one and with
hidden widths between `1` and `N`, the output tends to zero in distribution when the depth tends to
infinity. -/
theorem tendstoInDistribution_eval_linear_zero_of_bounded [l.IsCountablyGenerated]
    (p : ℕ → InitHyperparams) (hp : ∀ j, (p j).biasVariance = 0)
    (hp1 : ∀ j, (p j).weightVariance ≤ 1) {w : ℕ → ℕ} {N : ℕ} (hw0 : ∀ j, 0 < w j)
    (hwN : ∀ j, w j ≤ N)
    (hw : ∀ i, ∀ (j : ℕ) (hj : j < (S i).hiddenWidths.length), (S i).hiddenWidths[j] = w j)
    (hd : Tendsto (fun i => (S i).hiddenWidths.length) l atTop) :
    TendstoInDistribution (fun i θ => (S i).eval id θ x) l (fun _ => 0)
      (fun i => (S i).gaussianInit ((S i).layerwiseHyperparams p))
      ((layerFactorLaw w).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  refine tendstoInDistribution_eval_linear_zero S x p hw hd ?_
  filter_upwards [ae_tendsto_prod_layerFactorLaw_zero hw0 hwN, ae_nonneg_layerFactorLaw w]
    with r hr h0
  have hq : 0 ≤ (∑ i, x i ^ 2) / (m : ℝ) := by positivity
  refine squeeze_zero (fun h => layerVariance_nonneg hq h fun i _ => h0 i) (fun h => ?_)
    (by simpa using hr.const_mul ((∑ i, x i ^ 2) / (m : ℝ)))
  rw [layerVariance_eq_prod _ _ h fun j _ => hp j]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hq ?_)
    (Finset.prod_nonneg fun j _ => h0 j)
  exact Finset.prod_le_one₀ (fun j _ => (p j).weightVariance.coe_nonneg) fun j _ => mod_cast hp1 j

/-- **Typical behaviour and moments disagree at the critical point.** For hidden layers of equal
width, `C_W = 1` and no biases, the output on an input `x ≠ 0` tends to zero in distribution with
the depth, while all its moments of even order at least four tend to infinity. -/
theorem tendsto_zero_and_moment_atTop {q : InitHyperparams} (hq : q.biasVariance = 0)
    (hq1 : (q.weightVariance : ℝ) = 1) (hx : 0 < (∑ i, x i ^ 2) / (m : ℝ)) {w : ℕ} (hw : 0 < w) :
    TendstoInDistribution (fun h θ => (constantHiddenShape m n w h).eval id θ x) atTop
      (fun _ => 0) (fun h => (constantHiddenShape m n w h).gaussianInit
        ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q))
      ((layerFactorLaw fun _ => w).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∧
    ∀ (j : Fin n) (k : ℕ), 2 ≤ k →
      Tendsto (fun h => ∫ θ, (constantHiddenShape m n w h).eval id θ x j ^ (2 * k)
        ∂(constantHiddenShape m n w h).gaussianInit
          ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q)) atTop atTop := by
  refine ⟨tendstoInDistribution_eval_linear_zero_of_bounded _ x _ (fun _ => hq)
    (fun _ => by exact_mod_cast hq1.le) (w := fun _ => w) (fun _ => hw) (fun _ => le_rfl)
    (fun h j hj => ?_) ?_,
    fun j k hk => (tendsto_integral_eval_linear_pow_width_and_depth q hq hq1 hx hk j).2 w hw⟩
  · simp only [hiddenWidths_constantHiddenShape, List.getElem_replicate]
  · simpa only [hiddenWidths_constantHiddenShape, List.length_replicate] using! tendsto_id

end MLPShape

end NeuralNetwork

end

end
