/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Gaussian concentration of `log ∫ exp g dG`

Let `g` be a Gaussian process with `𝔼 g(s)² ≤ v` and `G` a finite measure on its index set. The
variable `X = log ∫ exp (g s) dG(s)` satisfies `𝔼 exp (t (X - 𝔼 X)) ≤ exp (v t²)`, hence
`ℙ(|X - 𝔼 X| ≥ x) ≤ 2 exp (-x² / (4 v))`. Panchenko's Theorem 1.2 is the case of a countable index
set. The finite case is proved in
`ForMathlib/Probability/Distributions/Gaussian/LogMeanExp/GaussianLogSumExpConcentration.lean`;
sampling points from `G` and Fatou's lemma give the general one. Nothing here depends on a
spin-glass model.

## Main declarations

* `ProbabilityTheory.hasSubgaussianMGF_log_integral_exp`: a finite measure space.
* `ProbabilityTheory.hasSubgaussianMGF_log_integral_exp_add`: integrable exponential bias.
* `ProbabilityTheory.hasSubgaussianMGF_log_tsum_mul_exp`,
  `ProbabilityTheory.measureReal_abs_log_tsum_mul_exp_sub_integral_ge_le`: summable weights on a
  countable set.

The variance bound `𝔼 (X - 𝔼 X)² ≤ v` is in
`ForMathlib/Probability/Distributions/Gaussian/LogMeanExp/GaussianLogIntegralExp.lean`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped NNReal

namespace ProbabilityTheory

variable {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G : Measure S} [IsFiniteMeasure G] {v : ℝ}

/-- **Concentration of the logarithm of a Gaussian partition function over a finite measure space**
([Panchenko, 2013, Theorem 1.2], with a finite measure space `(S, G)` instead of a countable set).
Let `g` be a jointly measurable Gaussian process with `𝔼 g(s)² ≤ v`, `G` a finite nonzero measure
and `X = log ∫ exp (g s) dG(s)`.  Then `X - 𝔼 X` is sub-Gaussian with parameter `2 v`, i.e.
`𝔼 exp (t (X - 𝔼 X)) ≤ exp (v t²)`.  The finite case passes to the limit along the approximation
`IsGaussianProcess.exists_seq_ae_tendsto_log_sum_exp`. -/
theorem hasSubgaussianMGF_log_integral_exp [NeZero G] {g : S → Ω → ℝ} (hg : IsGaussianProcess g P)
    (hgm : Measurable (uncurry g)) (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) :
    HasSubgaussianMGF (fun ω => Real.log (∫ s, Real.exp (g s ω) ∂G) -
      ∫ ω', Real.log (∫ s, Real.exp (g s ω') ∂G) ∂P) (2 * v.toNNReal) P := by
  have hP := hg.isProbabilityMeasure
  obtain ⟨c, h, hlim⟩ := hg.exists_seq_ae_tendsto_log_sum_exp (G := G) hgm hv
  have hn : ∀ n, HasGaussianLaw (fun ω (i : Fin (n + 1)) => g (c i) ω) P := fun n =>
    (hg.comp_right fun i : Fin (n + 1) => c i).hasGaussianLaw_pi
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv (c 0))
  refine hasSubgaussianMGF_sub_integral_of_ae_tendsto
    (fun n t => integrable_exp_mul_log_sum_exp (hn n) (fun _ => h n) t) (fun n t => ?_) hlim
  refine (integral_prod_exp_mul_log_sum_exp_sub_le (hn n)
    (fun i => hv (c i)) _ t).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hv0]
  push_cast
  ring_nf

/-- An integrable exponential bias in the reference measure does not change the sub-Gaussian
parameter of the centered Gaussian log-partition function. -/
theorem hasSubgaussianMGF_log_integral_exp_add {S Ω : Type*} [MeasurableSpace S]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : Measure S} [NeZero G] {v : ℝ}
    {g : S → Ω → ℝ} (hg : IsGaussianProcess g P) (hgm : Measurable (uncurry g))
    (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) {h : S → ℝ}
    (hi : Integrable (fun s => Real.exp (h s)) G) :
    HasSubgaussianMGF (fun ω => Real.log (∫ s, Real.exp (h s + g s ω) ∂G) -
      ∫ ω', Real.log (∫ s, Real.exp (h s + g s ω') ∂G) ∂P) (2 * v.toNNReal) P := by
  let G' := G.withDensity fun s => ENNReal.ofReal (Real.exp (h s))
  have : IsFiniteMeasure G' := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hm := hi.aemeasurable
  have : NeZero G' := ⟨fun hzero => by
    have he := withDensity_eq_zero hm.ennreal_ofReal hzero
    obtain ⟨s, hs⟩ := Filter.Eventually.exists he
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (h s))).ne' hs⟩
  have hconc := hasSubgaussianMGF_log_integral_exp (G := G') hg hgm hv
  simp_rw [G', TauCeti.MeasureTheory.integral_withDensity_ofReal hm
    (ae_of_all _ fun s => (Real.exp_pos (h s)).le), smul_eq_mul, ← Real.exp_add] at hconc
  exact hconc

/-- **Gaussian concentration of `log ∑ₐ G(a) exp (g a)`** ([Panchenko, 2013, Theorem 1.2], in the
form of the moment generating function).  Let `G ≥ 0` be summable and not zero (a finite measure on
the countable set `α`), `g` a Gaussian process with `𝔼 g(a)² ≤ v`, and `X = log ∑ₐ G(a) exp (g a)`.
Then `X - 𝔼 X` is sub-Gaussian with parameter `2 v`.  The series converges almost surely
(`ae_summable_and_integrable_tsum_exp`) and `X` is integrable
(`IsGaussianProcess.memLp_and_variance_log_tsum_mul_exp_le`). -/
theorem hasSubgaussianMGF_log_tsum_mul_exp {α : Type*} [Countable α] {g : α → Ω → ℝ}
    (hg : IsGaussianProcess g P) (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) (hG0 : ∃ a, 0 < G a) :
    HasSubgaussianMGF (fun ω => Real.log (∑' a, G a * Real.exp (g a ω)) -
      ∫ ω', Real.log (∑' a, G a * Real.exp (g a ω')) ∂P) (2 * v.toNNReal) P := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨γ, f, _, _, hf, hfm, hfv, hfg⟩ :=
    hg.exists_measurable_ae_integral_exp_eq_tsum hv hG hGs hG0
  have hlog := hfg.mono fun ω hω => congrArg Real.log hω
  refine (hasSubgaussianMGF_log_integral_exp (G := γ) hf hfm hfv).congr ?_
  filter_upwards [hlog] with ω hω
  rw [hω, integral_congr_ae hlog]

/-- **Tail bound for `X = log ∑ₐ G(a) exp (g a)`** ([Panchenko, 2013, Theorem 1.2, Eq. (1.41)]):
`ℙ(|X - 𝔼 X| ≥ x) ≤ 2 exp (-x² / (4 v))` for `x ≥ 0`. -/
theorem measureReal_abs_log_tsum_mul_exp_sub_integral_ge_le {α : Type*} [Countable α]
    {g : α → Ω → ℝ} (hg : IsGaussianProcess g P) (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) (hG0 : ∃ a, 0 < G a) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ |Real.log (∑' a, G a * Real.exp (g a ω)) -
      ∫ ω', Real.log (∑' a, G a * Real.exp (g a ω')) ∂P|} ≤ 2 * Real.exp (-x ^ 2 / (4 * v)) := by
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv hG0.choose)
  have hc : 2 * ((2 * v.toNNReal : ℝ≥0) : ℝ) = 4 * v := by
    push_cast
    rw [Real.coe_toNNReal _ hv0]
    ring
  simpa only [hc] using
    (hasSubgaussianMGF_log_tsum_mul_exp hg hv hG hGs hG0).measureReal_abs_ge_le hx

end ProbabilityTheory
