/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.OuterMeasure.BorelCantelli
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
public import TauCeti.Probability.Concentration.SubgaussianTail
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Almost sure convergence from sub-Gaussian concentration

Let `F n` be random variables on one probability space, with any dependence between different `n`.
Suppose that `F n - m n` is sub-Gaussian with a variance proxy of order `a n`, that `m n / a n`
converges, and that `∑ exp (-c a n) < ∞` for all `c > 0`. Then `F n / a n` converges almost surely
to the same limit. This is the Borel–Cantelli lemma. It turns the convergence of a mean free energy
into the almost sure convergence of the free energy, where `a n` is the number of the spins.

## Main results

* `ProbabilityTheory.ae_tendsto_div_of_hasSubgaussianMGF_sub`: the general statement.
* `ProbabilityTheory.ae_tendsto_log_sum_exp_div`: the free energies of Gaussian Hamiltonians whose
  variances are of order `a n`.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → ℝ} {L C : ℝ}

/-- **Concentration and convergence of the means give almost sure convergence.** If `F n - m n` is
sub-Gaussian with a variance proxy at most `C a n`, if `m n / a n → L`, and if `exp (-c a n)` is
summable for every `c > 0`, then `F n / a n → L` almost surely. -/
theorem ae_tendsto_div_of_hasSubgaussianMGF_sub {F : ℕ → Ω → ℝ} {m : ℕ → ℝ} {v : ℕ → ℝ≥0}
    (hF : ∀ᶠ n in atTop, HasSubgaussianMGF (fun ω => F n ω - m n) (v n) P)
    (hv : ∀ᶠ n in atTop, (v n : ℝ) ≤ C * a n)
    (ha : ∀ c : ℝ, 0 < c → Summable fun n => Real.exp (-c * a n))
    (hm : Tendsto (fun n => m n / a n) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => F n ω / a n) atTop (𝓝 L) := by
  obtain ⟨n₀, hn₀⟩ := hF.exists
  have : IsFiniteMeasure P := hn₀.isFiniteMeasure
  have ha' : Tendsto a atTop atTop := by
    have h := (ha 1 one_pos).tendsto_atTop_zero
    simp only [neg_one_mul] at h
    exact tendsto_neg_atBot_iff.1 (Real.tendsto_exp_comp_nhds_zero.1 h)
  have hC : 0 < |C| + 1 := by positivity
  have hdev : ∀ᵐ ω ∂P, Tendsto (fun n => (F n ω - m n) / a n) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_summable_measureReal fun ε hε =>
      ⟨fun n => 2 * Real.exp (-(ε ^ 2 / (2 * (|C| + 1))) * a n), (ha _ (by positivity)).mul_left 2,
        ?_⟩
    filter_upwards [hF, hv, ha'.eventually_gt_atTop 0] with n hn hvn han
    have hle : v n ≤ ((|C| + 1) * a n).toNNReal := NNReal.le_toNNReal_of_coe_le
      (hvn.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) han.le))
    have h := (hn.mono hle).measureReal_abs_ge_le (mul_pos hε han).le
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos han, le_div_iff₀ han]
    refine h.trans_eq ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    congr 2
    field_simp
  filter_upwards [hdev] with ω hω
  refine (by simpa only [zero_add] using hω.add hm : Tendsto _ _ _).congr fun n => ?_
  rw [← add_div, sub_add_cancel]

/-- **The almost sure limit of the free energies of Gaussian Hamiltonians.** Let `g n` be Gaussian
fields on finite sets `α n`, on one probability space and with any dependence between different `n`,
and let `h n` be deterministic external fields. If the variances are at most `C a n` and the mean
free energies divided by `a n` converge, then the free energies divided by `a n` converge almost
surely to the same limit. -/
theorem ae_tendsto_log_sum_exp_div {α : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)]
    {g : ∀ n, Ω → α n → ℝ} (hg : ∀ᶠ n in atTop, HasGaussianLaw (fun ω i => g n ω i) P)
    (hv : ∀ᶠ n in atTop, ∀ i, Var[fun ω => g n ω i; P] ≤ C * a n) (h : ∀ n, α n → ℝ)
    (ha : ∀ c : ℝ, 0 < c → Summable fun n => Real.exp (-c * a n))
    (hm : Tendsto (fun n => (∫ ω, Real.log (∑ i, Real.exp (g n ω i + h n i)) ∂P) / a n) atTop
      (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Real.log (∑ i, Real.exp (g n ω i + h n i)) / a n) atTop (𝓝 L) := by
  refine ae_tendsto_div_of_hasSubgaussianMGF_sub (C := 2 * C)
    (v := fun n => 2 * (C * a n).toNNReal) ?_ ?_ ha hm
  · filter_upwards [hg, hv] with n hgn hvn
    exact hasSubgaussianMGF_log_sum_exp_of_variance_le (g := fun i ω => g n ω i) hgn hvn (h n)
  · filter_upwards [hv] with n hvn
    have h0 : 0 ≤ C * a n := (variance_nonneg _ _).trans (hvn (Classical.arbitrary _))
    push_cast
    rw [Real.coe_toNNReal _ h0, mul_assoc]

end ProbabilityTheory
