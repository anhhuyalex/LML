/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.InfinitePi
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureConvergence
import LeanMachineLearning.ForMathlib.Probability.SupremumBoundedDifferences

/-!
# Uniform deviations of averages: convergence of the means and almost sure convergence

Let `x i`, `i ∈ ℕ`, be independent, and let `h t i`, `t : T`, be a countable family of uniformly
bounded functions. By the bounded difference inequality the supremum
`⨆ t, |∑ i < n, h t i (x i)| / n` concentrates about its mean, with summable tails. So it converges
almost surely if and only if its mean converges, and the limits agree.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_iSup_abs_sum`: the concentration.
* `ProbabilityTheory.ae_tendsto_iSup_abs_sum_div_iff`: the equivalence.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.2(a).
-/

public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace ProbabilityTheory

variable {T : Type*} [Countable T] [Nonempty T]

/-- **Uniform deviations of sums are sub-Gaussian**: for independent `x i` and a countable family
with `|h t i| ≤ C i`, the supremum `⨆ t, |∑ i, h t i (x i)|` is sub-Gaussian about its mean with
variance proxy `∑ i, C i ²`. -/
theorem hasSubgaussianMGF_iSup_abs_sum {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {h : T → ∀ i, β i → ℝ} {C : ι → ℝ} (hm : ∀ t i, Measurable (h t i))
    (hC : ∀ t i x, |h t i x| ≤ C i) :
    HasSubgaussianMGF (fun x => (⨆ t, |∑ i, h t i (x i)|) -
      ∫ z, ⨆ t, |∑ i, h t i (z i)| ∂Measure.pi ν) (∑ i, (C i).toNNReal ^ 2) (Measure.pi ν) := by
  convert hasSubgaussianMGF_iSup_of_bounded_differences ν
    (F := fun t z => |∑ i, h t i (z i)|) (c := fun i => 2 * C i)
    (fun t => continuous_abs.measurable.comp <| Finset.measurable_fun_sum _ fun i _ =>
      (hm t i).comp (measurable_pi_apply i)) fun t i x y hxy => ?_ using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.toNNReal_mul zero_le_two, mul_pow]
    norm_num
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => by
      rw [hxy j hj, sub_self]) (by simp)]
    exact (abs_sub _ _).trans ((add_le_add (hC _ _ _) (hC _ _ _)).trans_eq (two_mul (C i)).symm)

variable {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)]
  {ν : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (ν i)] {h : T → ∀ i, β i → ℝ} {C : ℝ}

/-- **Almost sure convergence of uniform deviations is convergence of their means**: for independent
`x i` and a countable family with `|h t i| ≤ C`, the supremum `⨆ t, |∑ i < n, h t i (x i)| / n`
converges to `L` almost surely if and only if its mean converges to `L`. -/
theorem ae_tendsto_iSup_abs_sum_div_iff (hm : ∀ t i, Measurable (h t i))
    (hC : ∀ t i x, |h t i x| ≤ C) {L : ℝ} :
    (∀ᵐ x ∂Measure.infinitePi ν,
        Tendsto (fun n : ℕ => (⨆ t, |∑ i : Fin n, h t i (x i)|) / n) atTop (𝓝 L)) ↔
      Tendsto (fun n : ℕ => (∫ z, ⨆ t, |∑ i : Fin n, h t i (z i)|
        ∂Measure.pi fun i : Fin n => ν i) / n) atTop (𝓝 L) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans <|
    hC (Classical.arbitrary T) 0 (Classical.choice (ν 0).nonempty_of_neZero)
  have hpr (n : ℕ) := measurePreserving_infinitePi_comp_injective ν (Fin.val_injective (n := n))
  have hS (n : ℕ) (t : T) : Measurable fun z : (∀ i : Fin n, β i) => |∑ i : Fin n, h t i (z i)| :=
    continuous_abs.measurable.comp <| Finset.measurable_fun_sum _ fun i _ =>
      (hm t i).comp (measurable_pi_apply i)
  have hD (n : ℕ) : Measurable fun z : (∀ i : Fin n, β i) => ⨆ t, |∑ i : Fin n, h t i (z i)| :=
    .iSup (hS n)
  have hDx (n : ℕ) := (hD n).comp (hpr n).measurable
  have hle (n : ℕ) (x : ∀ i, β i) : ⨆ t, |∑ i : Fin n, h t i (x i)| ≤ n * C := by
    refine ciSup_le fun t => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun (i : Fin n) _ => hC t i (x i)).trans_eq ?_
    simp
  have hint (n : ℕ) : ∫ z, ⨆ t, |∑ i : Fin n, h t i (z i)| ∂(Measure.pi fun i : Fin n => ν i) =
      ∫ x, ⨆ t, |∑ i : Fin n, h t i (x i)| ∂Measure.infinitePi ν := by
    rw [← (hpr n).map_eq, integral_map (hpr n).aemeasurable (hD n).aestronglyMeasurable]
  constructor
  · intro hae
    have h1 := tendsto_integral_of_dominated_convergence (μ := Measure.infinitePi ν)
      (F := fun (n : ℕ) x => (⨆ t, |∑ i : Fin n, h t i (x i)|) / n) (f := fun _ => L)
      (fun _ => C) (fun n => ((hDx n).div_const _).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun x => ?_) hae
    · simpa only [integral_div, ← hint, integral_const, probReal_univ, one_smul] using h1
    · rw [Real.norm_of_nonneg (div_nonneg (Real.iSup_nonneg fun t => abs_nonneg _)
        n.cast_nonneg)]
      exact div_le_of_le_mul₀ n.cast_nonneg hC0 ((hle n x).trans_eq (mul_comm _ _))
  · intro hmean
    have hsub (n : ℕ) : HasSubgaussianMGF (fun x => (⨆ t, |∑ i : Fin n, h t i (x i)|) -
        ∫ z, ⨆ t, |∑ i : Fin n, h t i (z i)| ∂Measure.pi fun i : Fin n => ν i)
        (n * C.toNNReal ^ 2) (Measure.infinitePi ν) := by
      have h1 := hasSubgaussianMGF_iSup_abs_sum (fun i : Fin n => ν i)
        (h := fun t (i : Fin n) => h t i) (fun t i => hm t i) fun t i => hC t i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [← (hpr n).map_eq] at h1
      have h2 := h1.of_map (hpr n).aemeasurable
      rwa [(hpr n).map_eq] at h2
    refine ae_tendsto_div_of_hasSubgaussianMGF_sub (C := C ^ 2) (.of_forall hsub)
      (.of_forall fun n => ?_) (fun c hc => ?_) hmean
    · simp [Real.coe_toNNReal _ hC0, mul_comm]
    · simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)

end ProbabilityTheory
