/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.WeakTransportCost
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Integral.MeanInequalities
import LeanMachineLearning.ForMathlib.Probability.WeakTransportTensorization

/-!
# Marton's asymmetric transportation inequality

The asymmetric transport cost from `μ` to `ν` on a product space is the infimum over the Markov
kernels `κ` from `μ` to `ν` of `∑ i, ∫⁻ x, κ x {y | y i ≠ x i} ^ 2 ∂μ`: the probability of moving
the coordinate `i`, given the starting point, is squared and averaged. We prove that it is at most
`2 * D (Q ‖ P)` between a product measure `P` and any probability measure `Q`, in both
orientations.

On one space the kernel which keeps `x` with probability `min 1 (dν/dμ x)` has cost at most
`∫⁻ x, (1 - dν/dμ x) ^ 2 ∂μ`, with truncated subtraction, and the two orientations together cost at
most `2 * D (ν ‖ μ)`. The product case follows by tensorization.

## Main results

* `ProbabilityTheory.weakTransportCost_comp_measure_ne`: the cost on one space in closed form.
* `ProbabilityTheory.weakTransportCost_ne_sq_add_le`: the asymmetric analogue of Pinsker's
  inequality on one space, for the sum of both orientations.
* `ProbabilityTheory.weakTransportCost_pi_ne_sq_le` and
  `ProbabilityTheory.weakTransportCost_ne_sq_pi_le`: the inequality on a product.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.24 and Lemma 4.28.
* K. Marton, *A measure concentration inequality for contracting Markov chains*, Geom. Funct.
  Anal. 6 (1996).
-/

open InformationTheory MeasureTheory Set
open scoped ENNReal

public section

namespace ProbabilityTheory

section Scalar

/-- The scalar inequality behind the asymmetric transportation inequality. -/
private lemma sq_max_add_mul_sq_max_le_two_mul_klFun {x : ℝ} (hx : 0 < x) :
    max (1 - x) 0 ^ 2 + x * max (1 - x⁻¹) 0 ^ 2 ≤ 2 * klFun x := by
  rw [klFun_apply]
  rcases le_total x 1 with h1 | h1
  · rw [max_eq_left (sub_nonneg.2 h1), max_eq_right (sub_nonpos.2 (one_le_inv_iff₀.2 ⟨hx, h1⟩))]
    have h := Real.sinh_le_self_iff.2 (Real.log_nonpos hx.le h1)
    rw [Real.sinh_log hx] at h
    have h2 := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_div_assoc', mul_sub, mul_inv_cancel₀ hx.ne'] at h2
    linarith only [h2]
  · have hu0 : 0 ≤ 1 - x⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ h1)
    have hu1 : |1 - x⁻¹| < 1 := by
      rw [abs_of_nonneg hu0]
      exact sub_lt_self _ (inv_pos.2 hx)
    rw [max_eq_right (sub_nonpos.2 h1), max_eq_left hu0]
    have h := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity)
      (Real.hasSum_pow_div_log_of_abs_lt_one hu1)
    simp only [sub_sub_cancel, Real.log_inv, neg_neg, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at h
    have h2 := mul_le_mul_of_nonneg_left h hx.le
    have h3 : x * (1 - x⁻¹) = x - 1 := by rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one]
    norm_num at h2
    nlinarith only [h2, h3]

end Scalar

section OneSpace

variable {X : Type*} [MeasurableSpace X]

/-- The kernel which keeps the point `x` with probability `min 1 (dν/dμ x)` and otherwise draws a
new point from the normalized excess of `ν` sends `μ` to `ν`. -/
theorem exists_kernel_ne_le_one_sub_rnDeriv [MeasurableSingletonClass X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ κ : Kernel X X, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧
      ∀ x, κ x {y | y ≠ x} ≤ 1 - ν.rnDeriv μ x := by
  let m : X → ℝ≥0∞ := fun x => min 1 (ν.rnDeriv μ x)
  have hm : Measurable m := measurable_const.min (ν.measurable_rnDeriv μ)
  have hm1 (x : X) : m x ≤ 1 := min_le_left _ _
  have hle : μ.withDensity m ≤ ν :=
    (withDensity_mono (.of_forall fun x => min_le_right _ _)).trans (ν.withDensity_rnDeriv_le μ)
  have hfin : IsFiniteMeasure (μ.withDensity m) := isFiniteMeasure_of_le ν hle
  set E := ν - μ.withDensity m
  have hE : μ.withDensity m + E = ν := by rw [add_comm]; exact Measure.sub_add_cancel_of_le hle
  have hmass : ∫⁻ x, 1 - m x ∂μ = E univ := by
    rw [lintegral_sub hm (by simpa using measure_ne_top (μ.withDensity m) univ) (.of_forall hm1),
      Measure.sub_apply .univ hle]
    simp
  obtain ⟨J, hJ, hEJ⟩ : ∃ J : Measure X, IsProbabilityMeasure J ∧ E univ • J = E := by
    rcases eq_or_ne E 0 with h0 | h0
    · exact ⟨ν, inferInstance, by simp [h0]⟩
    · have : NeZero E := ⟨h0⟩
      refine ⟨(E univ)⁻¹ • E, inferInstance, ?_⟩
      rw [smul_smul, ENNReal.mul_inv_cancel (by simpa using h0) (measure_ne_top _ _), one_smul]
  let κ : Kernel X X := ⟨fun x => m x • Measure.dirac x + (1 - m x) • J, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    exact (hm.mul (measurable_one.indicator hs)).add ((measurable_const.sub hm).mul_const _)⟩
  have hκ (x : X) : κ x = m x • Measure.dirac x + (1 - m x) • J := rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_, fun x => ?_⟩
  · simp [hκ, add_tsub_cancel_of_le (hm1 x)]
  · ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp only [hκ, add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    rw [lintegral_add_left (f := fun x => m x * s.indicator 1 x)
        (hm.mul (measurable_one.indicator hs)),
      lintegral_mul_const (f := fun x => 1 - m x) _ (measurable_const.sub hm), hmass]
    have h1 : ∫⁻ x, m x * s.indicator 1 x ∂μ = μ.withDensity m s := by
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ s <;> simp [hx]
    have h2 : E univ * J s = E s := by
      conv_rhs => rw [← hEJ]
      rfl
    rw [h1, h2, ← add_apply, hE]
  · have hs : MeasurableSet {y | y ≠ x} := (measurableSet_singleton x).compl
    simp only [hκ, add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    simp only [mem_ofPred_eq, ne_eq, not_true_eq_false, not_false_eq_true, indicator_of_notMem,
      mul_zero, zero_add]
    refine (mul_le_of_le_one_right' prob_le_one).trans ?_
    rcases le_total 1 (ν.rnDeriv μ x) with h | h
    · simp [m, h]
    · simp [m, h]

/-- A density of a part of `ν` with respect to `μ` is at most the Radon–Nikodym derivative. -/
private lemma ae_le_rnDeriv_of_withDensity_le {μ ν : Measure X} [SigmaFinite μ] [IsFiniteMeasure ν]
    {h : X → ℝ≥0∞} (hh : Measurable h) (hle : μ.withDensity h ≤ ν) : h ≤ᵐ[μ] ν.rnDeriv μ := by
  have hfin : IsFiniteMeasure (μ.withDensity h) := isFiniteMeasure_of_le ν hle
  have hadd := Measure.rnDeriv_add (ν - μ.withDensity h) (μ.withDensity h) μ
  rw [Measure.sub_add_cancel_of_le hle] at hadd
  filter_upwards [hadd, Measure.rnDeriv_withDensity μ hh] with x h1 h2
  rw [h1, Pi.add_apply, h2]
  exact le_add_self

/-- **The cost of moving, in closed form** (van Handel, Lemma 4.28, for any increasing function of
the conditional probability of moving and without assuming that the measures are equivalent). An
optimal kernel keeps `x` with probability `min 1 (dν/dμ x)`. -/
theorem weakTransportCost_comp_measure_ne [MeasurableEq X]
    {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    weakTransportCost (fun x ρ => φ (ρ {y | y ≠ x})) μ ν = ∫⁻ x, φ (1 - ν.rnDeriv μ x) ∂μ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨κ, hκ, hmarg, hle⟩ := exists_kernel_ne_le_one_sub_rnDeriv μ ν
    exact (weakTransportCost_le κ hmarg).trans (lintegral_mono fun x => hφ (hle x))
  rw [weakTransportCost_def]
  refine le_iInf₂ fun κ hκ => le_iInf fun hmarg => ?_
  have hh : Measurable fun x => κ x {x} := by
    refine Kernel.measurable_kernel_prodMk_left (κ := κ) (t := {p : X × X | p.2 = p.1}) ?_
    exact measurableSet_eq_fun measurable_snd measurable_fst
  have hle : μ.withDensity (fun x => κ x {x}) ≤ ν := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [withDensity_apply _ hs, ← hmarg, Measure.bind_apply hs κ.aemeasurable]
    refine le_trans ?_ (setLIntegral_le_lintegral s _)
    exact setLIntegral_mono' hs fun x hx => measure_mono (singleton_subset_iff.2 hx)
  refine lintegral_mono_ae ((ae_le_rnDeriv_of_withDensity_le hh hle).mono fun x hx => hφ ?_)
  have hcompl : κ x {y | y ≠ x} = 1 - κ x {x} := prob_compl_eq_one_sub (measurableSet_singleton x)
  rw [hcompl]
  exact tsub_le_tsub_left hx 1

/-- **The asymmetric analogue of Pinsker's inequality** (van Handel, proof of Theorem 4.24): the
costs of moving `μ` to `ν` and `ν` to `μ`, for the averaged square of the conditional probability of
moving, add up to at most `2 * D (ν ‖ μ)`. -/
theorem weakTransportCost_ne_sq_add_le [MeasurableEq X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    weakTransportCost (fun x ρ => ρ {y | y ≠ x} ^ 2) μ ν +
      weakTransportCost (fun x ρ => ρ {y | y ≠ x} ^ 2) ν μ ≤ 2 * klDiv ν μ := by
  by_cases hac : ν ≪ μ
  swap
  · simp [klDiv_of_not_ac hac]
  refine (add_le_add (weakTransportCost_comp_measure_ne (pow_left_mono 2) μ ν).le
    (weakTransportCost_comp_measure_ne (pow_left_mono 2) ν μ).le).trans ?_
  have hr := ν.measurable_rnDeriv μ
  have h2 : ∫⁻ x, (1 - μ.rnDeriv ν x) ^ 2 ∂ν =
      ∫⁻ x, ν.rnDeriv μ x * (1 - (ν.rnDeriv μ x)⁻¹) ^ 2 ∂μ := by
    rw [lintegral_rnDeriv_mul hac (by fun_prop)]
    refine lintegral_congr_ae ((Measure.inv_rnDeriv hac).mono fun x hx => ?_)
    dsimp only
    rw [← hx, Pi.inv_apply]
  rw [h2, ← lintegral_add_left (by fun_prop), klDiv_eq_lintegral_klFun_of_ac hac,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ((ν.rnDeriv_lt_top μ).mono fun x hx => ?_)
  rcases eq_or_ne (ν.rnDeriv μ x) 0 with h0 | h0
  · simp [h0, klFun_zero]
  have hpos : 0 < (ν.rnDeriv μ x).toReal := ENNReal.toReal_pos h0 hx.ne
  have h := ENNReal.ofReal_le_ofReal (sq_max_add_mul_sq_max_le_two_mul_klFun hpos)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hpos.le] at h
  simpa only [ENNReal.ofReal_pow (le_max_right _ _), ENNReal.ofReal_max, ENNReal.ofReal_zero,
    ENNReal.ofReal_sub _ hpos.le, ENNReal.ofReal_sub _ (inv_nonneg.2 hpos.le), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hx.ne, max_eq_left zero_le] using h

/-- The probability that `g` changes is measurable in the starting point and the law of the
destination. -/
theorem measurable_measure_apply_ne {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]
    {g : X → Z} (hg : Measurable g) :
    Measurable fun q : X × ProbabilityMeasure X => q.2.toMeasure {y | g y ≠ g q.1} := by
  let K : Kernel (X × ProbabilityMeasure X) X :=
    ⟨fun q => q.2.toMeasure, measurable_subtypeVal.comp measurable_snd⟩
  have hK : IsMarkovKernel K := ⟨fun q => inferInstanceAs (IsProbabilityMeasure q.2.toMeasure)⟩
  have hs : MeasurableSet {p : (X × ProbabilityMeasure X) × X | g p.2 ≠ g p.1.1} :=
    (measurableSet_eq_fun (hg.comp measurable_snd)
      (hg.comp (measurable_fst.comp measurable_fst))).compl
  exact Kernel.measurable_kernel_prodMk_left (κ := K) hs

end OneSpace

section Pi

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, StandardBorelSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]

/-- The cost of the product, with the marginals of the destination written as events. -/
private lemma sum_map_ne_sq (x : ∀ i, α i) (ρ : Measure (∀ i, α i)) :
    ∑ i, (ρ.map fun y => y i) {y | y ≠ x i} ^ 2 = ∑ i, ρ {y | y i ≠ x i} ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : MeasurableSet {y | y ≠ x i} := (measurableSet_singleton (x i)).compl
  rw [Measure.map_apply (measurable_pi_apply i) hs, preimage_ofPred_eq]

/-- **Marton's asymmetric transportation inequality** (van Handel, Theorem 4.24), from a product
measure to an arbitrary probability measure. -/
theorem weakTransportCost_pi_ne_sq_le (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    weakTransportCost (fun x ρ => ∑ i, ρ {y | y i ≠ x i} ^ 2) (Measure.pi P) Q ≤
      2 * klDiv Q (Measure.pi P) := by
  have h := weakTransportCost_pi_left_le (P := P) (C := fun _ x ρ => ρ {y | y ≠ x} ^ 2)
    (fun i => (measurable_measure_apply_ne measurable_id).pow_const 2) (fun i x m _ => ?_)
    (fun i ν _ => le_self_add.trans (weakTransportCost_ne_sq_add_le (P i) ν)) Q
  · simpa only [sum_map_ne_sq] using h
  · have hs : MeasurableSet {y | y ≠ x} := (measurableSet_singleton x).compl
    have hval : Measurable (ProbabilityMeasure.toMeasure (Ω := α i)) := measurable_subtypeVal
    have hev : Measurable fun ρ : ProbabilityMeasure (α i) => ρ.toMeasure {y | y ≠ x} :=
      (Measure.measurable_coe hs).comp hval
    rw [Measure.join_apply hs, lintegral_map (Measure.measurable_coe hs) hval]
    refine (sq_lintegral_le (g := 1) (hev.pow_const 2).aemeasurable aemeasurable_const
      (.of_forall fun ρ => by simp)).trans_eq ?_
    simp

/-- **Marton's asymmetric transportation inequality** (van Handel, Theorem 4.24), from an arbitrary
probability measure to a product measure. -/
theorem weakTransportCost_ne_sq_pi_le (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    weakTransportCost (fun x ρ => ∑ i, ρ {y | y i ≠ x i} ^ 2) Q (Measure.pi P) ≤
      2 * klDiv Q (Measure.pi P) := by
  have h := weakTransportCost_pi_right_le (P := P) (C := fun _ x ρ => ρ {y | y ≠ x} ^ 2)
    (fun i => (measurable_measure_apply_ne measurable_id).pow_const 2)
    (fun i ν _ => le_add_self.trans (weakTransportCost_ne_sq_add_le (P i) ν)) Q
  simpa only [sum_map_ne_sq] using h

end Pi

end ProbabilityTheory

end
