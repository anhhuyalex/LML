/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Large values of independent nonnegative random variables

Let `G i` be finitely many independent random variables with values in `[0, ∞]`. If it is likely
that no `G i` is larger than a level `t`, then the sum of all the values above `t` is not much
larger, in the mean, than the largest value:
`P(∀ i, G i ≤ t) * ∑ i, 𝔼[G i; t < G i] ≤ 𝔼[⨆ i, G i; t < ⨆ i, G i]`.

The proof restricts the mean of the maximum to the disjoint events that `G i` is the only variable
above `t`. By Markov's inequality the probability on the left is at least `1 - 𝔼 (⨆ i, G i) / t`.

## Main results

* `ProbabilityTheory.iIndepFun.measure_forall_le_mul_sum_setLIntegral_le`: the inequality above.
* `ProbabilityTheory.iIndepFun.sub_mul_sum_setLIntegral_le`: the form with Markov's inequality.
* `ProbabilityTheory.iIndepFun.sub_mul_sum_setIntegral_le`: the same for real random variables.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 11.16, where the Hoffmann-Jørgensen inequality gives a similar bound with a larger
  constant.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {G : ι → Ω → ℝ≥0∞}

/-- **Large values of independent variables**: for independent `G i` with values in `[0, ∞]`,
`P(∀ i, G i ≤ t) * ∑ i, 𝔼[G i; t < G i] ≤ 𝔼[⨆ i, G i; t < ⨆ i, G i]`. -/
theorem measure_forall_le_mul_sum_setLIntegral_le (hind : iIndepFun G μ)
    (hG : ∀ i, AEMeasurable (G i) μ) (t : ℝ≥0∞) :
    μ {ω | ∀ i, G i ω ≤ t} * ∑ i, ∫⁻ ω in {ω | t < G i ω}, G i ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ i, G i ω}, ⨆ i, G i ω ∂μ := by
  classical
  -- `A i`: no variable other than `G i` is above `t`.
  set A : ι → Set Ω := fun i => {ω | ∀ j ∈ ({i}ᶜ : Finset ι), G j ω ≤ t}
  have hA (i : ι) : NullMeasurableSet (A i) μ := by
    simp only [A, ofPred_forall]
    exact Finset.nullMeasurableSet_biInter _ fun j _ =>
      nullMeasurableSet_le (hG j) aemeasurable_const
  have hL (i : ι) : NullMeasurableSet {ω | t < G i ω} μ :=
    nullMeasurableSet_lt aemeasurable_const (hG i)
  have hprod (i : ι) : μ {ω | ∀ i, G i ω ≤ t} * ∫⁻ ω in {ω | t < G i ω}, G i ω ∂μ ≤
      ∫⁻ ω, (A i ∩ {ω | t < G i ω}).indicator (G i) ω ∂μ := by
    have hψ : Measurable fun y : ({i} : Finset ι) → ℝ≥0∞ =>
        (Ioi t).indicator id (y ⟨i, Finset.mem_singleton_self i⟩) :=
      (measurable_id.indicator measurableSet_Ioi).comp (measurable_pi_apply _)
    have hφ : MeasurableSet {y : ({i}ᶜ : Finset ι) → ℝ≥0∞ | ∀ j, y j ≤ t} := by
      rw [ofPred_forall]
      exact .iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
    have hi : IndepFun ((A i).indicator (1 : Ω → ℝ≥0∞)) ({ω | t < G i ω}.indicator (G i)) μ := by
      have h := (hind.indepFun_finset₀ {i}ᶜ {i} (by simp) hG).comp
        ((measurable_one (α := ℝ≥0∞)).indicator hφ) hψ
      convert h using 1 <;> ext ω <;> simp [A, indicator_apply]
    calc _ ≤ μ (A i) * ∫⁻ ω in {ω | t < G i ω}, G i ω ∂μ := by
          gcongr
          exact fun ω hω j _ => hω j
      _ = _ := by
          have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
            (aemeasurable_one.indicator₀ (hA i)) ((hG i).indicator₀ (hL i)) hi
          rw [← lintegral_indicator_one₀ (hA i), ← lintegral_indicator₀ (hL i)]
          refine h.symm.trans ?_
          refine lintegral_congr fun ω => ?_
          by_cases h : ω ∈ A i <;> simp [indicator_apply, h]
  rw [Finset.mul_sum,
    ← lintegral_indicator₀ (nullMeasurableSet_lt aemeasurable_const (.iSup hG))]
  refine (Finset.sum_le_sum fun i _ => hprod i).trans ?_
  rw [← lintegral_finsetSum' _ fun i _ => (hG i).indicator₀ ((hA i).inter (hL i))]
  refine lintegral_mono fun ω => ?_
  -- At most one of the events `A i ∩ {t < G i}` contains `ω`.
  by_cases h : ∃ i, ω ∈ A i ∩ {ω | t < G i ω}
  · obtain ⟨i, hi⟩ := h
    have hlt : t < ⨆ i, G i ω := hi.2.trans_le (le_iSup (G · ω) i)
    have h0 (j : ι) (hj : j ≠ i) : (A j ∩ {ω | t < G j ω}).indicator (G j) ω = 0 :=
      indicator_of_notMem (fun hω : ω ∈ A j ∩ {ω | t < G j ω} =>
        (hi.1 j (by simpa using hj)).not_gt hω.2) _
    rw [Finset.sum_eq_single i (fun j _ hj => h0 j hj) (by simp), indicator_of_mem hi,
      indicator_of_mem (by exact hlt)]
    exact le_iSup (G · ω) i
  · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _]
    exact zero_le

/-- **Large values of independent variables**, with Markov's inequality: if `K` is the mean of the
largest `G i`, then `(t - K) * ∑ i, 𝔼[G i; t < G i] ≤ t * K`. -/
theorem sub_mul_sum_setLIntegral_le (hind : iIndepFun G μ) (hG : ∀ i, AEMeasurable (G i) μ)
    (t : ℝ≥0∞) :
    (t - ∫⁻ ω, ⨆ i, G i ω ∂μ) * ∑ i, ∫⁻ ω in {ω | t < G i ω}, G i ω ∂μ ≤
      t * ∫⁻ ω, ⨆ i, G i ω ∂μ := by
  have := hind.isProbabilityMeasure
  have hP : t - ∫⁻ ω, ⨆ i, G i ω ∂μ ≤ t * μ {ω | ∀ i, G i ω ≤ t} := by
    rw [tsub_le_iff_right]
    have hu : (1 : ℝ≥0∞) ≤ μ {ω | ∀ i, G i ω ≤ t} + μ {ω | t ≤ ⨆ i, G i ω} := by
      rw [← measure_univ (μ := μ)]
      refine (measure_mono fun ω _ => ?_).trans (measure_union_le _ _)
      rcases le_total (⨆ i, G i ω) t with h | h
      exacts [.inl fun i => (le_iSup (G · ω) i).trans h, .inr h]
    calc t = t * 1 := (mul_one t).symm
      _ ≤ _ := mul_le_mul_right hu t
      _ ≤ _ := by
          rw [mul_add]
          gcongr
          exact mul_meas_ge_le_lintegral₀ (.iSup hG) t
  refine (mul_le_mul_left hP _).trans ?_
  rw [mul_assoc]
  gcongr
  exact (hind.measure_forall_le_mul_sum_setLIntegral_le hG t).trans (setLIntegral_le_lintegral _ _)

/-- **Large values of independent variables**, for real numbers: if `K` is the mean of the largest
of the independent, nonnegative and integrable `G i`, then
`(s - K) * ∑ i, 𝔼[G i; s < G i] ≤ s * K` for `0 ≤ s`. -/
theorem sub_mul_sum_setIntegral_le {G : ι → Ω → ℝ} (hind : iIndepFun G μ)
    (hi : ∀ i, Integrable (G i) μ) (h0 : ∀ i ω, 0 ≤ G i ω) {s : ℝ} (hs : 0 ≤ s) :
    (s - ∫ ω, ⨆ i, G i ω ∂μ) * ∑ i, ∫ ω in {ω | s < G i ω}, G i ω ∂μ ≤
      s * ∫ ω, ⨆ i, G i ω ∂μ := by
  set K := ∫ ω, ⨆ i, G i ω ∂μ with hK
  have hsup0 (ω : Ω) : 0 ≤ ⨆ i, G i ω := Real.iSup_nonneg fun i => h0 i ω
  have hK0 : 0 ≤ K := integral_nonneg hsup0
  have hL0 (i : ι) : 0 ≤ ∫ ω in {ω | s < G i ω}, G i ω ∂μ := integral_nonneg (h0 i)
  rcases le_total s K with hsK | hsK
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsK)
      (Finset.sum_nonneg fun i _ => hL0 i)).trans (mul_nonneg hs hK0)
  have hsup : Integrable (fun ω => ⨆ i, G i ω) μ := by
    refine (integrable_finsetSum Finset.univ fun i _ => hi i).mono'
      (AEMeasurable.iSup fun i =>
        (hi i).aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hsup0 ω)]
    exact Real.iSup_le (fun i => Finset.single_le_sum (f := (G · ω)) (fun j _ => h0 j ω)
      (Finset.mem_univ i)) (Finset.sum_nonneg fun j _ => h0 j ω)
  have h := (hind.comp (fun _ => ENNReal.ofReal) fun _ => ENNReal.measurable_ofReal
    ).sub_mul_sum_setLIntegral_le (fun i => (hi i).aemeasurable.ennreal_ofReal) (ENNReal.ofReal s)
  simp only [Function.comp_apply, ENNReal.iSup_ofReal_of_bddAbove (finite_range _).bddAbove,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hsup (ae_of_all _ hsup0), ← hK,
    ← ENNReal.ofReal_sub _ hK0] at h
  simp only [← ofReal_integral_eq_lintegral_ofReal (hi _).integrableOn (ae_of_all _ (h0 _))] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hL0 i, ← ENNReal.ofReal_mul (sub_nonneg.2 hsK),
    ← ENNReal.ofReal_mul hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs hK0)).1 h

end ProbabilityTheory.iIndepFun
