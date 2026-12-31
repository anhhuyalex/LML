/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalVariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# A quantitative law of large numbers for empirical measures in transport cost

Let `x₁, …, xₙ` be an i.i.d. sample of a probability measure `μ` on a space whose distance is
bounded by `D`, and cut the space into `m` measurable pieces, each within `δ` of a center. The
empirical measure of a piece has variance at most `1 / (4n)`, so its mean deviation is at most
`1 / (2 √n)`, and the partition bound `MeasureTheory.transportCost_edist_le_of_partition` (the
book's (A.73)) gives
`E W₁(μₙ, μ) ≤ 2 δ + D m / (2 √n)`, uniformly in `μ`. With `Δ ≤ D W₁` the same holds for the
quadratic cost. This is the law of large numbers in `Δ` that Talagrand uses in Section 7.6 (the
operators `A` and `B` are limits of laws of sums over empirical samples).

## Main declarations

* `MeasureTheory.lintegral_empiricalMeasure_sub_le`: the mean deviation of one piece.
* `MeasureTheory.lintegral_transportCost_edist_empiricalMeasure_le`: the bound for `W₁`.
* `MeasureTheory.lintegral_transportCost_edist_sq_empiricalMeasure_le`: the bound for `Δ`.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {Y κ : Type*} [MeasurableSpace Y] [Fintype κ]

/-- **Mean deviation of the empirical mass of a set.** For an i.i.d. sample of size `n` of a
probability measure `μ`, `E (μₙ(s) - μ(s))⁺ ≤ 1 / (2 √n)`. -/
theorem lintegral_empiricalMeasure_sub_le [Nonempty κ] (μ : Measure Y) [IsProbabilityMeasure μ]
    {s : Set Y} (hs : MeasurableSet s) :
    ∫⁻ x, ((empiricalFiniteMeasure x : Measure Y) s - μ s) ∂(Measure.pi fun _ : κ => μ) ≤
      ENNReal.ofReal (2 * √(Fintype.card κ))⁻¹ := by
  have hind : iIndepFun (fun (k : κ) (x : κ → Y) ↦ x k) (Measure.pi fun _ : κ => μ) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hdev := lintegral_enorm_measureReal_empiricalFiniteMeasure_sub_le
    (fun k ↦ (measurePreserving_eval (fun _ : κ ↦ μ) k).hasLaw) (fun _ _ h ↦ hind.indepFun h) hs
  refine (lintegral_mono fun x ↦ ?_).trans (hdev.trans (ENNReal.ofReal_le_ofReal
    (Real.sqrt_mul_one_sub_div_le _ (Nat.cast_nonneg _))))
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := μ),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

variable [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [StandardBorelSpace Y]
  [Nonempty Y]

/-- **The law of large numbers for empirical measures in transport cost, quantitative form.** If
`edist ≤ D` and the space is cut into `m` measurable pieces `P i`, each within `δ` of a center
`c i`, then for an i.i.d. sample of size `n` of any probability measure `μ`,
`E W₁(μₙ, μ) ≤ 2 δ + D m / (2 √n)`. -/
theorem lintegral_transportCost_edist_empiricalMeasure_le [Nonempty κ] {ι : Type*} [Fintype ι]
    (P : ι → Set Y) (hP : ∀ i, MeasurableSet (P i)) (hd : Pairwise (Function.onFun Disjoint P))
    (hc : (⋃ i, P i) = univ) (c : ι → Y) {δ : ℝ≥0∞} (h : ∀ i, ∀ y ∈ P i, edist y (c i) ≤ δ)
    {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D) (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∫⁻ x, transportCost (fun z : Y × Y => edist z.1 z.2) (empiricalFiniteMeasure x) μ
        ∂(Measure.pi fun _ : κ => μ) ≤
      2 * δ + D * (Fintype.card ι * ENNReal.ofReal (2 * √(Fintype.card κ))⁻¹) := by
  have hpt : ∀ x : κ → Y,
      transportCost (fun z : Y × Y => edist z.1 z.2) (empiricalFiniteMeasure x) μ ≤
      2 * δ + D * ∑ i, ((empiricalFiniteMeasure x : Measure Y) (P i) - μ (P i)) := fun x => by
    refine (transportCost_edist_le_of_partition P hP hd hc c (fun _ => δ) h hD _ μ).trans
      (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_measure_partition P hP hd hc,
      sum_measure_partition P hP hd hc, measure_univ, measure_univ, one_add_one_eq_two, mul_comm]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total ((empiricalFiniteMeasure x : Measure Y) (P i)) (μ (P i)) with hle | hle
    · rw [min_eq_left hle, tsub_self, tsub_eq_zero_of_le hle]
    · rw [min_eq_right hle]
  have hmeas : ∀ i,
      Measurable fun x : κ → Y => (empiricalFiniteMeasure x : Measure Y) (P i) - μ
          (P i) := fun i => by
    simp_rw [empiricalFiniteMeasure_apply (hP i)]
    exact (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (measurable_const.indicator (hP i)).comp (measurable_pi_apply k))).sub_const _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _
      (Finset.measurable_sum _ fun i _ => hmeas i), lintegral_finsetSum _ fun i _ => hmeas i]
  gcongr
  calc ∑ i, ∫⁻ x,
      ((empiricalFiniteMeasure x : Measure Y) (P i) - μ (P i)) ∂(Measure.pi fun _ : κ => μ)
      ≤ ∑ _i : ι, ENNReal.ofReal (2 * √(Fintype.card κ))⁻¹ :=
        Finset.sum_le_sum fun i _ => lintegral_empiricalMeasure_sub_le μ (hP i)
    _ = _ := by simp

/-- **The law of large numbers for empirical measures in the quadratic cost `Δ`.** Under the
hypotheses of `lintegral_transportCost_edist_empiricalMeasure_le` (with `D < ∞`),
`E Δ(μₙ, μ) ≤ D (2 δ + D m / (2 √n))`. -/
theorem lintegral_transportCost_edist_sq_empiricalMeasure_le [Nonempty κ] {ι : Type*} [Fintype ι]
    (P : ι → Set Y) (hP : ∀ i, MeasurableSet (P i)) (hd : Pairwise (Function.onFun Disjoint P))
    (hc : (⋃ i, P i) = univ) (c : ι → Y) {δ : ℝ≥0∞} (h : ∀ i, ∀ y ∈ P i, edist y (c i) ≤ δ)
    {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D) (hDt : D ≠ ⊤) (μ : Measure Y)
    [IsProbabilityMeasure μ] :
    ∫⁻ x, transportCost (fun z : Y × Y => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure x) μ
        ∂(Measure.pi fun _ : κ => μ) ≤
      D * (2 * δ + D * (Fintype.card ι * ENNReal.ofReal (2 * √(Fintype.card κ))⁻¹)) := by
  refine (lintegral_mono fun x => ?_).trans ((lintegral_const_mul' _ _ hDt).trans_le
    (mul_le_mul_right (lintegral_transportCost_edist_empiricalMeasure_le P hP hd hc c h hD μ) _))
  exact transportCost_edist_sq_le_mul hD hDt _ _

omit [BorelSpace Y] [SecondCountableTopology Y] [StandardBorelSpace Y] [Nonempty Y] in
/-- A totally bounded space has, for every `δ > 0`, a finite measurable partition into pieces
within `δ` of their centers (the pieces are the disjointed `δ`-balls of a finite cover). -/
theorem exists_partition_edist_le_of_totallyBounded [OpensMeasurableSpace Y]
    (hY : TotallyBounded (univ : Set Y)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (m : ℕ) (P : Fin m → Set Y) (c : Fin m → Y), (∀ i, MeasurableSet (P i)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = univ ∧
      ∀ i, ∀ y ∈ P i, edist y (c i) ≤ δ := by
  obtain ⟨t, htf, hcov⟩ := EMetric.totallyBounded_iff.1 hY δ hδ
  obtain ⟨m, f, hf⟩ := htf.fin_embedding
  refine ⟨m, disjointed fun j => Metric.eball (f j) δ, f,
    fun j => ?_,
    disjoint_disjointed _, ?_, fun j y hy => (Metric.mem_eball.1 (disjointed_subset _ j hy)).le⟩
  · simp only [disjointed_eq_inter_compl]
    exact Metric.isOpen_eball.measurableSet.inter (MeasurableSet.biInter (to_countable _)
      fun k _ => Metric.isOpen_eball.measurableSet.compl)
  rw [iUnion_disjointed]
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov (mem_univ y))
  obtain ⟨j, rfl⟩ : z ∈ range f := hf ▸ hz
  exact mem_iUnion.2 ⟨j, hyz⟩

/-- **The law of large numbers for empirical measures in `Δ`, uniformly in the law.** On a totally
bounded space with `edist ≤ D < ∞`, the expected quadratic transport cost between the empirical
measure of an i.i.d. sample of size `n + 1` and its law tends to `0`, uniformly over all
probability measures. -/
theorem tendsto_iSup_lintegral_transportCost_edist_sq_empiricalMeasure
    (hY : TotallyBounded (univ : Set Y)) {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    (hDt : D ≠ ⊤) :
    Filter.Tendsto (fun n : ℕ => ⨆ (μ : Measure Y) (_ : IsProbabilityMeasure μ),
      ∫⁻ x, transportCost (fun z : Y × Y => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure x) μ
        ∂(Measure.pi fun _ : Fin (n + 1) => μ)) Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Filter.Eventually.of_forall fun _ => hεt ▸ le_top
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨δ, hδ, hDδ⟩ :=
    ENNReal.exists_pos_mul_lt (ENNReal.mul_ne_top hDt ENNReal.ofNat_ne_top : D * 2 ≠ ⊤) hε2
  obtain ⟨m, P, c, hP, hd, hc, h⟩ := exists_partition_edist_le_of_totallyBounded hY hδ
  have hlim : Filter.Tendsto (fun n : ℕ => D * (D * (m * ENNReal.ofReal
      (2 * √((n + 1 : ℕ) : ℝ))⁻¹))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (2 * √((n + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop two_pos
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_add_atTop_nat 1))))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal h1) (Or.inr (ENNReal.natCast_ne_top m))) (Or.inr hDt)) (Or.inr hDt)
    simpa using h2
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ε / 2) (ENNReal.half_pos hε.ne')] with n hn
  refine iSup₂_le fun μ hμ => ?_
  refine (lintegral_transportCost_edist_sq_empiricalMeasure_le P hP hd hc c h hD hDt μ).trans ?_
  rw [mul_add, Fintype.card_fin, ← mul_assoc, ← ENNReal.add_halves ε]
  exact add_le_add (by rw [mul_comm]; exact hDδ.le) (Eq.trans_le (by simp) hn)

end MeasureTheory
