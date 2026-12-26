/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.RandomWeightedSum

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

* `MeasureTheory.integral_sq_measureReal_empiricalMeasure_sub_le`: the variance bound.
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

/-- **Variance of the empirical mass of a set.** For an i.i.d. sample of size `n` of a probability
measure `μ` and a measurable set `s`, `E (μₙ(s) - μ(s))² ≤ 1 / (4n)`. -/
theorem integral_sq_measureReal_empiricalMeasure_sub_le [Nonempty κ] (μ : Measure Y)
    [IsProbabilityMeasure μ] {s : Set Y} (hs : MeasurableSet s) :
    ∫ x,
        ((empiricalFiniteMeasure x : Measure Y).real s - μ.real s) ^ 2 ∂(Measure.pi fun _ : κ => μ)
            ≤
      (4 * Fintype.card κ : ℝ)⁻¹ := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set ε : κ → (κ → Y) → ℝ := fun k x => s.indicator 1 (x k) - μ.real s with hε
  have hm : ∀ k, Measurable (ε k) := fun k =>
    ((measurable_const.indicator hs).comp (measurable_pi_apply k)).sub_const _
  have hind : Pairwise fun k l => IndepFun (ε k) (ε l) (Measure.pi fun _ : κ => μ) := by
    have h := iIndepFun_pi (μ := fun _ : κ => μ)
      (X := fun _ y => s.indicator (1 : Y → ℝ) y - μ.real s)
      fun _ => ((measurable_const.indicator hs).sub_const _).aemeasurable
    exact fun k l hkl => h.indepFun hkl
  have hbd : ∀ k x, ε k x ∈ Icc (-μ.real s) (1 - μ.real s) := fun k x => by
    simp only [hε, mem_Icc]
    rcases em (x k ∈ s) with h | h <;> simp [h]
  have hL2 : ∀ k, MemLp (ε k) 2 (Measure.pi fun _ : κ => μ) := fun k =>
    MemLp.of_bound (hm k).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      have := hbd k x
      have h1 : μ.real s ≤ 1 := measureReal_le_one
      have h0 := measureReal_nonneg (μ := μ) (s := s)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have hmean : ∀ k, ∫ x, ε k x ∂(Measure.pi fun _ : κ => μ) = 0 := fun k => by
    have hint : ∫ x, s.indicator (1 : Y → ℝ) (x k) ∂(Measure.pi fun _ : κ => μ) = μ.real s := by
      have h := integral_map (μ := Measure.pi fun _ : κ => μ) (φ := fun x => x k)
        (measurable_pi_apply k).aemeasurable (f := s.indicator (1 : Y → ℝ))
        (measurable_const.indicator hs).aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : κ => μ) k).map_eq, integral_indicator_one hs] at h
      exact h.symm
    have hi : Integrable (fun x : κ → Y => s.indicator (1 : Y → ℝ) (x k))
        (Measure.pi fun _ : κ => μ) :=
      Integrable.of_bound (C := 1) ((measurable_const.indicator hs).comp
        (measurable_pi_apply k)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          by_cases hx : x k ∈ s <;> simp [hx])
    simp only [hε]
    rw [integral_sub hi (integrable_const _), hint, integral_const]
    simp
  have hvar : ∀ k, Var[ε k; Measure.pi fun _ : κ => μ] ≤ 1 / 4 := fun k => by
    refine (variance_le_sq_of_bounded (Filter.Eventually.of_forall (hbd k))
      (hm k).aemeasurable).trans (le_of_eq ?_)
    ring
  have key := integral_sq_sum_mul_le hind hL2 hmean hvar (fun _ => n⁻¹)
  have hrw : ∀ x : κ → Y, (empiricalFiniteMeasure x : Measure Y).real s - μ.real s = ∑ k,
      n⁻¹ * ε k x := fun x => by
    rw [measureReal_def, empiricalFiniteMeasure_apply_toReal x hs, ← Finset.mul_sum, hε]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [mul_sub, ← hn, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
  simp_rw [hrw]
  refine key.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  field_simp
  ring

/-- **Mean deviation of the empirical mass of a set.** For an i.i.d. sample of size `n` of a
probability measure `μ`, `E (μₙ(s) - μ(s))⁺ ≤ 1 / (2 √n)`. -/
theorem lintegral_empiricalMeasure_sub_le [Nonempty κ] (μ : Measure Y) [IsProbabilityMeasure μ]
    {s : Set Y} (hs : MeasurableSet s) :
    ∫⁻ x, ((empiricalFiniteMeasure x : Measure Y) s - μ s) ∂(Measure.pi fun _ : κ => μ) ≤
      ENNReal.ofReal (2 * √(Fintype.card κ))⁻¹ := by
  set P := Measure.pi fun _ : κ => μ
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set Z : (κ → Y) → ℝ := fun x => (empiricalFiniteMeasure x : Measure Y).real s - μ.real s with hZ
  have hZm : Measurable Z := by
    refine Measurable.sub_const ?_ _
    simp_rw [measureReal_def, empiricalFiniteMeasure_apply_toReal _ hs]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (measurable_const.indicator hs).comp (measurable_pi_apply k))
  have hpt : ∀ x,
      (empiricalFiniteMeasure x : Measure Y) s - μ s ≤ ENNReal.ofReal |Z x| := fun x => by
    have hfin : (empiricalFiniteMeasure x : Measure Y) s ≠ ⊤ := by
      rw [empiricalFiniteMeasure_apply (x := x) hs]
      exact ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun k _ => by
        by_cases hk : x k ∈ s <;> simp [hk])
    rw [← ENNReal.ofReal_toReal hfin, ← ofReal_measureReal (μ := μ),
      ← ENNReal.ofReal_sub _ measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hsq : (∫⁻ x, ENNReal.ofReal |Z x| ∂P) ^ 2 ≤ ENNReal.ofReal (4 * n)⁻¹ := by
    refine (pow_lintegral_le_lintegral_pow (f := fun x => ENNReal.ofReal |Z x|)
      ((continuous_abs.measurable.comp hZm).ennreal_ofReal).aemeasurable two_ne_zero).trans ?_
    simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (integral_sq_measureReal_empiricalMeasure_sub_le μ hs)
    · refine Integrable.of_bound (C := 1) (hZm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      have h1 : (empiricalFiniteMeasure x : Measure Y).real s ≤ 1 := measureReal_le_one
      have h2 : μ.real s ≤ 1 := measureReal_le_one
      have h3 := measureReal_nonneg (μ := (empiricalFiniteMeasure x : Measure Y)) (s := s)
      have h4 := measureReal_nonneg (μ := μ) (s := s)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
  have hc : ENNReal.ofReal (4 * n)⁻¹ = ENNReal.ofReal (2 * √n)⁻¹ ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), inv_pow, mul_pow, Real.sq_sqrt hn0.le]
    norm_num
  rw [hc] at hsq
  exact (lintegral_mono hpt).trans ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq)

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
