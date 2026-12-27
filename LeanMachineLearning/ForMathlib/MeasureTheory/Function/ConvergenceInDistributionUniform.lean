/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Slutsky's theorem for sample spaces that depend on the index

Mathlib has Slutsky's theorem for random elements on one probability space with a metric. Here the
sample spaces may depend on the index, and the values lie in a uniform space with a countably
generated uniformity, for example a countable product of metric spaces. The limit is along any
filter. Mathlib tests weak convergence with Lipschitz functions, which needs a countably generated
filter; here the portmanteau inequality for closed sets replaces this step.

## Main results

* `MeasureTheory.TendstoInDistribution.of_tendsto_asymptoticallyLikely_uniformity`: the theorem for
  random elements.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_asymptoticallyLikely_uniformity`: the theorem
  for families of laws.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology Uniformity

namespace MeasureTheory

/-- Let `F` be continuous. The points `x` with a point `y` at a distance less than `1 / (n + 1)` and
`ε ≤ dist (F x) (F y)` are in a closed set whose measure tends to zero for `n → ∞`. -/
private theorem tendsto_measure_closure_setOf_dist_ge {E E' : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace E'] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {F : E → E'} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ (closure {x | ∃ y, dist x y < 1 / (n + 1) ∧ ε ≤ dist (F x) (F y)}))
      atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ =>
      closure {x | ∃ y, dist x y < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (F x) (F y)} := fun m n h =>
    closure_mono fun x ⟨y, hy, hy'⟩ => ⟨y, hy.trans_le (one_div_le_one_div_of_le (by positivity)
      (by gcongr)), hy'⟩
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => isClosed_closure.measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  suffices h0 : ⋂ n : ℕ, closure {x | ∃ y, dist x y < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (F x) (F y)} = ∅ by rwa [h0, measure_empty] at h
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.1 hF.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨x', ⟨y, hy, hy'⟩, hx'⟩ := Metric.mem_closure_iff.1 (Set.mem_iInter.1 hx n) (δ / 2)
    (half_pos hδ)
  rw [dist_comm] at hx'
  have h1 := hFδ (hx'.trans (half_lt_self hδ))
  have h2 := hFδ ((dist_triangle_left y x x').trans_lt (add_lt_add (hy.trans hn) hx') |>.trans_eq
    (add_halves δ))
  linarith [dist_triangle_right (F x') (F y) (F x)]

/-- **The extended continuous mapping theorem for two close families.** Let `X i` converge in
distribution, and let `Y i` be close to `X i` with a probability that tends to one. Then
`F (Y i) - F (X i)` tends to zero in probability for every continuous `F`, which need not be
uniformly continuous. -/
private theorem tendsto_measure_dist_comp_ge {ι E E' Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [PseudoMetricSpace E]
    [PseudoMetricSpace E'] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    {X Y : ∀ i, Ω i → E} {Z : Ω' → E} (hX : TendstoInDistribution X l Z P P')
    (h : Tendsto (fun x : Σ i, Ω i => (X x.1 x.2, Y x.1 x.2)) (asymptoticallyLikely l P) (𝓤 E))
    {F : E → E'} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => P i {ω | ε ≤ dist (F (X i ω)) (F (Y i ω))}) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have hδ2 := ENNReal.half_pos hδ.ne'
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable_limit).2 ‹_›
  obtain ⟨n, hn⟩ := ((tendsto_measure_closure_setOf_dist_ge (P'.map Z) hF hε).eventually_lt_const
    hδ2).exists
  have h1 := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto isClosed_closure).trans_lt
      hn)
  have h2 := (eventually_asymptoticallyLikely_iff.1 (h.eventually
    (Metric.dist_mem_uniformity (Nat.one_div_pos_of_nat (α := ℝ) (n := n))))).eventually_lt_const
      hδ2
  filter_upwards [h1, h2] with i h1 h2
  rw [← ENNReal.add_halves δ]
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add ((Measure.le_map_apply (hX.forall_aemeasurable i) _).trans h1.le) h2.le))
  by_cases hc : dist (X i ω) (Y i ω) < 1 / ((n : ℝ) + 1)
  · exact .inl (subset_closure ⟨_, hc, hω⟩)
  · exact .inr hc

/-- **Slutsky's theorem in a uniform space.** Let the random elements `X i` converge in distribution
to `Z`, and let `Y i` be close to `X i` with a probability that tends to one, for every entourage.
Then `Y i` converges in distribution to `Z`. The sample spaces may depend on `i`, and the limit is
along any filter, for example an ultrafilter. Every countable product of metric spaces is allowed,
and there the closeness may be verified coordinatewise. -/
theorem TendstoInDistribution.of_tendsto_asymptoticallyLikely_uniformity {ι E Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [UniformSpace E] [(𝓤 E).IsCountablyGenerated] [MeasurableSpace E]
    [OpensMeasurableSpace E] {l : Filter ι} {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z P P') (hY : ∀ i, AEMeasurable (Y i) (P i))
    (h : Tendsto (fun x : Σ i, Ω i => (X x.1 x.2, Y x.1 x.2)) (asymptoticallyLikely l P) (𝓤 E)) :
    TendstoInDistribution Y l Z P P' := by
  let := UniformSpace.pseudoMetricSpace E
  refine ⟨hY, hX.aemeasurable_limit, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_⟩
  intro F
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hX.tendsto F
  have hm {W : ∀ i, Ω i → E} (hW : ∀ i, AEMeasurable (W i) (P i)) i :
      AEStronglyMeasurable (fun ω => F (W i ω)) (P i) :=
    (F.continuous.measurable.comp_aemeasurable (hW i)).aestronglyMeasurable
  have hint {W : ∀ i, Ω i → E} (hW : ∀ i, AEMeasurable (W i) (P i)) i :
      Integrable (fun ω => F (W i ω)) (P i) :=
    .of_bound (hm hW i) ‖F‖ (ae_of_all _ fun ω => F.norm_coe_le_norm _)
  have hsub := tendsto_integral_of_tendsto_measureReal_norm_sub_ge P (a := (0 : ℝ)) (C := 2 * ‖F‖)
    (F := fun i ω => F (Y i ω) - F (X i ω)) (fun i => (hm hY i).sub (hm hX.forall_aemeasurable i))
    (.of_forall fun i => ae_of_all _ fun ω =>
      (dist_eq_norm _ _).symm.trans_le (F.dist_le_two_norm _ _)) fun ε hε => by
      refine (ENNReal.tendsto_toReal_zero_iff fun i => measure_ne_top _ _).2
        ((tendsto_measure_dist_comp_ge hX h F.continuous hε).congr fun i => ?_)
      simp only [sub_zero, ← dist_eq_norm, dist_comm (F (Y i _))]
  simp only [ProbabilityMeasure.coe_mk, Measure.toProbabilityMeasure] at hlim ⊢
  have := hsub.add hlim
  simp only [zero_add] at this
  refine this.congr fun i => ?_
  rw [integral_sub (hint hY i) (hint hX.forall_aemeasurable i),
    integral_map (hY i) F.continuous.measurable.aestronglyMeasurable,
    integral_map (hX.forall_aemeasurable i) F.continuous.measurable.aestronglyMeasurable,
    sub_add_cancel]

/-- **Slutsky's theorem for laws.** Let `Λ i` and `Λ' i` be the laws of `X i` and of `Y i`, where
`Y i` is close to `X i` with a probability that tends to one, for every entourage. If the laws `Λ i`
converge weakly to `Γ`, then the laws `Λ' i` converge weakly to `Γ`. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_asymptoticallyLikely_uniformity {ι E : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [UniformSpace E]
    [(𝓤 E).IsCountablyGenerated] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    {X Y : ∀ i, Ω i → E} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hY : ∀ i, AEMeasurable (Y i) (P i)) {Λ Λ' : ι → ProbabilityMeasure E}
    (hΛ : ∀ i, (Λ i : Measure E) = (P i).map (X i))
    (hΛ' : ∀ i, (Λ' i : Measure E) = (P i).map (Y i)) {Γ : ProbabilityMeasure E}
    (hlim : Tendsto Λ l (𝓝 Γ))
    (h : Tendsto (fun x : Σ i, Ω i => (X x.1 x.2, Y x.1 x.2)) (asymptoticallyLikely l P) (𝓤 E)) :
    Tendsto Λ' l (𝓝 Γ) := by
  have (i : ι) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (hX i)).1 (hΛ i ▸ inferInstance)
  have hlim' : TendstoInDistribution X l (id : E → E) P (Γ : Measure E) := by
    refine ⟨hX, aemeasurable_id, ?_⟩
    convert hlim using 2
    · exact Subtype.ext (hΛ _).symm
    · exact Subtype.ext Measure.map_id
  have hY' := (hlim'.of_tendsto_asymptoticallyLikely_uniformity hY h).tendsto
  convert hY' using 2
  · exact Subtype.ext (hΛ' _)
  · exact Subtype.ext Measure.map_id.symm

end MeasureTheory
