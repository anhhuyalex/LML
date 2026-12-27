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
generated uniformity, for example a countable product of metric spaces.

## Main results

* `MeasureTheory.TendstoInDistribution.of_tendsto_asymptoticallyLikely_uniformity`: the theorem for
  random elements.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_asymptoticallyLikely_uniformity`: the theorem
  for families of laws.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology Uniformity

namespace MeasureTheory

/-- **Slutsky's theorem in a uniform space.** Let the random elements `X i` converge in distribution
to `Z`, and let `Y i` be close to `X i` with a probability that tends to one, for every entourage.
Then `Y i` converges in distribution to `Z`. The sample spaces may depend on `i`. Every countable
product of metric spaces is allowed, and there the closeness may be verified coordinatewise. -/
theorem TendstoInDistribution.of_tendsto_asymptoticallyLikely_uniformity {ι E Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [UniformSpace E] [(𝓤 E).IsCountablyGenerated] [MeasurableSpace E]
    [OpensMeasurableSpace E] {l : Filter ι} [l.IsCountablyGenerated] {X Y : ∀ i, Ω i → E}
    {Z : Ω' → E} (hX : TendstoInDistribution X l Z P P') (hY : ∀ i, AEMeasurable (Y i) (P i))
    (h : Tendsto (fun x : Σ i, Ω i => (X x.1 x.2, Y x.1 x.2)) (asymptoticallyLikely l P) (𝓤 E)) :
    TendstoInDistribution Y l Z P P' := by
  let := UniformSpace.pseudoMetricSpace E
  refine ⟨hY, hX.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F ⟨M, hM⟩ ⟨L, hF⟩
  have hlim := tendsto_iff_forall_lipschitz_integral_tendsto.1 hX.tendsto F ⟨M, hM⟩ ⟨L, hF⟩
  have hm {W : ∀ i, Ω i → E} (hW : ∀ i, AEMeasurable (W i) (P i)) i :
      AEStronglyMeasurable (fun ω => F (W i ω)) (P i) :=
    (hF.continuous.measurable.comp_aemeasurable (hW i)).aestronglyMeasurable
  have hM' (x y : E) : ‖F x - F y‖ ≤ M := (Real.dist_eq _ _).symm.trans_le (hM x y)
  have hint {W : ∀ i, Ω i → E} (hW : ∀ i, AEMeasurable (W i) (P i)) i :
      Integrable (fun ω => F (W i ω)) (P i) := by
    obtain ⟨ω₀⟩ := (P i).nonempty_of_neZero
    exact .of_bound (hm hW i) (‖F (W i ω₀)‖ + M) (ae_of_all _ fun ω =>
      (norm_le_norm_add_norm_sub' _ (F (W i ω₀))).trans (by gcongr; exact hM' _ _))
  have hsub := tendsto_integral_of_tendsto_measureReal_norm_sub_ge P (a := (0 : ℝ)) (C := M)
    (F := fun i ω => F (Y i ω) - F (X i ω)) (fun i => (hm hY i).sub (hm hX.forall_aemeasurable i))
    (.of_forall fun i => ae_of_all _ fun ω => hM' _ _) fun ε hε => by
      have := eventually_asymptoticallyLikely_iff.1
        (h.eventually (hF.uniformContinuous (Metric.dist_mem_uniformity hε)))
      refine (ENNReal.tendsto_toReal_zero_iff fun i => measure_ne_top _ _).2
        (this.congr fun i => ?_)
      simp [dist_eq_norm, abs_sub_comm (F (X i _))]
  simp only [ProbabilityMeasure.coe_mk, Measure.toProbabilityMeasure] at hlim ⊢
  have := hsub.add hlim
  simp only [zero_add] at this
  refine this.congr fun i => ?_
  rw [integral_sub (hint hY i) (hint hX.forall_aemeasurable i),
    integral_map (hY i) hF.continuous.measurable.aestronglyMeasurable,
    integral_map (hX.forall_aemeasurable i) hF.continuous.measurable.aestronglyMeasurable,
    sub_add_cancel]

/-- **Slutsky's theorem for laws.** Let `Λ i` and `Λ' i` be the laws of `X i` and of `Y i`, where
`Y i` is close to `X i` with a probability that tends to one, for every entourage. If the laws `Λ i`
converge weakly to `Γ`, then the laws `Λ' i` converge weakly to `Γ`. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_asymptoticallyLikely_uniformity {ι E : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [UniformSpace E]
    [(𝓤 E).IsCountablyGenerated] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    [l.IsCountablyGenerated] {X Y : ∀ i, Ω i → E} (hX : ∀ i, AEMeasurable (X i) (P i))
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
