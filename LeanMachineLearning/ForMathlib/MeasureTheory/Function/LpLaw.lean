/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# The law of an element of `Lᵖ` as a point of the Wasserstein space

For a probability measure `π`, the law of `X ∈ Lᵖ(π; E)` is a probability measure on `E` with finite
`p`-moment. This file bundles it as a point of the Wasserstein space `P_p(E)`.

## Main definitions

* `MeasureTheory.Lp.law`: the law of an element of `Lᵖ`, as a map `Lᵖ(π; E) → P_p(E)`.
* `TauCeti.WassersteinSpace.idLp`: the identity map of `E`, as an element of `Lᵖ(μ; E)`.
* `TauCeti.WassersteinSpace.empirical`: the empirical measure of a finite nonempty family of points.

## Main statements

* `MeasureTheory.Lp.lipschitzWith_law`: `Lp.law` is Lipschitz with constant `1`.
* `MeasureTheory.Lp.law_compMeasurePreserving`: the law is invariant under measure preserving maps.
* `TauCeti.IsCoupling.edist_le_edist_toLp`, `TauCeti.WassersteinSpace.le_edist`: the distance of two
  laws is the infimum of the `Lᵖ` distances of the pairs of random variables with these laws.
-/

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal

variable {S E : Type*} [MeasurableSpace S] {π : Measure S} [IsProbabilityMeasure π]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {p : ℝ≥0∞}

namespace MeasureTheory.Lp

/-- The law of an element of `Lᵖ(π; E)`, as a probability measure with finite `p`-moment. -/
noncomputable def law (X : Lp E p π) : WassersteinSpace p E :=
  .mk (π.toProbabilityMeasure.map X) <| by
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      hasFiniteMoment_iff_memLp_id]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (Lp.aestronglyMeasurable X).aemeasurable).2 (Lp.memLp X)

theorem coe_law (X : Lp E p π) : ((law X : ProbabilityMeasure E) : Measure E) = π.map X := by
  rw [law, WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]

theorem coe_law_toLp {X : S → E} (hX : MemLp X p π) :
    ((law (hX.toLp X) : ProbabilityMeasure E) : Measure E) = π.map X := by
  rw [coe_law, Measure.map_congr hX.coeFn_toLp]

/-- The representative of an element of `Lᵖ` is a measure preserving map onto its law. -/
theorem measurePreserving_law (X : Lp E p π) :
    MeasurePreserving X π ((law X : ProbabilityMeasure E) : Measure E) :=
  ⟨(Lp.stronglyMeasurable X).measurable, (coe_law X).symm⟩

/-- Composition with a measure preserving map does not change the law. -/
theorem law_compMeasurePreserving {S' : Type*} [MeasurableSpace S'] {π' : Measure S'}
    [IsProbabilityMeasure π'] {f : S' → S} (hf : MeasurePreserving f π' π) (X : Lp E p π) :
    law (compMeasurePreserving f hf X) = law X := by
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [coe_law, coe_law, Measure.map_congr (coeFn_compMeasurePreserving X hf),
    ← Measure.map_map (Lp.stronglyMeasurable X).measurable hf.measurable, hf.map_eq]

/-- The Wasserstein distance of the laws is at most the `Lᵖ` distance. -/
theorem lipschitzWith_law [CompleteSpace E] [Fact (1 ≤ p)] :
    LipschitzWith 1 (law : Lp E p π → WassersteinSpace p E) := fun X Y => by
  have hX := (Lp.stronglyMeasurable X).measurable
  have hY := (Lp.stronglyMeasurable Y).measurable
  have h := wassersteinEDist_map_le_eLpNorm (p := p) π.isCoupling_diagonalCoupling
    (Lp.aestronglyMeasurable X) (Lp.aestronglyMeasurable Y)
  rw [← coe_law, ← coe_law, ← WassersteinSpace.edist_def] at h
  rw [ENNReal.coe_one, one_mul, Lp.edist_def]
  refine h.trans_eq ?_
  have hm : Measurable fun q : S × S => edist (X q.1) (Y q.2) := by fun_prop
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable π.measurePreserving_diagonal]
  exact eLpNorm_congr_eNorm_ae (hm.comp (by fun_prop)).aestronglyMeasurable
    (hX.sub hY).aestronglyMeasurable (.of_forall fun s => by simp [eDist_eq_eNorm_sub])

end MeasureTheory.Lp

namespace TauCeti

namespace WassersteinSpace

/-- The identity map of `E`, as an element of `Lᵖ(μ; E)` for a law `μ` with finite `p`-moment. -/
noncomputable def idLp (μ : WassersteinSpace p E) :
    Lp E p ((μ : ProbabilityMeasure E) : Measure E) :=
  μ.hasFiniteMoment.memLp_id.toLp id

theorem coeFn_idLp (μ : WassersteinSpace p E) :
    μ.idLp =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] id :=
  MemLp.coeFn_toLp _

@[simp]
theorem law_idLp (μ : WassersteinSpace p E) : Lp.law μ.idLp = μ := by
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [idLp, Lp.coe_law_toLp, Measure.map_id]

/-- An element of `Lᵖ` is the composition of the identity map, as an element of `Lᵖ` of its law,
with the measure preserving map given by its representative. -/
theorem compMeasurePreserving_idLp (X : Lp E p π) :
    Lp.compMeasurePreserving X (Lp.measurePreserving_law X) (Lp.law X).idLp = X := by
  refine Lp.ext ?_
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    ((Lp.measurePreserving_law X).quasiMeasurePreserving.ae_eq_comp (coeFn_idLp _))

/-- To bound a number by the Wasserstein distance of two laws it is enough to bound it by the `Lᵖ`
distance of every pair of random variables with these laws. The random variables can be taken on
the space `E × E`. -/
theorem le_edist [CompleteSpace E] [Fact (1 ≤ p)] {μ ν : WassersteinSpace p E} {a : ℝ≥0∞}
    (h : ∀ (π : Measure (E × E)) [IsProbabilityMeasure π] (X Y : Lp E p π),
      Lp.law X = μ → Lp.law Y = ν → a ≤ edist X Y) : a ≤ edist μ ν := by
  rw [edist_def]
  refine le_wassersteinEDist fun π hπ => ?_
  have hπ1 : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h1 : MemLp Prod.fst p π := memLp_of_hasFiniteMoment_map (by fun_prop) (by
    rw [← Measure.fst, hπ.fst_eq]
    exact μ.hasFiniteMoment)
  have h2 : MemLp Prod.snd p π := memLp_of_hasFiniteMoment_map (by fun_prop) (by
    rw [← Measure.snd, hπ.snd_eq]
    exact ν.hasFiniteMoment)
  refine (h π (h1.toLp _) (h2.toLp _) ?_ ?_).trans_eq ?_
  · refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [Lp.coe_law_toLp, ← hπ.fst_eq, Measure.fst]
  · refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [Lp.coe_law_toLp, ← hπ.snd_eq, Measure.snd]
  · rw [Lp.edist_toLp_toLp]
    exact eLpNorm_congr_eNorm_ae (measurable_fst.sub measurable_snd).aestronglyMeasurable
      measurable_edist.aestronglyMeasurable (.of_forall fun z => by simp [eDist_eq_eNorm_sub])

/-- A Lipschitz function is integrable for a law with finite `p`-moment, `1 ≤ p`. -/
theorem integrable_of_lipschitzWith {F : Type*} [NormedAddCommGroup F] [Fact (1 ≤ p)] {L : ℝ≥0}
    {f : E → F} (hf : LipschitzWith L f) (μ : WassersteinSpace p E) :
    Integrable f ((μ : ProbabilityMeasure E) : Measure E) := by
  have h : LipschitzWith L fun x => f x - f 0 := by simpa using hf.sub (.const (f 0))
  have := ((h.comp_memLp (by simp) μ.hasFiniteMoment.memLp_id).integrable Fact.out).add
    (integrable_const (f 0))
  simpa [Function.comp_def, Pi.add_def] using this

/-- **The easy half of the Kantorovich duality.** The mean of a Lipschitz function, with values in a
normed space, is a Lipschitz function of the law, with the same constant. -/
theorem lipschitzWith_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [Fact (1 ≤ p)] {L : ℝ≥0} {f : E → F} (hf : LipschitzWith L f) :
    LipschitzWith L fun μ : WassersteinSpace p E =>
      ∫ x, f x ∂((μ : ProbabilityMeasure E) : Measure E) := by
  intro μ ν
  rcases eq_or_ne L 0 with rfl | hL
  · have hc (x : E) : f x = f 0 := edist_le_zero.1 (by simpa using hf x 0)
    by_cases hF : CompleteSpace F
    · simp [hc]
    · simp [integral_of_not_completeSpace hF]
  rw [mul_comm, ← ENNReal.div_le_iff (by simpa using hL) ENNReal.coe_ne_top]
  refine le_edist fun π _ X Y hX hY => ?_
  have hp : 1 ≤ p := Fact.out
  have hint (Z : Lp E p π) : Integrable (fun s => f (Z s)) π := by
    have := integrable_of_lipschitzWith hf (Lp.law Z)
    rw [Lp.coe_law] at this
    exact this.comp_aemeasurable (Lp.aestronglyMeasurable Z).aemeasurable
  have hmap (Z : Lp E p π) :
      ∫ x, f x ∂((Lp.law Z : ProbabilityMeasure E) : Measure E) = ∫ s, f (Z s) ∂π := by
    rw [Lp.coe_law, integral_map (Lp.aestronglyMeasurable Z).aemeasurable
      hf.continuous.stronglyMeasurable.aestronglyMeasurable]
  have hXY : AEStronglyMeasurable (X - Y : E × E → E) π :=
    (Lp.aestronglyMeasurable X).sub (Lp.aestronglyMeasurable Y)
  rw [ENNReal.div_le_iff (by simpa using hL) ENNReal.coe_ne_top, ← hX, ← hY]
  beta_reduce
  rw [hmap, hmap, eDist_eq_eNorm_sub, ← integral_sub (hint X) (hint Y)]
  calc ‖∫ s, (f (X s) - f (Y s)) ∂π‖ₑ
    _ ≤ ∫⁻ s, ‖f (X s) - f (Y s)‖ₑ ∂π := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s, L * ‖(X - Y : E × E → E) s‖ₑ ∂π := lintegral_mono fun s => by
      rw [← eDist_eq_eNorm_sub, Pi.sub_apply, ← eDist_eq_eNorm_sub]
      exact hf _ _
    _ = L * eLpNorm (X - Y : E × E → E) 1 π := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, eLpNorm_one_eq_lintegral_eNorm hXY]
    _ ≤ L * eLpNorm (X - Y : E × E → E) p π := by
      gcongr
      exact eLpNorm_le_eLpNorm_of_exponent_le hp
    _ = edist X Y * L := by rw [Lp.edist_def, mul_comm]

/-- The empirical measure of a finite nonempty family of points, as a law with finite
`p`-moment. -/
noncomputable def empirical {κ : Type*} [Fintype κ] [Nonempty κ] (p : ℝ≥0∞) (x : κ → E) :
    WassersteinSpace p E :=
  .mk (Probability.empiricalMeasureOfFintype x) <| by
    classical
    rw [Probability.empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]
    exact hasFiniteMoment_of_ae_mem_finset 0 (Probability.ae_mem_image_empiricalFiniteMeasure x)

theorem coe_empirical {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → E) :
    (empirical p x : ProbabilityMeasure E) = Probability.empiricalMeasureOfFintype x :=
  WassersteinSpace.coe_mk _ _

end WassersteinSpace

end TauCeti
