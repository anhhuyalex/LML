/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteDensity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity

/-!
# The site density of a random Gibbs measure as a random element of `L¹`

For a jointly measurable random energy `U ω σ ≤ C`, the density of the law of the coordinate
`σ j` under the Gibbs measure `(Measure.pi η).tilted (U ω)` is, for every `ω`, the `L¹(η j)` class
of `x ↦ (∫ exp (U ω (σ with σ j := x)) dη(σ)) / ∫ exp (U ω σ) dη(σ)`
(`map_eval_pi_tilted_eq_withDensity`). This class is a measurable function of `ω`
(`exists_measurable_siteDensityClass`), so the law of the site density is a well defined measure on
`L¹(η j)`: it is the measure `μ_N` of Talagrand's Section 6.7 when `U` is the random energy of the
diluted model. A density of the law is determined almost everywhere
(`ae_eq_of_map_eval_pi_tilted_eq_withDensity`), so any pointwise property of one version of the
density (such as the log-Lipschitz bound of Lemma 6.7.4) passes to the class.

## Main declarations

* `MeasureTheory.exists_measurable_siteDensityClass`
* `MeasureTheory.ae_eq_of_map_eval_pi_tilted_eq_withDensity`
-/

@[expose] public section

open MeasureTheory Function Real
open scoped ENNReal

namespace MeasureTheory

variable {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  (η : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (η j)] (j : J)

/-- A density of the law of one coordinate of a Gibbs measure is almost everywhere equal to the
explicit density `(∫ exp (U (σ with σ j := x)) dη) / ∫ exp U dη`. -/
theorem ae_eq_of_map_eval_pi_tilted_eq_withDensity {U : (∀ j, X j) → ℝ} (hU : Measurable U)
    {C : ℝ} (hUC : ∀ σ, U σ ≤ C) {Y : X j → ℝ} (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (h : ((Measure.pi η).tilted U).map (fun σ => σ j) =
      (η j).withDensity (fun x => ENNReal.ofReal (Y x))) :
    Y =ᵐ[η j] fun x => (∫ σ, exp (U (update σ j x)) ∂Measure.pi η) /
      ∫ σ, exp (U σ) ∂Measure.pi η := by
  have hm : Measurable fun x => (∫ σ, exp (U (update σ j x)) ∂Measure.pi η) /
      ∫ σ, exp (U σ) ∂Measure.pi η :=
    ((measurable_exp.comp (hU.comp measurable_update')).stronglyMeasurable.integral_prod_left'
      ).measurable.div_const _
  have h2 := map_eval_pi_tilted_eq_withDensity η j hU hUC
  rw [h2] at h
  have hae : (fun x => ENNReal.ofReal ((∫ σ, exp (U (update σ j x)) ∂Measure.pi η) /
      ∫ σ, exp (U σ) ∂Measure.pi η)) =ᵐ[η j] fun x => ENNReal.ofReal (Y x) := by
    have hfin : ∫⁻ x, ENNReal.ofReal ((∫ σ, exp (U (update σ j x)) ∂Measure.pi η) /
        ∫ σ, exp (U σ) ∂Measure.pi η) ∂η j ≠ ∞ := by
      have := isProbabilityMeasure_tilted_of_ae_le (μ := Measure.pi η) hU.aemeasurable
        (ae_of_all _ hUC)
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h2,
        Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ]
      simp
    exact (withDensity_eq_iff hm.ennreal_ofReal.aemeasurable hY.ennreal_ofReal.aemeasurable hfin).1
      h
  filter_upwards [hae] with x hx
  have hpos : 0 ≤ (∫ σ, exp (U (update σ j x)) ∂Measure.pi η) /
      ∫ σ, exp (U σ) ∂Measure.pi η :=
    div_nonneg (integral_nonneg fun _ => (exp_pos _).le)
      (integral_nonneg fun _ => (exp_pos _).le)
  have := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal (hY0 x)] at this
  exact this.symm

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace (Lp ℝ 1 (η j))]
  [BorelSpace (Lp ℝ 1 (η j))] [TopologicalSpace.SeparableSpace (Lp ℝ 1 (η j))]

/-- **The `L¹` class of the site density of a random Gibbs measure is measurable.** For a jointly
measurable random energy `U ω σ ≤ C`, the classes `[x ↦ (∫ exp (U ω (σ with σ j := x)) dη) /
∫ exp (U ω σ) dη]` in `L¹(η j)` form a measurable function of `ω`; each is a probability density. -/
theorem exists_measurable_siteDensityClass {U : Ω → (∀ j, X j) → ℝ}
    (hU : Measurable fun p : Ω × (∀ j, X j) => U p.1 p.2) {C : ℝ} (hUC : ∀ ω σ, U ω σ ≤ C) :
    ∃ Yc : Ω → Lp ℝ 1 (η j), Measurable Yc ∧
      (∀ ω, 0 ≤ᵐ[η j] Yc ω ∧ ∫ x, Yc ω x ∂η j = 1) ∧
      ∀ ω, Yc ω =ᵐ[η j] fun x => (∫ σ, exp (U ω (update σ j x)) ∂Measure.pi η) /
        ∫ σ, exp (U ω σ) ∂Measure.pi η := by
  set Y : Ω × X j → ℝ := fun q => (∫ σ, exp (U q.1 (update σ j q.2)) ∂Measure.pi η) /
    ∫ σ, exp (U q.1 σ) ∂Measure.pi η with hYdef
  have hnum : Measurable fun q : Ω × X j => ∫ σ, exp (U q.1 (update σ j q.2)) ∂Measure.pi η := by
    have : Measurable fun z : (Ω × X j) × (∀ j, X j) => exp (U z.1.1 (update z.2 j z.1.2)) :=
      measurable_exp.comp (hU.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_update'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hden : Measurable fun ω : Ω => ∫ σ, exp (U ω σ) ∂Measure.pi η :=
    (measurable_exp.comp hU).stronglyMeasurable.integral_prod_right'.measurable
  have hY : Measurable Y := hnum.div (hden.comp measurable_fst)
  have hZ : ∀ ω, 0 < ∫ σ, exp (U ω σ) ∂Measure.pi η := fun ω =>
    integral_exp_pos_of_ae_le (hU.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ (hUC ω))
  have hY0 : ∀ ω x, 0 ≤ Y (ω, x) := fun ω x =>
    div_nonneg (integral_nonneg fun _ => (exp_pos _).le) (hZ ω).le
  have hUm : ∀ ω, Measurable (U ω) := fun ω => hU.comp (measurable_const.prodMk measurable_id)
  have hlaw := fun ω => map_eval_pi_tilted_eq_withDensity η j (hUm ω) (hUC ω)
  have hint : ∀ ω, ∫⁻ x, ENNReal.ofReal (Y (ω, x)) ∂η j = 1 := fun ω => by
    have := isProbabilityMeasure_tilted_of_ae_le (μ := Measure.pi η) (hUm ω).aemeasurable
      (ae_of_all _ (hUC ω))
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hlaw ω,
      Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ]
    simp
  have hmem : ∀ ω, MemLp (fun x => Y (ω, x)) 1 (η j) := fun ω =>
    memLp_one_iff_integrable.2 ((lintegral_ofReal_ne_top_iff_integrable
      (hY.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ (hY0 ω))).1
      (by simp only [Function.comp_def]; rw [hint ω]; exact ENNReal.one_ne_top))
  refine ⟨fun ω => (hmem ω).toLp _, measurable_toLp_section one_ne_zero ENNReal.one_ne_top hY hmem,
    fun ω => ⟨?_, ?_⟩, fun ω => (hmem ω).coeFn_toLp⟩
  · filter_upwards [(hmem ω).coeFn_toLp] with x hx
    rw [Pi.zero_apply, hx]
    exact hY0 ω x
  · rw [integral_congr_ae (hmem ω).coeFn_toLp,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hY0 ω))
        (hY.comp measurable_prodMk_left).aestronglyMeasurable, hint ω]
    simp

end MeasureTheory
