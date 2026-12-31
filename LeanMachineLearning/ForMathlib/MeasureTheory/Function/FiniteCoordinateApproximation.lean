/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Cylinder.Approximation
import TauCeti.Probability.ProductMeasure

/-!
# Approximation by functions of finitely many coordinates

On a product space, with any index type, functions of finitely many coordinates are dense in `Lᵖ`
for `p < ∞`, for every finite measure. For a product of probability measures the approximation can
be made explicit: integrate out the coordinates outside a finite set `F`. These averages converge in
`L¹` along the finite sets `F`. For a countable index type this is Lévy's upward theorem; the proof
below uses no martingale, and the index type may be uncountable.

## Main results

* `MeasureTheory.MemLp.exists_dependsOn_eLpNorm_sub_le`: density in `Lᵖ`.
* `MeasureTheory.Integrable.tendsto_integral_norm_integral_piecewise_sub`: convergence of the
  averages over the coordinates outside `F`.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

public section

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {E : Type*}
  [NormedAddCommGroup E]

/-- **Functions of finitely many coordinates are dense in `Lᵖ`**, for `p < ∞` and any finite measure
on a product space. The index type is arbitrary. -/
theorem MemLp.exists_dependsOn_eLpNorm_sub_le {ρ : Measure (∀ i, α i)} [IsFiniteMeasure ρ]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : (∀ i, α i) → E} (hf : MemLp f p ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : (∀ i, α i) → E, eLpNorm (f - g) p ρ ≤ ε ∧ MemLp g p ρ ∧
      ∃ F : Finset ι, DependsOn g F := by
  classical
  refine hf.induction_dense hp (fun g ↦ MemLp g p ρ ∧ ∃ F : Finset ι, DependsOn g F)
    (fun c s hs _ ε hε ↦ ?_) (fun f g ↦ ?_) hε
  · obtain ⟨η, hη, h⟩ := exists_eLpNorm_indicator_le (μ := ρ) hp c hε
    obtain ⟨F, A, hA, hs'⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt (ρ := ρ)
      hs.nullMeasurableSet (ENNReal.coe_pos.2 hη)
    refine ⟨(cylinder F A).indicator fun _ ↦ c, ?_, ?_, F, fun x y hxy ↦ ?_⟩
    · have hF := (hA.cylinder F).nullMeasurableSet (μ := ρ)
      rw [eLpNorm_indicator_sub_indicator _ hF hs.nullMeasurableSet]
      exact h _ hs'.le (hF.symmDiff hs.nullMeasurableSet)
    · exact memLp_indicator_const p (hA.cylinder F).nullMeasurableSet c (.inr (measure_ne_top _ _))
    · have : F.restrict x = F.restrict y := funext fun i ↦ hxy i i.property
      simp only [Set.indicator_apply, mem_cylinder, this]
  · rintro ⟨hf, F, hF⟩ ⟨hg, G, hG⟩
    refine ⟨hf.add hg, F ∪ G, fun x y hxy ↦ ?_⟩
    exact congrArg₂ (· + ·) (hF fun i hi ↦ hxy i (by simp_all)) (hG fun i hi ↦ hxy i (by simp_all))

/-- **Averaging out all but finitely many coordinates.** Under a product `μ` of probability
measures, the average of an integrable function `f` over the coordinates outside a finite set `F`
converges to `f` in `L¹(μ)` along the finite sets `F`. The index type is arbitrary. -/
theorem Integrable.tendsto_integral_norm_integral_piecewise_sub [DecidableEq ι] [NormedSpace ℝ E]
    [CompleteSpace E] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.infinitePi P)) :
    Tendsto (fun F : Finset ι ↦ ∫ x, ‖(∫ y, f (F.piecewise x y) ∂Measure.infinitePi P) - f x‖
      ∂Measure.infinitePi P) atTop (𝓝 0) := by
  set μ := Measure.infinitePi P
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨g, hfg, hg, G, hG⟩ := (memLp_one_iff_integrable.2 hf).exists_dependsOn_eLpNorm_sub_le
    ENNReal.one_ne_top (ε := ENNReal.ofReal (ε / 3)) (by positivity)
  replace hg := memLp_one_iff_integrable.1 hg
  have hd := hf.sub hg
  have hfg' : ∫ x, ‖(f - g) x‖ ∂μ ≤ ε / 3 := by
    rw [integral_norm_eq_lintegral_eNorm hd.1, ← eLpNorm_one_eq_lintegral_eNorm hd.1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfg
  refine ⟨G, fun F hF ↦ ?_⟩
  have hmp : MeasurePreserving (fun z : (∀ i, α i) × (∀ i, α i) ↦ F.piecewise z.1 z.2)
    (μ.prod μ) μ := TauCeti.measurePreserving_finset_piecewise_infinitePi P F
  have hdp : Integrable (fun z : (∀ i, α i) × (∀ i, α i) ↦ ‖(f - g) (F.piecewise z.1 z.2)‖)
      (μ.prod μ) := (hmp.integrable_comp_of_integrable hd).norm
  -- `g` depends only on the coordinates in `F`, hence the averages of `g` equal `g`.
  have hle : ∀ᵐ x ∂μ, ‖(∫ y, f (F.piecewise x y) ∂μ) - f x‖ ≤
      (∫ y, ‖(f - g) (F.piecewise x y)‖ ∂μ) + ‖(f - g) x‖ := by
    filter_upwards [(hmp.integrable_comp_of_integrable hd).prod_right_ae] with x hx
    have hgx (y : ∀ i, α i) : g (F.piecewise x y) = g x :=
      hG fun i hi ↦ F.piecewise_eq_of_mem x y (hF hi)
    have hx' : Integrable (fun y ↦ (f - g) (F.piecewise x y)) μ := hx
    have h : ∫ y, f (F.piecewise x y) ∂μ = (∫ y, (f - g) (F.piecewise x y) ∂μ) + g x := by
      have hfun (y : ∀ i, α i) : f (F.piecewise x y) = (f - g) (F.piecewise x y) + g x := by
        rw [Pi.sub_apply, hgx, sub_add_cancel]
      simp_rw [hfun]
      rw [integral_add hx' (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h, show ((∫ y, (f - g) (F.piecewise x y) ∂μ) + g x) - f x =
      (∫ y, (f - g) (F.piecewise x y) ∂μ) - (f - g) x by simp only [Pi.sub_apply]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_integral_le_integral_norm _) _)
  have hmean : ∫ x, ∫ y, ‖(f - g) (F.piecewise x y)‖ ∂μ ∂μ = ∫ x, ‖(f - g) x‖ ∂μ := by
    have hdm : AEStronglyMeasurable (fun x ↦ ‖(f - g) x‖) ((μ.prod μ).map
        fun z ↦ F.piecewise z.1 z.2) := hmp.map_eq.symm ▸ hd.1.norm
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.aemeasurable hdm]
    exact (integral_prod _ hdp).symm
  have h0 : 0 ≤ ∫ x, ‖(∫ y, f (F.piecewise x y) ∂μ) - f x‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.dist_0_eq_abs, abs_of_nonneg h0]
  calc _ ≤ ∫ x, ((∫ y, ‖(f - g) (F.piecewise x y)‖ ∂μ) + ‖(f - g) x‖) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hdp.integral_prod_left.add hd.norm) hle
    _ ≤ ε / 3 + ε / 3 := by
        rw [integral_add hdp.integral_prod_left hd.norm, hmean]
        exact add_le_add hfg' hfg'
    _ < ε := by linarith

end MeasureTheory
