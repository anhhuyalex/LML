/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Parametric integrals over a finite space

An integral over a finite space `S` against a measure `μ ω` that depends on a parameter `ω` is the
finite sum `∑_s μ ω {s} · Φ ω s`; it is measurable in `ω` as soon as the masses of the points and
the values are.

* `MeasureTheory.measurable_integral_finite`: the general statement.
* `MeasureTheory.measurable_pi_marginals_singleton`,
  `MeasureTheory.measurable_integral_pi_marginals`: for the product of the marginals of measures
  `G ω` on a finite product space `ι → X`.
* `MeasureTheory.memLp_prod_of_forall_section`: on a product with a finite first factor, a function
  is in `Lᵖ` if all its sections are.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [Finite S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

/-- **Measurability of a parametric integral over a finite space.** -/
theorem measurable_integral_finite (μ : Ω → Measure S) [∀ ω, IsFiniteMeasure (μ ω)]
    (hμ : ∀ s : S, Measurable fun ω => μ ω {s}) (Φ : Ω → S → ℝ)
    (hΦ : ∀ s, Measurable fun ω => Φ ω s) : Measurable fun ω => ∫ s, Φ ω s ∂μ ω := by
  have := Fintype.ofFinite S
  have hfin : ∀ ω, ∫ s, Φ ω s ∂μ ω = ∑ s : S, (μ ω {s}).toReal * Φ ω s := fun ω => by
    rw [integral_fintype]
    · simp [Measure.real]
    · exact Integrable.of_finite
  simp only [hfin]
  exact Finset.measurable_sum _ fun s _ => (ENNReal.measurable_toReal.comp (hμ s)).mul (hΦ s)

/-- **The product of the marginals has measurable point masses.** If `ω ↦ G ω s` is measurable for
every set `s`, then so is `ω ↦ (⊗_k (G ω).map (eval k)) {ρ}`, which is `∏_k G ω {σ | σ k = ρ k}`. -/
theorem measurable_pi_marginals_singleton {ι X : Type*} [Fintype ι] [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] (G : Ω → Measure (ι → X)) [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : ∀ s : Set (ι → X), MeasurableSet s → Measurable fun ω => G ω s) (ρ : ι → X) :
    Measurable fun ω => (Measure.pi fun k : ι => (G ω).map (fun σ : ι → X => σ k)) {ρ} := by
  classical
  have : ∀ ω k, IsProbabilityMeasure ((G ω).map (fun σ : ι → X => σ k)) := fun ω k =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
  have hsing : ∀ ω, (Measure.pi fun k : ι => (G ω).map (fun σ : ι → X => σ k)) {ρ} =
      ∏ k, G ω {σ | σ k = ρ k} := fun ω => by
    rw [Measure.pi_singleton]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _)]
    rfl
  simp only [hsing]
  exact Finset.measurable_prod _ fun k _ =>
    hG _ (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)

/-- **Averages against the product of the marginals, finite spins.** Let `G ω` be probability
measures on `ι → X` (`ι`, `X` finite) such that `ω ↦ G ω s` is measurable for every set `s`, and
`Φ ω ρ` measurable in `ω` for each configuration `ρ`. Then
`ω ↦ ∫ Φ ω ρ d(⊗_k (G ω).map (eval k))` is measurable. -/
theorem measurable_integral_pi_marginals {ι X : Type*} [Fintype ι] [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] (G : Ω → Measure (ι → X)) [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : ∀ s : Set (ι → X), MeasurableSet s → Measurable fun ω => G ω s)
    (Φ : Ω → (ι → X) → ℝ) (hΦ : ∀ ρ, Measurable fun ω => Φ ω ρ) :
    Measurable fun ω => ∫ ρ, Φ ω ρ ∂Measure.pi fun k : ι => (G ω).map (fun σ : ι → X => σ k) := by
  have : ∀ ω k, IsProbabilityMeasure ((G ω).map (fun σ : ι → X => σ k)) := fun ω k =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
  exact measurable_integral_finite _ (measurable_pi_marginals_singleton G hG) Φ hΦ

/-- **On a product with a finite first factor, a function is in `Lᵖ` if all its sections are.** The
sections need no joint bound, and the values may lie in any normed group. -/
theorem memLp_prod_of_forall_section {X T E : Type*} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] [MeasurableSpace T] [NormedAddCommGroup E] {G : Measure X}
    [IsFiniteMeasure G] {γ : Measure T} [SFinite γ] {p : ENNReal} {F : X → T → E}
    (h : ∀ x, MemLp (F x) p γ) : MemLp (fun z : X × T => F z.1 z.2) p (G.prod γ) := by
  have := Fintype.ofFinite X
  classical
  have e : (fun z : X × T => F z.1 z.2) = fun z => ∑ x, ((Prod.fst ⁻¹' {x} : Set (X × T)).indicator
      fun z => F x z.2) z := by
    funext z
    rw [Finset.sum_eq_single z.1] <;> simp +contextual [Set.indicator, eq_comm]
  rw [e]
  exact memLp_finsetSum _ fun x _ => ((h x).comp_snd G).indicator
    (measurable_fst (measurableSet_singleton x)).nullMeasurableSet

end MeasureTheory
