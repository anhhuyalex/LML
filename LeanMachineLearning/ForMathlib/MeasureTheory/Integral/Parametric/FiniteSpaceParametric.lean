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
* `MeasureTheory.exists_isProbabilityMeasure_integral_integral_comp_eq`: an average of integrals
  over a finite space is one integral.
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

/-- **An average of integrals over a finite space is one integral.** Let `κ ω` be probability
measures that depend on a random parameter `ω`, and `f` a map to a finite space `S`. The average
over `ω` of the integrals of `F ∘ f` is the integral of `F` for one probability measure on `S`, the
law of `f`. -/
theorem exists_isProbabilityMeasure_integral_integral_comp_eq {α : Type*} [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : Ω → Measure α)
    [∀ ω, IsProbabilityMeasure (κ ω)] {f : α → S} (hf : Measurable f)
    (hi : ∀ F : S → ℝ, Integrable (fun ω => ∫ a, F (f a) ∂κ ω) P) :
    ∃ ν : Measure S, IsProbabilityMeasure ν ∧
      ∀ F : S → ℝ, ∫ ω, ∫ a, F (f a) ∂κ ω ∂P = ∫ s, F s ∂ν := by
  classical
  have := Fintype.ofFinite S
  have hsum (F : S → ℝ) (a : α) : F (f a) = ∑ s, F s * if f a = s then 1 else 0 := by simp
  have hind (s : S) (ω : Ω) : Integrable (fun a => if f a = s then (1 : ℝ) else 0) (κ ω) :=
    .of_bound ((measurable_of_finite fun t : S => if t = s then (1 : ℝ) else 0).comp
      hf).aestronglyMeasurable 1 (ae_of_all _ fun a => by split_ifs <;> simp)
  have key (F : S → ℝ) : ∫ ω, ∫ a, F (f a) ∂κ ω ∂P =
      ∫ s, F s ∂∑ s, ENNReal.ofReal (∫ ω, ∫ a, if f a = s then (1 : ℝ) else 0 ∂κ ω ∂P) •
        Measure.dirac s := by
    rw [integral_finsetSum_measure fun _ _ => Integrable.of_finite.smul_measure
      ENNReal.ofReal_ne_top]
    simp only [integral_smul_measure, integral_dirac]
    simp only [hsum F, integral_finsetSum _ fun s _ => (hind s _).const_mul (F s),
      integral_const_mul]
    rw [integral_finsetSum _ fun s _ => (hi fun t => if t = s then 1 else 0).const_mul (F s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ => integral_nonneg fun _ =>
      by split_ifs <;> simp), smul_eq_mul, mul_comm]
  refine ⟨_, ?_, key⟩
  have h := key fun _ => 1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h.symm⟩

/-- **The product of the marginals has measurable point masses.** If `ω ↦ G ω s` is measurable for
every set `s`, then so is `ω ↦ (⊗_k (G ω).map (eval k)) {ρ}`, which is `∏_k G ω {σ | σ k = ρ k}`. -/
theorem measurable_pi_marginals_singleton {ι X : Type*} [Fintype ι] [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] (G : Ω → Measure (ι → X)) [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : ∀ s : Set (ι → X), MeasurableSet s → Measurable fun ω => G ω s) (ρ : ι → X) :
    Measurable fun ω => (Measure.pi fun k : ι => (G ω).map (fun σ : ι → X => σ k)) {ρ} := by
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
  have e : (fun z : X × T => F z.1 z.2) = fun z => ∑ x, ((Prod.fst ⁻¹' {x} : Set (X × T)).indicator
      fun z => F x z.2) z := by
    funext z
    rw [Finset.sum_eq_single z.1] <;> simp +contextual [Set.indicator, eq_comm]
  rw [e]
  exact memLp_finsetSum _ fun x _ => ((h x).comp_snd G).indicator
    (measurable_fst (measurableSet_singleton x)).nullMeasurableSet

end MeasureTheory
