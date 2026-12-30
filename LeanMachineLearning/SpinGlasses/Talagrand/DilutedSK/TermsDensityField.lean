/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageInjective
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageMeasurable
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
import LeanMachineLearning.ForMathlib.Probability.Independence.PiGroupCoordinates
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The field of a finite family of terms (continuous spins)

For continuous spins (a probability measure `η` on `α`), the field (6.137) of Talagrand's
Section 6.4 is the normalized average of `exp ∑_j θ (t j) (σ (j, ·), ε)` over the product of the
(clipped) cavity densities. `termsDensityField` is this field for an arbitrary finite type `F` of
terms, so that terms can be re-indexed and independent groups of terms can be handled without the
`ℕ`-indexing of `continuousSpinOperator`.

## Main results

* `SpinGlasses.termsDensityField`, `SpinGlasses.fieldAt_eq_termsDensityField`,
* `SpinGlasses.termsDensityField_comp_equiv` (re-indexing the terms),
* `SpinGlasses.termsDensityField_mem`: the field is a probability density,
* `SpinGlasses.measurable_termsDensityField` and its data versions,
* `SpinGlasses.map_fieldAt_clip_eq_map_pi_termsDensityField`: the law of `fieldAt` with clipped
  densities is the law of `termsDensityField` of `Fin r` i.i.d. terms.
-/

@[expose] public section

open MeasureTheory Function Finset Real
open scoped SpinGlasses

namespace SpinGlasses

variable {α T : Type*} [MeasurableSpace α] [MeasurableSpace T] {q : ℕ}
  {θ : T → (Fin (q + 1) → α) → ℝ} (η : Measure α) [IsProbabilityMeasure η] {F F' : Type*}
  [Fintype F] [Fintype F']

/-- **The field (6.137) for the terms in a finite type `F`, for continuous spins.** For clause
parameters `t j` and cavity densities `X (j, k)`, the normalized average of the weight
`ℰ(σ, ε) = exp ∑_{j : F} θ (t j) (σ (j, 0), …, σ (j, q - 1), ε)` over the product of the (clipped)
cavity densities. -/
noncomputable def termsDensityField (θ : T → (Fin (q + 1) → α) → ℝ) (t : F → T)
    (X : F × Fin q → Lp ℝ 1 η) : Lp ℝ 1 η :=
  normalizedProductAverage η
    (fun (σ : F × Fin q → α) ε => exp (∑ j : F, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)))
    (fun i => clipDensity η (X i))

omit [MeasurableSpace T] in
/-- For cavity densities in `𝒟`, the field of the terms `j < r` is `continuousSpinOperator`'s
field (6.137). -/
theorem fieldAt_eq_termsDensityField (r : ℕ) (t : ℕ → T) {X : ℕ × ℕ → Lp ℝ 1 η}
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    fieldAt[η, θ, q, r, t, X] =
      termsDensityField η θ (F := Fin r) (fun j => t j) fun i => X (i.1, i.2) := by
  have h : ∀ i : Fin r × Fin q, clipDensity η (X (i.1, i.2)) = X (Prod.map Fin.val Fin.val i) :=
    fun i => clipDensity_of_mem ⟨hX0 _, hX1 _⟩
  simp only [termsDensityField, h]

omit [IsProbabilityMeasure η] [MeasurableSpace T] in
/-- The weight `ℰ(σ, ε) = exp ∑_j θ (t j) (σ (j, ·), ε)` of the terms is jointly measurable. -/
theorem measurable_termsWeight (hθm : ∀ s, Measurable (θ s)) (t : F → T) :
    Measurable fun p : (F × Fin q → α) × α =>
      exp (∑ j : F, θ (t j) (Fin.snoc (fun k => p.1 (j, k)) p.2)) := by
  refine measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_)
  have hin : Measurable fun p : (F × Fin q → α) × α => ((fun k => p.1 (j, k)), p.2) :=
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (j, k)).comp measurable_fst).prodMk
      measurable_snd
  exact (hθm _).comp ((measurable_fin_snoc_pair (α := fun _ => α)).comp hin)

/-- **Re-indexing the terms.** The field does not depend on the enumeration of the terms. -/
theorem termsDensityField_comp_equiv (hθm : Measurable (Function.uncurry θ)) (e : F ≃ F')
    (t : F' → T) (X : F' × Fin q → Lp ℝ 1 η) :
    termsDensityField η θ t X =
      termsDensityField η θ (fun j => t (e j)) fun i => X (e i.1, i.2) := by
  have hβ : Injective fun i : F × Fin q => (e i.1, i.2) := fun i i' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) h.2
  have hW := measurable_termsWeight (θ := θ)
    (fun s => hθm.comp measurable_prodMk_left) fun j => t (e j)
  have hfun : (fun (σ : F' × Fin q → α) ε => exp (∑ j : F', θ (t j)
      (Fin.snoc (fun k => σ (j, k)) ε))) = fun σ ε => exp (∑ j : F, θ (t (e j))
        (Fin.snoc (fun k => (σ ∘ fun i : F × Fin q => (e i.1, i.2)) (j, k)) ε)) := by
    funext σ ε
    congr 1
    exact (Equiv.sum_comp e fun j => θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)).symm
  have hcl0 : ∀ i, 0 ≤ᵐ[η] clipDensity η (X i) := fun i => (clipDensity_mem η (X i)).1
  have hcl1 : ∀ i, ∫ x, clipDensity η (X i) x ∂η = 1 := fun i => (clipDensity_mem η (X i)).2
  simp only [termsDensityField]
  rw [hfun]
  exact normalizedProductAverage_comp_injective hβ
    (fun (σ : F × Fin q → α) ε => exp (∑ j : F, θ (t (e j)) (Fin.snoc (fun k => σ (j, k)) ε)))
    (fun i => clipDensity η (X i)) hcl0 hcl1 hW

omit [MeasurableSpace T] in
/-- Clipping the cavity densities does not change the field. -/
theorem termsDensityField_clip (t : F → T) (X : F × Fin q → Lp ℝ 1 η) :
    termsDensityField η θ t (fun i => clipDensity η (X i)) = termsDensityField η θ t X := by
  have h : ∀ i, clipDensity η (clipDensity η (X i)) = clipDensity η (X i) := fun i =>
    clipDensity_of_mem (clipDensity_mem η (X i))
  simp only [termsDensityField, h]

omit [MeasurableSpace T] in
/-- The field of the terms is a probability density. -/
theorem termsDensityField_mem (hθm : ∀ s, Measurable (θ s)) {Sθ : T → ℝ}
    (hθ : ∀ t x, θ t x ≤ Sθ t) (t : F → T) (X : F × Fin q → Lp ℝ 1 η) :
    0 ≤ᵐ[η] termsDensityField η θ t X ∧ ∫ x, termsDensityField η θ t X x ∂η = 1 := by
  have hW := measurable_termsWeight hθm t
  have hWM (σ : F × Fin q → α) (ε : α) : exp (∑ j : F, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)) ≤
      exp (∑ j : F, Sθ (t j)) := exp_le_exp.2 (Finset.sum_le_sum fun _ _ => hθ _ _)
  exact ⟨normalizedProductAverage_nonneg hW (fun _ _ => exp_pos _) hWM
      (fun _ => (clipDensity_mem η _).1) fun _ => (clipDensity_mem η _).2,
    integral_normalizedProductAverage hW (fun _ _ => exp_pos _) hWM
      (fun _ => (clipDensity_mem η _).1) fun _ => (clipDensity_mem η _).2⟩

section Measurability

variable [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)] {Sθ : T → ℝ}

/-- **The field is measurable in the marks and the cavity densities.** -/
theorem measurable_termsDensityField (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) {Ω : Type*} [MeasurableSpace Ω] {t : Ω → F → T}
    (ht : Measurable t) {X : Ω → F × Fin q → Lp ℝ 1 η} (hX : Measurable X) :
    Measurable fun z => termsDensityField η θ (t z) (X z) := by
  have hW : Measurable fun p : Ω × (F × Fin q → α) × α =>
      exp (∑ j : F, θ (t p.1 j) (Fin.snoc (fun k => p.2.1 (j, k)) p.2.2)) := by
    refine measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_)
    have h := (measurable_fin_snoc_pair (α := fun _ => α)).comp
      (f := fun p : Ω × (F × Fin q → α) × α => ((fun k => p.2.1 (j, k)), p.2.2)) (by fun_prop)
    have ht' : Measurable fun p : Ω × (F × Fin q → α) × α => t p.1 j := by fun_prop
    have h2 := hθm.comp (ht'.prodMk h)
    exact h2
  have h := (measurable_normalizedProductAverage_clipDensity (η := η) (Θ := Ω)
    (W := fun z σ ε => exp (∑ j : F, θ (t z j) (Fin.snoc (fun k => σ (j, k)) ε)))
    (M := fun z => exp (∑ j : F, Sθ (t z j))) hW (fun _ _ _ => exp_pos _) fun _ _ _ =>
      exp_le_exp.2 (Finset.sum_le_sum fun _ _ => hθ _ _)).comp (measurable_id.prodMk hX)
  exact h

/-- The field is a measurable function of the data `d j = (t j, (X (j, k))_k)` of the terms. -/
theorem measurable_termsDensityField_data (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) :
    Measurable fun d : F → T × (Fin q → Lp ℝ 1 η) =>
      termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2 :=
  measurable_termsDensityField η hθm hθ (Ω := F → T × (Fin q → Lp ℝ 1 η))
    (t := fun d j => (d j).1) (measurable_pi_iff.2 fun j => measurable_fst.comp
      (measurable_pi_apply j)) (X := fun d i => (d i.1).2 i.2)
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i.2).comp (measurable_snd.comp
      (measurable_pi_apply i.1)))

/-- **The law of the field of i.i.d. terms does not depend on the enumeration of the terms.** -/
theorem map_pi_termsDensityField_equiv (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (e : F ≃ F')
    (κ : Measure (T × (Fin q → Lp ℝ 1 η))) [IsProbabilityMeasure κ] :
    (Measure.pi fun _ : F => κ).map (fun d : F → T × (Fin q → Lp ℝ 1 η) =>
        termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) =
      (Measure.pi fun _ : F' => κ).map (fun d : F' → T × (Fin q → Lp ℝ 1 η) =>
        termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  have hcomp : (fun d : F' → T × (Fin q → Lp ℝ 1 η) =>
        termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) =
      (fun d : F → T × (Fin q → Lp ℝ 1 η) =>
        termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) ∘ fun d j => d (e j) := by
    funext d
    exact termsDensityField_comp_equiv η hθm e (fun j => (d j).1) fun i => (d i.1).2 i.2
  rw [hcomp, ← Measure.map_map (measurable_termsDensityField_data η hθm hθ) (by fun_prop),
    Measure.pi_map_comp_of_injective (fun _ : F' => κ) e.injective]

/-- The fields of the groups `{j // lab j = ℓ}` of the terms are measurable functions of the data
of the terms. -/
theorem measurable_termsDensityField_group_data (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) {L : Type*} [DecidableEq L] (lab : F → L) :
    Measurable fun (d : F → T × (Fin q → Lp ℝ 1 η)) (ℓ : L) =>
      termsDensityField η θ (F := {j : F // lab j = ℓ}) (fun j => (d j.val).1)
        fun i => (d i.1.val).2 i.2 := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have h1 : Measurable fun (d : F → T × (Fin q → Lp ℝ 1 η))
      (j : {j : F // lab j = ℓ}) => d j.val :=
        measurable_pi_iff.2 fun j => measurable_pi_apply j.val
  have h2 := (measurable_termsDensityField_data η (F := {j : F // lab j = ℓ}) hθm hθ).comp h1
  exact h2

/-- **The fields of the groups of i.i.d. terms are independent, and each has the law of the field
of `Fin r` terms,** `r` the size of the group: the terms `j` are grouped by `lab j = ℓ`. -/
theorem map_pi_termsDensityField_group (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) {L : Type*} [Fintype L] [DecidableEq L] (lab : F → L)
    (κ : Measure (T × (Fin q → Lp ℝ 1 η))) [IsProbabilityMeasure κ] :
    (Measure.pi fun _ : F => κ).map (fun (d : F → T × (Fin q → Lp ℝ 1 η))
        (ℓ : L) => termsDensityField η θ (F := {j : F // lab j = ℓ}) (fun j => (d j.val).1)
          fun i => (d i.1.val).2 i.2) =
      Measure.pi fun ℓ : L =>
        (Measure.pi fun _ : Fin (Fintype.card {j : F // lab j = ℓ}) => κ).map
          (fun d : Fin (Fintype.card {j : F // lab j = ℓ}) → T × (Fin q → Lp ℝ 1 η) =>
            termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  rw [Measure.map_pi_group_map lab (fun _ => κ)
    (fun ℓ (d : {j : F // lab j = ℓ} → T × (Fin q → Lp ℝ 1 η)) =>
      termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2)
    fun ℓ => measurable_termsDensityField_data η hθm hθ]
  refine congrArg Measure.pi (funext fun ℓ => ?_)
  exact map_pi_termsDensityField_equiv η hθm hθ (Fintype.equivFin {j : F // lab j = ℓ}) κ

end Measurability

section Prefix

variable [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)] {Sθ : T → ℝ}

/-- **The law of the field of `r` clauses under the i.i.d. arrays.** -/
theorem map_fieldAt_clip_eq_map_pi_termsDensityField (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ] (r : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun p => fieldAt[η, θ, q, r, p.1, fun i => clipDensity η (p.2 i)]) =
      (Measure.pi fun _ : Fin r => ν.prod (Measure.pi fun _ : Fin q => μ)).map
        (fun d : Fin r → T × (Fin q → Lp ℝ 1 η) =>
          termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  have hΦ := Measure.measurePreserving_infinitePi_prod_infinitePi_prefix ν μ r q
  have hΦ₂ : Measurable fun (p : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 η)) (j : Fin r) =>
      (p.1 j, fun k => p.2 (j, k)) := by fun_prop
  have h := (Measure.measurePreserving_pi_prod_infinitePi_curry
    (I := Fin r) (K := Fin q) ν μ).map_eq
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at h
  rw [← h, ← hΦ.map_eq, Measure.map_map hΦ₂ hΦ.measurable,
    Measure.map_map (measurable_termsDensityField_data η hθm hθ) (hΦ₂.comp hΦ.measurable)]
  rfl

end Prefix

end SpinGlasses
