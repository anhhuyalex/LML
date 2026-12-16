/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageMeasurable
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiGroupCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry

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

omit [IsProbabilityMeasure η] in
/-- The weight `ℰ(σ, ε) = exp ∑_j θ (t j) (σ (j, ·), ε)` of the terms is jointly measurable. -/
theorem measurable_termsWeight (hθm : Measurable (Function.uncurry θ)) (t : F → T) :
    Measurable fun p : (F × Fin q → α) × α =>
      exp (∑ j : F, θ (t j) (Fin.snoc (fun k => p.1 (j, k)) p.2)) := by
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  refine measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_)
  have hin : Measurable fun p : (F × Fin q → α) × α => ((fun k => p.1 (j, k)), p.2) :=
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (j, k)).comp measurable_fst).prodMk
      measurable_snd
  exact (hθm' _).comp (measurable_snoc_pair.comp hin)

/-- **Re-indexing the terms.** The field does not depend on the enumeration of the terms. -/
theorem termsDensityField_comp_equiv (hθm : Measurable (Function.uncurry θ)) (e : F ≃ F')
    (t : F' → T) (X : F' × Fin q → Lp ℝ 1 η) :
    termsDensityField η θ t X =
      termsDensityField η θ (fun j => t (e j)) fun i => X (e i.1, i.2) := by
  have hβ : Injective fun i : F × Fin q => (e i.1, i.2) := fun i i' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) h.2
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  have hW := measurable_termsWeight hθm fun j => t (e j)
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

section Measurability

variable [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] {Sθ : T → ℝ}

/-- **The field is measurable in the marks and the cavity densities.** -/
theorem measurable_termsDensityField (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {Ω : Type*} [MeasurableSpace Ω] {t : Ω → F → T}
    (ht : Measurable t) {X : Ω → F × Fin q → Lp ℝ 1 η} (hX : Measurable X) :
    Measurable fun z => termsDensityField η θ (t z) (X z) := by
  obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  obtain ⟨W, hW⟩ : ∃ W : Ω → (F × Fin q → α) → α → ℝ, ∀ z σ ε,
      W z σ ε = exp (∑ j : F, θ (t z j) (Fin.snoc (fun k => σ (j, k)) ε)) :=
    ⟨fun z σ ε => _, fun _ _ _ => rfl⟩
  have hWm : Measurable fun p : Ω × (F × Fin q → α) × α => W p.1 p.2.1 p.2.2 := by
    have : (fun p : Ω × (F × Fin q → α) × α => W p.1 p.2.1 p.2.2) = fun p =>
        exp (∑ j : F, θ (t p.1 j) (Fin.snoc (fun k => p.2.1 (j, k)) p.2.2)) :=
      funext fun p => hW _ _ _
    rw [this]
    refine measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_)
    have hin1 : Measurable fun p : Ω × (F × Fin q → α) × α =>
        ((fun k => p.2.1 (j, k)), p.2.2) :=
      (measurable_pi_iff.2 fun k => (measurable_pi_apply (j, k)).comp
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
    have hin2 : Measurable fun p : Ω × (F × Fin q → α) × α =>
        (Fin.snoc (fun k => p.2.1 (j, k)) p.2.2 : Fin (q + 1) → α) :=
      measurable_snoc_pair.comp hin1
    have hin3 : Measurable fun p : Ω × (F × Fin q → α) × α => t p.1 j :=
      ((measurable_pi_apply j).comp ht).comp measurable_fst
    exact hθm.comp (hin3.prodMk hin2)
  have hb : ∀ z σ ε, exp (-∑ j : F, Sθ (t z j)) ≤ W z σ ε ∧ W z σ ε ≤ exp (∑ j : F, Sθ (t z j)) :=
    fun z σ ε => by
    rw [hW]
    have h : |∑ j : F, θ (t z j) (Fin.snoc (fun k => σ (j, k)) ε)| ≤ ∑ j : F, Sθ (t z j) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hθ _ _)
    exact ⟨exp_le_exp.2 (neg_le_of_abs_le h), exp_le_exp.2 (le_of_abs_le h)⟩
  have key := measurable_normalizedProductAverage_clipDensity (η := η) (Θ := Ω) (W := W)
    (m := fun z => exp (-∑ j : F, Sθ (t z j))) (M := fun z => exp (∑ j : F, Sθ (t z j)))
    hWm (fun z => exp_pos _) hb
  have hpair : Measurable fun z : Ω => (z, X z) := measurable_id.prodMk hX
  have hcomp0 := key.comp hpair
  have hcomp : Measurable fun z : Ω =>
      normalizedProductAverage η (W z) (fun i => clipDensity η (X z i)) := hcomp0
  have hfun : (fun z => termsDensityField η θ (t z) (X z)) = fun z =>
      normalizedProductAverage η (W z) (fun i => clipDensity η (X z i)) := by
    funext z
    have : W z = fun σ ε => exp (∑ j : F, θ (t z j) (Fin.snoc (fun k => σ (j, k)) ε)) :=
      funext fun σ => funext fun ε => hW z σ ε
    simp only [termsDensityField, this]
  rw [hfun]
  exact hcomp

/-- The field is a measurable function of the data `d j = (t j, (X (j, k))_k)` of the terms. -/
theorem measurable_termsDensityField_data (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) :
    Measurable fun d : F → T × (Fin q → Lp ℝ 1 η) =>
      termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2 :=
  measurable_termsDensityField η hθm hθ (Ω := F → T × (Fin q → Lp ℝ 1 η))
    (t := fun d j => (d j).1) (measurable_pi_iff.2 fun j => measurable_fst.comp
      (measurable_pi_apply j)) (X := fun d i => (d i.1).2 i.2)
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i.2).comp (measurable_snd.comp
      (measurable_pi_apply i.1)))

/-- **The law of the field of i.i.d. terms does not depend on the enumeration of the terms.** -/
theorem map_pi_termsDensityField_equiv (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (e : F ≃ F')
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
    Measure.map_pi_comp_injective (fun _ : F' => κ) e.injective]

/-- The fields of the groups `{j // lab j = ℓ}` of the terms are measurable functions of the data
of the terms. -/
theorem measurable_termsDensityField_group_data (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {L : Type*} [DecidableEq L] (lab : F → L) :
    Measurable fun (d : F → T × (Fin q → Lp ℝ 1 η)) (ℓ : L) =>
      termsDensityField η θ (F := {j : F // lab j = ℓ}) (fun j => (d j.1).1)
        fun i => (d i.1.1).2 i.2 := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have h1 : Measurable fun (d : F → T × (Fin q → Lp ℝ 1 η))
      (j : {j : F // lab j = ℓ}) => d j.1 := measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  have h2 := (measurable_termsDensityField_data η (F := {j : F // lab j = ℓ}) hθm hθ).comp h1
  exact h2

/-- **The fields of the groups of i.i.d. terms are independent, and each has the law of the field
of `Fin r` terms,** `r` the size of the group: the terms `j` are grouped by `lab j = ℓ`. -/
theorem map_pi_termsDensityField_group (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {L : Type*} [Fintype L] [DecidableEq L] (lab : F → L)
    (κ : Measure (T × (Fin q → Lp ℝ 1 η))) [IsProbabilityMeasure κ] :
    (Measure.pi fun _ : F => κ).map (fun (d : F → T × (Fin q → Lp ℝ 1 η))
        (ℓ : L) => termsDensityField η θ (F := {j : F // lab j = ℓ}) (fun j => (d j.1).1)
          fun i => (d i.1.1).2 i.2) =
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
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] {Sθ : T → ℝ}

/-- **The law of the field of `r` clauses under the i.i.d. arrays.** -/
theorem map_fieldAt_clip_eq_map_pi_termsDensityField (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ] (r : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun p => fieldAt[η, θ, q, r, p.1, fun i => clipDensity η (p.2 i)]) =
      (Measure.pi fun _ : Fin r => ν.prod (Measure.pi fun _ : Fin q => μ)).map
        (fun d : Fin r → T × (Fin q → Lp ℝ 1 η) =>
          termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  set Φ₁ : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) → (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 η) :=
    fun p => (fun j => p.1 j, fun i => p.2 (i.1, i.2)) with hΦ₁
  set Φ₂ : (Fin r → T) × (Fin r × Fin q → Lp ℝ 1 η) → Fin r → T × (Fin q → Lp ℝ 1 η) :=
    fun p j => (p.1 j, fun k => p.2 (j, k)) with hΦ₂
  have hΦ₁m : Measurable Φ₁ := by fun_prop
  have hΦ₂m : Measurable Φ₂ := by fun_prop
  have h1 : ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map Φ₁ =
      (Measure.pi fun _ : Fin r => ν).prod (Measure.infinitePi fun _ : Fin r × Fin q => μ) := by
    have e1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => ν)
      (f := fun j : Fin r => (j : ℕ))
      Fin.val_injective
    have e2 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => μ)
      (f := fun i : Fin r × Fin q => ((i.1 : ℕ), (i.2 : ℕ)))
      (fun i i' h => by
        simp only [Prod.mk.injEq, Fin.val_inj] at h
        exact Prod.ext h.1 h.2)
    rw [← Measure.infinitePi_eq_pi (fun _ : Fin r => ν), ← e1, ← e2,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have h2 := Measure.map_pi_prod_infinitePi_curry_general (I := Fin r) (K := Fin q) ν μ
  have hfun : (fun p : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      fieldAt[η, θ, q, r, p.1, fun i => clipDensity η (p.2 i)]) =
      (fun d : Fin r → T × (Fin q → Lp ℝ 1 η) =>
        termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) ∘ Φ₂ ∘ Φ₁ := rfl
  rw [hfun, ← Measure.map_map (measurable_termsDensityField_data η hθm hθ) (hΦ₂m.comp hΦ₁m),
    ← Measure.map_map hΦ₂m hΦ₁m, h1, h2, Measure.infinitePi_eq_pi (fun _ : Fin q => μ)]

end Prefix

end SpinGlasses
