/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityFieldLaw
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry

/-!
# The field (6.51) for a fixed number of clauses, as a finite i.i.d. field

For a fixed number `r` of clauses, the law of `dilutedCavityField θ r t X` under the i.i.d. arrays
`t ~ ν^ℕ`, `X ~ μ^{ℕ × ℕ}` is the law of `termsCavityField` of `r` terms with i.i.d. data
`(θ (t j), (X (j, k))_k) ~ (ν.map θ) ⊗ μ^{⊗ q}`: only the first `r` marks and the first `r` rows of
cavity means matter, and the finite i.i.d. family of the rows is the marginal of the array.

## Main declarations

* `SpinGlasses.map_dilutedCavityField_eq_map_pi_termsCavityField`.
* `SpinGlasses.pi_dilutedFieldOperator_eq_map`: `T_γ μ ⊗ ⋯ ⊗ T_γ μ` as the image of independent
  counts and arrays.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace SpinGlasses

variable {q : ℕ} {T : Type*} [MeasurableSpace T]

/-- **The law of the field of `r` clauses under the i.i.d. arrays.** -/
theorem map_dilutedCavityField_eq_map_pi_termsCavityField
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθ : Measurable θ) (ν : Measure T)
    [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun p => dilutedCavityField θ r p.1 p.2) =
      (Measure.pi fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)).map
        (fun d : Fin r → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
          termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  -- the first `r` marks and the cavity means of the first `r` clauses
  set Φ₁ : (ℕ → T) × (ℕ × ℕ → ℝ) → (Fin r → T) × (Fin r × Fin q → ℝ) :=
    fun p => (fun j => p.1 j, fun i => p.2 (i.1, i.2)) with hΦ₁
  set Φ₂ : (Fin r → T) × (Fin r × Fin q → ℝ) → Fin r → T × (Fin q → ℝ) :=
    fun p j => (p.1 j, fun k => p.2 (j, k)) with hΦ₂
  set Φ₃ : (Fin r → T × (Fin q → ℝ)) → Fin r → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) :=
    fun d j => (θ (d j).1, (d j).2) with hΦ₃
  have hΦ₁m : Measurable Φ₁ := by fun_prop
  have hΦ₂m : Measurable Φ₂ := by fun_prop
  have hΦ₃m : Measurable Φ₃ := by
    refine measurable_pi_iff.2 fun j => ?_
    exact (hθ.comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
      (measurable_snd.comp (measurable_pi_apply j))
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
  have h3 : ((Measure.pi fun _ : Fin r => ν.prod (Measure.infinitePi fun _ : Fin q => μ))).map
      Φ₃ = Measure.pi fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin q => μ) := by
    have hG : Measurable fun x : T × (Fin q → ℝ) => (θ x.1, x.2) := by
      exact (hθ.comp measurable_fst).prodMk measurable_snd
    have hmp := Measure.map_prod_map ν (Measure.pi fun _ : Fin q => μ) hθ
      (measurable_id (α := Fin q → ℝ))
    rw [Measure.map_id] at hmp
    rw [Measure.infinitePi_eq_pi (fun _ : Fin q => μ)]
    have := Measure.pi_map_pi (μ := fun _ : Fin r => ν.prod (Measure.pi fun _ : Fin q => μ))
      (f := fun _ => fun x : T × (Fin q → ℝ) => (θ x.1, x.2)) (fun _ => hG.aemeasurable)
    refine this.trans (congrArg Measure.pi (funext fun _ => ?_))
    exact hmp.symm
  have hfun : (fun p : (ℕ → T) × (ℕ × ℕ → ℝ) => dilutedCavityField θ r p.1 p.2) =
      (fun d : Fin r → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
        termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) ∘ Φ₃ ∘ Φ₂ ∘ Φ₁ := rfl
  rw [hfun, ← Measure.map_map measurable_termsCavityField_data (hΦ₃m.comp (hΦ₂m.comp hΦ₁m)),
    ← Measure.map_map hΦ₃m (hΦ₂m.comp hΦ₁m), ← Measure.map_map hΦ₂m hΦ₁m, h1, h2, h3]

/-- **The product of the operators `T_γ` over a finite set of sites as one image.** The fields
`T_γ μ ⊗ ⋯ ⊗ T_γ μ` are the law of the independent fields `F_ℓ = dilutedCavityField θ r_ℓ t_ℓ X_ℓ`
with independent counts `r_ℓ ~ Po(γ)` and independent arrays. -/
theorem pi_dilutedFieldOperator_eq_map {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) (ν : Measure T) [IsProbabilityMeasure ν]
    (γ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] {L : Type*} [Fintype L] :
    Measure.pi (fun _ : L => dilutedFieldOperator θ ν γ μ) =
      ((Measure.pi fun _ : L => poissonMeasure γ).prod
        (Measure.pi fun _ : L => (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        (fun z (ℓ : L) => dilutedCavityField θ (z.1 ℓ) (z.2 ℓ).1 (z.2 ℓ).2) := by
  have hm : Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
      dilutedCavityField θ p.1 p.2.1 p.2.2 :=
    measurable_dilutedCavityField_comp hθ (g := id) measurable_id
  have h1 := Measure.pi_map_pi (μ := fun _ : L => (poissonMeasure γ).prod
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)))
    (f := fun _ => fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → ℝ)) =>
      dilutedCavityField θ p.1 p.2.1 p.2.2) (fun _ => hm.aemeasurable)
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℕ ((ℕ → T) × (ℕ × ℕ → ℝ)) L
    (fun _ => poissonMeasure γ) (fun _ => (Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ))).symm
  have hz : (fun (z : (L → ℕ) × (L → (ℕ → T) × (ℕ × ℕ → ℝ))) (ℓ : L) =>
      dilutedCavityField θ (z.1 ℓ) (z.2 ℓ).1 (z.2 ℓ).2) =
      (fun (x : L → ℕ × ((ℕ → T) × (ℕ × ℕ → ℝ))) (ℓ : L) =>
        dilutedCavityField θ (x ℓ).1 (x ℓ).2.1 (x ℓ).2.2) ∘
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℕ ((ℕ → T) × (ℕ × ℕ → ℝ)) L).symm := rfl
  have hmz : Measurable fun (x : L → ℕ × ((ℕ → T) × (ℕ × ℕ → ℝ))) (ℓ : L) =>
      dilutedCavityField θ (x ℓ).1 (x ℓ).2.1 (x ℓ).2.2 :=
    measurable_pi_iff.2 fun ℓ => hm.comp (measurable_pi_apply ℓ)
  rw [hz, ← Measure.map_map hmz (MeasurableEquiv.measurable _), h2.map_eq]
  exact h1.symm

end SpinGlasses
