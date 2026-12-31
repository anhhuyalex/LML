/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The Ising model in growing volumes of a graph

For finite sets `S ⊆ Λ` of vertices of a graph, the Ising model on `S` with free boundary is the
model on `Λ` in which the fields and couplings outside `S` are removed. By Ginibre's inequality,
correlations of a ferromagnet with nonnegative fields therefore increase with the volume.

## Main results

* `SimpleGraph.integral_tilted_isingEnergy_induce_of_subset`: the model on `S` inside `Λ`.
* `SimpleGraph.integral_tilted_isingEnergy_induce_mono`: correlations increase with the volume.

## References

* R. B. Griffiths, *Correlations in Ising ferromagnets. I*, J. Math. Phys. 8 (1967), 478–483.
-/

public section

open Finset MeasureTheory

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- **The model on a smaller volume.** For `S ⊆ Λ`, removing the fields and couplings outside `S`
from the model on `Λ` gives, for the spins in `S`, the model on `S`. -/
theorem integral_tilted_isingEnergy_induce_of_subset {S Λ : Finset α} (hS : S ⊆ Λ) (h : α → ℝ)
    (J : Sym2 α → ℝ) (f : (Set.Elem (SetLike.coe S : Set α) → ℤˣ) → ℝ) :
    ∫ x, f (fun v ↦ x ⟨v.val, hS v.property⟩) ∂Measure.count.tilted
        ((G.induce (SetLike.coe Λ : Set α)).isingEnergy
          (fun v ↦ if v.val ∈ S then h v.val else 0)
          fun e ↦ if ∀ v ∈ e, v.val ∈ S then J (e.map Subtype.val) else 0) =
      ∫ y, f y ∂Measure.count.tilted ((G.induce (SetLike.coe S : Set α)).isingEnergy
        (fun v ↦ h v.val) fun e ↦ J (e.map Subtype.val)) := by
  classical
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  set S' : Finset (SetLike.coe Λ : Set α) := {v | v.val ∈ S} with hS'
  have hmem (v : Set.Elem (SetLike.coe Λ)) : v ∈ S' ↔ v.val ∈ S := by simp [hS']
  let τ : (SetLike.coe S : Set α) ≃ (SetLike.coe S' : Set (SetLike.coe Λ : Set α)) :=
    { toFun := fun v ↦ ⟨⟨v.val, hS v.property⟩, mem_coe.2 ((hmem _).2 v.property)⟩
      invFun := fun w ↦ ⟨w.val.val, (hmem _).1 w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : G.induce (SetLike.coe S : Set α) ≃g H.induce (SetLike.coe S' : Set _) :=
    ⟨τ, Iff.rfl⟩
  have hind := H.integral_tilted_isingEnergy_induce S' (h := fun v ↦ if v.val ∈ S then h v.val
    else 0) (fun e ↦ J (e.map Subtype.val)) (fun v hv ↦ ite_eq_right (mt (hmem v).2 hv))
    (fun y ↦ f fun v ↦ y (τ v))
  have hK : (fun e : Sym2 (SetLike.coe Λ : Set α) ↦
        if e ∈ S'.sym2 then J (e.map Subtype.val) else 0) =
      fun e ↦ if ∀ v ∈ e, v.val ∈ S then J (e.map Subtype.val) else 0 := funext fun e ↦
    if_congr (mem_sym2_iff.trans (forall₂_congr fun v _ ↦ hmem v)) rfl rfl
  rw [hK] at hind
  refine hind.trans ?_
  refine (integral_count_tilted_equiv (τ.arrowCongr (Equiv.refl ℤˣ)) _ _).trans ?_
  refine congrArg₂ (fun (g : (Set.Elem (SetLike.coe S : Set α) → ℤˣ) → ℝ) E ↦
    ∫ y, g y ∂Measure.count.tilted E) (funext fun y ↦ ?_) (funext fun y ↦ ?_)
  · exact congrArg f (funext fun v ↦ by simp [Equiv.arrowCongr_apply])
  · rw [isingEnergy_iso _ φ]
    have he : (fun w ↦ (τ.arrowCongr (Equiv.refl ℤˣ)) y (φ w)) = y :=
      funext fun w ↦ congrArg y (τ.symm_apply_apply w)
    rw [he]
    have hh : (fun w ↦ if (φ w).val.val ∈ S then h (φ w).val.val else 0) =
        fun w : (SetLike.coe S : Set α) ↦ h w.val := funext fun w ↦ ite_eq_left w.property
    have hJ : (fun e : Sym2 (SetLike.coe S : Set α) ↦
          J (Sym2.map Subtype.val (Sym2.map Subtype.val (Sym2.map φ e)))) =
        fun e ↦ J (e.map Subtype.val) := funext fun e ↦ by
      rw [Sym2.map_map, Sym2.map_map]
      rfl
    rw [hh, hJ]

omit [DecidableEq α] in
/-- **Correlations increase with the volume** in a ferromagnet with nonnegative fields. -/
theorem integral_tilted_isingEnergy_induce_mono {S Λ : Finset α} (hS : S ⊆ Λ) {h : α → ℝ}
    {J : Sym2 α → ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (ψ : (Set.Elem (SetLike.coe S : Set α) → ℤˣ) →* ℤˣ) :
    ∫ y, ((ψ y : ℤ) : ℝ) ∂Measure.count.tilted ((G.induce (SetLike.coe S : Set α)).isingEnergy
        (fun v ↦ h v.val) fun e ↦ J (e.map Subtype.val)) ≤
      ∫ x, ((ψ (fun v ↦ x ⟨v.val, hS v.property⟩) : ℤ) : ℝ) ∂Measure.count.tilted
        ((G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun v ↦ h v.val)
          fun e ↦ J (e.map Subtype.val)) := by
  classical
  have hJ' (e) (he : e ∈ (G.induce (SetLike.coe Λ : Set α)).edgeSet) :
      0 ≤ J (e.map Subtype.val) := hJ _ <| by
    induction e using Sym2.ind with
    | _ a b => exact he
  rw [← G.integral_tilted_isingEnergy_induce_of_subset hS h J fun y ↦ ((ψ y : ℤ) : ℝ)]
  refine (le_abs_self _).trans (abs_integral_tilted_isingEnergy_le le_rfl (fun v ↦ ?_) hJ'
    (fun e he ↦ ?_) (ψ.comp
    { toFun := fun x (v : Set.Elem (SetLike.coe S : Set α)) ↦ x ⟨v.val, hS v.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }))
  · split_ifs
    · rw [abs_of_nonneg (hh _)]
    · simpa using hh _
  · split_ifs
    · rw [abs_of_nonneg (hJ' e he)]
    · simpa using hJ' e he

end SimpleGraph
