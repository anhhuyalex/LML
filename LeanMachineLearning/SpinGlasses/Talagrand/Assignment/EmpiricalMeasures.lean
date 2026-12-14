/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# The independent cavity laws for the assignment problem

The measures `μ'_N` and `ν'_N` of Section 7.5 are the laws of the ratio at a newly added
column and row. The auxiliary weights can be supplied by resampling a coordinate outside the
original rectangle in the same finite product probability space.
-/

@[expose] public section

open Finset MeasureTheory
open scoped EmbeddingSum

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The law `μ'_N` in Section 7.5 is the column ratio of the enlarged matrix.
The formula uses fresh weights independent of the entire original matrix. -/
theorem map_cavityU_insert_eq_map_inv_one_add [DecidableEq ι] [DecidableEq κ]
    (hpos : ∀ᵐ t ∂ρ, 0 < t) {S : Finset ι} {T : Finset κ} {j : κ}
    (hj : j ∉ T) (hST : S.card ≤ T.card) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ).map
        (fun a => Z[a](S, T) / Z[a](S, insert j T)) =
      ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ).prod
        (Measure.pi fun _ : ι => ρ)).map
          (fun z => (1 + ∑ k ∈ S, z.2 k * (Z[z.1](S.erase k, T) / Z[z.1](S, T)))⁻¹) := by
  let F (a : ι → κ → ℝ) := Z[a](S, T) / Z[a](S, insert j T)
  have hF : Measurable F := (measurable_embeddingSum S T).div (measurable_embeddingSum S _)
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  let Q := Measure.pi fun _ : ι => ρ
  let U (z : (ι → κ → ℝ) × (ι → ℝ)) i := Function.update (z.1 i) j (z.2 i)
  have hU : MeasurePreserving U (P.prod Q) P := measurePreserving_pi_pi_update_column ρ j
  change P.map F = _
  rw [← hU.map_eq, Measure.map_map hF hU.measurable]
  have hae : ∀ᵐ z ∂P.prod Q, ∀ x y, 0 < z.1 x y :=
    Measure.quasiMeasurePreserving_fst.ae (ae_forall_forall_pi_pi hpos)
  refine Measure.map_congr (hae.mono fun z hz => ?_)
  have hZ (A : Finset ι) : Z[U z](A, T) = Z[z.1](A, T) := by
    refine Finset.embeddingSum_congr _ fun _ _ y hy => ?_
    exact Function.update_of_ne (fun e => hj (by rwa [← e])) _ _
  have hZ0 : Z[U z](S, (insert j T).erase j) ≠ 0 := by
    rw [erase_insert hj, hZ]
    exact (Finset.embeddingSum_pos (fun x _ y _ => hz x y) hST).ne'
  change F (U z) = _
  have hformula := embeddingSum_erase_div_eq_inv (S := S) (U z) (mem_insert_self j T) hZ0
  rw [erase_insert hj] at hformula
  change Z[U z](S, T) / Z[U z](S, insert j T) = _
  rw [hformula]
  congr 1
  congr 1
  exact sum_congr rfl fun k _ => by simp only [U, Function.update_self, hZ]

/-- The law `ν'_N` in Section 7.5 is the row ratio of the enlarged matrix.
The formula uses a fresh row independent of the original matrix. -/
theorem map_cavityW_insert_eq_map_inv_sum [DecidableEq ι] [DecidableEq κ]
    (hpos : ∀ᵐ t ∂ρ, 0 < t) {S : Finset ι} {T : Finset κ} {i : ι}
    (hi : i ∉ S) (hST : S.card ≤ T.card) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ).map
        (fun a => Z[a](S, T) / Z[a](insert i S, T)) =
      ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ).prod
        (Measure.pi fun _ : κ => ρ)).map
          (fun z => (∑ l ∈ T, z.2 l * (Z[z.1](S, T.erase l) / Z[z.1](S, T)))⁻¹) := by
  let F (a : ι → κ → ℝ) := Z[a](S, T) / Z[a](insert i S, T)
  have hF : Measurable F := (measurable_embeddingSum S T).div (measurable_embeddingSum _ T)
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  let Q := Measure.pi fun _ : κ => ρ
  let U (z : (ι → κ → ℝ) × (κ → ℝ)) := Function.update z.1 i z.2
  have hU : MeasurePreserving U (P.prod Q) P := measurePreserving_update_pi (fun _ : ι => Q) i
  change P.map F = _
  rw [← hU.map_eq, Measure.map_map hF hU.measurable]
  have hae : ∀ᵐ z ∂P.prod Q, ∀ x y, 0 < z.1 x y :=
    Measure.quasiMeasurePreserving_fst.ae (ae_forall_forall_pi_pi hpos)
  refine Measure.map_congr (hae.mono fun z hz => ?_)
  have hZ (B : Finset κ) : Z[U z](S, B) = Z[z.1](S, B) := by
    refine Finset.embeddingSum_congr _ fun x hx y _ => ?_
    exact congrFun (Function.update_of_ne (fun e => hi (by rwa [← e])) _ _) y
  have hZ0 : Z[U z]((insert i S).erase i, T) ≠ 0 := by
    rw [erase_insert hi, hZ]
    exact (Finset.embeddingSum_pos (fun x _ y _ => hz x y) hST).ne'
  have hformula := embeddingSum_erase_row_div_eq_inv (T := T) (U z) (mem_insert_self i S) hZ0
  rw [erase_insert hi] at hformula
  change Z[U z](S, T) / Z[U z](insert i S, T) = _
  rw [hformula]
  congr 1
  exact sum_congr rfl fun l _ => by simp only [U, Function.update_self, hZ]

end SpinGlasses
