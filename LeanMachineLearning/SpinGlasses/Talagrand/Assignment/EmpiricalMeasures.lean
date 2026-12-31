/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapEqOneOfAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatios
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiRowColumnPerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments

/-!
# The empirical measures and the independent cavity laws for the assignment problem

Let `a` be an `ι × κ` matrix of i.i.d. uniform-cost weights at scale `γ`. This file gives the
common notation for the four measures of Section 7.5 of Talagrand's *Mean Field Models for Spin
Glasses* (Volume I). The book takes `ι = {1, …, N}`, `κ = {1, …, ⌊N(1 + α)⌋}` and `γ = β N`.

* `colRatioEmpirical[a]` and `rowRatioEmpirical[a]` are the empirical measures `μ_N` and `ν_N` of
  the column ratios and of the row ratios of `a`.
* `muPrime[ι, κ, γ]` and `nuPrime[ι, κ, γ]` are the laws `μ'_N` and `ν'_N` of
  `(1 + ∑ₖ c(k) w(k))⁻¹` and `(∑ⱼ r(j) u(j))⁻¹`, where `w` and `u` are the row and column ratios
  of `a`, and `c` and `r` are fresh weights, independent of `a`.

The laws `μ'_N` and `ν'_N` are probability measures by instance inference. They are carried by
`[0, 1]` and `[0, ∞)` (`muPrime_Icc`, `nuPrime_Ici`). They are also the laws of the ratio at a
newly added column and row (`map_cavityU_insert_eq_map_inv_one_add`,
`map_cavityW_insert_eq_map_inv_sum`). The auxiliary weights can be supplied by resampling a
coordinate outside the original rectangle in the same finite product probability space.
-/

@[expose] public section

open TauCeti.Probability

open Finset MeasureTheory
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

namespace Assignment

/-- The empirical measure `μ_N` of the column ratios of the matrix `a`. -/
scoped notation "colRatioEmpirical[" a "]" =>
  (empiricalFiniteMeasure fun j => colRatio[a](Finset.univ, Finset.univ, j) : Measure ℝ)

/-- The empirical measure `ν_N` of the row ratios of the matrix `a`. -/
scoped notation "rowRatioEmpirical[" a "]" =>
  (empiricalFiniteMeasure fun i => rowRatio[a](Finset.univ, Finset.univ, i) : Measure ℝ)

/-- The auxiliary law `μ'_N`: the law of `(1 + ∑ₖ c(k) w(k))⁻¹` for fresh weights `c`, where `w`
are the row ratios of an independent `ι × κ` matrix of weights at scale `γ`. -/
scoped macro "muPrime[" ι:term ", " κ:term ", " γ:term "]" : term =>
  `((weightMatrixLaw[$ι, $κ, $γ].prod (Measure.pi fun _ : $ι => weightLaw[$γ])).map fun p =>
    (1 + ∑ k, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)

/-- The auxiliary law `ν'_N`: the law of `(∑ⱼ r(j) u(j))⁻¹` for fresh weights `r`, where `u` are
the column ratios of an independent `ι × κ` matrix of weights at scale `γ`. -/
scoped macro "nuPrime[" ι:term ", " κ:term ", " γ:term "]" : term =>
  `((weightMatrixLaw[$ι, $κ, $γ].prod (Measure.pi fun _ : $κ => weightLaw[$γ])).map fun p =>
    (∑ j, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)

end Assignment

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
  refine (congrArg (Measure.map F) hU.map_eq).symm.trans
    ((Measure.map_map hF hU.measurable).trans ?_)
  have hae : ∀ᵐ z ∂P.prod Q, ∀ x y, 0 < z.1 x y :=
    Measure.quasiMeasurePreserving_fst.ae (ae_forall_forall_pi_pi hpos)
  refine Measure.map_congr (hae.mono fun z hz => ?_)
  have hZ (A : Finset ι) : Z[U z](A, T) = Z[z.1](A, T) := by
    refine Finset.embeddingSum_congr _ fun _ _ y hy => ?_
    exact Function.update_of_ne (fun e => hj (by rwa [← e])) _ _
  have hZ0 : Z[U z](S, (insert j T).erase j) ≠ 0 := by
    rw [erase_insert hj, hZ]
    exact (Finset.embeddingSum_pos (fun x _ y _ => hz x y) hST).ne'
  have hformula := embeddingSum_erase_div_eq_inv (S := S) (U z) (mem_insert_self j T) hZ0
  rw [erase_insert hj] at hformula
  refine hformula.trans ?_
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
  have hU : MeasurePreserving U (P.prod Q) P :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι => Q) i
  refine (congrArg (Measure.map F) hU.map_eq).symm.trans
    ((Measure.map_map hF hU.measurable).trans ?_)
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
  refine hformula.trans ?_
  congr 1
  exact sum_congr rfl fun l _ => by simp only [U, Function.update_self, hZ]

/-! ### Supports of the auxiliary laws -/

section Support

variable {γ : ℝ}

/-- The law `μ'_N` is carried by `[0, 1]`. -/
theorem muPrime_Icc [DecidableEq ι] (hγ : 0 ≤ γ) : muPrime[ι, κ, γ] (Set.Icc (0 : ℝ) 1) = 1 := by
  refine map_eq_one_of_ae_mem (by fun_prop) measurableSet_Icc ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_forall_forall_pos_weightMatrixLaw hγ),
    Measure.quasiMeasurePreserving_snd.ae (ae_forall_pos_pi_weightLaw hγ)] with p h₁ h₂
  have h : 0 ≤ ∑ k, p.2 k * rowRatio[p.1](univ, univ, k) :=
    sum_nonneg fun k _ => mul_nonneg (h₂ k).le (rowRatio_nonneg h₁ _ _ k)
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

/-- The law `ν'_N` is carried by `[0, ∞)`. -/
theorem nuPrime_Ici [DecidableEq κ] (hγ : 0 ≤ γ) : nuPrime[ι, κ, γ] (Set.Ici (0 : ℝ)) = 1 := by
  refine map_eq_one_of_ae_mem (by fun_prop) measurableSet_Ici ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_forall_forall_pos_weightMatrixLaw hγ),
    Measure.quasiMeasurePreserving_snd.ae (ae_forall_pos_pi_weightLaw hγ)] with p h₁ h₂
  exact inv_nonneg.2 (sum_nonneg fun j _ => mul_nonneg (h₂ j).le (colRatio_mem_Icc h₁ _ _ j).1)

end Support

end SpinGlasses
