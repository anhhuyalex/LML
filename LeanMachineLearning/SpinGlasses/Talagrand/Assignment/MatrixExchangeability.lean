/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.MapSwap
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiRowColumnPerm
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import Mathlib.Probability.IdentDistrib
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatios

/-!
# Exchangeability of the assignment problem (Talagrand, Chapter 7)

Talagrand repeatedly uses that "by symmetry" the cavity quantities have a law that does not depend
on the row or the column. With i.i.d. costs `g k j` of law `μ` and weights `a k j = φ (g k j)`,
relabelling the rows and the columns preserves the law of the cost matrix
(`MeasureTheory.integral_pi_pi_comp_perm_perm`), and it relabels the embedding sums
(`Finset.embeddingSum_comp`). Hence every expectation of the table `(A, B) ↦ Z(A, B)` is invariant
(`integral_embeddingSum_map_perm`). Transpositions of two remaining rows or columns give:

* `integral_cavityU_eq`, `integral_cavityW_eq`: the laws of `u(j)` and `w(k)` do not depend on
  `j ∈ T` and `k ∈ S`;
* `integral_cavityL_eq`, `integral_cavityR_eq`: the laws of `L(k)` and `R(j)` (relative to the
  removed column `j₀`) do not depend on `k ∈ S` and `j ∈ T - j₀`.

The ratios are measurable functions of the matrix (`measurable_colRatio`, `measurable_rowRatio`),
and `embeddingSum_comp_perm_cols` and `embeddingSum_comp_perm_rows` are the two special cases of the
relabelling that permute only the columns or only the rows.

The weight map `φ` and the cost space `X` are arbitrary; no measurability is needed because the
relabelling is a measurable equivalence.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

/-- The embedding sum is a measurable function of its matrix. -/
@[fun_prop]
theorem measurable_embeddingSum {ι κ R : Type*} [CommSemiring R] [MeasurableSpace R]
    [MeasurableAdd₂ R] [MeasurableMul₂ R] (S : Finset ι) (T : Finset κ) :
    Measurable fun g : ι → κ → R => Z[g](S, T) := by
  fun_prop

section Ratios

variable {ι κ R : Type*} [Field R]

/-- The column ratio `Z(S, T - j) / Z(S, T)` is a measurable function of the matrix. -/
theorem measurable_colRatio [DecidableEq κ] [MeasurableSpace R] [MeasurableAdd₂ R]
    [MeasurableMul₂ R] [MeasurableDiv₂ R] (S : Finset ι) (T : Finset κ) (j : κ) :
    Measurable fun a : ι → κ → R => colRatio[a](S, T, j) :=
  (measurable_embeddingSum S (T.erase j)).div (measurable_embeddingSum S T)

/-- The row ratio `Z(S - i, T) / Z(S, T)` is a measurable function of the matrix. -/
theorem measurable_rowRatio [DecidableEq ι] [MeasurableSpace R] [MeasurableAdd₂ R]
    [MeasurableMul₂ R] [MeasurableDiv₂ R] (S : Finset ι) (T : Finset κ) (i : ι) :
    Measurable fun a : ι → κ → R => rowRatio[a](S, T, i) :=
  (measurable_embeddingSum (S.erase i) T).div (measurable_embeddingSum S T)

/-- Permuting the columns of the matrix permutes the column set of the embedding sum. -/
theorem embeddingSum_comp_perm_cols (a : ι → κ → R) (σ : Equiv.Perm κ) (S : Finset ι)
    (T : Finset κ) : Z[fun i j => a i (σ j)](S, T) = Z[a](S, T.map σ.toEmbedding) := by
  have h := embeddingSum_comp (S := S) (T := T) (Equiv.refl ι).toEmbedding σ.toEmbedding a
  rw [Equiv.refl_toEmbedding, map_refl] at h
  exact h

/-- Permuting the rows of the matrix permutes the row set of the embedding sum. -/
theorem embeddingSum_comp_perm_rows (a : ι → κ → R) (σ : Equiv.Perm ι) (S : Finset ι)
    (T : Finset κ) : Z[fun i j => a (σ i) j](S, T) = Z[a](S.map σ.toEmbedding, T) := by
  have h := embeddingSum_comp (S := S) (T := T) σ.toEmbedding (Equiv.refl κ).toEmbedding a
  rw [Equiv.refl_toEmbedding, map_refl] at h
  exact h

end Ratios

/-- The law of an embedding sum in an i.i.d. matrix depends only on the two side lengths.
The two rectangles can lie in different ambient matrix spaces. -/
theorem identDistrib_embeddingSum_of_card_eq {ι κ ι' κ' X R : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [MeasurableSpace X]
    [CommSemiring R] [MeasurableSpace R] [MeasurableAdd₂ R] [MeasurableMul₂ R]
    (μ : Measure X) [IsProbabilityMeasure μ] {φ : X → R} (hφ : Measurable φ)
    {S : Finset ι} {T : Finset κ} {S' : Finset ι'} {T' : Finset κ'}
    (hS : S.card = S'.card) (hT : T.card = T'.card) :
    IdentDistrib (fun g : ι → κ → X => Z[fun i j => φ (g i j)](S, T))
      (fun g : ι' → κ' → X => Z[fun i j => φ (g i j)](S', T'))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι' => Measure.pi fun _ : κ' => μ) := by
  let e : S ≃ S' := Fintype.equivOfCardEq (by simpa using hS)
  let f : T ≃ T' := Fintype.equivOfCardEq (by simpa using hT)
  let G (g : S → T → X) := ∑ σ : S ↪ T, ∏ i, φ (g i (σ i))
  have hG : Measurable G := by dsimp [G]; fun_prop
  let a (g : ι → κ → X) (i : S) (j : T) := g i.1 j.1
  let b (g : ι' → κ' → X) (i : S) (j : T) := g (e i).1 (f j).1
  have ha : MeasurePreserving a (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : S => Measure.pi fun _ : T => μ) :=
    measurePreserving_pi_pi_comp_injective μ Subtype.val_injective Subtype.val_injective
  have hb : MeasurePreserving b (Measure.pi fun _ : ι' => Measure.pi fun _ : κ' => μ)
      (Measure.pi fun _ : S => Measure.pi fun _ : T => μ) :=
    measurePreserving_pi_pi_comp_injective μ
      (Subtype.val_injective.comp e.injective) (Subtype.val_injective.comp f.injective)
  have h : IdentDistrib (G ∘ a) (G ∘ b) _ _ :=
    ⟨(hG.comp ha.measurable).aemeasurable, (hG.comp hb.measurable).aemeasurable, by
      rw [← Measure.map_map hG ha.measurable, ← Measure.map_map hG hb.measurable,
        ha.map_eq, hb.map_eq]⟩
  have heq : (fun g : ι' → κ' → X => Z[fun i j => φ (g i j)](S', T')) = G ∘ b := by
    funext g
    exact (Fintype.sum_embedding_congr e f (b := fun i j => φ (g i.1 j.1))
      (a := fun i j => φ (b g i j)) fun _ _ => rfl).symm
  rw [heq]
  exact h

variable {ι κ X R E : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [SigmaFinite μ] (φ : X → R)

/-- **Exchangeability of the cost matrix.** Let the costs `g : ι → κ → X` be i.i.d. with law `μ`
and the weights be `φ (g k j)`. Every expectation of the table `(A, B) ↦ Z(A, B)` of embedding
sums is unchanged when the rows are relabelled by `e` and the columns by `f`. -/
theorem integral_embeddingSum_map_perm [CommSemiring R] (e : Equiv.Perm ι) (f : Equiv.Perm κ)
    (G : (Finset ι → Finset κ → R) → E) :
    ∫ g, G (fun A B => Z[fun k j => φ (g k j)](A.map e.toEmbedding, B.map f.toEmbedding))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G (fun A B => Z[fun k j => φ (g k j)](A, B))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  conv_rhs => rw [← integral_pi_pi_comp_perm_perm μ e f]
  congr 1
  funext g
  congr 1
  funext A B
  have := Finset.embeddingSum_comp (S := A) (T := B) e.toEmbedding f.toEmbedding
    fun k j => φ (g k j)
  simp only [Equiv.coe_toEmbedding] at this
  exact this.symm

variable [DecidableEq ι] [DecidableEq κ] [Field R] {S : Finset ι} {T : Finset κ}

/-- **By symmetry, the law of `L(k)` does not depend on the row `k ∈ S`** (Talagrand, line after
(7.30)). -/
theorem integral_cavityL_eq {k k' : ι} (hk : k ∈ S) (hk' : k' ∈ S) (j₀ : κ) (G : R → E) :
    ∫ g, G L[fun k j => φ (g k j)](S, T, j₀, k)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G L[fun k j => φ (g k j)](S, T, j₀, k')
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have := integral_embeddingSum_map_perm μ φ (Equiv.swap k k') (Equiv.refl κ)
    fun Z => G ((Z S T * Z (S.erase k) (T.erase j₀) - Z (S.erase k) T * Z S (T.erase j₀)) /
      Z S T ^ 2)
  beta_reduce at this
  rw [map_swap_of_mem hk hk', map_erase_swap hk hk', Equiv.refl_toEmbedding,
    map_refl, map_refl] at this
  exact this.symm

omit [DecidableEq κ] in
/-- **By symmetry, the law of `w(k)` does not depend on the row `k ∈ S`.** -/
theorem integral_cavityW_eq {k k' : ι} (hk : k ∈ S) (hk' : k' ∈ S) (G : R → E) :
    ∫ g, G (Z[fun k j => φ (g k j)](S.erase k, T) / Z[fun k j => φ (g k j)](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G (Z[fun k j => φ (g k j)](S.erase k', T) / Z[fun k j => φ (g k j)](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have := integral_embeddingSum_map_perm μ φ (Equiv.swap k k') (Equiv.refl κ)
    fun Z => G (Z (S.erase k) T / Z S T)
  beta_reduce at this
  rw [map_swap_of_mem hk hk', map_erase_swap hk hk', Equiv.refl_toEmbedding,
    map_refl] at this
  exact this.symm

omit [DecidableEq ι] in
/-- **By symmetry, the law of `u(j)` does not depend on the column `j ∈ T`** (Talagrand, after
(7.26)). -/
theorem integral_cavityU_eq {j j' : κ} (hj : j ∈ T) (hj' : j' ∈ T) (G : R → E) :
    ∫ g, G (Z[fun k j => φ (g k j)](S, T.erase j) / Z[fun k j => φ (g k j)](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G (Z[fun k j => φ (g k j)](S, T.erase j') / Z[fun k j => φ (g k j)](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have := integral_embeddingSum_map_perm μ φ (Equiv.refl ι) (Equiv.swap j j')
    fun Z => G (Z S (T.erase j) / Z S T)
  beta_reduce at this
  rw [map_swap_of_mem hj hj', map_erase_swap hj hj', Equiv.refl_toEmbedding,
    map_refl] at this
  exact this.symm

omit [DecidableEq ι] in
/-- **By symmetry, the law of `R(j)` does not depend on the column `j ≠ j₀`** (Talagrand, proof of
Corollary 7.4.4). -/
theorem integral_cavityR_eq {j₀ j j' : κ} (hj : j ∈ T.erase j₀) (hj' : j' ∈ T.erase j₀)
    (G : R → E) :
    ∫ g, G R[fun k j => φ (g k j)](S, T, j₀, j)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G R[fun k j => φ (g k j)](S, T, j₀, j')
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have := integral_embeddingSum_map_perm μ φ (Equiv.refl ι) (Equiv.swap j j')
    fun Z => G ((Z S T * Z S ((T.erase j₀).erase j) - Z S (T.erase j) * Z S (T.erase j₀)) /
      Z S T ^ 2)
  beta_reduce at this
  rw [map_swap_of_mem (mem_of_mem_erase hj) (mem_of_mem_erase hj'),
    map_erase_swap hj hj', map_swap_of_mem hj hj',
    map_erase_swap (mem_of_mem_erase hj) (mem_of_mem_erase hj'),
    Equiv.refl_toEmbedding, map_refl] at this
  exact this.symm

omit [DecidableEq ι] in
/-- **By symmetry, the law of the column difference `u(j) - u'(j)` does not depend on the column
`j ≠ j₀`**, where `u'` are the column ratios of the system without `j₀` (proof of Talagrand's
(7.46)). -/
theorem integral_cavityU_sub_erase_eq {j₀ j j' : κ} (hj : j ∈ T.erase j₀) (hj' : j' ∈ T.erase j₀)
    (G : R → E) :
    ∫ g, G (Z[fun k j => φ (g k j)](S, T.erase j) / Z[fun k j => φ (g k j)](S, T) -
        Z[fun k j => φ (g k j)](S, (T.erase j₀).erase j) /
          Z[fun k j => φ (g k j)](S, T.erase j₀))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G (Z[fun k j => φ (g k j)](S, T.erase j') / Z[fun k j => φ (g k j)](S, T) -
        Z[fun k j => φ (g k j)](S, (T.erase j₀).erase j') /
          Z[fun k j => φ (g k j)](S, T.erase j₀))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have := integral_embeddingSum_map_perm μ φ (Equiv.refl ι) (Equiv.swap j j')
    fun Z => G (Z S (T.erase j) / Z S T - Z S ((T.erase j₀).erase j) / Z S (T.erase j₀))
  beta_reduce at this
  rw [map_swap_of_mem (mem_of_mem_erase hj) (mem_of_mem_erase hj'),
    map_erase_swap hj hj', map_swap_of_mem hj hj',
    map_erase_swap (mem_of_mem_erase hj) (mem_of_mem_erase hj'),
    Equiv.refl_toEmbedding, map_refl] at this
  exact this.symm

/-- **By symmetry, the law of the row difference `u_{S - i}(j) - u_S(j)` does not depend on the
column `j ∈ T`** (proof of Talagrand's (7.47)). -/
theorem integral_cavityU_sub_erase_row_eq {i : ι} {j j' : κ} (hj : j ∈ T) (hj' : j' ∈ T)
    (G : R → E) :
    ∫ g, G (Z[fun k j => φ (g k j)](S.erase i, T.erase j) /
          Z[fun k j => φ (g k j)](S.erase i, T) -
        Z[fun k j => φ (g k j)](S, T.erase j) / Z[fun k j => φ (g k j)](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G (Z[fun k j => φ (g k j)](S.erase i, T.erase j') /
          Z[fun k j => φ (g k j)](S.erase i, T) -
        Z[fun k j => φ (g k j)](S, T.erase j') / Z[fun k j => φ (g k j)](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have := integral_embeddingSum_map_perm μ φ (Equiv.refl ι) (Equiv.swap j j')
    fun Z => G (Z (S.erase i) (T.erase j) / Z (S.erase i) T - Z S (T.erase j) / Z S T)
  beta_reduce at this
  rw [map_swap_of_mem hj hj', map_erase_swap hj hj', Equiv.refl_toEmbedding, map_refl,
    map_refl] at this
  exact this.symm

section Empirical

variable [MeasurableSpace R] [MeasurableAdd₂ R] [MeasurableMul₂ R] [MeasurableDiv₂ R]
  [IsProbabilityMeasure μ] {φ}

private theorem map_eq_of_integral_comp_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {g h : Ω → Y} (hg : Measurable g) (hh : Measurable h)
    (hG : ∀ G : Y → ℝ, ∫ ω, G (g ω) ∂P = ∫ ω, G (h ω) ∂P) :
    P.map g = P.map h := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs,
    ← integral_indicator_one hs]
  have hI : Measurable (s.indicator (1 : Y → ℝ)) := measurable_one.indicator hs
  rw [integral_map hg.aemeasurable hI.aestronglyMeasurable,
    integral_map hh.aemeasurable hI.aestronglyMeasurable]
  exact hG _

omit [DecidableEq ι] in
/-- The expected empirical law of the column cavity ratios is the law of any chosen
remaining column, as used for the measure (7.59). -/
theorem bind_empiricalMeasure_cavityU_eq_map (hφ : Measurable φ) (j : T) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).bind
      (fun g => empiricalMeasure fun k : T => Z[fun i l => φ (g i l)](S, T.erase k.1) /
        Z[fun i l => φ (g i l)](S, T)) =
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map
      (fun g => Z[fun i l => φ (g i l)](S, T.erase j.1) / Z[fun i l => φ (g i l)](S, T)) := by
  let : Nonempty T := ⟨j⟩
  have hmφ : Measurable fun (g : ι → κ → X) r l => φ (g r l) :=
    measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun l =>
      hφ.comp ((measurable_pi_apply l).comp (measurable_pi_apply r))
  have hm (k : T) : Measurable fun g : ι → κ → X =>
      Z[fun i l => φ (g i l)](S, T.erase k.1) / Z[fun i l => φ (g i l)](S, T) := by
    exact ((measurable_embeddingSum S (T.erase k.1)).comp hmφ).div
      ((measurable_embeddingSum S T).comp hmφ)
  exact bind_empiricalMeasure_eq_of_map_eq _ (measurable_pi_iff.2 hm) fun k =>
    map_eq_of_integral_comp_eq (hm k) (hm j) (integral_cavityU_eq μ φ k.2 j.2)

omit [DecidableEq κ] in
/-- The expected empirical law of the row cavity ratios is the law of any chosen
remaining row, as used for the measure (7.60). -/
theorem bind_empiricalMeasure_cavityW_eq_map (hφ : Measurable φ) (i : S) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).bind
      (fun g => empiricalMeasure fun k : S => Z[fun r l => φ (g r l)](S.erase k.1, T) /
        Z[fun r l => φ (g r l)](S, T)) =
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map
      (fun g => Z[fun r l => φ (g r l)](S.erase i.1, T) / Z[fun r l => φ (g r l)](S, T)) := by
  let : Nonempty S := ⟨i⟩
  have hmφ : Measurable fun (g : ι → κ → X) r l => φ (g r l) :=
    measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun l =>
      hφ.comp ((measurable_pi_apply l).comp (measurable_pi_apply r))
  have hm (k : S) : Measurable fun g : ι → κ → X =>
      Z[fun r l => φ (g r l)](S.erase k.1, T) / Z[fun r l => φ (g r l)](S, T) := by
    exact ((measurable_embeddingSum (S.erase k.1) T).comp hmφ).div
      ((measurable_embeddingSum S T).comp hmφ)
  exact bind_empiricalMeasure_eq_of_map_eq _ (measurable_pi_iff.2 hm) fun k =>
    map_eq_of_integral_comp_eq (hm k) (hm i) (integral_cavityW_eq μ φ k.2 i.2)

end Empirical

end SpinGlasses
