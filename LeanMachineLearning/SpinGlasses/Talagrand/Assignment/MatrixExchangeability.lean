/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.MapSwap
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiRowColumnPerm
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

The weight map `φ` and the cost space `X` are arbitrary; no measurability is needed because the
relabelling is a measurable equivalence.
-/

@[expose] public section

open Finset MeasureTheory
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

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

end SpinGlasses
