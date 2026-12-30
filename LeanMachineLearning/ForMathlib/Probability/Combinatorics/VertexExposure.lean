/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.BlockDifferences
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.MeasureTheory.Measure.Tail
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Vertex exposure and the chromatic number of a random graph

Let `G` be a random graph with vertex set `V` whose edges are independent, not necessarily with the
same probability. If a change of the edges at the vertex `v` changes `F G` by at most `c v`, then
`F G` is sub-Gaussian about its mean with variance proxy `∑ v, (c v)² / 4`: each pair of vertices is
assigned to one of its two vertices, so that the pairs divide into `|V|` independent blocks. The
chromatic number changes by at most `1`, so it differs from its mean by `t √|V|` with probability at
most `2 exp (-2 t²)`.

## Main results

* `SimpleGraph.Colorable.succ_of_forall_ne`: one more colour is enough if the edges at one vertex
  change.
* `SimpleGraph.hasSubgaussianMGF_of_vertex_differences`: concentration by vertex exposure.
* `SimpleGraph.measureReal_abs_chromaticNumber_sub_integral_ge_le`: the chromatic number.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.10.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal SimpleGraph

public section

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

/-- If all edges of `H` which do not contain `v` are edges of `G`, and `G` has a colouring with `k`
colours, then `H` has one with `k + 1` colours: `v` gets a new colour. -/
theorem Colorable.succ_of_forall_ne {k : ℕ} (hG : G.Colorable k) {v : V}
    (h : ∀ a b, a ≠ v → b ≠ v → H.Adj a b → G.Adj a b) : H.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hG
  let D : H.Coloring (Option (Fin k)) :=
    .mk (fun a ↦ if a = v then none else some (C a)) fun hab ↦ by
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) hab.ne
    · simp
    · simp
    · exact fun hC ↦ C.valid (h _ _ ha hb hab) (Option.some.inj hC)
  simpa using D.colorable

/-- The chromatic number changes by at most `1` if the edges at one vertex change. -/
theorem abs_chromaticNumber_sub_le_one [Finite V] {v : V}
    (h : ∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj a b)) :
    |(G.chromaticNumber.toNat : ℝ) - H.chromaticNumber.toNat| ≤ 1 := by
  have key {G H : SimpleGraph V} (h : ∀ a b, a ≠ v → b ≠ v → (H.Adj a b → G.Adj a b)) :
      (H.chromaticNumber.toNat : ℝ) ≤ G.chromaticNumber.toNat + 1 := by
    have := (colorable_chromaticNumber_of_fintype G).succ_of_forall_ne h
    exact_mod_cast ENat.toNat_le_of_le_natCast this.chromaticNumber_le
  rw [abs_le]
  constructor <;>
    linarith [key fun a b ha hb ↦ (h a b ha hb).2, key fun a b ha hb ↦ (h a b ha hb).1]

variable [Fintype V] {μ : Measure (SimpleGraph V)}

/-- **Vertex exposure.** Let `μ` be a law of random graphs with independent edges. If `F` changes by
at most `c v` when the edges at the vertex `v` change, then `F` is sub-Gaussian about its mean with
variance proxy `∑ v, (c v)² / 4`. -/
theorem hasSubgaussianMGF_of_vertex_differences
    (hμ : iIndepFun (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) μ)
    {F : SimpleGraph V → ℝ} {c : V → ℝ≥0}
    (hF : ∀ v G H, (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj a b)) → |F G - F H| ≤ c v) :
    HasSubgaussianMGF (fun G ↦ F G - ∫ H, F H ∂μ) (∑ v, c v ^ 2 / 4) μ := by
  -- assign each pair to one of its vertices
  have h := hμ.hasSubgaussianMGF_of_block_differences measurable_mem_edgeSet_apply
    (fun e : Sym2 V ↦ e.out.1) (f := fun x ↦ F (fromEdgeSet {e | x e})) (measurable_of_finite _)
    (c := c) fun v x y hxy ↦ hF v _ _ fun a b ha hb ↦ by
      have hv : (s(a, b) : Sym2 V).out.1 ≠ v := by
        rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(a, b)) with h | h <;> rw [h] <;> assumption
      simp [hxy _ hv]
  simpa using h

/-- **The chromatic number of a random graph is concentrated**: for independent edges it differs
from its mean by `t √|V|` or more with probability at most `2 exp (-2 t²)`. -/
theorem measureReal_abs_chromaticNumber_sub_integral_ge_le [Nonempty V]
    (hμ : iIndepFun (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {G | t * √(Fintype.card V) ≤
      |(G.chromaticNumber.toNat : ℝ) - ∫ H, (H.chromaticNumber.toNat : ℝ) ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2) := by
  have h := hasSubgaussianMGF_of_vertex_differences hμ (c := 1)
    (F := fun G ↦ (G.chromaticNumber.toNat : ℝ)) fun v G H h ↦ by
      simpa using abs_chromaticNumber_sub_le_one h
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ht' : 0 ≤ t * √(Fintype.card V) := by positivity
  have hexp : -(t * √(Fintype.card V)) ^ 2 / (2 * ((∑ v : V, (1 : V → ℝ≥0) v ^ 2 / 4 : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV.le]
    simp
    field_simp
    norm_num
  have h1 := h.measure_ge_le ht'
  have h2 := h.neg.measure_ge_le ht'
  rw [hexp] at h1 h2
  exact (TauCeti.measureReal_le_abs_le_add).trans (by simp only [Pi.neg_apply] at h2; linarith)

/-- The binomial random graph `G(V, p)`, with any `p`. -/
theorem binomialRandom_real_abs_chromaticNumber_sub_integral_ge_le [Nonempty V] (p : unitInterval)
    {t : ℝ} (ht : 0 ≤ t) :
    G(V, p).real {G | t * √(Fintype.card V) ≤
      |(G.chromaticNumber.toNat : ℝ) - ∫ H, (H.chromaticNumber.toNat : ℝ) ∂G(V, p)|} ≤
      2 * Real.exp (-2 * t ^ 2) :=
  measureReal_abs_chromaticNumber_sub_integral_ge_le (iIndepFun_mem_edgeSet_binomialRandom p) ht

end SimpleGraph
