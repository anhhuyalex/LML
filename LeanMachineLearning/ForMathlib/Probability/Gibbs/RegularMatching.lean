/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.TendstoOfTendstoDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MatchingBethe
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.SubfamilyAverage
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.Matchings
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelAverage
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelSimple
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelGraph

/-!
# Matchings on random regular graphs

For the monomer-dimer model on the graph of a random pairing of a `d`-regular configuration model
with `n → ∞` vertices, at fugacity `λ = x (1 + (d - 1) x)`, the probability that a vertex is not
covered tends to `(1 + d x)⁻¹` and `E[log Z] / n` tends to the Bethe free entropy
`(d / 2) log (1 + (d - 1) x) - (d / 2 - 1) log (1 + d x)` (Krzakala–Zdeborová, Exercise 6.3 (c)).

## Main results

* `Finpartition.Pairing.tendsto_sum_matchingPartition_div_graph`: the limit of the probability that
  a vertex is not covered;
* `Finpartition.Pairing.tendsto_sum_deriv_log_matchingPartition_graph_div`: the limit of the density
  of matched edges;
* `Finpartition.Pairing.tendsto_sum_log_matchingPartition_graph_div`: the limit of the free entropy;
* `SimpleGraph.tendsto_sum_isRegularOfDegree_matchingPartition_div`,
  `SimpleGraph.tendsto_sum_isRegularOfDegree_deriv_log_matchingPartition_div`,
  `SimpleGraph.tendsto_sum_isRegularOfDegree_log_matchingPartition_div`: the same limits for uniform
  random regular graphs.
-/

@[expose] public section

open Finset Filter Real SimpleGraph
open scoped Topology

namespace Finpartition.Pairing

variable {I : Type*} {l : Filter I} {V H : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- **Monomers on random regular graphs**: for `d`-regular configuration models, `d ≥ 1`, with
`n → ∞` vertices and fugacity `x (1 + (d - 1) x)`, the probability that a vertex is not covered, on
average over the vertices and over sets `S i` of pairings of density at least `c > 0`, tends to
`(1 + d x)⁻¹`. -/
theorem tendsto_sum_matchingPartition_div_graph (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (∑ P ∈ S i, ∑ v,
          (graph (vert i) P).matchingPartition {v} (x * (1 + ((d : ℝ) - 1) * x)) /
            (graph (vert i) P).matchingPartition ∅ (x * (1 + ((d : ℝ) - 1) * x))) /
        (#(S i) * Fintype.card (V i)))
      l (𝓝 (1 + d * x)⁻¹) := by
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  rw [← hcast]
  set a : ℝ := ((d - 1 : ℕ) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hda : (d : ℝ) = a + 1 := by
    rw [hcast]
    ring
  set lam : ℝ := x * (1 + a * x) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg hx (by positivity)
  -- the two bounds on a tree-like ball both tend to the value on the regular tree
  set T : ℝ → ℝ := fun y => (1 + lam * (a * y))⁻¹ with hT
  have hbound (y : ℝ) (hy : 0 ≤ y) :
      Tendsto (fun n => (1 + lam * (d * T^[2 * n] y))⁻¹) atTop (𝓝 (1 + d * x)⁻¹) := by
    have h := tendsto_iterate_two_mul_inv_one_add ha0 hx hy
    have h1 : 0 < 1 + a * x := by positivity
    have hval : 1 + lam * (d * (1 + a * x)⁻¹) = 1 + d * x := by
      rw [hlam]
      field_simp
    rw [← hval]
    exact (((h.const_mul (d : ℝ)).const_mul lam).const_add 1).inv₀ (by rw [hval]; positivity)
  have hm : (1 + d * x)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
  refine tendsto_sum_sum_graph_div vert hd hd1 hn hH S hc hS
    (fun i G v => G.matchingPartition {v} lam / G.matchingPartition ∅ lam) (C := 1)
    (fun i P v => ?_) fun ε hε => ?_
  · have h : (graph (vert i) P).matchingPartition {v} lam /
        (graph (vert i) P).matchingPartition ∅ lam ∈ Set.Icc (0 : ℝ) 1 :=
      matchingPartition_insert_div_mem_Icc ∅ v hlam0
    exact abs_sub_le_iff.2 ⟨by linarith [h.2, hm.1], by linarith [h.1, hm.2]⟩
  obtain ⟨n, h0, h1⟩ := (((hbound 0 le_rfl).eventually
    (Metric.closedBall_mem_nhds _ hε)).and ((hbound 1 zero_le_one).eventually
    (Metric.closedBall_mem_nhds _ hε))).exists
  rw [Real.dist_eq, abs_sub_le_iff] at h0 h1
  refine ⟨2 * n, fun i G _ v _ htree hdeg => ?_⟩
  have hmem := G.matchingPartition_singleton_div_mem_Icc_of_isRegular hlam0 n v htree hdeg
  have hlo : (1 + lam * (d * T^[2 * n] 1))⁻¹ ≤
      G.matchingPartition {v} lam / G.matchingPartition ∅ lam := hmem.1
  have hhi : G.matchingPartition {v} lam / G.matchingPartition ∅ lam ≤
      (1 + lam * (d * T^[2 * n] 0))⁻¹ := hmem.2
  exact abs_sub_le_iff.2 ⟨by linarith [h0.1], by linarith [h1.2]⟩

/-- **The density of matched edges on random regular graphs** (Exercise 6.3 (c)): in the setting
of `tendsto_sum_matchingPartition_div_graph`, the expected number of edges of the matching,
`λ (log Z)' (λ)`, divided by `n` tends to `d x / (2 (1 + d x))`. -/
theorem tendsto_sum_deriv_log_matchingPartition_graph_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (∑ P ∈ S i, x * (1 + ((d : ℝ) - 1) * x) *
          deriv (fun y => log ((graph (vert i) P).matchingPartition ∅ y))
            (x * (1 + ((d : ℝ) - 1) * x))) /
        (#(S i) * Fintype.card (V i)))
      l (𝓝 (d * x / (2 * (1 + d * x)))) := by
  rcases hx.eq_or_lt with rfl | hx0
  · simpa using tendsto_const_nhds
  have ha0 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
  set lam : ℝ := x * (1 + ((d : ℝ) - 1) * x) with hlam
  have hlam0 : 0 < lam := mul_pos hx0 (by positivity)
  have h := ((tendsto_sum_matchingPartition_div_graph vert hd hd1 hn hH S hc hS hx).const_sub
    1).div_const 2
  have hval : (1 - (1 + d * x)⁻¹) / 2 = d * x / (2 * (1 + d * x)) := by
    have h1 : 0 < 1 + (d : ℝ) * x := by positivity
    field_simp
    ring
  rw [hval, ← hlam] at h
  refine h.congr' ?_
  filter_upwards [eventually_card_pos hn hH, hS] with i ⟨hN, hni⟩ hSi
  have hSpos : (0 : ℝ) < #(S i) := (mul_pos hc hN).trans_le hSi
  -- `2 λ (log Z)'` counts the covered vertices
  have hP (P : Pairing (univ : Finset (H i))) :
      lam * deriv (fun y => log ((graph (vert i) P).matchingPartition ∅ y)) lam =
        (∑ v, (1 - (graph (vert i) P).matchingPartition {v} lam /
          (graph (vert i) P).matchingPartition ∅ lam)) / 2 := by
    rw [(hasDerivAt_log_matchingPartition (G := graph (vert i) P) ∅ hlam0).deriv, compl_empty]
    simp only [insert_empty]
    have hl := hlam0.ne'
    field_simp
  simp only [hP, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp

private theorem hasDerivAt_mul_one_add_mul (a t : ℝ) :
    HasDerivAt (fun t => t * (1 + a * t)) (1 + 2 * a * t) t := by
  refine ((hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul a).const_add 1)).congr_deriv ?_
  simp only [id]
  ring

/-- **The free entropy of matchings on random regular graphs** (Exercise 6.3 (c)): for `d`-regular
configuration models, `d ≥ 1`, with `n → ∞` vertices, and pairings drawn uniformly from sets `S i`
of density at least `c > 0`, at fugacity `x (1 + (d - 1) x)`, `x ≥ 0`, `E[log Z] / n` tends to the
Bethe free entropy `(d / 2) log (1 + (d - 1) x) - (d / 2 - 1) log (1 + d x)`.

Informal proof: the derivative in `x` of the left side is the mean proportion of covered vertices
times `λ' / (2 λ)`, which tends to the derivative of the Bethe free entropy
(`tendsto_sum_matchingPartition_div_graph`, `Real.hasDerivAt_matchingBethePhi`).  Both sides vanish
at `x = 0`; integrate. -/
theorem tendsto_sum_log_matchingPartition_graph_div [l.IsCountablyGenerated]
    (vert : ∀ i, H i → V i) {d : ℕ} (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (∑ P ∈ S i,
          log ((graph (vert i) P).matchingPartition ∅ (x * (1 + ((d : ℝ) - 1) * x)))) /
        (#(S i) * Fintype.card (V i)))
      l (𝓝 (d / 2 * log (1 + (d - 1) * x) - (d / 2 - 1) * log (1 + d * x))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd1
  set a : ℝ := (d : ℝ) - 1 with ha
  have ha0 : 0 ≤ a := sub_nonneg.2 hd'
  set lam : ℝ → ℝ := fun t => t * (1 + a * t) with hlam
  have hlam' (t : ℝ) : HasDerivAt lam (1 + 2 * a * t) t := hasDerivAt_mul_one_add_mul a t
  have hlam0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ lam t := mul_nonneg ht (by positivity)
  set φ : ℝ → ℝ := fun t => d / 2 * log (1 + a * t) - (d / 2 - 1) * log (1 + d * t) with hφ
  have hφ' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt φ (deriv φ t) t := by
    have h1 : 1 + a * t ≠ 0 := by positivity
    have h2 : 1 + (d : ℝ) * t ≠ 0 := by positivity
    exact (by fun_prop (disch := assumption) : DifferentiableAt ℝ φ t).hasDerivAt
  -- free entropy and its derivative
  set Z : ∀ i, Pairing (univ : Finset (H i)) → ℝ → ℝ :=
    fun i P y => (graph (vert i) P).matchingPartition ∅ y with hZ
  set F : I → ℝ → ℝ := fun i t => (∑ P ∈ S i, log (Z i P (lam t))) /
    (#(S i) * Fintype.card (V i)) with hF
  set F' : I → ℝ → ℝ := fun i t =>
    (∑ P ∈ S i, deriv (fun y => log (Z i P y)) (lam t) * (1 + 2 * a * t)) /
      (#(S i) * Fintype.card (V i)) with hF'
  have hFd (i : I) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (F i) (F' i t) t :=
    (HasDerivAt.fun_sum fun P _ => (differentiableAt_log_matchingPartition
      (G := graph (vert i) P) ∅ (hlam0 t ht)).hasDerivAt.comp t (hlam' t)).div_const _
  have hpos (t : ℝ) (ht : 0 < t) : 0 < lam t := mul_pos ht (by positivity)
  have hbound (i : I) (t : ℝ) (ht : 0 < t) (htx : t ≤ x) :
      |F' i t| ≤ d / 2 * (1 + 2 * a * x) := by
    classical
    refine abs_sum_div_card_mul_le (Nat.cast_nonneg _) (by positivity) fun P _ => ?_
    have h := deriv_log_matchingPartition_mem_Icc (G := graph (vert i) P)
      (fun v => (degree_graph_le (vert i) P v).trans_eq (hd i v)) ∅ (hpos t ht)
    rw [compl_empty, card_univ] at h
    rw [abs_of_nonneg (mul_nonneg h.1 (by positivity)), ← mul_assoc]
    exact mul_le_mul h.2 (by gcongr) (by positivity) (by positivity)
  -- the derivative in `x` is the density of matched edges times `λ' / λ`
  have hlim (t : ℝ) (ht : 0 < t) : Tendsto (fun i => F' i t) l (𝓝 (deriv φ t)) := by
    rw [(hasDerivAt_matchingBethePhi hd' ht).deriv, mul_div_assoc]
    refine ((tendsto_sum_deriv_log_matchingPartition_graph_div vert hd hd1 hn hH S hc hS
      ht.le).mul_const _).congr fun i => ?_
    have hl : t * (1 + a * t) ≠ 0 := (hpos t ht).ne'
    simp only [hF', hZ, hlam, ← ha, ← mul_sum, ← sum_mul]
    rw [div_mul_div_comm, mul_comm _ (1 + 2 * a * t), mul_assoc,
      mul_comm (#(S i) * (Fintype.card (V i) : ℝ))]
    field_simp
  have hmem {t : ℝ} (ht : t ∈ Set.uIcc 0 x) : 0 ≤ t := (Set.uIcc_of_le hx ▸ ht).1
  have hint := tendsto_sub_of_tendsto_hasDerivAt (.of_forall fun i t ht => hFd i t (hmem ht))
    (fun t ht => hφ' t (hmem ht)) (intervalIntegrable_const (c := d / 2 * (1 + 2 * a * x)))
    (.of_forall fun i t ht => hbound i t (Set.uIoc_of_le hx ▸ ht).1 (Set.uIoc_of_le hx ▸ ht).2)
    fun t ht => hlim t (Set.uIoc_of_le hx ▸ ht).1
  -- both sides vanish at `0`
  simpa [hF, hZ, hlam, hφ] using hint

end Finpartition.Pairing

namespace SimpleGraph

variable {I : Type*} {l : Filter I} {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

open Classical in
/-- **Monomers on uniform random regular graphs**: the probability that a vertex is not covered,
averaged over the vertices and over all `d`-regular graphs on `n` vertices, tends to
`(1 + d x)⁻¹`. -/
theorem tendsto_sum_isRegularOfDegree_matchingPartition_div {d : ℕ} (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d, ∑ v,
          G.matchingPartition {v} (x * (1 + ((d : ℝ) - 1) * x)) /
            G.matchingPartition ∅ (x * (1 + ((d : ℝ) - 1) * x))) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
      l (𝓝 (1 + d * x)⁻¹) :=
  Finpartition.Pairing.tendsto_sum_isRegularOfDegree_div hd1 hn hev _ _ fun S c hc hS => by
    convert Finpartition.Pairing.tendsto_sum_matchingPartition_div_graph
      (fun i => (Prod.fst : V i × Fin d → V i))
      (fun i v => by rw [card_filter_univ_fst_eq, Fintype.card_fin]) hd1 hn
      (by simpa using hev) S hc hS hx using 8

open Classical in
/-- **The density of matched edges on uniform random regular graphs**: the average of
`λ (log Z)' (λ) / n` over all `d`-regular graphs on `n` vertices tends to
`d x / (2 (1 + d x))`. -/
theorem tendsto_sum_isRegularOfDegree_deriv_log_matchingPartition_div {d : ℕ} (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d,
          x * (1 + ((d : ℝ) - 1) * x) *
            deriv (fun y => log (G.matchingPartition ∅ y)) (x * (1 + ((d : ℝ) - 1) * x))) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
      l (𝓝 (d * x / (2 * (1 + d * x)))) :=
  Finpartition.Pairing.tendsto_sum_isRegularOfDegree_div hd1 hn hev _ _ fun S c hc hS => by
    convert Finpartition.Pairing.tendsto_sum_deriv_log_matchingPartition_graph_div
      (fun i => (Prod.fst : V i × Fin d → V i))
      (fun i v => by rw [card_filter_univ_fst_eq, Fintype.card_fin]) hd1 hn
      (by simpa using hev) S hc hS hx using 8

open Classical in
/-- **The free entropy of matchings on uniform random regular graphs** (Exercise 6.3 (c)): the
average of `log Z / n` over all `d`-regular graphs on `n` vertices tends to
`(d / 2) log (1 + (d - 1) x) - (d / 2 - 1) log (1 + d x)`. -/
theorem tendsto_sum_isRegularOfDegree_log_matchingPartition_div [l.IsCountablyGenerated] {d : ℕ}
    (hd1 : 1 ≤ d) (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d,
          log (G.matchingPartition ∅ (x * (1 + ((d : ℝ) - 1) * x)))) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
      l (𝓝 (d / 2 * log (1 + (d - 1) * x) - (d / 2 - 1) * log (1 + d * x))) :=
  Finpartition.Pairing.tendsto_sum_isRegularOfDegree_div hd1 hn hev _ _ fun S c hc hS => by
    convert Finpartition.Pairing.tendsto_sum_log_matchingPartition_graph_div
      (fun i => (Prod.fst : V i × Fin d → V i))
      (fun i v => by rw [card_filter_univ_fst_eq, Fintype.card_fin]) hd1 hn
      (by simpa using hev) S hc hS hx using 8

end SimpleGraph
