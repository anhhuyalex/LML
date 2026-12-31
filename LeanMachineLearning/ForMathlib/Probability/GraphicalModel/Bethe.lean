/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PairwiseTree
import LeanMachineLearning.ForMathlib.Probability.Moments.PositiveMoments
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ProdEdges

/-!
# Belief propagation fixed points of pairwise models on arbitrary graphs

Let `η` solve the belief propagation equations of a pairwise model on a finite graph, each up to a
constant `c i j`, and let `b i = bpProduct η i (N i)` and `b i j = η i j * Ψ i j * η j i` be the
unnormalized beliefs of the vertices and of the edges. Their masses `Z i` and `z i j` define the
**Bethe partition function** `∏ i, Z i / ∏ ij, z ij` (Krzakala–Zdeborová, Section 4.2.1).

## Main results

* `SimpleGraph.pairWeight_univ_mul_prod_bpProduct_pow_degree`: the weight of the model is
  proportional to `∏ i, b i * ∏ ij, b ij / (b i * b j)`; the messages cancel.
* `SimpleGraph.mul_lintegral_lintegral_bpEdge`: the vertex and edge beliefs are consistent.
* `SimpleGraph.prod_lintegral_bpProduct_le_of_correlation`: the Bethe partition function is at most
  `Z` when every edge belief is `β i * β j * (1 + r * f i * f j)` with `r ≥ 0` and all moments of
  the `f i` under the vertex beliefs `β i` are nonnegative.
* `SimpleGraph.prod_sum_bpProduct_le_of_attractive`: the case of binary spins with attractive
  interactions and magnetizations of one sign (Sudderth–Wainwright–Willsky 2007).
  With positive weights and messages the magnetizations may have any signs, see
  `SimpleGraph.prod_sum_bpProduct_le_of_attractive_of_pos` in `AttractiveBethe.lean`.
-/

@[expose] public section

open MeasureTheory Function Finset
open scoped ENNReal

/-- The two factors of a finite nonzero product are finite and nonzero. -/
theorem ENNReal.ne_zero_ne_top_of_mul_eq {a b c : ℝ≥0∞} (h : a * b = c) (h0 : c ≠ 0)
    (htop : c ≠ ∞) : (a ≠ 0 ∧ a ≠ ∞) ∧ b ≠ 0 ∧ b ≠ ∞ := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 (h.trans_ne h0)
  exact ⟨⟨ha, fun h' => htop (by rw [← h, h', ENNReal.top_mul hb])⟩,
    hb, fun h' => htop (by rw [← h, h', ENNReal.mul_top ha])⟩

/-- The normalized weights `f s / ∑ f` sum to `1`. -/
theorem ENNReal.sum_div_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} {Z : ℝ≥0∞}
    (hZ : Z = ∑ i ∈ s, f i) (h0 : Z ≠ 0) (htop : Z ≠ ∞) : ∑ i ∈ s, f i / Z = 1 := by
  rw [← ENNReal.sum_div, ← hZ, ENNReal.div_self h0 htop]

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section General

variable {X : V → Type*} [∀ i, MeasurableSpace (X i)] {ψ : ∀ i, X i → ℝ≥0∞}
  {Ψ : ∀ i j, X i → X j → ℝ≥0∞} {hΨ : ∀ i j s t, Ψ i j s t = Ψ j i t s}
  {μ : ∀ i, Measure (X i)} {η : ∀ i _ : V, X i → ℝ≥0∞} {c : V → V → ℝ≥0∞} {i j : V}

/-- At a fixed point, the belief of `i` is the message `i → j` times the message entering `i`
from `j`. -/
theorem bpProduct_neighborFinset_eq_mul (h : G.Adj i j) {s : X i}
    (hη : bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) s = c i j * η i j s) :
    bpProduct ψ Ψ μ η i (G.neighborFinset i) s =
      c i j * η i j s * ∫⁻ t, Ψ i j s t * η j i t ∂μ j := by
  rw [← insert_erase ((mem_neighborFinset ..).2 h), bpProduct_insert (notMem_erase _ _), hη]

/-- **The weight at a belief propagation fixed point**: the messages cancel, and
`W * ∏ i, b i ^ deg i` is a constant times `∏ i, b i * ∏ ij, b ij`. -/
theorem pairWeight_univ_mul_prod_bpProduct_pow_degree
    (hη : ∀ i j, G.Adj i j → ∀ s,
      bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) s = c i j * η i j s)
    (x : ∀ i, X i) :
    G.pairWeight ψ Ψ hΨ univ x *
        ∏ i, bpProduct ψ Ψ μ η i (G.neighborFinset i) (x i) ^ G.degree i =
      (∏ i, ∏ j ∈ G.neighborFinset i, c i j) *
        (∏ i, bpProduct ψ Ψ μ η i (G.neighborFinset i) (x i)) *
        ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => η i j (x i) * Ψ i j (x i) (x j) * η j i (x j),
          fun i j => by dsimp only; rw [hΨ i j]; ring⟩ e := by
  set M := fun i j => ∫⁻ t, Ψ i j (x i) t * η j i t ∂μ j with hM
  have hpow : ∏ i, bpProduct ψ Ψ μ η i (G.neighborFinset i) (x i) ^ G.degree i =
      (∏ i, ∏ j ∈ G.neighborFinset i, c i j) *
        (∏ i, ∏ j ∈ G.neighborFinset i, η i j (x i)) *
        ∏ i, ∏ j ∈ G.neighborFinset i, M i j := by
    simp only [← prod_mul_distrib, ← card_neighborFinset_eq_degree]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const]
    refine prod_congr rfl fun j hj => ?_
    have h := (mem_neighborFinset ..).1 hj
    exact bpProduct_neighborFinset_eq_mul h (hη i j h _)
  have hbel : ∏ i, bpProduct ψ Ψ μ η i (G.neighborFinset i) (x i) =
      (∏ i, ψ i (x i)) * ∏ i, ∏ j ∈ G.neighborFinset i, M i j := by
    rw [← prod_mul_distrib]
    rfl
  have hedge : ∏ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun i j => η i j (x i) * Ψ i j (x i) (x j) * η j i (x j),
        fun i j => by dsimp only; rw [hΨ i j]; ring⟩ e =
      (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => Ψ i j (x i) (x j), fun i j => hΨ i j _ _⟩ e) *
        ∏ i, ∏ j ∈ G.neighborFinset i, η i j (x i) := by
    rw [G.prod_prod_neighborFinset_eq_prod_edgeFinset fun i j => η i j (x i), ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    induction e with
    | _ a b =>
      simp only [Sym2.lift_mk]
      ring
  rw [pairWeight_univ, hpow, hbel, hedge]
  ring

/-- **Consistency of the beliefs**: `c i j * z ij = Z i`. -/
theorem mul_lintegral_lintegral_bpEdge [SigmaFinite (μ j)] (h : G.Adj i j)
    (hΨm : Measurable (uncurry (Ψ i j))) (hηi : Measurable (η i j)) (hηj : Measurable (η j i))
    (hη : ∀ s, bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) s = c i j * η i j s) :
    (∀ s, c i j * ∫⁻ t, η i j s * Ψ i j s t * η j i t ∂μ j =
        bpProduct ψ Ψ μ η i (G.neighborFinset i) s) ∧
      c i j * ∫⁻ s, ∫⁻ t, η i j s * Ψ i j s t * η j i t ∂μ j ∂μ i =
        ∫⁻ s, bpProduct ψ Ψ μ η i (G.neighborFinset i) s ∂μ i := by
  have h1 : ∀ s, c i j * ∫⁻ t, η i j s * Ψ i j s t * η j i t ∂μ j =
      bpProduct ψ Ψ μ η i (G.neighborFinset i) s := fun s => by
    have hm : Measurable fun t => Ψ i j s t * η j i t := hΨm.of_uncurry_left.mul hηj
    simp only [mul_assoc (η i j s)]
    rw [lintegral_const_mul _ hm, bpProduct_neighborFinset_eq_mul h (hη s), mul_assoc]
  refine ⟨h1, ?_⟩
  have hm : Measurable fun s => ∫⁻ t, η i j s * Ψ i j s t * η j i t ∂μ j :=
    Measurable.lintegral_prod_right' (f := fun p : X i × X j =>
      η i j p.1 * Ψ i j p.1 p.2 * η j i p.2)
      (((hηi.comp measurable_fst).mul hΨm).mul (hηj.comp measurable_snd))
  rw [← lintegral_const_mul _ hm]
  exact lintegral_congr h1

omit [DecidableEq V] in
/-- **The product of edge weights of the form `z ij * (β i * β j) * q ij`** is
`(∏ ij, z ij) * (∏ i, β i ^ deg i) * ∏ ij, q ij`. -/
private theorem prod_edgeFinset_lift_eq {β : V → ℝ≥0∞} {z q : Sym2 V → ℝ≥0∞} {w : V → V → ℝ≥0∞}
    (hw : ∀ i j, w i j = w j i)
    (h : ∀ i j, G.Adj i j → w i j = z s(i, j) * (β i * β j) * q s(i, j)) :
    ∏ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e =
      (∏ e ∈ G.edgeFinset, z e) * (∏ i, β i ^ G.degree i) * ∏ e ∈ G.edgeFinset, q e := by
  have hβ : ∏ i, β i ^ G.degree i =
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => β i * β j, fun _ _ => mul_comm _ _⟩ e := by
    rw [← G.prod_prod_neighborFinset_eq_prod_edgeFinset fun i _ => β i]
    exact prod_congr rfl fun i _ => by rw [prod_const, card_neighborFinset_eq_degree]
  rw [hβ, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e he => ?_
  induction e with
  | _ i j => exact h i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))

omit [DecidableEq V] in
/-- **Cancellation at a fixed point**, pointwise: let `c i j * z ij = Z i`, let the weight `W`
satisfy
`W * ∏ i, b i ^ deg i = (∏ c) * ∏ i, b i * ∏ ij, t ij`, and let
`∏ ij, t ij = (∏ ij, z ij) * (∏ i, (b i / Z i) ^ deg i) * g`.  Then
`(∏ i, Z i) * ((∏ i, b i / Z i) * g) ≤ W * ∏ ij, z ij`. -/
private theorem prod_mul_prod_div_mul_le {c : V → V → ℝ≥0∞} {Z b : V → ℝ≥0∞} {z t : Sym2 V → ℝ≥0∞}
    {W g : ℝ≥0∞} (hZz : ∀ i j, G.Adj i j → c i j * z s(i, j) = Z i) (h0 : ∀ i, Z i ≠ 0)
    (htop : ∀ i, Z i ≠ ∞) (hz0 : ∀ e ∈ G.edgeFinset, z e ≠ 0 ∧ z e ≠ ∞) (hb : ∀ i, b i ≠ ∞)
    (hrep : W * ∏ i, b i ^ G.degree i =
      (∏ i, ∏ j ∈ G.neighborFinset i, c i j) * (∏ i, b i) * ∏ e ∈ G.edgeFinset, t e)
    (ht : ∏ e ∈ G.edgeFinset, t e =
      (∏ e ∈ G.edgeFinset, z e) * (∏ i, (b i / Z i) ^ G.degree i) * g) :
    (∏ i, Z i) * ((∏ i, b i / Z i) * g) ≤ W * ∏ e ∈ G.edgeFinset, z e := by
  by_cases hdeg : ∏ i, (b i / Z i) ^ G.degree i = 0
  · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 hdeg
    rw [prod_eq_zero (f := fun i => b i / Z i) (mem_univ i) (pow_eq_zero_iff'.1 hi).1]
    simp
  set C := ∏ i, ∏ j ∈ G.neighborFinset i, c i j with hC
  set P := ∏ e ∈ G.edgeFinset, z e with hP
  set B := ∏ i, (b i / Z i) ^ G.degree i with hB
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun e he => (hz0 e he).1
  have hPt : P ≠ ∞ := ENNReal.prod_ne_top fun e he => (hz0 e he).2
  have hBt : B ≠ ∞ := ENNReal.prod_ne_top fun i _ =>
    ENNReal.pow_ne_top (ENNReal.div_ne_top (hb i) (h0 i))
  have hZdeg : ∏ i, Z i ^ G.degree i = C * P ^ 2 := by
    rw [hP, ← G.prod_prod_neighborFinset_sym2 z, hC, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← card_neighborFinset_eq_degree, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j hj => (hZz i j ((mem_neighborFinset ..).1 hj)).symm
  have hbel (i : V) : b i = Z i * (b i / Z i) := (ENNReal.mul_div_cancel (h0 i) (htop i)).symm
  obtain ⟨⟨hC0, hCt⟩, -⟩ := ENNReal.ne_zero_ne_top_of_mul_eq hZdeg.symm
    (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i))
    (ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top (htop i))
  have hbpow : ∏ i, b i ^ G.degree i = C * P ^ 2 * B := by
    rw [← hZdeg, hB, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← mul_pow, ← hbel]
  have hb1 : ∏ i, b i = (∏ i, Z i) * ∏ i, b i / Z i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => hbel i
  rw [hbpow, ht, hb1] at hrep
  have hcancel : C * P * B * (W * P) = C * P * B * ((∏ i, Z i) * ((∏ i, b i / Z i) * g)) := by
    calc _ = W * (C * P ^ 2 * B) := by ring
      _ = _ := hrep
      _ = _ := by ring
  exact ((ENNReal.mul_right_inj (mul_ne_zero (mul_ne_zero hC0 hP0) hdeg)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt hPt) hBt)).1 hcancel).symm.le

/-- **One correlation parameter per edge.** Let the symmetric edge weights `w i j` normalized by
`z ij` be `β i * β j * (1 + r * f i * f j)` with some `r ≥ 0` for every ordered pair of neighbours.
Then `r` can be chosen for the unordered edges, and `f i * f j` is written as a product over all
vertices, with the exponent `1` at the ends of the edge and `0` elsewhere. -/
private theorem exists_edge_correlation {X : V → Type*} {w : ∀ i j, X i → X j → ℝ≥0∞}
    (hw : ∀ i j s t, w i j s t = w j i t s) {β : ∀ i, X i → ℝ≥0∞} {f : ∀ i, X i → ℝ}
    {z : Sym2 V → ℝ≥0∞} (hz : ∀ e ∈ G.edgeFinset, z e ≠ 0 ∧ z e ≠ ∞)
    (h : ∀ i j, G.Adj i j → ∃ r : ℝ, 0 ≤ r ∧ ∀ s t, 0 ≤ 1 + r * (f i s * f j t) ∧
      w i j s t / z s(i, j) = β i s * β j t * ENNReal.ofReal (1 + r * (f i s * f j t))) :
    ∃ r : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ r e) ∧
      (∀ x : ∀ i, X i, ∀ e ∈ G.edgeFinset,
        0 ≤ 1 + r e * ∏ k, f k (x k) ^ (if k ∈ e then 1 else 0)) ∧
      ∀ i j, G.Adj i j → ∀ x : ∀ i, X i,
        w i j (x i) (x j) = z s(i, j) * (β i (x i) * β j (x j)) * ENNReal.ofReal
          (1 + r s(i, j) * ∏ k, f k (x k) ^ (if k ∈ s(i, j) then 1 else 0)) := by
  have hr : ∀ e ∈ G.edgeFinset, ∃ r : ℝ, 0 ≤ r ∧ ∀ i j, s(i, j) = e → ∀ s t,
      0 ≤ 1 + r * (f i s * f j t) ∧ w i j s t / z e =
        β i s * β j t * ENNReal.ofReal (1 + r * (f i s * f j t)) := by
    intro e he
    induction e with
    | _ a a' =>
      obtain ⟨r, hr0, hr⟩ := h a a' (G.mem_edgeSet.1 (mem_edgeFinset.1 he))
      refine ⟨r, hr0, fun i j hij s t => ?_⟩
      rcases Sym2.eq_iff.1 hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr s t
      · rw [mul_comm (f i s), mul_comm (β i s), hw]
        exact hr t s
  choose! r hr0 hr using hr
  have hprod (i j : V) (h : G.Adj i j) (x : ∀ i, X i) :
      ∏ k, f k (x k) ^ (if k ∈ s(i, j) then 1 else 0) = f i (x i) * f j (x j) := by
    simp only [pow_ite, pow_one, pow_zero, prod_ite, prod_const_one, mul_one]
    rw [show univ.filter (· ∈ s(i, j)) = {i, j} by ext; simp, prod_pair h.ne]
  refine ⟨r, hr0, fun x e he => ?_, fun i j h x => ?_⟩
  · induction e with
    | _ i j =>
      rw [hprod i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))]
      exact (hr _ he i j rfl (x i) (x j)).1
  have he := mem_edgeFinset.2 (G.mem_edgeSet.2 h)
  have h2 := (hr _ he i j rfl (x i) (x j)).2
  rw [hprod i j h]
  rw [eq_comm, ENNReal.eq_div_iff (hz _ he).1 (hz _ he).2] at h2
  rw [← h2]
  ring

/-- **Belief propagation is a lower bound** when the edge beliefs are positively correlated: if
each normalized edge belief is `β i * β j * (1 + r * f i * f j)` with `r ≥ 0`, where the `β i` are
the normalized vertex beliefs and all moments of `f i` under `β i` are nonnegative, then the Bethe
partition function `∏ i, Z i / ∏ ij, z ij` is at most the partition function. -/
theorem prod_lintegral_bpProduct_le_of_correlation [∀ i, SigmaFinite (μ i)]
    (hψ : ∀ i, Measurable (ψ i)) (hΨm : ∀ i j, Measurable (uncurry (Ψ i j)))
    (hηm : ∀ i j, Measurable (η i j))
    (hη : ∀ i j, G.Adj i j → ∀ s,
      bpProduct ψ Ψ μ η i ((G.neighborFinset i).erase j) s = c i j * η i j s)
    {Z : V → ℝ≥0∞} (hZ : ∀ i, Z i = ∫⁻ s, bpProduct ψ Ψ μ η i (G.neighborFinset i) s ∂μ i)
    (h0 : ∀ i, Z i ≠ 0) (htop : ∀ i, Z i ≠ ∞) {z : Sym2 V → ℝ≥0∞}
    (hz : ∀ i j, G.Adj i j →
      z s(i, j) = ∫⁻ s, ∫⁻ t, η i j s * Ψ i j s t * η j i t ∂μ j ∂μ i)
    {f : ∀ i, X i → ℝ} (hfm : ∀ i, Measurable (f i))
    (hfi : ∀ i (k : ℕ), Integrable (fun s => f i s ^ k)
      ((μ i).withDensity fun s => bpProduct ψ Ψ μ η i (G.neighborFinset i) s / Z i))
    (hf0 : ∀ i (k : ℕ), 0 ≤ ∫ s, f i s ^ k
      ∂(μ i).withDensity fun s => bpProduct ψ Ψ μ η i (G.neighborFinset i) s / Z i)
    (hcorr : ∀ i j, G.Adj i j → ∃ r : ℝ, 0 ≤ r ∧ ∀ s t, 0 ≤ 1 + r * (f i s * f j t) ∧
      η i j s * Ψ i j s t * η j i t / z s(i, j) =
        bpProduct ψ Ψ μ η i (G.neighborFinset i) s / Z i *
          (bpProduct ψ Ψ μ η j (G.neighborFinset j) t / Z j) *
          ENNReal.ofReal (1 + r * (f i s * f j t))) :
    ∏ i, Z i ≤
      (∫⁻ x, G.pairWeight ψ Ψ hΨ univ x ∂Measure.pi μ) * ∏ e ∈ G.edgeFinset, z e := by
  obtain ⟨b, hb⟩ : ∃ b : ∀ i, X i → ℝ≥0∞,
      ∀ i, bpProduct ψ Ψ μ η i (G.neighborFinset i) = b i := ⟨_, fun _ => rfl⟩
  have hbm : ∀ i, Measurable (b i) := fun i => hb i ▸ measurable_bpProduct hψ hΨm hηm i _
  have hrep := pairWeight_univ_mul_prod_bpProduct_pow_degree (hΨ := hΨ) hη
  have hZz : ∀ i j, G.Adj i j → c i j * z s(i, j) = Z i := fun i j h => by
    rw [hz i j h, hZ]
    exact (mul_lintegral_lintegral_bpEdge h (hΨm i j) (hηm i j) (hηm j i) (hη i j h)).2
  simp only [hb] at hZ hfi hf0 hcorr hrep
  -- the normalized vertex beliefs are probability densities
  have hβm : ∀ i, Measurable fun s => b i s / Z i := fun i => (hbm i).div_const _
  have : ∀ i, IsProbabilityMeasure ((μ i).withDensity fun s => b i s / Z i) := fun i => ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hbm i), ← hZ, ENNReal.mul_inv_cancel (h0 i) (htop i)]⟩
  have hz0 : ∀ e ∈ G.edgeFinset, z e ≠ 0 ∧ z e ≠ ∞ := fun e he => by
    induction e with
    | _ i j =>
      exact (ENNReal.ne_zero_ne_top_of_mul_eq (hZz i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he)))
        (h0 i) (htop i)).2
  obtain ⟨r, hr0, hfactor, hr⟩ := exists_edge_correlation (G := G) (w := fun i j s t =>
    η i j s * Ψ i j s t * η j i t) (β := fun i s => b i s / Z i)
    (fun i j s t => by rw [hΨ i j]; ring) hz0 hcorr
  set g := fun x : ∀ i, X i =>
    ∏ e ∈ G.edgeFinset, (1 + r e * ∏ k, f k (x k) ^ (if k ∈ e then 1 else 0)) with hg
  have hgm : Measurable g := by fun_prop
  -- the lower bound `1 ≤ ∫ ∏ i, β i * g`
  have hone : 1 ≤ ∫⁻ x, (∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x) ∂Measure.pi μ :=
    one_le_lintegral_pi_prod_mul_ofReal_prod_one_add hβm hfm hfi hf0 hr0 _ hfactor
  have hfin : ∀ᵐ x ∂Measure.pi μ, ∀ i, b i (x i) < ∞ := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval μ i).ae (ae_lt_top (hbm i) (hZ i ▸ htop i))
  have hkey : ∀ᵐ x ∂Measure.pi μ,
      (∏ i, Z i) * ((∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x)) ≤
        G.pairWeight ψ Ψ hΨ univ x * ∏ e ∈ G.edgeFinset, z e := by
    filter_upwards [hfin] with x hx
    refine prod_mul_prod_div_mul_le hZz h0 htop hz0 (fun i => (hx i).ne) (hrep x) ?_
    rw [hg, ENNReal.ofReal_prod_of_nonneg (hfactor x)]
    exact prod_edgeFinset_lift_eq _ fun i j h => hr i j h x
  have hm : Measurable fun x : ∀ i, X i => (∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x) :=
    (Finset.measurable_prod _ fun i _ => (hβm i).comp (measurable_pi_apply i)).mul
      hgm.ennreal_ofReal
  refine (mul_one _).symm.trans_le ((mul_le_mul_right hone _).trans ?_)
  rw [← lintegral_const_mul _ hm, ← lintegral_mul_const _ (measurable_pairWeight hψ hΨm _)]
  exact lintegral_mono_ae hkey

end General

section Binary

variable {ψ : V → ℤˣ → ℝ≥0∞} {Ψ : V → V → ℤˣ → ℤˣ → ℝ≥0∞}
  {hΨ : ∀ i j s t, Ψ i j s t = Ψ j i t s} {η : V → V → ℤˣ → ℝ≥0∞} {c : V → V → ℝ≥0∞}

/-- **The normalized belief of an edge** has the normalized beliefs of its ends as marginals, at a
fixed point with finite nonzero vertex masses; the edge mass is then finite and nonzero. -/
theorem sum_bpEdge_div_eq_bpProduct_div
    (hη : ∀ i j, G.Adj i j → ∀ s, bpProduct ψ Ψ (fun _ => Measure.count) η i
      ((G.neighborFinset i).erase j) s = c i j * η i j s)
    (hΨ : ∀ i j s t, Ψ i j s t = Ψ j i t s) {Z : V → ℝ≥0∞} (hZ : ∀ i, Z i =
      ∑ s, bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s)
    (h0 : ∀ i, Z i ≠ 0) (htop : ∀ i, Z i ≠ ∞) {z : Sym2 V → ℝ≥0∞}
    (hz : ∀ i j, G.Adj i j → z s(i, j) = ∑ s, ∑ t, η i j s * Ψ i j s t * η j i t)
    {i j : V} (h : G.Adj i j) :
    z s(i, j) ≠ 0 ∧ z s(i, j) ≠ ∞ ∧ c i j * z s(i, j) = Z i ∧
      (∀ s, ∑ t, η i j s * Ψ i j s t * η j i t / z s(i, j) =
        bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s / Z i) ∧
      ∀ t, ∑ s, η i j s * Ψ i j s t * η j i t / z s(i, j) =
        bpProduct ψ Ψ (fun _ => Measure.count) η j (G.neighborFinset j) t / Z j := by
  have hcount := lintegral_count_fintype (α := ℤˣ)
  have key : ∀ i j, G.Adj i j → z s(i, j) ≠ 0 ∧ z s(i, j) ≠ ∞ ∧ c i j * z s(i, j) = Z i ∧
      ∀ s, ∑ t, η i j s * Ψ i j s t * η j i t / z s(i, j) =
        bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s / Z i := fun i j h => by
    have hb := mul_lintegral_lintegral_bpEdge (ψ := ψ) (Ψ := Ψ) (η := η) (c := c)
      (μ := fun _ => Measure.count) h
      (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _) (hη i j h)
    simp only [hcount] at hb
    rw [← hz i j h, ← hZ] at hb
    obtain ⟨⟨hc0, hct⟩, hz0, hzt⟩ := ENNReal.ne_zero_ne_top_of_mul_eq hb.2 (h0 i) (htop i)
    refine ⟨hz0, hzt, hb.2, fun s => ?_⟩
    simp only [div_eq_mul_inv, ← sum_mul]
    simp only [← div_eq_mul_inv]
    rw [← hb.1 s, ← hb.2, ENNReal.mul_div_mul_left _ _ hc0 hct]
  obtain ⟨hz0, hzt, hcz, hrow⟩ := key i j h
  refine ⟨hz0, hzt, hcz, hrow, fun t => ?_⟩
  rw [← (key j i h.symm).2.2.2 t, Sym2.eq_swap (a := j)]
  refine sum_congr rfl fun s _ => ?_
  rw [hΨ j i]
  ring_nf

/-- **Belief propagation is a lower bound for attractive binary models** (Sudderth, Wainwright and
Willsky 2007): for spins in `ℤˣ`, interactions with `Ψ 1 (-1) * Ψ (-1) 1 ≤ Ψ 1 1 * Ψ (-1) (-1)`
and a fixed point whose magnetizations all have the same sign, the Bethe partition function
`∏ i, Z i / ∏ ij, z ij` is at most the partition function. The graph is arbitrary. -/
theorem prod_sum_bpProduct_le_of_attractive
    (hη : ∀ i j, G.Adj i j → ∀ s, bpProduct ψ Ψ (fun _ => Measure.count) η i
      ((G.neighborFinset i).erase j) s = c i j * η i j s)
    (hatt : ∀ i j, G.Adj i j → Ψ i j 1 (-1) * Ψ i j (-1) 1 ≤ Ψ i j 1 1 * Ψ i j (-1) (-1))
    (hmag : (∀ i, bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) (-1) ≤
        bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) 1) ∨
      ∀ i, bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) 1 ≤
        bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) (-1))
    {Z : V → ℝ≥0∞} (hZ : ∀ i, Z i =
      ∑ s, bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s)
    (h0 : ∀ i, Z i ≠ 0) (htop : ∀ i, Z i ≠ ∞) {z : Sym2 V → ℝ≥0∞}
    (hz : ∀ i j, G.Adj i j → z s(i, j) = ∑ s, ∑ t, η i j s * Ψ i j s t * η j i t) :
    ∏ i, Z i ≤ (∑ x, G.pairWeight ψ Ψ hΨ univ x) * ∏ e ∈ G.edgeFinset, z e := by
  have hcount := lintegral_count_fintype (α := ℤˣ)
  have hedge := fun i j h =>
    sum_bpEdge_div_eq_bpProduct_div (i := i) (j := j) hη hΨ hZ h0 htop hz h
  obtain ⟨b, hb⟩ : ∃ b : V → ℤˣ → ℝ≥0∞, ∀ i,
      bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) = b i := ⟨_, fun _ => rfl⟩
  simp only [hb] at hmag hZ hedge
  have hβ1 : ∀ i, ∑ s, b i s / Z i = 1 := fun i =>
    ENNReal.sum_div_eq_one (hZ i) (h0 i) (htop i)
  have hβt : ∀ i s, b i s / Z i ≠ ∞ := fun i s =>
    ENNReal.sum_ne_top.1 ((hβ1 i).trans_ne ENNReal.one_ne_top) s (mem_univ s)
  set a := fun i s => (b i s / Z i).toReal with ha
  have ha1 : ∀ i, a i 1 + a i (-1) = 1 := fun i => by
    simp only [ha, ← ENNReal.toReal_add (hβt _ _) (hβt _ _)]
    rw [← sum_units_int (fun s => b i s / Z i), hβ1, ENNReal.toReal_one]
  set m := fun i => a i 1 - a i (-1) with hm
  -- the sign of the centred spin is chosen so that its moments are nonnegative
  obtain ⟨ε, hε, hmom⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      ∀ i (k : ℕ), 0 ≤ ∑ s : ℤˣ, a i s * (ε * ((s : ℝ) - m i)) ^ k := by
    have hle : ∀ (i : V) (s t : ℤˣ), b i s ≤ b i t → a i s ≤ a i t := fun i s t h =>
      ENNReal.toReal_mono (hβt i t) (by gcongr)
    exact exists_sign_forall_sum_units_mul_sub_pow_nonneg (fun _ _ => ENNReal.toReal_nonneg) ha1
      (hmag.imp (fun h i => hle i _ _ (h i)) fun h i => hle i _ _ (h i))
  have hfin : ∀ i, IsFiniteMeasure (Measure.count.withDensity fun s => b i s / Z i) := fun i =>
    isFiniteMeasure_withDensity (by rw [hcount, hβ1]; exact ENNReal.one_ne_top)
  have hint : ∀ i (g : ℤˣ → ℝ), ∫ s, g s ∂Measure.count.withDensity (fun s => b i s / Z i) =
      ∑ s, a i s * g s := fun i g => integral_count_withDensity_fintype (hβt i) g
  have key := prod_lintegral_bpProduct_le_of_correlation (G := G) (ψ := ψ) (Ψ := Ψ) (hΨ := hΨ)
    (μ := fun _ => Measure.count) (η := η) (c := c) (Z := Z) (z := z)
    (f := fun i (s : ℤˣ) => ε * ((s : ℝ) - m i)) (fun _ => measurable_of_finite _)
    (fun _ _ => measurable_of_finite _) (fun _ _ => measurable_of_finite _) hη
    (fun i => by simp only [hb, hcount, hZ]) h0 htop
    (fun i j h => by simp only [hcount, hz i j h])
    (fun _ => measurable_of_finite _) (fun i k => by simp only [hb]; exact .of_finite)
    (fun i k => by simp only [hb, hint]; exact hmom i k) ?_
  · rwa [Measure.pi_count, lintegral_count, tsum_fintype] at key
  intro i j h
  simp only [hb]
  obtain ⟨hz0, hzt, -, hrow', hcol'⟩ := hedge i j h
  set W := fun s t => η i j s * Ψ i j s t * η j i t with hW
  have hWt : ∀ s t, W s t ≠ ∞ := fun s t => ENNReal.sum_ne_top.1
    (ENNReal.sum_ne_top.1 ((hz i j h).symm.trans_ne hzt) s (mem_univ s)) t (mem_univ t)
  have hdet : W 1 (-1) * W (-1) 1 ≤ W 1 1 * W (-1) (-1) := by
    have h' := mul_le_mul_right (hatt i j h) (η i j 1 * η j i (-1) * (η i j (-1) * η j i 1))
    simp only [hW]
    convert h' using 1 <;> ring
  obtain ⟨r, hr0, hr⟩ := exists_nonneg_correlation_units_ennreal hz0 hWt hrow' hcol' (hβ1 i) hdet
  refine ⟨r, hr0, fun s t => ?_⟩
  rw [mul_mul_mul_comm, hε, one_mul]
  exact hr s t

end Binary

end SimpleGraph
