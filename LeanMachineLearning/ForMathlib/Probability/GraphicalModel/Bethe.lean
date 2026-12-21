/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.LogSupermodularBethe
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PairwiseTree
public import LeanMachineLearning.ForMathlib.Probability.Moments.PositiveMoments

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
* `SimpleGraph.prod_sum_bpProduct_le_of_attractive_of_pos`: with positive weights and messages the
  magnetizations may have any signs (Ruozzi 2012), by the graph covers bound
  `Finset.bethe_le_log_sum_prod`.
-/

@[expose] public section

open MeasureTheory Function Finset
open scoped ENNReal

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
  rw [pairWeight_apply, filter_true_of_mem fun e _ => by simp, hpow, hbel, hedge]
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
  have hz0 : ∀ e ∈ G.edgeFinset, z e ≠ 0 ∧ z e ≠ ∞ := by
    intro e he
    induction e with
    | _ i j =>
      have hij := hZz i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))
      refine ⟨fun h => h0 i (by rw [← hij, h, mul_zero]), fun h => htop i ?_⟩
      rw [← hij, h, ENNReal.mul_top fun hc => h0 i (by rw [← hij, hc, zero_mul])]
  have hr : ∀ e ∈ G.edgeFinset, ∃ r : ℝ, 0 ≤ r ∧ ∀ i j, s(i, j) = e → ∀ s t,
      0 ≤ 1 + r * (f i s * f j t) ∧ η i j s * Ψ i j s t * η j i t / z e =
        b i s / Z i * (b j t / Z j) * ENNReal.ofReal (1 + r * (f i s * f j t)) := by
    intro e he
    induction e with
    | _ a a' =>
      obtain ⟨r, hr0, hr⟩ := hcorr a a' (G.mem_edgeSet.1 (mem_edgeFinset.1 he))
      refine ⟨r, hr0, fun i j hij s t => ?_⟩
      rcases Sym2.eq_iff.1 hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr s t
      · obtain ⟨h1, h2⟩ := hr t s
        rw [mul_comm (f i s)]
        refine ⟨h1, ?_⟩
        rw [mul_comm (b i s / Z i), ← h2, hΨ i j s t]
        congr 1
        ring
  choose! r hr0 hr using hr
  set n : Sym2 V → V → ℕ := fun e k => if k ∈ e then 1 else 0 with hn
  set g := fun x : ∀ i, X i => ∏ e ∈ G.edgeFinset, (1 + r e * ∏ k, f k (x k) ^ n e k) with hg
  have hmono : ∀ i j, G.Adj i j → ∀ x : ∀ i, X i,
      ∏ k, f k (x k) ^ n s(i, j) k = f i (x i) * f j (x j) := fun i j h x => by
    simp only [hn, pow_ite, pow_one, pow_zero, prod_ite, prod_const_one, mul_one]
    rw [show univ.filter (· ∈ s(i, j)) = {i, j} by ext; simp, prod_pair h.ne]
  have hfactor : ∀ x : ∀ i, X i, ∀ e ∈ G.edgeFinset, 0 ≤ 1 + r e * ∏ k, f k (x k) ^ n e k := by
    intro x e he
    induction e with
    | _ i j =>
      rw [hmono i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))]
      exact (hr _ he i j rfl (x i) (x j)).1
  have hg0 : ∀ x, 0 ≤ g x := fun x => prod_nonneg (hfactor x)
  have hgm : Measurable g := by
    refine Finset.measurable_prod _ fun e _ => (Measurable.const_mul ?_ _).const_add _
    exact Finset.measurable_prod _ fun k _ => ((hfm k).comp (measurable_pi_apply k)).pow_const _
  -- the lower bound `1 ≤ ∫ ∏ i, β i * g`
  have hone : 1 ≤ ∫⁻ x, (∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x) ∂Measure.pi μ := by
    have h1 : 1 ≤ ∫ x, g x ∂Measure.pi fun i => (μ i).withDensity fun s => b i s / Z i :=
      one_le_integral_pi_prod_one_add_mul_prod_pow hfi hf0 hr0 n
    have h2 := ofReal_integral_eq_lintegral_ofReal
      (μ := Measure.pi fun i => (μ i).withDensity fun s => b i s / Z i)
      (integrable_pi_prod_one_add_mul_prod_pow (s := G.edgeFinset) (r := r) hfi n)
      (ae_of_all _ hg0)
    have hdens : (Measure.pi fun i => (μ i).withDensity fun s => b i s / Z i) =
        (Measure.pi μ).withDensity fun x => ∏ i, b i (x i) / Z i :=
      Measure.pi_withDensity_of_aemeasurable μ fun i => (hβm i).aemeasurable
    have hβpi : Measurable fun x : ∀ i, X i => ∏ i, b i (x i) / Z i :=
      Finset.measurable_prod _ fun i _ => (hβm i).comp (measurable_pi_apply i)
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h1
      _ = _ := h2
      _ = _ := by
        rw [hdens, lintegral_withDensity_eq_lintegral_mul _ hβpi hgm.ennreal_ofReal]
        rfl
  have hfin : ∀ᵐ x ∂Measure.pi μ, ∀ i, b i (x i) < ∞ := by
    rw [ae_all_iff]
    exact fun i => (Measure.quasiMeasurePreserving_eval μ i).ae
      (ae_lt_top (hbm i) (hZ i ▸ htop i))
  have hkey : ∀ᵐ x ∂Measure.pi μ,
      (∏ i, Z i) * ((∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x)) ≤
        G.pairWeight ψ Ψ hΨ univ x * ∏ e ∈ G.edgeFinset, z e := by
    filter_upwards [hfin] with x hx
    by_cases hdeg : ∏ i, (b i (x i) / Z i) ^ G.degree i = 0
    · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 hdeg
      rw [prod_eq_zero (f := fun i => b i (x i) / Z i) (mem_univ i) (pow_eq_zero_iff'.1 hi).1]
      simp
    set C := ∏ i, ∏ j ∈ G.neighborFinset i, c i j with hC
    set P := ∏ e ∈ G.edgeFinset, z e with hP
    set B := ∏ i, (b i (x i) / Z i) ^ G.degree i with hB
    have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun e he => (hz0 e he).1
    have hPt : P ≠ ∞ := ENNReal.prod_ne_top fun e he => (hz0 e he).2
    have hBt : B ≠ ∞ := ENNReal.prod_ne_top fun i _ =>
      ENNReal.pow_ne_top (ENNReal.div_ne_top (hx i).ne (h0 i))
    have hZdeg : ∏ i, Z i ^ G.degree i = C * (P * P) := by
      have hz2 : ∏ i, ∏ j ∈ G.neighborFinset i, z s(i, j) = P * P := by
        rw [G.prod_prod_neighborFinset_eq_prod_edgeFinset fun i j => z s(i, j), hP,
          ← prod_mul_distrib]
        refine prod_congr rfl fun e _ => ?_
        induction e with
        | _ i j => simp only [Sym2.lift_mk, Sym2.eq_swap (a := j)]
      rw [← hz2, hC, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← card_neighborFinset_eq_degree, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun j hj => (hZz i j ((mem_neighborFinset ..).1 hj)).symm
    have hedge : ∏ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun i j => η i j (x i) * Ψ i j (x i) (x j) * η j i (x j),
          fun i j => by dsimp only; rw [hΨ i j]; ring⟩ e =
        P * B * ENNReal.ofReal (g x) := by
      have hB' : B = ∏ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun i j => b i (x i) / Z i * (b j (x j) / Z j), fun _ _ => mul_comm _ _⟩ e := by
        rw [← G.prod_prod_neighborFinset_eq_prod_edgeFinset fun i _ => b i (x i) / Z i]
        exact prod_congr rfl fun i _ => by rw [prod_const, card_neighborFinset_eq_degree]
      rw [hP, hB', hg]
      simp only
      rw [ENNReal.ofReal_prod_of_nonneg (hfactor x), ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun e he => ?_
      induction e with
      | _ i j =>
        have h := (hr _ he i j rfl (x i) (x j)).2
        rw [eq_comm, ENNReal.eq_div_iff (hz0 _ he).1 (hz0 _ he).2, eq_comm] at h
        rw [Sym2.lift_mk, Sym2.lift_mk, hmono i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))]
        dsimp only
        rw [h]
        ring
    have hbel : ∀ i, b i (x i) = Z i * (b i (x i) / Z i) := fun i =>
      (ENNReal.mul_div_cancel (h0 i) (htop i)).symm
    have hZdeg0 : ∏ i, Z i ^ G.degree i ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)
    have hZdegt : ∏ i, Z i ^ G.degree i ≠ ∞ :=
      ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top (htop i)
    have hC0 : C ≠ 0 := fun h => hZdeg0 (by rw [hZdeg, h, zero_mul])
    have hCt : C ≠ ∞ := fun h => hZdegt (by
      rw [hZdeg, h, ENNReal.top_mul (mul_ne_zero hP0 hP0)])
    have hbpow : ∏ i, b i (x i) ^ G.degree i = C * (P * P) * B := by
      rw [← hZdeg, hB, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [← mul_pow, ← hbel]
    have hb1 : ∏ i, b i (x i) = (∏ i, Z i) * ∏ i, b i (x i) / Z i := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => hbel i
    have hrep' := hrep x
    rw [hbpow, hedge, hb1] at hrep'
    have hcancel : C * P * B * (G.pairWeight ψ Ψ hΨ univ x * P) =
        C * P * B * ((∏ i, Z i) * ((∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x))) := by
      calc _ = G.pairWeight ψ Ψ hΨ univ x * (C * (P * P) * B) := by ring
        _ = _ := hrep'
        _ = _ := by ring
    exact ((ENNReal.mul_right_inj (mul_ne_zero (mul_ne_zero hC0 hP0) hdeg)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt hPt) hBt)).1 hcancel).symm.le
  have hm : Measurable fun x : ∀ i, X i => (∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x) :=
    (Finset.measurable_prod _ fun i _ => (hβm i).comp (measurable_pi_apply i)).mul
      hgm.ennreal_ofReal
  calc ∏ i, Z i = (∏ i, Z i) * 1 := (mul_one _).symm
    _ ≤ (∏ i, Z i) * ∫⁻ x, (∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x) ∂Measure.pi μ := by
      gcongr
    _ = ∫⁻ x, (∏ i, Z i) * ((∏ i, b i (x i) / Z i) * ENNReal.ofReal (g x)) ∂Measure.pi μ :=
      (lintegral_const_mul _ hm).symm
    _ ≤ ∫⁻ x, G.pairWeight ψ Ψ hΨ univ x * ∏ e ∈ G.edgeFinset, z e ∂Measure.pi μ :=
      lintegral_mono_ae hkey
    _ = _ := lintegral_mul_const _ (measurable_pairWeight hψ hΨm _)

end General

section Binary

variable {ψ : V → ℤˣ → ℝ≥0∞} {Ψ : V → V → ℤˣ → ℤˣ → ℝ≥0∞}
  {hΨ : ∀ i j s t, Ψ i j s t = Ψ j i t s} {η : V → V → ℤˣ → ℝ≥0∞} {c : V → V → ℝ≥0∞}

/-- **The normalized belief of an edge** has the normalized beliefs of its ends as marginals. -/
private theorem bpEdge_marginals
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
  have hcount : ∀ g : ℤˣ → ℝ≥0∞, ∫⁻ s, g s ∂Measure.count = ∑ s, g s := fun g => by
    rw [lintegral_count, tsum_fintype]
  have key : ∀ i j, G.Adj i j → z s(i, j) ≠ 0 ∧ z s(i, j) ≠ ∞ ∧ c i j * z s(i, j) = Z i ∧
      ∀ s, ∑ t, η i j s * Ψ i j s t * η j i t / z s(i, j) =
        bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s / Z i := fun i j h => by
    have hb := mul_lintegral_lintegral_bpEdge (ψ := ψ) (Ψ := Ψ) (η := η) (c := c)
      (μ := fun _ => Measure.count) h
      (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _) (hη i j h)
    simp only [hcount] at hb
    rw [← hz i j h, ← hZ] at hb
    have hz0 : z s(i, j) ≠ 0 := fun h' => h0 i (by rw [← hb.2, h', mul_zero])
    have hc0 : c i j ≠ 0 := fun h' => h0 i (by rw [← hb.2, h', zero_mul])
    have hzt : z s(i, j) ≠ ∞ := fun h' => htop i (by rw [← hb.2, h', ENNReal.mul_top hc0])
    have hct : c i j ≠ ∞ := fun h' => htop i (by rw [← hb.2, h', ENNReal.top_mul hz0])
    refine ⟨hz0, hzt, hb.2, fun s => ?_⟩
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← hb.1 s, ← hb.2,
      ENNReal.mul_div_mul_left _ _ hc0 hct]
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
  have hcount : ∀ g : ℤˣ → ℝ≥0∞, ∫⁻ s, g s ∂Measure.count = ∑ s, g s := fun g => by
    rw [lintegral_count, tsum_fintype]
  have hedge := fun i j h =>
    bpEdge_marginals (i := i) (j := j) hη hΨ hZ h0 htop hz h
  obtain ⟨b, hb⟩ : ∃ b : V → ℤˣ → ℝ≥0∞, ∀ i,
      bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) = b i := ⟨_, fun _ => rfl⟩
  simp only [hb] at hmag hZ hedge
  have hβ1 : ∀ i, ∑ s, b i s / Z i = 1 := fun i => by
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← hZ, ENNReal.mul_inv_cancel (h0 i) (htop i)]
  have hβt : ∀ i s, b i s / Z i ≠ ∞ := fun i s => ENNReal.div_ne_top
    (ne_top_of_le_ne_top (htop i) (hZ i ▸ single_le_sum (fun _ _ => zero_le) (mem_univ s)))
    (h0 i)
  set a := fun i s => (b i s / Z i).toReal with ha
  have ha1 : ∀ i, a i 1 + a i (-1) = 1 := fun i => by
    rw [ha]
    simp only
    rw [← ENNReal.toReal_add (hβt _ _) (hβt _ _), ← sum_units_int (fun s => b i s / Z i), hβ1,
      ENNReal.toReal_one]
  set m := fun i => a i 1 - a i (-1) with hm
  -- the sign of the centred spin is chosen so that its moments are nonnegative
  obtain ⟨ε, hε, hmom⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      ∀ i (k : ℕ), 0 ≤ ∑ s : ℤˣ, a i s * (ε * ((s : ℝ) - m i)) ^ k := by
    have hle : ∀ (i : V) (s t : ℤˣ), b i s ≤ b i t → a i s ≤ a i t := fun i s t h =>
      ENNReal.toReal_mono (hβt i t) (by gcongr)
    have ha0 : ∀ i s, 0 ≤ a i s := fun i s => ENNReal.toReal_nonneg
    have hm' : ∀ i, a i (-1) = 1 - a i 1 := fun i => by linarith [ha1 i]
    rcases hmag with h | h
    · refine ⟨-1, by norm_num, fun i k => ?_⟩
      have h2 := mul_pow_add_mul_neg_pow_nonneg (ha0 i (-1)) (ha0 i 1)
        (mul_nonneg zero_le_two (ha0 i (-1))) (mul_le_mul_of_nonneg_left (hle i _ _ (h i))
          zero_le_two) (by ring : a i (-1) * (2 * a i 1) = a i 1 * (2 * a i (-1))) k
      rw [sum_units_int, add_comm]
      convert h2 using 4 <;>
        simp only [hm, hm', Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;> ring
    · refine ⟨1, one_mul 1, fun i k => ?_⟩
      have h2 := mul_pow_add_mul_neg_pow_nonneg (ha0 i 1) (ha0 i (-1))
        (mul_nonneg zero_le_two (ha0 i 1)) (mul_le_mul_of_nonneg_left (hle i _ _ (h i))
          zero_le_two) (by ring : a i 1 * (2 * a i (-1)) = a i (-1) * (2 * a i 1)) k
      rw [sum_units_int]
      convert h2 using 4 <;>
        simp only [hm, hm', Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;> ring
  have hfin : ∀ i, IsFiniteMeasure (Measure.count.withDensity fun s => b i s / Z i) := fun i =>
    isFiniteMeasure_withDensity (by rw [hcount, hβ1]; exact ENNReal.one_ne_top)
  have hint : ∀ i (g : ℤˣ → ℝ), ∫ s, g s ∂Measure.count.withDensity (fun s => b i s / Z i) =
      ∑ s, a i s * g s := fun i g => by
    rw [integral_fintype .of_finite]
    refine sum_congr rfl fun s _ => ?_
    rw [measureReal_def, withDensity_apply _ (measurableSet_singleton s), lintegral_singleton,
      Measure.count_singleton, mul_one, smul_eq_mul]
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
  have hsumW : ∑ s, ∑ t, W s t = z s(i, j) := (hz i j h).symm
  have hWt : ∀ s t, W s t ≠ ∞ := fun s t => ne_top_of_le_ne_top hzt (hsumW ▸
    (single_le_sum (f := fun t => W s t) (fun _ _ => zero_le) (mem_univ t)).trans
      (single_le_sum (f := fun s => ∑ t, W s t) (fun _ _ => zero_le) (mem_univ s)))
  have hpt : ∀ s t, W s t / z s(i, j) ≠ ∞ := fun s t => ENNReal.div_ne_top (hWt s t) hz0
  set p := fun s t => (W s t / z s(i, j)).toReal with hp
  have hrow : ∀ s, ∑ t, p s t = a i s := fun s => by
    rw [hp, ha]
    simp only
    rw [← ENNReal.toReal_sum fun t _ => hpt s t, hrow' s]
  have hcol : ∀ t, ∑ s, p s t = a j t := fun t => by
    rw [hp, ha]
    simp only
    rw [← ENNReal.toReal_sum fun s _ => hpt s t, hcol' t]
  have hdet : p 1 (-1) * p (-1) 1 ≤ p 1 1 * p (-1) (-1) := by
    have h' : W 1 (-1) * W (-1) 1 ≤ W 1 1 * W (-1) (-1) := by
      calc W 1 (-1) * W (-1) 1 = η i j 1 * η j i (-1) * (η i j (-1) * η j i 1) *
            (Ψ i j 1 (-1) * Ψ i j (-1) 1) := by rw [hW]; ring
        _ ≤ η i j 1 * η j i (-1) * (η i j (-1) * η j i 1) *
            (Ψ i j 1 1 * Ψ i j (-1) (-1)) := mul_le_mul' le_rfl (hatt i j h)
        _ = W 1 1 * W (-1) (-1) := by rw [hW]; ring
    have h'' := ENNReal.toReal_mono (ENNReal.mul_ne_top (hWt _ _) (hWt _ _)) h'
    simp only [ENNReal.toReal_mul] at h''
    simp only [hp, ENNReal.toReal_div, div_mul_div_comm]
    gcongr
  obtain ⟨r, hr0, hr⟩ := exists_nonneg_correlation_units (fun _ _ => ENNReal.toReal_nonneg)
    hrow hcol (ha1 i) hdet
  refine ⟨r, hr0, fun s t => ?_⟩
  have hf : ε * ((s : ℝ) - m i) * (ε * ((t : ℝ) - m j)) = ((s : ℝ) - m i) * ((t : ℝ) - m j) := by
    rw [mul_mul_mul_comm, hε, one_mul]
  rw [hf]
  refine ⟨(hr s t).1, ?_⟩
  change W s t / z s(i, j) = _
  rw [← ENNReal.ofReal_toReal (hpt s t), ← ENNReal.ofReal_toReal (hβt i s),
    ← ENNReal.ofReal_toReal (hβt j t), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact congrArg ENNReal.ofReal (hr s t).2

/-- A sum over the subsets of `{i}`, read as a sum over the spin at `i`. -/
private theorem sum_powerset_singleton_spin {M : Type*} [AddCommMonoid M] (i : V) (g : ℤˣ → M) :
    ∑ t ∈ ({i} : Finset V).powerset, g (if i ∈ t then 1 else -1) = ∑ s, g s := by
  rw [← insert_empty_eq, sum_powerset_insert (notMem_empty i), powerset_empty, sum_singleton,
    sum_singleton, sum_units_int, add_comm]
  simp

/-- A sum over the subsets of `{i, j}`, read as a sum over the spins at `i` and `j`. -/
private theorem sum_powerset_pair_spin {M : Type*} [AddCommMonoid M] {i j : V} (h : i ≠ j)
    (g : ℤˣ → ℤˣ → M) :
    ∑ t ∈ ({i, j} : Finset V).powerset, g (if i ∈ t then 1 else -1) (if j ∈ t then 1 else -1) =
      ∑ s, ∑ s', g s s' := by
  have hsub {t : Finset V} (ht : t ∈ ({j} : Finset V).powerset) : i ∉ t := fun hi =>
    h (mem_singleton.1 (mem_powerset.1 ht hi))
  rw [sum_powerset_insert (by simpa using h),
    sum_congr rfl fun t ht => by rw [ite_eq_right (hsub ht)],
    sum_powerset_singleton_spin j (g (-1)), add_comm, sum_units_int fun s => ∑ s', g s s']
  congr 1
  rw [← sum_powerset_singleton_spin j (g 1)]
  refine sum_congr rfl fun t _ => ?_
  simp [h.symm]

/-- **Belief propagation is a lower bound for attractive binary models, at every fixed point**
(Ruozzi 2012): for spins in `ℤˣ`, positive weights with
`Ψ 1 (-1) * Ψ (-1) 1 ≤ Ψ 1 1 * Ψ (-1) (-1)` and positive finite messages, the Bethe partition
function `∏ i, Z i / ∏ ij, z ij` is at most the partition function, whatever the signs of the
magnetizations. The graph is arbitrary.

Informal proof: the beliefs `β i` of the vertices and `p ij` of the edges are locally consistent, and
at a fixed point their Bethe functional is `∑ i, log Z i - ∑ ij, log z ij`, because
`ψ i s * β i s ^ (deg i - 1)` is `Z i * ∏ k ∈ N i, η i k s / z ik`.  The Bethe functional of any
locally consistent pseudomarginals is at most `log Z` (`Finset.bethe_le_log_sum_prod`). -/
theorem prod_sum_bpProduct_le_of_attractive_of_pos
    (hη : ∀ i j, G.Adj i j → ∀ s, bpProduct ψ Ψ (fun _ => Measure.count) η i
      ((G.neighborFinset i).erase j) s = c i j * η i j s)
    (hψ0 : ∀ i s, ψ i s ≠ 0 ∧ ψ i s ≠ ∞)
    (hΨ0 : ∀ i j, G.Adj i j → ∀ s t, Ψ i j s t ≠ 0 ∧ Ψ i j s t ≠ ∞)
    (hη0 : ∀ i j, G.Adj i j → ∀ s, η i j s ≠ 0 ∧ η i j s ≠ ∞)
    (hatt : ∀ i j, G.Adj i j → Ψ i j 1 (-1) * Ψ i j (-1) 1 ≤ Ψ i j 1 1 * Ψ i j (-1) (-1))
    {Z : V → ℝ≥0∞} (hZ : ∀ i, Z i =
      ∑ s, bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) s)
    {z : Sym2 V → ℝ≥0∞}
    (hz : ∀ i j, G.Adj i j → z s(i, j) = ∑ s, ∑ t, η i j s * Ψ i j s t * η j i t) :
    ∏ i, Z i ≤ (∑ x, G.pairWeight ψ Ψ hΨ univ x) * ∏ e ∈ G.edgeFinset, z e := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : V → ℤˣ → ℝ≥0∞, ∀ i,
      bpProduct ψ Ψ (fun _ => Measure.count) η i (G.neighborFinset i) = b i := ⟨_, fun _ => rfl⟩
  -- the beliefs are positive and finite
  have hbpos : ∀ i s, b i s ≠ 0 ∧ b i s ≠ ∞ := fun i s => by
    rw [← hb, bpProduct]
    have hM : ∀ k ∈ G.neighborFinset i, ∫⁻ t, Ψ i k s t * η k i t ∂Measure.count ≠ 0 ∧
        ∫⁻ t, Ψ i k s t * η k i t ∂Measure.count ≠ ∞ := fun k hk => by
      have hik := (mem_neighborFinset ..).1 hk
      rw [lintegral_count, tsum_fintype]
      refine ⟨fun h => ?_, ENNReal.sum_ne_top.2 fun t _ =>
        ENNReal.mul_ne_top (hΨ0 i k hik s t).2 (hη0 k i hik.symm t).2⟩
      exact mul_ne_zero (hΨ0 i k hik s 1).1 (hη0 k i hik.symm 1).1
        (sum_eq_zero_iff.1 h 1 (mem_univ _))
    exact ⟨mul_ne_zero (hψ0 i s).1 (prod_ne_zero_iff.2 fun k hk => (hM k hk).1),
      ENNReal.mul_ne_top (hψ0 i s).2 (ENNReal.prod_ne_top fun k hk => (hM k hk).2)⟩
  simp only [hb] at hZ
  have h0 : ∀ i, Z i ≠ 0 := fun i h =>
    (hbpos i 1).1 (sum_eq_zero_iff.1 (hZ i ▸ h) 1 (mem_univ _))
  have htop : ∀ i, Z i ≠ ∞ := fun i => hZ i ▸ ENNReal.sum_ne_top.2 fun s _ => (hbpos i s).2
  have hedge := fun i j h => bpEdge_marginals (i := i) (j := j) hη hΨ
    (fun i => by rw [hb, hZ]) h0 htop hz h
  simp only [hb] at hedge
  -- the normalized beliefs, as real numbers
  set β : V → ℤˣ → ℝ := fun i s => (b i s / Z i).toReal with hβ
  set p : V → V → ℤˣ → ℤˣ → ℝ :=
    fun i j s t => (η i j s * Ψ i j s t * η j i t / z s(i, j)).toReal with hp
  have hβ0 : ∀ i s, 0 < β i s := fun i s => ENNReal.toReal_pos
    (ENNReal.div_ne_zero.2 ⟨(hbpos i s).1, htop i⟩) (ENNReal.div_ne_top (hbpos i s).2 (h0 i))
  have hβ1 : ∀ i, ∑ s, β i s = 1 := fun i => by
    rw [hβ]
    simp only
    rw [← ENNReal.toReal_sum fun s _ => ENNReal.div_ne_top (hbpos i s).2 (h0 i)]
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← hZ, ENNReal.mul_inv_cancel (h0 i) (htop i), ENNReal.toReal_one]
  have hW : ∀ i j, G.Adj i j → ∀ s t, η i j s * Ψ i j s t * η j i t ≠ 0 ∧
      η i j s * Ψ i j s t * η j i t ≠ ∞ := fun i j h s t =>
    ⟨mul_ne_zero (mul_ne_zero (hη0 i j h s).1 (hΨ0 i j h s t).1) (hη0 j i h.symm t).1,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hη0 i j h s).2 (hΨ0 i j h s t).2)
        (hη0 j i h.symm t).2⟩
  have hp0 : ∀ i j, G.Adj i j → ∀ s t, 0 < p i j s t := fun i j h s t => ENNReal.toReal_pos
    (ENNReal.div_ne_zero.2 ⟨(hW i j h s t).1, (hedge i j h).2.1⟩)
    (ENNReal.div_ne_top (hW i j h s t).2 (hedge i j h).1)
  have hpt : ∀ i j, G.Adj i j → ∀ s t, η i j s * Ψ i j s t * η j i t / z s(i, j) ≠ ∞ :=
    fun i j h s t => ENNReal.div_ne_top (hW i j h s t).2 (hedge i j h).1
  have hrow : ∀ i j, G.Adj i j → ∀ s, ∑ t, p i j s t = β i s := fun i j h s => by
    rw [hp, hβ]
    simp only
    rw [← ENNReal.toReal_sum fun t _ => hpt i j h s t, (hedge i j h).2.2.2.1 s]
  have hcol : ∀ i j, G.Adj i j → ∀ t, ∑ s, p i j s t = β j t := fun i j h t => by
    rw [hp, hβ]
    simp only
    rw [← ENNReal.toReal_sum fun s _ => hpt i j h s t, (hedge i j h).2.2.2.2 t]
  -- the factor graph: one factor for each vertex and one for each edge
  set σ : Finset V → V → ℤˣ := fun t v => if v ∈ t then 1 else -1 with hσ
  set N : V ⊕ G.edgeFinset → Finset V := Sum.elim (fun i => {i}) fun e => e.1.toFinset with hN
  set f : V ⊕ G.edgeFinset → Finset V → ℝ := Sum.elim (fun i t => (ψ i (σ t i)).toReal) fun e t =>
    Sym2.lift ⟨fun i j => (Ψ i j (σ t i) (σ t j)).toReal, fun i j => by
      dsimp only
      rw [hΨ i j]⟩ e.1 with hf
  have hpsymm : ∀ i j s t, p i j s t = p j i t s := fun i j s t => by
    rw [hp]
    simp only
    rw [Sym2.eq_swap, hΨ i j]
    ring_nf
  set q : V ⊕ G.edgeFinset → Finset V → ℝ := Sum.elim (fun i t => β i (σ t i)) fun e t =>
    Sym2.lift ⟨fun i j => p i j (σ t i) (σ t j), fun i j => hpsymm i j _ _⟩ e.1 with hq
  -- every edge factor is the factor of two adjacent vertices
  have hedges : ∀ P : (e : G.edgeFinset) → Prop,
      (∀ i j (h : G.Adj i j), P ⟨s(i, j), mem_edgeFinset.2 h⟩) → ∀ e, P e := fun P h e => by
    obtain ⟨e, he⟩ := e
    induction e with
    | _ i j => exact h i j (G.mem_edgeSet.1 (mem_edgeFinset.1 he))
  have hf0 : ∀ a, ∀ t ⊆ N a, 0 < f a t := by
    rintro (i | e) t -
    · exact ENNReal.toReal_pos (hψ0 _ _).1 (hψ0 _ _).2
    · induction e using hedges with
      | _ i j h => exact ENNReal.toReal_pos (hΨ0 i j h _ _).1 (hΨ0 i j h _ _).2
  have hfsm : ∀ a, ∀ s ⊆ N a, ∀ t ⊆ N a, f a s * f a t ≤ f a (s ∪ t) * f a (s ∩ t) := by
    rintro (i | e) s hs t ht
    · simp only [hN, Sum.elim_inl] at hs ht
      rcases subset_singleton_iff.1 hs with rfl | rfl <;>
        rcases subset_singleton_iff.1 ht with rfl | rfl <;> simp [mul_comm]
    · induction e using hedges with
      | _ i j h =>
        have hatt' : (Ψ i j 1 (-1)).toReal * (Ψ i j (-1) 1).toReal ≤
            (Ψ i j 1 1).toReal * (Ψ i j (-1) (-1)).toReal := by
          rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hΨ0 i j h _ _).2 (hΨ0 i j h _ _).2)
            (hatt i j h)
        simp only [hf, hσ, Sum.elim_inr, Sym2.lift_mk, mem_union, mem_inter]
        by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> by_cases h3 : j ∈ s <;>
          by_cases h4 : j ∈ t <;> simp only [h1, h2, h3, h4, or_self, or_true, or_false,
            and_self, and_true, and_false, ite_true, ite_false] <;>
          first
          | exact le_rfl
          | exact (mul_comm _ _).le
          | exact hatt'
          | exact (mul_comm _ _).trans_le hatt'
  have hq0 : ∀ a, ∀ t ⊆ N a, 0 < q a t := by
    rintro (i | e) t -
    · exact hβ0 _ _
    · induction e using hedges with
      | _ i j h => exact hp0 i j h _ _
  have hsumN : ∀ i j (h : G.Adj i j) (g : ℤˣ → ℤˣ → ℝ),
      ∑ t ∈ (N (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩)).powerset, g (σ t i) (σ t j) =
        ∑ s, ∑ s', g s s' := fun i j h g => by
    rw [show N (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩) = {i, j} from Sym2.toFinset_mk_eq]
    exact sum_powerset_pair_spin h.ne g
  have hq1 : ∀ a, ∑ t ∈ (N a).powerset, q a t = 1 := by
    rintro (i | e)
    · exact (sum_powerset_singleton_spin i (β i)).trans (hβ1 i)
    · induction e using hedges with
      | _ i j h =>
        refine (hsumN i j h (p i j)).trans ?_
        simp only [hrow i j h, hβ1]
  have hmarg : ∀ a, ∀ v ∈ N a, ∑ t ∈ (N a).powerset with v ∈ t, q a t = β v 1 := by
    have hiff (t : Finset V) (v : V) : v ∈ t ↔ σ t v = 1 := by
      by_cases h : v ∈ t <;> simp [hσ, h, show (-1 : ℤˣ) ≠ 1 by decide]
    rintro (i | e) v hv
    · obtain rfl : v = i := mem_singleton.1 hv
      rw [sum_filter]
      simp only [hiff _ v]
      refine (sum_powerset_singleton_spin v fun s => if s = 1 then β v s else 0).trans ?_
      rw [Fintype.sum_ite_eq']
    · induction e using hedges with
      | _ i j h =>
        rw [sum_filter]
        rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hv) with rfl | rfl
        · simp only [hiff _ v]
          refine (hsumN v j h fun s s' => if s = 1 then p v j s s' else 0).trans ?_
          rw [sum_comm]
          simp only [Fintype.sum_ite_eq']
          exact hrow v j h 1
        · simp only [hiff _ v]
          refine (hsumN i v h fun s s' => if s' = 1 then p i v s s' else 0).trans ?_
          simp only [Fintype.sum_ite_eq']
          exact hcol i v h 1
  have hmem : ∀ i, β i 1 ∈ Set.Ioo (0 : ℝ) 1 := fun i => by
    have h := hβ1 i
    rw [sum_units_int] at h
    exact ⟨hβ0 i 1, by linarith [hβ0 i (-1)]⟩
  have key := bethe_le_log_sum_prod N f q (fun i => β i 1) hf0 hfsm hq0 hq1 hmarg hmem
  -- the Bethe functional at the fixed point
  set g : V → V → ℝ := fun i k =>
    (∑ s, β i s * Real.log (η i k s).toReal) - Real.log (z s(i, k)).toReal with hg
  have hvertex : ∀ i, (∑ s, (β i s * Real.log (ψ i s).toReal + Real.negMulLog (β i s))) +
      (1 - (#{a | i ∈ N a} : ℝ)) * Real.binEntropy (β i 1) =
      (∑ k ∈ G.neighborFinset i, g i k) + Real.log (Z i).toReal := fun i => by
    have hdeg : #{a | i ∈ N a} = G.degree i + 1 := by
      have h1 : #{a | i ∈ N a} = ∑ a : V ⊕ G.edgeFinset, if i ∈ N a then 1 else 0 := card_filter _ _
      have h2 : ∑ e : G.edgeFinset, (if i ∈ e.1.toFinset then 1 else 0) = G.degree i := by
        rw [sum_coe_sort G.edgeFinset fun e => if i ∈ e.toFinset then 1 else 0, ← card_filter,
          ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
        simp only [Sym2.mem_toFinset]
      rw [h1, Fintype.sum_sum_type, add_comm]
      simp only [hN, Sum.elim_inl, Sum.elim_inr, mem_singleton, Fintype.sum_ite_eq, h2]
    have hent : Real.binEntropy (β i 1) = ∑ s, Real.negMulLog (β i s) := by
      have h := hβ1 i
      rw [sum_units_int] at h
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sum_units_int,
        show 1 - β i 1 = β i (-1) by linarith]
    have hpoint : ∀ s, β i s * Real.log (ψ i s).toReal +
        (G.degree i : ℝ) * (β i s * Real.log (β i s)) - β i s * Real.log (β i s) =
        (∑ k ∈ G.neighborFinset i,
          (β i s * Real.log (η i k s).toReal - β i s * Real.log (z s(i, k)).toReal)) +
          β i s * Real.log (Z i).toReal := fun s => by
      have hc : ∀ k ∈ G.neighborFinset i, c i k ≠ 0 ∧ c i k ≠ ∞ := fun k hk => by
        have hik := (mem_neighborFinset ..).1 hk
        have h := (hedge i k hik).2.2.1
        refine ⟨fun h' => h0 i (by rw [← h, h', zero_mul]), fun h' => htop i ?_⟩
        rw [← h, h', ENNReal.top_mul (hedge i k hik).1]
      -- the fixed point equations of the messages leaving `i`
      have hprod : b i s ^ G.degree i * ψ i s =
          (∏ k ∈ G.neighborFinset i, c i k * η i k s) * b i s := by
        have h1 : b i s ^ G.degree i = (∏ k ∈ G.neighborFinset i, c i k * η i k s) *
            ∏ k ∈ G.neighborFinset i, ∫⁻ t, Ψ i k s t * η k i t ∂Measure.count := by
          rw [← card_neighborFinset_eq_degree, ← prod_const, ← prod_mul_distrib]
          refine prod_congr rfl fun k hk => ?_
          have hik := (mem_neighborFinset ..).1 hk
          rw [← hb]
          exact bpProduct_neighborFinset_eq_mul hik (hη i k hik s)
        rw [h1, mul_assoc, mul_comm (∏ k ∈ G.neighborFinset i, ∫⁻ t, _ ∂_), ← hb]
        rfl
      have hlog := congrArg (fun x : ℝ≥0∞ => Real.log x.toReal) hprod
      have hb' : (b i s).toReal ≠ 0 := (ENNReal.toReal_pos (hbpos i s).1 (hbpos i s).2).ne'
      have hcη : ∀ k ∈ G.neighborFinset i, (c i k).toReal ≠ 0 ∧ (η i k s).toReal ≠ 0 :=
        fun k hk => ⟨(ENNReal.toReal_pos (hc k hk).1 (hc k hk).2).ne',
          (ENNReal.toReal_pos (hη0 i k ((mem_neighborFinset ..).1 hk) s).1
            (hη0 i k ((mem_neighborFinset ..).1 hk) s).2).ne'⟩
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_prod] at hlog
      rw [Real.log_mul (pow_ne_zero _ hb') (ENNReal.toReal_pos (hψ0 i s).1 (hψ0 i s).2).ne',
        Real.log_mul (prod_ne_zero_iff.2 fun k hk => mul_ne_zero (hcη k hk).1 (hcη k hk).2) hb',
        Real.log_pow, Real.log_prod fun k hk => mul_ne_zero (hcη k hk).1 (hcη k hk).2] at hlog
      have hZ' : (Z i).toReal ≠ 0 := (ENNReal.toReal_pos (h0 i) (htop i)).ne'
      have hlogβ : Real.log (b i s).toReal = Real.log (β i s) + Real.log (Z i).toReal := by
        rw [← Real.log_mul (hβ0 i s).ne' hZ', hβ]
        simp only
        rw [ENNReal.toReal_div, div_mul_cancel₀ _ hZ']
      have hterm : ∀ k ∈ G.neighborFinset i, Real.log ((c i k).toReal * (η i k s).toReal) =
          (Real.log (η i k s).toReal - Real.log (z s(i, k)).toReal) + Real.log (Z i).toReal :=
        fun k hk => by
        have hik := (mem_neighborFinset ..).1 hk
        have hz' : (z s(i, k)).toReal ≠ 0 :=
          (ENNReal.toReal_pos (hedge i k hik).1 (hedge i k hik).2.1).ne'
        rw [← (hedge i k hik).2.2.1, ENNReal.toReal_mul, Real.log_mul (hcη k hk).1 (hcη k hk).2,
          Real.log_mul (hcη k hk).1 hz']
        ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_neighborFinset_eq_degree,
        nsmul_eq_mul, hlogβ] at hlog
      simp only [← mul_sub]
      rw [← mul_sum]
      linear_combination β i s * hlog
    have h := sum_congr (rfl : (univ : Finset ℤˣ) = univ) fun s _ => hpoint s
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm, ← sum_mul,
      hβ1, one_mul] at h
    have hgsum : ∑ k ∈ G.neighborFinset i, g i k = ∑ k ∈ G.neighborFinset i,
        ∑ s, (β i s * Real.log (η i k s).toReal - β i s * Real.log (z s(i, k)).toReal) :=
      sum_congr rfl fun k _ => by rw [hg, sum_sub_distrib, ← sum_mul, hβ1, one_mul]
    have hneg : ∑ s, Real.negMulLog (β i s) = -∑ s, β i s * Real.log (β i s) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun s _ => by rw [Real.negMulLog, neg_mul]
    rw [hgsum, sum_add_distrib, hent, hdeg, hneg]
    push_cast
    linear_combination h
  have hpair : ∀ i j (h : G.Adj i j),
      ∑ t ∈ (N (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩)).powerset,
        (q (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩) t *
            Real.log (f (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩) t) +
          Real.negMulLog (q (.inr ⟨s(i, j), mem_edgeFinset.2 h⟩) t)) =
      -Real.log (z s(i, j)).toReal - (g i j + g j i) := fun i j h => by
    refine (hsumN i j h fun s t => p i j s t * Real.log (Ψ i j s t).toReal +
      Real.negMulLog (p i j s t)).trans ?_
    have hpoint : ∀ s t, p i j s t * Real.log (Ψ i j s t).toReal + Real.negMulLog (p i j s t) =
        p i j s t * Real.log (z s(i, j)).toReal - p i j s t * Real.log (η i j s).toReal -
          p i j s t * Real.log (η j i t).toReal := fun s t => by
      have h1 := (ENNReal.toReal_pos (hη0 i j h s).1 (hη0 i j h s).2).ne'
      have h2 := (ENNReal.toReal_pos (hΨ0 i j h s t).1 (hΨ0 i j h s t).2).ne'
      have h3 := (ENNReal.toReal_pos (hη0 j i h.symm t).1 (hη0 j i h.symm t).2).ne'
      have h4 := (ENNReal.toReal_pos (hedge i j h).1 (hedge i j h).2.1).ne'
      have hlog : Real.log (p i j s t) = Real.log (η i j s).toReal +
          Real.log (Ψ i j s t).toReal + Real.log (η j i t).toReal -
          Real.log (z s(i, j)).toReal := by
        rw [← Real.log_mul h1 h2, ← Real.log_mul (mul_ne_zero h1 h2) h3,
          ← Real.log_div (mul_ne_zero (mul_ne_zero h1 h2) h3) h4, hp]
        simp only [ENNReal.toReal_div, ENNReal.toReal_mul]
      rw [Real.negMulLog, hlog]
      ring
    simp only [hpoint, sum_sub_distrib]
    have e1 : ∑ s, ∑ t, p i j s t * Real.log (z s(i, j)).toReal = Real.log (z s(i, j)).toReal := by
      simp only [← sum_mul, hrow i j h, hβ1, one_mul]
    have e2 : ∑ s, ∑ t, p i j s t * Real.log (η i j s).toReal =
        ∑ s, β i s * Real.log (η i j s).toReal := by
      simp only [← sum_mul, hrow i j h]
    have e3 : ∑ s, ∑ t, p i j s t * Real.log (η j i t).toReal =
        ∑ t, β j t * Real.log (η j i t).toReal := by
      rw [sum_comm]
      simp only [← sum_mul, hcol i j h]
    rw [e1, e2, e3, hg]
    simp only
    rw [Sym2.eq_swap (a := j)]
    ring
  have hfree : ∑ a, ∑ t ∈ (N a).powerset, (q a t * Real.log (f a t) + Real.negMulLog (q a t)) +
      ∑ i, (1 - (#{a | i ∈ N a} : ℝ)) * Real.binEntropy (β i 1) =
      ∑ i, Real.log (Z i).toReal - ∑ e ∈ G.edgeFinset, Real.log (z e).toReal := by
    have hE : ∑ e : G.edgeFinset, ∑ t ∈ (N (.inr e)).powerset,
        (q (.inr e) t * Real.log (f (.inr e) t) + Real.negMulLog (q (.inr e) t)) =
        -∑ e ∈ G.edgeFinset, Real.log (z e).toReal - ∑ i, ∑ k ∈ G.neighborFinset i, g i k := by
      rw [G.sum_sum_neighborFinset_eq_sum_edgeFinset g, ← sum_neg_distrib, ← sum_sub_distrib,
        ← sum_coe_sort G.edgeFinset]
      refine sum_congr rfl fun e _ => ?_
      induction e using hedges with
      | _ i j h => exact hpair i j h
    have hV : ∑ i, ∑ t ∈ (N (.inl i)).powerset,
        (q (.inl i) t * Real.log (f (.inl i) t) + Real.negMulLog (q (.inl i) t)) +
        ∑ i, (1 - (#{a | i ∈ N a} : ℝ)) * Real.binEntropy (β i 1) =
        ∑ i, ∑ k ∈ G.neighborFinset i, g i k + ∑ i, Real.log (Z i).toReal := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← hvertex i]
      exact congrArg (· + _) (sum_powerset_singleton_spin i fun s =>
        β i s * Real.log (ψ i s).toReal + Real.negMulLog (β i s))
    rw [Fintype.sum_sum_type, hE]
    linear_combination hV
  -- the partition function of the factor graph
  have hZsum : (∑ x, G.pairWeight ψ Ψ hΨ univ x) =
      ENNReal.ofReal (∑ s : Finset V, ∏ a, f a (s ∩ N a)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => prod_nonneg fun a _ =>
      (hf0 a _ inter_subset_right).le]
    -- the sets of the `+1` spins are the spin configurations
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have hbij : Function.Bijective σ := by
      refine Function.bijective_iff_has_inverse.2
        ⟨fun x => univ.filter fun i => x i = 1, fun s => ?_, fun x => ?_⟩
      · ext i
        by_cases hi : i ∈ s <;> simp [hσ, hi, hne]
      · funext i
        rcases Int.units_eq_one_or (x i) with h | h <;> simp [hσ, h, hne]
    refine (Fintype.sum_bijective σ hbij _ _ fun s => ?_).symm
    have hσ' : ∀ (t : Finset V) (v : V), v ∈ t → σ (s ∩ t) v = σ s v := fun t v hv => by
      simp [hσ, hv]
    have hV : ∀ i, f (.inl i) (s ∩ N (.inl i)) = (ψ i (σ s i)).toReal := fun i =>
      congrArg (fun x => (ψ i x).toReal) (hσ' {i} i (mem_singleton_self i))
    have hE : ∀ e : G.edgeFinset, ENNReal.ofReal (f (.inr e) (s ∩ N (.inr e))) =
        Sym2.lift ⟨fun i j => Ψ i j (σ s i) (σ s j), fun i j => hΨ i j _ _⟩ e.1 := fun e => by
      induction e using hedges with
      | _ i j h =>
        have hi := hσ' s(i, j).toFinset i (by simp)
        have hj := hσ' s(i, j).toFinset j (by simp)
        change ENNReal.ofReal (Ψ i j (σ (s ∩ s(i, j).toFinset) i)
          (σ (s ∩ s(i, j).toFinset) j)).toReal = Ψ i j (σ s i) (σ s j)
        rw [hi, hj, ENNReal.ofReal_toReal (hΨ0 i j h _ _).2]
    rw [pairWeight_apply, filter_true_of_mem fun e _ => by simp, Fintype.prod_sum_type,
      ENNReal.ofReal_mul (prod_nonneg fun i _ => (hf0 _ _ inter_subset_right).le),
      ENNReal.ofReal_prod_of_nonneg fun i _ => (hf0 _ _ inter_subset_right).le,
      ENNReal.ofReal_prod_of_nonneg fun e _ => (hf0 _ _ inter_subset_right).le,
      ← prod_coe_sort G.edgeFinset]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun e _ => hE e)
    rw [hV, ENNReal.ofReal_toReal (hψ0 _ _).2]
  set S := ∑ s : Finset V, ∏ a, f a (s ∩ N a) with hS
  have hS0 : 0 < S :=
    sum_pos (fun s _ => prod_pos fun a _ => hf0 a _ inter_subset_right) univ_nonempty
  have hzpos : ∀ e ∈ G.edgeFinset, z e ≠ 0 ∧ z e ≠ ∞ := fun e he => by
    induction e with
    | _ i j =>
      have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      exact ⟨(hedge i j h).1, (hedge i j h).2.1⟩
  have hZr : ∀ i, 0 < (Z i).toReal := fun i => ENNReal.toReal_pos (h0 i) (htop i)
  have hzr : ∀ e ∈ G.edgeFinset, 0 < (z e).toReal := fun e he =>
    ENNReal.toReal_pos (hzpos e he).1 (hzpos e he).2
  have hreal : ∏ i, (Z i).toReal ≤ S * ∏ e ∈ G.edgeFinset, (z e).toReal := by
    have h := hfree ▸ key
    rw [← Real.log_prod fun i _ => (hZr i).ne', ← Real.log_prod fun e he => (hzr e he).ne',
      sub_le_iff_le_add, ← Real.log_mul hS0.ne' (prod_pos hzr).ne'] at h
    exact (Real.log_le_log_iff (prod_pos fun i _ => hZr i) (mul_pos hS0 (prod_pos hzr))).1 h
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul hS0.le, ← hZsum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg,
    ENNReal.ofReal_prod_of_nonneg fun e _ => ENNReal.toReal_nonneg] at h
  simp only [ENNReal.ofReal_toReal (htop _)] at h
  rwa [prod_congr rfl fun e he => ENNReal.ofReal_toReal (hzpos e he).2] at h

end Binary

end SimpleGraph
