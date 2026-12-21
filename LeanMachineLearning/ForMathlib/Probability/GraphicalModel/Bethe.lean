/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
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
  With positive weights and messages the magnetizations may have any signs, see
  `SimpleGraph.prod_sum_bpProduct_le_of_attractive_of_pos` in `AttractiveBethe.lean`.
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
    sum_bpEdge_div_eq_bpProduct_div (i := i) (j := j) hη hΨ hZ h0 htop hz h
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

end Binary

end SimpleGraph
