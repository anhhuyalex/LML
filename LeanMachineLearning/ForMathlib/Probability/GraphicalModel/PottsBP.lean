/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PairwiseTree

/-!
# Belief propagation for the Potts model (graph coloring)

Krzakala–Zdeborová, Chapter 6. The Potts model `P(s) ∝ ∏_{(ij) ∈ E} exp(-β 1[s_i = s_j])` is the
pairwise model with `ψ = 1` and `Ψ i j s t = exp(-β 1[s = t])`. For a normalized message `χ`
(`∑ₜ χ t = 1`) the sum in the belief propagation update is
`∑ₜ exp(-β 1[s = t]) χ t = 1 - (1 - exp(-β)) χ s`
(`Potts.sum_exp_neg_mul_ite_mul`), so that the update is `χ^{j→i}_s ∝ ∏_{k ∈ ∂j∖i}
(1 - θ χ^{k→j}_s)` with `θ = 1 - exp(-β)` and the Bethe formula on a tree has the vertex and edge
terms `Z⁽ⁱ⁾ = ∑ₛ ∏_{k ∈ ∂i} (1 - θ χ^{k→i}_s)`, `Z⁽ⁱʲ⁾ = 1 - θ ∑ₛ χ^{i→j}_s χ^{j→i}_s`
(`SimpleGraph.IsTree.potts_bethe`).

## Main results

* `Potts.sum_exp_neg_mul_ite_mul`: the Potts belief propagation update sum.
* `Potts.lintegral_exp_neg_mul_ite_mul`: its `ℝ≥0∞` form.
* `SimpleGraph.IsTree.potts_bethe`: the Bethe formula on a tree.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Potts

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The Potts edge weight `exp(-β 1[s = t])`. -/
theorem sum_exp_neg_mul_ite_mul (β : ℝ) (χ : Λ → ℝ) (hχ : ∑ t, χ t = 1) (s : Λ) :
    ∑ t, Real.exp (-(β * if s = t then 1 else 0)) * χ t = 1 - (1 - Real.exp (-β)) * χ s := by
  rw [← add_sum_erase _ _ (mem_univ s)]
  have h : ∀ t ∈ univ.erase s,
      Real.exp (-(β * if s = t then 1 else 0)) * χ t = χ t := fun t ht => by
    simp [(ne_of_mem_erase ht).symm]
  rw [sum_congr rfl h]
  have := hχ
  rw [← add_sum_erase _ _ (mem_univ s)] at this
  simp only [ite_true, mul_one]
  linarith

/-- A convex combination of `1` and `exp(-β)` is nonnegative. -/
theorem one_sub_mul_nonneg (β : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ 1 - (1 - Real.exp (-β)) * x := by
  have := Real.exp_pos (-β)
  nlinarith

variable [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

/-- The Potts edge weight integrated against a normalized message. -/
theorem lintegral_exp_neg_mul_ite_mul (β : ℝ) (χ : Λ → ℝ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ : ∑ t, χ t = 1)
    (s : Λ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(β * if s = t then 1 else 0))) * ENNReal.ofReal (χ t)
        ∂Measure.count = ENNReal.ofReal (1 - (1 - Real.exp (-β)) * χ s) := by
  rw [lintegral_count_fintype, ← sum_exp_neg_mul_ite_mul β χ hχ s,
    ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le (hχ0 t)]
  exact sum_congr rfl fun t _ => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

end Potts

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
  [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ] [Nonempty Λ]
  {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq Λ] in
/-- **Real-valued Bethe formula on a tree for any nonnegative symmetric edge weight `W`** on a
finite alphabet `Λ`: the real-valued corollary of `IsTree.mul_prod_bpEdge_eq_prod_bpVertex`. -/
theorem IsTree.mul_prod_bpEdge_eq_prod_bpVertex_real (hG : G.IsTree) (W : Λ → Λ → ℝ)
    (hW0 : ∀ s t, 0 ≤ W s t) (hWs : ∀ s t, W s t = W t s) (m : V → V → Λ → ℝ≥0∞)
    (hm : ∀ i j s, m i j s = ∏ k ∈ (G.neighborFinset i).erase j,
      ∫⁻ t, ENNReal.ofReal (W s t) * m k i t ∂Measure.count)
    (h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂Measure.count ≠ 0)
    (htop : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂Measure.count ≠ ∞)
    (χ : V → V → Λ → ℝ)
    (hχ : ∀ i j s, χ i j s = (m i j s * (∫⁻ t, m i j t ∂Measure.count)⁻¹).toReal) :
    (∑ x : V → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => W (x i) (x j),
        fun i j => hWs (x i) (x j)⟩ e) *
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => ∑ s, ∑ t, χ i j s * W s t * χ j i t,
        fun i j => by
          dsimp only
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [hWs s t]; ring⟩ e =
      ∏ i, ∑ s, ∏ k ∈ G.neighborFinset i, ∑ t, W s t * χ k i t := by
  set η : V → V → Λ → ℝ≥0∞ := fun i j s => m i j s * (∫⁻ t, m i j t ∂Measure.count)⁻¹ with hη
  have hηtop : ∀ i j, G.Adj i j → ∀ s, η i j s ≠ ∞ := fun i j h s => by
    refine ENNReal.mul_ne_top (fun hs => htop i j h (top_unique ?_))
      (ENNReal.inv_ne_top.2 (h0 i j h))
    rw [lintegral_count_fintype, ← hs]
    exact single_le_sum (fun _ _ => zero_le) (mem_univ s)
  obtain rfl : χ = fun i j s => (η i j s).toReal := by
    funext i j s
    exact hχ i j s
  have hWs' : ∀ s t, ENNReal.ofReal (W s t) = ENNReal.ofReal (W t s) := fun s t => by rw [hWs]
  let z : Sym2 V → ℝ≥0∞ := Sym2.lift ⟨fun i j => ∑ s, ∑ t,
    η i j s * ENNReal.ofReal (W s t) * η j i t, fun i j => by
      dsimp only
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [hWs']; ring⟩
  -- the Bethe formula in `ℝ≥0∞`, read in the reals
  have hbethe := congrArg ENNReal.toReal (hG.mul_prod_bpEdge_eq_prod_bpVertex
    (ψ := fun _ _ => (1 : ℝ≥0∞)) (Ψ := fun _ _ (s t : Λ) => ENNReal.ofReal (W s t))
    (μ := fun _ => Measure.count) (m := m) (z := z) (fun _ => .of_discrete)
    (fun _ _ => .of_discrete) (fun _ _ s t => hWs' s t)
    (fun i j => by funext s; rw [hm i j s]; simp [SimpleGraph.bpProduct]) h0
    (fun i j _ => (sum_congr rfl fun _ _ => (lintegral_count_fintype _).symm).trans
      (lintegral_count_fintype _).symm))
  have hZ : (∫⁻ x, G.pairWeight (fun _ _ => (1 : ℝ≥0∞))
      (fun _ _ (s t : Λ) => ENNReal.ofReal (W s t)) (fun _ _ s t => hWs' s t) univ x
        ∂Measure.pi fun _ => Measure.count).toReal =
      ∑ x : V → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => W (x i) (x j),
        fun i j => hWs (x i) (x j)⟩ e := by
    rw [Measure.pi_count, lintegral_count_fintype, sum_pairWeight_univ_eq_ofReal
      (fun _ _ => ENNReal.one_ne_top) (fun _ _ _ _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal]
    · refine sum_congr rfl fun x _ => ?_
      simp only [ENNReal.toReal_one, prod_const_one, one_mul]
      refine prod_congr rfl fun e _ => ?_
      induction e using Sym2.ind with | _ i j => exact ENNReal.toReal_ofReal (hW0 _ _)
    · refine sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (prod_nonneg fun e _ => ?_)
      induction e using Sym2.ind with | _ i j => exact ENNReal.toReal_nonneg
  have hE : ∀ e ∈ G.edgeFinset, (z e).toReal =
      Sym2.lift ⟨fun i j => ∑ s, ∑ t, (η i j s).toReal * W s t * (η j i t).toReal,
        fun i j => by
          dsimp only
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [hWs s t]; ring⟩ e := by
    intro e he
    induction e with
    | _ i j =>
      have h := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      have hterm : ∀ s t, η i j s * ENNReal.ofReal (W s t) * η j i t ≠ ∞ := fun s t =>
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (hηtop i j h s) ENNReal.ofReal_ne_top)
          (hηtop j i h.symm t)
      simp only [z, Sym2.lift_mk]
      rw [ENNReal.toReal_sum fun s _ => ENNReal.sum_ne_top.2 fun t _ => hterm s t]
      refine sum_congr rfl fun s _ => ?_
      rw [ENNReal.toReal_sum fun t _ => hterm s t]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 _ _)]
  have hV : ∀ i, (∫⁻ s, SimpleGraph.bpProduct (fun _ _ => (1 : ℝ≥0∞))
      (fun _ _ (s t : Λ) => ENNReal.ofReal (W s t)) (fun _ => Measure.count) η i
      (G.neighborFinset i) s ∂Measure.count).toReal =
      ∑ s, ∏ k ∈ G.neighborFinset i, ∑ t, W s t * (η k i t).toReal := fun i => by
    have hterm : ∀ s, ∀ k ∈ G.neighborFinset i, ∀ t, ENNReal.ofReal (W s t) * η k i t ≠ ∞ :=
      fun s k hk t => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hηtop k i ((mem_neighborFinset ..).1 hk).symm t)
    simp only [SimpleGraph.bpProduct_apply, one_mul, lintegral_count_fintype]
    rw [ENNReal.toReal_sum fun s _ => ENNReal.prod_ne_top fun k hk =>
      ENNReal.sum_ne_top.2 fun t _ => hterm s k hk t]
    refine sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_prod]
    refine prod_congr rfl fun k hk => ?_
    rw [ENNReal.toReal_sum fun t _ => hterm s k hk t]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 _ _)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod, hZ, prod_congr rfl hE,
    prod_congr rfl fun i _ => hV i] at hbethe
  exact hbethe

/-- **The Bethe formula for the Potts model on a tree.** The messages are positive and finite
(`IsAcyclic.message_ne_zero_ne_top`), so their sums can be normalized. -/
theorem IsTree.potts_bethe (hG : G.IsTree) (β : ℝ) (m : V → V → Λ → ℝ≥0∞)
    (hm : ∀ i j s, m i j s = ∏ k ∈ (G.neighborFinset i).erase j,
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(β * if s = t then 1 else 0))) * m k i t ∂Measure.count)
    (χ : V → V → Λ → ℝ)
    (hχ : ∀ i j s, χ i j s = (m i j s * (∫⁻ t, m i j t ∂Measure.count)⁻¹).toReal) :
    (∑ x : V → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => Real.exp (-(β *
        if x i = x j then 1 else 0)), fun i j => by simp only [eq_comm]⟩ e) *
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => 1 - (1 - Real.exp (-β)) * ∑ s, χ i j s * χ j i s,
        fun i j => by simp only [mul_comm]⟩ e =
      ∏ i, ∑ s, ∏ k ∈ G.neighborFinset i, (1 - (1 - Real.exp (-β)) * χ k i s) := by
  have hmsg := hG.isAcyclic.message_ne_zero_ne_top (X := fun _ => Λ) (ψ := fun _ _ => 1)
    (Ψ := fun _ _ s t => ENNReal.ofReal (Real.exp (-(β * if s = t then 1 else 0))))
    (m := m) (fun _ _ => ⟨one_ne_zero, ENNReal.one_ne_top⟩)
    (fun _ _ s => ⟨fun _ => ENNReal.ofReal_ne_top,
      ⟨s, (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'⟩⟩)
    (fun i j => funext fun s => by rw [hm, bpProduct_apply, one_mul])
  have h0 : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂Measure.count ≠ 0 := fun i j _ => by
    rw [lintegral_count_fintype]
    exact fun h => (hmsg i j (Classical.arbitrary Λ)).1 (sum_eq_zero_iff.1 h _ (mem_univ _))
  have htop : ∀ i j, G.Adj i j → ∫⁻ s, m i j s ∂Measure.count ≠ ∞ := fun i j _ => by
    rw [lintegral_count_fintype]
    exact ENNReal.sum_ne_top.2 fun s _ => (hmsg i j s).2
  have hmain := hG.mul_prod_bpEdge_eq_prod_bpVertex_real
    (fun s t => Real.exp (-(β * if s = t then 1 else 0)))
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => by simp only [eq_comm]) m hm h0 htop χ hχ
  have hχsum : ∀ i j, G.Adj i j → ∑ s, χ i j s = 1 := fun i j h => by
    have hηsum : ∑ s, m i j s * (∫⁻ t, m i j t ∂Measure.count)⁻¹ = 1 := by
      rw [← sum_mul, ← lintegral_count_fintype]
      exact ENNReal.mul_inv_cancel (h0 i j h) (htop i j h)
    have hηne : ∀ s, m i j s * (∫⁻ t, m i j t ∂Measure.count)⁻¹ ≠ ∞ := fun s =>
      ((single_le_sum (fun _ _ => zero_le) (mem_univ s)).trans hηsum.le |>.trans_lt
        ENNReal.one_lt_top).ne
    have := congrArg ENNReal.toReal hηsum
    rw [ENNReal.toReal_sum fun s _ => hηne s] at this
    simpa [hχ] using this
  have hV : ∀ i s, ∏ k ∈ G.neighborFinset i,
      ∑ t, Real.exp (-(β * if s = t then 1 else 0)) * χ k i t =
      ∏ k ∈ G.neighborFinset i, (1 - (1 - Real.exp (-β)) * χ k i s) := fun i s =>
    prod_congr rfl fun k hk =>
      Potts.sum_exp_neg_mul_ite_mul β (χ k i) (hχsum k i ((mem_neighborFinset ..).1 hk).symm) s
  have hE : ∀ i j, G.Adj i j → ∑ s, ∑ t,
      χ i j s * Real.exp (-(β * if s = t then 1 else 0)) * χ j i t =
      1 - (1 - Real.exp (-β)) * ∑ s, χ i j s * χ j i s := fun i j h => by
    have h1 : ∀ s, ∑ t, χ i j s * Real.exp (-(β * if s = t then 1 else 0)) * χ j i t =
        χ i j s * (1 - (1 - Real.exp (-β)) * χ j i s) := fun s => by
      rw [← Potts.sum_exp_neg_mul_ite_mul β (χ j i) (hχsum j i h.symm) s, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    simp only [h1, mul_sub, sum_sub_distrib, mul_one, hχsum i j h, mul_sum]
    exact congrArg _ (sum_congr rfl fun s _ => by ring)
  convert hmain using 2
  · refine prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      exact (hE i j (mem_edgeFinset.1 he)).symm
  · refine sum_congr rfl fun s _ => (hV _ s).symm

end SimpleGraph
