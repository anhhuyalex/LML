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
  have hsymm : ∀ i j, ∑ s, ∑ t, χ i j s * W s t * χ j i t =
      ∑ s, ∑ t, χ j i s * W s t * χ i j t := fun i j => by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [hWs s t]; ring
  set η : V → V → Λ → ℝ≥0∞ := fun i j s => m i j s * (∫⁻ t, m i j t ∂Measure.count)⁻¹ with hη
  have hηsum : ∀ i j, G.Adj i j → ∑ s, η i j s = 1 := fun i j h => by
    simp only [hη, ← sum_mul, ← lintegral_count_fintype]
    exact ENNReal.mul_inv_cancel (h0 i j h) (htop i j h)
  have hηle : ∀ i j, G.Adj i j → ∀ s, η i j s ≤ 1 := fun i j h s =>
    (single_le_sum (f := η i j) (fun _ _ => zero_le) (mem_univ s)).trans (hηsum i j h).le
  have hηχ : ∀ i j, G.Adj i j → ∀ s, η i j s = ENNReal.ofReal (χ i j s) := fun i j h s => by
    rw [hχ]
    exact (ENNReal.ofReal_toReal ((hηle i j h s).trans_lt ENNReal.one_lt_top).ne).symm
  have hχ0 : ∀ i j s, 0 ≤ χ i j s := fun i j s => by rw [hχ]; exact ENNReal.toReal_nonneg
  have hupd : ∀ i j, G.Adj i j → ∀ s, ∫⁻ t, ENNReal.ofReal (W s t) * η i j t ∂Measure.count =
      ENNReal.ofReal (∑ t, W s t * χ i j t) := fun i j h s => by
    rw [lintegral_count_fintype,
      ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (hW0 s t) (hχ0 i j t)]
    refine sum_congr rfl fun t _ => ?_
    rw [hηχ i j h t, ENNReal.ofReal_mul (hW0 s t)]
  have hedge : ∀ i j, G.Adj i j → ∫⁻ s, ∫⁻ t, η i j s * ENNReal.ofReal (W s t) * η j i t
      ∂Measure.count ∂Measure.count =
      ENNReal.ofReal (∑ s, ∑ t, χ i j s * W s t * χ j i t) := fun i j h => by
    rw [lintegral_count_fintype, ENNReal.ofReal_sum_of_nonneg fun s _ => sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (hχ0 i j s) (hW0 s t)) (hχ0 j i t)]
    refine sum_congr rfl fun s _ => ?_
    rw [lintegral_count_fintype, ENNReal.ofReal_sum_of_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (hχ0 i j s) (hW0 s t)) (hχ0 j i t)]
    refine sum_congr rfl fun t _ => ?_
    rw [hηχ i j h s, hηχ j i h.symm t, ENNReal.ofReal_mul (mul_nonneg (hχ0 i j s) (hW0 s t)),
      ENNReal.ofReal_mul (hχ0 i j s)]
  have hbethe := hG.mul_prod_bpEdge_eq_prod_bpVertex (ψ := fun _ _ => (1 : ℝ≥0∞))
    (Ψ := fun _ _ (s t : Λ) => ENNReal.ofReal (W s t)) (μ := fun _ => Measure.count) (m := m)
    (z := Sym2.lift ⟨fun i j => ENNReal.ofReal (∑ s, ∑ t, χ i j s * W s t * χ j i t),
      fun i j => congrArg ENNReal.ofReal (hsymm i j)⟩)
    (fun _ => Measurable.of_discrete) (fun _ _ => Measurable.of_discrete)
    (fun _ _ s t => congrArg ENNReal.ofReal (hWs s t))
    (fun i j => by funext s; rw [hm i j s]; simp [SimpleGraph.bpProduct])
    h0 (fun i j h => by rw [Sym2.lift_mk]; exact (hedge i j h).symm)
  have hA0 : 0 ≤ ∑ x : V → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => W (x i) (x j),
      fun i j => hWs (x i) (x j)⟩ e :=
    sum_nonneg fun x _ => prod_nonneg fun e _ => by
      induction e using Sym2.ind with | _ i j => exact hW0 _ _
  have hB0 : ∀ e ∈ G.edgeFinset, 0 ≤ Sym2.lift ⟨fun i j => ∑ s, ∑ t, χ i j s * W s t * χ j i t,
      fun i j => hsymm i j⟩ e :=
    fun e _ => by
      induction e using Sym2.ind with
      | _ i j => exact sum_nonneg fun s _ => sum_nonneg fun t _ =>
          mul_nonneg (mul_nonneg (hχ0 i j s) (hW0 s t)) (hχ0 j i t)
  have hC0 : ∀ i s, ∀ k ∈ G.neighborFinset i, 0 ≤ ∑ t, W s t * χ k i t := fun _ s k _ =>
    sum_nonneg fun t _ => mul_nonneg (hW0 s t) (hχ0 k _ t)
  have hZ : ∫⁻ x, G.pairWeight (fun _ _ => (1 : ℝ≥0∞))
      (fun _ _ (s t : Λ) => ENNReal.ofReal (W s t))
      (fun _ _ s t => congrArg ENNReal.ofReal (hWs s t)) univ x
        ∂Measure.pi (fun _ => Measure.count) =
      ENNReal.ofReal (∑ x : V → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => W (x i) (x j),
        fun i j => hWs (x i) (x j)⟩ e) := by
    rw [Measure.pi_count, lintegral_count_fintype, ENNReal.ofReal_sum_of_nonneg fun x _ =>
      prod_nonneg fun e _ => by induction e using Sym2.ind with | _ i j => exact hW0 _ _]
    refine sum_congr rfl fun x _ => ?_
    rw [pairWeight_apply, filter_true_of_mem (by simp), prod_const_one, one_mul,
      ENNReal.ofReal_prod_of_nonneg fun e _ => by
        induction e using Sym2.ind with | _ i j => exact hW0 _ _]
    refine prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with | _ i j => simp
  have hE : ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => ENNReal.ofReal
      (∑ s, ∑ t, χ i j s * W s t * χ j i t),
      fun i j => congrArg ENNReal.ofReal (hsymm i j)⟩ e =
      ENNReal.ofReal (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => ∑ s, ∑ t, χ i j s * W s t * χ j i t,
        fun i j => hsymm i j⟩ e) := by
    rw [ENNReal.ofReal_prod_of_nonneg hB0]
    refine prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with | _ i j => simp
  have hV : ∀ i, ∫⁻ s, SimpleGraph.bpProduct (fun _ _ => (1 : ℝ≥0∞))
      (fun _ _ (s t : Λ) => ENNReal.ofReal (W s t))
      (fun _ => Measure.count) η i (G.neighborFinset i) s ∂Measure.count =
      ENNReal.ofReal (∑ s, ∏ k ∈ G.neighborFinset i, ∑ t, W s t * χ k i t) := fun i => by
    rw [lintegral_count_fintype, ENNReal.ofReal_sum_of_nonneg fun s _ => prod_nonneg (hC0 i s)]
    refine sum_congr rfl fun s _ => ?_
    rw [SimpleGraph.bpProduct_apply, one_mul, ENNReal.ofReal_prod_of_nonneg (hC0 i s)]
    exact prod_congr rfl fun k hk => hupd k i ((mem_neighborFinset ..).1 hk).symm s
  rw [hZ, hE, ← ENNReal.ofReal_mul hA0, prod_congr rfl fun i _ => hV i,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => sum_nonneg fun s _ => prod_nonneg (hC0 i s),
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hA0 (prod_nonneg hB0))
      (prod_nonneg fun i _ => sum_nonneg fun s _ => prod_nonneg (hC0 i s))] at hbethe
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
