/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Order.FixedPoints
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TreeCavity
import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.AttractiveBethe
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PairwiseTree
public import Mathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Probability.Moments.Variance

/-!
# Belief propagation for ferromagnetic Ising models on arbitrary graphs

For the Ising model on a finite graph with couplings `J e ≥ 0` on the edges and arbitrary fields,
the cavity equations are a monotone map of a box, so they have a solution, with nonnegative
magnetizations if the fields are nonnegative.  At this solution the Bethe partition function is at
most the partition function (Krzakala–Zdeborová, Section 4.2.1; Sudderth–Wainwright–Willsky 2007
for fields of one sign, Ruozzi 2012 for any fields).

## Main results

* `SimpleGraph.exists_isFixedPt_ising_cavity`: the cavity equations have a solution, nonnegative if
  the fields are.
* `SimpleGraph.exists_ising_bpFixedPoint`: the belief propagation equations have a solution with
  positive finite messages, whose magnetizations are nonnegative if the fields are.
* `SimpleGraph.exists_ising_bethe_le`: at such a solution, `∏ i, Z i / ∏ ij, z ij ≤ Z`.
-/

@[expose] public section

open MeasureTheory Real Function Finset Set
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {h : V → ℝ} {J : Sym2 V → ℝ}

/-- **The cavity equations of a ferromagnet have a solution**, on every finite graph and for every
field, and a nonnegative one if the field is nonnegative:
`w i j = artanh (tanh J s(i, j) * tanh (h i + ∑ k ∈ N i \ {j}, w k i))` for `i ~ j` and `0`
otherwise.  Informal proof: the cavity map is monotone and maps `[-max J 0, max J 0]` into itself,
and `[0, max J 0]` too if `h ≥ 0` (`MonotoneOn.exists_mem_Icc_isFixedPt`). -/
theorem exists_isFixedPt_ising_cavity (hJ0 : ∀ e ∈ G.edgeSet, 0 ≤ J e) :
    ∃ w : V → V → ℝ, (∀ i j, w i j = if G.Adj i j then
        artanh (tanh (J s(i, j)) *
          tanh (h i + ∑ k ∈ (G.neighborFinset i).erase j, w k i)) else 0) ∧
      ((∀ i, 0 ≤ h i) → 0 ≤ w) := by
  set θ : (V → V → ℝ) → V → V → ℝ :=
    fun w i j => h i + ∑ k ∈ (G.neighborFinset i).erase j, w k i with hθ
  set F : (V → V → ℝ) → V → V → ℝ := fun w i j =>
    if G.Adj i j then artanh (tanh (J s(i, j)) * tanh (θ w i j)) else 0 with hF
  set U : V → V → ℝ := fun i j => max (J s(i, j)) 0 with hU
  have hlt : ∀ x y : ℝ, tanh x * tanh y ∈ Ioo (-1 : ℝ) 1 := fun x y => by
    refine abs_lt.1 ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one y).le).trans_lt
      (abs_tanh_lt_one x)
  have hFmono : Monotone F := fun w w' hww i j => by
    simp only [hF]
    split_ifs with hij
    · have hJ : 0 ≤ tanh (J s(i, j)) := Real.tanh_nonneg_iff.2 (hJ0 s(i, j) hij)
      refine artanh_le_artanh (hlt _ _).1 (hlt _ _).2
        (mul_le_mul_of_nonneg_left (tanh_strictMono.monotone ?_) hJ)
      exact add_le_add le_rfl (sum_le_sum fun k _ => hww k i)
    · exact le_rfl
  have hFabs (w : V → V → ℝ) (i j : V) : |F w i j| ≤ U i j := by
    simp only [hF, hU]
    split_ifs with hij
    · exact (abs_artanh_tanh_mul_tanh_le _ _).trans
        ((abs_of_nonneg (hJ0 s(i, j) hij)).trans_le (le_max_left _ _))
    · simp
  have hU0 : 0 ≤ U := fun i j => le_max_right _ _
  have key (l : V → V → ℝ) (hlU : l ≤ U) (hl : l ≤ F l) : ∃ w, l ≤ w ∧
      ∀ i j, w i j = F w i j := by
    obtain ⟨w, hw, hfix⟩ := (hFmono.monotoneOn _).exists_mem_Icc_isFixedPt hlU hl
      fun i j => (abs_le.1 (hFabs U i j)).2
    exact ⟨w, hw.1, fun i j => (congrFun (congrFun hfix i) j).symm⟩
  by_cases hh : ∀ i, 0 ≤ h i
  · obtain ⟨w, hw0, hfix⟩ := key 0 hU0 fun i j => by
      simp only [hF, Pi.zero_apply]
      split_ifs with hij
      · exact (artanh_tanh_mul_tanh_mem_Icc (hJ0 s(i, j) hij) (by simpa [hθ] using hh i)).1
      · exact le_rfl
    exact ⟨w, hfix, fun _ => hw0⟩
  · obtain ⟨w, -, hfix⟩ := key (-U) (neg_le_self hU0) fun i j => (abs_le.1 (hFabs _ i j)).1
    exact ⟨w, hfix, fun h => absurd h hh⟩

/-- **A ferromagnet has a belief propagation fixed point with positive finite messages**, on every
finite graph and for every field, whose magnetizations are all nonnegative if the field is
nonnegative.  The messages sent on each edge solve
`w i j = artanh (tanh J s(i, j) * tanh (h i + ∑ k ∈ N i \ {j}, w k i))`. -/
theorem exists_ising_bpFixedPoint (hJ0 : ∀ e ∈ G.edgeSet, 0 ≤ J e) :
    ∃ (η : V → V → ℤˣ → ℝ≥0∞) (c : V → V → ℝ≥0∞),
      (∀ i j, G.Adj i j → ∀ s,
        bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i ((G.neighborFinset i).erase j) s = c i j * η i j s) ∧
      (∀ i j s, η i j s ≠ 0 ∧ η i j s ≠ ∞) ∧
      ((∀ i, 0 ≤ h i) → ∀ i,
        bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) (-1) ≤
          bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) 1) := by
  obtain ⟨w, hfix', hw0⟩ := exists_isFixedPt_ising_cavity (G := G) (h := h) hJ0
  set θ : (V → V → ℝ) → V → V → ℝ :=
    fun w i j => h i + ∑ k ∈ (G.neighborFinset i).erase j, w k i with hθ
  set F : (V → V → ℝ) → V → V → ℝ := fun w i j =>
    if G.Adj i j then artanh (tanh (J s(i, j)) * tanh (θ w i j)) else 0 with hF
  have hfix : F w = w := funext fun i => funext fun j => (hfix' i j).symm
  set η : V → V → ℤˣ → ℝ≥0∞ :=
    fun i j s => ENNReal.ofReal (exp ((s : ℝ) * θ w i j)) with hη
  -- each message is the Boltzmann factor of the field `θ w i j`
  have hbp : ∀ (i : V) (T : Finset V), T ⊆ G.neighborFinset i → ∃ C : ℝ, 0 < C ∧ ∀ s : ℤˣ,
      bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
          (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
          (fun _ => Measure.count) η i T s =
        ENNReal.ofReal (C * exp ((s : ℝ) * (h i + ∑ k ∈ T, w k i))) := fun i T hT => by
    obtain ⟨C, hC, hbp⟩ := exists_bpProduct_ising_eq (h := h) (J := fun i k => J s(i, k)) (m := η)
      (i := i) (T := T)
      fun k _ t => ⟨by simp [hη, exp_pos], ENNReal.ofReal_ne_top⟩
    have hsum : ∑ k ∈ T, artanh (((η k i 1).toReal - (η k i (-1)).toReal) /
        ((η k i 1).toReal + (η k i (-1)).toReal) * tanh (J s(i, k))) = ∑ k ∈ T, w k i := by
      refine sum_congr rfl fun k hk => ?_
      have hik : G.Adj i k := (mem_neighborFinset ..).1 (hT hk)
      have hmag : ((η k i 1).toReal - (η k i (-1)).toReal) /
          ((η k i 1).toReal + (η k i (-1)).toReal) = tanh (θ w k i) :=
        magnetization_units_eq_tanh one_pos fun s => by simp [hη]
      rw [hmag, mul_comm, Sym2.eq_swap, ← congrFun (congrFun hfix k) i]
      exact (ite_eq_left hik.symm).symm
    exact ⟨C, hC, fun s => by rw [hbp, hsum]⟩
  choose C hC hbp' using fun i j => hbp i _ (Finset.erase_subset j (G.neighborFinset i))
  refine ⟨η, fun i j => ENNReal.ofReal (C i j), fun i j _ s => ?_,
    fun i j s => ⟨(ENNReal.ofReal_pos.2 (exp_pos _)).ne', ENNReal.ofReal_ne_top⟩, fun hh i => ?_⟩
  · rw [hbp', ENNReal.ofReal_mul (hC i j).le]
  · obtain ⟨D, hD, hD'⟩ := hbp i _ Finset.Subset.rfl
    have hY : 0 ≤ h i + ∑ k ∈ G.neighborFinset i, w k i :=
      add_nonneg (hh i) (sum_nonneg fun k _ => hw0 hh k i)
    rw [hD', hD']
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hD.le)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linarith

/-- **The Bethe lower bound for ferromagnets** (Sudderth, Wainwright and Willsky 2007; Ruozzi 2012):
on every finite graph, the Ising model with couplings `J e ≥ 0` and arbitrary fields has a belief
propagation fixed point whose Bethe partition function `∏ i, Z i / ∏ ij, z ij` is at most the
partition function `∑ x, exp (H x)`. -/
theorem exists_ising_bethe_le (hJ0 : ∀ e ∈ G.edgeSet, 0 ≤ J e) :
    ∃ (η : V → V → ℤˣ → ℝ≥0∞) (c : V → V → ℝ≥0∞) (z : Sym2 V → ℝ≥0∞),
      (∀ i j, G.Adj i j → ∀ s,
        bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i ((G.neighborFinset i).erase j) s = c i j * η i j s) ∧
      (∀ i j, z s(i, j) = ∑ s : ℤˣ, ∑ t : ℤˣ,
        η i j s * ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))) * η j i t) ∧
      ∏ i, ∑ s : ℤˣ,
          bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) s ≤
        ENNReal.ofReal (∑ x : V → ℤˣ, exp (G.isingEnergy h J x)) *
          ∏ e ∈ G.edgeFinset, z e := by
  obtain ⟨η, c, hfix, hη0, -⟩ := exists_ising_bpFixedPoint (G := G) (h := h) hJ0
  have hΨs : ∀ (i j : V) (s t : ℤˣ), ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))) =
      ENNReal.ofReal (exp (J s(j, i) * (t : ℝ) * (s : ℝ))) := fun i j s t => by
    rw [Sym2.eq_swap, mul_right_comm]
  set z : Sym2 V → ℝ≥0∞ := Sym2.lift ⟨fun i j => ∑ s : ℤˣ, ∑ t : ℤˣ,
      η i j s * ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))) * η j i t, fun i j => by
    dsimp only
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [hΨs i j]; ring⟩ with hz
  refine ⟨η, c, z, hfix, fun i j => rfl, ?_⟩
  have hpos (x : ℝ) : ENNReal.ofReal (exp x) ≠ 0 ∧ ENNReal.ofReal (exp x) ≠ ∞ :=
    ⟨(ENNReal.ofReal_pos.2 (exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have key := prod_sum_bpProduct_le_of_attractive_of_pos (G := G) (hΨ := hΨs) hfix
    (fun i s => hpos _) (fun i j _ s t => hpos _) (fun i j _ => hη0 i j)
    (fun i j hij => by
      have := hJ0 s(i, j) hij
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
        ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith)
    (Z := fun i => ∑ s, bpProduct _ _ _ η i (G.neighborFinset i) s) (z := z)
    (fun _ => rfl) (fun i j _ => rfl)
  rwa [sum_congr rfl fun x _ => pairWeight_univ_ising_eq hΨs x,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le] at key

end SimpleGraph
