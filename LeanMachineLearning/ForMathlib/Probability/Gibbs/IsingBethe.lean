/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TreeCavity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.Bethe
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints

/-!
# Belief propagation for ferromagnetic Ising models on arbitrary graphs

For the Ising model on a finite graph with couplings `J e ≥ 0` on the edges and fields
`h i ≥ 0`, the cavity equations are a monotone map of an interval, so they have a solution, with
nonnegative magnetizations. At this solution the Bethe partition function is at most the partition
function (Krzakala–Zdeborová, Section 4.2.1; Sudderth–Wainwright–Willsky 2007). The fields of the
other sign follow by flipping all spins.

## Main results

* `SimpleGraph.exists_ising_bpFixedPoint`: the belief propagation equations have a solution whose
  magnetizations are all nonnegative.
* `SimpleGraph.exists_ising_bethe_le`: at such a solution, `∏ i, Z i / ∏ ij, z ij ≤ Z`.
-/

@[expose] public section

open MeasureTheory Real Function Finset Set
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {h : V → ℝ} {J : Sym2 V → ℝ}

/-- **The cavity map of a ferromagnet in a nonnegative field has a nonnegative fixed point**, the
least one, on every finite graph:
`w i j = artanh (tanh J s(i, j) * tanh (h i + ∑ k ∈ N i \ {j}, w k i))` for `i ~ j` and `0`
otherwise (Knaster–Tarski on the monotone cavity map of `[0, max J 0]`). -/
theorem exists_nonneg_isFixedPt_ising_cavity (hJ0 : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) :
    ∃ w : V → V → ℝ, 0 ≤ w ∧ ∀ i j, w i j = if G.Adj i j then
      artanh (tanh (J s(i, j)) *
        tanh (h i + ∑ k ∈ (G.neighborFinset i).erase j, w k i)) else 0 := by
  set θ : (V → V → ℝ) → V → V → ℝ :=
    fun w i j => h i + ∑ k ∈ (G.neighborFinset i).erase j, w k i with hθ
  set U : V → V → ℝ := fun i j => max (J s(i, j)) 0 with hU
  have : Fact ((0 : V → V → ℝ) ≤ U) := ⟨fun i j => le_max_right _ _⟩
  have hθ0 : ∀ w : V → V → ℝ, 0 ≤ w → ∀ i j, 0 ≤ θ w i j := fun w hw i j =>
    add_nonneg (hh i) (sum_nonneg fun k _ => hw k i)
  have htanh0 : ∀ {y : ℝ}, 0 ≤ y → 0 ≤ tanh y := fun hy => Real.tanh_nonneg hy
  have hlt : ∀ x y : ℝ, tanh x * tanh y ∈ Ioo (-1 : ℝ) 1 := fun x y => by
    refine abs_lt.1 ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one y).le).trans_lt
      (abs_tanh_lt_one x)
  -- the cavity map, on the messages sent along the edges
  set F : (V → V → ℝ) → V → V → ℝ := fun w i j =>
    if G.Adj i j then artanh (tanh (J s(i, j)) * tanh (θ w i j)) else 0 with hF
  have hFmem : ∀ w ∈ Icc (0 : V → V → ℝ) U, F w ∈ Icc (0 : V → V → ℝ) U := fun w hw => by
    have key : ∀ i j, 0 ≤ F w i j ∧ F w i j ≤ U i j := fun i j => by
      simp only [hF, hU]
      split_ifs with hij
      · have h := artanh_tanh_mul_tanh_mem_Icc (hJ0 s(i, j) hij) (hθ0 w hw.1 i j)
        exact ⟨h.1, h.2.trans (le_max_left _ _)⟩
      · exact ⟨le_rfl, le_max_right _ _⟩
    exact ⟨fun i j => (key i j).1, fun i j => (key i j).2⟩
  let Φ : Icc (0 : V → V → ℝ) U →o Icc (0 : V → V → ℝ) U :=
    { toFun := fun w => ⟨F w, hFmem w w.2⟩
      monotone' := fun w w' hww i j => by
        change F w i j ≤ F w' i j
        simp only [hF]
        split_ifs with hij
        · refine artanh_le_artanh (hlt _ _).1 (hlt _ _).2
            (mul_le_mul_of_nonneg_left (monotone_tanh ?_) (htanh0 (hJ0 s(i, j) hij)))
          exact add_le_add le_rfl (sum_le_sum fun k _ => hww k i)
        · exact le_rfl }
  refine ⟨(OrderHom.lfp Φ).1, (OrderHom.lfp Φ).2.1, fun i j => ?_⟩
  exact (congrFun (congrFun (congrArg Subtype.val Φ.map_lfp) i) j).symm

/-- **A ferromagnet in a nonnegative field has a belief propagation fixed point with nonnegative
magnetizations**, on every finite graph. The messages sent on each edge are the least solution of
`w i j = artanh (tanh J s(i, j) * tanh (h i + ∑ k ∈ N i \ {j}, w k i))`. -/
theorem exists_ising_bpFixedPoint (hJ0 : ∀ e ∈ G.edgeSet, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) :
    ∃ (η : V → V → ℤˣ → ℝ≥0∞) (c : V → V → ℝ≥0∞),
      (∀ i j, G.Adj i j → ∀ s,
        bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i ((G.neighborFinset i).erase j) s = c i j * η i j s) ∧
      (∀ i s,
        bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) s ≠ 0 ∧
          bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) s ≠ ∞) ∧
      ∀ i,
        bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) (-1) ≤
          bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
            (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
            (fun _ => Measure.count) η i (G.neighborFinset i) 1 := by
  obtain ⟨w, hw0, hfix'⟩ := exists_nonneg_isFixedPt_ising_cavity (G := G) hJ0 hh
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
  have hbel : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ s : ℤˣ,
      bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
          (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))))
          (fun _ => Measure.count) η i (G.neighborFinset i) s =
        ENNReal.ofReal (C * exp ((s : ℝ) * (h i + ∑ k ∈ G.neighborFinset i, w k i))) :=
    fun i => hbp i _ Finset.Subset.rfl
  choose C hC hbp' using fun i j => hbp i _ (Finset.erase_subset j (G.neighborFinset i))
  refine ⟨η, fun i j => ENNReal.ofReal (C i j), fun i j _ s => ?_, fun i s => ?_, fun i => ?_⟩
  · rw [hbp', ENNReal.ofReal_mul (hC i j).le]
  · obtain ⟨D, hD, hD'⟩ := hbel i
    rw [hD']
    exact ⟨(ENNReal.ofReal_pos.2 (mul_pos hD (exp_pos _))).ne', ENNReal.ofReal_ne_top⟩
  · obtain ⟨D, hD, hD'⟩ := hbel i
    have hY : 0 ≤ h i + ∑ k ∈ G.neighborFinset i, w k i :=
      add_nonneg (hh i) (sum_nonneg fun k _ => hw0 k i)
    rw [hD', hD']
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hD.le)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linarith

/-- **The Bethe lower bound for ferromagnets** (Sudderth, Wainwright and Willsky 2007): on every
finite graph, the Ising model with couplings `J e ≥ 0` and fields `h i ≥ 0` has a belief
propagation fixed point whose Bethe partition function `∏ i, Z i / ∏ ij, z ij` is at most the
partition function `∑ x, exp (H x)`. -/
theorem exists_ising_bethe_le (hJ0 : ∀ e ∈ G.edgeSet, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) :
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
  obtain ⟨η, c, hfix, hfin, hmag⟩ := exists_ising_bpFixedPoint (G := G) hJ0 hh
  have hΨs : ∀ (i j : V) (s t : ℤˣ), ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))) =
      ENNReal.ofReal (exp (J s(j, i) * (t : ℝ) * (s : ℝ))) := fun i j s t => by
    rw [Sym2.eq_swap, mul_right_comm]
  set z : Sym2 V → ℝ≥0∞ := Sym2.lift ⟨fun i j => ∑ s : ℤˣ, ∑ t : ℤˣ,
      η i j s * ENNReal.ofReal (exp (J s(i, j) * (s : ℝ) * (t : ℝ))) * η j i t, fun i j => by
    dsimp only
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [hΨs i j]; ring⟩ with hz
  refine ⟨η, c, z, hfix, fun i j => rfl, ?_⟩
  have key := prod_sum_bpProduct_le_of_attractive (G := G) (hΨ := hΨs) hfix
    (fun i j hij => by
      have := hJ0 s(i, j) hij
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
        ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith)
    (Or.inl hmag) (Z := fun i => ∑ s, bpProduct _ _ _ η i (G.neighborFinset i) s) (z := z)
    (fun _ => rfl)
    (fun i h0 => (hfin i 1).1 (sum_eq_zero_iff.1 h0 1 (mem_univ _)))
    (fun i => ENNReal.sum_ne_top.2 fun s _ => (hfin i s).2)
    (fun i j _ => rfl)
  rwa [sum_congr rfl fun x _ => pairWeight_univ_ising_eq hΨs x,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le] at key

end SimpleGraph
