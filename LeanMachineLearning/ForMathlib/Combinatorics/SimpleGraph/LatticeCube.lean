/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BoxPi
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.BoxPressure
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Cubes and tori in the lattice `ℤ^d`

The cube of side `n` in `ℤ^d` has `d n ^ d - d n ^ (d - 1)` edges. It is a subgraph of the discrete
torus, the Cartesian product of `d` cycles of length `n`, which has the same vertices and `d n ^ d`
edges for `n ≥ 3`. So only a proportion `1 / n` of the edges of the torus is missing in the cube.

## Main results

* `SimpleGraph.card_edgeFinset_cube_add`: the number of edges of a cube.
* `SimpleGraph.card_edgeFinset_boxPi_cycleGraph`: the number of edges of a torus.
* `SimpleGraph.exists_equiv_cube_le_comap_boxPi_cycleGraph`: the cube is a subgraph of the torus.
-/

public section

namespace SimpleGraph

/-- **The number of edges of the cube** of side `n ≥ 1` in `ℤ^d` is `d n ^ d - d n ^ (d - 1)`. -/
theorem card_edgeFinset_cube_add (d : ℕ) {n : ℕ} (hn : 0 < n) :
    (SimpleGraph.comap (Subtype.val : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) →
      Fin d → ℤ) (TauCeti.latticeGraph d)).edgeFinset.card + d * n ^ (d - 1) = d * n ^ d := by
  have h := TauCeti.sum_edgeFinset_cube_eq_sum_bonds (d := d) n fun _ => 1
  have h2 (i : Fin d) : (Finset.filter (fun a : Fin d → ℤ => a i + 1 < (n : ℤ))
      (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n)).card + n ^ (d - 1) = n ^ d := by
    have h3 := Fintype.card_filter_piFinset_const_eq_of_mem (ι := Fin d) (Finset.Ico (0 : ℤ) n) i
      (x := n - 1) (Finset.mem_Ico.2 (by omega))
    have h4 := Finset.card_filter_add_card_filter_not (s := Fintype.piFinset
      fun _ : Fin d => Finset.Ico (0 : ℤ) n) fun a => a i + 1 < (n : ℤ)
    rw [Fintype.card_piFinset_const, Int.card_Ico, sub_zero, Int.toNat_natCast] at h4
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast, Fintype.card_fin] at h3
    rw [← h4, ← h3]
    congr 2
    refine Finset.filter_congr fun a ha => ?_
    have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 ha i)
    omega
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have h5 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h5
  rw [← h5]
  exact congrArg (· + _) h

/-- **The number of edges of the discrete torus** of side `n ≥ 3` and dimension `d` is `d n ^ d`. -/
theorem card_edgeFinset_boxPi_cycleGraph {d n : ℕ} (hn : 3 ≤ n)
    [Fintype (boxPi fun _ : Fin d => cycleGraph n).edgeSet] :
    (boxPi fun _ : Fin d => cycleGraph n).edgeFinset.card = d * n ^ d := by
  classical
  have h1 := (isRegularOfDegree_boxPi fun _ : Fin d =>
    isRegularOfDegree_cycleGraph hn).two_mul_card_edgeFinset
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h1
  rw [show n ^ d * (d * 2) = 2 * (d * n ^ d) by ring] at h1
  convert Nat.eq_of_mul_eq_mul_left two_pos h1

/-- **The cube is a subgraph of the torus:** there is a bijection from the vertices of the cube of
side `n` in `ℤ^d` to the vertices of the discrete torus that maps neighbours to neighbours. -/
theorem exists_equiv_cube_le_comap_boxPi_cycleGraph (d n : ℕ) :
    ∃ e : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) ≃ (Fin d → Fin n),
      SimpleGraph.comap (Subtype.val :
        (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d) ≤ (boxPi fun _ : Fin d => cycleGraph n).comap e := by
  let e : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) ≃ (Fin d → Fin n) :=
    { toFun a i := ⟨(a.val i).toNat, by
        have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 a.property i)
        omega⟩
      invFun x := ⟨fun i => (x i).val, Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2
        ⟨by positivity, by exact_mod_cast (x i).isLt⟩⟩
      left_inv a := Subtype.ext (funext fun i => by
        have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 a.property i)
        simp [this.1])
      right_inv x := by ext i; simp }
  refine ⟨e, ?_⟩
  intro a b hab
  have ha i := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 a.property i)
  have hb i := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 b.property i)
  obtain ⟨i, hi⟩ := TauCeti.latticeGraph_adj_iff_exists.1 hab
  have hij : (b.val i = a.val i + 1 ∨ b.val i = a.val i - 1) ∧ ∀ j ≠ i, b.val j = a.val j := by
    rcases hi with hi | hi <;> rw [hi] <;> simp +contextual
  refine boxPi_adj.2 ⟨i, ?_, fun j hj => Fin.ext ?_⟩
  · rw [cycleGraph_adj']
    have h1 := Fin.coe_int_sub_eq_ite (e a i) (e b i)
    have h2 := Fin.coe_int_sub_eq_ite (e b i) (e a i)
    have h3 : ((e a i).val : ℤ) = a.val i := Int.toNat_of_nonneg (ha i).1
    have h4 : ((e b i).val : ℤ) = b.val i := Int.toNat_of_nonneg (hb i).1
    simp only [Fin.le_def] at h1 h2
    split_ifs at h1 h2 <;> omega
  · exact congrArg Int.toNat (hij.2 j hj).symm

end SimpleGraph
