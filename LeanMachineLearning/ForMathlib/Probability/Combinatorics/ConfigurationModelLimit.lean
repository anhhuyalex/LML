/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModel
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The configuration model: mean numbers of loops and double edges

For a uniform pairing of the half-edges `H` of a `d`-regular configuration model, the identities of
`ConfigurationModel.lean` give the exact means
`E[#loops] = |V| C(d, 2) / (|H| - 1)` and
`E[#parallel ordered pairs] = C(|V|, 2) (d (d - 1))² / ((|H| - 1) (|H| - 3))`.
With `|V| = 2N` vertices of degree `d`, these converge to `(d - 1) / 2` and `(d - 1)² / 2` (each
double edge is two ordered pairs, so `(d - 1)² / 4` double edges): the configuration model has
`O(1)` loops and double edges, the first step of the local convergence to the `d`-regular tree.

## Main results

* `Finpartition.Pairing.card_ne_zero_of_even`: an even set has a pairing;
* `Finpartition.Pairing.sum_card_loops_div_card_of_regular`,
  `Finpartition.Pairing.sum_card_parallel_div_card_of_regular`: the exact means;
* `Finpartition.Pairing.tendsto_sum_card_loops_div_card`,
  `Finpartition.Pairing.tendsto_sum_card_parallel_div_card`: the limits along `N ↦ 2N` vertices.
-/

@[expose] public section

open Finset Filter Topology

namespace Finpartition.Pairing

variable {α : Type*} [DecidableEq α]

/-- A set with an even number of elements has a pairing. -/
theorem card_ne_zero_of_even {s : Finset α} (hs : Even s.card) :
    Fintype.card (Pairing s) ≠ 0 := by
  obtain ⟨m, hm⟩ := hs
  have h := Pairing.card_mul_two_pow_mul_factorial m s (by omega)
  intro h0
  rw [h0, zero_mul] at h
  exact (Nat.factorial_ne_zero _) h.symm

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V]

/-- **Mean number of loops, `d`-regular case**: for an even number `|H|` of half-edges,
`E[#loops] = |V| C(d, 2) / (|H| - 1)`. -/
theorem sum_card_loops_div_card_of_regular (vert : H → V) {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} = d) (hH : Even (Fintype.card H))
    (h2 : 2 ≤ Fintype.card H) :
    (∑ P : Pairing (univ : Finset H),
        (#{B ∈ P.1.parts | ∃ v, ∀ h ∈ B, vert h = v} : ℝ)) /
        Fintype.card (Pairing (univ : Finset H)) =
      Fintype.card V * d.choose 2 / ((Fintype.card H : ℝ) - 1) := by
  have hP : (Fintype.card (Pairing (univ : Finset H)) : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero_of_even (s := (univ : Finset H)) (by simpa using hH)
  have hH1 : (Fintype.card H : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast h2
    linarith
  have h := congrArg (Nat.cast : ℕ → ℝ) (card_sub_one_mul_sum_card_loops_of_regular vert hd)
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card H)] at h
  rw [div_eq_div_iff hP hH1]
  linarith

/-- **Mean number of ordered parallel pairs, `d`-regular case**: for `|H| ≥ 4` even,
`E[#parallel ordered pairs] = C(|V|, 2) (d (d - 1))² / ((|H| - 1) (|H| - 3))`. -/
theorem sum_card_parallel_div_card_of_regular (vert : H → V) {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} = d) (hH : Even (Fintype.card H)) (h4 : 4 ≤ Fintype.card H) :
    (∑ P : Pairing (univ : Finset H),
        (#{p ∈ P.1.parts.offDiag | #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} :
          ℝ)) / Fintype.card (Pairing (univ : Finset H)) =
      (Fintype.card V).choose 2 * ((d * (d - 1) : ℕ) : ℝ) ^ 2 /
        (((Fintype.card H : ℝ) - 1) * ((Fintype.card H : ℝ) - 3)) := by
  have hP : (Fintype.card (Pairing (univ : Finset H)) : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero_of_even (s := (univ : Finset H)) (by simpa using hH)
  have h4' : (4 : ℝ) ≤ Fintype.card H := by exact_mod_cast h4
  have hden : ((Fintype.card H : ℝ) - 1) * ((Fintype.card H : ℝ) - 3) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (card_sub_one_mul_card_sub_three_mul_sum_card_parallel_of_regular vert hd)
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card H),
    Nat.cast_sub (by omega : 3 ≤ Fintype.card H)] at h
  rw [div_eq_div_iff hP hden]
  push_cast
  linarith

/-- In the `d`-regular configuration model on `n` vertices (half-edges `Fin n × Fin d`,
vertex of a half-edge its first coordinate), each vertex carries `d` half-edges. -/
theorem card_filter_fst_eq (n d : ℕ) (v : Fin n) :
    #{h : Fin n × Fin d | h.1 = v} = d := by
  have : ({h : Fin n × Fin d | h.1 = v} : Finset _) = ({v} : Finset (Fin n)) ×ˢ univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [this]
  simp

/-- The `d`-regular configuration model on `2N` vertices has an even number of half-edges. -/
theorem even_card_fin_mul_fin (N d : ℕ) : Even (Fintype.card (Fin (2 * N) × Fin d)) :=
  ⟨N * d, by simp [Fintype.card_prod]; ring⟩

/-- **The configuration model has `O(1)` loops**: for `d ≥ 1`, the mean number of loops of a
uniform pairing of the `2N d` half-edges of `2N` vertices of degree `d` tends to `(d - 1) / 2`. -/
theorem tendsto_sum_card_loops_div_card {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ =>
      (∑ P : Pairing (univ : Finset (Fin (2 * N) × Fin d)),
          (#{B ∈ P.1.parts | ∃ v, ∀ h ∈ B, h.1 = v} : ℝ)) /
        Fintype.card (Pairing (univ : Finset (Fin (2 * N) × Fin d))))
      atTop (𝓝 (((d : ℝ) - 1) / 2)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let g : ℝ → ℝ := fun t => d * (d - 1) / (2 * d - t)
  have hg : ContinuousAt g 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using hd')
  have hg0 : g 0 = ((d : ℝ) - 1) / 2 := by
    simp only [g]
    field_simp
    ring
  rw [← hg0]
  refine (hg.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Function.comp_apply]
  symm
  have h2 : 2 ≤ Fintype.card (Fin (2 * N) × Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have key := sum_card_loops_div_card_of_regular (fun h : Fin (2 * N) × Fin d => h.1) (d := d)
    (fun v => card_filter_fst_eq _ _ v) (even_card_fin_mul_fin N d) h2
  convert key.trans ?_ using 2
  · congr!
  simp only [g, Fintype.card_prod, Fintype.card_fin, Nat.cast_choose_two]
  push_cast
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 2 * (N : ℝ) * d - 1 ≠ 0 := by nlinarith
  have h2 : 2 * (d : ℝ) - 1 / N ≠ 0 := by
    intro h
    field_simp at h
    nlinarith
  field_simp

/-- **The configuration model has `O(1)` double edges**: for `d ≥ 1`, the mean number of ordered
pairs of parallel blocks of a uniform pairing of the `2N d` half-edges of `2N` vertices of degree
`d` tends to `(d - 1)² / 2`, i.e. `(d - 1)² / 4` double edges. -/
theorem tendsto_sum_card_parallel_div_card {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ =>
      (∑ P : Pairing (univ : Finset (Fin (2 * N) × Fin d)),
          (#{p ∈ P.1.parts.offDiag | #(p.1.image (fun h : Fin (2 * N) × Fin d => h.1)) = 2 ∧
            p.1.image (fun h : Fin (2 * N) × Fin d => h.1) =
              p.2.image (fun h : Fin (2 * N) × Fin d => h.1)} : ℝ)) /
        Fintype.card (Pairing (univ : Finset (Fin (2 * N) × Fin d))))
      atTop (𝓝 (((d : ℝ) - 1) ^ 2 / 2)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let g : ℝ → ℝ := fun t => (2 - t) * (d * (d - 1)) ^ 2 / ((2 * d - t) * (2 * d - 3 * t))
  have hg : ContinuousAt g 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using mul_ne_zero hd' hd')
  have hg0 : g 0 = ((d : ℝ) - 1) ^ 2 / 2 := by
    simp only [g]
    field_simp
    ring
  rw [← hg0]
  refine (hg.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h4 : 4 ≤ Fintype.card (Fin (2 * N) × Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have key := sum_card_parallel_div_card_of_regular
    (fun h : Fin (2 * N) × Fin d => h.1) (d := d)
    (fun v => card_filter_fst_eq _ _ v) (even_card_fin_mul_fin N d) h4
  rw [Function.comp_apply]
  symm
  generalize hG : g (1 / (N : ℝ)) = G
  convert key.trans ?_ using 2
  rw [← hG]
  simp only [g, Fintype.card_prod, Fintype.card_fin, Nat.cast_choose_two]
  push_cast [Nat.cast_sub hd]
  have hN1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN1
  have h1 : 2 * (N : ℝ) * d - 1 ≠ 0 := by nlinarith
  have h3 : 2 * (N : ℝ) * d - 3 ≠ 0 := by nlinarith
  have h5 : 2 * (d : ℝ) - 1 / N ≠ 0 := by linarith
  have h6 : 2 * (d : ℝ) - 3 * (1 / N) ≠ 0 := by linarith
  field_simp

end Finpartition.Pairing
