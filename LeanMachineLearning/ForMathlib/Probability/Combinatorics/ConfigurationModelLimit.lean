/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModel
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Topology.Algebra.Order.Field
public import LeanMachineLearning.Optimization.Renormalization.FinpartitionPairing
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import LeanMachineLearning.Optimization.Renormalization.PairingCardinality

/-!
# The configuration model: mean numbers of loops and double edges

For a uniform pairing of the half-edges `H` of a `d`-regular configuration model, the identities of
`ConfigurationModel.lean` give the exact means
`E[#loops] = |V| C(d, 2) / (|H| - 1)` and
`E[#parallel ordered pairs] = C(|V|, 2) (d (d - 1))² / ((|H| - 1) (|H| - 3))`.
For a family of such models with `n → ∞` vertices of degree `d`, these converge to `(d - 1) / 2`
and `(d - 1)² / 2` (each double edge is two ordered pairs, so `(d - 1)² / 4` double edges): the
configuration model has `O(1)` loops and double edges, the first step of the local convergence to
the `d`-regular tree.  The families are indexed by an arbitrary filter, so `N ↦ 2N` vertices
(`Fin (2N) × Fin d`) is one case.

## Main results

* `Finpartition.Pairing.card_ne_zero_of_even`: an even set has a pairing;
* `Finpartition.Pairing.sum_card_loops_div_card_of_regular`,
  `Finpartition.Pairing.sum_card_parallel_div_card_of_regular`: the exact means;
* `Finpartition.Pairing.tendsto_sum_card_loops_div_card`,
  `Finpartition.Pairing.tendsto_sum_card_parallel_div_card`: the limits for a family of models with
  `n → ∞` vertices;
* `Finpartition.Pairing.card_eq_mul_of_regular`: `|H| = |V| d` for `d` half-edges per vertex.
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
        (#{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} : ℝ)) /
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
        (#{p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} :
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

omit [DecidableEq H] in
/-- In a `d`-regular configuration model each vertex carries `d` half-edges, so there are
`|V| d` half-edges. -/
theorem card_eq_mul_of_regular (vert : H → V) {d : ℕ} (hd : ∀ v, #{h | vert h = v} = d) :
    Fintype.card H = Fintype.card V * d := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := vert) (t := univ) fun _ _ => mem_univ _]
  simp [hd]

section Limit

variable {ι : Type*} {l : Filter ι} {V H : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {d : ℕ}
  {vert : ∀ i, H i → V i}

/-- **The configuration model has `O(1)` loops**: for a family of `d`-regular configuration models
(`d ≥ 1`) with `|V i| → ∞` vertices and an even number of half-edges, the mean number of loops of a
uniform pairing tends to `(d - 1) / 2`. -/
theorem tendsto_sum_card_loops_div_card (hd : ∀ i v, #{h | vert i h = v} = d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop) (hd1 : 1 ≤ d)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    Tendsto (fun i =>
      (∑ P : Pairing (univ : Finset (H i)),
          (#{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert i h = v} : ℝ)) /
        Fintype.card (Pairing (univ : Finset (H i))))
      l (𝓝 (((d : ℝ) - 1) / 2)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let g : ℝ → ℝ := fun t => d * (d - 1) / (2 * (d - t))
  have hg : ContinuousAt g 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using hd')
  have hg0 : g 0 = ((d : ℝ) - 1) / 2 := by
    simp only [g]
    field_simp
    ring
  refine tendsto_of_eventually_eq_comp_one_div hn hg hg0 ?_
  filter_upwards [hn.eventually_ge_atTop 2, hH] with i hi hHi
  obtain ⟨n, hV⟩ : ∃ n, Fintype.card (V i) = n := ⟨_, rfl⟩
  rw [hV] at hi
  have hcard : Fintype.card (H i) = n * d := by rw [card_eq_mul_of_regular (vert i) (hd i), hV]
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hi
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  rw [sum_card_loops_div_card_of_regular (vert i) (hd i) hHi (by rw [hcard]; nlinarith), hcard,
    hV]
  simp only [g, Nat.cast_choose_two]
  push_cast
  have h1 : (n : ℝ) * d - 1 ≠ 0 := by nlinarith
  have h2 : (d : ℝ) - 1 / n ≠ 0 := by
    intro h
    field_simp at h
    nlinarith
  field_simp

/-- **The configuration model has `O(1)` double edges**: for a family of `d`-regular configuration
models (`d ≥ 1`) with `|V i| → ∞` vertices and an even number of half-edges, the mean number of
ordered pairs of parallel blocks of a uniform pairing tends to `(d - 1)² / 2`, i.e. `(d - 1)² / 4`
double edges. -/
theorem tendsto_sum_card_parallel_div_card (hd : ∀ i v, #{h | vert i h = v} = d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop) (hd1 : 1 ≤ d)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    Tendsto (fun i =>
      (∑ P : Pairing (univ : Finset (H i)),
          (#{p ∈ P.val.parts.offDiag | #(p.1.image (vert i)) = 2 ∧
            p.1.image (vert i) = p.2.image (vert i)} : ℝ)) /
        Fintype.card (Pairing (univ : Finset (H i))))
      l (𝓝 (((d : ℝ) - 1) ^ 2 / 2)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let g : ℝ → ℝ := fun t => (1 - t) * (d * (d - 1)) ^ 2 / (2 * ((d - t) * (d - 3 * t)))
  have hg : ContinuousAt g 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using mul_ne_zero hd' hd')
  have hg0 : g 0 = ((d : ℝ) - 1) ^ 2 / 2 := by
    simp only [g, mul_zero, sub_zero]
    field_simp
  refine tendsto_of_eventually_eq_comp_one_div hn hg hg0 ?_
  filter_upwards [hn.eventually_ge_atTop 4, hH] with i hi hHi
  obtain ⟨n, hV⟩ : ∃ n, Fintype.card (V i) = n := ⟨_, rfl⟩
  rw [hV] at hi
  have hcard : Fintype.card (H i) = n * d := by rw [card_eq_mul_of_regular (vert i) (hd i), hV]
  have hn2 : (4 : ℝ) ≤ n := by exact_mod_cast hi
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  rw [sum_card_parallel_div_card_of_regular (vert i) (hd i) hHi (by rw [hcard]; nlinarith), hcard,
    hV]
  simp only [g, Nat.cast_choose_two]
  push_cast [Nat.cast_sub hd1]
  have ht : 1 / (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn2
  have h1 : (n : ℝ) * d - 1 ≠ 0 := by nlinarith
  have h3 : (n : ℝ) * d - 3 ≠ 0 := by nlinarith
  have h5 : (d : ℝ) - 1 / n ≠ 0 := by linarith
  have h6 : (d : ℝ) - 3 * (1 / n) ≠ 0 := by linarith
  field_simp

end Limit

end Finpartition.Pairing
