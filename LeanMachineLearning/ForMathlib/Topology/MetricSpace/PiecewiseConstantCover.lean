/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform approximation by finitely many piecewise constant functions

Let the domain `X` be divided into finitely many cells. If every function of a class is close on
each cell to one of `k` given values, then the class is close to the `k ^ N` functions which are
constant on the `N` cells and have these values. The functions of the class which are `ρ`-Lipschitz
on the cube `[-R, R] ^ d` are an example. Here the number of cells is exponential in `d`.

## Main results

* `exists_finset_card_le_pow_forall_dist_le`: the general statement.
* `exists_finset_card_le_pow_forall_abs_sub_le_of_lipschitzOnWith`: bounded Lipschitz functions on a
  cube.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorem 16.1.
-/

public section

open scoped NNReal

/-- **Approximation by piecewise constant functions.** Let `c x` be the cell of the point `x`. If
for each function of the class `F` and each cell one of the values in `V` has distance at most `ε`
from the values of the function on the cell, then at most `V.card ^ N` functions are enough to
approximate the class uniformly with the error `ε`, where `N` is the number of cells. -/
theorem exists_finset_card_le_pow_forall_dist_le {X Y κ : Type*} [PseudoMetricSpace Y] [Fintype κ]
    (c : X → κ) (V : Finset Y) {F : Set (X → Y)} {ε : ℝ}
    (h : ∀ f ∈ F, ∀ i, ∃ v ∈ V, ∀ x, c x = i → dist (f x) v ≤ ε) :
    ∃ G : Finset (X → Y), G.card ≤ V.card ^ Fintype.card κ ∧
      ∀ f ∈ F, ∃ g ∈ G, ∀ x, dist (f x) (g x) ≤ ε := by
  classical
  refine ⟨(Fintype.piFinset fun _ : κ ↦ V).image fun v x ↦ v (c x),
    Finset.card_image_le.trans_eq (by simp [Fintype.card_piFinset]), fun f hf ↦ ?_⟩
  choose v hv hfv using h f hf
  exact ⟨fun x ↦ v (c x), Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hv),
    fun x ↦ hfv (c x) x rfl⟩

/-- The midpoints of `N` intervals of equal length in `[-R, R]` have distance at most `R / N` from
the points of `[-R, R]`. -/
private theorem exists_abs_sub_midpoint_le {N : ℕ} (hN : N ≠ 0) {R x : ℝ} (hx : |x| ≤ R) :
    ∃ i : Fin N, |x - (-R + (2 * i + 1) * (R / N))| ≤ R / N := by
  have hN₀ : (0 : ℝ) < N := by positivity
  have hxR := abs_le.1 hx
  rcases ((abs_nonneg x).trans hx).eq_or_lt with hR | hR
  · refine ⟨⟨0, Nat.pos_of_ne_zero hN⟩, ?_⟩
    simp [← hR, abs_nonpos_iff.1 (hx.trans_eq hR.symm)]
  · let w := 2 * R / N
    have hw : 0 < w := by positivity
    have hwN : w * N = 2 * R := by simp only [w]; field_simp
    have hRw : R / N = w / 2 := by simp only [w]; ring
    rcases hxR.2.eq_or_lt with h | h
    · refine ⟨⟨N - 1, by omega⟩, ?_⟩
      have hcast : ((N - 1 : ℕ) : ℝ) = N - 1 := Nat.cast_pred (Nat.pos_of_ne_zero hN)
      rw [hRw, hcast, abs_le]
      constructor <;> nlinarith
    · have h0 : 0 ≤ (x + R) / w := div_nonneg (by linarith) hw.le
      have h1 := (le_div_iff₀ hw).1 (Nat.floor_le h0)
      have h2 := (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one ((x + R) / w))
      refine ⟨⟨⌊(x + R) / w⌋₊, (Nat.floor_lt h0).2 ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hw]
        linarith
      · rw [hRw, abs_le]
        constructor <;> linarith

/-- The midpoints of the intervals are in `[-R, R]`. -/
private theorem abs_midpoint_le {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (i : Fin N) :
    |-R + (2 * i + 1) * (R / N)| ≤ R := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast i.pos
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hRN : 0 ≤ R / N := by positivity
  have hmul : N * (R / N) = R := by field_simp
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- **Bounded Lipschitz functions on a cube.** Consider the functions which are `ρ`-Lipschitz for
the maximum norm on the cube `[-R, R] ^ d` and have values in `[-B, B]` there. If `2 ρ R ≤ N ε` and
`2 B ≤ k ε` for positive integers `N` and `k`, then `k ^ (N ^ d)` functions are enough to
approximate all of them with the error `ε`, uniformly on the cube. -/
theorem exists_finset_card_le_pow_forall_abs_sub_le_of_lipschitzOnWith {ι : Type*} [Fintype ι]
    {ρ : ℝ≥0} {R B ε : ℝ} (hR : 0 ≤ R) {N k : ℕ} (hN : N ≠ 0) (hk : k ≠ 0)
    (hρ : 2 * (ρ * R) ≤ N * ε) (hB : 2 * B ≤ k * ε) :
    ∃ G : Finset ((ι → ℝ) → ℝ), G.card ≤ k ^ N ^ Fintype.card ι ∧
      ∀ f : (ι → ℝ) → ℝ, LipschitzOnWith ρ f {x | ∀ i, |x i| ≤ R} →
        (∀ x, (∀ i, |x i| ≤ R) → |f x| ≤ B) →
          ∃ g ∈ G, ∀ x, (∀ i, |x i| ≤ R) → |f x - g x| ≤ ε := by
  classical
  let Q := {x : ι → ℝ | ∀ i, |x i| ≤ R}
  let m (n : ℕ) (r : ℝ) (i : Fin n) : ℝ := -r + (2 * i + 1) * (r / n)
  choose c hc using fun (x : Q) i ↦ exists_abs_sub_midpoint_le hN (x.property i)
  have hmQ (j : ι → Fin N) : (fun i ↦ m N R (j i)) ∈ Q := fun i ↦ abs_midpoint_le hR (j i)
  obtain ⟨G, hG, h⟩ := exists_finset_card_le_pow_forall_dist_le c (Finset.univ.image (m k B))
    (F := {f | ∃ f' : (ι → ℝ) → ℝ, LipschitzOnWith ρ f' Q ∧ (∀ x ∈ Q, |f' x| ≤ B) ∧
      f = fun x : Q ↦ f' x}) (ε := ε) (by
    rintro _ ⟨f, hf, hfB, rfl⟩ j
    obtain ⟨l, hl⟩ := exists_abs_sub_midpoint_le hk (hfB _ (hmQ j))
    refine ⟨m k B l, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
    rintro x rfl
    have hN₀ : (0 : ℝ) < N := by positivity
    have hk₀ : (0 : ℝ) < k := by positivity
    have h1 : dist (f x) (f fun i ↦ m N R (c x i)) ≤ ρ * (R / N) :=
      (hf.dist_le_mul _ x.property _ (hmQ _)).trans (mul_le_mul_of_nonneg_left
        ((dist_pi_le_iff (by positivity)).2 fun i ↦ hc x i) ρ.coe_nonneg)
    have h2 : ρ * (R / N) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hN₀]
      linarith
    have h3 : B / k ≤ ε / 2 := by
      rw [div_le_iff₀ hk₀]
      linarith
    have h4 : dist (f fun i ↦ m N R (c x i)) (m k B l) ≤ B / k := hl
    linarith [dist_triangle (f x) (f fun i ↦ m N R (c x i)) (m k B l)])
  refine ⟨G.image fun g x ↦ if hx : x ∈ Q then g ⟨x, hx⟩ else 0,
    Finset.card_image_le.trans (hG.trans ?_), fun f hf hfB ↦ ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (Finset.card_image_le.trans_eq (by simp)) _
  · obtain ⟨g, hg, hfg⟩ := h _ ⟨f, hf, hfB, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ hg, fun x hx ↦ ?_⟩
    have hx' : x ∈ Q := hx
    simpa only [dite_eq_left hx', Real.dist_eq] using hfg ⟨x, hx'⟩
