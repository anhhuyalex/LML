/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sums of radial functions over a discrete torus

On the torus `(ℤ / L) ^ ι` let `|x|` be the largest distance of a coordinate of `x` to `0`. For
`1 ≤ n ≤ L / 2` there are at least `n ^ (d - 1)` points with `|x| = n`, where `d` is the dimension.
This gives a lower bound for the sum of a nonnegative function of `|x|`. In particular, the sum of
`|x| ^ (-α)` over `x ≠ 0` is at least `log (L / 2 + 1)` if `α ≤ d`.

## Main results

* `sum_pow_mul_le_sum_torus`: the bound for a nonnegative function of `|x|`.
* `log_le_sum_torus_rpow_neg`: the bound for `|x| ^ (-α)`.
-/

public section

open Finset

variable {ι : Type*} [Fintype ι] {L : ℕ} [NeZero L]

/-- **Sums over the spheres of a discrete torus.** Let `d ≥ 1` be the dimension of the torus
`(ℤ / L) ^ ι` and let `g ≥ 0`. For `M ≤ L / 2` the sum of `n ^ (d - 1) * g n` over `1 ≤ n ≤ M` is at
most the sum of `g |x|` over all `x ≠ 0`, where `|x|` is the largest distance of a coordinate of `x`
to `0`. -/
theorem sum_pow_mul_le_sum_torus [DecidableEq ι] [Nonempty ι] {M : ℕ} (hM : M ≤ L / 2) {g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) :
    ∑ n ∈ Icc 1 M, (n : ℝ) ^ (Fintype.card ι - 1) * g n ≤
      ∑ x : ι → ZMod L with x ≠ 0, g (univ.sup fun i => (x i).valMinAbs.natAbs) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- the points with the coordinate `n` at `i₀` and the other coordinates in `[0, n)`
  let T : ℕ → Finset (ι → ℕ) := fun n => Fintype.piFinset fun j => if j = i₀ then {n} else range n
  have hT {n : ℕ} {y : ι → ℕ} (hy : y ∈ T n) : y i₀ = n ∧ ∀ j, y j ≤ n := by
    have h (j : ι) := Fintype.mem_piFinset.1 hy j
    have h0 : y i₀ = n := by simpa using h i₀
    refine ⟨h0, fun j => ?_⟩
    by_cases hj : j = i₀
    · exact (hj ▸ h0).le
    · exact (by simpa [hj] using h j : y j < n).le
  have hval {n : ℕ} (hn : n ∈ Icc 1 M) {y : ι → ℕ} (hy : y ∈ T n) (j : ι) :
      ((y j : ZMod L)).valMinAbs = y j :=
    ZMod.valMinAbs_natCast_of_le_half (((hT hy).2 j).trans ((mem_Icc.1 hn).2.trans hM))
  have hsup {n : ℕ} (hn : n ∈ Icc 1 M) {y : ι → ℕ} (hy : y ∈ T n) :
      (univ.sup fun i => ((y i : ZMod L)).valMinAbs.natAbs) = n := by
    simp only [hval hn hy, Int.natAbs_natCast]
    exact le_antisymm (Finset.sup_le fun j _ => (hT hy).2 j)
      ((hT hy).1.symm.le.trans (Finset.le_sup (f := y) (mem_univ i₀)))
  have hinj : Set.InjOn (fun (p : Σ _ : ℕ, ι → ℕ) (j : ι) => (p.2 j : ZMod L))
      ((Icc 1 M).sigma T) := by
    rintro ⟨n, y⟩ hp ⟨m, z⟩ hq h
    obtain ⟨hn, hy⟩ := mem_sigma.1 (mem_coe.1 hp)
    obtain ⟨hm, hz⟩ := mem_sigma.1 (mem_coe.1 hq)
    have hyz : y = z := funext fun j => by
      have h1 := congrArg ZMod.valMinAbs (congrFun h j)
      rw [hval hn hy, hval hm hz] at h1
      exact_mod_cast h1
    subst hyz
    obtain rfl : n = m := (hT hy).1.symm.trans (hT hz).1
    rfl
  calc ∑ n ∈ Icc 1 M, (n : ℝ) ^ (Fintype.card ι - 1) * g n
      = ∑ n ∈ Icc 1 M, ∑ y ∈ T n, g (univ.sup fun i => ((y i : ZMod L)).valMinAbs.natAbs) := by
        refine sum_congr rfl fun n hn => ?_
        rw [sum_congr rfl fun y hy => by rw [hsup hn hy], sum_const, nsmul_eq_mul]
        congr 1
        simp [T, Fintype.card_piFinset, apply_ite Finset.card, prod_ite, filter_ne',
          card_erase_of_mem]
    _ = ∑ x ∈ ((Icc 1 M).sigma T).image fun (p : Σ _ : ℕ, ι → ℕ) (j : ι) => (p.2 j : ZMod L),
          g (univ.sup fun i => (x i).valMinAbs.natAbs) := by
        rw [sum_image hinj, sum_sigma]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hg _
        obtain ⟨⟨n, y⟩, hp, rfl⟩ := mem_image.1 hx
        obtain ⟨hn, hy⟩ := mem_sigma.1 hp
        refine mem_filter.2 ⟨mem_univ _, fun h => ?_⟩
        have h1 := hval hn hy i₀
        rw [congrFun h i₀, (hT hy).1, Pi.zero_apply, ZMod.valMinAbs_zero] at h1
        have h2 : 1 ≤ n := (mem_Icc.1 hn).1
        have h3 : n = 0 := by exact_mod_cast h1.symm
        omega

/-- **Slowly decaying powers have a large sum on a torus.** If `α` is at most the dimension `d ≥ 1`
of the torus `(ℤ / L) ^ ι`, then the sum of `|x| ^ (-α)` over all `x ≠ 0` is at least
`log (⌊L / 2⌋ + 1)`. -/
theorem log_le_sum_torus_rpow_neg [DecidableEq ι] [Nonempty ι] {α : ℝ} (hα : α ≤ Fintype.card ι) :
    Real.log ((L / 2 : ℕ) + 1) ≤ ∑ x : ι → ZMod L with x ≠ 0,
      ((univ.sup fun i => (x i).valMinAbs.natAbs : ℕ) : ℝ) ^ (-α) := by
  refine le_trans ?_ (sum_pow_mul_le_sum_torus le_rfl (g := fun n => (n : ℝ) ^ (-α)) fun n =>
    by positivity)
  refine (mod_cast log_add_one_le_harmonic (L / 2) :
    Real.log ((L / 2 : ℕ) + 1) ≤ (harmonic (L / 2) : ℝ)).trans ?_
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
  rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith), ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  rw [Nat.cast_pred Fintype.card_pos]
  linarith
