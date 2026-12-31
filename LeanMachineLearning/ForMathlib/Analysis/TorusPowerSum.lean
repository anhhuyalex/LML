/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Power sums over discrete tori

The sum of `r(x) ^ (-α)` over the nonzero points `x` of the torus `(ℤ / L) ^ d`, where `r(x)` is a
distance to `0`, tends to infinity with the side `L` if `α ≤ d`. For `α > d` it is bounded, by the
convergence of the corresponding sum over `ℤ ^ d` (`ZLattice.summable_norm_rpow`).

## Main results

* `ZMod.mul_sum_inv_le_sum_pi`: a lower bound for sums over the torus by a harmonic sum.
* `ZMod.inv_pow_mul_log_le_sum_pi_rpow_neg`: a logarithmic lower bound for the power sums, `α ≤ d`.
* `ZMod.tendsto_sum_pi_rpow_neg_atTop`: the divergence of the power sums for `α ≤ d`.
-/

public section

open Filter Finset

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The residues of the numbers up to `L / 2` are different. -/
private theorem natCast_inj_of_le_half {L : ℕ} {a b : ℕ} (ha : a ≤ L / 2) (hb : b ≤ L / 2)
    (hab : (a : ZMod L) = b) : a = b := by
  simpa [valMinAbs_natCast_of_le_half ha, valMinAbs_natCast_of_le_half hb] using
    congrArg valMinAbs hab

omit [Nonempty ι] in
/-- There are `(k + 1) ^ (d - 1)` points with the coordinate `k + 1` at `i₀` and the other
coordinates in `[0, k]`. -/
private theorem card_piFinset_face {L k : ℕ} (hk : k < L / 2) (i₀ : ι) :
    #(Fintype.piFinset fun i => if i = i₀ then {((k + 1 : ℕ) : ZMod L)} else
      (range (k + 1)).image Nat.cast) = (k + 1) ^ (Fintype.card ι - 1) := by
  have h1 : #((range (k + 1)).image (Nat.cast : ℕ → ZMod L)) = k + 1 := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact natCast_inj_of_le_half (by omega) (by omega) hab
  rw [Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl i₀]
  have h2 : ∀ i ∈ ({i₀} : Finset ι)ᶜ, #(if i = i₀ then {((k + 1 : ℕ) : ZMod L)} else
      (range (k + 1)).image Nat.cast) = k + 1 := fun i hi => by
    rw [ite_eq_right (by simpa using hi), h1]
  rw [prod_congr rfl h2, prod_const, card_compl, card_singleton]
  simp

/-- **A sum over the torus and the harmonic sum.** Let `f ≥ 0` be a function on `(ℤ / L) ^ d` with
`c / k ^ d ≤ f x` for all nonzero points `x` whose coordinates are at most `k` in absolute value,
`1 ≤ k ≤ L / 2`. Then `c ∑ 1 / k ≤ ∑ f x`, where the first sum is over `1 ≤ k ≤ L / 2`. For each `k`
there are at least `k ^ (d - 1)` points with the first coordinate `k` and the others in `[0, k)`. -/
theorem mul_sum_inv_le_sum_pi {L : ℕ} [NeZero L] {f : (ι → ZMod L) → ℝ} (hf : ∀ x, 0 ≤ f x) {c : ℝ}
    (h : ∀ k : ℕ, 0 < k → k ≤ L / 2 → ∀ x : ι → ZMod L, x ≠ 0 →
      (∀ i, (x i).valMinAbs.natAbs ≤ k) → c / k ^ Fintype.card ι ≤ f x) :
    c * ∑ k ∈ range (L / 2), ((k : ℝ) + 1)⁻¹ ≤ ∑ x, f x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- the points with the coordinate `k + 1` at `i₀` and the other coordinates in `[0, k]`
  set T : ℕ → Finset (ι → ZMod L) := fun k => Fintype.piFinset fun i =>
    if i = i₀ then {((k + 1 : ℕ) : ZMod L)} else (range (k + 1)).image Nat.cast with hT
  have hT0 {k : ℕ} {x : ι → ZMod L} (hx : x ∈ T k) : x i₀ = (k + 1 : ℕ) := by
    simpa using Fintype.mem_piFinset.1 hx i₀
  have hle {k : ℕ} (hk : k ∈ range (L / 2)) {x : ι → ZMod L} (hx : x ∈ T k) :
      c / ((k + 1 : ℕ) : ℝ) ^ Fintype.card ι ≤ f x := by
    have hk := mem_range.1 hk
    refine h (k + 1) k.succ_pos (by omega) x (fun h0 => ?_) fun i => ?_
    · have h1 := hT0 hx
      rw [h0, Pi.zero_apply, ← Nat.cast_zero] at h1
      exact absurd (natCast_inj_of_le_half (Nat.zero_le _) (by omega) h1) (by omega)
    · by_cases hi : i = i₀
      · rw [hi, hT0 hx, valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
      · have h1 := Fintype.mem_piFinset.1 hx i
        rw [ite_eq_right hi] at h1
        obtain ⟨a, ha, hax⟩ := mem_image.1 h1
        have ha := mem_range.1 ha
        rw [← hax, valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
        omega
  have hdisj : (range (L / 2) : Set ℕ).PairwiseDisjoint T := fun a ha b hb hab => by
    simp only [coe_range, Set.mem_Iio] at ha hb
    refine disjoint_left.2 fun x hxa hxb => hab ?_
    have := natCast_inj_of_le_half (by omega) (by omega) ((hT0 hxa).symm.trans (hT0 hxb))
    omega
  calc c * ∑ k ∈ range (L / 2), ((k : ℝ) + 1)⁻¹ =
        ∑ k ∈ range (L / 2), ∑ _x ∈ T k, c / ((k + 1 : ℕ) : ℝ) ^ Fintype.card ι := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
        rw [sum_const, nsmul_eq_mul, card_piFinset_face (mem_range.1 hk), hd,
          Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]
        push_cast
        field_simp
    _ ≤ ∑ k ∈ range (L / 2), ∑ x ∈ T k, f x :=
        sum_le_sum fun k hk => sum_le_sum fun x hx => hle hk hx
    _ = ∑ x ∈ (range (L / 2)).biUnion T, f x := (sum_biUnion hdisj).symm
    _ ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg hf

/-- **A logarithmic lower bound for the power sums over the torus.** Let `r x > 0` be a distance of
the nonzero points `x` of the torus `(ℤ / L) ^ d` to `0`, with `r x ≤ D k` if all coordinates of `x`
are at most `k` in absolute value, `D ≥ 1`. If `0 ≤ α ≤ d`, then the sum of `r x ^ (-α)` over the
nonzero points is at least `log (L / 2) / D ^ d`. The bound does not depend on `α`. -/
theorem inv_pow_mul_log_le_sum_pi_rpow_neg {L : ℕ} [NeZero L] {r : (ι → ZMod L) → ℝ} {D α : ℝ}
    (hD : 1 ≤ D) (hα : 0 ≤ α) (hαd : α ≤ Fintype.card ι) (hr0 : ∀ x, x ≠ 0 → 0 < r x)
    (hr : ∀ x (k : ℕ), (∀ i, (x i).valMinAbs.natAbs ≤ k) → r x ≤ D * k) :
    (D ^ Fintype.card ι)⁻¹ * Real.log (L / 2) ≤ ∑ x, if x = 0 then 0 else r x ^ (-α) := by
  have hlog : Real.log (L / 2) ≤ ∑ k ∈ range (L / 2), ((k : ℝ) + 1)⁻¹ := by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have h1 : (L : ℝ) / 2 ≤ ((L / 2 + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ two_pos]
      exact_mod_cast (by omega : L ≤ (L / 2 + 1) * 2)
    refine (Real.log_le_log (by positivity) h1).trans ((log_add_one_le_harmonic _).trans_eq ?_)
    simp [harmonic]
  refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (mul_sum_inv_le_sum_pi (fun x => ?_) fun k hk _ x hx hxk => ?_)
  · split_ifs with hx
    exacts [le_rfl, Real.rpow_nonneg (hr0 x hx).le _]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [ite_eq_right hx]
    calc (D ^ Fintype.card ι)⁻¹ / (k : ℝ) ^ Fintype.card ι =
          (D * k) ^ (-(Fintype.card ι : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, div_eq_mul_inv]
      _ ≤ (D * k) ^ (-α) := Real.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le hD hk1) (neg_le_neg hαd)
      _ ≤ r x ^ (-α) := Real.rpow_le_rpow_of_nonpos (hr0 x hx) (hr x k hxk) (neg_nonpos.2 hα)

/-- **The power sums over the torus diverge for `α ≤ d`.** Let `r L x > 0` be a distance of the
nonzero points `x` of the torus `(ℤ / L) ^ d` to `0`, with `r L x ≤ C k` if all coordinates of `x`
are at most `k` in absolute value. If `0 ≤ α ≤ d`, then the sum of `r L x ^ (-α)` over the nonzero
points tends to infinity with the side `L = n + 1`. -/
theorem tendsto_sum_pi_rpow_neg_atTop {r : ∀ L : ℕ, (ι → ZMod L) → ℝ} {C α : ℝ}
    (hα : 0 ≤ α) (hαd : α ≤ Fintype.card ι) (hr0 : ∀ L x, x ≠ 0 → 0 < r L x)
    (hr : ∀ L x (k : ℕ), (∀ i, (x i).valMinAbs.natAbs ≤ k) → r L x ≤ C * k) :
    Tendsto (fun n : ℕ => ∑ x : ι → ZMod (n + 1), if x = 0 then 0 else r (n + 1) x ^ (-α))
      atTop atTop := by
  have hD : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine tendsto_atTop_mono (fun n => inv_pow_mul_log_le_sum_pi_rpow_neg (D := max C 1)
    (le_max_right _ _) hα hαd (hr0 _) fun x k hk => (hr _ x k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
    (Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp ?_))
  exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_div_const two_pos

end ZMod
