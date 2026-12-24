/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Function values from the sign of a derivative

* `apply_le_apply_of_forall_deriv_mul_sub_nonpos`: a function with `f' x * (x - x₀) ≤ 0` for all `x`
  has its maximum at `x₀`.
* `exists_gt_of_hasDerivAt_pos`: a positive derivative at `a` gives a point `x > a` with
  `f a < f x`.
* `deriv_sub_deriv_gt_of_convex`: for a convex function vanishing at `0`, a lower bound on `ψ λ` or
  on `ψ (-λ)` separates the derivatives at `λ` and `-λ` (Talagrand, last line of the proof of
  Proposition 1.9.7).
* `IsLocalMinOn.hasDerivWithinAt_Ici_nonneg`, `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos`: the
  one-sided first-derivative test at a minimum. Current Mathlib has both under these names and
  with these statements; the pinned version does not, so drop them at the next Mathlib update.
-/

@[expose] public section

/-- **The maximum from the sign of the derivative.** If `f' x * (x - x₀) ≤ 0` for all `x`, then `f`
does not decrease before `x₀` and does not increase after `x₀`, so `f x ≤ f x₀`. -/
lemma apply_le_apply_of_forall_deriv_mul_sub_nonpos {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, f' x * (x - x₀) ≤ 0) (x : ℝ) : f x ≤ f x₀ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  rcases le_total x₀ x with hx | hx
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀) hc.continuousOn
      (fun y _ => (hf y).hasDerivWithinAt) (fun y hy => ?_) Set.self_mem_Ici hx hx
    rw [interior_Ici] at hy
    exact nonpos_of_mul_nonpos_left (h y) (sub_pos.2 hy)
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic x₀) hc.continuousOn
      (fun y _ => (hf y).hasDerivWithinAt) (fun y hy => ?_) hx Set.self_mem_Iic hx
    rw [interior_Iic] at hy
    exact nonneg_of_mul_nonpos_left (h y) (sub_neg.2 hy)

/-- A positive derivative at `a` gives a point to the right of `a` where `f` is larger. -/
lemma exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {c a : ℝ} (hd : HasDerivAt f c a) (hc : 0 < c) :
    ∃ x : ℝ, a < x ∧ f a < f x := by
  have ht := hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hc)
  rcases (ht.and self_mem_nhdsWithin).exists with ⟨t, ht_slope, ht_pos⟩
  refine ⟨a + t, lt_add_of_pos_right a ht_pos, ?_⟩
  rw [smul_eq_mul] at ht_slope
  exact sub_pos.1 ((mul_pos_iff_of_pos_left (inv_pos.2 ht_pos)).1 ht_slope)

/-- **Derivative separation from a one-sided bound.**  Let `ψ` be convex on `[-λ, λ]` with
`ψ 0 = 0`, with derivatives `d₋`, `d₀`, `d₊` at `-λ`, `0`, `λ`.  If `ψ λ > λ d₀ + c λ`, or
`ψ (-λ) > -λ d₀ + c λ`, then `d₊ - d₋ > c`.  (Talagrand, last line of the proof of
Proposition 1.9.7.) -/
theorem deriv_sub_deriv_gt_of_convex {ψ : ℝ → ℝ} {lam c dm d0 dp : ℝ} (hlam : 0 < lam)
    (hc : ConvexOn ℝ (Set.Icc (-lam) lam) ψ) (hdm : HasDerivAt ψ dm (-lam))
    (hd0 : HasDerivAt ψ d0 0) (hdp : HasDerivAt ψ dp lam) (h0 : ψ 0 = 0)
    (h : lam * d0 + c * lam < ψ lam ∨ -lam * d0 + c * lam < ψ (-lam)) :
    c < dp - dm := by
  have hm : -lam ∈ Set.Icc (-lam) lam := ⟨le_rfl, by linarith⟩
  have hz : (0 : ℝ) ∈ Set.Icc (-lam) lam := ⟨by linarith, hlam.le⟩
  have hp : lam ∈ Set.Icc (-lam) lam := ⟨by linarith, le_rfl⟩
  have hneg : -lam < 0 := by linarith
  have s1 := hc.le_slope_of_hasDerivAt hm hz hneg hdm
  have s2 := hc.slope_le_of_hasDerivAt hm hz hneg hd0
  have s3 := hc.le_slope_of_hasDerivAt hz hp hlam hd0
  have s4 := hc.slope_le_of_hasDerivAt hz hp hlam hdp
  rw [slope_def_field, h0, zero_sub, zero_sub, neg_neg] at s1 s2
  rw [slope_def_field, h0, sub_zero, sub_zero] at s3 s4
  rw [le_div_iff₀ hlam] at s1
  rw [div_le_iff₀ hlam] at s2 s4
  rw [le_div_iff₀ hlam] at s3
  rcases h with h | h <;> nlinarith
