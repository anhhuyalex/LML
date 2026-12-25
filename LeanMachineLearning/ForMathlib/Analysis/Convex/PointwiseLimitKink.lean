/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv

/-!
# Pointwise limits of convex functions with a derivative gap at the origin

A pointwise limit of differentiable convex functions can have a corner.  This file proves the
quantitative form used in [Talagrand, Spin Glasses I, Theorem 1.9.6]: if the convex functions
`f i` converge pointwise to `g` near `0` along a nontrivial filter (a sequence, a subsequence or a
net), and there is a fixed `c > 0` such that for every small `λ > 0` the derivative gap
`(f i)'(λ) - (f i)'(-λ)` is at least `c` eventually (the threshold may depend on `λ`; no
uniformity in `λ` and no convergence of the derivatives is assumed), then `g` is not
differentiable at `0`.

The proof compares derivatives with secant slopes on `[λ, 2λ]` and `[-2λ, -λ]`, which converge
to the corresponding secant slopes of `f`; differentiability of `f` at `0` forces both slopes to
be close to `f'(0)` for small `λ`.

## Main declarations

* `not_differentiableAt_of_convexOn_tendsto_of_derivative_gap`: the non-differentiability
  statement.
-/

@[expose] public section

open Set Filter
open scoped Topology

/-- **Pointwise limits of convex functions with a derivative gap are not differentiable.**
Let `f i` be convex and differentiable on `(-r, r)` with derivative `f' i` (for `l`-eventually
all `i`), and suppose `f i` converges to `g` pointwise on `(-r, r)` along a nontrivial filter `l`.
If there is `c > 0` such that for every `λ ∈ (0, r)` the gap `f' i λ - f' i (-λ)` is eventually
(along `l`) at least `c`, then `g` is not differentiable at `0`. -/
theorem not_differentiableAt_of_convexOn_tendsto_of_derivative_gap
    {ι : Type*} {l : Filter ι} [l.NeBot] {f f' : ι → ℝ → ℝ} {g : ℝ → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hconv : ∀ᶠ i in l, ConvexOn ℝ (Ioo (-r) r) (f i))
    (hderiv : ∀ᶠ i in l, ∀ x ∈ Ioo (-r) r, HasDerivAt (f i) (f' i x) x)
    (hlim : ∀ x ∈ Ioo (-r) r, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hgap : ∀ lam ∈ Ioo 0 r, ∀ᶠ i in l, c ≤ f' i lam - f' i (-lam)) :
    ¬ DifferentiableAt ℝ g 0 := by
  intro hg
  have hd := hg.hasDerivAt
  have hlo := (hasDerivAt_iff_isLittleO.mp hd).def (show 0 < c / 16 by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlo
  obtain ⟨lam, hl0, hlt⟩ := exists_between (show 0 < min δ r / 2 by positivity)
  have hlδ : 2 * lam < δ := by linarith [min_le_left δ r]
  have hlr : 2 * lam < r := by linarith [min_le_right δ r]
  have m1 : lam ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have m2 : 2 * lam ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have m3 : -lam ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have m4 : -(2 * lam) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  -- the gap of the derivatives passes to the difference quotients of the limit
  have hge : c * lam ≤ (g (2 * lam) - g lam) - (g (-lam) - g (-(2 * lam))) := by
    refine ge_of_tendsto (((hlim _ m2).sub (hlim _ m1)).sub ((hlim _ m3).sub (hlim _ m4))) ?_
    filter_upwards [hconv, hderiv, hgap lam ⟨hl0, by linarith⟩] with i hci hdi hi
    have hA := hci.le_slope_of_hasDerivAt m1 m2 (by linarith) (hdi _ m1)
    have hB := hci.slope_le_of_hasDerivAt m4 m3 (by linarith) (hdi _ m3)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hA
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hB
    linarith [mul_le_mul_of_nonneg_right hi hl0.le]
  -- the four values of `g` are close to those of the tangent
  have hest (x : ℝ) (hx : |x| ≤ 2 * lam) : |g x - g 0 - x * deriv g 0| ≤ c / 8 * lam := by
    have h := hball (y := x) (by rw [Real.dist_eq, sub_zero]; linarith)
    simp only [Real.norm_eq_abs, smul_eq_mul, sub_zero] at h
    exact h.trans (by nlinarith)
  have hl : |lam| ≤ 2 * lam := by rw [abs_of_pos hl0]; linarith
  have hl' : |2 * lam| ≤ 2 * lam := (abs_of_pos (by positivity)).le
  have e1 := abs_le.1 (hest (2 * lam) hl')
  have e2 := abs_le.1 (hest lam hl)
  have e3 := abs_le.1 (hest (-lam) (by rwa [abs_neg]))
  have e4 := abs_le.1 (hest (-(2 * lam)) (by rwa [abs_neg]))
  linarith [e1.2, e2.1, e3.1, e4.2, mul_pos hc hl0]
