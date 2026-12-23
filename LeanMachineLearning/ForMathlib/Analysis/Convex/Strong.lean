/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Uniform midpoint convexity

The hypothesis of the log-concave concentration and Poincaré inequalities is the uniform midpoint
convexity `κ ‖(x - y) / 2‖² ≤ (H x + H y) / 2 - H ((x + y) / 2)` on a convex set.

* `StrongConvexOn.midpoint_gap_le`: a `2 κ`-strongly convex function satisfies it (Talagrand,
  Eq. (3.4)).
* `midpoint_gap_half_sq_norm`: the Gaussian potential `‖x‖² / 2` satisfies it with `κ = 1 / 2`.
* `ConcaveOn.midpoint_gap_le_neg`: if `g + κ ‖·‖²` is concave on `C` (in an inner product space),
  then `-g` satisfies it.
* `concaveOn_mul_norm_sq_linear_sub_mul_norm_sq`: for a linear contraction `L`, `t ≤ δ` and
  `0 ≤ δ`, `z ↦ t ‖L z‖² - δ ‖z‖²` is concave; hence
  (`ConcaveOn.add_mul_norm_sq_linear_contractive`) adding `t ‖L z‖²` to `g` keeps
  `g + κ ‖·‖²`-concavity with the margin lowered to `κ - δ`.
* `ConcaveOn.comp_linear_contractive_sub_mul_norm_sq`: if `g - t ‖·‖²` is concave and `T` is a
  linear contraction, then `g ∘ T - t ‖·‖²` is concave, for `t ≥ 0`.
-/

@[expose] public section

open Set

/-- A `2 κ`-strongly convex function satisfies the uniform midpoint convexity inequality used for
log-concave concentration (Talagrand, Eq. (3.4)). -/
theorem StrongConvexOn.midpoint_gap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {H : E → ℝ} {κ : ℝ} (hH : StrongConvexOn C (2 * κ) H) {x y : E} (hx : x ∈ C)
    (hy : y ∈ C) :
    κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)) := by
  have h := hH.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [← smul_add] at h
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith

/-- If `z ↦ g z + κ ‖z‖²` is concave on `C` in a real inner product space, then `-g` satisfies the
uniform midpoint convexity inequality `(3.4)` with constant `κ`. -/
theorem ConcaveOn.midpoint_gap_le_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {g : E → ℝ} {κ : ℝ} (hg : ConcaveOn ℝ C fun z => g z + κ * ‖z‖ ^ 2)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (-g x + -g y) / 2 - -g ((1 / 2 : ℝ) • (x + y)) := by
  have hsc : StrongConcaveOn C (2 * κ) g :=
    (strongConcaveOn_iff_convex (s := C) (m := 2 * κ) (f := g)).2 (by
      simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hg)
  exact StrongConvexOn.midpoint_gap_le hsc.neg hx hy

/-- **Midpoint identity for the squared norm** (the parallelogram law):
`‖(x - y) / 2‖² = (‖x‖² + ‖y‖²) / 2 - ‖(x + y) / 2‖²`. -/
theorem norm_half_smul_sub_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ x y
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  nlinarith

/-- The Gaussian potential `‖x‖² / 2` satisfies the uniform midpoint convexity inequality with
`κ = 1 / 2` (with equality); this is the hypothesis of the log-concave Poincaré and
concentration inequalities for a standard Gaussian. -/
theorem midpoint_gap_half_sq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤
      (‖x‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2) / 2 - ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 / 2 := by
  rw [norm_half_smul_sub_sq_eq]
  linarith

private theorem linear_norm_sq_convex_comb {E N : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (φ : E →ₗ[ℝ] N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : E) :
    a * ‖φ u‖ ^ 2 + b * ‖φ v‖ ^ 2 - ‖φ (a • u + b • v)‖ ^ 2 = a * b * ‖φ (u - v)‖ ^ 2 := by
  rw [map_add, map_smul, map_smul, map_sub, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  ring_nf

/-- For a linear contraction `L : E →ₗ[ℝ] F` between real inner product spaces (`‖L z‖ ≤ ‖z‖`),
`t ≤ δ` and `0 ≤ δ`, `z ↦ t ‖L z‖² - δ ‖z‖²` is concave on the whole space (`t` may be
negative). -/
theorem concaveOn_mul_norm_sq_linear_sub_mul_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F)
    (hL : ∀ z : E, ‖L z‖ ≤ ‖z‖) {t δ : ℝ} (hδ : 0 ≤ δ) (htδ : t ≤ δ) :
    ConcaveOn ℝ Set.univ fun z : E => t * ‖L z‖ ^ 2 - δ * ‖z‖ ^ 2 := by
  have hq : ∀ z : E, 0 ≤ δ * ‖z‖ ^ 2 - t * ‖L z‖ ^ 2 := fun z => by
    have h1 : ‖L z‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hL z) 2
    rcases le_total 0 t with ht | ht
    · nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖L z‖]
    · nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖L z‖]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hE := linear_norm_sq_convex_comb (LinearMap.id (R := ℝ) (M := E)) ha hb hab x y
  have hF := linear_norm_sq_convex_comb L ha hb hab x y
  simp only [LinearMap.id_apply] at hE
  have hnonneg : 0 ≤ a * b * (δ * ‖x - y‖ ^ 2 - t * ‖L (x - y)‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (hq (x - y))
  simp only [smul_eq_mul]
  nlinarith

/-- Adding `t ‖L z‖²` (`t ≤ δ`, `0 ≤ δ`) to a `2 κ`-strongly concave function preserves concavity
with margin `κ - δ` (`ConcaveOn ℝ C fun z => (g z + t ‖L z‖²) + (κ - δ) ‖z‖²`). -/
theorem ConcaveOn.add_mul_norm_sq_linear_contractive {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {C : Set E}
    {g : E → ℝ} {κ : ℝ} (hg : ConcaveOn ℝ C fun z => g z + κ * ‖z‖ ^ 2)
    (L : E →ₗ[ℝ] F) (hL : ∀ z : E, ‖L z‖ ≤ ‖z‖) {t δ : ℝ} (hδ : 0 ≤ δ) (htδ : t ≤ δ) :
    ConcaveOn ℝ C fun z => g z + t * ‖L z‖ ^ 2 + (κ - δ) * ‖z‖ ^ 2 := by
  have hadd := hg.add ((concaveOn_mul_norm_sq_linear_sub_mul_norm_sq L hL hδ htδ).subset
    (Set.subset_univ C) hg.1)
  convert hadd using 2 with z
  simp only [Pi.add_apply]
  ring

/-- **Strong concavity under a contraction of the variable.** Let `g - t ‖·‖²` be concave on `C`,
with `t ≥ 0`, and let `T` be a linear contraction that maps the convex set `D` into `C`. Then
`g ∘ T - t ‖·‖²` is concave on `D`. Without the quadratic term this is the composition with a linear
map, and `t ‖T z‖² - t ‖z‖²` is concave. -/
theorem ConcaveOn.comp_linear_contractive_sub_mul_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {C : Set F} {D : Set E}
    {g : F → ℝ} {t : ℝ} (hg : ConcaveOn ℝ C fun z => g z - t * ‖z‖ ^ 2) (ht : 0 ≤ t)
    (T : E →ₗ[ℝ] F) (hT : ∀ z : E, ‖T z‖ ≤ ‖z‖) (hD : Convex ℝ D) (hDC : Set.MapsTo T D C) :
    ConcaveOn ℝ D fun z => g (T z) - t * ‖z‖ ^ 2 := by
  have hadd := ((hg.comp_linearMap T).subset hDC hD).add
    ((concaveOn_mul_norm_sq_linear_sub_mul_norm_sq T hT ht le_rfl).subset (Set.subset_univ D) hD)
  convert hadd using 2 with z
  simp only [Pi.add_apply, Function.comp_apply]
  ring
