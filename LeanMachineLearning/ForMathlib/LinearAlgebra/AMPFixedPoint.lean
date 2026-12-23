/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Field.Basic

/-!
# Fixed points of approximate message passing with a linear denoiser

The iteration `x⁺ = Y m - b m⁻` with denoiser `m = c x` and Onsager coefficient `b = c` has as
fixed points eigenvectors of `Y`, with eigenvalue `c + c⁻¹` (Krzakala–Zdeborová, (12.123)–(12.125),
where `c = √N / ‖x‖` normalizes onto the sphere).
-/

@[expose] public section

/-- **A fixed point of the normalized power iteration with Onsager correction is an
eigenvector.** -/
theorem LinearMap.apply_eq_inv_add_smul_of_eq_apply_smul_sub {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (Y : V →ₗ[K] V) {c : K} (hc : c ≠ 0) {x : V}
    (h : x = Y (c • x) - c • c • x) : Y x = (c⁻¹ + c) • x := by
  rw [map_smul] at h
  have h' : c • Y x = (1 + c * c) • x := by
    rw [add_smul, one_smul, mul_smul]
    exact sub_eq_iff_eq_add.1 h.symm
  have := congrArg (c⁻¹ • ·) h'
  simp only [inv_smul_smul₀ hc, smul_smul] at this
  rw [this, mul_add, mul_one, inv_mul_cancel_left₀ hc]
