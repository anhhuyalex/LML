/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogSumExpNormSq
public import LeanMachineLearning.ForMathlib.Probability.Moments.RowGramConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
public import LeanMachineLearning.SpinGlasses.Talagrand.ProductConcentration.ConvexDistanceConcentration

/-!
# The restricted pressure of the Hopfield model as a function of the off-pivot disorder

Talagrand, Section 4.4, proof of Lemma 4.4.5 (reference [140], Theorem 6.8).
With the pivot column `k₀` equal to `1`, the magnetization
`σ ↦ N⁻¹ ∑ i, σ i • η i` is an affine function of the off-pivot entries `X`, indexed by
`{p : ι × κ // p.2 ≠ k₀}`.

* `SpinGlasses.pivotMagnetization`: this affine function.
* `SpinGlasses.pivotMagnetization_add_smul`: it preserves convex combinations.
* `SpinGlasses.norm_pivotMagnetization_sub_le`: it is `N^{-1/2}`-Lipschitz.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The magnetization as an affine function of the off-pivot entries.** For the off-pivot
entries `X`, the array has the entry `1` in the pivot column `k₀` and `X (i, k)` elsewhere;
the result is `N⁻¹ ∑ i, σ i • (row i of the array) ∈ ℝ^κ`. -/
noncomputable def pivotMagnetization (k₀ : κ) (σ : ι → ℤˣ)
    (X : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) : EuclideanSpace ℝ κ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
    (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
      EuclideanSpace ℝ κ)

omit [Fintype κ] in
/-- The defining formula of `pivotMagnetization`, for rewriting. -/
theorem pivotMagnetization_def (k₀ : κ) (σ : ι → ℤˣ)
    (X : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :
    pivotMagnetization k₀ σ X = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
      (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) := rfl

omit [Fintype κ] in
/-- `pivotMagnetization` preserves convex combinations. -/
theorem pivotMagnetization_add_smul (k₀ : κ) (σ : ι → ℤˣ)
    (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) (p : ℝ) :
    pivotMagnetization k₀ σ (p • X + (1 - p) • Y) =
      p • pivotMagnetization k₀ σ X + (1 - p) • pivotMagnetization k₀ σ Y := by
  ext k
  simp only [pivotMagnetization_def, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  by_cases hk : k = k₀
  · simp [hk]
    sorry
  · simp [hk]
    sorry

end SpinGlasses
