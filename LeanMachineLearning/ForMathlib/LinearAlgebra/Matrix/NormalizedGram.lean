/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Order.Star.Real

/-!
# The normalized Gram matrix

For vectors `x a : ι → ℝ` the normalized Gram matrix has the entries `(∑ i, x a i * x b i) / n`,
where `n` is the number of coordinates. The index set of the vectors can be infinite.

## Main definitions

* `Matrix.normalizedGram`: the Gram matrix divided by the number of coordinates.

## Main results

* `Matrix.normalizedGram_posSemidef`: the normalized Gram matrix is positive semidefinite.
-/

@[expose] public section

namespace Matrix

/-- The Gram matrix of the vectors `x a`, divided by the number of coordinates:
`(∑ i, x a i * x b i) / n`. -/
noncomputable def normalizedGram {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) : Matrix A A ℝ :=
  fun a b => (∑ i, x a i * x b i) / Fintype.card ι

theorem normalizedGram_def {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) :
    normalizedGram x = fun a b => (∑ i, x a i * x b i) / Fintype.card ι := rfl

theorem normalizedGram_apply {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) (a b : A) :
    normalizedGram x a b = (∑ i, x a i * x b i) / Fintype.card ι := rfl

/-- Each entry of the normalized Gram matrix is a measurable function of the vectors. -/
@[fun_prop]
theorem measurable_normalizedGram_apply {A ι : Type*} [Fintype ι] (a b : A) :
    Measurable fun x : A → ι → ℝ => normalizedGram x a b := by
  simp only [normalizedGram_apply]
  fun_prop

/-- The diagonal of the normalized Gram matrix contains the mean squared coordinates. -/
theorem normalizedGram_self {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) (a : A) :
    normalizedGram x a a = (∑ i, x a i ^ 2) / Fintype.card ι := by
  simp only [normalizedGram_apply, sq]

/-- The normalized Gram matrix is symmetric. -/
theorem normalizedGram_symm {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) :
    (normalizedGram x).IsSymm := by
  ext a b
  simp only [transpose_apply, normalizedGram_apply, mul_comm]

/-- The normalized Gram matrix is positive semidefinite. -/
theorem normalizedGram_posSemidef {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) :
    (normalizedGram x).PosSemidef := by
  have h := (posSemidef_self_mul_conjTranspose (of x)).smul
    (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))
  convert h using 1
  ext a b
  simp [normalizedGram_apply, Matrix.mul_apply, div_eq_inv_mul]

end Matrix
