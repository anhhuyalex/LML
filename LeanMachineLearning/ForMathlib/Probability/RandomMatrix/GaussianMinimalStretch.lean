/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.LeastSingularValue
public import TauCeti.Analysis.Matrix.RowMajor.MinimalStretch
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate

/-!
# Lower tail of the smallest singular value of a Gaussian matrix

## Main statements

* `TauCeti.Probability.measureReal_minimalStretch_le_sqrt_sub_sqrt_sub_le`:
  `P(σ_min(G) ≤ √m - √n - t) ≤ exp (-t² / 2)` for an `m × n` matrix `G` with independent standard
  Gaussian entries, `n ≥ 1` and `t ≥ 0`.

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Theorem II.13.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory EuclideanSpace
open scoped NNReal

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Lower tail of the smallest singular value of a Gaussian matrix.** For an `m × n` matrix `G`
with independent standard Gaussian entries, `n ≥ 1` and every `t ≥ 0`,
`P(σ_min(G) ≤ √m - √n - t) ≤ exp (-t² / 2)`: Gordon's bound on the mean and the one-sided
Gaussian concentration of Lipschitz functions. -/
theorem measureReal_minimalStretch_le_sqrt_sub_sqrt_sub_le [Nonempty n] {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | (toMatrix x).toEuclideanLin.minimalStretch ≤
          √(Fintype.card m : ℝ) - √(Fintype.card n : ℝ) - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  have hmean := sqrt_sub_sqrt_le_integral_minimalStretch (m := m) (n := n)
  have h := measureReal_integral_sub_ge_le_of_lipschitzWith_stdGaussian _
    (lipschitzWith_minimalStretch_toMatrix (𝕜 := ℝ) (m := m) (n := n)) ht
  rw [NNReal.coe_one, one_pow, mul_one] at h
  refine (measureReal_mono fun x hx => ?_).trans h
  rw [Set.mem_ofPred_eq] at hx ⊢
  linarith

end TauCeti.Probability
