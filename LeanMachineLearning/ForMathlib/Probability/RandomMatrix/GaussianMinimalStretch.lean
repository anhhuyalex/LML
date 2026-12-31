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

* `TauCeti.Probability.measureReal_minimalStretch_le_half_sqrt_sub_le`:
  `P(σ_min(G) ≤ (√m - √n) / 2) ≤ 2 exp (-(√m - √n)² / 8)` for an `m × n` matrix `G` with
  independent standard Gaussian entries and `1 ≤ n ≤ m`.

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
with independent standard Gaussian entries and `1 ≤ n ≤ m`,
`P(σ_min(G) ≤ (√m - √n) / 2) ≤ 2 exp (-(√m - √n)² / 8)`: Gordon's bound on the mean and the
Gaussian concentration of Lipschitz functions. -/
theorem measureReal_minimalStretch_le_half_sqrt_sub_le [Nonempty n]
    (hnm : Fintype.card n ≤ Fintype.card m) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | (toMatrix x).toEuclideanLin.minimalStretch ≤
          (√(Fintype.card m : ℝ) - √(Fintype.card n : ℝ)) / 2} ≤
      2 * Real.exp (-(√(Fintype.card m : ℝ) - √(Fintype.card n : ℝ)) ^ 2 / 8) := by
  set D := √(Fintype.card m : ℝ) - √(Fintype.card n : ℝ) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (Real.sqrt_le_sqrt (Nat.cast_le.2 hnm))
  have hmean := sqrt_sub_sqrt_le_integral_minimalStretch (m := m) (n := n)
  have h := measureReal_abs_sub_integral_ge_le_of_lipschitzWith_stdGaussian _
    (lipschitzWith_minimalStretch_toMatrix (𝕜 := ℝ) (m := m) (n := n)) (t := D / 2)
    (by positivity)
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq ?_)
  · have hx' : (toMatrix x).toEuclideanLin.minimalStretch ≤ D / 2 := hx
    change D / 2 ≤ |(toMatrix x).toEuclideanLin.minimalStretch -
      ∫ y, (toMatrix y).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (m × n))|
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [NNReal.coe_one]
    ring_nf

end TauCeti.Probability
