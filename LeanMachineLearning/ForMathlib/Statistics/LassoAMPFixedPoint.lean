/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Statistics.HighDimensional.Lasso.Basic
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold

/-!
# Fixed points of the lasso iteration of approximate message passing

A fixed point `(β, z)` of approximate message passing with soft thresholding,
`β = η_θ(β + Xᵀz)` and `z = y - Xβ + b z`, is a lasso solution when the Onsager coefficient `b` is
smaller than `1`, at the penalty `θ (1 - b)`. In the normalisation of `TauCeti.IsLassoSolution`,
whose squared loss is divided by `2n`, the penalty level is `θ (1 - b) / n`.

## Main results

* `TauCeti.isLassoSolution_iff_eq_softThreshold_of_residual`

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory
  58 (2012): the fixed points of the iteration solve the lasso.
-/

@[expose] public section

open Matrix

namespace TauCeti

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fixed points of approximate message passing solve the lasso** (Bayati and Montanari 2012).
If the residual `z` satisfies `z = y - Xβ + b z` with `b < 1`, then `β` solves the lasso at the
penalty level `θ (1 - b) / n` if and only if `β = η_θ(β + Xᵀz)`. -/
theorem isLassoSolution_iff_eq_softThreshold_of_residual (X : Matrix (Fin n) ι ℝ)
    {y z : EuclideanSpace ℝ (Fin n)} {β : EuclideanSpace ℝ ι} {θ b : ℝ} (hn : n ≠ 0)
    (hθ : 0 ≤ θ) (hb : b < 1) (hz : z = y - toEuclideanLin X β + b • z) :
    IsLassoSolution X y (θ * (1 - b) / n) β ↔
      ∀ j, β j = softThreshold θ (β j + toEuclideanLin Xᵀ z j) := by
  have hb' : 0 < 1 - b := sub_pos.2 hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hres : y - toEuclideanLin X β = (1 - b) • z := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq]
    exact hz.symm
  rw [isLassoSolution_iff X y (by positivity) β]
  refine forall_congr' fun j => ?_
  have hj : toEuclideanLin Xᵀ (y - toEuclideanLin X β) j / n =
      (1 - b) / n * toEuclideanLin Xᵀ z j := by
    rw [hres, map_smul, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  have hlam : θ * (1 - b) / n = (1 - b) / n * θ := by ring
  have hc : 0 < (1 - b) / n := div_pos hb' hn'
  rw [hj, hlam, eq_softThreshold_iff hθ, add_sub_cancel_left]
  refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · rw [mul_assoc]
    exact mul_right_inj' hc.ne'
  · rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_iff_right₀ hc

end TauCeti
