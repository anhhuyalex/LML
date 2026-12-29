/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsStability
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Combinatorics.SimpleGraph.Init
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The second order transition of the Ising model as the `q = 2` Potts model

Krzakala–Zdeborová, Section 6.5.  For `q = 2` the belief propagation equation (6.11) of the
ferromagnetic Potts ansatz is the Ising equation (6.26) `m = -tanh (n artanh (m tanh (β/2)))`, and
a solution `m ≠ 0` exists exactly below the stability threshold `β_stab = -log (1 + 2/(n - 1))` of
the paramagnet, `n = d - 1`: the transition is of second order.

## Main results

* `Potts.exists_ising_fixedPt_ne_zero_iff`: second-order transition at `β_stab`.
-/

@[expose] public section

open Real

namespace Potts

/-- **The ferromagnetic transition for `q = 2` is at the stability threshold** of the paramagnet:
(6.26) has a solution `m ≠ 0` iff `β < -log (1 + 2/(n - 1))`, `n = d - 1`. -/
theorem exists_ising_fixedPt_ne_zero_iff (β : ℝ) {n : ℕ} (hn : 1 < n) :
    (∃ m ≠ 0, m = -tanh (n * artanh (m * tanh (β / 2)))) ↔ β < -log (1 + 2 / (n - 1)) := by
  have hn1 : (0 : ℝ) < n - 1 := sub_pos.2 (by exact_mod_cast hn)
  have h (m : ℝ) : tanh (n * artanh (m * tanh (-β / 2))) =
      -tanh (n * artanh (m * tanh (β / 2))) := by
    simp only [neg_div, tanh_neg, mul_neg, artanh_neg_eq_neg_artanh]
  have hiff := exists_ne_zero_tanh_mul_artanh_iff (n := n) (a := tanh (-β / 2)) n.cast_nonneg
    (abs_tanh_lt_one _)
  simp only [h] at hiff
  rw [show (∃ m ≠ 0, m = -tanh (n * artanh (m * tanh (β / 2)))) ↔
      ∃ m ≠ 0, -tanh (n * artanh (m * tanh (β / 2))) = m by simp only [eq_comm], hiff,
    lt_neg, log_lt_iff_lt_exp (by positivity)]
  have ht : tanh (-β / 2) = (exp (-β) - 1) / (exp (-β) + 1) := by
    have h2 : exp (-β) = exp (-β / 2) * exp (-β / 2) := by rw [← exp_add, add_halves]
    have h1 : exp (-(-β / 2)) = (exp (-β / 2))⁻¹ := exp_neg _
    simp only [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h1, h2]
    have := (exp_pos (-β / 2)).ne'
    field_simp
  have he := exp_pos (-β)
  have hfrac : 1 + 2 / ((n : ℝ) - 1) = (n + 1) / (n - 1) := by field_simp; ring
  have hlt : 1 + 2 / ((n : ℝ) - 1) < exp (-β) ↔ n + 1 < exp (-β) * (n - 1) := by
    rw [hfrac, div_lt_iff₀ hn1]
  rw [ht, hlt, mul_div_assoc', lt_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

end Potts
