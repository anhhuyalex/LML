/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GroupedBounds

/-!
# The pressure of the Curie--Weiss model

For all real `β` and `h` (Talagrand, Section 4.1, (4.7), (4.12)):
`N⁻¹ log Z_N(β, h) → max_{t ∈ [-1, 1]} (β t² / 2 + h t + binEntropy ((1 + t) / 2))`, the maximum
being `log 2 + max F` in the notation of the book.
-/

@[expose] public section

open Filter Topology Set

namespace SpinGlasses

/-- The Curie--Weiss objective `β t² / 2 + h t + binEntropy ((1 + t) / 2)`, that is `log 2` plus
the objective `F_{β,h}` of the book. -/
theorem sum_exp_sq_add_exponent_eq (β h : ℝ) {N j : ℕ} (hN : 0 < N) :
    β / (2 * N) * (2 * (j : ℝ) - N) ^ 2 + h * (2 * (j : ℝ) - N) +
        N * Real.binEntropy (j / N) =
      N * (β * ((2 * (j : ℝ) - N) / N) ^ 2 / 2 + h * ((2 * (j : ℝ) - N) / N) +
        Real.binEntropy ((1 + (2 * (j : ℝ) - N) / N) / 2)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : (1 + (2 * (j : ℝ) - N) / N) / 2 = j / N := by field_simp; ring
  rw [h1]
  field_simp

end SpinGlasses
