/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TruncatedSquare
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# The truncated squared deviation `min d ((a² - c)²)` varies at most linearly

Talagrand, Lemma 4.3.10. For `d ≥ 0` the map `x ↦ min d (x²)` is `2 √d`-Lipschitz
(`abs_min_sq_sub_min_sq_le`; the deterministic bounds are in
`ForMathlib/Analysis/SpecialFunctions/TruncatedSquare.lean`). With `x = a² - c`,
`|x - y| = |a² - b²| ≤ |a - b| (|a| + |b|)`, so the
sum over finitely many coordinates, and the expectation over a random coordinate, of
`min d ((a² - c)²)` change by at most `2 √d` times a Cauchy-Schwarz product when `a` is replaced
by `b`. Neither bound needs `d ≤ 1`, independence or identical laws.
-/

@[expose] public section

open MeasureTheory Finset

open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Variation of the expected truncated penalty (Talagrand (4.86)).** Let `Y` be a random vector
with `E ⟪Y, w⟫² ≤ q ‖w‖²` for all `w`, and `R z = E min d ((⟪Y, z⟫² - c)²)`. Then
`|R z₁ - R z₂| ≤ 2 √d q ‖z₁ - z₂‖ (‖z₁‖ + ‖z₂‖)`. No sign conditions on `d` and `q` are needed:
for `d < 0` both sides vanish, and `q < 0` forces `E = 0`. -/
theorem abs_integral_min_sq_sub_sq_sub_le [IsFiniteMeasure P] {Y : Ω → E} {d q : ℝ}
    (hY : ∀ w : E, MemLp (fun ω => ⟪Y ω, w⟫) 2 P)
    (hq2 : ∀ w : E, ∫ ω, ⟪Y ω, w⟫ ^ 2 ∂P ≤ q * ‖w‖ ^ 2) (c : ℝ) (z₁ z₂ : E) :
    |∫ ω, min d ((⟪Y ω, z₁⟫ ^ 2 - c) ^ 2) ∂P - ∫ ω, min d ((⟪Y ω, z₂⟫ ^ 2 - c) ^ 2) ∂P| ≤
      2 * Real.sqrt d * q * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) := by
  rcases lt_or_ge d 0 with hd | hd
  · have hmin : ∀ x : ℝ, min d ((x ^ 2 - c) ^ 2) = d := fun x =>
      min_eq_left (hd.le.trans (sq_nonneg _))
    simp only [hmin, sub_self, abs_zero, Real.sqrt_eq_zero'.2 hd.le]
    simp
  rcases lt_or_ge q 0 with hq | hq
  · have h0 : ∀ w : E, w = 0 := fun w => by
      have h := (integral_nonneg fun ω => sq_nonneg ⟪Y ω, w⟫).trans (hq2 w)
      have : ‖w‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
    simp [h0 z₁, h0 z₂]
  have hint : ∀ z : E, Integrable (fun ω => min d ((⟪Y ω, z⟫ ^ 2 - c) ^ 2)) P := fun z =>
    (integrable_const d).mono' (by
      have := (hY z).aestronglyMeasurable
      fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd (sq_nonneg _))]
        exact min_le_left _ _)
  have habs : ∀ z : E, MemLp (fun ω => |⟪Y ω, z⟫|) 2 P := fun z => (hY z).norm
  have hsq : ∀ z : E, ∫ ω, |⟪Y ω, z⟫| ^ 2 ∂P ≤ (Real.sqrt q * ‖z‖) ^ 2 := fun z => by
    simp only [sq_abs]
    rw [mul_pow, Real.sq_sqrt hq]
    exact hq2 z
  have hw := fun z : E => abs_integral_mul_le_of_integral_sq_le (habs (z₁ - z₂)) (habs z)
    (by positivity) (by positivity) (hsq (z₁ - z₂)) (hsq z)
  rw [← integral_sub (hint z₁) (hint z₂)]
  have hpt : ∀ ω, |min d ((⟪Y ω, z₁⟫ ^ 2 - c) ^ 2) - min d ((⟪Y ω, z₂⟫ ^ 2 - c) ^ 2)| ≤
      2 * Real.sqrt d * (|⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫| + |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫|) :=
    fun ω => by
      simpa only [mul_add, inner_sub_right] using
        abs_min_sq_sub_sq_sub_min_sq_sub_sq_le d ⟪Y ω, z₁⟫ ⟪Y ω, z₂⟫ c
  have hm : ∀ z : E, Integrable (fun ω => |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z⟫|) P := fun z =>
    (habs (z₁ - z₂)).integrable_mul (habs z)
  calc _ ≤ ∫ ω, 2 * Real.sqrt d * (|⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫| +
          |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫|) ∂P :=
        abs_integral_le_integral_abs.trans (integral_mono ((hint z₁).sub (hint z₂)).abs
          (((hm z₁).add (hm z₂)).const_mul _) hpt)
    _ = 2 * Real.sqrt d * (∫ ω, |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫| ∂P +
          ∫ ω, |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫| ∂P) := by
        rw [integral_const_mul, integral_add (hm z₁) (hm z₂)]
    _ ≤ 2 * Real.sqrt d * (Real.sqrt q * ‖z₁ - z₂‖ * (Real.sqrt q * ‖z₁‖) +
          Real.sqrt q * ‖z₁ - z₂‖ * (Real.sqrt q * ‖z₂‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact (le_abs_self _).trans (by simpa using hw z₁)
        · exact (le_abs_self _).trans (by simpa using hw z₂)
    _ = _ := by
        have := Real.mul_self_sqrt hq
        calc _ = 2 * Real.sqrt d * (Real.sqrt q * Real.sqrt q) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) := by
              ring
          _ = _ := by rw [this]

end ProbabilityTheory
