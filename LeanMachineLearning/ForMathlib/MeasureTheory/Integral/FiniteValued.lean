/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Functions of a random variable with finitely many values

If `Z : Ω → γ` is a.e. measurable and `γ` is finite with measurable singletons, every function
`F (Z ω)` is integrable against a finite measure, and a pointwise bound `|F z - c| ≤ B z` on `γ`
passes to expectations: `|E F(Z) - c| ≤ E B(Z)` for a probability measure. This is the step from a
bound at fixed disorder to its disorder average when the disorder takes finitely many values
(for instance a finite array of signs). A derivative in a parameter can be taken under the
expectation without any bound (`hasDerivAt_integral_comp_of_finite`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω γ E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace γ] [Finite γ]
  [MeasurableSingletonClass γ] {Z : Ω → γ}

/-- Any function of an a.e. measurable variable with finitely many values is integrable against a
finite measure. -/
theorem integrable_comp_of_finite [IsFiniteMeasure P] [NormedAddCommGroup E] (hZ : AEMeasurable Z P)
    (F : γ → E) : Integrable (fun ω => F (Z ω)) P :=
  (Integrable.of_finite (μ := P.map Z) (f := F)).comp_aemeasurable hZ

/-- **Differentiation under the expectation for a random variable with finitely many values.** No
bound of the derivative is needed, because the expectation is a finite sum, and the derivative may
fail to exist at values of probability zero. -/
theorem hasDerivAt_integral_comp_of_finite [IsFiniteMeasure P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hZ : AEMeasurable Z P) {F : ℝ → γ → E} {F' : γ → E}
    {t : ℝ} (h : ∀ᵐ ω ∂P, HasDerivAt (fun r => F r (Z ω)) (F' (Z ω)) t) :
    HasDerivAt (fun r => ∫ ω, F r (Z ω) ∂P) (∫ ω, F' (Z ω) ∂P) t := by
  have := Fintype.ofFinite γ
  have hsum (g : γ → E) : ∫ ω, g (Z ω) ∂P = ∑ z, (P.map Z).real {z} • g z := by
    rw [← integral_map hZ (Integrable.of_finite (μ := P.map Z)).aestronglyMeasurable,
      integral_fintype .of_finite]
  simp only [hsum]
  have h' := ae_iff_of_countable.1 ((ae_map_iff hZ (Set.toFinite {z | HasDerivAt (fun r => F r z)
    (F' z) t}).measurableSet).2 h)
  refine HasDerivAt.fun_sum fun z _ => ?_
  by_cases hz : P.map Z {z} = 0
  · simpa [measureReal_def, hz] using hasDerivAt_const t (0 : E)
  · exact (h' z hz).const_smul _

/-- An almost-everywhere bound on the distance to `c` passes to the integral of a function of a
finite random variable. The integral of the constant is scaled by the mass of the finite measure. -/
theorem norm_integral_comp_sub_smul_le_integral_comp [IsFiniteMeasure P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hZ : AEMeasurable Z P)
    {F : γ → E} {B : γ → ℝ} {c : E} (h : ∀ᵐ ω ∂P, ‖F (Z ω) - c‖ ≤ B (Z ω)) :
    ‖(∫ ω, F (Z ω) ∂P) - P.real Set.univ • c‖ ≤ ∫ ω, B (Z ω) ∂P := by
  rw [← integral_const c, ← integral_sub (integrable_comp_of_finite hZ F) (integrable_const c)]
  exact norm_integral_le_of_norm_le (integrable_comp_of_finite hZ B) h

/-- A pointwise bound `|F z - c| ≤ B z` on the finite value set of `Z` gives
`|E F(Z) - c| ≤ E B(Z)` for a probability measure. -/
theorem abs_integral_comp_sub_le_integral_comp [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {F B : γ → ℝ} {c : ℝ} (h : ∀ z, |F z - c| ≤ B z) :
    |∫ ω, F (Z ω) ∂P - c| ≤ ∫ ω, B (Z ω) ∂P := by
  simpa only [Real.norm_eq_abs, probReal_univ, one_smul] using
    norm_integral_comp_sub_smul_le_integral_comp hZ (F := F) (B := B) (c := c)
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using h (Z ω))

end MeasureTheory
