/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of the partial derivatives of a function of two real variables

If `F : ℝ → ℝ → ℝ` has the Fréchet derivative `a x y • dx + b x y • dy` at every point `(x, y)`,
then the partial derivatives `a` and `b` are measurable on `ℝ × ℝ`: they are the directional
derivatives `fderiv ℝ F (x, y) (1, 0)` and `fderiv ℝ F (x, y) (0, 1)`.
-/

@[expose] public section

open Function

/-- **Partial derivatives of a differentiable function of two variables are measurable.** If
`uncurry F` has the Fréchet derivative `a x y • fst + b x y • snd` at every point `(x, y)`, then
`uncurry a` and `uncurry b` are measurable. -/
theorem measurable_of_hasFDerivAt_fst_snd {F a b : ℝ → ℝ → ℝ}
    (h : ∀ x y, HasFDerivAt (uncurry F)
      (a x y • ContinuousLinearMap.fst ℝ ℝ ℝ + b x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) :
    Measurable (uncurry a) ∧ Measurable (uncurry b) := by
  have hd (p : ℝ × ℝ) : fderiv ℝ (uncurry F) p =
      a p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + b p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (h p.1 p.2).fderiv
  constructor
  · have e : uncurry a = fun p => fderiv ℝ (uncurry F) p (1, 0) := by
      funext p; rw [hd]; simp [uncurry]
    rw [e]; exact measurable_fderiv_apply_const ℝ _ _
  · have e : uncurry b = fun p => fderiv ℝ (uncurry F) p (0, 1) := by
      funext p; rw [hd]; simp [uncurry]
    rw [e]; exact measurable_fderiv_apply_const ℝ _ _

/-- The derivative in the second variable of a jointly measurable family, differentiable
everywhere in that variable, is jointly measurable. -/
theorem measurable_uncurry_of_hasDerivAt {α : Type*} [MeasurableSpace α] {G G' : α → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) (h : ∀ a x, HasDerivAt (G a) (G' a x) x) :
    Measurable (Function.uncurry G') :=
  (MeasureTheory.stronglyMeasurable_of_hasDerivAt_param
    (G := fun (p : α × ℝ) (s : ℝ) => G p.1 (p.2 + s)) (x := 0)
    (fun p => HasDerivAt.comp_const_add p.2 0
      (show HasDerivAt (G p.1) (Function.uncurry G' p) (p.2 + 0) by
        rw [add_zero]; exact h p.1 p.2))
    fun s => (hG.comp (f := fun p : α × ℝ => (p.1, p.2 + s))
      (by fun_prop)).stronglyMeasurable).measurable
