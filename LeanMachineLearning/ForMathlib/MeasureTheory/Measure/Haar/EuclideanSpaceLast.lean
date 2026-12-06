/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Splitting off the last coordinate of Euclidean space

`ℝ^(N+1)` (as `EuclideanSpace ℝ (Fin (N + 1))`) is measurably isomorphic to `ℝ × ℝ^N` by
splitting off the last coordinate, and the isomorphism carries Lebesgue measure to the product
measure.

## Main statement

* `EuclideanSpace.exists_measurableEquiv_last`
-/

@[expose] public section

open MeasureTheory

namespace EuclideanSpace

/-- **Split a vector into its last coordinate and the others**, preserving Lebesgue measure. -/
theorem exists_measurableEquiv_last (N : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin (N + 1)) ≃ᵐ ℝ × (Fin N → ℝ),
      MeasurePreserving e volume (volume.prod volume) ∧
      (∀ x, (e x).1 = x (Fin.last N)) ∧ ∀ x, (e x).2 = fun i => x i.castSucc := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N)),
    (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).comp
      (PiLp.volume_preserving_ofLp (Fin (N + 1))), fun x => rfl, fun x => funext fun i => ?_⟩
  change x ((Fin.last N).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last]

end EuclideanSpace
