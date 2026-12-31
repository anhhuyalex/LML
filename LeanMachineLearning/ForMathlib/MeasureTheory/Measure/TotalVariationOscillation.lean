/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Total variation and functions of bounded oscillation

If `|g x - g y| ≤ c` for all points, then the integrals of `g` for two measures of the same finite
mass differ by at most `c` times half of their total variation distance. Tau Ceti has this for a
finite space; here `g` is measurable on any measurable space.

## Main results

* `MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_of_abs_sub_le`
-/

public section

open Set

namespace MeasureTheory

/-- **Total variation controls means of functions of bounded oscillation**, on any measurable space.
If `|g x - g y| ≤ c` for all points, then the integrals of `g` for a finite measure `μ` and a
measure `ν` of the same total mass differ by at most `c * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_integral_le_mul_tvDist_of_abs_sub_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] (h : μ univ = ν univ) {g : α → ℝ} {c : ℝ}
    (hgμ : AEStronglyMeasurable g μ) (hgν : AEStronglyMeasurable g ν)
    (hg : ∀ x y, |g x - g y| ≤ c) : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ c * (tvDist μ ν / 2) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim μ 0, Subsingleton.elim ν 0]
  have hbdd : BddBelow (range g) := ⟨g x₀ - c, by
    rintro _ ⟨y, rfl⟩
    linarith [(abs_le.1 (hg x₀ y)).2]⟩
  have : Nonempty α := ⟨x₀⟩
  have hmem (y : α) : g y ∈ Icc (⨅ x, g x) ((⨅ x, g x) + c) :=
    ⟨ciInf_le hbdd y, by
      rw [← sub_le_iff_le_add]
      exact le_ciInf fun x => by linarith [(abs_le.1 (hg y x)).2]⟩
  simpa using abs_integral_sub_integral_le_mul_tvDist_div_two h hgμ hgν (.of_forall hmem)
    (.of_forall hmem)

end MeasureTheory
