/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.StarShaping
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# The mean of a star-shaped supremum

For a countable random family `X s` with an integrable envelope and a scale `L s`, let `ψ r` be the
mean of the supremum of `a * X s` over `a ∈ [0, 1]` and `s` with `a * L s ≤ r`.

* `MeasureTheory.monotoneOn_integral_iSup_starShaped`,
  `MeasureTheory.antitoneOn_integral_iSup_starShaped_div`: `ψ` is nondecreasing and `ψ r / r` is
  nonincreasing.
* `MeasureTheory.integral_iSup_div_max_mul_le_integral_iSup_starShaped`: the mean supremum of the
  weighted family `r / max r (L s) * X s` is at most `ψ r`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.27.
-/

public section

open Set

namespace MeasureTheory

variable {T : Type*} {L : T → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ} {G : Ω → ℝ}

/-- The star-shaped supremum of a countable random family with an integrable envelope is integrable.
-/
theorem integrable_iSup_starShaped [Countable T] [Nonempty T] (hX : ∀ s, AEMeasurable (X s) P)
    (hG : Integrable G P) (hXG : ∀ᵐ ω ∂P, ∀ s, |X s ω| ≤ G ω) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω ↦ ⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r},
      p.val.2 * X p.val.1 ω) P := by
  have hm : AEMeasurable (fun ω ↦ ⨆ s, (if L s ≤ r then 1 else r / L s) * max (X s ω) 0) P :=
    .iSup fun s ↦ ((hX s).max aemeasurable_const).const_mul _
  refine hG.mono' (hm.congr ?_).aestronglyMeasurable ?_
  · filter_upwards [hXG] with ω hω using (iSup_starShaped_eq hω hr).symm
  filter_upwards [hXG] with ω hω
  have : Nonempty {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r} :=
    ⟨⟨(Classical.arbitrary T, 0), by simp, by simpa using hr⟩⟩
  have h0 : 0 ≤ ⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r}, p.val.2 * X p.val.1 ω := by
    simpa using le_ciSup (bddAbove_range_starShaped (L := L) hω r)
      ⟨(Classical.arbitrary T, 0), by simp, by simpa using hr⟩
  rw [Real.norm_of_nonneg h0]
  refine ciSup_le fun ⟨⟨s, a⟩, ha, _⟩ ↦ ?_
  have h1 := (abs_nonneg _).trans (hω s)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hω s)) ha.1).trans
    (mul_le_of_le_one_left h1 ha.2)

/-- The mean of the star-shaped supremum is nondecreasing in the scale `r ≥ 0`. -/
theorem monotoneOn_integral_iSup_starShaped [Countable T] [Nonempty T]
    (hX : ∀ s, AEMeasurable (X s) P) (hG : Integrable G P) (hXG : ∀ᵐ ω ∂P, ∀ s, |X s ω| ≤ G ω) :
    MonotoneOn (fun r ↦ ∫ ω, ⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r},
      p.val.2 * X p.val.1 ω ∂P) (Ici 0) := fun _ hr _ hr' h ↦
  integral_mono_ae (integrable_iSup_starShaped hX hG hXG hr)
    (integrable_iSup_starShaped hX hG hXG hr')
    (hXG.mono fun _ hω ↦ iSup_starShaped_le_of_le hω hr h)

/-- **The mean of the star-shaped supremum, divided by the scale `r > 0`, is nonincreasing.** The
family is any countable family with an integrable envelope. -/
theorem antitoneOn_integral_iSup_starShaped_div [Countable T] [Nonempty T]
    (hX : ∀ s, AEMeasurable (X s) P) (hG : Integrable G P) (hXG : ∀ᵐ ω ∂P, ∀ s, |X s ω| ≤ G ω) :
    AntitoneOn (fun r ↦ (∫ ω, ⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r},
      p.val.2 * X p.val.1 ω ∂P) / r) (Ioi 0) := fun r hr r' hr' h ↦ by
  simp only [← integral_div]
  exact integral_mono_ae ((integrable_iSup_starShaped hX hG hXG (le_of_lt hr')).div_const _)
    ((integrable_iSup_starShaped hX hG hXG (le_of_lt hr)).div_const _)
    (hXG.mono fun _ hω ↦ iSup_starShaped_div_le_of_le hω hr h)

/-- The mean supremum of the weighted family `r / max r (L s) * X s` is at most the mean of the
star-shaped supremum at the scale `r`. -/
theorem integral_iSup_div_max_mul_le_integral_iSup_starShaped [Countable T] [Nonempty T]
    (hX : ∀ s, AEMeasurable (X s) P) (hG : Integrable G P) (hXG : ∀ᵐ ω ∂P, ∀ s, |X s ω| ≤ G ω)
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, ⨆ s, r / max r (L s) * X s ω ∂P ≤
      ∫ ω, ⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r}, p.val.2 * X p.val.1 ω ∂P := by
  have hc (s : T) : r / max r (L s) ∈ Icc (0 : ℝ) 1 ∧ r / max r (L s) * L s ≤ r := by
    have h1 : 0 < max r (L s) := hr.trans_le (le_max_left _ _)
    refine ⟨⟨by positivity, (div_le_one h1).2 (le_max_left _ _)⟩, ?_⟩
    calc r / max r (L s) * L s ≤ r / max r (L s) * max r (L s) := by
          gcongr
          exact le_max_right _ _
      _ = r := div_mul_cancel₀ _ h1.ne'
  refine integral_mono_ae (hG.mono' (AEMeasurable.iSup fun s ↦
    (hX s).const_mul _).aestronglyMeasurable ?_) (integrable_iSup_starShaped hX hG hXG hr.le) ?_
  · filter_upwards [hXG] with ω hω
    refine abs_iSup_le fun s ↦ ?_
    rw [abs_mul, abs_of_nonneg (hc s).1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc s).1.2).trans (hω s)
  · filter_upwards [hXG] with ω hω
    exact ciSup_le fun s ↦ le_ciSup (bddAbove_range_starShaped (L := L) hω r) ⟨(s, _), hc s⟩

end MeasureTheory
