/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The space of probability densities in `L¹`

For a probability measure `η`, the set `{f : L¹(η) | 0 ≤ f a.e. ∧ ∫ f dη = 1}` of probability
densities with respect to `η` is a closed subset of `L¹(η)`
(`isClosed_setOf_ae_nonneg_integral_eq_one`; measurable for any σ-algebra containing the open sets,
`measurableSet_setOf_ae_nonneg_integral_eq_one`), on which the `L¹` norm is `1`
(`norm_eq_one_of_ae_nonneg_of_integral_eq_one`), so that any two of its elements are at distance at
most `2` (`norm_sub_le_two_of_ae_nonneg_of_integral_eq_one`,
`edist_le_two_of_ae_nonneg_of_integral_eq_one`). It is nonempty
(`exists_ae_nonneg_integral_eq_one`). Consequently, when the σ-algebra is countably generated, it
is a closed subset of the Polish space `L¹(η)` (Mathlib puts no σ-algebra on `Lp`, so for measures
on it one assumes a Borel σ-algebra, as in
`SpinGlasses.existsUnique_continuousSpinOperator_fixedPoint`). This is the space `𝒟` of Talagrand's
(6.132).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-- The extended real `1` is not `∞`. This is the `Fact` needed by Mathlib's instance that
`Lᵖ(η)` is second countable for `p ≠ ∞`. -/
instance fact_one_ne_top_ennreal : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] (η : Measure α)

/-- The set of probability densities `{f ∈ L¹(η) | f ≥ 0 a.e., ∫ f dη = 1}` is closed in
`L¹(η)`: the integral is continuous on `L¹` and `{f | 0 ≤ f}` is closed. -/
theorem isClosed_setOf_ae_nonneg_integral_eq_one :
    IsClosed {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} := by
  have h1 : IsClosed {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f} := by
    simp only [Lp.coeFn_nonneg]
    exact isClosed_Ici
  have h2 : IsClosed {f : Lp ℝ 1 η | ∫ x, f x ∂η = 1} :=
    isClosed_eq (by simpa only [← L1.integral_eq_integral] using L1.continuous_integral)
      continuous_const
  exact h1.inter h2

/-- The set of probability densities is measurable for any σ-algebra on `L¹(η)` containing the
open sets. -/
theorem measurableSet_setOf_ae_nonneg_integral_eq_one [MeasurableSpace (Lp ℝ 1 η)]
    [OpensMeasurableSpace (Lp ℝ 1 η)] :
    MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
  (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet

variable {η}

/-- A probability density has `L¹` norm one. -/
theorem norm_eq_one_of_ae_nonneg_of_integral_eq_one {f : Lp ℝ 1 η} (hf : 0 ≤ᵐ[η] f)
    (h : ∫ x, f x ∂η = 1) : ‖f‖ = 1 := by
  rw [L1.norm_eq_integral_norm, ← h]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  simpa using hx

/-- Two probability densities are at `L¹` distance at most `2`. -/
theorem norm_sub_le_two_of_ae_nonneg_of_integral_eq_one {f g : Lp ℝ 1 η} (hf : 0 ≤ᵐ[η] f)
    (hf' : ∫ x, f x ∂η = 1) (hg : 0 ≤ᵐ[η] g) (hg' : ∫ x, g x ∂η = 1) : ‖f - g‖ ≤ 2 := by
  refine (norm_sub_le f g).trans_eq ?_
  rw [norm_eq_one_of_ae_nonneg_of_integral_eq_one hf hf',
    norm_eq_one_of_ae_nonneg_of_integral_eq_one hg hg', one_add_one_eq_two]

/-- Two probability densities are at extended `L¹` distance at most `2`. -/
theorem edist_le_two_of_ae_nonneg_of_integral_eq_one {f g : Lp ℝ 1 η} (hf : 0 ≤ᵐ[η] f)
    (hf' : ∫ x, f x ∂η = 1) (hg : 0 ≤ᵐ[η] g) (hg' : ∫ x, g x ∂η = 1) : edist f g ≤ 2 := by
  rw [edist_dist, dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal
    (norm_sub_le_two_of_ae_nonneg_of_integral_eq_one hf hf' hg hg')).trans_eq (by simp)

/-- The image of a probability measure under a measurable map with values in the probability
densities is concentrated on the probability densities. -/
theorem map_setOf_ae_nonneg_integral_eq_one {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Lp ℝ 1 η)] [OpensMeasurableSpace (Lp ℝ 1 η)] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Lp ℝ 1 η} (hY : Measurable Y)
    (h : ∀ ω, 0 ≤ᵐ[η] Y ω ∧ ∫ x, Y ω x ∂η = 1) :
    P.map Y {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1 := by
  rw [Measure.map_apply hY (measurableSet_setOf_ae_nonneg_integral_eq_one η),
    Set.eq_univ_of_forall (s := Y ⁻¹' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) h, measure_univ]

/-- Over a probability measure the set of probability densities is nonempty: it contains the
constant `1`. -/
theorem exists_ae_nonneg_integral_eq_one [IsProbabilityMeasure η] :
    ∃ f : Lp ℝ 1 η, 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1 := by
  have h : MemLp (fun _ : α => (1 : ℝ)) 1 η := memLp_const 1
  refine ⟨h.toLp _, ?_, ?_⟩
  · exact h.coeFn_toLp.mono fun x hx => by rw [Pi.zero_apply, hx]; simp
  · rw [integral_congr_ae h.coeFn_toLp]
    simp

end MeasureTheory
