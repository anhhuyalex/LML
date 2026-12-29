/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.ContinuousSelection

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintExistence
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary

/-!
# The critical value of the hard constraint as a function of the confinement

The replica-symmetric functional `F (κ, q, ρ)` of the hard constraint has exactly one critical point
`(q, ρ)` for each confinement `κ > 0`. It is a saddle point: a minimum in the overlap, and a
maximum in the squared radius when the ratio `q / (ρ - q)` is fixed. Since `F` depends on `κ`
only through the term `-κ ρ`, the critical value is a convex function of `κ` with subgradient `-ρ`.
The critical squared radius is continuous and strictly decreasing in `κ`, and the derivative of
the critical value is `-ρ`.

## Main results

* `SpinGlasses.shcherbinaTirozziHardFunctional_le_of_hasDerivWithinAt_overlap_zero`: a critical
  overlap is a minimum, also at the boundary.
* `SpinGlasses.shcherbinaTirozziHardFunctional_critical_sub_mul_le`: the subgradient inequality.
* `SpinGlasses.eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero`: uniqueness of
  the critical overlap at a given radius.
* `SpinGlasses.shcherbinaTirozziHardFunctional_critical_radius_strictAnti`: monotonicity.
* `SpinGlasses.continuousAt_shcherbinaTirozziHardFunctional_critical_confinement`: continuity.
* `SpinGlasses.hasDerivAt_shcherbinaTirozziHardFunctional_critical_confinement`: the derivative.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4,
  (8.92).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

/-- A critical overlap minimizes the functional of the hard constraint over `0 ≤ p < ρ`. The
critical overlap and the point of comparison may be zero. -/
theorem shcherbinaTirozziHardFunctional_le_of_hasDerivWithinAt_overlap_zero {α κ h τ q ρ p : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hqρ : q < ρ)
    (hc : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 (Ici 0) q)
    (hp : 0 ≤ p) (hpρ : p < ρ) :
    shcherbinaTirozziHardFunctional α κ h τ q ρ ≤
      shcherbinaTirozziHardFunctional α κ h τ p ρ := by
  have hρ : 0 < ρ := hq.trans_lt hqρ
  rcases hq.eq_or_lt with rfl | hq0
  · -- a critical point on the boundary excludes constraints and field
    obtain ⟨rfl, rfl⟩ :=
      eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero κ τ hα hρ hc
    have hs : 0 < ρ - p := sub_pos.2 hpρ
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hs hρ)
    rw [Real.log_div hs.ne' hρ.ne'] at h1
    have h2 : 1 - ((ρ - p) / ρ)⁻¹ = -(2 * (p / (2 * (ρ - p)))) := by
      field_simp
      ring
    simp only [shcherbinaTirozziHardFunctional_def, sub_zero, zero_mul, zero_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
    linarith only [h1, h2]
  · have hd := hc.hasDerivAt (Ici_mem_nhds hq0)
    have hpos {r : ℝ} (hr : 0 < r) (hr1 : r < ρ) :
        shcherbinaTirozziHardFunctional α κ h τ q ρ ≤
          shcherbinaTirozziHardFunctional α κ h τ r ρ := by
      rcases eq_or_ne r q with rfl | hrq
      · exact le_rfl
      · exact (shcherbinaTirozziHardFunctional_lt_of_hasDerivAt_q_zero hα hτ hq0 hqρ hr hr1 hrq
          hd).le
    rcases hp.eq_or_lt with rfl | hp0
    · have hcont : ContinuousWithinAt (fun r => shcherbinaTirozziHardFunctional α κ h τ r ρ)
          (Ioi 0) 0 :=
        (hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero α κ h τ
          hρ).continuousWithinAt.mono Ioi_subset_Ici_self
      refine ge_of_tendsto hcont.tendsto ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)]
        with r hr hr1 using hpos hr hr1
    · exact hpos hp0 hpρ

/-- At a critical point the squared radius maximizes the functional of the hard constraint along
the ray on which the ratio `q / (ρ - q)` is fixed. -/
private theorem shcherbinaTirozziHardFunctional_ray_le_of_critical {α κ h τ q ρ r : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hqρ : q < ρ)
    (hcq : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 (Ici 0) q)
    (hcρ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 ρ) (hr : 0 < r) :
    shcherbinaTirozziHardFunctional α κ h τ (q / (ρ - q) * r / (1 + q / (ρ - q))) r ≤
      shcherbinaTirozziHardFunctional α κ h τ q ρ := by
  have hρ : 0 < ρ := hq.trans_lt hqρ
  have hs : ρ - q ≠ 0 := (sub_pos.2 hqρ).ne'
  have hx : 0 ≤ q / (ρ - q) := div_nonneg hq (sub_pos.2 hqρ).le
  have hq' : q / (ρ - q) * ρ / (1 + q / (ρ - q)) = q := by
    have : ρ ≠ 0 := hρ.ne'
    rw [one_add_div hs, sub_add_cancel]
    field_simp
  have hray : HasDerivAt (fun r => shcherbinaTirozziHardFunctional α κ h τ
      (q / (ρ - q) * r / (1 + q / (ρ - q))) r) 0 ρ := by
    rcases hq.eq_or_lt with rfl | hq0
    · simpa using hcρ
    · exact (shcherbinaTirozziHardFunctional_ratio_critical α κ h τ hq0 hqρ
        (hcq.hasDerivAt (Ici_mem_nhds hq0)) hcρ rfl).2.2.2
  rcases eq_or_ne r ρ with rfl | hrρ
  · rw [hq']
  · have h1 := shcherbinaTirozziHardFunctional_self_lt_of_hasDerivAt_zero κ h hα hτ hx hρ hr hrρ
      hray
    rw [hq'] at h1
    exact h1.le

/-- **The subgradient inequality for the critical value.** Let `(q₁, ρ₁)` and `(q₂, ρ₂)` be the
critical points of the functional of the hard constraint at the confinements `κ₁` and `κ₂`. The
critical value at `κ₁` is at least the critical value at `κ₂` minus `ρ₂ (κ₁ - κ₂)`. -/
theorem shcherbinaTirozziHardFunctional_critical_sub_mul_le {α h τ κ₁ κ₂ q₁ ρ₁ q₂ ρ₂ : ℝ}
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq₁ : 0 ≤ q₁) (hqρ₁ : q₁ < ρ₁) (hq₂ : 0 ≤ q₂) (hqρ₂ : q₂ < ρ₂)
    (hcq₁ : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ₁ h τ q ρ₁) 0 (Ici 0) q₁)
    (hcρ₁ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ₁ h τ q₁ ρ) 0 ρ₁)
    (hcq₂ : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ₂ h τ q ρ₂) 0
      (Ici 0) q₂) :
    shcherbinaTirozziHardFunctional α κ₂ h τ q₂ ρ₂ - ρ₂ * (κ₁ - κ₂) ≤
      shcherbinaTirozziHardFunctional α κ₁ h τ q₁ ρ₁ := by
  have hρ₂ : 0 < ρ₂ := hq₂.trans_lt hqρ₂
  have hx : 0 ≤ q₁ / (ρ₁ - q₁) := div_nonneg hq₁ (sub_pos.2 hqρ₁).le
  refine le_trans ?_ (shcherbinaTirozziHardFunctional_ray_le_of_critical hα hτ hq₁ hqρ₁ hcq₁
    hcρ₁ hρ₂)
  have h1 := shcherbinaTirozziHardFunctional_le_of_hasDerivWithinAt_overlap_zero hα hτ hq₂ hqρ₂
    hcq₂ (p := q₁ / (ρ₁ - q₁) * ρ₂ / (1 + q₁ / (ρ₁ - q₁))) (by positivity)
    ((div_lt_iff₀ (by positivity)).2 (by linarith only [hρ₂]))
  simp only [shcherbinaTirozziHardFunctional_def] at h1 ⊢
  linarith only [h1]

/-- For a given confinement and squared radius there is at most one critical overlap, also when the
overlap is allowed to vanish. -/
theorem eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero
    {α κ h τ ρ q₁ q₂ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hq₁ : 0 ≤ q₁) (hqρ₁ : q₁ < ρ) (hq₂ : 0 ≤ q₂)
    (hqρ₂ : q₂ < ρ)
    (h₁ : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 (Ici 0) q₁)
    (h₂ : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 (Ici 0) q₂) :
    q₁ = q₂ := by
  by_cases h0 : α = 0 ∧ h = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have key {q : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) (hc : HasDerivWithinAt
        (fun q => shcherbinaTirozziHardFunctional 0 κ 0 τ q ρ) 0 (Ici 0) q) : q = 0 := by
      by_contra hne
      have hq0 := hq.lt_of_ne' hne
      have hd := (hasDerivAt_shcherbinaTirozziHardFunctional_overlap 0 κ 0 τ hq0 hqρ).unique
        (hc.hasDerivAt (Ici_mem_nhds hq0))
      have h1 : 0 < q / (ρ - q) ^ 2 := div_pos hq0 (pow_pos (sub_pos.2 hqρ) 2)
      simp only [zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at hd
      linarith only [hd, h1]
    rw [key hq₁ hqρ₁ h₁, key hq₂ hqρ₂ h₂]
  · have hpos {q : ℝ} (hq : 0 ≤ q) (hc : HasDerivWithinAt
        (fun q => shcherbinaTirozziHardFunctional α κ h τ q ρ) 0 (Ici 0) q) : 0 < q := by
      refine hq.lt_of_ne fun h1 => h0 ?_
      subst h1
      exact eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero κ τ hα
        (hq₁.trans_lt hqρ₁) hc
    have p₁ := hpos hq₁ h₁
    have p₂ := hpos hq₂ h₂
    exact eq_of_hasDerivAt_shcherbinaTirozziHardFunctional_q_zero hα hτ p₁ hqρ₁ p₂ hqρ₂
      (h₁.hasDerivAt (Ici_mem_nhds p₁)) (h₂.hasDerivAt (Ici_mem_nhds p₂))

/-- **The critical squared radius is strictly decreasing in the confinement.** -/
theorem shcherbinaTirozziHardFunctional_critical_radius_strictAnti
    {α h τ κ₁ κ₂ q₁ ρ₁ q₂ ρ₂ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hκ : κ₁ < κ₂)
    (hq₁ : 0 ≤ q₁) (hqρ₁ : q₁ < ρ₁) (hq₂ : 0 ≤ q₂) (hqρ₂ : q₂ < ρ₂)
    (hcq₁ : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ₁ h τ q ρ₁) 0 (Ici 0) q₁)
    (hcρ₁ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ₁ h τ q₁ ρ) 0 ρ₁)
    (hcq₂ : HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional α κ₂ h τ q ρ₂) 0 (Ici 0) q₂)
    (hcρ₂ : HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional α κ₂ h τ q₂ ρ) 0 ρ₂) :
    ρ₂ < ρ₁ := by
  have h1 := shcherbinaTirozziHardFunctional_critical_sub_mul_le hα hτ hq₁ hqρ₁ hq₂ hqρ₂ hcq₁
    hcρ₁ hcq₂
  have h2 := shcherbinaTirozziHardFunctional_critical_sub_mul_le hα hτ hq₂ hqρ₂ hq₁ hqρ₁ hcq₂
    hcρ₂ hcq₁
  have h3 : (κ₂ - κ₁) * ρ₂ ≤ (κ₂ - κ₁) * ρ₁ := by linarith only [h1, h2]
  refine (le_of_mul_le_mul_left h3 (sub_pos.2 hκ)).lt_of_ne ?_
  rintro rfl
  -- at equal radii the two overlaps agree, and then the radius equations give equal confinements
  have hshift : HasDerivWithinAt
      (fun q => shcherbinaTirozziHardFunctional α κ₁ h τ q ρ₂) 0 (Ici 0) q₂ := by
    have : (fun q => shcherbinaTirozziHardFunctional α κ₁ h τ q ρ₂) =
        fun q => shcherbinaTirozziHardFunctional α κ₂ h τ q ρ₂ + (κ₂ - κ₁) * ρ₂ := by
      funext q
      simp only [shcherbinaTirozziHardFunctional_def]
      ring
    rw [this]
    exact hcq₂.add_const _
  have hq : q₁ = q₂ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero hα hτ
    hq₁ hqρ₁ hq₂ hqρ₂ hcq₁ hshift
  subst hq
  have e1 := (hasDerivAt_shcherbinaTirozziHardFunctional_self_fixed α κ₁ h τ hqρ₁).unique hcρ₁
  have e2 := (hasDerivAt_shcherbinaTirozziHardFunctional_self_fixed α κ₂ h τ hqρ₁).unique hcρ₂
  linarith only [e1, e2, hκ]

/-- **The critical point depends continuously on the confinement.** -/
theorem continuousAt_shcherbinaTirozziHardFunctional_critical_confinement {α h τ κ₀ : ℝ}
    (hα : 0 ≤ α) (hα2 : α < 2) (hτ : 0 ≤ τ) (hκ₀ : 0 < κ₀) {q ρ : ℝ → ℝ}
    (hcrit : ∀ κ, 0 < κ → 0 ≤ q κ ∧ q κ < ρ κ ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' (ρ κ)) 0
        (Ici 0) (q κ) ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ (q κ) ρ') 0 (ρ κ)) :
    ContinuousAt (fun κ => (q κ, ρ κ)) κ₀ :=
  (continuousOn_shcherbinaTirozziHardFunctional_critical_branch (s := Icc (κ₀ / 2) (2 * κ₀))
    (α := fun _ => α) (h := fun _ => h) (κ := id)
    (κ₀ := κ₀ / 2) (κ₁ := 2 * κ₀) (α₀ := α) (h₀ := |h|) (half_pos hκ₀) hα2 hτ
    continuousOn_const continuousOn_id continuousOn_const
    (fun _ hκ => ⟨hα, le_rfl, hκ.1, hκ.2, le_rfl⟩)
    fun κ hκ => hcrit κ ((half_pos hκ₀).trans_le hκ.1)).continuousAt
    (Icc_mem_nhds (half_lt_self hκ₀) (by linarith only [hκ₀]))

/-- **The derivative of the critical value with respect to the confinement is minus the critical
squared radius.** -/
theorem hasDerivAt_shcherbinaTirozziHardFunctional_critical_confinement {α h τ κ₀ : ℝ}
    (hα : 0 ≤ α) (hα2 : α < 2) (hτ : 0 ≤ τ) (hκ₀ : 0 < κ₀) {q ρ : ℝ → ℝ}
    (hcrit : ∀ κ, 0 < κ → 0 ≤ q κ ∧ q κ < ρ κ ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' (ρ κ)) 0
        (Ici 0) (q κ) ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ (q κ) ρ') 0 (ρ κ)) :
    HasDerivAt (fun κ => shcherbinaTirozziHardFunctional α κ h τ (q κ) (ρ κ)) (-ρ κ₀) κ₀ := by
  refine hasDerivAt_of_continuousAt_of_le (g := fun κ => -ρ κ) (Ioi_mem_nhds hκ₀)
    (fun κ₂ h₂ κ₁ h₁ => ?_) ?_
  · obtain ⟨a1, a2, a3, a4⟩ := hcrit κ₁ h₁
    obtain ⟨b1, b2, b3, -⟩ := hcrit κ₂ h₂
    refine (le_of_eq ?_).trans
      (shcherbinaTirozziHardFunctional_critical_sub_mul_le hα hτ a1 a2 b1 b2 a3 a4 b3)
    ring
  · exact (continuousAt_shcherbinaTirozziHardFunctional_critical_confinement hα hα2 hτ hκ₀
      hcrit).snd.neg

end SpinGlasses
