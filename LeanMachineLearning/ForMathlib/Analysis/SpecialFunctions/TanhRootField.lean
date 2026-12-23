/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint

/-!
# Dependence of the positive root of `m = tanh (β m + h)` on the field

For `h ≥ 0` the equation `m = tanh (β m + h)` has at most one positive root. The root is
nondecreasing in `h`, and it depends continuously on `h ≥ 0`, including at `h = 0`.

* `Real.root_le_root_of_field_le`: monotonicity.
* `Real.tendsto_root_field`: continuity.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- The positive root of `m = tanh (β m + h)` is nondecreasing in the field `h ≥ 0`. -/
theorem root_le_root_of_field_le {β h h' m m' : ℝ} (hh : 0 ≤ h) (hle : h ≤ h')
    (hroot : tanh (β * m + h) = m) (hm' : 0 < m') (hroot' : tanh (β * m' + h') = m') :
    m ≤ m' := by
  by_contra! hlt
  have h1 := tanh_mul_add_sub_self_neg_of_root_lt (hh.trans hle) hm' hroot' hlt
  have h2 : tanh (β * m + h) ≤ tanh (β * m + h') := tanh_strictMono.monotone (by linarith)
  linarith

/-- **The positive root of `m = tanh (β m + h)` increases strictly with the field.** -/
theorem root_lt_root_of_field_lt {β h h' m m' : ℝ} (hh : 0 ≤ h) (hlt : h < h')
    (hroot : tanh (β * m + h) = m) (hm' : 0 < m') (hroot' : tanh (β * m' + h') = m') :
    m < m' := by
  refine (root_le_root_of_field_le hh hlt.le hroot hm' hroot').lt_of_ne ?_
  rintro rfl
  linarith [tanh_strictMono.injective (hroot.trans hroot'.symm)]

/-- **The positive root of `m = tanh (β m + h)` is continuous in the field**, on every set `S` of
fields `h ≥ 0`. -/
theorem tendsto_root_field {β h₀ : ℝ} {S : Set ℝ} (hS : S ⊆ Ici 0) (hh₀ : h₀ ∈ S) {m : ℝ → ℝ}
    (hm : ∀ h ∈ S, 0 < m h) (hroot : ∀ h ∈ S, tanh (β * m h + h) = m h) :
    Tendsto m (𝓝[S] h₀) (𝓝 (m h₀)) := by
  have hcont (c : ℝ) : Tendsto (fun h => tanh (β * c + h) - c) (𝓝[S] h₀)
      (𝓝 (tanh (β * c + h₀) - c)) := by
    have : Continuous fun h => tanh (β * c + h) - c :=
      (continuous_tanh.comp (by fun_prop)).sub continuous_const
    exact this.continuousAt.continuousWithinAt
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hc0 : 0 < max a (m h₀ / 2) := lt_max_of_lt_right (half_pos (hm h₀ hh₀))
    have hc : max a (m h₀ / 2) < m h₀ := max_lt ha (half_lt_self (hm h₀ hh₀))
    have h1 := tanh_mul_add_sub_self_pos_of_lt_of_root (hS hh₀) (hm h₀ hh₀) (hroot h₀ hh₀) hc0 hc
    filter_upwards [(hcont _).eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with h h2 h3
    refine (le_max_left a (m h₀ / 2)).trans_lt (not_le.1 fun hle => ?_)
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, hroot h h3, sub_self] at h2
      exact lt_irrefl _ h2
    · exact h2.not_gt (tanh_mul_add_sub_self_neg_of_root_lt (hS h3) (hm h h3) (hroot h h3) hlt)
  · have h1 := tanh_mul_add_sub_self_neg_of_root_lt (hS hh₀) (hm h₀ hh₀) (hroot h₀ hh₀) hb
    filter_upwards [(hcont _).eventually (gt_mem_nhds h1), self_mem_nhdsWithin] with h h2 h3
    refine not_le.1 fun hle => ?_
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hroot h h3, sub_self] at h2
      exact lt_irrefl _ h2
    · exact h2.not_gt (tanh_mul_add_sub_self_pos_of_lt_of_root (hS h3) (hm h h3) (hroot h h3)
        ((hm h₀ hh₀).trans hb) hlt)

end Real
