/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous

/-!
# Jensen's inequality for sublinear functionals

For a convex function, Jensen's inequality needs a probability measure. A continuous sublinear
functional `N` (subadditive and positively homogeneous) satisfies `N (∫ f ∂μ) ≤ ∫ N (f x) ∂μ` for
every measure `μ`, finite or not: `N` is a supremum of continuous linear functionals.

## Main results

* `exists_clm_apply_eq_of_sublinear`: a continuous sublinear functional has a supporting continuous
  linear functional at every point.
* `convexOn_univ_of_sublinear`, `exists_forall_abs_le_mul_norm_of_sublinear`: a sublinear functional
  is convex, and it is bounded by a multiple of the norm when it is continuous.
* `continuous_of_sublinear`: on a finite-dimensional space every sublinear functional is continuous.
* `MeasureTheory.map_integral_le_integral_of_sublinear`: Jensen's inequality.
-/

public section

open Filter MeasureTheory
open scoped Topology

/-- A positively homogeneous functional vanishes at zero. -/
theorem map_zero_of_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) : N 0 = 0 := by
  have := hsmul 2 two_pos 0
  rw [smul_zero] at this
  linarith

/-- A sublinear functional is convex. -/
theorem convexOn_univ_of_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (hadd : ∀ x y, N (x + y) ≤ N x + N y) :
    ConvexOn ℝ Set.univ N := by
  have h (c : ℝ) (hc : 0 ≤ c) (x : E) : N (c • x) = c * N x := by
    rcases hc.eq_or_lt with rfl | hc
    · simp [map_zero_of_sublinear hsmul]
    · exact hsmul c hc x
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => (hadd _ _).trans_eq ?_⟩
  rw [h a ha, h b hb, smul_eq_mul, smul_eq_mul]

/-- A sublinear functional on a finite-dimensional normed space is continuous. -/
theorem continuous_of_sublinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : E → ℝ} (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) : Continuous N :=
  continuousOn_univ.1 ((convexOn_univ_of_sublinear hsmul hadd).continuousOn isOpen_univ)

/-- A continuous sublinear functional on a normed space is bounded by a multiple of the norm. -/
theorem exists_forall_abs_le_mul_norm_of_sublinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : E → ℝ} (hN : Continuous N)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) :
    ∃ C, 0 ≤ C ∧ ∀ x, |N x| ≤ C * ‖x‖ := by
  have h0 := map_zero_of_sublinear hsmul
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hN.continuousAt (x := 0)) 1 one_pos
  simp only [dist_zero_right, h0, Real.norm_eq_abs] at h
  refine ⟨2 / δ, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h0]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc : 0 < δ / 2 / ‖x‖ := by positivity
  have h1 := h (x := (δ / 2 / ‖x‖) • x) (by
    rw [norm_smul_of_nonneg hc.le, div_mul_cancel₀ _ hx'.ne']
    exact half_lt_self hδ)
  simp only [hsmul _ hc, abs_mul, abs_of_pos hc] at h1
  rw [div_mul_eq_mul_div, div_lt_one hx'] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- **Supporting functionals**: a continuous sublinear functional `N` on a real topological vector
space dominates a continuous linear functional with the same value at a given point `v`. -/
theorem exists_clm_apply_eq_of_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {N : E → ℝ} (hN : Continuous N)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (v : E) : ∃ g : E →L[ℝ] ℝ, g v = N v ∧ ∀ x, g x ≤ N x := by
  have h0 := map_zero_of_sublinear hsmul
  obtain ⟨g, hgv, hg⟩ : ∃ g : E →ₗ[ℝ] ℝ, g v = N v ∧ ∀ x, g x ≤ N x := by
    rcases eq_or_ne v 0 with rfl | hv
    · obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (⊥ : E →ₗ.[ℝ] ℝ) N hsmul hadd
        fun x => by
          have hx : (x : E) = 0 := x.property
          rw [hx, h0, show x = 0 from Subtype.ext hx, LinearPMap.map_zero]
      exact ⟨g, by rw [map_zero, h0], hg⟩
    · have hval (c : ℝ) (h : c • v ∈ (LinearPMap.mkSpanSingleton v (N v) hv).domain) :
          LinearPMap.mkSpanSingleton v (N v) hv ⟨c • v, h⟩ = c * N v :=
        LinearPMap.mkSpanSingleton'_apply (σ := .id ℝ) v (N v) _ c h
      obtain ⟨g, hgf, hg⟩ := exists_extension_of_le_sublinear
        (LinearPMap.mkSpanSingleton v (N v) hv) N hsmul hadd fun ⟨x, hx⟩ => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
          rw [hval]
          rcases lt_trichotomy c 0 with h | rfl | h
          · have h1 := hsmul (-c) (neg_pos.2 h) v
            have h2 := hadd (c • v) (-c • v)
            simp only [neg_smul, add_neg_cancel, h0] at h1 h2
            linarith
          · simp [h0]
          · exact (hsmul c h v).ge
      have h1 := (hgf ⟨(1 : ℝ) • v, Submodule.mem_span_singleton.2 ⟨1, rfl⟩⟩).trans (hval 1 _)
      exact ⟨g, by simpa using h1, hg⟩
  have hc : ContinuousAt g 0 := by
    have hu : Tendsto N (𝓝 0) (𝓝 0) := by simpa [h0] using hN.tendsto 0
    have hl : Tendsto (fun x => -N (-x)) (𝓝 0) (𝓝 0) := by
      simpa [h0] using ((hN.comp continuous_neg).tendsto 0).neg
    rw [ContinuousAt, map_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun x => neg_le.1 (by simpa using hg (-x))) hg
  exact ⟨⟨g, continuous_of_continuousAt_zero g hc⟩, hgv, hg⟩

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : E → ℝ} {f : α → E}

/-- A continuous sublinear functional of an integrable function is integrable. -/
theorem Integrable.comp_of_sublinear (hf : Integrable f μ) (hN : Continuous N)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) : Integrable (fun x => N (f x)) μ := by
  obtain ⟨C, -, hC⟩ := exists_forall_abs_le_mul_norm_of_sublinear hN hsmul
  exact (hf.norm.const_mul C).mono' (hN.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => hC (f x))

/-- **Jensen's inequality for a sublinear functional** `N` and an arbitrary measure:
`N (∫ f ∂μ) ≤ ∫ N (f x) ∂μ`. -/
theorem map_integral_le_integral_of_sublinear [CompleteSpace E] (hN : Continuous N)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (hf : Integrable f μ) : N (∫ x, f x ∂μ) ≤ ∫ x, N (f x) ∂μ := by
  obtain ⟨g, hg, hle⟩ := exists_clm_apply_eq_of_sublinear hN hsmul hadd (∫ x, f x ∂μ)
  rw [← hg, ← g.integral_comp_comm hf]
  exact integral_mono (g.integrable_comp hf) (hf.comp_of_sublinear hN hsmul) fun x => hle (f x)

end MeasureTheory
