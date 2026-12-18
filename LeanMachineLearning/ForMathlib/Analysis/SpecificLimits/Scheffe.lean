/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Scheffé's lemma for series

If probability weights `w n` converge pointwise to probability weights `w₀`, then averages of
uniformly bounded, pointwise convergent functions converge. The point is that the weights move:
dominated convergence alone does not apply.

## Main results

* `tendsto_tsum_mul_of_tendsto_of_hasSum_one`.
-/

@[expose] public section

open Filter
open scoped Topology

/-- **Scheffé's lemma** for series: let `w n`, `w₀` be probability weights with `w n → w₀`
pointwise, and `b n → b₀` pointwise with `|b n i| ≤ C`. Then
`∑' i, w n i * b n i → ∑' i, w₀ i * b₀ i`. -/
theorem tendsto_tsum_mul_of_tendsto_of_hasSum_one {α ι : Type*} {l : Filter α}
    {w : α → ι → ℝ} {w₀ : ι → ℝ} {b : α → ι → ℝ} {b₀ : ι → ℝ} {C : ℝ}
    (hw0 : ∀ a i, 0 ≤ w a i) (hw : ∀ a, HasSum (w a) 1) (hw₀ : HasSum w₀ 1)
    (hlim : ∀ i, Tendsto (fun a => w a i) l (𝓝 (w₀ i))) (hbC : ∀ a i, |b a i| ≤ C)
    (hb : ∀ i, Tendsto (fun a => b a i) l (𝓝 (b₀ i))) :
    Tendsto (fun a => ∑' i, w a i * b a i) l (𝓝 (∑' i, w₀ i * b₀ i)) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hw₀0 : ∀ i, 0 ≤ w₀ i := fun i => ge_of_tendsto' (hlim i) fun a => hw0 a i
  have hC : ∀ i, |b₀ i| ≤ C := fun i => le_of_tendsto' (hb i).abs fun a => hbC a i
  -- the part of the limit weights which is missing from `w a`
  have hm : Tendsto (fun a => ∑' i, max (w₀ i - w a i) 0) l (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (bound := w₀) (g := fun _ : ι => (0 : ℝ))
      hw₀.summable (f := fun a i => max (w₀ i - w a i) 0) (𝓕 := l) (fun i => by
        simpa using ((hlim i).const_sub (w₀ i)).max (tendsto_const_nhds (x := (0 : ℝ))))
      (Eventually.of_forall fun a i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hw0 a i)) (hw₀0 i))
    simpa using this
  have hmS : ∀ a, Summable fun i => max (w₀ i - w a i) 0 := fun a =>
    Summable.of_nonneg_of_le (fun i => le_max_right _ _)
      (fun i => max_le (sub_le_self _ (hw0 a i)) (hw₀0 i)) hw₀.summable
  -- so the two weights are close in `ℓ¹`
  have habs : ∀ a, HasSum (fun i => |w a i - w₀ i|) (2 * ∑' i, max (w₀ i - w a i) 0) := by
    intro a
    have h := ((hw a).sub hw₀).add ((hmS a).hasSum.mul_left 2)
    rw [sub_self, zero_add] at h
    refine h.congr_fun fun i => ?_
    rcases le_total (w a i) (w₀ i) with hi | hi
    · rw [abs_of_nonpos (sub_nonpos.2 hi), max_eq_left (sub_nonneg.2 hi)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.2 hi), max_eq_right (sub_nonpos.2 hi), mul_zero, add_zero]
  have hbd : ∀ (v : ι → ℝ), Summable v → (∀ i, 0 ≤ v i) → ∀ f : ι → ℝ, (∀ i, |f i| ≤ C) →
      Summable fun i => v i * f i := fun v hv hv0 f hf =>
    Summable.of_norm_bounded (g := fun i => v i * C) (Summable.mul_right C hv) fun i => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hv0 i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hv0 i)
  have h2 : Tendsto (fun a => ∑' i, w₀ i * b a i) l (𝓝 (∑' i, w₀ i * b₀ i)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => w₀ i * C)
      (hw₀.summable.mul_right C) (fun i => (hb i).const_mul _) (Eventually.of_forall fun a i => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw₀0 i)]
    exact mul_le_mul_of_nonneg_left (hbC a i) (hw₀0 i)
  have h1 : Tendsto (fun a => ∑' i, w a i * b a i - ∑' i, w₀ i * b a i) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun a => C * (2 * ∑' i, max (w₀ i - w a i) 0))
      (fun a => ?_) (by simpa using (hm.const_mul 2).const_mul C)
    rw [← (hbd _ (hw a).summable (hw0 a) _ (hbC a)).tsum_sub
      (hbd _ hw₀.summable hw₀0 _ (hbC a))]
    refine tsum_of_norm_bounded ((habs a).mul_left C) fun i => ?_
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbC a i) (abs_nonneg _)
  simpa using h1.add h2
