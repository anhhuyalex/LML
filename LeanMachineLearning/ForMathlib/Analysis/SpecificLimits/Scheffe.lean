/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Scheffé's lemma for series

If nonnegative weights `w n` converge pointwise to weights `w₀` and their total masses converge to
the total mass of `w₀`, then the weighted sums of uniformly bounded, pointwise convergent functions
converge. The point is that the weights move: dominated convergence alone does not apply.

## Main results

* `tendsto_tsum_smul_of_tendsto_of_hasSum`.
-/

@[expose] public section

open Filter
open scoped Topology

/-- **Scheffé's lemma** for series: let `w n`, `w₀` be nonnegative weights with `w n → w₀`
pointwise and total masses `s n → s₀`, and let `b n → b₀` pointwise with `‖b n i‖ ≤ C`. Then
`∑' i, w n i • b n i → ∑' i, w₀ i • b₀ i`. -/
theorem tendsto_tsum_smul_of_tendsto_of_hasSum {α ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {l : Filter α} {w : α → ι → ℝ} {w₀ : ι → ℝ}
    {s : α → ℝ} {s₀ : ℝ} {b : α → ι → E} {b₀ : ι → E} {C : ℝ} (hw0 : ∀ a i, 0 ≤ w a i)
    (hw : ∀ a, HasSum (w a) (s a)) (hw₀ : HasSum w₀ s₀) (hs : Tendsto s l (𝓝 s₀))
    (hlim : ∀ i, Tendsto (fun a => w a i) l (𝓝 (w₀ i))) (hbC : ∀ a i, ‖b a i‖ ≤ C)
    (hb : ∀ i, Tendsto (fun a => b a i) l (𝓝 (b₀ i))) :
    Tendsto (fun a => ∑' i, w a i • b a i) l (𝓝 (∑' i, w₀ i • b₀ i)) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hw₀0 : ∀ i, 0 ≤ w₀ i := fun i => ge_of_tendsto' (hlim i) fun a => hw0 a i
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
  have habs : ∀ a, HasSum (fun i => |w a i - w₀ i|)
      (s a - s₀ + 2 * ∑' i, max (w₀ i - w a i) 0) := by
    intro a
    refine (((hw a).sub hw₀).add ((hmS a).hasSum.mul_left 2)).congr_fun fun i => ?_
    rcases le_total (w a i) (w₀ i) with hi | hi
    · rw [abs_of_nonpos (sub_nonpos.2 hi), max_eq_left (sub_nonneg.2 hi)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.2 hi), max_eq_right (sub_nonpos.2 hi), mul_zero, add_zero]
  have hbd : ∀ (v : ι → ℝ), Summable v → (∀ i, 0 ≤ v i) → ∀ f : ι → E, (∀ i, ‖f i‖ ≤ C) →
      Summable fun i => v i • f i := fun v hv hv0 f hf =>
    Summable.of_norm_bounded (g := fun i => v i * C) (Summable.mul_right C hv) fun i => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv0 i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hv0 i)
  have h2 : Tendsto (fun a => ∑' i, w₀ i • b a i) l (𝓝 (∑' i, w₀ i • b₀ i)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => w₀ i * C)
      (hw₀.summable.mul_right C) (fun i => (hb i).const_smul _)
      (Eventually.of_forall fun a i => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀0 i)]
    exact mul_le_mul_of_nonneg_left (hbC a i) (hw₀0 i)
  have h1 : Tendsto (fun a => ∑' i, w a i • b a i - ∑' i, w₀ i • b a i) l (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun a => (s a - s₀ + 2 * ∑' i, max (w₀ i - w a i) 0) * C) (fun a => ?_)
      (by simpa using ((hs.sub_const s₀).add (hm.const_mul 2)).mul_const C)
    rw [← (hbd _ (hw a).summable (hw0 a) _ (hbC a)).tsum_sub
      (hbd _ hw₀.summable hw₀0 _ (hbC a))]
    refine tsum_of_norm_bounded ((habs a).mul_right C) fun i => ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbC a i) (abs_nonneg _)
  simpa using h1.add h2
