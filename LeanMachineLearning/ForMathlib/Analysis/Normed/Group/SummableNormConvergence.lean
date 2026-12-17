/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Convergence of families in the sum of the norms

Let `f a` be families in a normed group, indexed by `ι`, with `∑ᵢ ‖f a i - g i‖ → 0` along a filter.
This is the convergence of the space `ℓ¹`, but `f a` and `g` do not have to be summable. The file
shows that every term converges, that the sums of the norms stay bounded, and that the convergence
remains true if one term of `f a` is replaced by a convergent value.

## Main declarations

* `tendsto_apply_of_tendsto_tsum_norm_sub`: every term converges.
* `tendsto_tsum_norm_update_sub_update`: one term is replaced.
* `tsum_norm_le_tsum_norm_add_tsum_norm_sub`: the triangle inequality for `∑ᵢ ‖f i‖`.
-/

@[expose] public section

open Filter Topology

variable {α ι E : Type*} [NormedAddCommGroup E]

/-- The triangle inequality for the sums of the norms. -/
theorem tsum_norm_le_tsum_norm_add_tsum_norm_sub {f g : ι → E} (hg : Summable fun i => ‖g i‖)
    (hs : Summable fun i => ‖f i - g i‖) :
    ∑' i, ‖f i‖ ≤ ∑' i, ‖g i‖ + ∑' i, ‖f i - g i‖ := by
  have h : ∀ i, ‖f i‖ ≤ ‖g i‖ + ‖f i - g i‖ := fun i => norm_le_insert' _ _
  rw [← hg.tsum_add hs]
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (hg.add hs)).tsum_le_tsum h
    (hg.add hs)

variable {l : Filter α} {f : α → ι → E} {g : ι → E} (hs : ∀ a, Summable fun i => ‖f a i - g i‖)
  (h : Tendsto (fun a => ∑' i, ‖f a i - g i‖) l (𝓝 0))

include hs h

/-- If `∑ᵢ ‖f a i - g i‖ → 0`, then `f a i → g i` for every `i`. -/
theorem tendsto_apply_of_tendsto_tsum_norm_sub (i : ι) : Tendsto (fun a => f a i) l (𝓝 (g i)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _)
    (fun a => (hs a).le_tsum i fun _ _ => norm_nonneg _) h

/-- If `∑ᵢ ‖f a i - g i‖ → 0` and `x a → y`, then the sum of the norms still converges to zero
after `f a i` is replaced by `x a` and `g i` by `y`, for one index `i`. -/
theorem tendsto_tsum_norm_update_sub_update [DecidableEq ι] {x : α → E} {y : E}
    (hx : Tendsto x l (𝓝 y)) (i : ι) :
    Tendsto (fun a => ∑' j, ‖Function.update (f a) i (x a) j - Function.update g i y j‖) l
      (𝓝 0) := by
  have key : ∀ a, ∑' j, ‖Function.update (f a) i (x a) j - Function.update g i y j‖ =
      ‖x a - y‖ - ‖f a i - g i‖ + ∑' j, ‖f a j - g j‖ := fun a => by
    rw [← ((hs a).hasSum.update i ‖x a - y‖).tsum_eq]
    exact tsum_congr fun j => (Function.apply_update₂ (fun _ u v => ‖u - v‖) (f a) g i _ _ j)
  simp only [key]
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hx).sub (tendsto_iff_norm_sub_tendsto_zero.1
    (tendsto_apply_of_tendsto_tsum_norm_sub hs h i))).add h
