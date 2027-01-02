/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Function

/-!
# Minima of convex functions from a flat lower support, and limits of convex functions

## Main results

* `ConvexOn.isMinOn_of_hasFDerivWithinAt_zero_of_le`: a convex function `f` on `s` has a minimum at
  `q ∈ s` if some function `g ≤ f` with `g q = f q` has derivative zero at `q` within `s`. The
  function `f` need not be differentiable.
* `ConvexOn.of_tendsto`: a pointwise limit of convex functions on `s` is convex on `s`.
-/

@[expose] public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f g : E → ℝ} {q : E}

/-- A convex function has a minimum at `q` if a function below it, equal to it at `q`, has
derivative zero at `q` within the set. -/
theorem ConvexOn.isMinOn_of_hasFDerivWithinAt_zero_of_le (hf : ConvexOn ℝ s f) (hq : q ∈ s)
    (hg : HasFDerivWithinAt g (0 : E →L[ℝ] ℝ) s q) (hle : ∀ v ∈ s, g v ≤ f v) (heq : g q = f q) :
    IsMinOn f s q := by
  intro v hv
  have hmem : MapsTo (fun t : ℝ => q + t • (v - q)) (Icc 0 1) s := fun t ht =>
    hf.1.add_smul_sub_mem hq hv ht
  have hline : HasDerivWithinAt (fun t : ℝ => q + t • (v - q)) (v - q) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (v - q)).const_add q).hasDerivWithinAt
  have hd : HasDerivWithinAt (fun t : ℝ => g (q + t • (v - q))) 0 (Icc 0 1) 0 :=
    (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hg hline hmem (by simp))
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hd
  rw [Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)] at hslope
  refine sub_nonneg.1 (le_of_tendsto hslope ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have h1 := hle _ (hmem ⟨ht.1.le, ht.2⟩)
  have h2 := hf.2 hq hv (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 t)
  rw [show (1 - t) • q + t • v = q + t • (v - q) by module, smul_eq_mul, smul_eq_mul] at h2
  rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht.1]
  linarith

/-- A pointwise limit of convex functions is convex. -/
theorem ConvexOn.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → E → ℝ}
    (hs : Convex ℝ s) (hF : ∀ i, ConvexOn ℝ s (F i))
    (h : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 (f x))) : ConvexOn ℝ s f :=
  ⟨hs, fun x hx y hy a b ha hb hab => le_of_tendsto_of_tendsto' (h _ (hs hx hy ha hb hab))
    (((h x hx).const_smul a).add ((h y hy).const_smul b)) fun i => (hF i).2 hx hy ha hb hab⟩
