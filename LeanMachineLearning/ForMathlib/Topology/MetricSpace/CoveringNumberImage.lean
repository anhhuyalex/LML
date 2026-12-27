/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Covering numbers of images

If `f` maps points at distance at most `ε` to points at distance at most `η`, then the covering
number of `f '' A` at scale `η` is at most the covering number of `A` at scale `ε`. For a Lipschitz
map with constant `K` one can take `η = K ε`. This bounds the covering numbers of a class of
functions which depends in a Lipschitz way on a parameter by the covering numbers of the set of
parameters: apply it to the map from parameters to functions with the uniform distance.

## Main results

* `Metric.externalCoveringNumber_image_le`, `Metric.coveringNumber_image_le`: the general bounds.
* `LipschitzWith.externalCoveringNumber_image_le`, `LipschitzOnWith.coveringNumber_image_le`:
  Lipschitz maps.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.7.
-/

public section

open Metric Set
open scoped NNReal

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y} {A : Set X}
  {ε η K : ℝ≥0}

/-- If `f` maps the points at distance at most `ε` from a point of `A` to points at distance at most
`η` from its image, then `f '' A` has external covering number at scale `η` at most that of `A` at
scale `ε`. -/
theorem Metric.externalCoveringNumber_image_le
    (hf : ∀ x ∈ A, ∀ y, edist x y ≤ ε → edist (f x) (f y) ≤ η) :
    externalCoveringNumber η (f '' A) ≤ externalCoveringNumber ε A := by
  refine le_iInf₂ fun C hC ↦ le_trans (IsCover.externalCoveringNumber_le_encard (C := f '' C) ?_)
    (encard_image_le _ _)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := hC hx
  exact ⟨f c, mem_image_of_mem f hc, hf x hx c hxc⟩

/-- If `f` maps points of `A` at distance at most `ε` to points at distance at most `η`, then
`f '' A` has covering number at scale `η` at most that of `A` at scale `ε`. -/
theorem Metric.coveringNumber_image_le
    (hf : ∀ x ∈ A, ∀ y ∈ A, edist x y ≤ ε → edist (f x) (f y) ≤ η) :
    coveringNumber η (f '' A) ≤ coveringNumber ε A := by
  refine le_iInf₂ fun C hCA ↦ le_iInf fun hC ↦ le_trans
    (IsCover.coveringNumber_le_encard (image_mono hCA) ?_) (encard_image_le f C)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := hC hx
  exact ⟨f c, mem_image_of_mem f hc, hf x hx c (hCA hc) hxc⟩

/-- The external covering number of the image under a `K`-Lipschitz map, at scale `K ε`. -/
theorem LipschitzWith.externalCoveringNumber_image_le (hf : LipschitzWith K f) (ε : ℝ≥0)
    (A : Set X) : externalCoveringNumber (K * ε) (f '' A) ≤ externalCoveringNumber ε A :=
  Metric.externalCoveringNumber_image_le fun x _ y hxy ↦ (hf x y).trans <| by
    rw [ENNReal.coe_mul]
    gcongr

/-- The covering number of the image of `A` under a map which is `K`-Lipschitz on `A`, at scale
`K ε`. -/
theorem LipschitzOnWith.coveringNumber_image_le (hf : LipschitzOnWith K f A) (ε : ℝ≥0) :
    coveringNumber (K * ε) (f '' A) ≤ coveringNumber ε A :=
  Metric.coveringNumber_image_le fun x hx y hy hxy ↦ (hf hx hy).trans <| by
    rw [ENNReal.coe_mul]
    gcongr
