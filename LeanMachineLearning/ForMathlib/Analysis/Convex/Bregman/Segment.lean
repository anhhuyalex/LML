/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Convex.Bregman

/-!
# The Bregman divergence between points of a segment

Let `ψ` be convex. If `b` is on the segment from `a` to `c`, then `D_ψ(a, b) + D_ψ(b, c) ≤
D_ψ(a, c)`: the reversed triangle inequality. So the divergence decreases when one of its two points
moves towards the other one, and on the line it does not increase when both points are projected to
an interval.

## Main results

* `ConvexOn.bregmanDiv_add_bregmanDiv_le`: the reversed triangle inequality on a segment.
* `ConvexOn.bregmanDiv_max_min_le`: the projection to an interval.
-/

public section

open TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The reversed triangle inequality for the Bregman divergence on a segment.** -/
theorem ConvexOn.bregmanDiv_add_bregmanDiv_le {K : Set F} {ψ : F → ℝ} (h : ConvexOn ℝ K ψ)
    {a b c : F} (ha : a ∈ K) (hc : c ∈ K) (hb : b ∈ segment ℝ a c) (hdb : DifferentiableAt ℝ ψ b)
    (hdc : DifferentiableAt ℝ ψ c) :
    bregmanDiv ψ a b + bregmanDiv ψ b c ≤ bregmanDiv ψ a c := by
  have hbK : b ∈ K := h.1.segment_subset ha hc hb
  have h1 := bregmanDiv_add_bregmanDiv ψ c b c
  have h2 := h.bregmanDiv_nonneg hc hbK hdb
  have h3 := h.bregmanDiv_nonneg hbK hc hdc
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hb
  rw [bregmanDiv_add_bregmanDiv]
  set L := fderiv ℝ ψ c - fderiv ℝ ψ (x • a + y • c)
  have e1 : a - (x • a + y • c) = y • (a - c) := by
    rw [eq_sub_of_add_eq hxy]
    module
  have e2 : c - (x • a + y • c) = -(x • (a - c)) := by
    rw [eq_sub_of_add_eq hxy]
    module
  rw [bregmanDiv_self, e2] at h1
  simp only [map_neg, map_smul, smul_eq_mul] at h1
  rw [e1, map_smul, smul_eq_mul]
  rcases hx.eq_or_lt with rfl | hx
  · have : L = 0 := by simp [L, show y = 1 by linarith]
    simp [this]
  · have h4 : L (a - c) ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hx
    linarith [mul_nonpos_of_nonneg_of_nonpos hy h4]

/-- **The projection to an interval does not increase the Bregman divergence.** -/
theorem ConvexOn.bregmanDiv_max_min_le {K : Set ℝ} {ψ : ℝ → ℝ} (h : ConvexOn ℝ K ψ)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ ψ x) {l r u v : ℝ} (hl : l ∈ K) (hr : r ∈ K) (hlr : l ≤ r)
    (hu : u ∈ K) (hv : v ∈ K) :
    bregmanDiv ψ (max l (min r u)) (max l (min r v)) ≤ bregmanDiv ψ u v := by
  by_cases he : max l (min r u) = max l (min r v)
  · rw [he, bregmanDiv_self]
    exact h.bregmanDiv_nonneg hu hv (hd v hv)
  have hp (x : ℝ) (hx : x ∈ K) : max l (min r x) ∈ K :=
    h.1.ordConnected.out hl hr ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
  have h1 : max l (min r v) ∈ segment ℝ u v := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    grind
  have h2 : max l (min r u) ∈ segment ℝ u (max l (min r v)) := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    grind
  linarith [h.bregmanDiv_add_bregmanDiv_le hu hv h1 (hd _ (hp v hv)) (hd v hv),
    h.bregmanDiv_add_bregmanDiv_le hu (hp v hv) h2 (hd _ (hp u hu)) (hd _ (hp v hv)),
    h.bregmanDiv_nonneg hu (hp u hu) (hd _ (hp u hu)),
    h.bregmanDiv_nonneg (hp v hv) hv (hd v hv)]
