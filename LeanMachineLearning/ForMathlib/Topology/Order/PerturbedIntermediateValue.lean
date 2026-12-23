/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Level sets of a perturbed function of one variable

Let `g` be a continuous function on the plane such that `g(·, 0)` crosses the level `g(r, 0)` at
`r`. By the intermediate value theorem, for small `d > 0` the function `g(·, d)` takes the same
value near `r`.

* `exists_pos_and_eq_of_eventually_lt`: a point `(x, d)` near `(r, 0)` with `d > 0` on the level set
  of `(r, 0)`.
-/

public section

open Filter Set Topology

/-- **A perturbation that keeps the value of a function:** if `g(·, 0)` takes values on both sides
of `g(r, 0)` near `r`, then there are points `(x, d)` near `(r, 0)` with `d > 0` and
`g(x, d) = g(r, 0)`. -/
theorem exists_pos_and_eq_of_eventually_lt {g : ℝ × ℝ → ℝ} (hg : Continuous g) {r : ℝ}
    (hlt : ∀ᶠ κ in 𝓝[>] (0 : ℝ), g (r - κ, 0) < g (r, 0) ∧ g (r, 0) < g (r + κ, 0))
    {E : ℝ × ℝ → Prop} (hE : ∀ᶠ z in 𝓝 (r, (0 : ℝ)), E z) :
    ∃ x d : ℝ, 0 < d ∧ E (x, d) ∧ g (x, d) = g (r, 0) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hE
  obtain ⟨κ, ⟨h1, h2⟩, hκ0, hκ⟩ := (hlt.and (Ioo_mem_nhdsGT hρ)).exists
  have h3 : ∀ x, Tendsto (fun d : ℝ => g (x, d)) (𝓝[>] 0) (𝓝 (g (x, 0))) := fun x =>
    ((hg.comp (by fun_prop : Continuous fun d : ℝ => (x, d))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨d, ⟨h4, h5⟩, hd0, hd⟩ := (((h3 _).eventually_lt_const h1).and
    ((h3 _).eventually_const_lt h2) |>.and (Ioo_mem_nhdsGT hρ)).exists
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (by linarith : r - κ ≤ r + κ)
    (hg.comp (by fun_prop : Continuous fun x : ℝ => (x, d))).continuousOn ⟨h4.le, h5.le⟩
  refine ⟨x, d, hd0, hball ?_, hx'⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hd0]
  exact ⟨abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩, hd⟩
