/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Analysis.ODE.VariationOfConstants

/-!
# Linear equations with a rough additive forcing

The integral equation `x t = w t + ∫₀ᵗ L (x u) du` makes sense for a forcing `w` which is only
continuous, such as a Brownian path, and is solved by variation of constants applied to `L ∘ w`.

## Main results

* `ContinuousLinearMap.add_integral_exp_smul_eq_add_integral`.
-/

public section

open intervalIntegral NormedSpace Set

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The solution of a linear equation with continuous additive forcing**: the curve
`x t = w t + ∫₀ᵗ e^((t - s) L) (L (w s)) ds` satisfies `x t = w t + ∫₀ᵗ L (x u) du`. -/
theorem add_integral_exp_smul_eq_add_integral (L : E →L[ℝ] E) {w : ℝ → E} (hw : Continuous w)
    {x : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc (0 : ℝ) t, x u = w u + ∫ s in (0 : ℝ)..u, exp ((u - s) • L) (L (w s))) :
    x t = w t + ∫ u in (0 : ℝ)..t, L (x u) := by
  have h := TauCeti.integral_propagator_apply_eq (𝕜 := ℝ) (P := fun _ => L)
    (F := fun s => L (w s)) (a := 0) (b := t) (t₀ := 0) (t := t)
    continuousOn_const.integrableOn_Icc (L.continuous.comp hw).continuousOn.integrableOn_Icc
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simp only [TauCeti.propagator_const, RCLike.ofReal_real_eq_id, id_eq] at h
  rw [hx t ⟨ht, le_rfl⟩, h]
  congr 1
  refine integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  rw [hx u hu, map_add, add_comm]

end ContinuousLinearMap
