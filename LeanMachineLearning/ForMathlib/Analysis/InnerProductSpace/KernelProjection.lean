/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.Ring.ShiftedResolvent
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The projector onto the kernel of a normal operator

For a normal operator `T` on a finite dimensional inner product space, the orthogonal projector `p`
onto `ker T` annihilates `T` on both sides and `T + p` is invertible. These are the hypotheses of
the low temperature limits of `ForMathlib/Analysis/Normed/Ring/ShiftedResolvent`, which therefore
apply to every positive semidefinite limiting kernel.

## Main results

* `ContinuousLinearMap.exists_units_eq_add_starProjection_ker`: the projector onto the kernel.
* `ContinuousLinearMap.isBigO_mul_lowTemperature_mul_of_isStarNormal`: the low temperature kernel,
  Zavatone-Veth (8.9), for a normal limiting kernel.
-/

public section

open Asymptotics Filter Ring
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E]

/-- **The kernel projector of a normal operator** `T` annihilates `T` on both sides, and `T + p` is
invertible. -/
theorem exists_units_eq_add_starProjection_ker (T : E →L[𝕜] E) [IsStarNormal T] :
    IsIdempotentElem T.ker.starProjection ∧ T * T.ker.starProjection = 0 ∧
      T.ker.starProjection * T = 0 ∧
        ∃ b : (E →L[𝕜] E)ˣ, (b : E →L[𝕜] E) = T + T.ker.starProjection := by
  set p := T.ker.starProjection with hp
  have hTp : ∀ x, T (p x) = 0 := fun x => Submodule.starProjection_apply_mem T.ker x
  have hrange : ∀ x, T x ∈ T.kerᗮ := fun x => by
    rw [← IsStarNormal.orthogonal_range ‹_›]
    exact Submodule.le_orthogonal_orthogonal _ ⟨x, rfl⟩
  have hpT : ∀ x, p (T x) = 0 := fun x =>
    (Submodule.starProjection_apply_eq_zero_iff _).2 (hrange x)
  refine ⟨Submodule.isIdempotentElem_starProjection _, ext hTp, ext hpT, ?_⟩
  have hinj : Function.Injective (T + p : E →L[𝕜] E) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' : T x = -p x := eq_neg_of_add_eq_zero_left hx
    have hmem : T x ∈ T.ker := hx' ▸ neg_mem (Submodule.starProjection_apply_mem T.ker x)
    have hTx : T x = 0 := inner_self_eq_zero.1 (hrange x _ hmem)
    have hpx : p x = x := Submodule.starProjection_eq_self_iff.2 hTx
    rw [hx', neg_eq_zero, hpx] at hTx
    exact hTx
  have hbij : Function.Bijective (T + p : E →L[𝕜] E) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (T + p : E →L[𝕜] E).toLinearMap)).1 hinj⟩
  exact ⟨(isUnit_iff_bijective.2 hbij).unit, rfl⟩

/-- **The low temperature kernel**, Zavatone-Veth (8.9), for a normal (in particular positive
semidefinite) limiting kernel `T` with kernel projector `p`:
`T (Γ⁻¹ g Γ⁻¹ - Γ⁻¹) T = (1 - p) g (1 - p) - T + O(t)`, `Γ = T + t`. -/
theorem isBigO_mul_lowTemperature_mul_of_isStarNormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (T g : E →L[ℝ] E) [IsStarNormal T] :
    (fun t : ℝ => T * (Ring.inverse (T + t • 1) * g * Ring.inverse (T + t • 1)
        - Ring.inverse (T + t • 1)) * T
      - ((1 - T.ker.starProjection) * g * (1 - T.ker.starProjection) - T))
      =O[𝓝[≠] 0] fun t => t := by
  obtain ⟨hp, hTp, hpT, b, hb⟩ := exists_units_eq_add_starProjection_ker T
  exact NormedRing.isBigO_mul_lowTemperature_mul g hp hTp hpT hb

end ContinuousLinearMap
