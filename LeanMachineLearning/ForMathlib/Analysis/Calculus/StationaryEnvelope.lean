/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The envelope theorem at a stationary point

For a bilinear pairing `B` and a potential `g`, let `q l` be a differentiable branch of solutions of
the stationarity equation `Dg (q l) = B l`, the critical points of `x ↦ g x - B l x`. Then the
critical value `l ↦ g (q l) - B l (q l)` has derivative `-B · (q l)`: the derivative of the branch
drops out. No extremality is used, so this applies to saddle points; it is the derivative formula of
the Legendre transform. `UniqueMaximizerEnvelope.lean` and `SaddleEnvelope.lean` treat extrema,
where the branch need not be differentiable. Nor is differentiability needed for a critical branch
which is only `O(u - u₀)`: `HasFDerivWithinAt.comp_prodMk_of_stationary`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {𝕜 Λ E G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Envelope theorem at a stationary point**: along a differentiable branch `q` of critical points
of `x ↦ g x - B l x`, the critical value has derivative `-B · (q l)`. Only the stationarity at `l₀`
is needed. -/
theorem hasFDerivAt_sub_bilinear_of_stationary {g : E → G} {q : Λ → E} {q' : Λ →L[𝕜] E}
    {B : Λ →L[𝕜] E →L[𝕜] G} {l₀ : Λ} (hq : HasFDerivAt q q' l₀)
    (hg : HasFDerivAt g (B l₀) (q l₀)) :
    HasFDerivAt (fun l => g (q l) - B l (q l)) (-B.flip (q l₀)) l₀ := by
  have h₁ : HasFDerivAt (fun l => g (q l)) ((B l₀).comp q') l₀ := hg.comp l₀ hq
  exact (h₁.fun_sub (B.hasFDerivAt.clm_apply hq)).congr_fderiv (by abel)

/-- **Envelope theorem for a branch which is only Lipschitz at the point**: let `Φ` have derivative
`L` at `(x u₀, y u₀)`, let `L` vanish in the second variable, let `x` be differentiable at `u₀`
within `s` and let `y u - y u₀ = O(u - u₀)`. Then `u ↦ Φ (x u, y u)` has derivative `L (x' ·, 0)`
within `s`: the variation of `y` drops out, although `y` need not be differentiable. -/
theorem HasFDerivWithinAt.comp_prodMk_of_stationary {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {Φ : F × E → G} {L : F × E →L[𝕜] G} {x : Λ → F} {x' : Λ →L[𝕜] F} {y : Λ → E}
    {s : Set Λ} {u₀ : Λ} (hx : HasFDerivWithinAt x x' s u₀) (hΦ : HasFDerivAt Φ L (x u₀, y u₀))
    (hstat : ∀ v, L (0, v) = 0) (hy : (fun u => y u - y u₀) =O[𝓝[s] u₀] fun u => u - u₀) :
    HasFDerivWithinAt (fun u => Φ (x u, y u)) (L.comp (x'.prod 0)) s u₀ := by
  have h0 : Tendsto (fun u => u - u₀) (𝓝[s] u₀) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 (tendsto_id'.2 nhdsWithin_le_nhds)
  have hpair : (fun u => (x u, y u) - (x u₀, y u₀)) =O[𝓝[s] u₀] fun u => u - u₀ :=
    hx.isBigO_sub.prod_left hy
  have h1 := (hΦ.isLittleO.comp_tendsto
    (tendsto_sub_nhds_zero_iff.1 (hpair.trans_tendsto h0))).trans_isBigO hpair
  have h2 := (L.comp (ContinuousLinearMap.inl 𝕜 F E)).isBigO_comp
    (fun u => x u - x u₀ - x' (u - u₀)) (𝓝[s] u₀) |>.trans_isLittleO hx.isLittleO
  refine .of_isLittleO ((h1.add h2).congr_left fun u => ?_)
  have h (v : F) (w : E) : L (v, w) = L (v, 0) := by
    rw [← add_zero v, ← zero_add w, ← Prod.mk_add_mk, map_add, hstat, add_zero, add_zero]
  simp only [Function.comp_apply, Prod.mk_sub_mk, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply, zero_apply,
    h (x u - x u₀) (y u - y u₀)]
  rw [show ((x u - x u₀ - x' (u - u₀), 0) : F × E) = (x u - x u₀, 0) - (x' (u - u₀), 0) by simp,
    map_sub]
  abel

/-- The one-variable form of `HasFDerivWithinAt.comp_prodMk_of_stationary`. -/
theorem HasDerivWithinAt.comp_prodMk_of_stationary {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {Φ : F × E → G} {L : F × E →L[𝕜] G} {x : 𝕜 → F} {x' : F} {y : 𝕜 → E}
    {s : Set 𝕜} {u₀ : 𝕜} (hx : HasDerivWithinAt x x' s u₀) (hΦ : HasFDerivAt Φ L (x u₀, y u₀))
    (hstat : ∀ v, L (0, v) = 0) (hy : (fun u => y u - y u₀) =O[𝓝[s] u₀] fun u => u - u₀) :
    HasDerivWithinAt (fun u => Φ (x u, y u)) (L (x', 0)) s u₀ := by
  simpa using (hx.hasFDerivWithinAt.comp_prodMk_of_stationary hΦ hstat hy).hasDerivWithinAt

/-- The case `x u = u` of `HasDerivWithinAt.comp_prodMk_of_stationary`, on a neighbourhood. -/
theorem hasDerivAt_comp_prodMk_of_stationary {Φ : 𝕜 × E → G} {L : 𝕜 × E →L[𝕜] G} {y : 𝕜 → E}
    {x₀ : 𝕜} (hΦ : HasFDerivAt Φ L (x₀, y x₀)) (hstat : ∀ v, L (0, v) = 0)
    (hy : (fun x => y x - y x₀) =O[𝓝 x₀] fun x => x - x₀) :
    HasDerivAt (fun x => Φ (x, y x)) (L (1, 0)) x₀ := by
  rw [← hasDerivWithinAt_univ]
  exact (hasDerivWithinAt_id x₀ _).comp_prodMk_of_stationary hΦ hstat (by rwa [nhdsWithin_univ])
