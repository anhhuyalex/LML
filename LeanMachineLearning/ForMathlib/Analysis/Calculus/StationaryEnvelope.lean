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
where the branch need not be differentiable.  Nor is differentiability needed for a critical
branch which is only `O(x - x₀)`: `hasDerivAt_comp_prodMk_of_stationary`.
-/

@[expose] public section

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

/-- **Envelope theorem for a branch which is only Lipschitz at the point**: if `Φ` has derivative
`L` at `(x₀, y x₀)`, `L` vanishes in the second variable, and `y x - y x₀ = O(x - x₀)`, then
`x ↦ Φ (x, y x)` has derivative `L (1, 0)`: the variation of `y` drops out, although `y` need not
be differentiable. -/
theorem hasDerivAt_comp_prodMk_of_stationary {Φ : 𝕜 × E → G} {L : 𝕜 × E →L[𝕜] G} {y : 𝕜 → E}
    {x₀ : 𝕜} (hΦ : HasFDerivAt Φ L (x₀, y x₀)) (hstat : ∀ v, L (0, v) = 0)
    (hy : (fun x => y x - y x₀) =O[nhds x₀] fun x => x - x₀) :
    HasDerivAt (fun x => Φ (x, y x)) (L (1, 0)) x₀ := by
  have hpair : (fun x => (x, y x) - (x₀, y x₀)) =O[nhds x₀] fun x => x - x₀ :=
    (Asymptotics.isBigO_refl _ _).prod_left hy
  have htend : Filter.Tendsto (fun x => (x, y x)) (nhds x₀) (nhds (x₀, y x₀)) := by
    have h0 := hpair.trans_tendsto (tendsto_sub_nhds_zero_iff.2 Filter.tendsto_id)
    exact tendsto_sub_nhds_zero_iff.1 h0
  rw [hasDerivAt_iff_isLittleO]
  refine ((hΦ.isLittleO.comp_tendsto htend).trans_isBigO hpair).congr_left fun x => ?_
  have h : L ((x, y x) - (x₀, y x₀)) = (x - x₀) • L (1, 0) := by
    rw [show (x, y x) - (x₀, y x₀) = (x - x₀) • ((1, 0) : 𝕜 × E) + (0, y x - y x₀) by
      simp [Prod.smul_mk], map_add, map_smul, hstat, add_zero]
  simp only [Function.comp_apply, h]
