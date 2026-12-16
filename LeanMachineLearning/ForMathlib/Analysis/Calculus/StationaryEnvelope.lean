/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The envelope theorem at a stationary point

For a bilinear pairing `B` and a potential `g`, let `q l` be a differentiable branch of solutions of
the stationarity equation `Dg (q l) = B l`, the critical points of `x ↦ g x - B l x`. Then the
critical value `l ↦ g (q l) - B l (q l)` has derivative `-B · (q l)`: the derivative of the branch
drops out. No extremality is used, so this applies to saddle points; it is the derivative formula of
the Legendre transform. `UniqueMaximizerEnvelope.lean` and `SaddleEnvelope.lean` treat extrema,
where the branch need not be differentiable.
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
