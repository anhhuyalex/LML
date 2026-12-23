/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smoothness of the unique solution of an equation

The implicit function theorem provides, near a solution, a smooth function that solves the
equation. If the equation is known to have only one solution, for example by a monotonicity
argument, then this function is the solution. The unknown is a scalar here, so that the hypothesis
on the partial derivative says that it is not zero.

## Main results

* `ContDiffAt.of_forall_apply_eq_imp_eq`: the statement above.
-/

@[expose] public section

open Filter Topology

/-- **The unique solution of a smooth equation is smooth.** Let `F` be of class `C^n` at
`(p, Q p)`, `n ≠ 0`, with nonzero partial derivative in the scalar variable. If, for `r` near `p`,
`x = Q r` is the only possible solution of `F (r, x) = F (p, Q p)`, then `Q` is of class `C^n` at
`p`. The continuity of `Q` is a conclusion, not a hypothesis. -/
theorem ContDiffAt.of_forall_apply_eq_imp_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {n : WithTop ℕ∞} {F : E × 𝕜 → 𝕜} {Q : E → 𝕜} {p : E} {D : 𝕜}
    (hF : ContDiffAt 𝕜 n F (p, Q p)) (hn : n ≠ 0) (hD : HasDerivAt (fun x => F (p, x)) D (Q p))
    (hD0 : D ≠ 0) (hQ : ∀ᶠ r in 𝓝 p, ∀ x, F (r, x) = F (p, Q p) → x = Q r) :
    ContDiffAt 𝕜 n Q p := by
  have hpartial : fderiv 𝕜 F (p, Q p) (0, 1) = D :=
    ((hF.differentiableAt hn).hasFDerivAt.comp_hasDerivAt (Q p)
      ((hasDerivAt_const (Q p) p).prodMk (hasDerivAt_id (Q p)))).unique hD
  have hinv : (fderiv 𝕜 F (p, Q p) ∘L .inr 𝕜 E 𝕜).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 D hD0), ?_⟩
    ext
    simp [hpartial]
  refine (hF.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually_apply_implicitFunction hn hinv, hQ] with r hr hr'
  exact (hr' _ hr).symm
