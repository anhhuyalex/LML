/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ImplicitUniqueSolution
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The replica symmetric overlap is a smooth function of the parameters

For `h ≠ 0` the equation `q = 𝔼 tanh² (β √q z + h)` has exactly one solution `q = q(β, h)`. Its
residual `x - 𝔼 tanh² (β √x z + h)` has a positive derivative in `x` at the solution (Talagrand,
Lemma 1.9.3), so the implicit function theorem shows that `(β, h) ↦ q(β, h)` is of class `C¹` on
the set `h ≠ 0`. No high temperature condition is needed.

## Main results

* `SpinGlasses.contDiffAt_fixedPoint`: the statement above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlasses

/-- **The replica symmetric overlap is `C¹` in `(β, h)` for `h ≠ 0`.** If `Q (β, h)` solves
`q = 𝔼 tanh² (β √q z + h)` for all `(β, h)` with `h ≠ 0`, then `Q` is continuously differentiable
at each such point. -/
theorem contDiffAt_fixedPoint {Q : ℝ × ℝ → ℝ}
    (hQ : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      ∫ z, Real.tanh (p.1 * √(Q p) * z + p.2) ^ 2 ∂gaussianReal 0 1 = Q p)
    {p : ℝ × ℝ} (hp : p.2 ≠ 0) : ContDiffAt ℝ 1 Q p := by
  have hpos : 0 < Q p := (hQ p hp).symm ▸ fixedPointMap_pos hp (p.1 * √(Q p))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℝ, ∀ r,
      Φ r = ∫ z, Real.tanh (r.1 * z + r.2) ^ 2 ∂gaussianReal 0 1 :=
    ⟨_, fun _ => rfl⟩
  have hΦ1 : ContDiff ℝ 1 Φ := funext hΦ ▸ contDiff_one_integral_tanh_sq
  let F : (ℝ × ℝ) × ℝ → ℝ := fun u => u.2 - Φ (u.1.1 * √u.2, u.1.2)
  have hF : ContDiffAt ℝ 1 F (p, Q p) := by
    have h1 : ContDiffAt ℝ 1 (fun u : (ℝ × ℝ) × ℝ => (u.1.1 * √u.2, u.1.2)) (p, Q p) :=
      ((contDiffAt_fst.fst).mul (contDiffAt_snd.sqrt hpos.ne')).prodMk contDiffAt_fst.snd
    exact contDiffAt_snd.sub (hΦ1.contDiffAt.comp (p, Q p) h1)
  obtain ⟨D, hD0, hD⟩ := exists_pos_hasDerivAt_sub_fixedPointMap hpos (hQ p hp)
  refine hF.of_forall_apply_eq_imp_eq one_ne_zero (by simpa only [F, hΦ] using hD) hD0.ne' ?_
  filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with r hr0 x hx
  have h0 : Φ (p.1 * √(Q p), p.2) = Q p := (hΦ (p.1 * √(Q p), p.2)).trans (hQ p hp)
  have h1 : x - Φ (r.1 * √x, r.2) = Q p - Φ (p.1 * √(Q p), p.2) := hx
  rw [h0, sub_self, sub_eq_zero] at h1
  exact fixedPoint_unique (.inr hr0) ((hΦ (r.1 * √x, r.2)).symm.trans h1.symm) (hQ r hr0)

end SpinGlasses
