/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The envelope theorem for the replica symmetric functional of a spherical model

Replica and cavity computations for Gaussian integrals end with the extremum over `(q, q̂)` of
`log q̂ - q q̂ - λ q + V (q)`, where the potential `V` carries the disorder. The entropy terms are
stationary at `q̂ = 1 / q`, and stationarity in `q` reads `V' (q) = 1 / q + λ`. Along a
differentiable branch of the saddle point the derivative in `λ` is `-q`, because the derivative of
the branch drops out.

The potential is `V (q) = -q² / 2` for a Wigner matrix and `V (q) = α⁻¹ log (1 + α q)` for a
sample covariance matrix of aspect ratio `α`.

## Main statements

* `Real.hasDerivAt_log_sub_mul_add_left`, `Real.hasDerivAt_log_sub_mul_add_right`: the partial
  derivatives in `q` and `q̂`.
* `Real.stationary_log_sub_mul_add_iff`: the saddle point equations.
* `Real.hasDerivAt_log_inv_sub_mul_add_of_stationary`: the envelope theorem.
-/

@[expose] public section

namespace Real

/-- The derivative of the replica symmetric functional in the overlap `q`. -/
theorem hasDerivAt_log_sub_mul_add_left {V : ℝ → ℝ} {V' q : ℝ} (hV : HasDerivAt V V' q)
    (lam qh : ℝ) :
    HasDerivAt (fun q => log qh - q * qh - lam * q + V q) (-qh - lam + V') q := by
  have := (((hasDerivAt_id' q).mul_const qh).const_sub (log qh)).sub
    ((hasDerivAt_id' q).const_mul lam)
  refine (this.add hV).congr_deriv ?_
  ring

/-- The derivative of the replica symmetric functional in the conjugate `q̂`. -/
theorem hasDerivAt_log_sub_mul_add_right (lam q v : ℝ) {qh : ℝ} (hqh : qh ≠ 0) :
    HasDerivAt (fun qh => log qh - q * qh - lam * q + v) (qh⁻¹ - q) qh := by
  have := (((Real.hasDerivAt_log hqh).sub ((hasDerivAt_id' qh).const_mul q)).sub_const
    (lam * q)).add_const v
  refine this.congr_deriv ?_
  simp

/-- **The saddle point equations** of the replica symmetric functional: `q̂ = 1 / q` and
`V' (q) = 1 / q + λ`, where `V'` is the value of the derivative of the potential at `q`. -/
theorem stationary_log_sub_mul_add_iff {V' lam q qh : ℝ} :
    (qh⁻¹ - q = 0 ∧ -qh - lam + V' = 0) ↔ qh = q⁻¹ ∧ V' = q⁻¹ + lam := by
  rw [sub_eq_zero, inv_eq_iff_eq_inv]
  refine and_congr_right fun h => ?_
  subst h
  constructor <;> intro h <;> linarith

/-- **Envelope theorem**: at a differentiable branch `q` of the saddle point, the value of
`log q̂ - q q̂ - λ q + V q` at `q̂ = 1 / q` has derivative `-q` in `λ`. -/
theorem hasDerivAt_log_inv_sub_mul_add_of_stationary {V q : ℝ → ℝ} {q' lam : ℝ}
    (hq : HasDerivAt q q' lam) (hq0 : q lam ≠ 0)
    (hV : HasDerivAt V ((q lam)⁻¹ + lam) (q lam)) :
    HasDerivAt (fun l => log (q l)⁻¹ - q l * (q l)⁻¹ - l * q l + V (q l)) (-q lam) lam := by
  have := ((((hq.inv hq0).log (inv_ne_zero hq0)).sub (hq.mul (hq.inv hq0))).sub
    ((hasDerivAt_id' lam).mul hq)).add (hV.comp lam hq)
  refine this.congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp
  ring

end Real
