/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeFTC

/-!
# Bridge for the interpolating system: the crude derivative bound

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Theorem 5.5.8). The
derivative of the quenched interpolating average `𝔼ₑ` (`SpinGlasses.InterpBridgeNotation`) along
the smart path is bounded, uniformly in the parameters `(z, z')` and without the cavity, by
`2 |R|² (M D²/(N+1) + v) Cf` (`abs_deriv_integral_integral_pi_smartPathFieldEnergy_le`).
This is the quantity that makes the endpoint difference `|ν_{1,s}(f) - ν_{0,s}(f)|` of order
`1/(N+1)` when the number `M` of constraints is bounded.

## Main declarations

* `SpinGlasses.abs_deriv_extAvg_le`: the crude derivative bound for `𝔼ₑ`; it is the input `hC` of
  `abs_extAvg_sub_le_of_abs_deriv_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal SpinGlasses.InterpTimeNotation SpinGlasses.InterpBridgeNotation

namespace SpinGlasses

/-- **Crude derivative bound for the quenched interpolating average.** If `|f| ≤ Cf` for an
observable of `R` replicas, then at every `t ∈ (0, 1)` the derivative of `t ↦ ν_{t,s}(f)` is at
most `2 |R|² (M D²/(N+1) + v) Cf` in absolute value, where `D` bounds the partials of the field
energy and `v` is the variance of the last field. It does not use the cavity (no fixed point of
(5.46)): it averages over `(z, z')` the uniform bound of
`abs_deriv_integral_integral_pi_smartPathFieldEnergy_le`, and is the bound of `hK` in
`abs_extAvg_sub_le_of_abs_deriv_le` for the derivative of the outer average. -/
theorem abs_deriv_extAvg_le {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q r : ℝ) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) {Cf : ℝ} (hCf : ∀ σ, |f σ| ≤ Cf) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |deriv (fun t' => 𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t']) t| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * Cf := by
  obtain ⟨Φ, -, hA, hint, -, hdiff, hK⟩ := exists_extAvg_eq_integral hV hs q r v f hCf
  simp_rw [hA]
  rw [(hasDerivAt_integral_of_uniform_deriv_bound hint hdiff hK ht).deriv]
  exact abs_integral_le_of_forall_abs_le _ fun p => hK p t ht

end SpinGlasses
