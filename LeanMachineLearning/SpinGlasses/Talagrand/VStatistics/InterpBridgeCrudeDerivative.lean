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
  have hz : Measurable (Prod.fst : (Fin M → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ) := measurable_fst
  have hb : Measurable fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r :=
    measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ((Fin M → ℝ) × (Fin (N + 1) → ℝ)) → ℝ → ℝ, ∀ p t, Φ p t =
      ∫ ω, ∫ x : R → SmartPathState N M, f (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))
        ∂smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v := ⟨_, fun _ _ => rfl⟩
  have hint : ∀ t, Integrable (fun p => Φ p t)
      ((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) := fun t => by
    simp only [hΦ]
    exact integrable_integral_integral_pi_interpEffective hz hb hV.measurable s q t v f
  have hu := fun p : (Fin M → ℝ) × (Fin (N + 1) → ℝ) => hV.interpEffectiveExplicit hs q p.1
  have hfun : ∀ p, Φ p = fun t' => ∫ ω, ∫ x : R → SmartPathState N M, f (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t' ω))
        ∂smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v := fun p => funext (hΦ p)
  have hdiff : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t := fun p t ht => by
    rw [hfun p]
    exact (hasDerivAt_integral_integral_pi_interpEffective ht hV hs q p.1
      (fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r) v
      (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      f).differentiableAt
  have hK : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * Cf := fun p t ht => by
    rw [hfun p]
    exact abs_deriv_integral_integral_pi_smartPathFieldEnergy_le
      (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r]) (hu p) v f hCf ht
  have hA : (fun t' => 𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t']) =
      fun t' => ∫ p, Φ p t' ∂((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) := by
    funext t'; simp only [hΦ]
  rw [hA, (hasDerivAt_integral_of_uniform_deriv_bound hint hdiff hK ht).deriv]
  exact abs_integral_le_of_forall_abs_le _ fun p => hK p t ht

end SpinGlasses
