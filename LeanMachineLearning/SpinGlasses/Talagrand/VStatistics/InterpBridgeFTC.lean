/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DerivUnderIntegralBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridge
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathCavityBound
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated

/-!
# Bridge for the interpolating system: the fundamental theorem of calculus (`h_ftc`)

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Theorem 5.5.8). The input
`h_ftc` of `exists_overlap_inequality_of_inputs` for the quenched interpolating average `𝔼ₑ`
(`SpinGlasses.InterpBridgeNotation`): a bound `|ν_{t,s}(f)'| ≤ C` on `(0, 1)` gives
`|ν_{1,s}(f) - ν_{0,s}(f)| ≤ C`. The derivative of the average over `(z, z')` is obtained by
differentiation under the integral with a bound on the derivative uniform in `(z, z')`.

That bound, `2 |R|² (M D²/(N+1) + v) Cf`, does not use the cavity. It makes the endpoint difference
`|ν_{1,s}(f) - ν_{0,s}(f)|` of order `1/(N+1)` when the number `M` of constraints is bounded.

## Main declarations

* `SpinGlasses.abs_deriv_integral_integral_pi_smartPathFieldEnergy_le`: uniform derivative bound
  along the smart path for a general spin law.
* `SpinGlasses.abs_extAvg_sub_le_of_abs_deriv_le`: the input `h_ftc`;
* `SpinGlasses.abs_deriv_extAvg_le`: the crude derivative bound for `𝔼ₑ`; it is the input `hC` of
  `abs_extAvg_sub_le_of_abs_deriv_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal SpinGlasses.InterpTimeNotation SpinGlasses.InterpBridgeNotation

namespace SpinGlasses

/-- **Uniform derivative bound along the smart path.** For a field energy with `|∂_kV| ≤ D` and
an observable `|f| ≤ Cf` of `n` replicas, the derivative of the quenched smart-path average at
`t ∈ (0, 1)` is bounded by `2 n² (M D²/(N+1) + v) Cf`, whatever the spin law `ρ`. It is
`abs_deriv_integral_integral_pi_smartPathFieldEnergy_le_mul_integral_abs` with `ν_t(|f|) ≤ Cf`. -/
theorem abs_deriv_integral_integral_pi_smartPathFieldEnergy_le {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hu : SmartPathFieldPotential V V' V'' B D D₂) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) {Cf : ℝ} (hCf : ∀ σ, |f σ| ≤ Cf) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |deriv (fun s => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V s ω))
        ∂smartPathDisorder Pold v) t| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * Cf := by
  refine (abs_deriv_integral_integral_pi_smartPathFieldEnergy_le_mul_integral_abs (ρ := ρ) hu v
    (Pold := Pold) f ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hG : ∀ ω, ∫ σ : R → SmartPathState N M, |f (fun r => (σ r).1)|
      ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)) ≤ Cf :=
    fun ω => by
      have := isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartBase[ρ, M])
        hu.measurable hu.le ω t
      have h := integral_mono_of_nonneg (μ := Measure.pi fun _ : R =>
        (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
        (f := fun σ : R → SmartPathState N M => |f (fun r => (σ r).1)|) (g := fun _ => Cf)
        (ae_of_all _ fun σ => abs_nonneg _) (integrable_const Cf)
        (ae_of_all _ fun σ => hCf _)
      simpa using h
  have h := integral_mono_of_nonneg (μ := smartPathDisorder Pold v)
    (f := fun ω => ∫ σ : R → SmartPathState N M, |f (fun r => (σ r).1)|
      ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)))
    (g := fun _ => Cf) (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
    (integrable_const Cf) (ae_of_all _ hG)
  simpa using h

/-- **The quenched interpolating average as an average over the external fields.** The average
`𝔼ₑ⟨f⟩` at time `t` is the integral over `p = (z, z')` of smart-path averages `Φ p t` at fixed `p`.
These are integrable in `p`, continuous in `t ∈ [0, 1]` and differentiable on `(0, 1)`, with a
derivative bounded by `2 |R|² (M D²/(N+1) + v) Cf` uniformly in `p`. This is what is needed to
differentiate under the integral over `p`. -/
theorem exists_extAvg_eq_integral {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q r : ℝ) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) {Cf : ℝ} (hCf : ∀ σ, |f σ| ≤ Cf) :
    ∃ Φ : ((Fin M → ℝ) × (Fin (N + 1) → ℝ)) → ℝ → ℝ,
      (∀ p t, Φ p t = ∫ ω, ∫ x : R → SmartPathState N M, f (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))
        ∂smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) ∧
      (∀ t, 𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t] =
        ∫ p, Φ p t ∂((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) ∧
      (∀ t, Integrable (fun p => Φ p t) ((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) ∧
      (∀ p, ContinuousOn (Φ p) (Icc (0 : ℝ) 1)) ∧
      (∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t) ∧
      ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤
        2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * Cf := by
  have hz : Measurable (Prod.fst : (Fin M → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ) := measurable_fst
  have hb : Measurable fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r :=
    measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _
  let Φ (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (t : ℝ) : ℝ :=
    ∫ ω, ∫ x : R → SmartPathState N M, f (fun i => (x i).1)
      ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
        fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
        (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))
      ∂smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v
  have hint : ∀ t, Integrable (fun p => Φ p t)
      ((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) := fun t => by
    exact integrable_integral_integral_pi_interpEffective hz hb hV.measurable s q t v f
  have hu := fun p : (Fin M → ℝ) × (Fin (N + 1) → ℝ) => hV.interpEffectiveExplicit hs q p.1
  have hcont : ∀ p, ContinuousOn (Φ p) (Icc (0 : ℝ) 1) := fun p =>
    continuousOn_integral_integral_pi_smartPathFieldEnergy
      (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r]) (R := R)
      (hu p).continuous (hu p).abs_le
      (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v f
  have hdiff : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t := fun p t ht =>
    (hasDerivAt_integral_integral_pi_interpEffective ht hV hs q p.1
      (fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r) v
      (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      f).differentiableAt
  have hK : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * Cf := fun p t ht =>
    abs_deriv_integral_integral_pi_smartPathFieldEnergy_le
      (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r]) (hu p) v f hCf ht
  exact ⟨Φ, fun _ _ => rfl, fun _ => rfl, hint, hcont, hdiff, hK⟩

/-- **The fundamental theorem of calculus for the interpolating system (`h_ftc`).** If the
derivative `t ↦ ν_{t,s}(f)'` of the quenched interpolating average is bounded by `C` on `(0, 1)`,
then `|ν_{1,s}(f) - ν_{0,s}(f)| ≤ C`. -/
theorem abs_extAvg_sub_le_of_abs_deriv_le {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q r : ℝ) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) {C : ℝ}
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1,
      |deriv (fun t' => 𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t']) t| ≤ C) :
    |𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, 1] -
      𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, 0]| ≤ C := by
  obtain ⟨Cf, hCf⟩ := Finite.exists_le fun x ↦ |f x|
  obtain ⟨Φ, -, hA, hint, hcont, hdiff, hK⟩ := exists_extAvg_eq_integral hV hs q r v f hCf
  rw [hA, hA]
  refine abs_integral_sub_le_of_abs_integral_deriv_le hint hcont hdiff hK fun t ht => ?_
  have h := hC t ht
  simp_rw [hA] at h
  rwa [(hasDerivAt_integral_of_uniform_deriv_bound hint hdiff hK ht).deriv] at h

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
