/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeFTC
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeInputs
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpDerivativeFixedSpinLaw
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpOverlapInequality
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceDerivativeTerm
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceSmallCount
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridge
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DerivUnderIntegralBound
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpOverlapPairTerm
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated

/-!
# Corollary 5.5.3 for the interpolating system: averaging over the external field

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Theorem 5.5.8). The
derivative of the quenched interpolating average `𝔼ₑ` is the average over `z'` of the `z`-averaged
derivative expression at the external spin law `extSpin[N, b(z')]`, which is bounded by
`exists_abs_interpZAverage_le`. Cauchy-Schwarz over `z'` and the Grönwall bound (5.19) bring the
averages to the end of the path.

## Main declarations

* `SpinGlasses.deriv_interpAvg_eq_integral_integral`: the derivative as a double integral.
* `SpinGlasses.exists_abs_deriv_interpAvg_le`: Corollary 5.5.3 (5.80) for the interpolating
  system, the input `h_deriv` of `InterpOverlapInequality`.
* `SpinGlasses.exists_integral_interpAvg_overlap_sq_le_of_three_le`: (5.83) for the
  interpolating system (Statement B), for `M ≥ 3` (the cavity argument removes three distinct
  constraints);
* `SpinGlasses.exists_integral_interpAvg_overlap_sq_le`: (5.83) for the interpolating system
  for every `M`, as in the book: the previous theorem for `M ≥ 3` and
  `exists_integral_interpAvg_overlap_sq_le_of_le_two` for `M ≤ 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation
  SpinGlasses.InterpBridgeNotation SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- **The time derivative of the quenched interpolating average is the average over `z'` of the
`z`-averaged derivative expression at the external spin law `extSpin[N, b(z')]`.**
Differentiation under the integral over `(z, z')` (the derivative is bounded uniformly by
`abs_deriv_integral_integral_pi_smartPathFieldEnergy_le`), the derivative at fixed `(z, z')` by
`hasDerivAt_integral_integral_pi_interpEffective`, and Fubini in `(z, z')`. -/
theorem deriv_interpAvg_eq_integral_integral {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q r : ℝ) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun t' => 𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t']) t =
      ∫ z' : Fin (N + 1) → ℝ, ∫ z : Fin M → ℝ,
        (1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ ω, replicaPairAverage
            ((smartBase[extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], M]).tilted
              (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
            (fun σ : R → SmartPathState N M => f (fun i => (σ i).1))
            (smartPathFieldKernel interpEffPartial[M, V, V', q, s, z] t ω k)
            ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v) -
          (v : ℝ) * ∫ ω, replicaPairAverage
            ((smartBase[extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], M]).tilted
              (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
            (fun σ : R → SmartPathState N M => f (fun i => (σ i).1)) lastSpinKernel
            ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v)) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  obtain ⟨Cf, hCf⟩ := Finite.exists_le fun x ↦ |f x|
  obtain ⟨Φ, hΦ, hA, hint, -, hdiff, hK⟩ := exists_extAvg_eq_integral hV hs q r v f hCf
  simp_rw [hA]
  rw [(hasDerivAt_integral_of_uniform_deriv_bound hint hdiff hK ht).deriv]
  have hGint : Integrable (fun p => deriv (Φ p) t)
      ((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) :=
    Integrable.of_bound (aestronglyMeasurable_of_hasDerivAt_param
      (ae_of_all _ fun p => (hdiff p t ht).hasDerivAt) fun s => (hint s).aestronglyMeasurable)
      _ (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hK p t ht)
  rw [integral_prod_symm _ hGint]
  refine integral_congr_ae (ae_of_all _ fun z' => integral_congr_ae (ae_of_all _ fun z => ?_))
  refine (congrArg (fun F => deriv F t) (funext (hΦ (z, z')))).trans ?_
  exact (hasDerivAt_integral_integral_pi_interpEffective ht hV hs q z
    (fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r) v
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) f).deriv

/-- **Fubini for the effective Gibbs average.** For a bounded spin observable `g`, the average over
the quenched environment `(ω, z)` of the effective Gibbs average is the iterated integral over `z`
and then `ω`. -/
theorem integral_interpEff_prod_eq_integral_integral {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {s : ℝ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] (q t : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (g : (R → PerceptronSpin N) → ℝ) :
    𝔼ρ⟨g (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => interpEff[M, V, q, s, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      ∫ z : Fin M → ℝ, ∫ ω, ∫ σ : R → SmartPathState N M, g (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
        ∂(smartPathDisorder Pold v) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |g x|
  have hint : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      ∫ σ : R → SmartPathState N M, g (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1)))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    refine integrable_integral_pi_tilted_of_norm_le
      (Ω := SmartPathDisorder N M × (Fin M → ℝ)) (α := SmartPathState N M) (ι := R)
      (μ := smartBase[ρ, M])
      (E := fun p => smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1)
      (measurable_smartPathFieldEnergy_interpEff_prod (N := N) (M := M) hV s q t)
      (G := fun p σ => g (fun r => (σ r).1)) ?_ (M := C) fun p σ => hC _
    exact ((measurable_of_finite g).comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).stronglyMeasurable
  exact integral_prod_symm _ hint

/-- The effective Gibbs average of a bounded nonnegative spin observable, averaged over `(ω, z)`,
is at most the bound of the observable. -/
theorem integral_interpEff_prod_le {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (q t : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (g : (R → PerceptronSpin N) → ℝ) {C : ℝ} (hg0 : ∀ σ, 0 ≤ g σ) (hgC : ∀ σ, g σ ≤ C) :
    𝔼ρ⟨g (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => interpEff[M, V, q, s, z], t, P] ≤ C := by
  have hinner : ∀ p : SmartPathDisorder N M × (Fin M → ℝ),
      ∫ σ : R → SmartPathState N M, g (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1)) ≤ C := fun p => by
    have := isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff hV hs q t p (ρ := ρ)
    have h := integral_mono_of_nonneg (μ := Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
        (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1))
      (f := fun σ : R → SmartPathState N M => g (fun r => (σ r).1)) (g := fun _ => C)
      (ae_of_all _ fun σ => hg0 _) (integrable_const C) (ae_of_all _ fun σ => hgC _)
    simpa using h
  have h := integral_mono_of_nonneg (μ := P)
    (f := fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      ∫ σ : R → SmartPathState N M, g (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1)))
    (g := fun _ => C) (ae_of_all _ fun p => integral_nonneg fun σ => hg0 _)
    (integrable_const C) (ae_of_all _ hinner)
  simpa using h

/-- The `z`-averaged effective Gibbs average of a spin observable is measurable in the external
field `z'` (the external spin law is `extSpin[N, b(z')]`). -/
theorem measurable_integral_integral_pi_interpEffective_fiber {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (s q r t : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (g : (R → PerceptronSpin N) → ℝ) :
    Measurable fun z' : Fin (N + 1) → ℝ => ∫ z : Fin M → ℝ, ∫ ω, ∫ x : R → SmartPathState N M,
      g (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
        ∂(smartPathDisorder Pold v) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  have hz : Measurable (Prod.fst : (Fin M → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ) := measurable_fst
  have hb : Measurable fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r :=
    measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _
  have h := measurable_integral_pi_extSpin (R := R) hz hb hV s q t g
  exact (h.stronglyMeasurable.integral_prod_right'.integral_prod_left').measurable

/-- The quenched interpolating average is the average over `z'` of the `z`-averaged effective Gibbs
average at the external spin law `extSpin[N, b(z')]` (Fubini in `(z, z')`). -/
theorem interpAvg_eq_integral_fiber {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (s q r t : ℝ) (v : ℝ≥0)
    (g : (R → PerceptronSpin N) → ℝ) :
    𝔼ₑ⟨g (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t] =
      ∫ z' : Fin (N + 1) → ℝ, ∫ z : Fin M → ℝ, ∫ ω, ∫ x : R → SmartPathState N M,
        g (fun i => (x i).1)
          ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
            fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], M]).tilted
            (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
          ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  have hz : Measurable (Prod.fst : (Fin M → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ) := measurable_fst
  have hb : Measurable fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r :=
    measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _
  exact integral_prod_symm _ (integrable_integral_integral_pi_interpEffective hz hb hV s q t v g)

/-- **Cauchy-Schwarz over the external field.** If a function `G` of the external field `z'` is
bounded pointwise by `A √(a z') √(b z') + B √(a z')`, where `a`, `b` are the quenched averages of
nonnegative spin observables `g₁`, `g₂` at the external spin law `extSpin[N, b(z')]`, then `|∫ G|`
has the same bound with the quenched interpolating averages `𝔼ₑ` of `g₁` and `g₂`. -/
theorem abs_integral_le_sqrt_interpAvg_of_forall_extSpin {R₁ R₂ : Type*} [Fintype R₁] [Fintype R₂]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q r t : ℝ) (v : ℝ≥0)
    {g₁ : (R₁ → PerceptronSpin N) → ℝ} {g₂ : (R₂ → PerceptronSpin N) → ℝ} (h₁ : ∀ σ, 0 ≤ g₁ σ)
    (h₂ : ∀ σ, 0 ≤ g₂ σ) {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') {G : (Fin (N + 1) → ℝ) → ℝ}
    (hG : ∀ z', |G z'| ≤
      A * √(𝔼ρ⟨g₁ (fun r => (σ r).1)⟩[p, σ; extSpin[N,
        fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R₁, fun z => interpEff[M, V, q, s, z], t,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
        √(𝔼ρ⟨g₂ (fun r => (σ r).1)⟩[p, σ; extSpin[N,
        fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R₂, fun z => interpEff[M, V, q, s, z], t,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
      A' * √(𝔼ρ⟨g₁ (fun r => (σ r).1)⟩[p, σ; extSpin[N,
        fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R₁, fun z => interpEff[M, V, q, s, z], t,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])) :
    |∫ z', G z' ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)| ≤
      A * √(𝔼ₑ⟨g₁ (fun i => (τ i).1)⟩[τ; N, M, R₁, V, q, r, s, v, t]) *
        √(𝔼ₑ⟨g₂ (fun i => (τ i).1)⟩[τ; N, M, R₂, V, q, r, s, v, t]) +
      A' * √(𝔼ₑ⟨g₁ (fun i => (τ i).1)⟩[τ; N, M, R₁, V, q, r, s, v, t]) := by
  obtain ⟨C₁, hC₁⟩ := Finite.exists_le fun x ↦ |g₁ x|
  obtain ⟨C₂, hC₂⟩ := Finite.exists_le fun x ↦ |g₂ x|
  have hle₁ (z' : Fin (N + 1) → ℝ) := integral_interpEff_prod_le hV hs
    (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r]) q t
    (P := (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) g₁ h₁
    fun σ => ((le_abs_self _).trans (hC₁ σ)).trans (le_max_left _ C₂)
  have hle₂ (z' : Fin (N + 1) → ℝ) := integral_interpEff_prod_le hV hs
    (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r]) q t
    (P := (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) g₂ h₂
    fun σ => ((le_abs_self _).trans (hC₂ σ)).trans (le_max_right C₁ _)
  simp only [integral_interpEff_prod_eq_integral_integral hV.measurable] at hG hle₁ hle₂
  rw [interpAvg_eq_integral_fiber hV.measurable s q r t v g₁,
    interpAvg_eq_integral_fiber hV.measurable s q r t v g₂]
  have hm₁ := measurable_integral_integral_pi_interpEffective_fiber hV.measurable s q r t v
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) g₁
  have hm₂ := measurable_integral_integral_pi_interpEffective_fiber hV.measurable s q r t v
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) g₂
  exact abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt
    (μ := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) hA hA'
    (.of_mem_Icc 0 _ hm₁.aemeasurable (ae_of_all _ fun z' => ⟨integral_nonneg fun _ =>
      integral_nonneg fun _ => integral_nonneg fun _ => h₁ _, hle₁ z'⟩))
    (.of_mem_Icc 0 _ hm₂.aemeasurable (ae_of_all _ fun z' => ⟨integral_nonneg fun _ =>
      integral_nonneg fun _ => integral_nonneg fun _ => h₂ _, hle₂ z'⟩))
    (ae_of_all _ fun z' =>
      integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => h₁ _)
    (ae_of_all _ fun z' =>
      integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => h₂ _)
    (ae_of_all _ hG)

/-- **Corollary 5.5.3 (5.80) for the interpolating system: the input `h_deriv`.** For a symmetric
two-body potential, three removed constraints `J = {k₀, k₁, k₂}`, `K = Jᶜ`, `α = |K|/(N+1)`,
`c₀ (M/(N+1)) D ≤ 1`, `D ≥ 1`, `s ∈ [0, 1]`, `r ∈ [0, 1]` and a solution `γ` of (5.46)
at `α` with `|r - α r*| ≤ ρ`, every spin observable `f` of two replicas satisfies, for
`t ∈ (0, 1)`,
`|d/dt ν_{t,s}(f)| ≤ L a² D ν_{1,s}(f²)^{1/2} ν_{1,s}((R₁₂ - q)²)^{1/2} +
(Kc/√(N+1) + L ρ) ν_{1,s}(f²)^{1/2}`, `a = M/(N+1)`; here `ν_{t,s}` is `𝔼ₑ` with the last-field
variance `s r`. The derivative is the average over `z'` (`deriv_interpAvg_eq_integral_integral`) of
the `z`-averaged derivative at the external spin law `extSpin[N, b(z')]`, bounded by
`exists_abs_interpZAverage_le`; Cauchy-Schwarz over `z'`
(`abs_integral_le_sqrt_interpAvg_of_forall_extSpin`), the Grönwall bound (5.19) from time `t` to
time `1` (`sqrt_extAvg_pairFieldEnergy_le_exp_eight_mul`, factor `e^8` for the square roots) and the
arithmetic `le_of_le_eight_mul_of_le_exp_eight_mul`. The constants do not depend on `s`. -/
theorem exists_abs_deriv_interpAvg_le : ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧
  ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
  PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
  ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
  J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ {α r ρ : ℝ},
  α = K.card / ((N : ℝ) + 1) → 0 ≤ r → r ≤ 1 → 0 ≤ ρ →
  c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → 1 ≤ D →
  ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
  q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
  (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
    (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
  |r - α * rStar[q, γ]| ≤ ρ → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
  |deriv (fun t' => 𝔼ₑ⟨f (fun l => (τ l).1)⟩[τ; N, M, Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), t']) t| ≤
    L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
      √(𝔼ₑ⟨f (fun l => (τ l).1) ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q,
        r, s, Real.toNNReal (s * r), 1]) *
      √(𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
        Real.toNNReal (s * r), 1]) +
    (Kc / √((N : ℝ) + 1) + L * ρ) *
      √(𝔼ₑ⟨f (fun l => (τ l).1) ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q,
        r, s, Real.toNNReal (s * r), 1]) := by
  obtain ⟨c1, L1, hc1, hL1, H⟩ := exists_abs_interpZAverage_le
  refine ⟨max c1 2, 8 * L1 * Real.exp 16, lt_of_lt_of_le two_pos (le_max_right _ _),
    mul_nonneg (mul_nonneg (by norm_num) hL1) (Real.exp_pos _).le, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  obtain ⟨Kc1, hKc1, Hn⟩ := H hu hsymm
  refine ⟨(8 * Kc1 + 32) * Real.exp 8, mul_nonneg (by positivity) (Real.exp_pos _).le, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 α r ρ' hα hr0 hr1 hρ' hc hD1 s hs t q ht hq γ hγ hr f
  have hD : 0 ≤ D := hP.D_nonneg
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have haM0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := mul_nonneg haM0 hD
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 / 2 := by
    nlinarith [le_max_right c1 (2 : ℝ)]
  have hM : (M : ℝ) / ((N : ℝ) + 1) ≤ 1 / 2 := (le_mul_of_one_le_right haM0 hD1).trans haD
  have h519 : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1 := by
    rw [show D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 =
      ((M : ℝ) / ((N : ℝ) + 1) * D) ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) by ring]
    exact (mul_le_of_le_one_left haM0 (pow_le_one₀ haD0 (by linarith))).trans (by linarith)
  have hsm : √((N : ℝ) + 1) ≤ (N : ℝ) + 1 :=
    Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  obtain ⟨φ, -, hcφ, hsφ⟩ := exists_cos_sin_eq_sqrt hs.1 hs.2
  have hv : ((Real.toNNReal (s * r) : ℝ≥0) : ℝ) = s * r :=
    Real.coe_toNNReal _ (mul_nonneg hs.1 hr0)
  have hv1 : ((Real.toNNReal (s * r) : ℝ≥0) : ℝ) ≤ 1 :=
    hv.trans_le ((mul_le_of_le_one_left hr0 hs.2).trans hr1)
  have hexp {g : (Fin 2 → PerceptronSpin N) → ℝ} (hg : ∀ σ, 0 ≤ g σ) :=
    sqrt_extAvg_pairFieldEnergy_le_exp_eight_mul hP h519 hs.2 q r hv1 g hg ⟨ht.1.le, ht.2.le⟩
  rw [deriv_interpAvg_eq_integral_integral hV hs.2 q r (Real.toNNReal (s * r)) f ht]
  refine le_of_le_eight_mul_of_le_exp_eight_mul (s := √((N : ℝ) + 1)) (m := (N : ℝ) + 1) hL1 hKc1
    haM0 hD hρ' (Real.sqrt_pos.2 (by positivity)) hsm (haD.trans (by norm_num))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hexp (g := fun σ => f σ ^ 2) fun _ => sq_nonneg _)
    (hexp (g := fun σ => Rov[N, σ, q] ^ 2) fun _ => sq_nonneg _) (Real.sqrt_nonneg _) ?_
  refine (abs_integral_le_sqrt_interpAvg_of_forall_extSpin (hV := hV) hs.2 q r t
    (Real.toNNReal (s * r)) (g₁ := fun σ : Fin 2 → PerceptronSpin N => f σ ^ 2)
    (g₂ := fun σ : Fin 2 → PerceptronSpin N => Rov[N, σ, q] ^ 2) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (A := 8 * (L1 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D))
    (A' := 8 * (Kc1 / √((N : ℝ) + 1) + L1 * ρ') +
      8 * 4 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1)) (by positivity)
    (by positivity) fun z' => (Hn hJ hK h01 h02 h12 (Real.toNNReal (s * r)) hα hρ'
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) haD0).trans hc) hD1
      (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r]) (φ := φ) hs hcφ hsφ hv
      ⟨ht.1.le, ht.2.le⟩ hq hγ hr f).trans_eq (by ring)).trans_eq (by ring)

/-- **(5.83) for the interpolating system (Statement B), three or more constraints.** For every
solution `(q, r, γ)` of (5.46), (5.81), (5.82) with `α = M/(N+1)`, `c₀ α D ≤ 1`, `D ≥ 1`,
`3 ≤ M` and every `s ∈ [0, 1]`, `ν_s((R₁₂ - q)²) ≤ Kc/(N+1)` for the Gibbs average `𝔼ᵢ` of the
interpolating Hamiltonian (5.87). It is
`exists_integral_interpAvg_overlap_sq_le_of_abs_deriv_le` with its input `h_deriv` supplied by
`exists_abs_deriv_interpAvg_le`. The cavity argument removes three distinct constraints;
`exists_integral_interpAvg_overlap_sq_le` removes the restriction `3 ≤ M`. -/
theorem exists_integral_interpAvg_overlap_sq_le_of_three_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 3 ≤ M → α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      𝔼ᵢ⟨((∑ i, ((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) -
          q) ^ 2⟩[N, M, ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] ≤
        Kc / ((N : ℝ) + 1) :=
  exists_integral_interpAvg_overlap_sq_le_of_abs_deriv_le exists_abs_deriv_interpAvg_le

/-- **(5.83) for the interpolating system (Statement B), every number `M` of constraints.** The book
has no restriction on `M`. For `M ≥ 3` this is
`exists_integral_interpAvg_overlap_sq_le_of_three_le`; for `M ≤ 2` it is
`exists_integral_interpAvg_overlap_sq_le_of_le_two`, whose constant depends only on `D` (the crude
derivative bound is already of order `1/(N+1)`). -/
theorem exists_integral_interpAvg_overlap_sq_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      𝔼ᵢ⟨((∑ i, ((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) -
          q) ^ 2⟩[N, M, ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] ≤
        Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_integral_interpAvg_overlap_sq_le_of_three_le
  refine ⟨c₀, hc₀, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm => ?_⟩
  obtain ⟨K₃, hK₃, H₃⟩ := H hu hsymm
  obtain ⟨K₂, hK₂, H₂⟩ := exists_integral_interpAvg_overlap_sq_le_of_le_two hu.toPairPotential
  refine ⟨max K₃ K₂, hK₃.trans (le_max_left _ _),
    fun {N M α q r} hαM hc hD1 γ hγ hr hq s hs => ?_⟩
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hM : 3 ≤ M
  · exact (H₃ hM hαM hc hD1 hγ hr hq hs).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hm.le)
  · exact (H₂ (by omega) hαM hγ hr hq hs).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hm.le)

end SpinGlasses
