/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplicaVariational

/-!
# The mean-field functional of the V-statistics model and its stationarity

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Exercise 5.5.7 (a direct proof of (5.93)).  For a
bounded symmetric kernel `u`, a density `α` and a bounded measurable tilt `h`, the mean-field
functional is
`G_α(h) = α (E log E_ξ exp h(θ) - ⟪h⟫_h + ⟪U_α(h)⟫_h / 2)`,
where `⟪f⟫_h = E_z ⟨f(θ)⟩_{h,z}` is the two-stage tilted average and `U_α` is the operator of
Lemma 5.4.2 (`tiltedFieldOperator`).  Its value at the fixed point `γ = U_α(γ)` is the integral
`W(α) = ∫₀^α E log E_ξ exp γ_x(θ) dx` of (5.90) (`integral_integral_log_fixedPoint_eq`), and it
is quadratically stationary at `γ` (`abs_fieldFreeEnergyFunctional_sub_le`).  So derivatives of
`W` in any parameter only see the explicit dependence of `G`; the fixed point itself is never
differentiated.

The laws `μ` of `z` and `ν` of `ξ` are arbitrary probability measures and `θ : Z × Ξ → T` is any
measurable map into a measurable space; the book's case is `θ = √q z + √(1-q) ξ` with standard
Gaussians.  The symmetry `u(t, x) = u(x, t)` (5.2) is used exactly once, in
`integral_integral_tilted_tiltedFieldOperator_comm`.

## Main declarations

* `SpinGlasses.fieldFreeEnergyFunctional`: the functional `G_α`.
* `SpinGlasses.integral_integral_tilted_tiltedFieldOperator_comm`: `⟪U(b)⟫_a = ⟪U(a)⟫_b`, also for
  two different maps `θ₁`, `θ₂`.
* `SpinGlasses.hasDerivAt_fieldFreeEnergyFunctional_density`: at a fixed point `γ = U_α(γ)`, the
  derivative of `β ↦ G_β(γ)` at `β = α` is `E log E_ξ exp γ(θ)`.
* `SpinGlasses.fieldFreeEnergyFunctional_sub_eq`: the exact increment `G(h) - G(γ)` at a fixed
  point `γ`.
* `SpinGlasses.abs_fieldFreeEnergyFunctional_sub_le`: quadratic stationarity,
  `|G(h) - G(γ)| ≤ α δ (e^{2δ} - 1) + (α/2) α D (e^{2δ} - 1)²` when `|h - γ| ≤ δ`.
* `SpinGlasses.abs_fieldFreeEnergyFunctional_sub_le_of_abs_sub_le`: the same at an approximate fixed
  point, `|G(h) - G(γ)| ≤ 8 (α + α² D) e² ε²` when `|U(h) - h| ≤ ε`.
* `SpinGlasses.abs_tiltedFieldOperator_sub_le_integral_dist`,
  `SpinGlasses.dist_tiltedFieldOperator_sub_le_integral_dist`: size and Lipschitz constant of the
  increment of the operator between two nearby maps `θ`, `θ₀`.
* `SpinGlasses.abs_fieldFreeEnergyFunctional_sub_sub_le`: second-order comparison of `G`
  for two maps.
* `SpinGlasses.integral_integral_log_fixedPoint_eq`: `∫₀^A E log E_ξ exp γ_x(θ) dx = G_A(γ_A)`
  for any family of fixed points on the contraction range.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SpinGlasses

variable {T Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]

/-- **The mean-field functional** `G_α(h) = α (E log E_ξ exp h(θ) - ⟪h⟫_h + ⟪U_α(h)⟫_h / 2)` of
Exercise 5.5.7, where `⟪f⟫_h = ∫ z, ⟨f(θ(z, ·))⟩_{h,z} dμ` and `⟨·⟩_{h,z}` is the average for `ν`
tilted by `h(θ(z, ·))`. -/
noncomputable def fieldFreeEnergyFunctional (μ : Measure Z) (ν : Measure Ξ) (θ : Z × Ξ → T)
    (α : ℝ) (u : T → T → ℝ) (h : T → ℝ) : ℝ :=
  α * ((∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
    (∫ z, ∫ ξ, h (θ (z, ξ)) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) +
    (∫ z, ∫ ξ, tiltedFieldOperator μ ν θ α u h (θ (z, ξ)) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ)
      / 2)

/-- Unfolding lemma for `fieldFreeEnergyFunctional` (by `rfl`). -/
theorem fieldFreeEnergyFunctional_def (μ : Measure Z) (ν : Measure Ξ) (θ : Z × Ξ → T) (α : ℝ)
    (u : T → T → ℝ) (h : T → ℝ) :
    fieldFreeEnergyFunctional μ ν θ α u h =
      α * ((∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
        (∫ z, ∫ ξ, h (θ (z, ξ)) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) +
        (∫ z, ∫ ξ, tiltedFieldOperator μ ν θ α u h (θ (z, ξ))
          ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) / 2) := rfl

/-- **The functional is a quadratic polynomial in the density** at a fixed tilt:
`G_β(h) = β (E log Z_h - ⟪h⟫_h) + (β² / 2) ⟪U_1(h)⟫_h`, since `U_β = β U_1`. -/
theorem fieldFreeEnergyFunctional_eq_mul_add (μ : Measure Z) (ν : Measure Ξ) (θ : Z × Ξ → T)
    (β : ℝ) (u : T → T → ℝ) (h : T → ℝ) :
    fieldFreeEnergyFunctional μ ν θ β u h =
      β * ((∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
        ∫ z, ∫ ξ, h (θ (z, ξ)) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) +
      β ^ 2 / 2 * ∫ z, ∫ ξ, tiltedFieldOperator μ ν θ 1 u h (θ (z, ξ))
        ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ := by
  have hU (x : T) : tiltedFieldOperator μ ν θ β u h x = β * tiltedFieldOperator μ ν θ 1 u h x := by
    simp only [tiltedFieldOperator_def, one_mul]
  simp only [fieldFreeEnergyFunctional_def, hU, integral_const_mul]
  ring

/-- **The density derivative of the functional at a fixed point.** If `γ = U_α(γ)`, then
`β ↦ G_β(γ)`, at the fixed tilt `γ`, has the derivative `E log E_ξ exp γ(θ)` at `β = α`, because
`α U_1(γ) = γ`. -/
theorem hasDerivAt_fieldFreeEnergyFunctional_density {μ : Measure Z} {ν : Measure Ξ}
    {θ : Z × Ξ → T} {α : ℝ} {u : T → T → ℝ} {γ : T → ℝ}
    (hfix : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t) :
    HasDerivAt (fun β => fieldFreeEnergyFunctional μ ν θ β u γ)
      (∫ z, Real.log (∫ ξ, Real.exp (γ (θ (z, ξ))) ∂ν) ∂μ) α := by
  have hfix1 (t : T) : α * tiltedFieldOperator μ ν θ 1 u γ t = γ t := by
    conv_rhs => rw [hfix t]
    simp only [tiltedFieldOperator_def, one_mul]
  simp only [fieldFreeEnergyFunctional_eq_mul_add μ ν θ _ u γ]
  refine (((hasDerivAt_id α).mul_const _).add
    (((hasDerivAt_pow 2 α).div_const 2).mul_const _)).congr_deriv ?_
  rw [show ((2 : ℕ) : ℝ) * α ^ (2 - 1) / 2 = α by norm_num, ← integral_const_mul]
  simp only [← integral_const_mul, hfix1]
  ring

variable [MeasurableSpace T] {μ : Measure Z} {ν : Measure Ξ} {α D : ℝ} {u : T → T → ℝ}

/-- The operator `U(ψ)` of Lemma 5.4.2 is measurable for a jointly measurable kernel `u` and a
measurable tilt `ψ` (no topology on `T` is needed). -/
theorem measurable_tiltedFieldOperator [SFinite μ] {θ : Z × Ξ → T} (hθ : Measurable θ)
    (hum : Measurable (Function.uncurry u)) {ψ : T → ℝ} (hψ : Measurable ψ) :
    Measurable (tiltedFieldOperator μ ν θ α u ψ) := by
  have hθ' : Measurable fun q : (T × Z) × Ξ => θ (q.1.2, q.2) :=
    hθ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable fun q : T × Z =>
      ∫ ξ, u (θ (q.2, ξ)) q.1 ∂(ν.tilted fun ξ => ψ (θ (q.2, ξ))) :=
    measurable_integral_tilted_dep (e := fun (q : T × Z) ξ => ψ (θ (q.2, ξ)))
      (Y := fun (q : T × Z) ξ => u (θ (q.2, ξ)) q.1) (hψ.comp hθ')
      (hum.comp (hθ'.prodMk (measurable_fst.comp measurable_fst)))
  exact measurable_const.mul (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- **Symmetry (F1) of Exercise 5.5.7**: `⟪U_{θ₂}(b)⟫_{a,θ₁} = ⟪U_{θ₁}(a)⟫_{b,θ₂}` for bounded
measurable tilts `a`, `b` and a bounded, jointly measurable, symmetric kernel `u` (5.2).  Both
sides are the integral of `u(θ₁(z, ξ), θ₂(z', ξ'))` for two independent two-stage tilted laws;
Fubini exchanges them. -/
theorem integral_integral_tilted_tiltedFieldOperator_comm [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ₁ θ₂ : Z × Ξ → T} (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    (hu : ∀ t x, |u t x| ≤ D) (hum : Measurable (Function.uncurry u))
    (hsymm : ∀ t x, u t x = u x t) {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) {B : ℝ}
    (haB : ∀ t, |a t| ≤ B) (hbB : ∀ t, |b t| ≤ B) (α : ℝ) :
    ∫ z, ∫ ξ, tiltedFieldOperator μ ν θ₂ α u b (θ₁ (z, ξ)) ∂(ν.tilted fun ξ => a (θ₁ (z, ξ))) ∂μ =
      ∫ z, ∫ ξ, tiltedFieldOperator μ ν θ₁ α u a (θ₂ (z, ξ))
        ∂(ν.tilted fun ξ => b (θ₂ (z, ξ))) ∂μ := by
  simp only [tiltedFieldOperator_def, integral_const_mul]
  congr 1
  refine (integral_integral_tilted_integral_integral_tilted_comm (P := μ) (μ := ν) (P' := μ)
    (μ' := ν) (E := fun z ξ => a (θ₁ (z, ξ))) (E' := fun z ξ => b (θ₂ (z, ξ))) (ha.comp hθ₁)
    (hb.comp hθ₂) (fun _ _ => haB _) (fun _ _ => hbB _) (K := fun p p' => u (θ₂ p') (θ₁ p))
    (hum.comp ((hθ₂.comp measurable_snd).prodMk (hθ₁.comp measurable_fst)))
    (fun _ _ => hu _ _)).trans ?_
  simp only [hsymm (θ₂ _)]

/-- **The increment of the mean-field functional at a fixed point.** Let `γ = U_α(γ)` be a bounded
measurable fixed point and `h` a bounded measurable tilt. Then
`G_α(h) - G_α(γ) = α (E log(Z_h/Z_γ) - ⟪h - γ⟫_h) + (α/2) (⟪U(h) - γ⟫_h - ⟪U(h) - γ⟫_γ)`,
by the symmetry `⟪γ⟫_h = ⟪U(γ)⟫_h = ⟪U(h)⟫_γ`. -/
theorem fieldFreeEnergyFunctional_sub_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : Measurable (Function.uncurry u)) (hsymm : ∀ t x, u t x = u x t) (hα : 0 ≤ α)
    {γ h : T → ℝ} (hγ : Measurable γ) (hh : Measurable h) {B : ℝ} (hγB : ∀ t, |γ t| ≤ B)
    (hhB : ∀ t, |h t| ≤ B) (hfix : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t) :
    fieldFreeEnergyFunctional μ ν θ α u h - fieldFreeEnergyFunctional μ ν θ α u γ =
      α * ((∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
          (∫ z, Real.log (∫ ξ, Real.exp (γ (θ (z, ξ))) ∂ν) ∂μ) -
          ∫ z, ∫ ξ, (h (θ (z, ξ)) - γ (θ (z, ξ))) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) +
        α / 2 * ((∫ z, ∫ ξ, (tiltedFieldOperator μ ν θ α u h (θ (z, ξ)) - γ (θ (z, ξ)))
            ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) -
          ∫ z, ∫ ξ, (tiltedFieldOperator μ ν θ α u h (θ (z, ξ)) - γ (θ (z, ξ)))
            ∂(ν.tilted fun ξ => γ (θ (z, ξ))) ∂μ) := by
  have hγU : tiltedFieldOperator μ ν θ α u γ = γ := funext fun t => (hfix t).symm
  have hU : Measurable (tiltedFieldOperator μ ν θ α u h) := measurable_tiltedFieldOperator hθ hum hh
  have hUB (t : T) : |tiltedFieldOperator μ ν θ α u h t| ≤ α * D :=
    abs_tiltedFieldOperator_le hα hu h t
  have hsym := integral_integral_tilted_tiltedFieldOperator_comm (μ := μ) (ν := ν) hθ hθ hu hum
    hsymm hh hγ hhB hγB α
  rw [hγU] at hsym
  have hsub {ψ f₁ f₂ : T → ℝ} (hψ : Measurable ψ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
      {M₁ M₂ : ℝ} (hM₁ : ∀ t, |f₁ t| ≤ M₁) (hM₂ : ∀ t, |f₂ t| ≤ M₂) :
      ∫ z, ∫ ξ, (f₁ (θ (z, ξ)) - f₂ (θ (z, ξ))) ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ =
        (∫ z, ∫ ξ, f₁ (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ) -
          ∫ z, ∫ ξ, f₂ (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ :=
    integral_integral_tilted_sub (E := fun z ξ => ψ (θ (z, ξ))) (hψ.comp hθ) (hf₁.comp hθ)
      (hf₂.comp hθ) (fun _ _ => hM₁ _) (fun _ _ => hM₂ _)
  rw [hsub hh hh hγ hhB hγB, hsub hh hU hγ hUB hγB, hsub hγ hU hγ hUB hγB]
  simp only [fieldFreeEnergyFunctional_def, hγU, hsym]
  ring

/-- **Quadratic stationarity of the mean-field functional (Lemma S of Exercise 5.5.7).**  Let
`γ = U_α(γ)` be a measurable fixed point and `h` a measurable tilt with `|h - γ| ≤ δ`.  Then
`|G_α(h) - G_α(γ)| ≤ α δ (e^{2δ} - 1) + (α/2) α D (e^{2δ} - 1)²`.  The kernel `u` is bounded,
jointly measurable and symmetric; `μ`, `ν` and `θ` are arbitrary.  Proof: the identity
`G(h) - G(γ) = α (E log(Z_h/Z_γ) - ⟪h - γ⟫_h) + (α/2)(⟪g⟫_h - ⟪g⟫_γ)`, `g = U(h) - U(γ)`
(symmetry and the fixed-point equation), the Gibbs variational sandwich for the first term and
the perturbation bound of a tilt for both. -/
theorem abs_fieldFreeEnergyFunctional_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : Measurable (Function.uncurry u)) (hsymm : ∀ t x, u t x = u x t) (hα : 0 ≤ α)
    {γ h : T → ℝ} (hγ : Measurable γ) (hh : Measurable h)
    (hfix : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t) {δ : ℝ}
    (hδ : ∀ t, |h t - γ t| ≤ δ) :
    |fieldFreeEnergyFunctional μ ν θ α u h - fieldFreeEnergyFunctional μ ν θ α u γ| ≤
      α * (δ * (Real.exp (2 * δ) - 1)) +
        α / 2 * (α * (D * (Real.exp (2 * δ) - 1)) * (Real.exp (2 * δ) - 1)) := by
  have hum' (x : T) : Measurable (u · x) := hum.comp (measurable_id.prodMk measurable_const)
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (θ (z₀, ξ₀)))
  have hγD (t : T) : |γ t| ≤ α * D := by
    rw [hfix t]
    exact abs_tiltedFieldOperator_le hα hu γ t
  have hγB (t : T) : |γ t| ≤ α * D + δ := (hγD t).trans (le_add_of_nonneg_right hδ0)
  have hhB (t : T) : |h t| ≤ α * D + δ := by
    linarith [abs_sub_abs_le_abs_sub (h t) (γ t), hδ t, hγD t]
  have hg (t : T) : |tiltedFieldOperator μ ν θ α u h t - γ t| ≤
      α * (D * (Real.exp (2 * δ) - 1)) := by
    rw [hfix t]
    exact abs_tiltedFieldOperator_sub_le (μ := μ) (ν := ν) hθ hu hum' hα hh hγ
      (fun t => le_of_abs_le (hγB t)) hδ t
  -- the Gibbs variational bounds and the perturbation of the tilt
  have hsand := integral_integral_tilted_sub_le_and_le (P := μ) (μ := ν)
    (E₁ := fun z ξ => h (θ (z, ξ))) (E₂ := fun z ξ => γ (θ (z, ξ))) (hh.comp hθ) (hγ.comp hθ)
    (fun _ _ => hhB _) (fun _ _ => hγB _)
  have hpert {f : T → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
      |(∫ z, ∫ ξ, f (θ (z, ξ)) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) -
        ∫ z, ∫ ξ, f (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ))) ∂μ| ≤
        M * (Real.exp (2 * δ) - 1) :=
    abs_integral_integral_tilted_sub_le (hh.comp hθ) (hγ.comp hθ) (hf.comp hθ)
      (fun _ _ => le_of_abs_le (hγB _)) (fun _ _ => hδ _) (fun _ _ => hM _)
  have hpk := hpert (f := fun t => h t - γ t) (hh.sub hγ) hδ
  have hpg := hpert (f := fun t => tiltedFieldOperator μ ν θ α u h t - γ t)
    ((measurable_tiltedFieldOperator hθ hum hh).sub hγ) hg
  rw [fieldFreeEnergyFunctional_sub_eq hθ hu hum hsymm hα hγ hh hγB hhB hfix]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hα]
    refine mul_le_mul_of_nonneg_left ?_ hα
    have hpos : 0 ≤ δ * (Real.exp (2 * δ) - 1) :=
      mul_nonneg hδ0 (sub_nonneg.2 (Real.one_le_exp (by positivity)))
    rw [abs_le] at hpk ⊢
    constructor <;> linarith [hsand.1, hsand.2, hpk.1, hpk.2]
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hpg (by positivity)

/-- **Quadratic stationarity, quadratic form.**  Under the hypotheses of
`abs_fieldFreeEnergyFunctional_sub_le`, `|G_α(h) - G_α(γ)| ≤ 2 (α + α² D) e^{4δ} δ²`
(from `e^{2δ} - 1 ≤ 2 δ e^{2δ}`). -/
theorem abs_fieldFreeEnergyFunctional_sub_le_mul_sq [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ : Z × Ξ → T} (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : Measurable (Function.uncurry u)) (hsymm : ∀ t x, u t x = u x t) (hα : 0 ≤ α)
    {γ h : T → ℝ} (hγ : Measurable γ) (hh : Measurable h)
    (hfix : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t) {δ : ℝ}
    (hδ : ∀ t, |h t - γ t| ≤ δ) :
    |fieldFreeEnergyFunctional μ ν θ α u h - fieldFreeEnergyFunctional μ ν θ α u γ| ≤
      2 * (α + α ^ 2 * D) * Real.exp (4 * δ) * δ ^ 2 := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (θ (z₀, ξ₀)))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hu (θ (z₀, ξ₀)) (θ (z₀, ξ₀)))
  have he0 : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  -- `e^{2δ} - 1 ≤ 2δ e^{2δ}`, from `1 - 2δ ≤ e^{-2δ}`
  have he : Real.exp (2 * δ) - 1 ≤ 2 * δ * Real.exp (2 * δ) := by
    have h1 := Real.add_one_le_exp (-(2 * δ))
    have h2 : Real.exp (-(2 * δ)) * Real.exp (2 * δ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (2 * δ)]
  have h24 : Real.exp (2 * δ) ≤ Real.exp (4 * δ) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (2 * δ) ^ 2 = Real.exp (4 * δ) := by rw [← Real.exp_natCast_mul]; ring_nf
  refine (abs_fieldFreeEnergyFunctional_sub_le hθ hu hum hsymm hα hγ hh hfix hδ).trans ?_
  calc α * (δ * (Real.exp (2 * δ) - 1)) +
        α / 2 * (α * (D * (Real.exp (2 * δ) - 1)) * (Real.exp (2 * δ) - 1))
      ≤ α * (δ * (2 * δ * Real.exp (2 * δ))) +
          α / 2 * (α * (D * (2 * δ * Real.exp (2 * δ))) * (2 * δ * Real.exp (2 * δ))) := by
        gcongr
    _ = 2 * α * Real.exp (2 * δ) * δ ^ 2 + 2 * (α ^ 2 * D) * Real.exp (2 * δ) ^ 2 * δ ^ 2 := by
        ring
    _ ≤ 2 * α * Real.exp (4 * δ) * δ ^ 2 + 2 * (α ^ 2 * D) * Real.exp (4 * δ) * δ ^ 2 := by
        rw [h4]; gcongr
    _ = 2 * (α + α ^ 2 * D) * Real.exp (4 * δ) * δ ^ 2 := by ring

/-- **The integral (5.90) is the value of the functional at the fixed point** (Theorem A of
Exercise 5.5.7).  Let `γ_β` be a measurable fixed point of `U_β` for every `β ∈ [0, A]`, where
`4 e⁴ A D ≤ 1`.  Then `∫₀^A E log E_ξ exp γ_β(θ) dβ = G_A(γ_A)`.  Proof: `β ↦ G_β(γ_β)` has
derivative `E log E_ξ exp γ_β(θ)` (the functional is quadratic in `β` at a fixed tilt, and by
quadratic stationarity the motion of `γ_β`, Lipschitz by (5.47), does not contribute), and it
vanishes at `β = 0`. -/
theorem integral_integral_log_fixedPoint_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : Measurable (Function.uncurry u)) (hsymm : ∀ t x, u t x = u x t) {A : ℝ}
    (hA : 0 ≤ A) (hAD : 4 * Real.exp 4 * A * D ≤ 1) {γ : ℝ → T → ℝ}
    (hγm : ∀ β ∈ Icc 0 A, Measurable (γ β))
    (hγfix : ∀ β ∈ Icc 0 A, ∀ t, γ β t = tiltedFieldOperator μ ν θ β u (γ β) t) :
    ∫ β in (0 : ℝ)..A, (∫ z, Real.log (∫ ξ, Real.exp (γ β (θ (z, ξ))) ∂ν) ∂μ) =
      fieldFreeEnergyFunctional μ ν θ A u (γ A) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu (θ (z₀, ξ₀)) (θ (z₀, ξ₀)))
  have hum' (x : T) : Measurable (u · x) := hum.comp (measurable_id.prodMk measurable_const)
  have hAD4 : A * D ≤ 1 / 4 := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 4 by norm_num)
    nlinarith [mul_nonneg hA hD]
  have hβD {β : ℝ} (hβ : β ∈ Icc 0 A) : 4 * Real.exp 4 * β * D ≤ 1 :=
    (show 4 * Real.exp 4 * β * D ≤ 4 * Real.exp 4 * A * D by gcongr; exact hβ.2).trans hAD
  have hγ1 {β : ℝ} (hβ : β ∈ Icc 0 A) (t : T) : |γ β t| ≤ 1 := by
    rw [hγfix β hβ t]
    refine (abs_tiltedFieldOperator_le hβ.1 hu _ t).trans ?_
    nlinarith [hβ.2, mul_le_mul_of_nonneg_right hβ.2 hD]
  -- the Lipschitz dependence (5.47) of the fixed point on the density
  have hlip {α β : ℝ} (hα : α ∈ Icc 0 A) (hβ : β ∈ Icc 0 A) (t : T) :
      |γ α t - γ β t| ≤ 2 * (|β - α| * D) :=
    abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density hθ hu hum' hα.1 (hβD hα)
      (hγm α hα) (hγm β hβ) (hγ1 hα) (hγ1 hβ) (hγfix α hα) (hγfix β hβ) t
  set F : ℝ → ℝ := fun β => ∫ z, Real.log (∫ ξ, Real.exp (γ β (θ (z, ξ))) ∂ν) ∂μ with hF
  set Φ : ℝ → ℝ := fun β => fieldFreeEnergyFunctional μ ν θ β u (γ β) with hΦ
  have hderiv (α : ℝ) (hα : α ∈ Icc 0 A) : HasDerivWithinAt Φ (F α) (Icc 0 A) α := by
    have hg := (hasDerivAt_fieldFreeEnergyFunctional_density (hγfix α hα)).hasDerivWithinAt
      (s := Icc 0 A)
    refine hg.congr_of_norm_sub_le_mul_sq hα
      (C := 2 * (A + A ^ 2 * D) * Real.exp 2 * (2 * D) ^ 2)
      (eventually_nhdsWithin_of_forall fun β hβ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
    have hβα : |β - α| ≤ A :=
      abs_sub_le_iff.2 ⟨by linarith [hβ.2, hα.1], by linarith [hα.2, hβ.1]⟩
    have hδ2 : 4 * (2 * (|β - α| * D)) ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right hβα hD]
    refine (abs_fieldFreeEnergyFunctional_sub_le_mul_sq hθ hu hum hsymm hβ.1 (hγm β hβ)
      (hγm α hα) (hγfix β hβ) (hlip hα hβ)).trans ?_
    calc 2 * (β + β ^ 2 * D) * Real.exp (4 * (2 * (|β - α| * D))) * (2 * (|β - α| * D)) ^ 2
        = 2 * (β + β ^ 2 * D) * Real.exp (4 * (2 * (|β - α| * D))) * (2 * D) ^ 2 *
            |β - α| ^ 2 := by ring
      _ ≤ 2 * (A + A ^ 2 * D) * Real.exp 2 * (2 * D) ^ 2 * |β - α| ^ 2 := by
        gcongr
        all_goals linarith [hβ.1, hβ.2]
  have hFc : ContinuousOn F (Icc 0 A) := by
    refine (LipschitzOnWith.of_dist_le' (K := 2 * D) fun α hα β hβ => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    exact (abs_integral_log_integral_exp_sub_le ((hγm α hα).comp hθ) ((hγm β hβ).comp hθ)
      (fun _ _ => hγ1 hα _) (fun _ _ => hγ1 hβ _) fun _ _ => hlip hα hβ _).trans_eq
        (by rw [abs_sub_comm β α]; ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hA
    (fun α hα => (hderiv α hα).continuousWithinAt)
    (fun α hα => (hderiv α (Ioo_subset_Icc_self hα)).hasDerivAt (Icc_mem_nhds hα.1 hα.2))
    (hFc.intervalIntegrable_of_Icc hA)
  rw [hFTC, hΦ]
  simp [fieldFreeEnergyFunctional_def]

/-- **The `θ`-increment of the functional at a fixed tilt** (Step 4 of the proof of (5.93) in
Exercise 5.5.7).  Let `h = U_{θ₀}(h)` be a measurable fixed point for the map `θ₀`, and `θ` a
second map.  With `A_θ = E log E_ξ exp h(θ)` and `g = U_θ(h) - U_{θ₀}(h)`,
`(G_θ(h) - α A_θ) - (G_{θ₀}(h) - α A_{θ₀}) = (α/2) (⟪g⟫_{h,θ} - ⟪g⟫_{h,θ₀})`.
The first variation of the interaction term cancels by the symmetry (F1). -/
theorem fieldFreeEnergyFunctional_sub_sub_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ θ₀ : Z × Ξ → T} (hθ : Measurable θ) (hθ₀ : Measurable θ₀) (hu : ∀ t x, |u t x| ≤ D)
    (hum : Measurable (Function.uncurry u)) (hsymm : ∀ t x, u t x = u x t) (hα : 0 ≤ α)
    {h : T → ℝ} (hh : Measurable h) (hfix : ∀ t, h t = tiltedFieldOperator μ ν θ₀ α u h t) :
    (fieldFreeEnergyFunctional μ ν θ α u h -
        α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
      (fieldFreeEnergyFunctional μ ν θ₀ α u h -
        α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ₀ (z, ξ))) ∂ν) ∂μ) =
      α / 2 * ((∫ z, ∫ ξ, (tiltedFieldOperator μ ν θ α u h (θ (z, ξ)) -
          tiltedFieldOperator μ ν θ₀ α u h (θ (z, ξ))) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) -
        ∫ z, ∫ ξ, (tiltedFieldOperator μ ν θ α u h (θ₀ (z, ξ)) -
          tiltedFieldOperator μ ν θ₀ α u h (θ₀ (z, ξ))) ∂(ν.tilted fun ξ => h (θ₀ (z, ξ))) ∂μ) := by
  obtain ⟨Av, hAv⟩ : ∃ Av : (Z × Ξ → T) → (T → ℝ) → ℝ, ∀ θ' f,
      Av θ' f = ∫ z, ∫ ξ, f (θ' (z, ξ)) ∂(ν.tilted fun ξ => h (θ' (z, ξ))) ∂μ :=
    ⟨_, fun _ _ => rfl⟩
  have hU0 : tiltedFieldOperator μ ν θ₀ α u h = h := funext fun t => (hfix t).symm
  have hB (t : T) : |h t| ≤ α * D := hU0 ▸ abs_tiltedFieldOperator_le hα hu h t
  have hUB (t : T) : |tiltedFieldOperator μ ν θ α u h t| ≤ α * D :=
    abs_tiltedFieldOperator_le hα hu h t
  have hUm : Measurable (tiltedFieldOperator μ ν θ α u h) :=
    measurable_tiltedFieldOperator hθ hum hh
  have hsym : Av θ h = Av θ₀ (tiltedFieldOperator μ ν θ α u h) := by
    have hc := integral_integral_tilted_tiltedFieldOperator_comm (μ := μ) (ν := ν) hθ hθ₀ hu hum
      hsymm hh hh hB hB α
    rw [hU0] at hc
    rw [hAv, hAv]
    exact hc
  have hsub (θ' : Z × Ξ → T) (hθ' : Measurable θ') :
      Av θ' (fun t => tiltedFieldOperator μ ν θ α u h t - h t) =
        Av θ' (tiltedFieldOperator μ ν θ α u h) - Av θ' h := by
    rw [hAv, hAv, hAv]
    exact integral_integral_tilted_sub (hh.comp hθ') (hUm.comp hθ') (hh.comp hθ')
      (fun _ _ => hUB _) (fun _ _ => hB _)
  have hG (θ' : Z × Ξ → T) : fieldFreeEnergyFunctional μ ν θ' α u h -
      α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ' (z, ξ))) ∂ν) ∂μ =
        α * (-Av θ' h + Av θ' (tiltedFieldOperator μ ν θ' α u h) / 2) := by
    rw [fieldFreeEnergyFunctional_def, hAv, hAv]
    ring
  have h₁ := (hAv θ _).symm.trans (hsub θ hθ)
  have h₀ := (hAv θ₀ _).symm.trans (hsub θ₀ hθ₀)
  simp only [hG, hU0, h₁, h₀, hsym]
  ring

/-- **The functional at an approximate fixed point.** Let `γ' = U(γ')` be a fixed point in the
contraction range `4 e⁴ α D ≤ 1` and `h` a measurable tilt with `|h| ≤ α D` and `|U(h) - h| ≤ ε`.
Then `|G(h) - G(γ')| ≤ 8 (α + α² D) e² ε²`: by (5.47) `|h - γ'| ≤ 2 ε`, and the functional is
stationary at `γ'` (Steps 2 and 3 of the proof of (5.93) in Exercise 5.5.7). -/
theorem abs_fieldFreeEnergyFunctional_sub_le_of_abs_sub_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ : Z × Ξ → T} (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : Measurable (Function.uncurry u)) (hsymm : ∀ t x, u t x = u x t) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {h γ' : T → ℝ} (hh : Measurable h) (hγ' : Measurable γ')
    (hhB : ∀ t, |h t| ≤ α * D) (hfix : ∀ t, γ' t = tiltedFieldOperator μ ν θ α u γ' t) {ε : ℝ}
    (hε : ∀ t, |tiltedFieldOperator μ ν θ α u h t - h t| ≤ ε) :
    |fieldFreeEnergyFunctional μ ν θ α u h - fieldFreeEnergyFunctional μ ν θ α u γ'| ≤
      8 * (α + α ^ 2 * D) * Real.exp 2 * ε ^ 2 := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu (θ (z₀, ξ₀)) (θ (z₀, ξ₀)))
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε (θ (z₀, ξ₀)))
  have hαD4 : α * D ≤ 1 / 4 := by
    nlinarith [mul_nonneg hα hD, Real.one_le_exp (show (0 : ℝ) ≤ 4 by norm_num)]
  have hγ'B (t : T) : |γ' t| ≤ α * D := by
    rw [hfix t]
    exact abs_tiltedFieldOperator_le hα hu γ' t
  have hγh (t : T) : |h t - γ' t| ≤ min (2 * ε) (2 * (α * D)) := by
    refine le_min ?_ ((abs_sub _ _).trans (by linarith [hhB t, hγ'B t]))
    rw [abs_sub_comm]
    exact abs_sub_le_two_mul_of_tiltedFieldOperator hθ hu
      (fun x => hum.comp (measurable_id.prodMk measurable_const)) hα hαD hγ' hh
      (fun t => (hγ'B t).trans (by linarith)) (fun t => (hhB t).trans (by linarith)) hfix
      (fun s => by rw [abs_sub_comm]; exact hε s) t
  have hmin0 : 0 ≤ min (2 * ε) (2 * (α * D)) := le_min (by positivity) (by positivity)
  refine (abs_fieldFreeEnergyFunctional_sub_le_mul_sq hθ hu hum hsymm hα hγ' hh hfix hγh).trans ?_
  calc 2 * (α + α ^ 2 * D) * Real.exp (4 * min (2 * ε) (2 * (α * D))) *
        min (2 * ε) (2 * (α * D)) ^ 2
      ≤ 2 * (α + α ^ 2 * D) * Real.exp 2 * (2 * ε) ^ 2 := by
        gcongr
        · linarith [min_le_right (2 * ε) (2 * (α * D))]
        · exact min_le_left _ _
    _ = 8 * (α + α ^ 2 * D) * Real.exp 2 * ε ^ 2 := by ring

section Coupling

variable [PseudoMetricSpace T] [OpensMeasurableSpace T] [SecondCountableTopology T]

/-- **The operator for two nearby maps.** Let `h` be a `K`-Lipschitz tilt with `|h| ≤ α D`, let
`u(·, x)` be `L`-Lipschitz and let `Δ ≥ E dist(θ, θ₀)`. Then
`|U_θ(h) - U_{θ₀}(h)| ≤ α (e^{2αD} L + 2 D e^{4αD} K) Δ` at every point (Step 1 of the proof of
(5.93) in Exercise 5.5.7). -/
theorem abs_tiltedFieldOperator_sub_le_integral_dist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ θ₀ : Z × Ξ → T} (hθ : Measurable θ) (hθ₀ : Measurable θ₀)
    (hu : ∀ t x, |u t x| ≤ D) {L : ℝ≥0} (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α)
    {h : T → ℝ} {K : ℝ≥0} (hhK : LipschitzWith K h) (hhB : ∀ t, |h t| ≤ α * D)
    (hint : Integrable (fun p => dist (θ p) (θ₀ p)) (μ.prod ν)) {Δ : ℝ}
    (hΔ : ∫ p, dist (θ p) (θ₀ p) ∂(μ.prod ν) ≤ Δ) (t : T) :
    |tiltedFieldOperator μ ν θ α u h t - tiltedFieldOperator μ ν θ₀ α u h t| ≤
      α * (Real.exp (2 * (α * D)) * L + 2 * D * Real.exp (4 * (α * D)) * K) * Δ := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu t t)
  rw [tiltedFieldOperator_def, tiltedFieldOperator_def]
  refine ((congrArg abs (mul_sub _ _ _).symm).trans (abs_mul _ _)).trans_le ?_
  rw [abs_of_nonneg hα, mul_assoc α]
  exact mul_le_mul_of_nonneg_left ((abs_integral_integral_tilted_comp_sub_le_integral_dist hθ hθ₀
    hhB hhK (fun s => hu s t) (hL t) hint).trans
      (mul_le_mul_of_nonneg_left hΔ (by positivity))) hα

/-- **The increment of the operator between two nearby maps is Lipschitz.** Under the hypotheses of
`abs_tiltedFieldOperator_sub_le_integral_dist`, if the differences `u(·, x) - u(·, y)` are
`Λ dist(x, y)`-Lipschitz (a bounded mixed derivative), then `U_θ(h) - U_{θ₀}(h)` is Lipschitz with
the constant `α (e^{2αD} Λ + 2 L e^{4αD} K) Δ` (Step 4 of the proof of (5.93) in Exercise 5.5.7). -/
theorem dist_tiltedFieldOperator_sub_le_integral_dist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ θ₀ : Z × Ξ → T} (hθ : Measurable θ) (hθ₀ : Measurable θ₀)
    (hu : ∀ t x, |u t x| ≤ D) (hum : Measurable (Function.uncurry u))
    (hsymm : ∀ t x, u t x = u x t) {L Λ : ℝ≥0} (hL : ∀ x, LipschitzWith L (u · x))
    (hΛ : ∀ x y, LipschitzWith (Λ * nnDist x y) fun t => u t x - u t y) (hα : 0 ≤ α)
    {h : T → ℝ} {K : ℝ≥0} (hhK : LipschitzWith K h) (hhB : ∀ t, |h t| ≤ α * D)
    (hint : Integrable (fun p => dist (θ p) (θ₀ p)) (μ.prod ν)) {Δ : ℝ}
    (hΔ : ∫ p, dist (θ p) (θ₀ p) ∂(μ.prod ν) ≤ Δ) (x y : T) :
    dist (tiltedFieldOperator μ ν θ α u h x - tiltedFieldOperator μ ν θ₀ α u h x)
        (tiltedFieldOperator μ ν θ α u h y - tiltedFieldOperator μ ν θ₀ α u h y) ≤
      α * (Real.exp (2 * (α * D)) * Λ + 2 * L * Real.exp (4 * (α * D)) * K) * Δ * dist x y := by
  have hum' (x : T) : Measurable (u · x) := hum.comp (measurable_id.prodMk measurable_const)
  have hhm : Measurable h := hhK.continuous.measurable
  have hUsub (θ' : Z × Ξ → T) (hθ' : Measurable θ') :
      tiltedFieldOperator μ ν θ' α u h x - tiltedFieldOperator μ ν θ' α u h y =
        α * ∫ z, ∫ ξ, (u (θ' (z, ξ)) x - u (θ' (z, ξ)) y)
          ∂(ν.tilted fun ξ => h (θ' (z, ξ))) ∂μ := by
    rw [tiltedFieldOperator_def, tiltedFieldOperator_def, ← mul_sub,
      integral_integral_tilted_sub (hhm.comp hθ') ((hum' x).comp hθ') ((hum' y).comp hθ')
        (fun _ _ => hu _ x) (fun _ _ => hu _ y)]
  have hφM (t : T) : |u t x - u t y| ≤ L * dist x y := by
    rw [hsymm t x, hsymm t y, ← Real.dist_eq]
    exact (hL t).dist_le_mul x y
  rw [Real.dist_eq, sub_sub_sub_comm, hUsub θ hθ, hUsub θ₀ hθ₀]
  refine ((congrArg abs (mul_sub _ _ _).symm).trans (abs_mul _ _)).trans_le ?_
  rw [abs_of_nonneg hα]
  refine (mul_le_mul_of_nonneg_left ((abs_integral_integral_tilted_comp_sub_le_integral_dist hθ hθ₀
    hhB hhK hφM (hΛ x y) hint).trans (mul_le_mul_of_nonneg_left hΔ
      (by positivity))) hα).trans_eq ?_
  simp only [NNReal.coe_mul, coe_nnDist]
  ring

/-- **Second-order comparison of the functional for two nearby maps** (Steps 1--4 of the proof
of (5.93) in Exercise 5.5.7).  Let `h = U_{θ₀}(h)` be a `K`-Lipschitz fixed point for the map
`θ₀` and `γ' = U_θ(γ')` a fixed point for a second map `θ`, in the contraction range
`4 e⁴ α D ≤ 1`.  Assume that `u(·, x)` is `L`-Lipschitz, that the differences
`u(·, x) - u(·, y)` are `Λ dist(x, y)`-Lipschitz (a bounded mixed derivative), and let
`Δ ≥ E dist(θ, θ₀)`.  Then, with `A_θ = E log E_ξ exp h(θ)`,
`(G_θ(γ') - α A_θ) - (G_{θ₀}(h) - α A_{θ₀})` is `O(Δ²)`, with the explicit constant below
(`a`, `b` bound the Lipschitz constants of `θ ↦ U_θ(h)` and of `θ ↦ U_θ(h)'`).  Only the
explicit dependence of `G` on the map survives at first order: the fixed point is never
differentiated. -/
theorem abs_fieldFreeEnergyFunctional_sub_sub_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ θ₀ : Z × Ξ → T} (hθ : Measurable θ) (hθ₀ : Measurable θ₀)
    (hu : ∀ t x, |u t x| ≤ D) (hum : Measurable (Function.uncurry u))
    (hsymm : ∀ t x, u t x = u x t) {L Λ : ℝ≥0} (hL : ∀ x, LipschitzWith L (u · x))
    (hΛ : ∀ x y, LipschitzWith (Λ * nnDist x y) fun t => u t x - u t y) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {h γ' : T → ℝ} {K : ℝ≥0} (hhK : LipschitzWith K h)
    (hfix : ∀ t, h t = tiltedFieldOperator μ ν θ₀ α u h t)
    (hγ'fix : ∀ t, γ' t = tiltedFieldOperator μ ν θ α u γ' t)
    (hint : Integrable (fun p => dist (θ p) (θ₀ p)) (μ.prod ν)) {Δ : ℝ}
    (hΔ : ∫ p, dist (θ p) (θ₀ p) ∂(μ.prod ν) ≤ Δ) {a b : ℝ}
    (ha : α * (Real.exp (2 * (α * D)) * L + 2 * D * Real.exp (4 * (α * D)) * K) ≤ a)
    (hb : α * (Real.exp (2 * (α * D)) * Λ + 2 * L * Real.exp (4 * (α * D)) * K) ≤ b) :
    |(fieldFreeEnergyFunctional μ ν θ α u γ' -
          α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
        (fieldFreeEnergyFunctional μ ν θ₀ α u h -
          α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ₀ (z, ξ))) ∂ν) ∂μ)| ≤
      (8 * (α + α ^ 2 * D) * Real.exp 2 * a ^ 2 +
        α / 2 * (Real.exp (2 * (α * D)) * b + 2 * a * Real.exp (4 * (α * D)) * K)) * Δ ^ 2 := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu (θ (z₀, ξ₀)) (θ (z₀, ξ₀)))
  have hΔ0 : 0 ≤ Δ := (integral_nonneg fun p => dist_nonneg).trans hΔ
  have hhm : Measurable h := hhK.continuous.measurable
  have hγ' : Measurable γ' := measurable_of_eq_tiltedFieldOperator hθ hu
    (fun x => hum.comp (measurable_id.prodMk measurable_const))
    (fun t => by simpa only [← hsymm t] using (hL t).continuous) hγ'fix
  have hhB (t : T) : |h t| ≤ α * D := by
    rw [hfix t]
    exact abs_tiltedFieldOperator_le hα hu h t
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  -- Step 1: `|U_θ(h) - U_{θ₀}(h)| ≤ a Δ`
  have hε (t : T) : |tiltedFieldOperator μ ν θ α u h t - tiltedFieldOperator μ ν θ₀ α u h t| ≤
      a * Δ :=
    (abs_tiltedFieldOperator_sub_le_integral_dist hθ hθ₀ hu hL hα hhK hhB hint hΔ t).trans
      (mul_le_mul_of_nonneg_right ha hΔ0)
  -- Steps 2 and 3: `h` is an approximate fixed point for `θ`, and `G` is stationary at `γ'`
  have hpart1 := abs_fieldFreeEnergyFunctional_sub_le_of_abs_sub_le hθ hu hum hsymm hα hαD hhm hγ'
    hhB hγ'fix fun t => by rw [hfix t]; exact hε t
  -- Step 4: the increment at the fixed tilt `h`
  set g : T → ℝ := fun t =>
    tiltedFieldOperator μ ν θ α u h t - tiltedFieldOperator μ ν θ₀ α u h t with hg
  have hgL : LipschitzWith (Real.toNNReal (b * Δ)) g := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_tiltedFieldOperator_sub_le_integral_dist hθ hθ₀ hu hum hsymm hL hΛ hα hhK hhB hint hΔ x
      y).trans (by rw [Real.coe_toNNReal _ (mul_nonneg hb0 hΔ0)]; gcongr)
  have hpart2 := (abs_integral_integral_tilted_comp_sub_le_integral_dist hθ hθ₀ hhB hhK
    hε hgL hint).trans (mul_le_mul_of_nonneg_left hΔ (by positivity))
  rw [Real.coe_toNNReal _ (mul_nonneg hb0 hΔ0)] at hpart2
  have hid := fieldFreeEnergyFunctional_sub_sub_eq hθ hθ₀ hu hum hsymm hα hhm hfix
  -- assemble
  have hsplit : (fieldFreeEnergyFunctional μ ν θ α u γ' -
        α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ (z, ξ))) ∂ν) ∂μ) -
      (fieldFreeEnergyFunctional μ ν θ₀ α u h -
        α * ∫ z, Real.log (∫ ξ, Real.exp (h (θ₀ (z, ξ))) ∂ν) ∂μ) =
      -(fieldFreeEnergyFunctional μ ν θ α u h - fieldFreeEnergyFunctional μ ν θ α u γ') +
        α / 2 * ((∫ z, ∫ ξ, g (θ (z, ξ)) ∂(ν.tilted fun ξ => h (θ (z, ξ))) ∂μ) -
          ∫ z, ∫ ξ, g (θ₀ (z, ξ)) ∂(ν.tilted fun ξ => h (θ₀ (z, ξ))) ∂μ) := by
    rw [← hid]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α / 2)]
  calc _ ≤ 8 * (α + α ^ 2 * D) * Real.exp 2 * a ^ 2 * Δ ^ 2 +
        α / 2 * ((Real.exp (2 * (α * D)) * (b * Δ) + 2 * (a * Δ) * Real.exp (4 * (α * D)) * K) *
          Δ) := by
        gcongr
        exact hpart1.trans_eq (by ring)
    _ = _ := by ring

end Coupling

end SpinGlasses
