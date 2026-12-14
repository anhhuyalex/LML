/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TiltedAverageContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuity of the fixed point `γ_q` and existence in Theorem 5.5.4

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Theorem 5.5.4 (first two paragraphs).
For `θ_q = √q z + √(1-q) ξ`, the fixed point `γ_q` of the operator `U_q` of Lemma 5.4.2 depends
continuously on `q` in the sup norm; hence `r(q) = α r*(q)` of (5.67), (5.79) is continuous, and
the map `q ↦ E th²(z √(r(q)))` of `[0, 1]` into itself has a fixed point (5.82).

The first two statements are proved for an arbitrary parameter `q` in a filter `l` (countably
generated), arbitrary laws `μ`, `ν` and any family of maps `θ q : Z × Ξ → T` converging pointwise;
only the final `Gaussian` section uses the book's `θ_q` on `ℝ`.

## Main declarations

* `SpinGlasses.abs_integral_integral_tilted_comp_sub_le`: coupling estimate for the two-stage tilted
  averages of a bounded Lipschitz observable for two maps `θ₁`, `θ₂`;
  `SpinGlasses.abs_integral_integral_tilted_comp_sub_le_integral_dist` is the form
  `O(E dist(θ₁, θ₂))` for a Lipschitz tilt.
* `SpinGlasses.tendstoUniformly_tiltedFieldOperator`: `ψ(q)(y) = U_q(ψ)(y)` is continuous in
  the sup norm for a fixed bounded continuous `ψ` (the function `ψ(q)` of the book);
  `SpinGlasses.tendstoUniformly_tiltedFieldOperator_of_tendsto` lets `ψ` vary in the sup norm.
* `SpinGlasses.tendsto_tiltedFieldOperator_fixedPoint`: `q ↦ γ_q` is sup-norm continuous, by
  (5.47); `SpinGlasses.continuousOn_tiltedFieldOperator_gaussian_fixedPoint` is the Gaussian
  `ContinuousOn γ (Icc 0 1)` statement for any family of fixed points, and
  `SpinGlasses.PairPotential.exists_continuousOn_gaussian_fixedPoint` the existence of such a
  family for a two-body potential.
* `SpinGlasses.tendsto_integral_sq_integral_tilted`: continuity of
  `q ↦ E (E_ξ γ'(θ) exp γ(θ) / E_ξ exp γ(θ))²` (5.67) when `γ_q, γ_q'` are sup-norm continuous;
  `SpinGlasses.continuousOn_mul_integral_sq_integral_tilted_gaussian` is `r(q) = α r*(q)` on
  `[0, 1]`, with `γ_q'` given by (5.68) as an operator `U^W` for the derivative kernel `W`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {T Z Ξ ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]

section Uniform

variable [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [SecondCountableTopology T] {μ : Measure Z} {ν : Measure Ξ} {α D : ℝ} {u : T → T → ℝ}

/-- **Coupling of two-stage tilted averages for nearby maps.**  For an observable `φ` with
`|φ| ≤ M` that is `L`-Lipschitz, and a measurable tilt `ψ` with `|ψ| ≤ C`, the averages
`⟪φ⟫_{ψ,θ} = ∫ z, ⟨φ(θ(z, ·))⟩_{ψ,z} dμ` for two maps `θ₁`, `θ₂` differ by at most
`e^{2C} E min(L dist(θ₁, θ₂), 2M) + 2 M e^{3C} E |e^{ψ(θ₁)} - e^{ψ(θ₂)}|`, the expectations being
over `μ ⊗ ν` (the two maps are coupled through the same `(z, ξ)`). -/
theorem abs_integral_integral_tilted_comp_sub_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ₁ θ₂ : Z × Ξ → T} (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    {ψ : T → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ t, |ψ t| ≤ C) {φ : T → ℝ} {M : ℝ}
    (hφM : ∀ t, |φ t| ≤ M) {L : ℝ≥0} (hφL : LipschitzWith L φ) :
    |∫ z, ∫ ξ, φ (θ₁ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ₁ (z, ξ))) ∂μ -
      ∫ z, ∫ ξ, φ (θ₂ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ₂ (z, ξ))) ∂μ| ≤
      Real.exp (2 * C) * ∫ p, min (L * dist (θ₁ p) (θ₂ p)) (2 * M) ∂(μ.prod ν) +
        2 * M * Real.exp (3 * C) *
          ∫ p, |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))| ∂(μ.prod ν) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφM (θ₁ (z₀, ξ₀)))
  have hφm : Measurable φ := hφL.continuous.measurable
  -- measurability and integrability of the inner averages
  have hin : ∀ {θ : Z × Ξ → T}, Measurable θ →
      Integrable (fun z => ∫ ξ, φ (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))) μ :=
    fun {θ} hθ => by
    refine Integrable.of_bound (measurable_integral_tilted_dep (μ := ν)
      (e := fun z ξ => ψ (θ (z, ξ))) (Y := fun z ξ => φ (θ (z, ξ)))
      (hψm.comp hθ) (hφm.comp hθ)).aestronglyMeasurable M
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    refine abs_integral_tilted_le ?_ fun ξ => hφM _
    exact integrable_exp_of_ae_le (hψm.comp (hθ.comp measurable_prodMk_left)).aemeasurable
      (ae_of_all _ fun ξ => (le_abs_self _).trans (hψC _))
  have hdm : Measurable fun p => min (L * dist (θ₁ p) (θ₂ p)) (2 * M) :=
    (measurable_const.mul (hθ₁.dist hθ₂)).min measurable_const
  have hcm : Measurable fun p => |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))| :=
    continuous_abs.measurable.comp ((hψm.comp hθ₁).exp.sub (hψm.comp hθ₂).exp)
  have hKb : ∀ t, Real.exp (ψ t) ≤ Real.exp C := fun t =>
    Real.exp_le_exp.2 ((le_abs_self _).trans (hψC t))
  have hdb : ∀ p, |min (L * dist (θ₁ p) (θ₂ p)) (2 * M)| ≤ 2 * M := fun p => by
    rw [abs_of_nonneg (le_min (mul_nonneg L.coe_nonneg dist_nonneg) (by positivity))]
    exact min_le_right _ _
  have hcb : ∀ p, |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))| ≤ Real.exp C := fun p => by
    rw [abs_le]
    have h1 := Real.exp_pos (ψ (θ₁ p))
    have h2 := Real.exp_pos (ψ (θ₂ p))
    have h3 := hKb (θ₁ p)
    have h4 := hKb (θ₂ p)
    constructor <;> linarith
  have hdi : Integrable (fun p => min (L * dist (θ₁ p) (θ₂ p)) (2 * M)) (μ.prod ν) :=
    integrable_of_measurable_bound hdm hdb
  have hci : Integrable (fun p => |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))|) (μ.prod ν) :=
    integrable_of_measurable_bound hcm fun p => (abs_abs _).le.trans (hcb p)
  have hdi' := hdi.integral_prod_left
  have hci' := hci.integral_prod_left
  have hz : ∀ z, |(∫ ξ, φ (θ₁ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ₁ (z, ξ)))) -
      ∫ ξ, φ (θ₂ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ₂ (z, ξ)))| ≤
      Real.exp (2 * C) * (∫ ξ, min (L * dist (θ₁ (z, ξ)) (θ₂ (z, ξ))) (2 * M) ∂ν) +
        2 * M * Real.exp (3 * C) *
          ∫ ξ, |Real.exp (ψ (θ₁ (z, ξ))) - Real.exp (ψ (θ₂ (z, ξ)))| ∂ν := fun z => by
    have hθ₁z : Measurable fun ξ => θ₁ (z, ξ) := hθ₁.comp measurable_prodMk_left
    have hθ₂z : Measurable fun ξ => θ₂ (z, ξ) := hθ₂.comp measurable_prodMk_left
    refine abs_integral_tilted_sub_integral_tilted_le_of_abs_sub_le (C := C) (G := M)
      (hψm.comp hθ₁z) (hψm.comp hθ₂z) (hφm.comp hθ₁z) (hφm.comp hθ₂z)
      (fun ξ => hψC _) (fun ξ => hψC _) (fun ξ => hφM _) (fun ξ => hφM _)
      (integrable_of_measurable_bound (hdm.comp (measurable_prodMk_left (x := z))) fun ξ => hdb _)
      (integrable_of_measurable_bound (hcm.comp (measurable_prodMk_left (x := z)))
        fun ξ => (abs_abs _).le.trans (hcb _))
      (fun ξ => le_min ?_ ?_) (fun ξ => le_rfl)
    · have := hφL.dist_le_mul (θ₁ (z, ξ)) (θ₂ (z, ξ))
      rwa [Real.dist_eq] at this
    · exact (abs_sub _ _).trans (by linarith [hφM (θ₁ (z, ξ)), hφM (θ₂ (z, ξ))])
  rw [← integral_sub (hin hθ₁) (hin hθ₂)]
  have hRi := (hdi'.const_mul (Real.exp (2 * C))).add
    (hci'.const_mul (2 * M * Real.exp (3 * C)))
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hRi
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hz z))).trans_eq ?_
  rw [integral_add' (hdi'.const_mul _) (hci'.const_mul _), integral_const_mul, integral_const_mul,
    ← integral_prod _ hdi, ← integral_prod _ hci]

/-- **Coupling of two-stage tilted averages, Lipschitz tilt.**  If moreover the tilt `ψ` is
`K`-Lipschitz and `dist(θ₁, θ₂)` is integrable, the two averages of `φ` differ by at most
`(e^{2C} L + 2 M e^{4C} K) E dist(θ₁, θ₂)`. -/
theorem abs_integral_integral_tilted_comp_sub_le_integral_dist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {θ₁ θ₂ : Z × Ξ → T} (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    {ψ : T → ℝ} {C : ℝ} (hψC : ∀ t, |ψ t| ≤ C) {K : ℝ≥0} (hψK : LipschitzWith K ψ)
    {φ : T → ℝ} {M : ℝ} (hφM : ∀ t, |φ t| ≤ M) {L : ℝ≥0} (hφL : LipschitzWith L φ)
    (hint : Integrable (fun p => dist (θ₁ p) (θ₂ p)) (μ.prod ν)) :
    |∫ z, ∫ ξ, φ (θ₁ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ₁ (z, ξ))) ∂μ -
      ∫ z, ∫ ξ, φ (θ₂ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ₂ (z, ξ))) ∂μ| ≤
      (Real.exp (2 * C) * L + 2 * M * Real.exp (4 * C) * K) *
        ∫ p, dist (θ₁ p) (θ₂ p) ∂(μ.prod ν) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφM (θ₁ (z₀, ξ₀)))
  have hψm : Measurable ψ := hψK.continuous.measurable
  have hdb (p : Z × Ξ) : |min (L * dist (θ₁ p) (θ₂ p)) (2 * M)| ≤ 2 * M := by
    rw [abs_of_nonneg (le_min (mul_nonneg L.coe_nonneg dist_nonneg) (by positivity))]
    exact min_le_right _ _
  have hmin : ∫ p, min (L * dist (θ₁ p) (θ₂ p)) (2 * M) ∂(μ.prod ν) ≤
      L * ∫ p, dist (θ₁ p) (θ₂ p) ∂(μ.prod ν) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_of_measurable_bound
      ((measurable_const.mul (hθ₁.dist hθ₂)).min measurable_const) hdb)
      (hint.const_mul _) fun p => min_le_left _ _
  have hexp : ∫ p, |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))| ∂(μ.prod ν) ≤
      Real.exp C * K * ∫ p, dist (θ₁ p) (θ₂ p) ∂(μ.prod ν) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) (hint.const_mul _)
      (ae_of_all _ fun p => ?_)
    refine (Real.abs_exp_sub_exp_le_of_abs_le (hψC _) (hψC _)).trans ?_
    change _ ≤ Real.exp C * K * dist (θ₁ p) (θ₂ p)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := hψK.dist_le_mul (θ₁ p) (θ₂ p)
    rwa [Real.dist_eq] at this
  refine (abs_integral_integral_tilted_comp_sub_le hθ₁ hθ₂ hψm hψC hφM hφL).trans ?_
  calc Real.exp (2 * C) * ∫ p, min (L * dist (θ₁ p) (θ₂ p)) (2 * M) ∂(μ.prod ν) +
        2 * M * Real.exp (3 * C) *
          ∫ p, |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))| ∂(μ.prod ν)
      ≤ Real.exp (2 * C) * (L * ∫ p, dist (θ₁ p) (θ₂ p) ∂(μ.prod ν)) +
        2 * M * Real.exp (3 * C) * (Real.exp C * K * ∫ p, dist (θ₁ p) (θ₂ p) ∂(μ.prod ν)) := by
        gcongr
    _ = _ := by
        rw [show Real.exp (4 * C) = Real.exp (3 * C) * Real.exp C by
          rw [← Real.exp_add]; ring_nf]
        ring

/-- **Two operators `U` for nearby maps `θ₁, θ₂` are uniformly close.**  If `u(·, y)` is
`L`-Lipschitz uniformly in `y`, `|u| ≤ D` and `ψ` is bounded continuous, then for every `y`
`|U_{θ₁}(ψ)(y) - U_{θ₂}(ψ)(y)|` is at most `α` times
`e^{2‖ψ‖} E min(L dist(θ₁, θ₂), 2D) + 2 D e^{3‖ψ‖} E |e^{ψ(θ₁)} - e^{ψ(θ₂)}|`, the expectations
being over the product law `μ ⊗ ν`.  The bound does not depend on `y`; it is
`abs_integral_integral_tilted_comp_sub_le` for `φ = u(·, y)`. -/
theorem abs_tiltedFieldOperator_sub_le_integral [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} (hu : ∀ t x, |u t x| ≤ D) (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α)
    {θ₁ θ₂ : Z × Ξ → T} (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂) (ψ : T →ᵇ ℝ) (y : T) :
    |tiltedFieldOperator μ ν θ₁ α u ψ y - tiltedFieldOperator μ ν θ₂ α u ψ y| ≤
      α * (Real.exp (2 * ‖ψ‖) * ∫ p, min (L * dist (θ₁ p) (θ₂ p)) (2 * D) ∂(μ.prod ν) +
        2 * D * Real.exp (3 * ‖ψ‖) *
          ∫ p, |Real.exp (ψ (θ₁ p)) - Real.exp (ψ (θ₂ p))| ∂(μ.prod ν)) := by
  rw [tiltedFieldOperator_def, tiltedFieldOperator_def, ← mul_sub, abs_mul, abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (abs_integral_integral_tilted_comp_sub_le hθ₁ hθ₂
    ψ.continuous.measurable (fun t => by simpa using ψ.norm_coe_le_norm t) (fun t => hu t y)
    (hL y)) hα

/-- **Continuity of `U` in the sup norm, for a fixed continuous tilt.**  If `θ q → θ q₀`
pointwise along a countably generated filter and `u(·, y)` is `L`-Lipschitz uniformly in `y`,
then `U_{θ q}(ψ) → U_{θ q₀}(ψ)` uniformly in `y`, for every bounded continuous `ψ`. -/
theorem tendstoUniformly_tiltedFieldOperator [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} (hu : ∀ t x, |u t x| ≤ D) (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α)
    {l : Filter ι} [l.IsCountablyGenerated] {θ : ι → Z × Ξ → T} {q₀ : ι}
    (hθ : ∀ᶠ q in l, Measurable (θ q)) (hθ₀ : Measurable (θ q₀))
    (hθt : ∀ p, Tendsto (fun q => θ q p) l (𝓝 (θ q₀ p))) (ψ : T →ᵇ ℝ) :
    TendstoUniformly (fun q y => tiltedFieldOperator μ ν (θ q) α u ψ y)
      (fun y => tiltedFieldOperator μ ν (θ q₀) α u ψ y) l := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu (θ q₀ (z₀, ξ₀)) (θ q₀ (z₀, ξ₀)))
  have h1 : Tendsto (fun q => ∫ p, min (L * dist (θ q p) (θ q₀ p)) (2 * D) ∂(μ.prod ν)) l
      (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ.prod ν)
      (F := fun q p => min (L * dist (θ q p) (θ q₀ p)) (2 * D)) (f := fun _ => (0 : ℝ))
      (fun _ => 2 * D)
      (hθ.mono fun q hq =>
        ((measurable_const.mul (hq.dist hθ₀)).min measurable_const).aestronglyMeasurable)
      (hθ.mono fun q _ => ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (mul_nonneg L.coe_nonneg dist_nonneg)
          (by positivity))]
        exact min_le_right _ _)
      (integrable_const _) (ae_of_all _ fun p => by
        simpa [min_eq_left (by positivity : (0 : ℝ) ≤ 2 * D)] using
          ((tendsto_iff_dist_tendsto_zero.1 (hθt p)).const_mul (L : ℝ)).min
            (tendsto_const_nhds (x := 2 * D)))
    simpa using this
  have h2 : Tendsto (fun q => ∫ p, |Real.exp (ψ (θ q p)) - Real.exp (ψ (θ q₀ p))| ∂(μ.prod ν))
      l (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ.prod ν)
      (F := fun q p => |Real.exp (ψ (θ q p)) - Real.exp (ψ (θ q₀ p))|) (f := fun _ => (0 : ℝ))
      (fun _ => Real.exp ‖ψ‖)
      (hθ.mono fun q hq => (continuous_abs.measurable.comp
        ((ψ.continuous.measurable.comp hq).exp.sub
          (ψ.continuous.measurable.comp hθ₀).exp)).aestronglyMeasurable)
      (hθ.mono fun q _ => ae_of_all _ fun p => by
        have h1 := Real.exp_pos (ψ (θ q p))
        have h2 := Real.exp_pos (ψ (θ q₀ p))
        have h3 : ∀ t, Real.exp (ψ t) ≤ Real.exp ‖ψ‖ := fun t =>
          Real.exp_le_exp.2 ((le_abs_self _).trans (ψ.norm_coe_le_norm t))
        have h4 := h3 (θ q p)
        have h5 := h3 (θ q₀ p)
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith)
      (integrable_const _) (ae_of_all _ fun p => by
        have hg : Tendsto (fun q => Real.exp (ψ (θ q p))) l (𝓝 (Real.exp (ψ (θ q₀ p)))) :=
          (Real.continuous_exp.tendsto _).comp ((ψ.continuous.tendsto _).comp (hθt p))
        simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.1 hg)
    simpa using this
  have hb : Tendsto (fun q => α * (Real.exp (2 * ‖ψ‖) *
      ∫ p, min (L * dist (θ q p) (θ q₀ p)) (2 * D) ∂(μ.prod ν) +
        2 * D * Real.exp (3 * ‖ψ‖) *
          ∫ p, |Real.exp (ψ (θ q p)) - Real.exp (ψ (θ q₀ p))| ∂(μ.prod ν))) l (𝓝 0) := by
    simpa using (((h1.const_mul (Real.exp (2 * ‖ψ‖))).add
      (h2.const_mul (2 * D * Real.exp (3 * ‖ψ‖)))).const_mul α)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hθ, (tendsto_order.1 hb).2 ε hε] with q hq hbq y
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_tiltedFieldOperator_sub_le_integral hu hL hα hq hθ₀ ψ y).trans_lt hbq

/-- **Continuity of `U` in the sup norm.**  Under the hypotheses of
`tendstoUniformly_tiltedFieldOperator`, if also `ψ q → ψ₀` in the sup norm then
`U_{θ q}(ψ q) → U_{θ q₀}(ψ₀)` uniformly in `y`. -/
theorem tendstoUniformly_tiltedFieldOperator_of_tendsto [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {L : ℝ≥0} (hu : ∀ t x, |u t x| ≤ D)
    (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α) {l : Filter ι} [l.IsCountablyGenerated]
    {θ : ι → Z × Ξ → T} {q₀ : ι} (hθ : ∀ᶠ q in l, Measurable (θ q)) (hθ₀ : Measurable (θ q₀))
    (hθt : ∀ p, Tendsto (fun q => θ q p) l (𝓝 (θ q₀ p))) {ψ : ι → T →ᵇ ℝ} {ψ₀ : T →ᵇ ℝ}
    (hψ : Tendsto ψ l (𝓝 ψ₀)) :
    TendstoUniformly (fun q y => tiltedFieldOperator μ ν (θ q) α u (ψ q) y)
      (fun y => tiltedFieldOperator μ ν (θ q₀) α u ψ₀ y) l := by
  have hD : 0 ≤ D := by
    obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
    obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
    exact (abs_nonneg _).trans (hu (θ q₀ (z₀, ξ₀)) (θ q₀ (z₀, ξ₀)))
  have hA := tendstoUniformly_tiltedFieldOperator (μ := μ) (ν := ν) hu hL hα hθ hθ₀ hθt ψ₀
  have hδ : Tendsto (fun q => α * (D * (Real.exp (2 * dist (ψ q) ψ₀) - 1))) l (𝓝 0) := by
    have h0 : Tendsto (fun q => dist (ψ q) ψ₀) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hψ
    have hc : Continuous fun δ : ℝ => α * (D * (Real.exp (2 * δ) - 1)) := by fun_prop
    have h := (hc.tendsto 0).comp h0
    simp only [Function.comp_def, mul_zero, Real.exp_zero, sub_self] at h
    exact h
  rw [Metric.tendstoUniformly_iff] at hA ⊢
  intro ε hε
  filter_upwards [hθ, hA (ε / 2) (half_pos hε), (tendsto_order.1 hδ).2 (ε / 2) (half_pos hε)]
    with q hq hAq hδq y
  have hdiff : |tiltedFieldOperator μ ν (θ q) α u (ψ q) y -
      tiltedFieldOperator μ ν (θ q) α u ψ₀ y| ≤ α * (D * (Real.exp (2 * dist (ψ q) ψ₀) - 1)) :=
    abs_tiltedFieldOperator_sub_le (μ := μ) (ν := ν) hq hu
      (fun x => (hL x).continuous.measurable) hα
      (ψ q).continuous.measurable ψ₀.continuous.measurable
      (B := ‖ψ₀‖) (fun t => (le_abs_self _).trans (ψ₀.norm_coe_le_norm t))
      (fun t => by
        rw [← Real.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist t) y
  have hAy := hAq y
  rw [Real.dist_eq, abs_sub_comm] at hAy
  rw [Real.dist_eq, abs_sub_comm]
  calc _ ≤ |tiltedFieldOperator μ ν (θ q) α u (ψ q) y -
        tiltedFieldOperator μ ν (θ q) α u ψ₀ y| +
        |tiltedFieldOperator μ ν (θ q) α u ψ₀ y - tiltedFieldOperator μ ν (θ q₀) α u ψ₀ y| := by
        exact abs_sub_le _ _ _
    _ < ε := by linarith [hAy, hdiff]

/-- **Continuity of the fixed point `γ_q` in the sup norm (Theorem 5.5.4, first paragraph).**
Let `γ q` be a fixed point of `U_{θ q}` with `‖γ q‖ ≤ 1` (Lemma 5.4.2, so `4 e⁴ α D ≤ 1`).  If
`θ q → θ q₀` pointwise, then `γ q → γ q₀` in `T →ᵇ ℝ`.  By (5.47) the distance is at most twice
`sup_y |γ q₀ y - U_{θ q} γ q₀ y| = sup_y |U_{θ q₀} γ q₀ y - U_{θ q} γ q₀ y|`, which tends to `0`
by `tendstoUniformly_tiltedFieldOperator`.  As the fixed point is unique
(`eq_of_tiltedFieldOperator_fixedPoint`), the result holds for any choice of fixed points. -/
theorem tendsto_tiltedFieldOperator_fixedPoint [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} (hu : ∀ t x, |u t x| ≤ D) (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {l : Filter ι} [l.IsCountablyGenerated]
    {θ : ι → Z × Ξ → T} {q₀ : ι} (hθ : ∀ᶠ q in l, Measurable (θ q)) (hθ₀ : Measurable (θ q₀))
    (hθt : ∀ p, Tendsto (fun q => θ q p) l (𝓝 (θ q₀ p))) {γ : ι → T →ᵇ ℝ}
    (hγ1 : ∀ᶠ q in l, ‖γ q‖ ≤ 1) (hγ₀1 : ‖γ q₀‖ ≤ 1)
    (hfix : ∀ᶠ q in l, ∀ x, γ q x = tiltedFieldOperator μ ν (θ q) α u (γ q) x)
    (hfix₀ : ∀ x, γ q₀ x = tiltedFieldOperator μ ν (θ q₀) α u (γ q₀) x) :
    Tendsto γ l (𝓝 (γ q₀)) := by
  have hA := tendstoUniformly_tiltedFieldOperator (μ := μ) (ν := ν) hu hL hα hθ hθ₀ hθt (γ q₀)
  rw [Metric.tendstoUniformly_iff] at hA
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hθ, hγ1, hfix, hA (ε / 4) (by positivity)] with q hq hq1 hqf hAq y
  have h := abs_sub_le_two_mul_of_tiltedFieldOperator (μ := μ) (ν := ν) hq hu
    (fun x => (hL x).continuous.measurable) hα hαD (γ q).continuous.measurable
    (γ q₀).continuous.measurable (fun t => ((γ q).norm_coe_le_norm t).trans hq1)
    (fun t => ((γ q₀).norm_coe_le_norm t).trans hγ₀1) hqf
    (ε := ε / 4) (fun t => by
      have := hAq t
      rw [Real.dist_eq, ← hfix₀ t] at this
      exact this.le) y
  rw [Real.dist_eq, abs_sub_comm]
  linarith

end Uniform
section Overlap

variable [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] {μ : Measure Z}
  {ν : Measure Ξ}

/-- **Continuity of `r*` (5.67) in the parameter.**  Let `γ q`, `γ' q` be bounded continuous
functions with `‖γ q‖ ≤ 1`, `‖γ' q‖ ≤ B`, converging in the sup norm to `γ q₀`, `γ' q₀`, and let
`θ q → θ q₀` pointwise.  Then
`q ↦ E (E_ξ γ'(θ) exp γ(θ) / E_ξ exp γ(θ))²` (the inner average being the `ν`-average tilted by
`γ(θ)`) converges to its value at `q₀`.  For the fixed point `γ_q` of Lemma 5.4.2 and its
derivative (5.68) this is the continuity of `q ↦ r*(q)`, hence of `r(q) = α r*(q)`, once
`q ↦ γ_q'` is known to be sup-norm continuous. -/
theorem tendsto_integral_sq_integral_tilted [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {l : Filter ι} [l.IsCountablyGenerated] {θ : ι → Z × Ξ → T} {q₀ : ι}
    (hθ : ∀ᶠ q in l, Measurable (θ q)) (hθ₀ : Measurable (θ q₀))
    (hθt : ∀ p, Tendsto (fun q => θ q p) l (𝓝 (θ q₀ p))) {γ γ' : ι → T →ᵇ ℝ} {B : ℝ}
    (hγ1 : ∀ᶠ q in l, ‖γ q‖ ≤ 1) (hγ₀1 : ‖γ q₀‖ ≤ 1) (hγ'B : ∀ᶠ q in l, ‖γ' q‖ ≤ B)
    (hγt : Tendsto γ l (𝓝 (γ q₀))) (hγ't : Tendsto γ' l (𝓝 (γ' q₀))) :
    Tendsto (fun q => ∫ z, (∫ ξ, γ' q (θ q (z, ξ)) ∂(ν.tilted fun ξ => γ q (θ q (z, ξ)))) ^ 2 ∂μ)
      l (𝓝 (∫ z, (∫ ξ, γ' q₀ (θ q₀ (z, ξ)) ∂(ν.tilted fun ξ => γ q₀ (θ q₀ (z, ξ)))) ^ 2 ∂μ)) := by
  have hev : ∀ (δ : ι → T →ᵇ ℝ) (δ₀ : T →ᵇ ℝ), Tendsto δ l (𝓝 δ₀) → ∀ p : Z × Ξ,
      Tendsto (fun q => δ q (θ q p)) l (𝓝 (δ₀ (θ q₀ p))) := fun δ δ₀ h p =>
    ((continuous_eval : Continuous fun x : (T →ᵇ ℝ) × T => x.1 x.2).tendsto (δ₀, θ q₀ p)).comp
      (h.prodMk_nhds (hθt p))
  have hb := fun (δ : T →ᵇ ℝ) (t : T) => δ.norm_coe_le_norm t
  have hmeas : ∀ (δ : T →ᵇ ℝ) {θ' : Z × Ξ → T}, Measurable θ' → ∀ z : Z,
      Measurable fun ξ => δ (θ' (z, ξ)) := fun δ θ' h z =>
    δ.continuous.measurable.comp (h.comp measurable_prodMk_left)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ 2) ?_ ?_
    (integrable_const _) (ae_of_all _ fun z => ?_)
  · filter_upwards [hθ] with q hq
    exact ((measurable_integral_tilted_dep (μ := ν) (e := fun z ξ => γ q (θ q (z, ξ)))
      (Y := fun z ξ => γ' q (θ q (z, ξ))) ((γ q).continuous.measurable.comp hq)
      ((γ' q).continuous.measurable.comp hq)).pow_const 2).aestronglyMeasurable
  · filter_upwards [hθ, hγ'B] with q hq hqB
    refine ae_of_all _ fun z => ?_
    have h := abs_integral_tilted_le (μ := ν) (e := fun ξ => γ q (θ q (z, ξ)))
      (Y := fun ξ => γ' q (θ q (z, ξ)))
      (integrable_exp_of_ae_le (hmeas (γ q) hq z).aemeasurable
        (C := ‖γ q‖) (ae_of_all _ fun ξ => (le_abs_self _).trans (hb _ _)))
      (M := B) fun ξ => (hb _ _).trans hqB
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · exact (tendsto_integral_tilted_of_tendsto (ν := ν) (l := l)
      (f := fun q ξ => γ q (θ q (z, ξ))) (Y := fun q ξ => γ' q (θ q (z, ξ)))
      (f₀ := fun ξ => γ q₀ (θ q₀ (z, ξ))) (Y₀ := fun ξ => γ' q₀ (θ q₀ (z, ξ))) (C := 1) (G := B)
      (hθ.mono fun q hq => hmeas (γ q) hq z) (hθ.mono fun q hq => hmeas (γ' q) hq z)
      (hmeas (γ q₀) hθ₀ z) (hγ1.mono fun q hq ξ => (hb _ _).trans hq)
      (fun ξ => (hb _ _).trans hγ₀1) (hγ'B.mono fun q hq ξ => (hb _ _).trans hq)
      (fun ξ => hev γ (γ q₀) hγt (z, ξ)) (fun ξ => hev γ' (γ' q₀) hγ't (z, ξ))).pow 2

end Overlap

section Gaussian

variable {u : ℝ → ℝ → ℝ} {L : ℝ≥0} {D α : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- **Continuity of `q ↦ γ_q` on `[0, 1]` (Theorem 5.5.4).**  For `θ_q = √q z + √(1-q) ξ` with
independent standard Gaussians (here for any probability laws `μ`, `ν` of `z`, `ξ`; the proof
uses nothing about the Gaussian), `γ q` any family of fixed points of `U_{θ_q}` with `‖γ q‖ ≤ 1`
(Lemma 5.4.2; unique by `eq_of_tiltedFieldOperator_fixedPoint`, so the choice is irrelevant) is
continuous for the sup norm on `[0, 1]`.  Here `u(·, y)` is `L`-Lipschitz uniformly in `y`; for
`PairPotential u w w₁ D` take `L = D` (`w = ∂₁u` is bounded). -/
theorem continuousOn_tiltedFieldOperator_gaussian_fixedPoint (hu : ∀ t x, |u t x| ≤ D)
    (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    {γ : ℝ → ℝ →ᵇ ℝ} (hγ1 : ∀ q ∈ Icc (0 : ℝ) 1, ‖γ q‖ ≤ 1)
    (hfix : ∀ q ∈ Icc (0 : ℝ) 1, ∀ x, γ q x = tiltedFieldOperator μ
      ν (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u (γ q) x) :
    ContinuousOn γ (Icc 0 1) := fun q₀ hq₀ => by
  have hc : ∀ p : ℝ × ℝ, Continuous fun q : ℝ => √q * p.1 + √(1 - q) * p.2 := fun p => by
    fun_prop
  have hm : ∀ q : ℝ, Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := fun q => by
    fun_prop
  exact tendsto_tiltedFieldOperator_fixedPoint (μ := μ) (ν := ν)
    hu hL hα hαD (θ := fun q (p : ℝ × ℝ) => √q * p.1 + √(1 - q) * p.2)
    (Eventually.of_forall hm) (hm q₀)
    (fun p => ((hc p).tendsto q₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hγ1) (hγ1 q₀ hq₀) (eventually_nhdsWithin_of_forall hfix)
    (hfix q₀ hq₀)

/-- **Continuity of `r(q) = α r*(q)` on `[0, 1]` (Theorem 5.5.4), given the derivative (5.68).**
Let `γ q` be fixed points of `U_{θ_q}` for the kernel `u` (Lemma 5.4.2) and let the bounded
continuous functions `γ' q` satisfy (5.68) in the form `γ' q = U_{θ_q}^W (γ q)`, that is
`γ' q (x) = α E W(θ, x) exp γ(θ) / E_ξ exp γ(θ)`, where `W(t, ·)` is the derivative of `u(t, ·)`
(for `PairPotential` `W t x = w x t`).  If `W(·, x)` is `L'`-Lipschitz uniformly in `x`, then
`q ↦ α E (E_ξ γ'(θ) exp γ(θ) / E_ξ exp γ(θ))²` is continuous on `[0, 1]`.  The Lipschitz
hypothesis on `W` is the bound on the mixed derivative `∂₂w`, part of the book's (5.4) but not of
`PairPotential`. -/
theorem continuousOn_mul_integral_sq_integral_tilted_gaussian {W : ℝ → ℝ → ℝ} {D' : ℝ}
    {L' : ℝ≥0} (hu : ∀ t x, |u t x| ≤ D) (hL : ∀ x, LipschitzWith L (u · x)) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) (hW : ∀ t x, |W t x| ≤ D')
    (hWL : ∀ x, LipschitzWith L' (W · x)) {γ γ' : ℝ → ℝ →ᵇ ℝ}
    (hγ1 : ∀ q ∈ Icc (0 : ℝ) 1, ‖γ q‖ ≤ 1)
    (hfix : ∀ q ∈ Icc (0 : ℝ) 1, ∀ x, γ q x = tiltedFieldOperator μ
      ν (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u (γ q) x)
    (hγ' : ∀ q ∈ Icc (0 : ℝ) 1, ∀ x, γ' q x = tiltedFieldOperator μ
      ν (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α W (γ q) x) :
    ContinuousOn (fun q => α * ∫ z, (∫ ξ, γ' q (√q * z + √(1 - q) * ξ)
      ∂ν.tilted fun ξ => γ q (√q * z + √(1 - q) * ξ)) ^ 2 ∂μ)
      (Icc 0 1) := by
  have hc : ∀ p : ℝ × ℝ, Continuous fun q : ℝ => √q * p.1 + √(1 - q) * p.2 := fun p => by
    fun_prop
  have hm : ∀ q : ℝ, Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := fun q => by
    fun_prop
  have hD' : 0 ≤ D' := (abs_nonneg _).trans (hW 0 0)
  have hγc := continuousOn_tiltedFieldOperator_gaussian_fixedPoint hu hL hα hαD hγ1 hfix
  refine ContinuousOn.mul continuousOn_const fun q₀ hq₀ => ?_
  have hθt : ∀ p : ℝ × ℝ, Tendsto (fun q : ℝ => √q * p.1 + √(1 - q) * p.2)
      (𝓝[Icc 0 1] q₀) (𝓝 (√q₀ * p.1 + √(1 - q₀) * p.2)) := fun p =>
    ((hc p).tendsto q₀).mono_left nhdsWithin_le_nhds
  have hγ'c : ContinuousWithinAt γ' (Icc 0 1) q₀ := by
    rw [ContinuousWithinAt, BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    have h := tendstoUniformly_tiltedFieldOperator_of_tendsto (μ := μ)
      (ν := ν) hW hWL hα (Eventually.of_forall hm) (hm q₀) hθt (hγc q₀ hq₀)
    rw [Metric.tendstoUniformly_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε, self_mem_nhdsWithin] with q hq hq' y
    rw [hγ' q hq' y, hγ' q₀ hq₀ y]
    exact hq y
  have hB : ∀ q ∈ Icc (0 : ℝ) 1, ‖γ' q‖ ≤ α * D' := fun q hq =>
    (BoundedContinuousFunction.norm_le (mul_nonneg hα hD')).2 fun x => by
      rw [Real.norm_eq_abs, hγ' q hq x]
      exact abs_tiltedFieldOperator_le hα hW _ x
  exact tendsto_integral_sq_integral_tilted (μ := μ) (ν := ν)
    (Eventually.of_forall hm) (hm q₀) hθt (eventually_nhdsWithin_of_forall hγ1) (hγ1 q₀ hq₀)
    (eventually_nhdsWithin_of_forall hB) (hγc q₀ hq₀) hγ'c

/-- **Existence of a sup-norm continuous family of fixed points** (first paragraph of the proof
of Theorem 5.5.4).  If `4 e⁴ α D ≤ 1`, there are fixed points `γ q` of `U_{θ_q}`, `‖γ q‖ ≤ 1`
(Lemma 5.4.2), for all `q`, with `q ↦ γ q` continuous on `[0, 1]` in the sup norm. -/
theorem exists_continuousOn_tiltedFieldOperator_gaussian_fixedPoint (hu : ∀ t x, |u t x| ≤ D)
    (hL : ∀ x, LipschitzWith L (u · x)) (huc : ∀ t, Continuous (u t)) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) :
    ∃ γ : ℝ → ℝ →ᵇ ℝ, (∀ q, ‖γ q‖ ≤ 1) ∧ (∀ q x, γ q x = tiltedFieldOperator μ
      ν (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u (γ q) x) ∧
      ContinuousOn γ (Icc 0 1) := by
  have hm : ∀ q : ℝ, Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := fun q => by
    fun_prop
  choose γ hγ1 hγ _ using fun q : ℝ => exists_tiltedFieldOperator_fixedPoint
    (μ := μ) (ν := ν)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (hm q) hu
    (fun x => (hL x).continuous.measurable) huc hα hαD
  exact ⟨γ, hγ1, hγ, continuousOn_tiltedFieldOperator_gaussian_fixedPoint hu hL hα hαD
    (fun q _ => hγ1 q) (fun q _ => hγ q)⟩

end Gaussian

/-- A two-body potential is `D`-Lipschitz in its first argument, uniformly in the second:
`∂u/∂x = w` is bounded by `D`. -/
theorem PairPotential.lipschitzWith_fst {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (y : ℝ) : LipschitzWith D.toNNReal (fun t => u t y) := by
  have hd : ∀ t, HasDerivAt (fun t => u t y) (w t y) t := fun t => hu.hasDerivAt_fst t y
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact (hu.abs_partial_le t y).trans (Real.le_coe_toNNReal D)

/-- A two-body potential is continuous in its second argument. -/
theorem PairPotential.continuous_snd {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (t : ℝ) : Continuous (u t) :=
  (continuous_iff_continuousAt.2 fun p : ℝ × ℝ => (hu.hasFDerivAt p.1 p.2).continuousAt).comp
    (continuous_const.prodMk continuous_id)

/-- **Theorem 5.5.4, continuity of `q ↦ γ_q`, for a two-body potential.**  For
`PairPotential u w w₁ D` and `4 e⁴ α D ≤ 1` there are fixed points `γ q` of the operator of
Lemma 5.4.2 for `θ_q = √q z + √(1-q) ξ` (standard Gaussians), with `‖γ q‖ ≤ 1`, depending
continuously on `q ∈ [0, 1]` in the sup norm. -/
theorem PairPotential.exists_continuousOn_gaussian_fixedPoint {u w w₁ : ℝ → ℝ → ℝ} {D α : ℝ}
    (hu : PairPotential u w w₁ D) (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1) :
    ∃ γ : ℝ → ℝ →ᵇ ℝ, (∀ q, ‖γ q‖ ≤ 1) ∧ (∀ q x, γ q x = tiltedFieldOperator (gaussianReal 0 1)
      (gaussianReal 0 1) (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u (γ q) x) ∧
      ContinuousOn γ (Icc 0 1) :=
  exists_continuousOn_tiltedFieldOperator_gaussian_fixedPoint hu.abs_le hu.lipschitzWith_fst
    hu.continuous_snd hα hαD

end SpinGlasses
