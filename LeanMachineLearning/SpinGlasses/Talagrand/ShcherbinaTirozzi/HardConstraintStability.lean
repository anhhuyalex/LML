/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ReplicaSymmetricBounds
import LeanMachineLearning.ForMathlib.Topology.SequentialLimitsOnCompact
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailOverlapDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSFreeEnergyEnvelope

/-!
# The Shcherbina--Tirozzi model: soft-to-hard stability of RS solutions (Corollary 3.3.4)

Let `0 < κ₀ ≤ κ₁`, `α₀ < 2`, `h₀ ≥ 0`, `τ ≥ 0`. Consider concave smooth potentials `u ≤ 0`
vanishing on `[τ, ∞)` with `exp (u (τ - ε')) ≤ ε'`, and solutions `(q, ρ)` of the soft
replica-symmetric equations (3.69), (3.76), (3.77) for `0 ≤ α ≤ α₀`, `κ₀ ≤ κ ≤ κ₁`, `|h| ≤ h₀`.

This file proves **Talagrand, Corollary 3.3.4** (conditional on the existence of the unique hard
solution `(q₀, ρ₀)` of Theorem 3.3.1): for every `ε > 0`, there is `ε' > 0` such that any soft
solution `(q, ρ)` satisfies `|q - q₀| ≤ ε` and `|ρ - ρ₀| ≤ ε`.

The key analytic ingredient is that as `ε' → 0`, the soft Gaussian-smoothing ratios
`V_n(y) = 𝔼[u_n'(y + c_n ξ) e^{u_n}] / 𝔼[e^{u_n}] = c_n⁻¹ 𝔼[ξ e^{u_n}] / 𝔼[e^{u_n}]` and
`W_n(y) = c_n⁻² 𝔼[(ξ² - 1) e^{u_n}] / 𝔼[e^{u_n}]` converge to the hard inverse Mills ratio
expressions `c⁻¹ mills((τ - y) / c)` and `c⁻² ((τ - y)/c) mills((τ - y)/c)`.

## Main declarations

* `SpinGlasses.isCritical_shcherbinaTirozziHardFunctional_of_tendsto_soft`: along a converging
  sequence of parameters `(α_n, κ_n, h_n, q_n, ρ_n) → (α, κ, h, q, ρ)` with `0 ≤ q < ρ` and
  potentials `u_n` satisfying `exp (u_n (τ - ε_n)) ≤ ε_n → 0`, `(q, ρ)` is a critical point of
  `shcherbinaTirozziHardFunctional α κ h τ`.
* `SpinGlasses.exists_bound_of_shcherbinaTirozziHardFunctional_critical`: uniform a priori bounds
  `q₀, ρ₀, (ρ₀ - q₀)⁻¹ ≤ C` for hard RS critical points.
* `SpinGlasses.isCompact_setOf_shcherbinaTirozziHardFunctional_critical`: the hard critical points
  over a compact set of parameters form a compact set.
* `SpinGlasses.exists_soft_rs_close_to_hard`: Talagrand, Corollary 3.3.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

/-- Gaussian integration by parts for `V`: for `|u'| ≤ D` and `c ≠ 0`,
`∫ u'(y + c ξ) e^{u(y + c ξ)} dγ = c⁻¹ ∫ ξ e^{u(y + c ξ)} dγ`. -/
private theorem integral_deriv_mul_exp_eq_inv_mul_integral_id {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D) {c : ℝ} (hc : c ≠ 0)
    (y : ℝ) :
    ∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) =
      c⁻¹ * ∫ ξ, ξ * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
  rw [integral_id_mul_exp_comp_add_gaussianReal hu hD y c, inv_mul_cancel_left₀ hc]

/-- Second Gaussian integration by parts for `W`: for `|u'| ≤ D`, `|u''| ≤ D₂` and `c ≠ 0`,
`∫ (u'' + u'²)(y + c ξ) e^{u(y + c ξ)} dγ = c⁻² ∫ (ξ² - 1) e^{u(y + c ξ)} dγ`. -/
private theorem integral_deriv_two_add_sq_mul_exp_eq_inv_sq_mul {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {c : ℝ} (hc : c ≠ 0)
    (y : ℝ) :
    ∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
        Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) =
      c⁻¹ ^ 2 * ∫ ξ, (ξ ^ 2 - 1) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
  rw [integral_sq_sub_one_mul_exp_comp_add_gaussianReal hu hu2 hD hD₂ y c, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]

/-- Pointwise soft-to-hard convergence of `exp (u_n (y_n + c_n ξ))` to `1_{ξ ≥ (τ - y)/c}` for
every `ξ ≠ (τ - y)/c`, when `u_n ≤ 0` is monotone, vanishes on `[τ, ∞)`, and satisfies
`exp (u_n (τ - ε_n)) ≤ ε_n → 0`. -/
private theorem tendsto_exp_soft_potential {u : ℕ → ℝ → ℝ} {ε y c : ℕ → ℝ} {y₀ c₀ τ : ℝ}
    (hc₀ : 0 < c₀) (hmono : ∀ n, Monotone (u n))
    (huτ : ∀ n x, τ ≤ x → u n x = 0)
    (huε : ∀ n, Real.exp (u n (τ - ε n)) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 y₀)) (hc : Tendsto c atTop (𝓝 c₀))
    {ξ : ℝ} (hξ : ξ ≠ (τ - y₀) / c₀) :
    Tendsto (fun n => Real.exp (u n (y n + c n * ξ))) atTop
      (𝓝 ((Ici ((τ - y₀) / c₀)).indicator (fun _ => (1 : ℝ)) ξ)) := by
  have harg : Tendsto (fun n => y n + c n * ξ) atTop (𝓝 (y₀ + c₀ * ξ)) :=
    hy.add (hc.mul_const ξ)
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · -- `ξ < (τ - y₀) / c₀`, i.e., `y₀ + c₀ ξ < τ`
    have hlt' : y₀ + c₀ * ξ < τ := by
      rw [lt_div_iff₀ hc₀] at hlt; linarith
    rw [Set.indicator_of_notMem (by simpa using hlt)]
    have hev : ∀ᶠ n in atTop, y n + c n * ξ ≤ τ - ε n := by
      have hdiff : Tendsto (fun n => (τ - ε n) - (y n + c n * ξ)) atTop
          (𝓝 ((τ - 0) - (y₀ + c₀ * ξ))) := (tendsto_const_nhds.sub hε).sub harg
      filter_upwards [hdiff.eventually (Ioi_mem_nhds (a := 0) (by linarith))] with n hn
      linarith
    refine squeeze_zero' (Eventually.of_forall fun n => (Real.exp_pos _).le) ?_ hε
    filter_upwards [hev] with n hn
    exact (Real.exp_le_exp.2 (hmono n hn)).trans (huε n)
  · -- `ξ > (τ - y₀) / c₀`, i.e., `τ < y₀ + c₀ ξ`
    have hgt' : τ < y₀ + c₀ * ξ := by
      rw [div_lt_iff₀ hc₀] at hgt; linarith
    rw [Set.indicator_of_mem (by simpa using hgt.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [harg.eventually (Ioi_mem_nhds hgt')] with n hn
    rw [huτ n _ hn.le, Real.exp_zero]

/-- Soft-to-hard limit of the Gaussian averages with an integrable weight `g`: along the potentials
of `tendsto_exp_soft_potential`, `𝔼 [g ξ e^{u_n}] → 𝔼 [g ξ; ξ ≥ (τ - y₀) / c₀]`. -/
private theorem tendsto_integral_mul_exp_soft_potential {u : ℕ → ℝ → ℝ} {ε y c : ℕ → ℝ}
    {y₀ c₀ τ : ℝ} (hc₀ : 0 < c₀) (hmono : ∀ n, Monotone (u n)) (hu0 : ∀ n x, u n x ≤ 0)
    (huτ : ∀ n x, τ ≤ x → u n x = 0) (huε : ∀ n, Real.exp (u n (τ - ε n)) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 y₀)) (hc : Tendsto c atTop (𝓝 c₀))
    {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
    Tendsto (fun n => ∫ ξ, g ξ * Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1)) atTop
      (𝓝 (∫ ξ in Ici ((τ - y₀) / c₀), g ξ ∂(gaussianReal 0 1))) := by
  rw [← integral_indicator measurableSet_Ici]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
    (fun n => hg.aestronglyMeasurable.mul
      ((hmono n).measurable.comp (by fun_prop)).exp.aestronglyMeasurable) hg.norm
    (fun n => ae_of_all _ fun ξ => ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (hu0 n _))
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) ((τ - y₀) / c₀)] with ξ hξ
    have h := (tendsto_exp_soft_potential hc₀ hmono huτ huε hε hy hc hξ).const_mul (g ξ)
    rwa [← indicator_mul_right, funext fun ξ => mul_one (g ξ)] at h

/-- **Soft-to-hard limit of the Gaussian-smoothing ratios:** along a sequence of monotone potentials
`u_n ≤ 0` vanishing on `[τ, ∞)` with `exp (u_n (τ - ε_n)) ≤ ε_n → 0`, if `y_n → y₀` and
`c_n → c₀ > 0`, then:
* `𝔼[e^{u_n}] → ℙ(ξ ≥ v₀)`,
* `c_n⁻¹ 𝔼[ξ e^{u_n}] / 𝔼[e^{u_n}] → c₀⁻¹ mills v₀`,
* `c_n⁻² 𝔼[(ξ² - 1) e^{u_n}] / 𝔼[e^{u_n}] → c₀⁻² v₀ mills v₀`,
where `v₀ = (τ - y₀) / c₀`. -/
private theorem tendsto_soft_gaussian_ratios {u : ℕ → ℝ → ℝ} {ε y c : ℕ → ℝ}
    {y₀ c₀ τ v₀ : ℝ} (hc₀ : 0 < c₀) (hmono : ∀ n, Monotone (u n)) (hu0 : ∀ n x, u n x ≤ 0)
    (huτ : ∀ n x, τ ≤ x → u n x = 0)
    (huε : ∀ n, Real.exp (u n (τ - ε n)) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 y₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (hv₀ : v₀ = (τ - y₀) / c₀) :
    Tendsto (fun n => (c n)⁻¹ * (∫ ξ, ξ * Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1))) atTop
      (𝓝 (c₀⁻¹ * mills v₀)) ∧
    Tendsto (fun n => (c n)⁻¹ ^ 2 *
        (∫ ξ, (ξ ^ 2 - 1) * Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1))) atTop
      (𝓝 (c₀⁻¹ ^ 2 * (v₀ * mills v₀))) := by
  subst hv₀
  have hL {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :=
    tendsto_integral_mul_exp_soft_potential hc₀ hmono hu0 huτ huε hε hy hc hg
  have hZ := hL (integrable_const (1 : ℝ))
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at hZ
  have hN1 := hL ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hN2 := hL (((memLp_id_gaussianReal 2).integrable_sq).sub (integrable_const (1 : ℝ)))
  simp only [id_eq, Pi.sub_apply, setIntegral_Ici_id_gaussianReal,
    setIntegral_Ici_sq_sub_one_gaussianReal] at hN1 hN2
  have hZpos := (measureReal_gaussianReal_Ici_pos ((τ - y₀) / c₀)).ne'
  have hci := hc.inv₀ hc₀.ne'
  simp only [mul_div_assoc] at *
  refine ⟨hci.mul (hN1.div hZ hZpos), (hci.pow 2).mul ?_⟩
  rw [← mul_div_assoc]
  exact hN2.div hZ hZpos

/-- **Pointwise bound on `|W_n|` from `|V_n|` and `W_n ≤ V_n²`:** for concave `u ≤ 0` with bounded
first two derivatives, `W_n(y) ≤ V_n(y)²` and `W_n(y) ≥ -c⁻²` (from `ξ² - 1 ≥ -1`), so
`|W_n(y)| ≤ V_n(y)² + c⁻²`. -/
private theorem abs_W_le_sq_V_add_inv_sq {u : ℝ → ℝ} (huc : ConcaveOn ℝ univ u)
    (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    {D D₂ c : ℝ} (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hc : 0 < c) (y : ℝ) {Z V W : ℝ} (hZ : Z = ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1))
    (hV : V = (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z)
    (hW : W = (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
      Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z) :
    |W| ≤ V ^ 2 + c⁻¹ ^ 2 := by
  have hum : Measurable u := hu1.continuous.measurable
  have hZ0 : 0 < Z := hZ ▸ integral_exp_comp_add_gaussianReal_pos hum hu0 y c
  have hupper : W ≤ V ^ 2 := by
    rw [hW, hV, hZ]
    exact integral_deriv_two_add_sq_mul_exp_div_le_sq huc hu1 hu2 hD hD₂ y c
  have hlower : -(c⁻¹ ^ 2) ≤ W := by
    rw [hW, integral_deriv_two_add_sq_mul_exp_eq_inv_sq_mul hu1 hu2 hD hD₂ hc.ne' y,
      mul_div_assoc]
    have hge : -Z ≤ ∫ ξ, (ξ ^ 2 - 1) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1) := by
      have hexp_i : Integrable (fun ξ => Real.exp (u (y + c * ξ))) (gaussianReal 0 1) :=
        integrable_exp_comp_add_gaussianReal hum hu0 y c
      have hnum_i : Integrable (fun ξ => (ξ ^ 2 - 1) * Real.exp (u (y + c * ξ)))
          (gaussianReal 0 1) := by
        have hdom : Integrable (fun ξ : ℝ => ξ ^ 2 + 1) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal 2).integrable_sq).add (integrable_const 1)
        refine hdom.mono' (((measurable_id.pow_const 2).sub measurable_const).mul
          (hum.comp (by fun_prop)).exp).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (hu0 _))).trans ?_
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
      rw [hZ, ← integral_neg]
      refine integral_mono hexp_i.neg hnum_i fun ξ => ?_
      have := Real.exp_pos (u (y + c * ξ))
      nlinarith [sq_nonneg ξ]
    have hdiv : -1 ≤ (∫ ξ, (ξ ^ 2 - 1) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z := by
      rw [le_div_iff₀ hZ0]; linarith
    have := mul_le_mul_of_nonneg_left hdiv (sq_nonneg c⁻¹)
    linarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg V, sq_nonneg c⁻¹]

/-- **Domination of the soft averages.** For smooth concave potentials `u_n ≤ 0` that vanish on
`[τ, ∞)`, standard deviations `s_n ≤ s` and smoothing scales `c_n ≥ c > 0`, the squares of the
ratios `V_n (s_n z)` and the ratios `W_n (s_n z)` have a common integrable bound. -/
private theorem exists_integrable_bound_soft_ratios {u : ℕ → ℝ → ℝ} {D D₂ σ c : ℕ → ℝ} {τ s c₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : 0 ≤ s) (huc : ∀ n, ConcaveOn ℝ univ (u n)) (hu0 : ∀ n x, u n x ≤ 0)
    (huτ : ∀ n x, τ ≤ x → u n x = 0) (hu1 : ∀ n, Differentiable ℝ (u n))
    (hu2 : ∀ n, Differentiable ℝ (deriv (u n))) (hD : ∀ n x, |deriv (u n) x| ≤ D n)
    (hD₂ : ∀ n x, |deriv (deriv (u n)) x| ≤ D₂ n) :
    ∃ B : ℝ → ℝ, Integrable B (gaussianReal 0 1) ∧ ∀ n, c₁ ≤ c n → 0 ≤ σ n → σ n ≤ s → ∀ z,
      ((∫ ξ, deriv (u n) (σ n * z + c n * ξ) * Real.exp (u n (σ n * z + c n * ξ))
        ∂(gaussianReal 0 1)) / ∫ ξ, Real.exp (u n (σ n * z + c n * ξ)) ∂(gaussianReal 0 1)) ^ 2 ≤
          B z ∧
      |(∫ ξ, (deriv (deriv (u n)) (σ n * z + c n * ξ) + deriv (u n) (σ n * z + c n * ξ) ^ 2) *
        Real.exp (u n (σ n * z + c n * ξ)) ∂(gaussianReal 0 1)) /
          ∫ ξ, Real.exp (u n (σ n * z + c n * ξ)) ∂(gaussianReal 0 1)| ≤ B z := by
  refine ⟨fun z => c₁⁻¹ ^ 2 * ((c₁⁻¹ * (|τ| + s * |z|)) ^ 2 + 2) + c₁⁻¹ ^ 2, ?_,
    fun n hcn hσ0 hσ z => ?_⟩
  · have h : MemLp (fun z : ℝ => c₁⁻¹ * (|τ| + s * |z|)) 2 (gaussianReal 0 1) :=
      ((memLp_const |τ|).add ((memLp_id_gaussianReal 2).abs.const_mul s)).const_mul c₁⁻¹
    exact ((h.integrable_sq.add (integrable_const 2)).const_mul _).add (integrable_const _)
  have hcn0 := hc₁.trans_le hcn
  have hinv := inv_anti₀ hc₁ hcn
  have hinv2 := pow_le_pow_left₀ (inv_pos.2 hcn0).le hinv 2
  have hV := sq_mul_integral_deriv_mul_exp_div_le (hu1 n)
    ((huc n).monotone_of_forall_ge_eq (huτ n)) (huτ n) (hD n) hcn0 (σ n * z)
  have hW := abs_W_le_sq_V_add_inv_sq (huc n) (hu0 n) (hu1 n) (hu2 n) (hD n) (hD₂ n) hcn0 (σ n * z)
    rfl rfl rfl
  set V := (∫ ξ, deriv (u n) (σ n * z + c n * ξ) * Real.exp (u n (σ n * z + c n * ξ))
    ∂(gaussianReal 0 1)) / ∫ ξ, Real.exp (u n (σ n * z + c n * ξ)) ∂(gaussianReal 0 1)
  have hmax : max ((τ - σ n * z) / c n) 0 ≤ c₁⁻¹ * (|τ| + s * |z|) := by
    refine max_le ?_ (by positivity)
    have h1 : τ - σ n * z ≤ |τ| + s * |z| := by
      refine (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add le_rfl ?_))
      rw [abs_mul, abs_of_nonneg hσ0]
      exact mul_le_mul_of_nonneg_right hσ (abs_nonneg z)
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hcn0).le).trans
      (mul_le_mul_of_nonneg_right hinv (by positivity))
  have hV' : V ^ 2 ≤ c₁⁻¹ ^ 2 * ((c₁⁻¹ * (|τ| + s * |z|)) ^ 2 + 2) := by
    rw [mul_div_assoc, mul_pow] at hV
    calc V ^ 2 = (c n)⁻¹ ^ 2 * (c n ^ 2 * V ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul hinv2 (hV.trans (add_le_add
        (pow_le_pow_left₀ (le_max_right _ _) hmax 2) le_rfl)) (by positivity) (by positivity)
  exact ⟨hV'.trans (le_add_of_nonneg_right (by positivity)), hW.trans (add_le_add hV' hinv2)⟩

/-- **Soft-to-hard limit of the parameters `r` and `r̄`** of (3.69). -/
private theorem tendsto_shcherbinaTirozziR_and_RBar {α q ρ : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    {D D₂ ε : ℕ → ℝ} {α₀ q₀ ρ₀ τ : ℝ} (hqρ₀ : q₀ < ρ₀)
    (huc : ∀ n, ConcaveOn ℝ univ (u n)) (hu0 : ∀ n x, u n x ≤ 0)
    (huτ : ∀ n x, τ ≤ x → u n x = 0) (hu1 : ∀ n, Differentiable ℝ (u n))
    (hu2 : ∀ n, Differentiable ℝ (deriv (u n))) (hD : ∀ n x, |deriv (u n) x| ≤ D n)
    (hD₂ : ∀ n x, |deriv (deriv (u n)) x| ≤ D₂ n)
    (huε : ∀ n, Real.exp (u n (τ - ε n)) ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hα_lim : Tendsto α atTop (𝓝 α₀)) (hq_lim : Tendsto q atTop (𝓝 q₀))
    (hρ_lim : Tendsto ρ atTop (𝓝 ρ₀)) :
    Tendsto (fun n => shcherbinaTirozziR (u n) (α n) (q n) (Real.sqrt (ρ n - q n))) atTop
      (𝓝 (α₀ * (∫ z, mills ((τ - Real.sqrt q₀ * z) / Real.sqrt (ρ₀ - q₀)) ^ 2
        ∂(gaussianReal 0 1)) / (ρ₀ - q₀))) ∧
    Tendsto (fun n => shcherbinaTirozziRBar (u n) (α n) (q n) (Real.sqrt (ρ n - q n))) atTop
      (𝓝 (α₀ * (∫ z, (τ - Real.sqrt q₀ * z) / Real.sqrt (ρ₀ - q₀) *
        mills ((τ - Real.sqrt q₀ * z) / Real.sqrt (ρ₀ - q₀)) ∂(gaussianReal 0 1)) /
          (ρ₀ - q₀))) := by
  have hs₀ := sub_pos.2 hqρ₀
  have hc₀ := Real.sqrt_pos.2 hs₀
  have hc_lim : Tendsto (fun n => Real.sqrt (ρ n - q n)) atTop (𝓝 (Real.sqrt (ρ₀ - q₀))) :=
    (hρ_lim.sub hq_lim).sqrt
  have hmono (n : ℕ) : Monotone (u n) :=
    monotone_of_deriv_nonneg (hu1 n) ((huc n).deriv_nonneg_of_forall_ge_eq (huτ n))
  obtain ⟨B, hB, hle⟩ := exists_integrable_bound_soft_ratios (σ := fun n => Real.sqrt (q n))
    (c := fun n => Real.sqrt (ρ n - q n)) (s := Real.sqrt q₀ + 1) (half_pos hc₀) (by positivity)
    huc hu0 huτ hu1 hu2 hD hD₂
  have hev := (hc_lim.eventually (Ici_mem_nhds (half_lt_self hc₀))).and
    (hq_lim.sqrt.eventually (Iic_mem_nhds (lt_add_one (Real.sqrt q₀))))
  have hinv : ((Real.sqrt (ρ₀ - q₀))⁻¹) ^ 2 = (ρ₀ - q₀)⁻¹ := by rw [inv_pow, Real.sq_sqrt hs₀.le]
  have hlim (z : ℝ) := tendsto_soft_gaussian_ratios hc₀ hmono hu0 huτ huε hε
    (hq_lim.sqrt.mul_const z) hc_lim rfl
  have hne : ∀ᶠ n in atTop, Real.sqrt (ρ n - q n) ≠ 0 := hc_lim.eventually_ne hc₀.ne'
  constructor
  · rw [mul_div_assoc, ← integral_div]
    refine hα_lim.mul (tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun n => ((measurable_integral_mul_exp_comp_add_div (hu1 n).continuous.measurable
        (measurable_deriv (u n)) (by fun_prop) _).pow_const 2).aestronglyMeasurable)
      (hev.mono fun n hn => ae_of_all _ fun z => ?_) hB (ae_of_all _ fun z => ?_))
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hle n hn.1 (Real.sqrt_nonneg _) hn.2 z).1
    · have h := (hlim z).1.pow 2
      rw [mul_pow, hinv, ← div_eq_inv_mul] at h
      refine h.congr' (hne.mono fun n hn => ?_)
      beta_reduce
      rw [integral_deriv_mul_exp_eq_inv_mul_integral_id (hu1 n) (hD n) hn]
  · rw [mul_div_assoc, ← integral_div]
    refine hα_lim.mul (tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun n => (measurable_integral_mul_exp_comp_add_div (hu1 n).continuous.measurable
        ((measurable_deriv (deriv (u n))).add ((measurable_deriv (u n)).pow_const 2))
        (by fun_prop) _).aestronglyMeasurable)
      (hev.mono fun n hn => ae_of_all _ (hle n hn.1 (Real.sqrt_nonneg _) hn.2 · |>.2)) hB
      (ae_of_all _ fun z => ?_))
    have h := (hlim z).2
    rw [hinv, ← div_eq_inv_mul] at h
    refine h.congr' (hne.mono fun n hn => ?_)
    beta_reduce
    rw [integral_deriv_two_add_sq_mul_exp_eq_inv_sq_mul (hu1 n) (hu2 n) (hD n) (hD₂ n) hn]

/-- **Soft-to-hard limit of the RS equations:** along a sequence of smooth concave potentials
`u_n ≤ 0` vanishing on `[τ, ∞)` with `exp (u_n (τ - ε_n)) ≤ ε_n → 0`, if
`(α_n, κ_n, h_n, q_n, ρ_n) → (α, κ, h, q, ρ)` with `0 ≤ α`, `0 < κ`, `0 ≤ q < ρ`, and each
`(q_n, ρ_n)` solves the soft RS equations (3.69), (3.76), (3.77) for `u_n`, then `(q, ρ)` is a
critical point of `shcherbinaTirozziHardFunctional α κ h τ` (one-sided in `q` at `q = 0`). -/
theorem isCritical_shcherbinaTirozziHardFunctional_of_tendsto_soft
    {α κ h q ρ r rBar : ℕ → ℝ} {u : ℕ → ℝ → ℝ} {D D₂ ε : ℕ → ℝ}
    {α₀ κ₀ h₀ q₀ ρ₀ τ : ℝ} (hqρ₀ : q₀ < ρ₀)
    (hαn : ∀ n, 0 ≤ α n) (huc : ∀ n, ConcaveOn ℝ univ (u n)) (hu0 : ∀ n x, u n x ≤ 0)
    (huτ : ∀ n x, τ ≤ x → u n x = 0) (hu1 : ∀ n, Differentiable ℝ (u n))
    (hu2 : ∀ n, Differentiable ℝ (deriv (u n))) (hD : ∀ n x, |deriv (u n) x| ≤ D n)
    (hD₂ : ∀ n x, |deriv (deriv (u n)) x| ≤ D₂ n)
    (huε : ∀ n, Real.exp (u n (τ - ε n)) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hα_lim : Tendsto α atTop (𝓝 α₀)) (hκ_lim : Tendsto κ atTop (𝓝 κ₀))
    (hh_lim : Tendsto h atTop (𝓝 h₀)) (hq_lim : Tendsto q atTop (𝓝 q₀))
    (hρ_lim : Tendsto ρ atTop (𝓝 ρ₀))
    (hr_eq : ∀ n, r n = shcherbinaTirozziR (u n) (α n) (q n) (Real.sqrt (ρ n - q n)))
    (hrBar_eq : ∀ n,
      rBar n = shcherbinaTirozziRBar (u n) (α n) (q n) (Real.sqrt (ρ n - q n)))
    (hρ_eq : ∀ n, ρ n = (2 * κ n + r n - rBar n)⁻¹ +
      (r n + h n ^ 2) / (2 * κ n + r n - rBar n) ^ 2)
    (hq_eq : ∀ n, q n = (r n + h n ^ 2) / (2 * κ n + r n - rBar n) ^ 2) :
    HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α₀ κ₀ h₀ τ q' ρ₀) 0 (Ici 0) q₀ ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α₀ κ₀ h₀ τ q₀ ρ') 0 ρ₀ := by
  have hgap := hρ_lim.sub hq_lim
  have hs₀ := sub_pos.2 hqρ₀
  have hq₀ : 0 ≤ q₀ := ge_of_tendsto' hq_lim fun n => by
    rw [hq_eq n, hr_eq n]
    exact div_nonneg (add_nonneg (mul_nonneg (hαn n) (integral_nonneg fun _ => sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨hr, hrBar⟩ := tendsto_shcherbinaTirozziR_and_RBar hqρ₀ huc hu0 huτ hu1 hu2 hD hD₂ huε hε
    hα_lim hq_lim hρ_lim
  replace hr := hr.congr fun n => (hr_eq n).symm
  replace hrBar := hrBar.congr fun n => (hrBar_eq n).symm
  have hd (n : ℕ) : (ρ n - q n)⁻¹ = 2 * κ n + r n - rBar n := by
    rw [← inv_inv (2 * κ n + r n - rBar n)]
    exact congrArg _ (by linarith only [hρ_eq n, hq_eq n])
  refine (shcherbinaTirozziHardFunctional_critical_iff hq₀ hqρ₀).2 ⟨?_, ?_⟩
  · refine tendsto_nhds_unique ((hq_lim.div (hgap.pow 2) (pow_ne_zero 2 hs₀.ne')).congr' ?_)
      (hr.add (hh_lim.pow 2))
    filter_upwards [hgap.eventually_ne hs₀.ne'] with n hn
    have h := hq_eq n
    rw [← hd n, inv_pow, div_inv_eq_mul] at h
    exact (div_eq_iff (pow_ne_zero 2 hn)).2 h
  · exact tendsto_nhds_unique ((hgap.inv₀ hs₀.ne').congr hd)
      (((hκ_lim.const_mul 2).add hr).sub hrBar)

/-- `𝔼 [v A(v)] ≤ 𝔼 A(v)²` at `v = (τ - √q z) / √s`, where `A` is the inverse Mills ratio. -/
private theorem integral_mul_mills_le_integral_sq (τ q s : ℝ) :
    ∫ z, (τ - Real.sqrt q * z) / Real.sqrt s * mills ((τ - Real.sqrt q * z) / Real.sqrt s)
        ∂(gaussianReal 0 1) ≤
      ∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt s) ^ 2 ∂(gaussianReal 0 1) := by
  have e (z : ℝ) : (τ - Real.sqrt q * z) / Real.sqrt s =
      τ / Real.sqrt s + -Real.sqrt q / Real.sqrt s * z := by ring
  simp only [e]
  exact integral_mono (integral_add_mul_mul_gaussianPDFReal_div_measureReal_Ici_comp _ _ _ _).1
    (integrable_gaussianPDFReal_div_measureReal_Ici_comp _ _).2.2 fun z =>
      sub_nonneg.1 (hasDerivAt_gaussianPDFReal_div_measureReal_Ici _ _ fun _ => rfl).2

/-- **Uniform a priori bounds for hard RS critical points:** for `0 < κ₀`, `α₀ < 2`, `τ ≥ 0`,
there is `C` (depending only on `κ₀, κ₁, α₀, h₀, τ`) such that every hard critical point
`0 ≤ q₀ < ρ₀` of `shcherbinaTirozziHardFunctional α κ h τ` with `0 ≤ α ≤ α₀`, `κ₀ ≤ κ ≤ κ₁`,
`|h| ≤ h₀` satisfies `q₀ ≤ C`, `ρ₀ ≤ C`, and `(ρ₀ - q₀)⁻¹ ≤ C`. -/
theorem exists_bound_of_shcherbinaTirozziHardFunctional_critical (κ₀ κ₁ α₀ h₀ τ : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, ∀ (α κ h q₀ ρ₀ : ℝ), 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
      q₀ ≤ C ∧ ρ₀ ≤ C ∧ (ρ₀ - q₀)⁻¹ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_of_replicaSymmetric_equations κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ
  refine ⟨C, fun α κ h q ρ hα0 hα hκ hκ1 hh hq hqρ hcq hcρ => ?_⟩
  have hs : 0 < ρ - q := sub_pos.2 hqρ
  obtain ⟨hqs, hs_inv⟩ := (shcherbinaTirozziHardFunctional_critical_iff hq hqρ).1 ⟨hcq, hcρ⟩
  rw [div_eq_iff (pow_ne_zero 2 hs.ne')] at hqs
  have hrr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (integral_mul_mills_le_integral_sq τ q (ρ - q)) hα0) hs.le
  set s := ρ - q
  generalize hr : α * (∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt s) ^ 2
    ∂(gaussianReal 0 1)) / s = r at hqs hs_inv hrr
  generalize hrBar : α * (∫ z, (τ - Real.sqrt q * z) / Real.sqrt s *
    mills ((τ - Real.sqrt q * z) / Real.sqrt s) ∂(gaussianReal 0 1)) / s = rBar at hs_inv hrr
  have hs2 : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have e (z : ℝ) : (τ - Real.sqrt q * z) / Real.sqrt s =
      τ / Real.sqrt s + -Real.sqrt q / Real.sqrt s * z := by ring
  -- `V' = W - V²` for `V y = A(v) / √s` and `W y = v A(v) / s` with `v = (τ - y) / √s`
  let V : ℝ → ℝ := fun y => (Real.sqrt s)⁻¹ * mills ((τ - y) / Real.sqrt s)
  let W : ℝ → ℝ := fun y => s⁻¹ * ((τ - y) / Real.sqrt s * mills ((τ - y) / Real.sqrt s))
  replace hr : r = α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1) := by
    simp only [← hr, V, mul_pow, hs2, integral_const_mul]
    ring
  replace hrBar : rBar = α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1) := by
    simp only [← hrBar, W, integral_const_mul]
    ring
  have hVd (y : ℝ) : HasDerivAt V (W y - V y ^ 2) y := by
    refine (((hasDerivAt_gaussianPDFReal_div_measureReal_Ici _ _ fun _ => rfl).1.comp y
      (((hasDerivAt_id y).const_sub τ).div_const _)).const_mul _).congr_deriv ?_
    simp only [V, W, mul_pow, id_eq, ← hs2]
    ring
  have hV2 : MemLp (fun z => V (Real.sqrt q * z)) 2 (gaussianReal 0 1) := by
    refine ((memLp_two_iff_integrable_sq (continuous_gaussianPDFReal_div_measureReal_Ici.comp
      (by fun_prop : Continuous fun z => (τ - Real.sqrt q * z) /
        Real.sqrt s)).aestronglyMeasurable).2 ?_).const_mul _
    simpa only [Function.comp_apply, e] using
      (integrable_gaussianPDFReal_div_measureReal_Ici_comp _ _).2.2
  have hWi : Integrable (fun z => W (Real.sqrt q * z)) (gaussianReal 0 1) := by
    simpa only [W, e] using
      (integral_add_mul_mul_gaussianPDFReal_div_measureReal_Ici_comp _ _ _ _).1.const_mul s⁻¹
  have hdiff := sub_le_sqrt_div_two_mul_inv (V := V) (W := W)
    (fun y => mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (gaussianPDFReal_div_measureReal_Ici_nonneg _)) hV2 hWi hVd hα0 hq hs hr hrBar
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg h)) (sq_nonneg _)).trans_eq
      hqs.symm)
  obtain ⟨h1, h2, h3⟩ := hC α κ h q s r rBar V hα0 hα hκ hh hs hqs hs_inv hrr hr (fun y => by
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.2 hs).ne']
    exact sq_gaussianPDFReal_div_measureReal_Ici_le _) hdiff
  exact ⟨h1, by rwa [add_sub_cancel] at h2, h3 hκ1⟩

/-- **Closedness of the hard RS critical set:** along a converging sequence
`(α_n, κ_n, h_n, q_n, ρ_n) → (α₀, κ₀, h₀, q₀, ρ₀)` with `0 ≤ q₀ < ρ₀`, if each `(q_n, ρ_n)` is a
hard critical point at `(α_n, κ_n, h_n)`, then `(q₀, ρ₀)` is a hard critical point at
`(α₀, κ₀, h₀)`. -/
theorem isCritical_shcherbinaTirozziHardFunctional_of_tendsto_hard
    {α κ h q ρ : ℕ → ℝ} {α₀ κ₀ h₀ q₀ ρ₀ τ : ℝ} (hq₀ : 0 ≤ q₀) (hqρ₀ : q₀ < ρ₀)
    (hqn : ∀ n, 0 ≤ q n) (hqρn : ∀ n, q n < ρ n)
    (hα_lim : Tendsto α atTop (𝓝 α₀)) (hκ_lim : Tendsto κ atTop (𝓝 κ₀))
    (hh_lim : Tendsto h atTop (𝓝 h₀)) (hq_lim : Tendsto q atTop (𝓝 q₀))
    (hρ_lim : Tendsto ρ atTop (𝓝 ρ₀))
    (hcq : ∀ n, HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional (α n) (κ n) (h n) τ q'
      (ρ n)) 0 (Ici 0) (q n))
    (hcρ : ∀ n, HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional (α n) (κ n) (h n) τ (q n)
      ρ') 0 (ρ n)) :
    HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α₀ κ₀ h₀ τ q' ρ₀) 0 (Ici 0) q₀ ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α₀ κ₀ h₀ τ q₀ ρ') 0 ρ₀ := by
  have hs₀ := (sub_pos.2 hqρ₀).ne'
  have hgap := hρ_lim.sub hq_lim
  have h (n : ℕ) := (shcherbinaTirozziHardFunctional_critical_iff (hqn n) (hqρn n)).1
    ⟨hcq n, hcρ n⟩
  have hmem : {p : ℝ × ℝ | p.1 < p.2} ∈ 𝓝 (q₀, ρ₀) :=
    (isOpen_lt continuous_fst continuous_snd).mem_nhds hqρ₀
  have hI := hα_lim.mul (((ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap
    (τ := fun _ => τ) continuousOn_const continuousOn_fst continuousOn_snd
      fun _ hp => hp).continuousAt hmem).tendsto.comp (hq_lim.prodMk_nhds hρ_lim)) |>.div hgap hs₀
  have hJ := hα_lim.mul (((ContinuousOn.integral_mul_gaussianPDFReal_div_measureReal_Ici_overlap
    (τ := fun _ => τ) continuousOn_const continuousOn_fst continuousOn_snd
      fun _ hp => hp).continuousAt hmem).tendsto.comp (hq_lim.prodMk_nhds hρ_lim)) |>.div hgap hs₀
  exact (shcherbinaTirozziHardFunctional_critical_iff hq₀ hqρ₀).2
    ⟨tendsto_nhds_unique ((hq_lim.div (hgap.pow 2) (pow_ne_zero 2 hs₀)).congr fun n => (h n).1)
      (hI.add (hh_lim.pow 2)), tendsto_nhds_unique ((hgap.inv₀ hs₀).congr fun n => (h n).2)
        (((hκ_lim.const_mul 2).add hI).sub hJ)⟩

/-- The pairs `0 ≤ q < ρ` with `q, ρ, (ρ - q)⁻¹ ≤ C` lie in a compact set of pairs `0 ≤ q < ρ`. -/
theorem exists_isCompact_forall_mem_of_inv_sub_le (C : ℝ) :
    ∃ T : Set (ℝ × ℝ), IsCompact T ∧ (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2) ∧
      ∀ q ρ : ℝ, 0 ≤ q → q < ρ → q ≤ C → ρ ≤ C → (ρ - q)⁻¹ ≤ C → (q, ρ) ∈ T := by
  refine ⟨(Icc 0 C ×ˢ Icc 0 C) ∩ {p | 1 ≤ C * (p.2 - p.1)},
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop)), fun p hp => ⟨hp.1.1.1, ?_⟩,
    fun q ρ hq hqρ hqC hρC hC => ⟨⟨⟨hq, hqC⟩, hq.trans hqρ.le, hρC⟩, ?_⟩⟩
  · exact sub_pos.1 (pos_of_mul_pos_right (one_pos.trans_le hp.2) (hp.1.1.1.trans hp.1.1.2))
  · exact (inv_le_iff_one_le_mul₀ (sub_pos.2 hqρ)).1 hC

/-- **The hard critical points over a compact set of parameters form a compact set.** The parameters
`(α, κ, h)` range over `[0, α₀] × [κ₀, κ₁] × [-h₀, h₀]` with `α₀ < 2` and `κ₀ > 0`, and the points
are the pairs `0 ≤ q < ρ` at which `shcherbinaTirozziHardFunctional α κ h τ` is critical. -/
theorem isCompact_setOf_shcherbinaTirozziHardFunctional_critical (κ₀ κ₁ α₀ h₀ τ : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    IsCompact {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | p.1 ∈ Icc 0 α₀ ×ˢ (Icc κ₀ κ₁ ×ˢ Icc (-h₀) h₀) ∧
      (0 ≤ p.2.1 ∧ p.2.1 < p.2.2) ∧
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional p.1.1 p.1.2.1 p.1.2.2 τ q p.2.2)
        0 (Ici 0) p.2.1 ∧
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional p.1.1 p.1.2.1 p.1.2.2 τ p.2.1 ρ)
        0 p.2.2} := by
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  obtain ⟨T, hT, hTlt, hmem⟩ := exists_isCompact_forall_mem_of_inv_sub_le C
  have hbox : IsCompact ((Icc 0 α₀ ×ˢ (Icc κ₀ κ₁ ×ˢ Icc (-h₀) h₀)) ×ˢ T) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod hT
  refine hbox.of_isClosed_subset (IsSeqClosed.isClosed fun x p hx hlim => ?_) ?_
  · have hp := hbox.isClosed.isSeqClosed (fun n => ⟨(hx n).1, ?_⟩) hlim
    · exact ⟨hp.1, hTlt _ hp.2, isCritical_shcherbinaTirozziHardFunctional_of_tendsto_hard
        (hTlt _ hp.2).1 (hTlt _ hp.2).2 (fun n => (hx n).2.1.1) (fun n => (hx n).2.1.2)
        hlim.fst_nhds.fst_nhds hlim.fst_nhds.snd_nhds.fst_nhds hlim.fst_nhds.snd_nhds.snd_nhds
        hlim.snd_nhds.fst_nhds hlim.snd_nhds.snd_nhds (fun n => (hx n).2.2.1)
        fun n => (hx n).2.2.2⟩
    · obtain ⟨⟨⟨a0, a1⟩, ⟨k0, k1⟩, hh⟩, ⟨h0, h1⟩, h2, h3⟩ := hx n
      obtain ⟨b1, b2, b3⟩ := hC _ _ _ _ _ a0 a1 k0 k1 (abs_le.2 hh) h0 h1 h2 h3
      exact hmem _ _ h0 h1 b1 b2 b3
  · rintro p ⟨⟨⟨a0, a1⟩, ⟨k0, k1⟩, hh⟩, ⟨h0, h1⟩, h2, h3⟩
    obtain ⟨b1, b2, b3⟩ := hC _ _ _ _ _ a0 a1 k0 k1 (abs_le.2 hh) h0 h1 h2 h3
    exact ⟨⟨⟨a0, a1⟩, ⟨k0, k1⟩, hh⟩, hmem _ _ h0 h1 b1 b2 b3⟩

/-- **Talagrand, Corollary 3.3.4:** given `0 < κ₀ ≤ κ₁`, `α₀ < 2`, `h₀ ≥ 0`, `τ ≥ 0` and `ε > 0`,
there exists `ε' > 0` such that whenever `u ≤ 0` is smooth and concave, vanishes on `[τ, ∞)` and
satisfies `exp (u (τ - ε')) ≤ ε'`, whenever `0 ≤ α ≤ α₀`, `κ₀ ≤ κ ≤ κ₁`, `|h| ≤ h₀`, and
`(q, ρ)` solves the soft RS equations for `u` while `(q₀, ρ₀)` is a hard RS critical point
(`0 ≤ q₀ < ρ₀`), one has `|q - q₀| ≤ ε` and `|ρ - ρ₀| ≤ ε`. -/
theorem exists_soft_rs_close_to_hard (κ₀ κ₁ α₀ h₀ τ ε : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ (α κ h q ρ r rBar q₀ ρ₀ : ℝ) (u : ℝ → ℝ) (D D₂ : ℝ),
      0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ConcaveOn ℝ univ u → (∀ x, τ ≤ x → u x = 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      Real.exp (u (τ - ε')) ≤ ε' →
      r = shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) →
      ρ = (2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 →
      q = (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 →
      0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
      |q - q₀| ≤ ε ∧ |ρ - ρ₀| ≤ ε := by
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozzi_replicaSymmetric_equations κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  obtain ⟨T, hT, hTlt, hmem⟩ := exists_isCompact_forall_mem_of_inv_sub_le C
  have hS := isCompact_setOf_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ
  set S := {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | _}
  -- `P ε' ((x, (q₀, ρ₀)), (q, ρ))`: a hard critical point and a soft solution for some `u`
  let P : ℝ → ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → Prop := fun ε' p => p.1 ∈ S ∧
    ∃ (r rBar : ℝ) (u : ℝ → ℝ) (D D₂ : ℝ), ConcaveOn ℝ univ u ∧ (∀ x, τ ≤ x → u x = 0) ∧
      Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
      (∀ x, |deriv u x| ≤ D) ∧ (∀ x, |deriv (deriv u) x| ≤ D₂) ∧ Real.exp (u (τ - ε')) ≤ ε' ∧
      r = shcherbinaTirozziR u p.1.1.1 p.2.1 (Real.sqrt (p.2.2 - p.2.1)) ∧
      rBar = shcherbinaTirozziRBar u p.1.1.1 p.2.1 (Real.sqrt (p.2.2 - p.2.1)) ∧
      p.2.2 = (2 * p.1.1.2.1 + r - rBar)⁻¹ +
        (r + p.1.1.2.2 ^ 2) / (2 * p.1.1.2.1 + r - rBar) ^ 2 ∧
      p.2.1 = (r + p.1.1.2.2 ^ 2) / (2 * p.1.1.2.1 + r - rBar) ^ 2
  have key := (hS.prod hT).eventually_forall_mem_of_tendsto (P := P) (l := 𝓝[>] (0 : ℝ))
    (U := {p | dist p.2 p.1.2 < ε}) (isOpen_lt (by fun_prop) continuous_const) (.of_forall ?_) ?_
  · obtain ⟨ε', hP, hε'⟩ := (key.and self_mem_nhdsWithin).exists
    refine ⟨ε', hε', fun α κ h q ρ r rBar q₀ ρ₀ u D D₂ hα0 hα1 hκ0 hκ1 hh huc huτ hu1 hu2 hD hD₂
      huε hr hrBar hρ hq hq₀ hqρ₀ hcq hcρ => ?_⟩
    have h1 : dist (q, ρ) (q₀, ρ₀) < ε := hP (((α, κ, h), (q₀, ρ₀)), (q, ρ))
      ⟨⟨⟨⟨hα0, hα1⟩, ⟨hκ0, hκ1⟩, abs_le.1 hh⟩, ⟨hq₀, hqρ₀⟩, hcq, hcρ⟩, r, rBar, u, D, D₂, huc, huτ,
        hu1, hu2, hD, hD₂, huε, hr, hrBar, hρ, hq⟩
    simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using h1.le
  · rintro ε' p ⟨hp, r, rBar, u, D, D₂, huc, huτ, hu1, hu2, hD, hD₂, -, hr, hrBar, hρ, hq⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC _ _ _ _ _ r rBar u D D₂ hp.1.1.1 hp.1.1.2 hp.1.2.1.1
      (abs_le.2 hp.1.2.2) huc huτ hu1 hu2 hD hD₂ hr hrBar hρ hq
    exact ⟨hp, hmem _ _ h1 h2 h3 h4 (h5 hp.1.2.1.2)⟩
  -- the limits of the soft solutions are hard critical points, which are unique
  · intro e x a ha he hP hx
    choose hxS r rBar u D D₂ huc huτ hu1 hu2 hD hD₂ huε hr hrBar hρ hq using hP
    have hx' := hx.fst_nhds.fst_nhds
    obtain ⟨h1, h2⟩ := isCritical_shcherbinaTirozziHardFunctional_of_tendsto_soft
      (hTlt _ ha.2).2 (fun n => (hxS n).1.1.1) huc (fun n => (huc n).le_of_forall_ge_eq (huτ n))
      huτ hu1 hu2 hD hD₂ huε (he.mono_right nhdsWithin_le_nhds) hx'.fst_nhds
      hx'.snd_nhds.fst_nhds hx'.snd_nhds.snd_nhds hx.snd_nhds.fst_nhds hx.snd_nhds.snd_nhds
      hr hrBar hρ hq
    obtain ⟨h5, h6⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero _ _
      ha.1.1.1.1 hτ (hTlt _ ha.2).1 (hTlt _ ha.2).2 ha.1.2.1.1 ha.1.2.1.2 h1 h2 ha.1.2.2.1
      ha.1.2.2.2
    rwa [mem_ofPred_eq, Prod.ext h5 h6, dist_self]

/-- The pair in the zero-load evaluation satisfies the critical equations. -/
theorem shcherbinaTirozziHardFunctional_critical_zero_load {κ : ℝ} (hκ : 0 < κ) (h τ : ℝ)
    {q ρ : ℝ} (hq : q = h ^ 2 / (4 * κ ^ 2)) (hρ : ρ = (2 * κ)⁻¹ + h ^ 2 / (4 * κ ^ 2)) :
    HasDerivWithinAt (fun a => shcherbinaTirozziHardFunctional 0 κ h τ a ρ) 0 (Ici 0) q ∧
      HasDerivAt (fun a => shcherbinaTirozziHardFunctional 0 κ h τ q a) 0 ρ := by
  have hgap : ρ - q = (2 * κ)⁻¹ := by rw [hq, hρ, add_sub_cancel_right]
  have hqρ : q < ρ := sub_pos.1 (hgap ▸ inv_pos.2 (by positivity))
  refine (shcherbinaTirozziHardFunctional_critical_iff (by rw [hq]; positivity) hqρ).2 ?_
  rw [hgap]
  simp only [zero_mul, zero_div, zero_add, add_zero, sub_zero, inv_inv, and_true, hq]
  field_simp
  ring

/-- With no constraint, the normalized quenched log partition equals the hard value at any
critical point, with the constant `log (2 e π) / 2`. -/
theorem inv_mul_integral_log_shcherbinaTirozzi_zero_load_eq {κ : ℝ} (hκ : 0 < κ) (h : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ → ℝ) (N : ℕ) {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ)
    (hcq : HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional 0 κ h τ q' ρ) 0 (Ici 0) q)
    (hcρ : HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional 0 κ h τ q ρ') 0 ρ) :
    ((N : ℝ) + 1)⁻¹ * (∫ d : (Fin 0 → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ),
        Real.log (∫ σ : EuclideanSpace ℝ (Fin (N + 1)),
          Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ))
          ∂(Measure.prod (Measure.pi fun _ : Fin 0 => Measure.pi fun _ : Fin (N + 1) =>
              gaussianReal 0 1)
            (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) =
      shcherbinaTirozziHardFunctional 0 κ h τ q ρ +
        Real.log (2 * Real.exp 1 * Real.pi) / 2 := by
  obtain ⟨hQ, hQρ, -, hval⟩ := shcherbinaTirozziHardFunctional_zero_load hκ h τ rfl rfl
  obtain ⟨hQc, hRc⟩ := shcherbinaTirozziHardFunctional_critical_zero_load hκ h τ rfl rfl
  obtain ⟨rfl, rfl⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h
    (α := 0) le_rfl hτ hq hqρ hQ hQρ hcq hcρ hQc hRc
  rw [hval]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_zero
      (N := N + 1) (by omega) hκ h u).2

end SpinGlasses
