/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ReplicaSymmetricBounds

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
private theorem tendsto_soft_gaussian_ratios {u : ℕ → ℝ → ℝ} {ε y c : ℕ → ℝ} {y₀ c₀ τ : ℝ}
    (hc₀ : 0 < c₀) (hmono : ∀ n, Monotone (u n)) (hu0 : ∀ n x, u n x ≤ 0)
    (huτ : ∀ n x, τ ≤ x → u n x = 0)
    (huε : ∀ n, Real.exp (u n (τ - ε n)) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 y₀)) (hc : Tendsto c atTop (𝓝 c₀)) :
    let v₀ : ℝ := (τ - y₀) / c₀
    Tendsto (fun n => (c n)⁻¹ * (∫ ξ, ξ * Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1))) atTop
      (𝓝 (c₀⁻¹ * mills v₀)) ∧
    Tendsto (fun n => (c n)⁻¹ ^ 2 *
        (∫ ξ, (ξ ^ 2 - 1) * Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1)) /
        (∫ ξ, Real.exp (u n (y n + c n * ξ)) ∂(gaussianReal 0 1))) atTop
      (𝓝 (c₀⁻¹ ^ 2 * (v₀ * mills v₀))) := by
  intro v₀
  have hL {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :=
    tendsto_integral_mul_exp_soft_potential hc₀ hmono hu0 huτ huε hε hy hc hg
  have hZ := hL (integrable_const (1 : ℝ))
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at hZ
  have hN1 := hL ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hN2 := hL (((memLp_id_gaussianReal 2).integrable_sq).sub (integrable_const (1 : ℝ)))
  simp only [id_eq, Pi.sub_apply, setIntegral_Ici_id_gaussianReal,
    setIntegral_Ici_sq_sub_one_gaussianReal] at hN1 hN2
  have hZpos := (measureReal_gaussianReal_Ici_pos v₀).ne'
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
    (hc : 0 < c) (y : ℝ) :
    let Z := ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
    let V := (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z
    let W := (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
      Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z
    |W| ≤ V ^ 2 + c⁻¹ ^ 2 := by
  intro Z V W
  have hum : Measurable u := hu1.continuous.measurable
  have hZ0 : 0 < Z := integral_exp_comp_add_gaussianReal_pos hum hu0 y c
  have hupper : W ≤ V ^ 2 :=
    integral_deriv_two_add_sq_mul_exp_div_le_sq huc hu1 hu2 hD hD₂ y c
  have hlower : -(c⁻¹ ^ 2) ≤ W := by
    dsimp only [W]
    rw [integral_deriv_two_add_sq_mul_exp_eq_inv_sq_mul hu1 hu2 hD hD₂ hc.ne' y, mul_div_assoc]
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
      rw [← integral_neg]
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
  obtain ⟨L, hL0, hL⟩ := exists_sq_mul_integral_deriv_mul_exp_div_le
  refine ⟨fun z => c₁⁻¹ ^ 2 * ((c₁⁻¹ * (|τ| + s * |z|)) ^ 2 + L) + c₁⁻¹ ^ 2, ?_,
    fun n hcn hσ0 hσ z => ?_⟩
  · have h : MemLp (fun z : ℝ => c₁⁻¹ * (|τ| + s * |z|)) 2 (gaussianReal 0 1) :=
      ((memLp_const |τ|).add ((memLp_id_gaussianReal 2).abs.const_mul s)).const_mul c₁⁻¹
    exact ((h.integrable_sq.add (integrable_const L)).const_mul _).add (integrable_const _)
  have hcn0 := hc₁.trans_le hcn
  have hinv := inv_anti₀ hc₁ hcn
  have hinv2 := pow_le_pow_left₀ (inv_pos.2 hcn0).le hinv 2
  have hV := hL (u n) (hu1 n)
    (monotone_of_deriv_nonneg (hu1 n) ((huc n).deriv_nonneg_of_forall_ge_eq (huτ n))) (hu0 n) τ
    (huτ n) (D n) (hD n) (c n) hcn0 (σ n * z)
  have hW := abs_W_le_sq_V_add_inv_sq (huc n) (hu0 n) (hu1 n) (hu2 n) (hD n) (hD₂ n) hcn0 (σ n * z)
  dsimp only at hW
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
  have hV' : V ^ 2 ≤ c₁⁻¹ ^ 2 * ((c₁⁻¹ * (|τ| + s * |z|)) ^ 2 + L) := by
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
    (hq_lim.sqrt.mul_const z) hc_lim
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

/-- **The bound on `r - r̄`:** if `q = (r + h²) s²`, where `r = α 𝔼 A(v)² / s` and
`v = (τ - √q z) / √s`, then `r - r̄ ≤ √(α / 2) s⁻¹` for `r̄ = α 𝔼 [v A(v)] / s`. -/
private theorem sub_le_sqrt_mul_inv_of_overlap_eq {α h τ q s : ℝ} (hα : 0 ≤ α) (hq : 0 ≤ q)
    (hs : 0 < s) (he : q / s ^ 2 = α * (∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt s) ^ 2
      ∂(gaussianReal 0 1)) / s + h ^ 2) :
    α * (∫ z, mills ((τ - Real.sqrt q * z) / Real.sqrt s) ^ 2 ∂(gaussianReal 0 1)) / s -
        α * (∫ z, (τ - Real.sqrt q * z) / Real.sqrt s *
          mills ((τ - Real.sqrt q * z) / Real.sqrt s) ∂(gaussianReal 0 1)) / s ≤
      Real.sqrt (α / 2) * s⁻¹ := by
  have hc := (Real.sqrt_pos.2 hs).ne'
  have e (z : ℝ) : (τ - Real.sqrt q * z) / Real.sqrt s =
      τ / Real.sqrt s + -Real.sqrt q / Real.sqrt s * z := by ring
  have hσ2 : (-Real.sqrt q / Real.sqrt s) ^ 2 = q / s := by
    rw [div_pow, neg_sq, Real.sq_sqrt hq, Real.sq_sqrt hs.le]
  simp only [e] at he ⊢
  set m := τ / Real.sqrt s
  set σ := -Real.sqrt q / Real.sqrt s
  have hσ : σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  have hi2 := (integrable_gaussianPDFReal_div_measureReal_Ici_comp m σ).2.2
  have hWA := (integral_add_mul_mul_gaussianPDFReal_div_measureReal_Ici_comp m σ m σ).1
  have hJ := integral_id_mul_gaussianPDFReal_div_measureReal_Ici_comp m σ
  rw [integral_sub hi2 hWA] at hJ
  have hle : ∫ z, (m + σ * z) * mills (m + σ * z) ∂(gaussianReal 0 1) ≤
      ∫ z, mills (m + σ * z) ^ 2 ∂(gaussianReal 0 1) := integral_mono hWA hi2 fun z =>
    sub_nonneg.1 (hasDerivAt_gaussianPDFReal_div_measureReal_Ici (m + σ * z) _ fun _ => rfl).2
  have hCS := neg_integral_id_mul_le_sqrt (memLp_id_gaussianReal' 2 (by simp))
    ((memLp_two_iff_integrable_sq (continuous_gaussianPDFReal_div_measureReal_Ici.comp
      (by fun_prop : Continuous fun z => m + σ * z)).aestronglyMeasurable).2 hi2)
    (ae_of_all _ fun z => gaussianPDFReal_div_measureReal_Ici_nonneg _)
  rw [integral_min_zero_sq_gaussianReal, Function.comp_def] at hCS
  have hpos : 0 < ∫ z, mills (m + σ * z) ^ 2 ∂(gaussianReal 0 1) := by
    have h0 (z : ℝ) : 0 < mills (m + σ * z) ^ 2 := pow_pos (div_pos
      (gaussianPDFReal_pos _ _ _ one_ne_zero) (measureReal_gaussianReal_Ici_pos _)) 2
    rw [integral_pos_iff_support_of_nonneg (fun z => (h0 z).le) hi2]
    exact measure_pos_of_superset (s := univ) (fun z _ => (h0 z).ne') (by simp)
  rw [hJ] at hCS
  generalize ∫ z, mills (m + σ * z) ^ 2 ∂(gaussianReal 0 1) = I at *
  generalize ∫ z, (m + σ * z) * mills (m + σ * z) ∂(gaussianReal 0 1) = J at *
  rw [← sub_div, ← mul_sub, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (inv_pos.2 hs).le
  -- `σ² (I - J)² ≤ I / 2` and `σ² ≥ α I`
  have h1 : σ ^ 2 * (I - J) ^ 2 ≤ 1 / 2 * I := by
    rw [← mul_pow, ← neg_sq, ← Real.sq_sqrt (by positivity : 0 ≤ 1 / 2 * I)]
    exact pow_le_pow_left₀ (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hσ (sub_nonneg.2 hle)))
      hCS 2
  have h2 : α * I ≤ σ ^ 2 := by
    rw [hσ2]
    have h3 : q / s = (α * I / s + h ^ 2) * s := by rw [← he]; field_simp
    rw [h3, add_mul, div_mul_cancel₀ _ hs.ne']
    exact le_add_of_nonneg_right (by positivity)
  have h4 : α * (I - J) ^ 2 ≤ 1 / 2 := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc _ = α * I * (I - J) ^ 2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
  rw [mul_pow, sq α, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h4 hα).trans_eq (by ring)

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
  set α₁ : ℝ := max α₀ 1
  have hα₁2 : α₁ < 2 := max_lt hα₀ one_lt_two
  have hα₁0 : 0 < α₁ := one_pos.trans_le (le_max_right _ _)
  obtain ⟨a, δ, ha0, haα, hδ0, hδ⟩ := exists_slope_lt_inv_and_threshold hα₁0 hα₁2
  set Q : ℝ := max ((τ / δ) ^ 2 + 1)
    ((h₀ ^ 2 / (2 * κ₀) ^ 2 + α₁ * 2 / (2 * κ₀)) / (1 - a * α₁))
  set C₁ : ℝ := 2 * κ₁ / (1 - Real.sqrt (α₁ / 2))
  refine ⟨max (Q + (2 * κ₀)⁻¹) C₁, fun α κ h q₀ ρ₀ hα0 hα hκ hκ1 hh hq₀ hqρ₀ hcq hcρ => ?_⟩
  have hαα₁ : α ≤ α₁ := hα.trans (le_max_left _ _)
  set s : ℝ := ρ₀ - q₀
  have hs0 : 0 < s := sub_pos.2 hqρ₀
  obtain ⟨hqs, hs_inv⟩ := (shcherbinaTirozziHardFunctional_critical_iff hq₀ hqρ₀).1 ⟨hcq, hcρ⟩
  have hdiff_le := sub_le_sqrt_mul_inv_of_overlap_eq hα0 hq₀ hs0 hqs
  have hrr : α * (∫ z, (τ - Real.sqrt q₀ * z) / Real.sqrt s *
      mills ((τ - Real.sqrt q₀ * z) / Real.sqrt s) ∂(gaussianReal 0 1)) / s ≤
        α * (∫ z, mills ((τ - Real.sqrt q₀ * z) / Real.sqrt s) ^ 2 ∂(gaussianReal 0 1)) / s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_mul_mills_le_integral_sq τ q₀ s) hα0) hs0.le
  set r := α * (∫ z, mills ((τ - Real.sqrt q₀ * z) / Real.sqrt s) ^ 2 ∂(gaussianReal 0 1)) / s
  have hsκ : s ≤ (2 * κ₀)⁻¹ := by
    rw [← inv_inv s, hs_inv]
    exact inv_anti₀ (by positivity) (by linarith)
  have hqQ : q₀ ≤ Q := by
    refine q_le_of_replicaSymmetric_equation (r := r)
      (V := fun y => (Real.sqrt s)⁻¹ * mills ((τ - y) / Real.sqrt s)) hα0 hαα₁ hα₁0 ha0.le haα hδ0
      hδ hτ zero_le_two (Real.sqrt_pos.2 hs0) (Real.sq_sqrt hs0.le) hs0 hsκ hh hq₀
      ((div_eq_iff (pow_ne_zero 2 hs0.ne')).1 hqs) (fun y => ?_) ?_
    · rw [mul_inv_cancel_left₀ (Real.sqrt_pos.2 hs0).ne']
      exact sq_gaussianPDFReal_div_measureReal_Ici_le _
    · simp only [mul_pow, inv_pow, Real.sq_sqrt hs0.le, integral_const_mul, r]
      ring
  have hs_inv_le : s⁻¹ ≤ C₁ := by
    have hsq2 : Real.sqrt (α₁ / 2) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]; linarith
    have h1 : Real.sqrt (α / 2) * s⁻¹ ≤ Real.sqrt (α₁ / 2) * s⁻¹ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (inv_nonneg.2 hs0.le)
    rw [le_div_iff₀ (sub_pos.2 hsq2), mul_sub, mul_one, mul_comm s⁻¹]
    linarith
  have hρq : ρ₀ = q₀ + s := by dsimp only [s]; ring
  exact ⟨hqQ.trans ((le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)),
    hρq ▸ (add_le_add hqQ hsκ).trans (le_max_left _ _),
    hs_inv_le.trans (le_max_right _ _)⟩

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
  by_contra hcon
  push Not at hcon
  -- Choose a sequence of counterexamples with `ε_n = 1 / (n + 1)`
  have hseq : ∀ n : ℕ, ∃ (α κ h q ρ r rBar q₀ ρ₀ : ℝ) (u : ℝ → ℝ) (D D₂ : ℝ),
      0 ≤ α ∧ α ≤ α₀ ∧ κ₀ ≤ κ ∧ κ ≤ κ₁ ∧ |h| ≤ h₀ ∧
      ConcaveOn ℝ univ u ∧ (∀ x, τ ≤ x → u x = 0) ∧
      Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
      (∀ x, |deriv u x| ≤ D) ∧ (∀ x, |deriv (deriv u) x| ≤ D₂) ∧
      Real.exp (u (τ - ((n : ℝ) + 1)⁻¹)) ≤ ((n : ℝ) + 1)⁻¹ ∧
      r = shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) ∧
      rBar = shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) ∧
      ρ = (2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 ∧
      q = (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 ∧
      0 ≤ q₀ ∧ q₀ < ρ₀ ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ ∧
      (ε < |q - q₀| ∨ ε < |ρ - ρ₀|) := fun n => by
    obtain ⟨α, κ, h, q, ρ, r, rBar, q₀, ρ₀, u, D, D₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hbad⟩ :=
      hcon ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨α, κ, h, q, ρ, r, rBar, q₀, ρ₀, u, D, D₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, by
        by_contra hok; push Not at hok; linarith [hbad hok.1]⟩
  choose α κ h q ρ r rBar q₀ ρ₀ u D D₂ hα0 hα1 hκ0 hκ1 hh huc huτ hu1 hu2 hD hD₂
    huε hr_eq hrBar_eq hρ_eq hq_eq hq₀0 hq₀ρ₀ hcq₀ hcρ₀ hbad using hseq
  have hu0 : ∀ n x, u n x ≤ 0 := fun n x => (huc n).le_of_forall_ge_eq (huτ n) x
  -- Apply Proposition 3.3.3 to get uniform bounds on `(q n, ρ n, (ρ n - q n)⁻¹)`
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozzi_replicaSymmetric_equations κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  have hbd : ∀ n, 0 ≤ q n ∧ q n < ρ n ∧ q n ≤ C ∧ ρ n ≤ C ∧ (ρ n - q n)⁻¹ ≤ C := fun n => by
    obtain ⟨a, b, c, d, e⟩ := hC (α n) (κ n) (h n) (q n) (ρ n) (r n) (rBar n) (u n) (D n) (D₂ n)
      (hα0 n) (hα1 n) (hκ0 n) (hh n) (huc n) (huτ n) (hu1 n) (hu2 n) (hD n) (hD₂ n)
      (hr_eq n) (hrBar_eq n) (hρ_eq n) (hq_eq n)
    exact ⟨a, b, c, d, e (hκ1 n)⟩
  -- Uniform bounds for the hard critical points `(q₀ n, ρ₀ n)`
  obtain ⟨C₀, hC₀⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  have hbd₀ : ∀ n, q₀ n ≤ C₀ ∧ ρ₀ n ≤ C₀ ∧ (ρ₀ n - q₀ n)⁻¹ ≤ C₀ := fun n =>
    hC₀ (α n) (κ n) (h n) (q₀ n) (ρ₀ n) (hα0 n) (hα1 n) (hκ0 n) (hκ1 n) (hh n) (hq₀0 n) (hq₀ρ₀ n)
      (hcq₀ n) (hcρ₀ n)
  -- Extract a converging subsequence in the compact 7-tuple box
  set K_box : Set ((ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (Icc 0 α₀ ×ˢ (Icc κ₀ κ₁ ×ˢ Icc (-h₀) h₀)) ×ˢ
      ((Icc 0 C ×ˢ Icc 0 C) ×ˢ (Icc 0 C₀ ×ˢ Icc 0 C₀))
  have hK_comp : IsCompact K_box :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have hmem : ∀ n, ((α n, κ n, h n), ((q n, ρ n), (q₀ n, ρ₀ n))) ∈ K_box := fun n =>
    ⟨⟨⟨hα0 n, hα1 n⟩, ⟨hκ0 n, hκ1 n⟩, abs_le.1 (hh n)⟩,
      ⟨⟨⟨(hbd n).1, (hbd n).2.2.1⟩, ⟨(hbd n).1.trans (hbd n).2.1.le, (hbd n).2.2.2.1⟩⟩,
        ⟨⟨hq₀0 n, (hbd₀ n).1⟩, ⟨(hq₀0 n).trans (hq₀ρ₀ n).le, (hbd₀ n).2.1⟩⟩⟩⟩
  obtain ⟨⟨⟨α_lim, κ_lim, h_lim⟩, ⟨⟨q_lim, ρ_lim⟩, ⟨q₀_lim, ρ₀_lim⟩⟩⟩, hlim_mem, φ, hφ_mono,
      hφ_lim⟩ := hK_comp.tendsto_subseq hmem
  have hα_l : Tendsto (α ∘ φ) atTop (𝓝 α_lim) :=
    (continuous_fst.comp continuous_fst |>.tendsto _).comp hφ_lim
  have hκ_l : Tendsto (κ ∘ φ) atTop (𝓝 κ_lim) :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst) |>.tendsto _).comp hφ_lim
  have hh_l : Tendsto (h ∘ φ) atTop (𝓝 h_lim) :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst) |>.tendsto _).comp hφ_lim
  have hq_l : Tendsto (q ∘ φ) atTop (𝓝 q_lim) :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd) |>.tendsto _).comp hφ_lim
  have hρ_l : Tendsto (ρ ∘ φ) atTop (𝓝 ρ_lim) :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd) |>.tendsto _).comp hφ_lim
  have hq₀_l : Tendsto (q₀ ∘ φ) atTop (𝓝 q₀_lim) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hφ_lim
  have hρ₀_l : Tendsto (ρ₀ ∘ φ) atTop (𝓝 ρ₀_lim) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hφ_lim
  -- Strict gaps `q_lim < ρ_lim` and `q₀_lim < ρ₀_lim`
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.2 (sub_pos.2 (hbd 0).2.1)) (hbd 0).2.2.2.2
  have hgap_lim : C⁻¹ ≤ ρ_lim - q_lim := by
    refine ge_of_tendsto (hρ_l.sub hq_l) (Eventually.of_forall fun k => ?_)
    change C⁻¹ ≤ ρ (φ k) - q (φ k)
    have h1 := (hbd (φ k)).2.2.2.2
    have h2 : 0 < ρ (φ k) - q (φ k) := sub_pos.2 (hbd (φ k)).2.1
    rw [← inv_inv (ρ (φ k) - q (φ k))]
    exact inv_anti₀ (inv_pos.2 h2) h1
  have hqρ_lim : q_lim < ρ_lim := by linarith [inv_pos.2 hC_pos]
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (inv_pos.2 (sub_pos.2 (hq₀ρ₀ 0))) (hbd₀ 0).2.2
  have hgap₀_lim : C₀⁻¹ ≤ ρ₀_lim - q₀_lim := by
    refine ge_of_tendsto (hρ₀_l.sub hq₀_l) (Eventually.of_forall fun k => ?_)
    change C₀⁻¹ ≤ ρ₀ (φ k) - q₀ (φ k)
    have h1 := (hbd₀ (φ k)).2.2
    have h2 : 0 < ρ₀ (φ k) - q₀ (φ k) := sub_pos.2 (hq₀ρ₀ (φ k))
    rw [← inv_inv (ρ₀ (φ k) - q₀ (φ k))]
    exact inv_anti₀ (inv_pos.2 h2) h1
  have hqρ₀_lim : q₀_lim < ρ₀_lim := by linarith [inv_pos.2 hC₀_pos]
  have hε_l : Tendsto (fun k => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.comp hφ_mono.tendsto_atTop
  -- Both `(q_lim, ρ_lim)` and `(q₀_lim, ρ₀_lim)` are hard critical points at
  -- `(α_lim, κ_lim, h_lim)`
  have hα_lim0 : 0 ≤ α_lim := hlim_mem.1.1.1
  have hq_lim0 : 0 ≤ q_lim := hlim_mem.2.1.1.1
  have hq₀_lim0 : 0 ≤ q₀_lim := hlim_mem.2.2.1.1
  obtain ⟨hcq_lim, hcρ_lim⟩ := isCritical_shcherbinaTirozziHardFunctional_of_tendsto_soft
    hqρ_lim
    (fun k => hα0 (φ k)) (fun k => huc (φ k)) (fun k => hu0 (φ k)) (fun k => huτ (φ k))
    (fun k => hu1 (φ k)) (fun k => hu2 (φ k)) (fun k => hD (φ k)) (fun k => hD₂ (φ k))
    (fun k => huε (φ k)) hε_l hα_l hκ_l hh_l hq_l hρ_l
    (fun k => hr_eq (φ k)) (fun k => hrBar_eq (φ k))
    (fun k => hρ_eq (φ k)) (fun k => hq_eq (φ k))
  obtain ⟨hcq₀_lim, hcρ₀_lim⟩ := isCritical_shcherbinaTirozziHardFunctional_of_tendsto_hard
    hq₀_lim0 hqρ₀_lim (fun k => hq₀0 (φ k)) (fun k => hq₀ρ₀ (φ k))
    hα_l hκ_l hh_l hq₀_l hρ₀_l (fun k => hcq₀ (φ k)) (fun k => hcρ₀ (φ k))
  -- By uniqueness (Theorem 3.3.1), `q_lim = q₀_lim` and `ρ_lim = ρ₀_lim`
  obtain ⟨hq_eq_lim, hρ_eq_lim⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero
    κ_lim h_lim hα_lim0 hτ hq_lim0 hqρ_lim hq₀_lim0 hqρ₀_lim
    hcq_lim hcρ_lim hcq₀_lim hcρ₀_lim
  -- Contradiction with `ε < |q (φ k) - q₀ (φ k)| ∨ ε < |ρ (φ k) - ρ₀ (φ k)|`
  have hq_diff : Tendsto (fun k => |q (φ k) - q₀ (φ k)|) atTop (𝓝 0) := by
    have h := (hq_l.sub hq₀_l).abs
    rwa [hq_eq_lim, sub_self, abs_zero] at h
  have hρ_diff : Tendsto (fun k => |ρ (φ k) - ρ₀ (φ k)|) atTop (𝓝 0) := by
    have h := (hρ_l.sub hρ₀_l).abs
    rwa [hρ_eq_lim, sub_self, abs_zero] at h
  have hev : ∀ᶠ k in atTop, |q (φ k) - q₀ (φ k)| < ε ∧ |ρ (φ k) - ρ₀ (φ k)| < ε :=
    (hq_diff.eventually (Iio_mem_nhds hε)).and (hρ_diff.eventually (Iio_mem_nhds hε))
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  rcases hbad (φ k) with hb | hb <;> linarith

/-- The pair in the zero-load evaluation satisfies the critical equations. -/
theorem shcherbinaTirozziHardFunctional_critical_zero_load {κ : ℝ} (hκ : 0 < κ) (h τ : ℝ) :
    let q := h ^ 2 / (4 * κ ^ 2)
    let ρ := (2 * κ)⁻¹ + q
    HasDerivWithinAt (fun a => shcherbinaTirozziHardFunctional 0 κ h τ a ρ) 0 (Ici 0) q ∧
      HasDerivAt (fun a => shcherbinaTirozziHardFunctional 0 κ h τ q a) 0 ρ := by
  intro q ρ
  have hgap : ρ - q = (2 * κ)⁻¹ := add_sub_cancel_right _ _
  have hqρ : q < ρ := sub_pos.1 (hgap ▸ inv_pos.2 (by positivity))
  refine (shcherbinaTirozziHardFunctional_critical_iff (by positivity) hqρ).2 ?_
  rw [hgap]
  simp only [zero_mul, zero_div, zero_add, add_zero, sub_zero, inv_inv, and_true, q]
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
  obtain ⟨hQ, hQρ, -, hval⟩ := shcherbinaTirozziHardFunctional_zero_load hκ h τ
  obtain ⟨hQc, hRc⟩ := shcherbinaTirozziHardFunctional_critical_zero_load hκ h τ
  obtain ⟨rfl, rfl⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h
    (α := 0) le_rfl hτ hq hqρ hQ hQρ hcq hcρ hQc hRc
  rw [hval]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_zero
      (N := N + 1) (by omega) hκ h u).2

end SpinGlasses
