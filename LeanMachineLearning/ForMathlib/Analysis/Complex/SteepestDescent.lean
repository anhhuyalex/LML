/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LaplaceMethod
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The saddle point method (steepest descent)

Krzakala--Zdeborová, Exercise 1.3. For a holomorphic exponent `f`, a curve `γ` along which
`Im f` is constant and an amplitude `h`, the integral `∫ h(z) exp (β f(z)) dz` is a Laplace
integral in the real exponent `Re f ∘ γ`, up to the constant phase.

* `Complex.eventually_eq_of_isLocalMax_re`, `eventually_eq_of_isLocalMin_re`: the real part of a
  holomorphic function has no nontrivial local extremum, so its critical points are saddles.
* `Complex.tendsto_setIntegral_mul_cexp_div_of_im_eq`: the sharp asymptotic along a path of
  constant phase.
* `Complex.hasDerivAt_deriv_comp_of_deriv_eq_zero`: at a critical point `z₀ = γ t₀` of `f`,
  `(f ∘ γ)'' = f''(z₀) γ'(t₀)²`.
-/

@[expose] public section

open Filter MeasureTheory Topology Asymptotics

namespace Complex

/-- **No local maximum of the real part** (Exercise 1.3, Part I (c)): a function holomorphic near
`z₀` whose real part has a local maximum at `z₀` is constant near `z₀`. -/
theorem eventually_eq_of_isLocalMax_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z₀ : E} (hf : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z)
    (hmax : IsLocalMax (fun z => (f z).re) z₀) : ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
  have hexp : ∀ᶠ z in 𝓝 z₀, cexp (f z) = cexp (f z₀) := by
    refine eventually_eq_of_isLocalMax_norm (hf.mono fun z hz => hz.cexp) ?_
    filter_upwards [hmax] with z hz
    simpa only [Function.comp_apply, norm_exp] using Real.exp_le_exp.2 hz
  have hcont : ContinuousAt f z₀ := hf.self_of_nhds.continuousAt
  filter_upwards [hexp, hcont (Metric.ball_mem_nhds (f z₀) Real.two_pi_pos)] with z hz hz'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hz
  have hn0 : n = 0 := by
    have h : ‖f z - f z₀‖ < 2 * Real.pi := by simpa [dist_eq_norm] using hz'
    rw [hn, add_sub_cancel_left] at h
    simp only [norm_mul, norm_intCast, norm_real, RCLike.norm_ofNat, norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le] at h
    have : |(n : ℝ)| < 1 := by
      by_contra hc
      exact absurd h (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc)))
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simpa [hn0] using hn

/-- **No local minimum of the real part** (Exercise 1.3, Part I (c)). -/
theorem eventually_eq_of_isLocalMin_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z₀ : E} (hf : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z)
    (hmin : IsLocalMin (fun z => (f z).re) z₀) : ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
  have h := eventually_eq_of_isLocalMax_re (f := fun z => -f z) (z₀ := z₀)
    (hf.mono fun z hz => hz.neg) (by simpa only [neg_re] using hmin.neg)
  simpa only [neg_inj] using h

/-- **Steepest descent** (Exercise 1.3, Parts II and III). Let the phase `Im F` be constant on
`s ∈ 𝓝 t₀`, and let the real exponent `u = Re F` have a non-degenerate, well separated maximum at
`t₀`, with `u'' < 0` in the sense of the second order expansion. Then
`∫ t in s, a t exp (β F t)` is asymptotically `a t₀ exp (β F t₀) √(2π / (β (-u'')))`. For
`F = f ∘ γ` and `a = (h ∘ γ) γ'` this is the contour integral of `h exp (β f)`. -/
theorem tendsto_setIntegral_mul_cexp_div_of_im_eq {s : Set ℝ} (hs : MeasurableSet s)
    {F a : ℝ → ℂ} {t₀ u'' β₀ : ℝ} (hFm : Measurable F)
    (ham : AEStronglyMeasurable a (volume.restrict s)) (hs_nhds : s ∈ 𝓝 t₀)
    (ha_cont : ContinuousAt a t₀) (hphase : ∀ t ∈ s, (F t).im = (F t₀).im)
    (hquad : (fun t : ℝ => (F t).re - (F t₀).re - (u'' / 2) * (t - t₀) ^ 2) =o[𝓝 t₀]
      fun t : ℝ => (t - t₀) ^ 2)
    (hu'' : u'' < 0)
    (hsep : ∀ U ∈ 𝓝 t₀, ∃ δ > 0, ∀ᵐ t ∂(volume.restrict s), t ∉ U → (F t).re ≤ (F t₀).re - δ)
    (hint : IntegrableOn (fun t => Real.exp (β₀ * (F t).re)) s)
    (hint_a : IntegrableOn (fun t => Real.exp (β₀ * (F t).re) • a t) s) :
    Tendsto (fun β : ℝ => (∫ t in s, a t * cexp (β * F t)) /
        (cexp (β * F t₀) * √(2 * Real.pi / (β * (-u''))))) atTop (𝓝 (a t₀)) := by
  have h := _root_.tendsto_setIntegral_exp_mul_smul_div_sqrt_atTop (f := fun t => (F t).re)
    (g := a) hs (measurable_re.comp hFm) ham hs_nhds ha_cont hquad hu'' hsep hint hint_a
  refine h.congr fun β => ?_
  set phase : ℂ := cexp (β * ((F t₀).im * I)) with hphase_def
  have hsplit : ∀ t ∈ s, cexp (β * F t) = phase * Real.exp (β * (F t).re) := fun t ht => by
    rw [ofReal_exp, hphase_def, ← exp_add, ← hphase t ht]
    congr 1
    conv_lhs => rw [← re_add_im (F t)]
    push_cast
    ring
  have hint_eq : ∫ t in s, a t * cexp (β * F t) =
      phase * ∫ t in s, Real.exp (β * (F t).re) • a t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs fun t ht => ?_
    simp only [hsplit t ht, real_smul]
    ring
  have h0 : phase ≠ 0 := exp_ne_zero _
  rw [hint_eq, hsplit t₀ (mem_of_mem_nhds hs_nhds), mul_assoc, mul_div_mul_left _ _ h0,
    ← ofReal_mul, real_smul, ofReal_inv, inv_mul_eq_div]

/-- **The second derivative along a path through a critical point** (Exercise 1.3, Part III (b)):
if `f'(γ t₀) = 0`, then `(f ∘ γ)'' (t₀) = f''(γ t₀) γ'(t₀)²`. -/
theorem hasDerivAt_deriv_comp_of_deriv_eq_zero {f : ℂ → ℂ} {γ : ℝ → ℂ} {t₀ : ℝ} {γ'' : ℂ}
    (hf : ∀ᶠ z in 𝓝 (γ t₀), DifferentiableAt ℂ f z)
    (hf' : DifferentiableAt ℂ (deriv f) (γ t₀)) (hcrit : deriv f (γ t₀) = 0)
    (hγ : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t) (hγ' : HasDerivAt (deriv γ) γ'' t₀) :
    HasDerivAt (deriv (f ∘ γ)) (deriv (deriv f) (γ t₀) * deriv γ t₀ ^ 2) t₀ := by
  have hγ0 : HasDerivAt γ (deriv γ t₀) t₀ := hγ.self_of_nhds.hasDerivAt
  have hev : deriv (f ∘ γ) =ᶠ[𝓝 t₀] fun t => deriv f (γ t) * deriv γ t := by
    filter_upwards [hγ, hγ0.continuousAt.eventually hf] with t ht htf
    exact (htf.hasDerivAt.comp t ht.hasDerivAt).deriv
  have h := (hf'.hasDerivAt.comp t₀ hγ0).mul hγ'
  rw [Function.comp_apply, hcrit, zero_mul, add_zero, mul_assoc, ← sq] at h
  exact h.congr_of_eventuallyEq hev

end Complex
