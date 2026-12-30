/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Herbst's argument with a general comparison function

Let `K` be the cumulant generating function of `X`. Then
`Ent (exp (s X)) = (s K' s - K s) E exp (s X)`, so a bound for the entropy is a differential
inequality for `K`. If the entropy is at most `(s ψ' s - ψ s) E exp (s X)`, then
`K t ≤ t E X + ψ t`. For `ψ s = v s² / 2` this is Herbst's argument for sub-Gaussian variables,
`TauCeti.cgf_le_of_entropy_le`. For `ψ s = v (exp (b s) - b s - 1)` it gives the bounds of Bennett's
inequality.

For self-bounding functions the bound for the entropy contains `E[(a X + b) exp (s X)]` in place of
`E exp (s X)`. This is a differential inequality with `K'` on both sides. It has a solution of the
same form: `K t ≤ t E X + (a E X + b) ψ t`, for a function `ψ` that solves the inequality with
equality or with a larger right-hand side. The number `a` may be negative, and this is needed for
the lower tail, where `X` is replaced by `-X`.

## Main results

* `ProbabilityTheory.cgf_le_of_entropy_le_mul_integral_affine_mul`: the general comparison.
* `ProbabilityTheory.cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul`: the case
  `ψ s = s² / (2 (1 - γ s))` of a sub-gamma bound.
* `ProbabilityTheory.cgf_le_of_entropy_le_mul_deriv_sub`: the case `a = 0`, `b = 1`.
* `ProbabilityTheory.cgf_le_of_entropy_le_mul_exp_sub`: the case of Bennett's inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Proposition 6.1, the proof of Theorem 6.9, and Lemmas 6.22 and 6.26.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {t : ℝ}

/-- **Herbst's argument with a comparison function and an affine weight.** Let `ψ s / s → 0` for
`s → 0` and `s + a ψ s > 0` for `0 < s < t`, where `a` is any real number, and let
`(1 + a ψ' s) Ent (exp (s X)) ≤ (s ψ' s - ψ s) E[(a X + b) exp (s X)]`. Then
`log E exp (t X) ≤ t E X + (a E X + b) ψ t`. -/
theorem cgf_le_of_entropy_le_mul_integral_affine_mul (hX : Integrable X μ) (ht : 0 < t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) {a b : ℝ} {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ s ∈ Ioo 0 t, HasDerivAt ψ (ψ' s) s) (hψ0 : Tendsto (fun s ↦ ψ s / s) (𝓝[>] 0) (𝓝 0))
    (hψt : ContinuousWithinAt ψ (Iio t) t) (hpos : ∀ s ∈ Ioo 0 t, 0 < s + a * ψ s)
    (hent : ∀ s ∈ Ioo 0 t, (1 + a * ψ' s) * μ.entropy (fun ω ↦ exp (s * X ω)) ≤
      (s * ψ' s - ψ s) * ∫ ω, (a * X ω + b) * exp (s * X ω) ∂μ) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + (a * ∫ ω, X ω ∂μ + b) * ψ t := by
  set m := ∫ ω, X ω ∂μ
  set v := a * m + b
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ interior (integrableExpSet X μ) :=
    Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint hs
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r ↦ cgf X μ r - r * m - v * ψ r)
      (deriv (cgf X μ) s - 1 * m - v * ψ' s) s :=
    ((analyticAt_cgf (hi s hs)).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' s).mul_const m)).fun_sub ((hψ s hs).const_mul v)
  have hf (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r ↦ r + a * ψ r) (1 + a * ψ' s) s :=
    (hasDerivAt_id' s).fun_add ((hψ s hs).const_mul a)
  have hlim : Tendsto (fun s ↦ (cgf X μ s - s * m - v * ψ s) / (s + a * ψ s)) (𝓝[>] 0) (𝓝 0) := by
    have h := (((TauCeti.tendsto_cgf_div_nhdsGT_zero hX ht hint).sub_const m).sub
      (hψ0.const_mul v)).div ((hψ0.const_mul a).const_add 1) (by simp)
    rw [sub_self, mul_zero, sub_zero, zero_div] at h
    refine (tendsto_congr' ?_).1 h
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [Pi.div_apply]
    rw [← mul_div_mul_right _ _ hs.ne']
    congr 1 <;> field_simp
  have key := TauCeti.le_mul_integral_of_differential_ineq (a := 0) (b := t)
    (f := fun s ↦ s + a * ψ s) (G := fun s ↦ cgf X μ s - s * m - v * ψ s) (g := fun _ ↦ 0)
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) hpos
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ ?_)
  · -- Continuity from the left holds also at the boundary of the domain of the moments.
    have hm := (TauCeti.continuousOn_mgf_Icc (a := 0) (by simp) hint t ⟨ht.le, le_rfl⟩)
      |>.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self)
    have hc : Tendsto (cgf X μ) (𝓝[<] t) (𝓝 (cgf X μ t)) := hm.tendsto.log (mgf_pos hint).ne'
    refine le_of_tendsto_of_tendsto hc
      (((continuous_mul_const m).continuousWithinAt (x := t)).add (hψt.const_mul v)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have h := key s hs
    simp only [intervalIntegral.integral_zero, mul_zero] at h
    simp only [Pi.add_apply]
    linarith
  · have hsi := hi s hs
    have he : Integrable (fun ω ↦ exp (s * X ω)) μ := interior_subset hsi
    have hXe : Integrable (fun ω ↦ X ω * exp (s * X ω)) μ := by
      simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hsi 1
    have hM : 0 < mgf X μ s := mgf_pos he
    have h1 : ∫ ω, (a * X ω + b) * exp (s * X ω) ∂μ =
        (a * deriv (cgf X μ) s + b) * mgf X μ s := by
      simp only [add_mul, mul_assoc]
      rw [integral_add (hXe.const_mul a) (he.const_mul b), integral_const_mul, integral_const_mul,
        deriv_cgf hsi, div_mul_cancel₀ _ hM.ne', mgf]
    have h := hent s hs
    rw [h1, ← mul_assoc, ← div_le_iff₀ hM, mul_div_assoc,
      TauCeti.entropy_exp_mul_div_mgf_eq hsi] at h
    rw [(hd s hs).deriv, (hf s hs).deriv]
    linarith

/-- **A sub-gamma bound from Herbst's argument with an affine weight.** Let
`Ent (exp (s X)) ≤ ρ s E[(a X + b) exp (s X)]` for `0 < s < t`, where `a` is any real number, and
let `((1 - γ s)² + a s (1 - γ s / 2)) ρ s ≤ s² / 2`. Then
`log E exp (t X) ≤ t E X + (a E X + b) t² / (2 (1 - γ t))`. -/
theorem cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul (hX : Integrable X μ) (ht : 0 < t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) {a b γ : ℝ} {ρ : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hγt : γ * t < 1) (hpos : ∀ s ∈ Ioo 0 t, 0 < 2 * (1 - γ * s) + a * s)
    (hweight : 0 ≤ᵐ[μ] fun ω ↦ a * X ω + b)
    (hρ : ∀ s ∈ Ioo 0 t, ((1 - γ * s) ^ 2 + a * s * (1 - γ * s / 2)) * ρ s ≤ s ^ 2 / 2)
    (hent : ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * X ω)) ≤
      ρ s * ∫ ω, (a * X ω + b) * exp (s * X ω) ∂μ) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ +
      (a * ∫ ω, X ω ∂μ + b) * (t ^ 2 / (2 * (1 - γ * t))) := by
  have hu (s : ℝ) (hs : s ≤ t) : 0 < 1 - γ * s := by
    linarith [mul_le_mul_of_nonneg_left hs hγ]
  have hd (s : ℝ) (hs : s ≤ t) : HasDerivAt (fun s ↦ s ^ 2 / (2 * (1 - γ * s)))
      (s * (1 - γ * s / 2) / (1 - γ * s) ^ 2) s := by
    have h := (hu s hs).ne'
    refine ((hasDerivAt_pow 2 s).fun_div (((hasDerivAt_const_mul γ).const_sub 1).const_mul 2)
      (mul_ne_zero two_ne_zero h)).congr_deriv ?_
    push_cast
    field_simp
    ring
  refine cgf_le_of_entropy_le_mul_integral_affine_mul hX ht hint (fun s hs ↦ hd s hs.2.le) ?_
    (hd t le_rfl).continuousAt.continuousWithinAt (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have h := (hd 0 ht.le).tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using h
  · have h1 (u : ℝ) (h : u ≠ 0) :
        s + a * (s ^ 2 / (2 * u)) = s * (2 * u + a * s) / (2 * u) := by field_simp
    rw [h1 _ (hu s hs.2.le).ne']
    exact div_pos (mul_pos hs.1 (hpos s hs)) (mul_pos two_pos (hu s hs.2.le))
  have hu2 : 0 < (1 - γ * s) ^ 2 := pow_pos (hu s hs.2.le) 2
  have hI : 0 ≤ ∫ ω, (a * X ω + b) * exp (s * X ω) ∂μ :=
    integral_nonneg_of_ae (hweight.mono fun ω hω ↦ mul_nonneg hω (exp_pos _).le)
  have h1 : s * (s * (1 - γ * s / 2) / (1 - γ * s) ^ 2) - s ^ 2 / (2 * (1 - γ * s)) =
      s ^ 2 / 2 / (1 - γ * s) ^ 2 := by
    have := (hu s hs.2.le).ne'
    field_simp
    ring
  have h2 (d k : ℝ) (h : d ≠ 0) : 1 + a * (s * k / d) = (d + a * s * k) / d := by field_simp
  rw [h1, h2 _ _ hu2.ne', div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hu2.le
  rcases le_total 0 ((1 - γ * s) ^ 2 + a * s * (1 - γ * s / 2)) with h0 | h0
  · refine (mul_le_mul_of_nonneg_left (hent s hs) h0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hρ s hs) hI
  · refine (mul_nonpos_of_nonpos_of_nonneg h0 ?_).trans (by positivity)
    have hsi : s ∈ interior (integrableExpSet X μ) :=
      Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint hs
    have hXe : Integrable (fun ω ↦ X ω * exp (s * X ω)) μ := by
      simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hsi 1
    exact μ.entropy_nonneg (ae_of_all _ fun ω ↦ (exp_pos _).le) (interior_subset hsi)
      ((hXe.const_mul s).congr (ae_of_all _ fun ω ↦ by simp only [log_exp]; ring))

/-- **Herbst's argument with a comparison function `ψ`.** If `ψ s / s → 0` for `s → 0` and
`Ent (exp (s X)) ≤ (s ψ' s - ψ s) E exp (s X)` for `0 < s < t`, then
`log E exp (t X) ≤ t E X + ψ t`. -/
theorem cgf_le_of_entropy_le_mul_deriv_sub (hX : Integrable X μ) (ht : 0 < t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ s ∈ Ioo 0 t, HasDerivAt ψ (ψ' s) s) (hψ0 : Tendsto (fun s ↦ ψ s / s) (𝓝[>] 0) (𝓝 0))
    (hψt : ContinuousWithinAt ψ (Iio t) t)
    (hent : ∀ s ∈ Ioo 0 t,
      μ.entropy (fun ω ↦ exp (s * X ω)) ≤ (s * ψ' s - ψ s) * mgf X μ s) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + ψ t := by
  simpa using cgf_le_of_entropy_le_mul_integral_affine_mul (a := 0) (b := 1) hX ht hint hψ hψ0 hψt
    (fun s hs ↦ by simpa using hs.1) fun s hs ↦ by simpa [mgf] using hent s hs

/-- The inequality `exp s - s - 1 ≤ s (exp s - 1) - (exp s - s - 1)` for `s ≥ 0`. -/
private theorem exp_sub_sub_one_le_mul_exp_sub {s : ℝ} (hs : 0 ≤ s) :
    exp s - s - 1 ≤ s * (exp s - 1) - (exp s - s - 1) := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ (x - 2) * exp x + x) (1 * exp x + (x - 2) * exp x + 1) x :=
    (((hasDerivAt_id' x).sub_const 2).fun_mul (hasDerivAt_exp x)).fun_add (hasDerivAt_id' x)
  have h := monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) (fun x ↦ ?_) hs
  · simp only [zero_sub, exp_zero] at h
    linarith
  · rw [(hd x).deriv]
    have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg x) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith

/-- **Herbst's argument for Bennett's inequality.** If
`Ent (exp (s X)) ≤ v (exp (b s) - b s - 1) E exp (s X)` for `0 < s < t`, then
`log E exp (t X) ≤ t E X + v (exp (b t) - b t - 1)`. -/
theorem cgf_le_of_entropy_le_mul_exp_sub (hX : Integrable X μ) (ht : 0 ≤ t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) {v b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hent : ∀ s ∈ Ioo 0 t,
      μ.entropy (fun ω ↦ exp (s * X ω)) ≤ v * (exp (b * s) - b * s - 1) * mgf X μ s) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + v * (exp (b * t) - b * t - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hd (s : ℝ) : HasDerivAt (fun s ↦ v * (exp (b * s) - b * s - 1))
      (v * (exp (b * s) * b - b)) s :=
    (((hasDerivAt_const_mul b).exp.fun_sub (hasDerivAt_const_mul b)).sub_const 1).const_mul v
  refine cgf_le_of_entropy_le_mul_deriv_sub (ψ' := fun s ↦ v * (exp (b * s) * b - b)) hX ht hint
    (fun s _ ↦ hd s) ?_ (hd t).continuousAt.continuousWithinAt fun s hs ↦ (hent s hs).trans ?_
  · have h := (hd 0).tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using h
  · refine mul_le_mul_of_nonneg_right ?_ mgf_nonneg
    linarith [mul_le_mul_of_nonneg_left
      (exp_sub_sub_one_le_mul_exp_sub (mul_nonneg hb hs.1.le)) hv]

end ProbabilityTheory
