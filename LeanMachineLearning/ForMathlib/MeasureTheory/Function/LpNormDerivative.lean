/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# The derivative of an `Lᵖ` norm along a path of functions and exponents

Let `g r` be functions with values in `[m, M]`, `m > 0`, on a finite measure space, and let
`q r > 0` be exponents. If both are differentiable at `t`, then `N(r) = ‖g r‖_{q r}` has the
derivative `N(t) ^ (1 - q) (q′ / q² Ent(g ^ q) + ∫ g ^ (q - 1) g′)` at `t`. This is the computation
behind Gross's theorem, which relates logarithmic Sobolev inequalities to hypercontractivity: the
norm decreases as long as the second factor is nonpositive. Tau Ceti has the derivative for finite
spaces (`MeasureTheory.hasDerivAt_lpNorm_ofReal`).

## Main results

* `MeasureTheory.hasDerivWithinAt_integral_rpow`: the derivative of `∫ g r ^ q r`.
* `MeasureTheory.hasDerivWithinAt_lpNorm_ofReal`: the derivative of the norm.
* `MeasureTheory.antitoneOn_lpNorm_ofReal`: Gross's criterion for a decreasing norm.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. 97 (1975), 1061–1083.
* R. van Handel, *Probability in High Dimension*, proof of Theorem 8.9.
-/

public section

open Filter Real Set
open scoped Topology

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : ℝ → Ω → ℝ} {g' D : Ω → ℝ} {q : ℝ → ℝ} {q' t m M : ℝ} {s : Set ℝ}

/-- `(u, p) ↦ u ^ p` is Lipschitz on compact boxes away from `u = 0`. -/
private theorem exists_abs_rpow_sub_rpow_le (hm : 0 < m) (M a b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc m M, ∀ v ∈ Icc m M, ∀ p ∈ Icc a b, ∀ r ∈ Icc a b,
      |u ^ p - v ^ r| ≤ L * (|u - v| + |p - r|) := by
  have hc : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.1 ^ z.2) (Icc m M ×ˢ Icc a b) := fun z hz ↦
    (contDiffAt_rpow_of_ne z (hm.trans_le hz.1.1).ne').contDiffWithinAt
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨L, L.coe_nonneg, fun u hu v hv p hp r hr ↦ ?_⟩
  refine (hL.dist_le_mul (u, p) ⟨hu, hp⟩ (v, r) ⟨hv, hr⟩).trans ?_
  gcongr
  exact max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)

/-- **The derivative of a moment along a path of functions and exponents.** Let the functions `g r`
have values in `[m, M]`, `m > 0`, for `r ∈ s` near `t`, with `|g r - g t| ≤ D |r - t|` for an
integrable `D`. If `g r x` and `q r` are differentiable at `t` within `s`, then so is
`∫ g r ^ q r dμ`. -/
theorem hasDerivWithinAt_integral_rpow (ht : t ∈ s) (hm : 0 < m)
    (hgm : ∀ᶠ r in 𝓝[s] t, AEStronglyMeasurable (g r) μ)
    (hgI : ∀ᶠ r in 𝓝[s] t, ∀ᵐ x ∂μ, g r x ∈ Icc m M)
    (hlip : ∀ᶠ r in 𝓝[s] t, ∀ᵐ x ∂μ, |g r x - g t x| ≤ D x * |r - t|) (hD : Integrable D μ)
    (hg : ∀ᵐ x ∂μ, HasDerivWithinAt (fun r ↦ g r x) (g' x) s t) (hq : HasDerivWithinAt q q' s t) :
    HasDerivWithinAt (fun r ↦ ∫ x, g r x ^ q r ∂μ)
      (∫ x, (g' x * q t * g t x ^ (q t - 1) + q' * g t x ^ q t * log (g t x)) ∂μ) s t := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_rpow_sub_rpow_le hm M (q t - 1) (q t + 1)
  have hqI : ∀ᶠ r in 𝓝[s] t, q r ∈ Icc (q t - 1) (q t + 1) :=
    hq.continuousWithinAt.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hint : ∀ᶠ r in 𝓝[s] t, Integrable (fun x ↦ g r x ^ q r) μ := by
    filter_upwards [hgm, hgI, hqI] with r h1 h2 h3
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn
      (f := fun u ↦ u ^ q r) (continuousOn_id.rpow_const fun u hu ↦ .inl (hm.trans_le hu.1).ne')
    exact .of_bound (h1.aemeasurable.pow_const _).aestronglyMeasurable C
      (h2.mono fun x hx ↦ hC _ hx)
  have hqb : ∀ᶠ r in 𝓝[s] t, |q r - q t| ≤ (|q'| + 1) * |r - t| := by
    have h := (hasDerivWithinAt_iff_isLittleO.1 hq).def one_pos
    filter_upwards [h] with r hr
    have h1 : |q r - q t - (r - t) * q'| ≤ |r - t| := by simpa using hr
    have h2 := abs_add_le (q r - q t - (r - t) * q') ((r - t) * q')
    rw [sub_add_cancel, abs_mul] at h2
    linarith
  refine hasDerivWithinAt_integral_of_dominated_loc_of_lip (bound := fun x ↦ L * (D x + (|q'| + 1)))
    hint (hint.self_of_nhdsWithin ht) ?_ ((hD.add (integrable_const _)).const_mul L) ?_
  · filter_upwards [hgI, hqI, hqb, hlip] with r h1 h2 h3 h4
    filter_upwards [h1, hgI.self_of_nhdsWithin ht, h4] with x h1 h1' h4
    refine (hL _ h1 _ h1' _ h2 _ ⟨by linarith, by linarith⟩).trans ?_
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h4 h3) hL0
  · filter_upwards [hg, hgI.self_of_nhdsWithin ht] with x h1 h2
    exact h1.rpow hq (hm.trans_le h2.1)

/-- Integrability of the functions in the derivative of the norm, and positivity of the moment. -/
private theorem integrable_rpow_and_integral_pos [NeZero μ] {f : Ω → ℝ} (hm : 0 < m)
    (hf : AEStronglyMeasurable f μ) (hfI : ∀ᵐ x ∂μ, f x ∈ Icc m M) (hg' : Integrable g' μ) (p : ℝ) :
    Integrable (fun x ↦ f x ^ p) μ ∧ Integrable (fun x ↦ f x ^ p * log (f x)) μ ∧
      Integrable (fun x ↦ f x ^ (p - 1) * g' x) μ ∧ 0 < ∫ x, f x ^ p ∂μ := by
  have hne : ∀ u ∈ Icc m M, u ≠ 0 := fun u hu ↦ (hm.trans_le hu.1).ne'
  have hpow (r : ℝ) : ContinuousOn (fun u : ℝ ↦ u ^ r) (Icc m M) :=
    continuousOn_id.rpow_const fun u hu ↦ .inl (hne u hu)
  have hbdd {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc m M)) : ∃ C, ∀ᵐ x ∂μ, ‖φ (f x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    exact ⟨C, hfI.mono fun x hx ↦ hC _ hx⟩
  have hmeas (r : ℝ) : AEStronglyMeasurable (fun x ↦ f x ^ r) μ :=
    (hf.aemeasurable.pow_const r).aestronglyMeasurable
  obtain ⟨C₁, h₁⟩ := hbdd (hpow p)
  obtain ⟨C₂, h₂⟩ := hbdd ((hpow p).mul (continuousOn_id.log hne))
  obtain ⟨C₃, h₃⟩ := hbdd (hpow (p - 1))
  have hi : Integrable (fun x ↦ f x ^ p) μ := .of_bound (hmeas p) C₁ h₁
  refine ⟨hi, .of_bound ((hmeas p).mul hf.aemeasurable.log.aestronglyMeasurable) C₂ h₂,
    hg'.bdd_mul (hmeas (p - 1)) h₃, ?_⟩
  refine (integral_pos_iff_support_of_nonneg_ae
    (hfI.mono fun x hx ↦ rpow_nonneg (hm.trans_le hx.1).le p) hi).2 ?_
  have hsupp : (Function.support fun x ↦ f x ^ p) =ᵐ[μ] univ :=
    hfI.mono fun x hx ↦ iff_of_true (rpow_pos_of_pos (hm.trans_le hx.1) p).ne' trivial
  rw [measure_congr hsupp]
  exact NeZero.pos _

/-- **The derivative of an `Lᵖ` norm along a path of functions and exponents.** Let the functions
`g r` have values in `[m, M]`, `m > 0`, for `r ∈ s` near `t`, with `|g r - g t| ≤ D |r - t|` for an
integrable `D`. If `g r x` and `q r` are differentiable at `t` within `s`, with derivatives `g′` and
`q′`, and `q t > 0`, then `N(r) = ‖g r‖_{q r}` has the derivative
`N(t) ^ (1 - q) (q′ / q² Ent(g ^ q) + ∫ g ^ (q - 1) g′ dμ)`, where `g = g t` and `q = q t`. -/
theorem hasDerivWithinAt_lpNorm_ofReal (ht : t ∈ s) (hm : 0 < m)
    (hgm : ∀ᶠ r in 𝓝[s] t, AEStronglyMeasurable (g r) μ)
    (hgI : ∀ᶠ r in 𝓝[s] t, ∀ᵐ x ∂μ, g r x ∈ Icc m M)
    (hlip : ∀ᶠ r in 𝓝[s] t, ∀ᵐ x ∂μ, |g r x - g t x| ≤ D x * |r - t|) (hD : Integrable D μ)
    (hg : ∀ᵐ x ∂μ, HasDerivWithinAt (fun r ↦ g r x) (g' x) s t) (hq : HasDerivWithinAt q q' s t)
    (hqpos : 0 < q t) :
    HasDerivWithinAt (fun r ↦ lpNorm (g r) (ENNReal.ofReal (q r)) μ)
      (lpNorm (g t) (ENNReal.ofReal (q t)) μ ^ (1 - q t) *
        (q' / q t ^ 2 * μ.entropy (fun x ↦ g t x ^ q t) +
          ∫ x, g t x ^ (q t - 1) * g' x ∂μ)) s t := by
  by_cases hbot : 𝓝[s \ {t}] t = ⊥
  · rw [hasDerivWithinAt_iff_tendsto_slope, hbot]
    exact tendsto_bot
  have : (𝓝[s \ {t}] t).NeBot := ⟨hbot⟩
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simpa [Measure.entropy_def] using hasDerivWithinAt_const t s (0 : ℝ)
  have hgt := hgI.self_of_nhdsWithin ht
  have hgmt := hgm.self_of_nhdsWithin ht
  have hg'i : Integrable g' μ :=
    integrable_of_hasDerivWithinAt_of_dominated_loc_of_lip hgm hgmt hlip hD hg
  set N : ℝ → ℝ := fun r ↦ ∫ x, g r x ^ q r ∂μ with hN_def
  have hN := hasDerivWithinAt_integral_rpow ht hm hgm hgI hlip hD hg hq
  obtain ⟨hI₁, hI₂, hI₃, hNpos⟩ := integrable_rpow_and_integral_pos hm hgmt hgt hg'i (q t)
  have hev : (fun r ↦ lpNorm (g r) (ENNReal.ofReal (q r)) μ) =ᶠ[𝓝[s] t] fun r ↦ N r ^ (q r)⁻¹ := by
    filter_upwards [hgm, hgI, hq.continuousWithinAt.eventually (lt_mem_nhds hqpos)] with r h1 h2 h3
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using h3) ENNReal.ofReal_ne_top h1,
      ENNReal.toReal_ofReal h3.le]
    congr 1
    refine integral_congr_ae (h2.mono fun x hx ↦ ?_)
    simp only [Real.norm_of_nonneg (hm.trans_le hx.1).le]
  refine ((hN.rpow (hq.inv hqpos.ne') hNpos).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin ht)).congr_deriv ?_
  -- It remains to identify the derivative given by the chain rule with the stated formula.
  set L := ∫ x, g t x ^ q t * log (g t x) ∂μ with hL
  set D₀ := ∫ x, g t x ^ (q t - 1) * g' x ∂μ with hD₀
  have hN' : ∫ x, (g' x * q t * g t x ^ (q t - 1) + q' * g t x ^ q t * log (g t x)) ∂μ =
      q t * D₀ + q' * L := by
    simp only [hL, hD₀, ← integral_const_mul]
    rw [← integral_add (hI₃.const_mul _) (hI₂.const_mul _)]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hent : μ.entropy (fun x ↦ g t x ^ q t) = q t * L - N t * log (N t) := by
    rw [Measure.entropy_def, hL, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (hgt.mono fun x hx ↦ ?_)
    simp only [log_rpow (hm.trans_le hx.1)]
    ring
  have hNq : lpNorm (g t) (ENNReal.ofReal (q t)) μ ^ (1 - q t) = N t ^ ((q t)⁻¹ - 1) := by
    have h : lpNorm (g t) (ENNReal.ofReal (q t)) μ = N t ^ (q t)⁻¹ := hev.self_of_nhdsWithin ht
    rw [h, ← rpow_mul hNpos.le]
    congr 1
    field_simp
  have hNq' : N t ^ (q t)⁻¹ = N t ^ ((q t)⁻¹ - 1) * N t := by
    rw [rpow_sub_one hNpos.ne', div_mul_cancel₀ _ hNpos.ne']
  simp only [Pi.inv_apply]
  rw [hN', hent, hNq, hNq']
  field_simp
  ring

/-- **Gross's criterion.** Let `g r` and `q r > 0` be paths of functions and exponents on a convex
set `S` of times, with the functions valued in `[m, M]`, `m > 0`, and Lipschitz in `r` with an
integrable constant. If `q′ / q² Ent(g ^ q) + ∫ g ^ (q - 1) g′ dμ ≤ 0` at every time, then
`‖g r‖_{q r}` is nonincreasing on `S`. -/
theorem antitoneOn_lpNorm_ofReal {S : Set ℝ} (hS : Convex ℝ S) {g' : ℝ → Ω → ℝ} {q' : ℝ → ℝ}
    (hm : 0 < m) (hgm : ∀ r ∈ S, AEStronglyMeasurable (g r) μ)
    (hgI : ∀ r ∈ S, ∀ᵐ x ∂μ, g r x ∈ Icc m M)
    (hlip : ∀ r ∈ S, ∀ t ∈ S, ∀ᵐ x ∂μ, |g r x - g t x| ≤ D x * |r - t|) (hD : Integrable D μ)
    (hg : ∀ t ∈ S, ∀ᵐ x ∂μ, HasDerivWithinAt (fun r ↦ g r x) (g' t x) S t)
    (hq : ∀ t ∈ S, HasDerivWithinAt q (q' t) S t) (hqpos : ∀ t ∈ S, 0 < q t)
    (hle : ∀ t ∈ S, q' t / q t ^ 2 * μ.entropy (fun x ↦ g t x ^ q t) +
      ∫ x, g t x ^ (q t - 1) * g' t x ∂μ ≤ 0) :
    AntitoneOn (fun r ↦ lpNorm (g r) (ENNReal.ofReal (q r)) μ) S := by
  have hd (t : ℝ) (ht : t ∈ S) := hasDerivWithinAt_lpNorm_ofReal ht hm
    (eventually_nhdsWithin_of_forall hgm) (eventually_nhdsWithin_of_forall hgI)
    (eventually_nhdsWithin_of_forall fun r hr ↦ hlip r hr t ht) hD (hg t ht) (hq t ht) (hqpos t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg lpNorm_nonneg _) (hle t (interior_subset ht))

end MeasureTheory
