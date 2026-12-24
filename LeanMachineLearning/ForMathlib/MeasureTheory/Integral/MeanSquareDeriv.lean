/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean square convergence of derivatives

If random functions of a real parameter tend to `0` in mean square near a point and their second
derivatives are uniformly bounded, then their derivatives tend to `0` in mean square.

## Main results

* `abs_deriv_le_of_abs_deriv_deriv_le`: the derivative is bounded by the difference quotient plus
  the bound on the second derivative times the length.
* `MeasureTheory.tendsto_integral_sq_deriv_of_tendsto_integral_sq`: the limit theorem.
* `MeasureTheory.tendsto_integral_sq_linear_combination`: stability under linear combinations.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

/-- The derivative at the left end of an interval is controlled by the difference quotient and a
bound on the second derivative. -/
theorem abs_deriv_le_of_abs_deriv_deriv_le {f f' f'' : ℝ → ℝ} {x η C : ℝ} (hη : 0 < η)
    (hC : 0 ≤ C) (hf : ∀ y ∈ Icc x (x + η), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x + η), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc x (x + η), |f'' y| ≤ C) :
    |f' x| ≤ |f (x + η) - f x| / η + C * η := by
  have hx : x < x + η := lt_add_of_pos_right x hη
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    fun y hy => hf y (Ioo_subset_Icc_self hy)
  have hcI := Ioo_subset_Icc_self hc
  have hdiff : |f' c - f' x| ≤ C * η := by
    have h := (convex_Icc x (x + η)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf' y hy).hasDerivWithinAt) (fun y hy => by
        rw [Real.norm_eq_abs]; exact hbound y hy) (left_mem_Icc.2 hx.le) hcI
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hcI.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hcI.2]) hC)
  have hc' : |f' c| = |f (x + η) - f x| / η := by
    rw [hslope, add_sub_cancel_left, abs_div, abs_of_pos hη]
  rw [← hc']
  have h := abs_sub_abs_le_abs_sub (f' x) (f' c)
  rw [abs_sub_comm] at h
  linarith

/-- **Mean square convergence passes to derivatives** when the second derivatives are uniformly
bounded. -/
theorem MeasureTheory.tendsto_integral_sq_deriv_of_tendsto_integral_sq {κ : Type*} {l : Filter κ}
    {Ω : κ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (μ k)] {f f' f'' : ∀ k, Ω k → ℝ → ℝ} {x η C M : ℝ} (hη : 0 < η)
    (hC : 0 ≤ C) (hM : ∀ k, (μ k).real univ ≤ M)
    (hf : ∀ᶠ k in l, ∀ ω, ∀ y ∈ Icc x (x + η), HasDerivAt (f k ω) (f' k ω y) y)
    (hf' : ∀ᶠ k in l, ∀ ω, ∀ y ∈ Icc x (x + η), HasDerivAt (f' k ω) (f'' k ω y) y)
    (hbound : ∀ᶠ k in l, ∀ ω, ∀ y ∈ Icc x (x + η), |f'' k ω y| ≤ C)
    (hint : ∀ᶠ k in l, ∀ y ∈ Icc x (x + η), Integrable (fun ω => f k ω y ^ 2) (μ k))
    (hlim : ∀ y ∈ Icc x (x + η), Tendsto (fun k => ∫ ω, f k ω y ^ 2 ∂μ k) l (𝓝 0)) :
    Tendsto (fun k => ∫ ω, f' k ω x ^ 2 ∂μ k) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k =>
    ha.trans_le (integral_nonneg fun ω => sq_nonneg _), fun ε hε => ?_⟩
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨δ, ⟨hδ, hδη⟩, hsmall⟩ : ∃ δ, (0 < δ ∧ δ ≤ η) ∧ 2 * C ^ 2 * δ ^ 2 * max M 0 < ε / 2 := by
    have h0 : Tendsto (fun δ : ℝ => 2 * C ^ 2 * δ ^ 2 * max M 0) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun δ : ℝ => 2 * C ^ 2 * δ ^ 2 * max M 0 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((h0.eventually_lt_const (half_pos hε)).and
      (Ioc_mem_nhdsGT hη)).exists
    exact ⟨δ, h2, h1⟩
  have hmem : x + δ ∈ Icc x (x + η) := ⟨by linarith, by linarith⟩
  have hx : x ∈ Icc x (x + η) := left_mem_Icc.2 (by linarith)
  have hsum : Tendsto (fun k => 4 / δ ^ 2 *
      (∫ ω, f k ω (x + δ) ^ 2 ∂μ k + ∫ ω, f k ω x ^ 2 ∂μ k)) l (𝓝 0) := by
    simpa using ((hlim _ hmem).add (hlim _ hx)).const_mul (4 / δ ^ 2)
  filter_upwards [hsum.eventually_lt_const (half_pos hε), hf, hf', hbound, hint]
    with k hk h1 h2 h3 h4
  have hsub : Icc x (x + δ) ⊆ Icc x (x + η) := Icc_subset_Icc_right (by linarith)
  have hpt (ω : Ω k) : f' k ω x ^ 2 ≤
      4 / δ ^ 2 * (f k ω (x + δ) ^ 2 + f k ω x ^ 2) + 2 * C ^ 2 * δ ^ 2 := by
    have h := abs_deriv_le_of_abs_deriv_deriv_le hδ hC (fun y hy => h1 ω y (hsub hy))
      (fun y hy => h2 ω y (hsub hy)) fun y hy => h3 ω y (hsub hy)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    set u := f k ω (x + δ)
    set v := f k ω x
    have huv : (|u - v| / δ) ^ 2 ≤ 2 / δ ^ 2 * (u ^ 2 + v ^ 2) := by
      rw [div_pow, sq_abs, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u + v)]) (sq_nonneg _)
    have e : 4 / δ ^ 2 * (u ^ 2 + v ^ 2) = 2 * (2 / δ ^ 2 * (u ^ 2 + v ^ 2)) := by ring
    nlinarith [sq_nonneg (|u - v| / δ - C * δ)]
  have hI : Integrable (fun ω => 4 / δ ^ 2 * (f k ω (x + δ) ^ 2 + f k ω x ^ 2)) (μ k) :=
    ((h4 _ hmem).add (h4 _ hx)).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    (hI.add (integrable_const (2 * C ^ 2 * δ ^ 2))) (.of_forall hpt)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add hI (integrable_const _), integral_const_mul,
    integral_add (h4 _ hmem) (h4 _ hx), integral_const, smul_eq_mul, mul_comm ((μ k).real univ)]
  have h5 : 2 * C ^ 2 * δ ^ 2 * (μ k).real univ ≤ 2 * C ^ 2 * δ ^ 2 * max M 0 :=
    mul_le_mul_of_nonneg_left ((hM k).trans (le_max_left _ _)) (by positivity)
  linarith

/-- A linear combination of two families which tend to `0` in mean square tends to `0` in mean
square. -/
theorem MeasureTheory.tendsto_integral_sq_linear_combination {κ : Type*} {l : Filter κ}
    {Ω : κ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {X Y : ∀ k, Ω k → ℝ}
    (a b : ℝ) (hX : ∀ᶠ k in l, Integrable (fun ω => X k ω ^ 2) (μ k))
    (hY : ∀ᶠ k in l, Integrable (fun ω => Y k ω ^ 2) (μ k))
    (hXlim : Tendsto (fun k => ∫ ω, X k ω ^ 2 ∂μ k) l (𝓝 0))
    (hYlim : Tendsto (fun k => ∫ ω, Y k ω ^ 2 ∂μ k) l (𝓝 0)) :
    Tendsto (fun k => ∫ ω, (a * X k ω + b * Y k ω) ^ 2 ∂μ k) l (𝓝 0) := by
  have h := (hXlim.const_mul (2 * a ^ 2)).add (hYlim.const_mul (2 * b ^ 2))
  rw [mul_zero, mul_zero, add_zero] at h
  refine squeeze_zero' (.of_forall fun k => integral_nonneg fun ω => sq_nonneg _) ?_ h
  filter_upwards [hX, hY] with k h1 h2
  have hI1 := h1.const_mul (2 * a ^ 2)
  have hI2 := h2.const_mul (2 * b ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI1 hI2]
  refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) (hI1.add hI2)
    (.of_forall fun ω => ?_)
  simp only
  nlinarith [sq_nonneg (a * X k ω - b * Y k ω)]

