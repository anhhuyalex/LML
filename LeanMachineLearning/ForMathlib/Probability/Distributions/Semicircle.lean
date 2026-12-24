/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.Probability.Distributions.Semicircle.InverseMoment
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform -- shake: keep

/-!
# The Stieltjes transform of the semicircle law

The semicircle law of centre `a` and variance `v` is Tau Ceti's `semicircleReal a v`. For `v > 0` it
has the density `(2 π v)⁻¹ √(4 v - (x - a)²)` (`TauCeti.Probability.semicircleReal_eq_withDensity`).
Tau Ceti shows that its Stieltjes transform `m` satisfies `v m² + (z - a) m + 1 = 0` outside the
support, and that in the upper half plane `m` is the root with positive imaginary part. Here `m` is
identified at every point outside the support, also on the real line, as the root of smaller
modulus.

Krzakala--Zdeborová, Section 3.2.3 ("From Stieltjes to the spectrum").

* `resolventTransform_semicircleReal`: **the Stieltjes transform** at `z` is `p / √v`, where `p` is
  the root of `p² + ((z - a) / √v) p + 1 = 0` inside the unit disc.
* `integral_inv_add_two_semicircleReal`: the edge value `∫ (t + 2)⁻¹ dρ(t) = 1` for the semicircle
  law `ρ` of centre `0` and variance `1`.
-/

@[expose] public section

open MeasureTheory Set Complex Filter Topology
open scoped NNReal
open TauCeti.Probability

namespace ProbabilityTheory

variable {p z : ℂ}

/-- A point of `[-2, 2]` is not `-(p + p⁻¹)` with `‖p‖ < 1`. -/
theorem ofReal_sub_ne_zero_of_norm_lt_one (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) {t : ℝ}
    (ht : |t| ≤ 2) : (t : ℂ) - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h] at hp
  have hre := congrArg re hp
  have him := congrArg im hp
  simp only [pow_two, add_re, mul_re, ofReal_re, ofReal_im, one_re, zero_re, add_im, mul_im, one_im,
    zero_im] at hre him
  have hn : p.re * p.re + p.im * p.im < 1 := by
    rw [← normSq_apply, ← Complex.sq_norm]
    exact pow_lt_one₀ (norm_nonneg _) hp1 two_ne_zero
  have ht' := abs_le.1 ht
  rcases mul_eq_zero.1 (show p.im * (2 * p.re + t) = 0 by linarith) with hy | hx
  · rw [hy] at hre hn
    have hx1 : |p.re| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq p.re])
    have hx2 : -(t * p.re) ≤ 2 * |p.re| := (neg_le_abs _).trans
      ((abs_mul t p.re).trans_le (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
    linarith [pow_pos (sub_pos.2 hx1) 2, sq_abs p.re, sq p.re, sub_sq 1 |p.re|]
  · rw [show t = -(2 * p.re) by linarith] at hre
    linarith

/-- The imaginary parts of the two roots and of the coefficient of `p² + z p + 1 = 0`. -/
private theorem im_mul_normSq_eq (hp : p ^ 2 + z * p + 1 = 0) :
    z.im * normSq p = p.im * (1 - normSq p) := by
  have h : p * normSq p + z * normSq p + (starRingEnd ℂ) p = 0 := by
    rw [← mul_conj]
    linear_combination (starRingEnd ℂ) p * hp
  have h' := congrArg im h
  simp only [add_im, im_mul_ofReal, conj_im, zero_im] at h'
  linarith

private theorem normSq_lt_one (hp1 : ‖p‖ < 1) : normSq p < 1 := by
  rw [← Complex.sq_norm]
  exact pow_lt_one₀ (norm_nonneg _) hp1 two_ne_zero

variable {a : ℝ} {v : ℝ≥0}

/-- The Stieltjes transform of the semicircle law in the upper half plane. -/
private theorem resolventTransform_semicircleReal_of_im_pos (hv : 0 < v) (hz : 0 < z.im)
    (hp : p ^ 2 + (z - a) / (√v : ℝ) * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    resolventTransform (semicircleReal a v) z = p / (√v : ℝ) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv
  have hsC : ((√(v : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  refine ((eq_resolventTransform_semicircleReal_iff hz).2 ⟨?_, ?_⟩).symm
  · have h := im_mul_normSq_eq hp
    have h1 : 0 < ((z - a) / (√v : ℝ)).im * normSq p :=
      mul_pos (by simpa using div_pos hz hs) (normSq_pos.2 hp0)
    rw [h] at h1
    rw [div_ofReal_im]
    exact div_pos (pos_of_mul_pos_left h1 (sub_nonneg.2 (normSq_lt_one hp1).le)) hs
  · have hvs : (v : ℂ) = ((√(v : ℝ) : ℝ) : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt v.coe_nonneg]
    field_simp at hp
    rw [hvs]
    field_simp
    linear_combination hp

/-- **The Stieltjes transform of the semicircle law** of centre `a` and variance `v > 0` at `z` is
`p / √v`, where `p` is the root of `p² + ((z - a) / √v) p + 1 = 0` in the unit disc. The point `z`
can be real; it is then outside the support, by `ofReal_sub_ne_zero_of_norm_lt_one`. -/
theorem resolventTransform_semicircleReal (hv : 0 < v)
    (hp : p ^ 2 + (z - a) / (√v : ℝ) * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    resolventTransform (semicircleReal a v) z = p / (√v : ℝ) := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have h := resolventTransform_semicircleReal_of_im_pos (z := (starRingEnd ℂ) z)
      (p := (starRingEnd ℂ) p) (a := a) hv (by simpa using hz)
      (by simpa using congrArg (starRingEnd ℂ) hp) (by simpa using hp1)
    rw [Measure.resolventTransform_conj] at h
    simpa using congrArg (starRingEnd ℂ) h
  · -- a real point is the limit of the points with the root `p + i ε`
    have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv
    have hsC : ((√(v : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have hsupp : z ∉ ((↑) : ℝ → ℂ) '' (semicircleReal a v).support := by
      rw [support_semicircleReal]
      rintro ⟨x, hx, rfl⟩
      refine ofReal_sub_ne_zero_of_norm_lt_one hp hp1 (t := (x - a) / √(v : ℝ)) ?_
        (by push_cast; ring)
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hpim : p.im = 0 := by
      have h := im_mul_normSq_eq hp
      rw [show ((z - a) / (√v : ℝ)).im = 0 by simp [hz], zero_mul, eq_comm, mul_eq_zero] at h
      exact h.resolve_right (sub_pos.2 (normSq_lt_one hp1)).ne'
    let q : ℝ → ℂ := fun ε => p + ε * I
    let w : ℝ → ℂ := fun ε => a - (√v : ℝ) * (q ε + (q ε)⁻¹)
    have hq : Tendsto q (𝓝[>] 0) (𝓝 p) := tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa [q] using (Continuous.tendsto (f := q) (by fun_prop) 0)
    have hzw : a - (√v : ℝ) * (p + p⁻¹) = z := by
      field_simp at hp ⊢
      linear_combination -hp
    have hw : Tendsto w (𝓝[>] 0) (𝓝 z) := by
      rw [← hzw]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hq.add (hq.inv₀ hp0)))
    refine tendsto_nhds_unique
      ((hasDerivAt_resolventTransform z hsupp).continuousAt.tendsto.comp hw)
      ((hq.div_const _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, hq.norm.eventually_lt_const hp1, hq.eventually_ne hp0]
      with ε hε hq1 hq0
    have hquad : q ε ^ 2 + (w ε - a) / (√v : ℝ) * q ε + 1 = 0 := by
      simp only [w]
      field_simp
      ring
    refine (resolventTransform_semicircleReal_of_im_pos hv ?_ hquad hq1).symm
    have h := im_mul_normSq_eq hquad
    have h1 : 0 < ((w ε - a) / (√v : ℝ)).im * normSq (q ε) := by
      rw [h]
      exact mul_pos (by simpa [q, hpim] using hε) (sub_pos.2 (normSq_lt_one hq1))
    have h2 := pos_of_mul_pos_left h1 (normSq_nonneg _)
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero] at h2
    exact (div_pos_iff_of_pos_right hs).1 h2
  · exact resolventTransform_semicircleReal_of_im_pos hv hz hp hp1

/-- **The edge value** `∫ (t + 2)⁻¹ dρ(t) = 1` for the semicircle law `ρ` on `[-2, 2]`. -/
theorem integral_inv_add_two_semicircleReal : ∫ t : ℝ, (t + 2)⁻¹ ∂semicircleReal 0 1 = 1 := by
  have h := map_affine_semicircleReal 0 2 1 1
  simp only [one_mul, one_pow, Real.toNNReal_one, mul_zero, add_zero] at h
  have h1 := integral_inv_semicircleReal (a := 2) (v := 1) one_pos (by simp)
  rw [← h, integral_map (by fun_prop) (by fun_prop)] at h1
  norm_num at h1
  simpa only [add_comm] using h1

end ProbabilityTheory
