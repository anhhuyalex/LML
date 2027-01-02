/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.Midpoint.Basic

/-!
# Functions on a half-line with a jointly convex Bregman divergence

Let `Φ` have a jointly convex Bregman divergence `D` on a set `s`. If `s` contains with every point
`x` the ray `x + ℝ₊ v`, then `D (x + v) (y + v) ≤ D x y`: the divergence does not increase if both
points move in the direction `v`. On the half-line `[0, ∞)` this implies that the derivative of `Φ`
is concave, and so is its mean `(Φ x - Φ 0) / x` over `[0, x]`.

## Main results

* `HasJointlyConvexBregman.bregmanDiv_add_le`: monotonicity of the divergence along a ray.
* `HasJointlyConvexBregman.bregmanDiv_add_le_of_nonneg`: the same on the half-line, up to the
  boundary.
* `HasJointlyConvexBregman.concaveOn_deriv`: the derivative is concave.
* `HasJointlyConvexBregman.concaveOn_secant`: `x ↦ (Φ x - Φ 0) / x` is concave.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 14.5. The proof there differentiates `Φ''`; here the joint convexity is used.
-/

public section

open Set Filter Topology MeasureTheory TauCeti

namespace HasJointlyConvexBregman

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ} {s : Set E}

/-- **The divergence does not increase along a ray.** If `x + r • v ∈ s` for all `x ∈ s` and
`r ≥ 0`, then moving both points by `v` does not increase the divergence. -/
theorem bregmanDiv_add_le (h : HasJointlyConvexBregman Φ s) {v : E}
    (hv : ∀ x ∈ s, ∀ r : ℝ, 0 ≤ r → x + r • v ∈ s) {x y : E} (hx : x ∈ interior s)
    (hy : y ∈ interior s) : bregmanDiv Φ (x + v) (y + v) ≤ bregmanDiv Φ x y := by
  have hint {y : E} (hy : y ∈ interior s) {r : ℝ} (hr : 0 ≤ r) : y + r • v ∈ interior s := by
    have hsub : (· + r • v) '' interior s ⊆ interior s :=
      interior_maximal (image_subset_iff.2 fun z hz => hv z (interior_subset hz) r hr)
        ((Homeomorph.addRight (r • v)).isOpenMap _ isOpen_interior)
    exact hsub (mem_image_of_mem _ hy)
  have hyv : y + v ∈ interior s := by simpa using hint hy zero_le_one
  have hxv : x + v ∈ interior s := by simpa using hint hx zero_le_one
  -- The point `(l x + (1 - l) z, l y + (1 - l) z)` with `z = y + v / (1 - l)`.
  have hle : ∀ᶠ l in 𝓝[<] (1 : ℝ), bregmanDiv Φ (l • (x + v) + (1 - l) • (y + v)) (y + v) ≤
      l * bregmanDiv Φ x y := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
    have h1l : 0 < 1 - l := sub_pos.2 hl.2
    have hz := hint hy (inv_pos.2 h1l).le
    have hc := h.convexOn_bregmanDiv.2 (x := (x, y)) ⟨hx, hy⟩
      (y := (y + (1 - l)⁻¹ • v, y + (1 - l)⁻¹ • v)) ⟨hz, hz⟩ hl.1.le h1l.le
      (add_sub_cancel l 1)
    have e1 : l • x + (1 - l) • (y + (1 - l)⁻¹ • v) = l • (x + v) + (1 - l) • (y + v) := by
      rw [smul_add, smul_inv_smul₀ h1l.ne']
      module
    have e2 : l • y + (1 - l) • (y + (1 - l)⁻¹ • v) = y + v := by
      rw [smul_add, smul_inv_smul₀ h1l.ne']
      module
    simpa only [Prod.smul_mk, Prod.mk_add_mk, e1, e2, bregmanDiv_self, smul_eq_mul,
      mul_zero, add_zero] using hc
  have hcont : Tendsto (fun l : ℝ => l • (x + v) + (1 - l) • (y + v)) (𝓝[<] 1) (𝓝[s] (x + v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun l : ℝ => l • (x + v) + (1 - l) • (y + v) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
      exact h.convexOn.1 (interior_subset hxv) (interior_subset hyv) hl.1.le (sub_nonneg.2 hl.2.le)
        (add_sub_cancel l 1)
  have hD : Tendsto (fun l : ℝ => bregmanDiv Φ (l • (x + v) + (1 - l) • (y + v)) (y + v))
      (𝓝[<] 1) (𝓝 (bregmanDiv Φ (x + v) (y + v))) := by
    simp only [bregmanDiv_def]
    exact (((h.continuousOn _ (interior_subset hxv)).tendsto.comp hcont).sub_const _).sub
      (((fderiv ℝ Φ (y + v)).continuous.tendsto _).comp
        ((tendsto_nhds_of_tendsto_nhdsWithin hcont).sub_const _))
  refine le_of_tendsto_of_tendsto hD ?_ hle
  simpa using (tendsto_id.mul_const (bregmanDiv Φ x y)).mono_left
    (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))

end Ray

variable {Φ : ℝ → ℝ}

/-- On the half-line the divergence does not increase if both points are translated by `ε > 0`. The
points may be `0` if `Φ` is continuously differentiable up to the boundary. -/
theorem bregmanDiv_add_le_of_nonneg (h : HasJointlyConvexBregman Φ (Ici 0))
    (hd : DifferentiableAt ℝ Φ 0) (hc : ContinuousWithinAt (deriv Φ) (Ici 0) 0) {x y ε : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) :
    bregmanDiv Φ (x + ε) (y + ε) ≤ bregmanDiv Φ x y := by
  have hint {x : ℝ} (hx : 0 < x) : x ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
  have hd' {y : ℝ} (hy : 0 ≤ y) : HasDerivAt Φ (deriv Φ y) y := by
    rcases hy.eq_or_lt with rfl | hy
    · exact hd.hasDerivAt
    · exact (h.differentiableAt (hint hy)).hasDerivAt
  have hc' : ContinuousWithinAt (deriv Φ) (Ici 0) y := by
    rcases hy.eq_or_lt with rfl | hy
    · exact hc
    · refine (h.convexOn.continuousAt_deriv (Ici_mem_nhds hy) ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hy] with z hz using h.differentiableAt (hint hz)
  have hlim {z : ℝ} (hz : 0 ≤ z) : Tendsto (fun δ ↦ z + δ) (𝓝[>] 0) (𝓝[Ici 0] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_id.const_add z).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using add_nonneg hz hδ.le
  have hT : Tendsto (fun δ ↦ bregmanDiv Φ (x + δ) (y + δ)) (𝓝[>] 0) (𝓝 (bregmanDiv Φ x y)) := by
    rw [(hd' hy).bregmanDiv_eq]
    refine ((((h.continuousOn x hx).tendsto.comp (hlim hx)).sub
      ((h.continuousOn y hy).tendsto.comp (hlim hy))).sub
        ((hc'.tendsto.comp (hlim hy)).mul_const (x - y))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [(hd' (add_nonneg hy hδ.le)).bregmanDiv_eq, add_sub_add_right_eq_sub]
    rfl
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  have h1 := h.bregmanDiv_add_le (v := ε - δ)
    (fun z hz r hr ↦ add_nonneg hz (mul_nonneg hr (sub_pos.2 hδ.2).le))
    (hint (add_pos_of_nonneg_of_pos hx hδ.1)) (hint (add_pos_of_nonneg_of_pos hy hδ.1))
  simpa only [add_assoc, add_sub_cancel] using h1

/-- **The derivative is concave** (Boucheron, Lugosi and Massart, Lemma 14.5). -/
theorem concaveOn_deriv (h : HasJointlyConvexBregman Φ (Ici 0)) :
    ConcaveOn ℝ (Ioi 0) (deriv Φ) := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt Φ (deriv Φ x) x :=
    (h.differentiableAt (hint ▸ mem_Ioi.2 hx)).hasDerivAt
  have hsum {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : bregmanDiv Φ x y + bregmanDiv Φ y x =
      (deriv Φ x - deriv Φ y) * (x - y) := by
    rw [(hd hx).bregmanDiv_eq, (hd hy).bregmanDiv_eq]
    ring
  have hmono : MonotoneOn (deriv Φ) (Ioi 0) :=
    (h.convexOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).monotoneOn_deriv fun x hx =>
      h.differentiableAt (hint ▸ hx)
  -- The increments of the derivative do not increase.
  have hinc {x y v : ℝ} (hy : 0 < y) (hyx : y < x) (hv : 0 ≤ v) :
      deriv Φ (x + v) - deriv Φ (y + v) ≤ deriv Φ x - deriv Φ y := by
    have hray : ∀ x ∈ Ici (0 : ℝ), ∀ r : ℝ, 0 ≤ r → x + r • v ∈ Ici (0 : ℝ) := fun x hx r hr =>
      add_nonneg hx (mul_nonneg hr hv)
    have hx := hy.trans hyx
    have h1 := h.bregmanDiv_add_le hray (hint ▸ mem_Ioi.2 hx) (hint ▸ mem_Ioi.2 hy)
    have h2 := h.bregmanDiv_add_le hray (hint ▸ mem_Ioi.2 hy) (hint ▸ mem_Ioi.2 hx)
    have h3 := add_le_add h1 h2
    rw [hsum (add_pos_of_pos_of_nonneg hx hv) (add_pos_of_pos_of_nonneg hy hv), hsum hx hy,
      add_sub_add_right_eq_sub] at h3
    exact le_of_mul_le_mul_right h3 (sub_pos.2 hyx)
  rw [← neg_convexOn_iff]
  refine (convex_Ioi 0).convexOn_of_bddAbove_of_midpoint (fun x hx y hy => ?_) fun x hx y hy => ?_
  · refine ⟨-deriv Φ (min x y), forall_mem_image.2 fun z hz => neg_le_neg ?_⟩
    rw [segment_eq_uIcc] at hz
    exact hmono (lt_min hx hy) ((lt_min hx hy).trans_le hz.1) hz.1
  · wlog hxy : x ≤ y generalizing x y
    · rw [midpoint_comm, add_comm]
      exact this y hy x hx (le_of_not_ge hxy)
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    have hm : midpoint ℝ x y = x + (y - x) / 2 := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
      ring
    have := hinc (x := x + (y - x) / 2) (y := x) (v := (y - x) / 2) hx (by linarith) (by linarith)
    rw [show x + (y - x) / 2 + (y - x) / 2 = y by ring] at this
    simp only [Pi.neg_apply, hm]
    linarith

/-- The slope of the secant from `0` is nondecreasing. -/
theorem monotoneOn_secant (h : HasJointlyConvexBregman Φ (Ici 0)) :
    MonotoneOn (fun x => (Φ x - Φ 0) / x) (Ioi 0) := fun x hx y hy hxy => by
  simpa using h.convexOn.secant_mono (a := 0) self_mem_Ici (mem_Ici.2 (le_of_lt hx))
    (mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy

/-- **The slope of the secant from `0` is concave** (Boucheron, Lugosi and Massart, Lemma 14.5): it
is the mean of the derivative over `[0, x]`. -/
theorem concaveOn_secant (h : HasJointlyConvexBregman Φ (Ici 0)) :
    ConcaveOn ℝ (Ioi 0) fun x => (Φ x - Φ 0) / x := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt Φ (deriv Φ x) x :=
    (h.differentiableAt (hint ▸ mem_Ioi.2 hx)).hasDerivAt
  have hdc : ContinuousOn (deriv Φ) (Ioi 0) := h.concaveOn_deriv.continuousOn isOpen_Ioi
  have hmem {r x u : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hu : u ∈ Icc r 1) : 0 < u * x :=
    mul_pos (hr.1.trans_le hu.1) hx
  have hci {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) :
      ContinuousOn (fun u => deriv Φ (u * x)) (Icc r 1) :=
    hdc.comp (by fun_prop) fun u hu => hmem hr hx hu
  have hmean {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) :
      ∫ u in r..1, deriv Φ (u * x) = (Φ x - Φ (r * x)) / x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Φ (u * x) / x)
      (fun u hu => ?_) (ContinuousOn.intervalIntegrable (uIcc_of_le hr.2.le ▸ hci hr hx)),
      one_mul, sub_div]
    rw [uIcc_of_le hr.2.le] at hu
    exact (((hd (hmem hr hx hu)).comp u (hasDerivAt_mul_const x)).div_const x).congr_deriv
      (mul_div_cancel_right₀ _ hx.ne')
  have hconc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      ConcaveOn ℝ (Ioi 0) fun x => (Φ x - Φ (r * x)) / x := by
    refine (integral_concaveOn_of_integrand_ae (μ := volume.restrict (Ioc r 1))
      (f := fun u x => deriv Φ (u * x)) (convex_Ioi 0) ?_ fun x hx =>
        ((hci hr hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).congr fun x hx => ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 := hr.1.trans hu.1
      refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
      have := h.concaveOn_deriv.2 (mem_Ioi.2 (mul_pos hu0 hx)) (mem_Ioi.2 (mul_pos hu0 hy)) ha hb
        hab
      convert this using 2
      simp only [smul_eq_mul]
      ring
    · dsimp only
      rw [← intervalIntegral.integral_of_le hr.2.le, hmean hr hx]
  have hlim {x : ℝ} (hx : 0 < x) :
      Tendsto (fun r => (Φ x - Φ (r * x)) / x) (𝓝[>] 0) (𝓝 ((Φ x - Φ 0) / x)) := by
    have hrx : Tendsto (fun r : ℝ => r * x) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (tendsto_id.mul_const x).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_nonneg (le_of_lt hr) hx.le
    exact (((h.continuousOn 0 self_mem_Ici).tendsto.comp hrx).const_sub _).div_const _
  exact neg_convexOn_iff.1 (convexOn_of_tendsto (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
    fun r hr => (hconc hr).neg).frequently fun x hx => (hlim hx).neg)

end HasJointlyConvexBregman
