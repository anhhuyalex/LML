/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.PoincareApproximation
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Poincare
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Brascamp--Lieb inequality with the inverse Hessian

Let `μ` be the probability measure with density proportional to `exp (-H)` on a finite-dimensional
space, where `H` is uniformly convex. The inequality of Brascamp and Lieb bounds the variance of `g`
by `∫ ∇g · (∇² H)⁻¹ ∇g dμ`. Here the inverse matrix does not appear: the bound is `∫ k dμ` for every
`k ≥ 0` with `(∇g x · v)² ≤ k x * ∇² H x (v, v)` for all `v`, and the inverse Hessian gives the
smallest such `k`. In applications a good `k` is often visible while the inverse is not.

The proof uses the criterion without derivatives of
`ForMathlib/Probability/Moments/LogConcave/Poincare.lean`, which rests on the Prékopa--Leindler
inequality. No dynamics and no differential equation is needed. A function `g` that is not bounded
is approximated by `tanh (s g) / s`, which has a smaller derivative.

## Main statements

* `MeasureTheory.div_four_le_midpoint_gap_of_hasFDerivAt`: a lower bound for the second derivative
  on a segment bounds the convexity defect at the midpoint from below.
* `MeasureTheory.memLp_and_variance_le_integral_of_sq_fderiv_le_mul_hessian`: the inequality.
* `MeasureTheory.memLp_and_variance_le_integral_sum_of_fderiv_eq_sum`: the form for a gradient that
  is a sum `∑ j, Q j (y j)` with positive semidefinite forms `Q j` below the Hessian.

## References

* H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn--Minkowski and Prékopa--Leindler theorems,
  including inequalities for log concave functions, and with an application to the diffusion
  equation*, J. Funct. Anal. 22 (1976), 366--389.
* S. G. Bobkov, M. Ledoux, *From Brunn--Minkowski to Brascamp--Lieb and to logarithmic Sobolev
  inequalities*, Geom. Funct. Anal. 10 (2000), 1028--1052.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform continuity with norms. The form with `‖f x - f z‖` avoids comparing the two uniform
structures on spaces of continuous linear maps. -/
private theorem exists_forall_norm_sub_lt_of_uniformContinuous {X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] {f : X → F} (hf : UniformContinuous f) :
    ∀ ε > 0, ∃ r > 0, ∀ x z, dist x z < r → ‖f x - f z‖ < ε := fun ε hε => by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  exact ⟨r, hr, fun x z hxz => by simpa only [dist_eq_norm] using h hxz⟩

/-- If the second derivative of `H` in the direction `y - x` is at least `c` on the segment from `x`
to `y`, then the convexity defect `H x + H y - 2 H ((x + y) / 2)` is at least `c / 4`. -/
theorem div_four_le_midpoint_gap_of_hasFDerivAt {H : E → ℝ} {H' : E → E →L[ℝ] ℝ}
    {H'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hH : ∀ x, HasFDerivAt H (H' x) x)
    (hH' : ∀ x, HasFDerivAt H' (H'' x) x) {x y : E} {c : ℝ}
    (hc : ∀ z ∈ segment ℝ x y, c ≤ H'' z (y - x) (y - x)) :
    c / 4 ≤ H x + H y - 2 * H ((1 / 2 : ℝ) • (x + y)) := by
  have hl (s : ℝ) : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := by
    simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => H (x + s • (y - x)) - c / 2 * s ^ 2)
      (H' (x + s • (y - x)) (y - x) - c * s) s := by
    refine (((hH _).comp_hasDerivAt s (hl s)).sub
      (((hasDerivAt_id s).pow 2).const_mul (c / 2))).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]; ring
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ => H' (x + s • (y - x)) (y - x) - c * s)
      (H'' (x + s • (y - x)) (y - x) (y - x) - c) s := by
    refine ((((hH' _).comp_hasDerivAt s (hl s)).clm_apply (hasDerivAt_const s (y - x))).sub
      ((hasDerivAt_id s).const_mul c)).congr_deriv ?_
    simp
  have hconv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (fun s _ => (h1 s).continuousAt.continuousWithinAt)
    (fun s _ => (h1 s).hasDerivWithinAt) (fun s _ => (h2 s).hasDerivWithinAt) fun s hs => by
      rw [interior_Icc] at hs
      refine sub_nonneg.2 (hc _ ?_)
      rw [segment_eq_image']
      exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  have h := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hm : x + (1 / 2 : ℝ) • (y - x) = (1 / 2 : ℝ) • (x + y) := by module
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul,
    add_sub_cancel, hm] at h
  linarith

/-- Young's inequality for the first-order term `a` and the remainder `δ b`, both paid by the
quadratic form `q`, which satisfies `a² ≤ k q` and `l b² ≤ q`. -/
private theorem mul_add_mul_le_sq_mul_add {a b k q η l t δ : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2)
    (hl : 0 < l) (hk : 0 ≤ k) (ha : a ^ 2 ≤ k * q) (hq : l * b ^ 2 ≤ q) :
    t * a + t * (δ * b) ≤ t ^ 2 * (k / (1 - 2 * η) + δ ^ 2 / (η * l)) + (1 - η) * q / 4 := by
  have h1 : t * a ≤ t ^ 2 * (k / (1 - 2 * η)) + (1 - 2 * η) * q / 4 := by
    have hp : 0 < 1 - 2 * η := by linarith
    have hq0 : 0 ≤ q := le_trans (by positivity) hq
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (t * a) ^ 2 ≤ t ^ 2 * (k * q) := by rw [mul_pow]; gcongr
      _ = 4 * (t ^ 2 * (k / (1 - 2 * η))) * ((1 - 2 * η) * q / 4) := by field_simp
      _ ≤ _ := four_mul_le_sq_add _ _
  have h2 : t * (δ * b) ≤ t ^ 2 * (δ ^ 2 / (η * l)) + η * q / 4 := by
    have h : t * (δ * b) ≤ t ^ 2 * (δ ^ 2 / (η * l)) + η * (l * b ^ 2) / 4 := by
      rw [← sub_nonneg]
      have : t ^ 2 * (δ ^ 2 / (η * l)) + η * (l * b ^ 2) / 4 - t * (δ * b) =
        (2 * (t * δ) - η * l * b) ^ 2 / (4 * (η * l)) := by field_simp; ring
      rw [this]; positivity
    exact h.trans (by gcongr)
  linarith

/-- The increment of `g`, penalized by `t²` times a function slightly larger than `k`, is at most
the convexity defect of `H` when `t` is small: near `x` by the second-order expansion, and far from
`x` because `g` is Lipschitz and `H` is uniformly convex. -/
private theorem mul_sub_sub_le_midpoint_gap {H g k : E → ℝ} {H' g' : E → E →L[ℝ] ℝ}
    {H'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hH : ∀ x, HasFDerivAt H (H' x) x)
    (hH' : ∀ x, HasFDerivAt H' (H'' x) x) {l : ℝ} (hl : 0 < l)
    (hlH : ∀ x v, l * ‖v‖ ^ 2 ≤ H'' x v v) (hg : ∀ x, HasFDerivAt g (g' x) x)
    {A : ℝ} (hA : ∀ x, ‖g' x‖ ≤ A) (hk₀ : ∀ x, 0 ≤ k x)
    (hgk : ∀ x v, g' x v ^ 2 ≤ k x * H'' x v v) {η r t : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (hrH : ∀ x z, dist x z < r → ‖H'' x - H'' z‖ < η * l)
    (hrg : ∀ x z, dist x z < r → ‖g' x - g' z‖ < η)
    (ht : t ∈ Ioo 0 (l * r / (4 * (A + 1)))) (x y : E) :
    t * (g x - g y) - t ^ 2 * (k x / (1 - 2 * η) + η ^ 2 / (η * l)) ≤
      H x + H y - 2 * H ((1 / 2 : ℝ) • (x + y)) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  rcases lt_or_ge ‖y - x‖ r with hxy | hxy
  · have hball (z : E) (hz : z ∈ segment ℝ x y) : dist x z < r := by
      rw [segment_eq_image'] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hxy
    have hgap := div_four_le_midpoint_gap_of_hasFDerivAt hH hH' (x := x) (y := y)
      (c := (1 - η) * H'' x (y - x) (y - x)) fun z hz => by
        have h := (le_abs_self _).trans ((H'' x - H'' z).le_opNorm₂ (y - x) (y - x))
        have h' : ‖H'' x - H'' z‖ * ‖y - x‖ * ‖y - x‖ ≤ η * (l * ‖y - x‖ ^ 2) := by
          rw [mul_assoc, ← pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrH x z (hball z hz)).le (sq_nonneg _)
        have h'' := mul_le_mul_of_nonneg_left (hlH x (y - x)) hη.1.le
        simp only [_root_.sub_apply] at h
        linarith
    have hginc : -(g y - g x - g' x (y - x)) ≤ η * ‖y - x‖ :=
      (neg_le_abs _).trans ((convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (hg z).hasFDerivWithinAt)
        (fun z hz => by rw [norm_sub_rev]; exact (hrg x z (hball z hz)).le)
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y))
    have hnum := mul_add_mul_le_sq_mul_add (a := -g' x (y - x)) (b := ‖y - x‖) (t := t) (δ := η)
      hη.1 hη.2 hl (hk₀ x) (by rw [neg_sq]; exact hgk x (y - x)) (hlH x (y - x))
    have hmul := mul_le_mul_of_nonneg_left hginc ht.1.le
    linarith
  · have hgap := div_four_le_midpoint_gap_of_hasFDerivAt hH hH' (x := x) (y := y)
      (c := l * ‖y - x‖ ^ 2) fun z _ => hlH z _
    have hginc : -(g y - g x) ≤ A * ‖y - x‖ :=
      (neg_le_abs _).trans (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (hg z).hasFDerivWithinAt) (fun z _ => hA z) (mem_univ x) (mem_univ y))
    have htA : t * A ≤ l * ‖y - x‖ / 4 := by
      have h := ht.2.le
      rw [le_div_iff₀ (by positivity)] at h
      have := mul_le_mul_of_nonneg_left hxy hl.le
      linarith [ht.1]
    have h1 := mul_le_mul_of_nonneg_left hginc ht.1.le
    have h2 := mul_le_mul_of_nonneg_right htA (norm_nonneg (y - x))
    have h3 : 0 ≤ t ^ 2 * (k x / (1 - 2 * η) + η ^ 2 / (η * l)) := by
      have := hk₀ x
      have := hη.1
      have : 0 < 1 - 2 * η := by linarith [hη.2]
      positivity
    linarith

/-- If `g` is Lipschitz and `g'` is bounded and uniformly continuous, then
`(1 - tanh² (s g)) g'`, the derivative of `tanh (s g) / s`, is uniformly continuous. -/
private theorem exists_forall_norm_smul_sub_lt {X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {g : X → ℝ} {g' : X → F} {A : ℝ}
    (hgL : ∀ x z, |g x - g z| ≤ A * dist x z) (hA : ∀ x, ‖g' x‖ ≤ A)
    (hg' : UniformContinuous g') {s : ℝ} (hs : 0 < s) :
    ∀ ε > 0, ∃ r > 0, ∀ x z, dist x z < r →
      ‖(1 - Real.tanh (s * g x) ^ 2) • g' x - (1 - Real.tanh (s * g z) ^ 2) • g' z‖ < ε := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact fun _ _ => ⟨1, one_pos, fun x => hX.elim x⟩
  intro ε hε
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x₀)
  have hc0 (y : ℝ) : 0 ≤ 1 - Real.tanh y ^ 2 := by
    linarith [(abs_le.1 (Real.abs_tanh_sq_le_one y)).2]
  obtain ⟨r, hr, h⟩ := exists_forall_norm_sub_lt_of_uniformContinuous hg' (ε / 2) (half_pos hε)
  have hB : 0 < 4 * s * (A + 1) * (A + 1) := by positivity
  refine ⟨min r (ε / (4 * s * (A + 1) * (A + 1))), lt_min hr (div_pos hε hB),
    fun x z hxz => ?_⟩
  have h1 := h x z (hxz.trans_le (min_le_left _ _))
  have h2 := hxz.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hB] at h2
  have h3 : |(1 - Real.tanh (s * g x) ^ 2) - (1 - Real.tanh (s * g z) ^ 2)| ≤
      2 * (s * (A * dist x z)) := by
    have e : (1 - Real.tanh (s * g x) ^ 2) - (1 - Real.tanh (s * g z) ^ 2) =
      (Real.tanh (s * g z) + Real.tanh (s * g x)) *
        (Real.tanh (s * g z) - Real.tanh (s * g x)) := by ring
    rw [e, abs_mul]
    have h4 : |Real.tanh (s * g z) + Real.tanh (s * g x)| ≤ 2 := (abs_add_le _ _).trans (by
      linarith [(Real.abs_tanh_lt_one (s * g z)).le, (Real.abs_tanh_lt_one (s * g x)).le])
    have h5 : |Real.tanh (s * g z) - Real.tanh (s * g x)| ≤ s * (A * dist x z) := by
      refine (Real.abs_tanh_sub_tanh_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hgL x z) hs.le
    exact mul_le_mul h4 h5 (abs_nonneg _) zero_le_two
  have e : (1 - Real.tanh (s * g x) ^ 2) • g' x - (1 - Real.tanh (s * g z) ^ 2) • g' z =
      ((1 - Real.tanh (s * g x) ^ 2) - (1 - Real.tanh (s * g z) ^ 2)) • g' x +
        (1 - Real.tanh (s * g z) ^ 2) • (g' x - g' z) := by module
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hc0 _)]
  have h6 := mul_le_mul h3 (hA x) (norm_nonneg _) (by positivity)
  have h7 := mul_le_of_le_one_left (norm_nonneg (g' x - g' z))
    (sub_le_self _ (sq_nonneg _) : 1 - Real.tanh (s * g z) ^ 2 ≤ 1)
  have h8 : 2 * (s * (A * dist x z)) * A ≤ dist x z * (4 * s * (A + 1) * (A + 1)) / 2 := by
    have : 0 ≤ s * dist x z := by positivity
    nlinarith [mul_nonneg this hA0]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E}
  [μ₀.IsAddHaarMeasure]

/-- The Brascamp--Lieb inequality with the inverse Hessian for a bounded function `g`. -/
private theorem variance_le_integral_of_sq_fderiv_le_mul_hessian_of_bounded {H g k : E → ℝ}
    {H' g' : E → E →L[ℝ] ℝ} {H'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hH : ∀ x, HasFDerivAt H (H' x) x)
    (hH' : ∀ x, HasFDerivAt H' (H'' x) x)
    (hH'' : ∀ ε > 0, ∃ r > 0, ∀ x z, dist x z < r → ‖H'' x - H'' z‖ < ε) {l : ℝ} (hl : 0 < l)
    (hlH : ∀ x v, l * ‖v‖ ^ 2 ≤ H'' x v v) (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hg' : ∀ ε > 0, ∃ r > 0, ∀ x z, dist x z < r → ‖g' x - g' z‖ < ε) {A : ℝ}
    (hA : ∀ x, ‖g' x‖ ≤ A) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (hk : Integrable k (μ₀.tilted fun x => -H x)) (hk₀ : ∀ x, 0 ≤ k x)
    (hgk : ∀ x v, g' x v ^ 2 ≤ k x * H'' x v v) :
    Var[g; μ₀.tilted fun x => -H x] ≤ ∫ x, k x ∂(μ₀.tilted fun x => -H x) := by
  rcases eq_or_ne (μ₀.tilted fun x => -H x) 0 with h0 | h0
  · simp [h0]
  have hint : Integrable (fun x => Real.exp (-H x)) μ₀ :=
    by_contra fun h => h0 (tilted_of_not_integrable h)
  have : IsProbabilityMeasure (μ₀.tilted fun x => -H x) := isProbabilityMeasure_tilted hint
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have key : ∀ᶠ η : ℝ in 𝓝[>] 0, Var[g; μ₀.tilted fun x => -H x] ≤
      (∫ x, k x ∂(μ₀.tilted fun x => -H x)) / (1 - 2 * η) + η / l := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η hη
    obtain ⟨r, hr, hrH, hrg⟩ : ∃ r > 0, (∀ x z, dist x z < r → ‖H'' x - H'' z‖ < η * l) ∧
        ∀ x z, dist x z < r → ‖g' x - g' z‖ < η := by
      obtain ⟨r₁, h1, h1'⟩ := hH'' _ (mul_pos hη.1 hl)
      obtain ⟨r₂, h2, h2'⟩ := hg' _ hη.1
      exact ⟨min r₁ r₂, lt_min h1 h2, fun x z h => h1' x z (h.trans_le (min_le_left _ _)),
        fun x z h => h2' x z (h.trans_le (min_le_right _ _))⟩
    have hint2 : Integrable (fun x => k x / (1 - 2 * η) + η ^ 2 / (η * l))
        (μ₀.tilted fun x => -H x) := (hk.div_const _).fun_add (integrable_const _)
    have hT : 0 < l * r / (4 * (A + 1)) := by positivity
    have h := variance_le_integral_of_frequently_midpoint_gap (μ₀ := μ₀) (C := univ) (H := H)
      (g := g) (k := fun x => k x / (1 - 2 * η) + η ^ 2 / (η * l)) (B := B)
      nullMeasurableSet_univ convex_univ hgc.aestronglyMeasurable
      (by simpa using ae_of_all _ hB) (by simpa using hint2)
      (Eventually.frequently (by
        filter_upwards [Ioo_mem_nhdsGT hT] with t ht x _ y _
        exact mul_sub_sub_le_midpoint_gap hH hH' hl hlH hg hA hk₀ hgk hη hrH hrg ht x y))
    have hI : ∫ x, (k x / (1 - 2 * η) + η ^ 2 / (η * l)) ∂(μ₀.tilted fun x => -H x) =
        (∫ x, k x ∂(μ₀.tilted fun x => -H x)) / (1 - 2 * η) + η / l := by
      have hη0 := hη.1.ne'
      rw [integral_add (hk.div_const _) (integrable_const _), integral_div, integral_const]
      simp only [probReal_univ, one_smul]
      field_simp
    rwa [Measure.restrict_univ, hI] at h
  have hlim : Tendsto (fun η : ℝ => (∫ x, k x ∂(μ₀.tilted fun x => -H x)) / (1 - 2 * η) + η / l)
      (𝓝[>] 0) (𝓝 (∫ x, k x ∂(μ₀.tilted fun x => -H x))) := by
    have hc : ContinuousAt (fun η : ℝ =>
        (∫ x, k x ∂(μ₀.tilted fun x => -H x)) / (1 - 2 * η) + η / l) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim key

/-- **The Brascamp--Lieb inequality with the inverse Hessian.** Let `H` be twice differentiable with
derivatives `H'` and `H''`, where `H''` is uniformly continuous and `H'' x v v ≥ l ‖v‖²` for some
`l > 0`. Let `g` be differentiable with a bounded and uniformly continuous derivative `g'`, and let
`k ≥ 0` be integrable with `(g' x v)² ≤ k x * H'' x v v` for all `v`. Then, for the probability
measure with density proportional to `exp (-H)`, the function `g` is square integrable and its
variance is at most `∫ k`. The smallest such `k` is `∇g · (∇² H)⁻¹ ∇g`.
If `exp (-H)` is not integrable, then the measure is zero in Lean and the statement is trivial. -/
theorem memLp_and_variance_le_integral_of_sq_fderiv_le_mul_hessian {H g k : E → ℝ}
    {H' g' : E → E →L[ℝ] ℝ} {H'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hH : ∀ x, HasFDerivAt H (H' x) x)
    (hH' : ∀ x, HasFDerivAt H' (H'' x) x) (hH'' : UniformContinuous H'') {l : ℝ} (hl : 0 < l)
    (hlH : ∀ x v, l * ‖v‖ ^ 2 ≤ H'' x v v) (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hg' : UniformContinuous g') {A : ℝ} (hA : ∀ x, ‖g' x‖ ≤ A)
    (hk : Integrable k (μ₀.tilted fun x => -H x)) (hk₀ : ∀ x, 0 ≤ k x)
    (hgk : ∀ x v, g' x v ^ 2 ≤ k x * H'' x v v) :
    MemLp g 2 (μ₀.tilted fun x => -H x) ∧
      Var[g; μ₀.tilted fun x => -H x] ≤ ∫ x, k x ∂(μ₀.tilted fun x => -H x) := by
  rcases eq_or_ne (μ₀.tilted fun x => -H x) 0 with h0 | h0
  · simp [h0]
  have hint : Integrable (fun x => Real.exp (-H x)) μ₀ :=
    by_contra fun h => h0 (tilted_of_not_integrable h)
  have : IsProbabilityMeasure (μ₀.tilted fun x => -H x) := isProbabilityMeasure_tilted hint
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hgL (x z : E) : |g x - g z| ≤ A * dist x z :=
    dist_eq_norm x z ▸ convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hg z).hasFDerivWithinAt) (fun z _ => hA z) (mem_univ z) (mem_univ x)
  have hc0 (y : ℝ) : 0 ≤ 1 - Real.tanh y ^ 2 := by
    linarith [(abs_le.1 (Real.abs_tanh_sq_le_one y)).2]
  have hc1 (y : ℝ) : 1 - Real.tanh y ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh y)]
  have hH2 : ∀ ε > 0, ∃ r > 0, ∀ x z, dist x z < r → ‖H'' x - H'' z‖ < ε :=
    exists_forall_norm_sub_lt_of_uniformContinuous (F := E →L[ℝ] E →L[ℝ] ℝ) hH''
  -- the smooth truncations `tanh (s g) / s` of `g`
  have hT {s : ℝ} (hs : 0 < s) (x : E) : HasFDerivAt (fun x => s⁻¹ * Real.tanh (s * g x))
      ((1 - Real.tanh (s * g x) ^ 2) • g' x) x := by
    refine (((Real.hasDerivAt_tanh_one_sub_sq _).comp_hasFDerivAt x
      ((hg x).const_mul s)).const_mul s⁻¹).congr_fderiv ?_
    rw [smul_comm _ s, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hb {s : ℝ} (hs : 0 < s) (x : E) : |s⁻¹ * Real.tanh (s * g x)| ≤ s⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs)]
    exact mul_le_of_le_one_right (inv_pos.2 hs).le (Real.abs_tanh_lt_one _).le
  have hvar {s : ℝ} (hs : 0 < s) : Var[fun x => s⁻¹ * Real.tanh (s * g x);
      μ₀.tilted fun x => -H x] ≤ ∫ x, k x ∂(μ₀.tilted fun x => -H x) := by
    refine variance_le_integral_of_sq_fderiv_le_mul_hessian_of_bounded hH hH' hH2 hl hlH (hT hs)
      (A := A) (exists_forall_norm_smul_sub_lt hgL hA hg' hs) (fun x => ?_) (hb hs) hk hk₀
      fun x v => ?_
    · rw [norm_smul, Real.norm_of_nonneg (hc0 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 _)).trans (hA x)
    · rw [smul_apply, smul_eq_mul, mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hc0 _) (hc1 _))).trans (hgk x v)
  have hgs {s : ℝ} (hs : 0 < s) : MemLp (fun x => s⁻¹ * Real.tanh (s * g x)) 2
      (μ₀.tilted fun x => -H x) :=
    .of_bound (Continuous.aestronglyMeasurable
      (continuous_const.mul (Real.continuous_tanh.comp (hgc.const_mul s)))) s⁻¹
      (ae_of_all _ (hb hs))
  have hs0 (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hsl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hs0⟩
  have h := evariance_le_ofReal_of_ae_tendsto (l := atTop) (fun n => hgs (hs0 n))
    (ae_of_all _ fun x => (Real.tendsto_inv_mul_tanh_mul (g x)).comp hsl)
    (fun n => hvar (hs0 n)) tendsto_const_nhds
  have hmem : MemLp g 2 (μ₀.tilted fun x => -H x) :=
    not_not.1 ((evariance_eq_top_iff hgc.aestronglyMeasurable).not.1
      (h.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hmem, ?_⟩
  rwa [← hmem.ofReal_variance_eq, ENNReal.ofReal_le_ofReal_iff (integral_nonneg hk₀)] at h

/-- **The Brascamp--Lieb inequality with one Hessian cancelled.** Let `H` and `g` be as in
`MeasureTheory.memLp_and_variance_le_integral_of_sq_fderiv_le_mul_hessian`. Let the derivative of
`g` be `∑ j ∈ s, Q j x (y j x)`, where the forms `Q j x` are symmetric and positive semidefinite and
their sum is at most `H'' x`. If `∑ j ∈ s, Q j x (y j x) (y j x)` is integrable, then it bounds the
variance of `g` in the mean. The inverse of `H''` does not appear, because by the Cauchy--Schwarz
inequality `(∑ j ∈ s, Q j (y j) v)² ≤ (∑ j ∈ s, Q j (y j) (y j)) * ∑ j ∈ s, Q j v v`. -/
theorem memLp_and_variance_le_integral_sum_of_fderiv_eq_sum {ι : Type*} {s : Finset ι}
    {H g : E → ℝ} {H' : E → E →L[ℝ] ℝ} {H'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Q : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {y : ι → E → E} (hH : ∀ x, HasFDerivAt H (H' x) x)
    (hH' : ∀ x, HasFDerivAt H' (H'' x) x) (hH'' : UniformContinuous H'') {l : ℝ} (hl : 0 < l)
    (hlH : ∀ x v, l * ‖v‖ ^ 2 ≤ H'' x v v) (hQ : ∀ j ∈ s, ∀ x v, 0 ≤ Q j x v v)
    (hQs : ∀ j ∈ s, ∀ x v w, Q j x v w = Q j x w v)
    (hQH : ∀ x v, ∑ j ∈ s, Q j x v v ≤ H'' x v v)
    (hg : ∀ x, HasFDerivAt g (∑ j ∈ s, Q j x (y j x)) x)
    (hg' : UniformContinuous fun x => ∑ j ∈ s, Q j x (y j x)) {A : ℝ}
    (hA : ∀ x, ‖∑ j ∈ s, Q j x (y j x)‖ ≤ A)
    (hk : Integrable (fun x => ∑ j ∈ s, Q j x (y j x) (y j x)) (μ₀.tilted fun x => -H x)) :
    MemLp g 2 (μ₀.tilted fun x => -H x) ∧ Var[g; μ₀.tilted fun x => -H x] ≤
      ∫ x, ∑ j ∈ s, Q j x (y j x) (y j x) ∂(μ₀.tilted fun x => -H x) := by
  have hk₀ (x : E) : 0 ≤ ∑ j ∈ s, Q j x (y j x) (y j x) := Finset.sum_nonneg fun j hj => hQ j hj x _
  refine memLp_and_variance_le_integral_of_sq_fderiv_le_mul_hessian hH hH' hH'' hl hlH hg hg' hA hk
    hk₀ fun x v => ?_
  have hcs (j : ι) (hj : j ∈ s) : Q j x (y j x) v ^ 2 ≤ Q j x (y j x) (y j x) * Q j x v v :=
    LinearMap.BilinForm.apply_sq_le_of_symm (B := (Q j x).toLinearMap₁₂) (hQ j hj x)
      ⟨hQs j hj x⟩ (y j x) v
  rw [_root_.sum_apply]
  exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j hj => hQ j hj x _)
    (fun j hj => hQ j hj x v) hcs).trans (mul_le_mul_of_nonneg_left (hQH x v) (hk₀ x))

end MeasureTheory
