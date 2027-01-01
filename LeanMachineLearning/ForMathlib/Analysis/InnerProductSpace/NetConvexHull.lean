/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# The convex hull of a net of the unit sphere

Let `N` be a `δ`-net of the unit sphere of a real normed space. The closed convex hull of `N`
contains the ball of radius `1 - δ`. In an inner product space, if the points of `N` are unit
vectors, it even contains the ball of radius `1 - δ ^ 2 / 2`: the points `y` and `a` of the sphere
with `‖y - a‖ ≤ δ` satisfy `⟪y, a⟫ ≥ 1 - δ ^ 2 / 2`. In particular, for `δ ≤ 1` the sphere is
contained in twice the convex hull.

By the separation theorem, it suffices that every continuous linear functional `f` takes values
close to `r ‖f‖` on `N`, where `r` is the radius. The functional need not be an inner product with a
vector, because the space need not be complete.

## Main results

* `closedBall_subset_closure_convexHull_of_forall_exists_lt`: the criterion by linear functionals.
* `Metric.IsCover.closedBall_subset_closure_convexHull`: the radius `1 - δ` in a normed space.
* `Metric.IsCover.closedBall_subset_closure_convexHull_of_subset_sphere`: the radius
  `1 - δ ^ 2 / 2` in an inner product space.
* `Metric.IsCover.sphere_subset_two_smul_convexHull`: the sphere is contained in twice the convex
  hull of a finite net.
* `Seminorm.apply_le_div_mul_norm_of_isCover_sphere_of_subset_sphere`: a bound for a seminorm from
  its values on a net.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.43.
* S. Mendelson, A. Pajor and N. Tomczak-Jaegermann, *Uniform uncertainty principle for Bernoulli and
  subgaussian ensembles*, Constr. Approx. 28 (2008), 277–289.
-/

open Metric Set
open scoped NNReal InnerProductSpace Pointwise

public section

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Set E} {r : ℝ}

/-- **A ball in a closed convex hull.** If every continuous linear functional `f` takes values above
every number `b < r ‖f‖` on `N`, then the closed convex hull of `N` contains the ball of
radius `r`. -/
theorem closedBall_subset_closure_convexHull_of_forall_exists_lt
    (h : ∀ f : StrongDual ℝ E, ∀ b < r * ‖f‖, ∃ a ∈ N, b < f a) :
    closedBall 0 r ⊆ closure (convexHull ℝ N) := by
  intro x hx
  by_contra hxN
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ N).closure isClosed_closure hxN
  have hfx : f x ≤ r * ‖f‖ := by
    refine (le_abs_self _).trans ((f.le_opNorm x).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hx) (norm_nonneg f)
  obtain ⟨a, ha, hua⟩ := h f u (hux.trans_le hfx)
  exact (hfu a (subset_closure (subset_convexHull ℝ N ha))).not_gt hua

/-- A nonzero functional takes values above every number below its norm at unit vectors. -/
private lemma exists_norm_eq_one_lt_apply (f : StrongDual ℝ E) (hf : f ≠ 0) {b : ℝ}
    (hb : b < ‖f‖) : ∃ y, ‖y‖ = 1 ∧ b < f y := by
  by_contra! h
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h0
    exact hf (ContinuousLinearMap.ext h0)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have habs (y : E) (hy : ‖y‖ = 1) : ‖f y‖ ≤ b :=
    abs_le.2 ⟨by linarith only [h (-y) (by simpa using hy), map_neg f y], h y hy⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (habs _ (norm_smul_inv_norm (𝕜 := ℝ) hz0))
  exact hb.not_ge (f.opNorm_le_of_unit_norm hb0 habs)

/-- **The closed convex hull of a `δ`-net of the unit sphere** contains the ball of radius `1 - δ`.
The points of the net need not be unit vectors. -/
theorem Metric.IsCover.closedBall_subset_closure_convexHull [Nontrivial E] {δ : ℝ≥0}
    (hN : IsCover δ (sphere (0 : E) 1) N) :
    closedBall 0 (1 - δ : ℝ) ⊆ closure (convexHull ℝ N) := by
  refine closedBall_subset_closure_convexHull_of_forall_exists_lt fun f b hb ↦ ?_
  have hb' : b + δ * ‖f‖ < ‖f‖ := by linarith only [hb]
  obtain ⟨y, hy, hby⟩ : ∃ y, ‖y‖ = 1 ∧ b + δ * ‖f‖ < f y := by
    rcases eq_or_ne f 0 with rfl | hf
    · obtain ⟨y, hy⟩ := exists_norm_eq E zero_le_one
      exact ⟨y, hy, by simpa using hb'⟩
    · exact exists_norm_eq_one_lt_apply f hf hb'
  obtain ⟨a, ha, hya⟩ := hN (mem_sphere_zero_iff_norm.2 hy)
  refine ⟨a, ha, ?_⟩
  have h1 : f y - f a ≤ ‖f‖ * δ := by
    rw [← map_sub]
    refine (le_abs_self _).trans (f.le_opNorm_of_le ?_)
    rw [← dist_eq_norm]
    exact edist_le_coe.1 hya
  linarith only [h1, hby]

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Set E}

/-- Bessel's inequality for a functional `f` and the orthogonal vectors `y` and `z`, without a
vector that represents `f`. If `y` is a unit vector, then
`f z ^ 2 + f y ^ 2 ‖z‖ ^ 2 ≤ ‖f‖ ^ 2 ‖z‖ ^ 2`. -/
theorem StrongDual.apply_sq_add_apply_sq_mul_norm_sq_le (f : StrongDual ℝ E) {y z : E}
    (hy : ‖y‖ = 1) (hyz : ⟪y, z⟫_ℝ = 0) : f z ^ 2 + f y ^ 2 * ‖z‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2 := by
  set T := f z ^ 2 + f y ^ 2 * ‖z‖ ^ 2
  have hT : 0 ≤ T := by positivity
  set w := (f y * ‖z‖ ^ 2) • y + f z • z
  have hfw : f w = T := by
    simp only [w, T, map_add, map_smul, smul_eq_mul]
    ring
  have hw : ‖w‖ ^ 2 = ‖z‖ ^ 2 * T := by
    simp only [w, T, norm_add_sq_real, inner_smul_left, inner_smul_right, hyz, norm_smul, hy,
      mul_pow, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h := pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm w) 2
  rw [mul_pow, hw, hfw, Real.norm_of_nonneg hT] at h
  rcases hT.eq_or_lt with hT0 | hT0
  · rw [← hT0]
    positivity
  · exact le_of_mul_le_mul_right (by linarith only [h]) hT0

/-- A functional at a unit vector `a` near the unit vector `y`. If `f y` is close to `‖f‖`, the
lower bound is close to `(1 - δ ^ 2 / 2) ‖f‖`. -/
private lemma le_apply_of_norm_sub_le (f : StrongDual ℝ E) {y a : E} (hy : ‖y‖ = 1) (ha : ‖a‖ = 1)
    {δ : ℝ} (hya : ‖y - a‖ ≤ δ) (hfy : 0 ≤ f y) :
    (1 - δ ^ 2 / 2) * f y - δ * √(‖f‖ ^ 2 - f y ^ 2) ≤ f a := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hya
  set c := ⟪y, a⟫_ℝ
  have hc : 2 - 2 * c ≤ δ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hya 2
    rw [norm_sub_sq_real, hy, ha] at h
    linarith only [h]
  set z := a - c • y
  have hyz : ⟪y, z⟫_ℝ = 0 := by
    simp [z, c, inner_sub_right, inner_smul_right, hy]
  have hz : ‖z‖ ^ 2 = 1 - c ^ 2 := by
    have h : ⟪a, y⟫_ℝ = c := real_inner_comm _ _
    simp only [z, norm_sub_sq_real, ha, inner_smul_right, h, norm_smul, hy, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have hzδ : ‖z‖ ≤ δ := by
    refine (sq_le_sq₀ (norm_nonneg _) hδ).1 ?_
    rw [hz]
    linarith only [hc, sq_nonneg (1 - c)]
  have hfz : |f z| ≤ δ * √(‖f‖ ^ 2 - f y ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hzδ (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.abs_le_sqrt ?_
    linarith only [f.apply_sq_add_apply_sq_mul_norm_sq_le hy hyz]
  have hfa : f a = c * f y + f z := by simp [z]
  rw [hfa]
  linarith only [(abs_le.1 hfz).1, mul_le_mul_of_nonneg_right hc hfy]

/-- **The closed convex hull of a `δ`-net of unit vectors in an inner product space** contains the
ball of radius `1 - δ ^ 2 / 2`. -/
theorem Metric.IsCover.closedBall_subset_closure_convexHull_of_subset_sphere [Nontrivial E]
    {δ : ℝ≥0} (hN : IsCover δ (sphere (0 : E) 1) N) (hNs : N ⊆ sphere 0 1) :
    closedBall 0 (1 - (δ : ℝ) ^ 2 / 2) ⊆ closure (convexHull ℝ N) := by
  refine closedBall_subset_closure_convexHull_of_forall_exists_lt fun f b hb ↦ ?_
  obtain ⟨y, hy, hfy, hby⟩ : ∃ y, ‖y‖ = 1 ∧ 0 ≤ f y ∧
      b < (1 - (δ : ℝ) ^ 2 / 2) * f y - δ * √(‖f‖ ^ 2 - f y ^ 2) := by
    rcases eq_or_ne f 0 with rfl | hf
    · obtain ⟨y, hy⟩ := exists_norm_eq E zero_le_one
      exact ⟨y, hy, by simp, by simpa using hb⟩
    have hcont : Continuous fun s : ℝ ↦
        (1 - (δ : ℝ) ^ 2 / 2) * s - δ * √(‖f‖ ^ 2 - s ^ 2) := by fun_prop
    have hev := (hcont.tendsto ‖f‖).eventually_const_lt (u := b) (by simpa using hb)
    obtain ⟨s₀, hs₀, hs⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, norm_pos_iff.2 hf⟩
    obtain ⟨y, hy, hlt⟩ := exists_norm_eq_one_lt_apply f hf (max_lt hs₀ (norm_pos_iff.2 hf))
    refine ⟨y, hy, ((le_max_right _ _).trans_lt hlt).le,
      hs ⟨(le_max_left _ _).trans_lt hlt, ?_⟩⟩
    simpa [hy] using (le_abs_self _).trans (f.le_opNorm y)
  obtain ⟨a, ha, hya⟩ := hN (mem_sphere_zero_iff_norm.2 hy)
  refine ⟨a, ha, hby.trans_le (le_apply_of_norm_sub_le f hy
    (mem_sphere_zero_iff_norm.1 (hNs ha)) ?_ hfy)⟩
  rw [← dist_eq_norm]
  exact edist_le_coe.1 hya

/-- **The unit sphere is contained in twice the convex hull of a finite `δ`-net** of unit vectors,
`δ ≤ 1` (Boucheron, Lugosi and Massart, Exercise 13.43). -/
theorem Metric.IsCover.sphere_subset_two_smul_convexHull {δ : ℝ≥0}
    (hN : IsCover δ (sphere (0 : E) 1) N) (hNs : N ⊆ sphere 0 1) (hfin : N.Finite) (hδ : δ ≤ 1) :
    sphere 0 1 ⊆ (2 : ℝ) • convexHull ℝ N := by
  intro x hx
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have : Nontrivial E := ⟨x, 0, by rintro rfl; simp at hx1⟩
  have hδ' : (δ : ℝ) ^ 2 ≤ 1 := pow_le_one₀ δ.coe_nonneg hδ
  refine mem_smul_set.2 ⟨(2⁻¹ : ℝ) • x, ?_, by simp [smul_smul]⟩
  rw [← (hfin.isClosed_convexHull ℝ).closure_eq]
  refine hN.closedBall_subset_closure_convexHull_of_subset_sphere hNs ?_
  rw [mem_closedBall_zero_iff, norm_smul, hx1]
  norm_num
  linarith only [hδ']

/-- **Upper bound for a seminorm from a net of the sphere** of an inner product space. If `p ≤ a` on
a `δ`-net of unit vectors, then `p x ≤ a / (1 - δ ^ 2 / 2) ‖x‖`. In a normed space the constant is
`1 / (1 - δ)`, see `Seminorm.apply_le_div_mul_norm_of_isCover_sphere` in Tau Ceti. -/
theorem Seminorm.apply_le_div_mul_norm_of_isCover_sphere_of_subset_sphere (p : Seminorm ℝ E)
    (hp : Continuous p) {δ : ℝ≥0} {a : ℝ} (hN : IsCover δ (sphere (0 : E) 1) N)
    (hNs : N ⊆ sphere 0 1) (hδ : (δ : ℝ) ^ 2 < 2) (ha : ∀ z ∈ N, p z ≤ a) (x : E) :
    p x ≤ a / (1 - (δ : ℝ) ^ 2 / 2) * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : Nontrivial E := ⟨x, 0, hx⟩
  have hr : 0 < 1 - (δ : ℝ) ^ 2 / 2 := by linarith only [hδ]
  have hsub : closure (convexHull ℝ N) ⊆ {z | p z ≤ a} :=
    closure_minimal (convexHull_min ha (by simpa using p.convexOn.convex_le a))
      (isClosed_le hp continuous_const)
  have hmem : ((1 - (δ : ℝ) ^ 2 / 2) / ‖x‖) • x ∈ Metric.closedBall 0 (1 - (δ : ℝ) ^ 2 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  have h := hsub (hN.closedBall_subset_closure_convexHull_of_subset_sphere hNs hmem)
  rw [mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at h
  have hx' := norm_pos_iff.2 hx
  calc p x = (1 - (δ : ℝ) ^ 2 / 2) / ‖x‖ * p x * (‖x‖ / (1 - (δ : ℝ) ^ 2 / 2)) := by field
    _ ≤ a * (‖x‖ / (1 - (δ : ℝ) ^ 2 / 2)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end Inner
