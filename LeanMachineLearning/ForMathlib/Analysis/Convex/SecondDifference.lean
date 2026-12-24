/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# Differentiability of convex functions from second differences

A convex function `f` that is continuous at `x` has a supporting affine function at `x`. So `f` is
Fréchet differentiable at `x` as soon as `f (x + v) + f (x - v) - 2 f x = o(‖v‖)`. In finite
dimension the second differences along the vectors of a basis control all others, so a convex
function that is differentiable along every line through `x` is Fréchet differentiable at `x`.

The bound on the second difference is stable under infima and pointwise limits, unlike
differentiability itself. See `Semiconcave.lean` for functions of one real variable.

## Main results

* `ConvexOn.differentiableAt_of_isLittleO`: the criterion by second differences.
* `ConvexOn.differentiableAt_of_forall_line`: in finite dimension, a convex function that is
  differentiable along lines is differentiable.
-/

@[expose] public section

open Asymptotics Filter Set Topology

/-- The second differences of a convex function are nonnegative. -/
theorem ConvexOn.two_mul_le_add_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Set V}
    {f : V → ℝ} {x v : V} (hf : ConvexOn ℝ s f) (h1 : x + v ∈ s) (h2 : x - v ∈ s) :
    2 * f x ≤ f (x + v) + f (x - v) := by
  have h := hf.2 h1 h2 one_half_pos.le one_half_pos.le (add_halves 1)
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul] at h
  norm_num at h
  linarith

/-- For a convex function the sum of the values at two inner points is at most the sum at the outer
points with the same mean. -/
theorem ConvexOn.add_le_add_of_add_eq {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x y z w : ℝ} (hx : x ∈ s) (hw : w ∈ s) (hxy : x ≤ y) (hyw : y ≤ w) (h : y + z = x + w) :
    f y + f z ≤ f x + f w := by
  rcases (hxy.trans hyw).eq_or_lt with rfl | hxw
  · obtain rfl : y = x := le_antisymm hyw hxy
    obtain rfl : z = y := by linarith
    rfl
  have h0 : 0 < w - x := sub_pos.2 hxw
  have ha : 0 ≤ (w - y) / (w - x) := div_nonneg (by linarith) h0.le
  have hb : 0 ≤ (y - x) / (w - x) := div_nonneg (by linarith) h0.le
  have hab : (w - y) / (w - x) + (y - x) / (w - x) = 1 := by field_simp; ring
  have h1 := hf.2 hx hw ha hb hab
  have h2 := hf.2 hx hw hb ha (by rw [add_comm, hab])
  have e1 : (w - y) / (w - x) * x + (y - x) / (w - x) * w = y := by field_simp; ring
  have e2 : (y - x) / (w - x) * x + (w - y) / (w - x) * w = z := by
    rw [show z = x + w - y by linarith]
    field_simp
    ring
  simp only [smul_eq_mul, e1, e2] at h1 h2
  calc f y + f z ≤ ((w - y) / (w - x) + (y - x) / (w - x)) * (f x + f w) := by linarith
    _ = f x + f w := by rw [hab, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {x : E}

omit [NormedSpace ℝ E] in
private theorem eventually_add_mem_and_sub_mem (hs : s ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 (0 : E), x + v ∈ s ∧ x - v ∈ s :=
  ((continuous_const.add continuous_id).continuousAt.eventually_mem (by simpa using hs)).and
    ((continuous_const.sub continuous_id).continuousAt.eventually_mem (by simpa using hs))

/-- **A convex function with small second differences is differentiable:** if `f` is convex near `x`
and continuous at `x`, and `f (x + v) + f (x - v) - 2 f x = o(‖v‖)`, then `f` is Fréchet
differentiable at `x`. -/
theorem ConvexOn.differentiableAt_of_isLittleO (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hc : ContinuousAt f x)
    (h : (fun v => f (x + v) + f (x - v) - 2 * f x) =o[𝓝 0] fun v => v) :
    DifferentiableAt ℝ f x := by
  obtain ⟨p, hp⟩ := hf.exists_continuousLinearMap_add_le hs hc
  refine ⟨p, hasFDerivAt_iff_isLittleO_nhds_zero.2 (IsBigO.trans_isLittleO (.of_bound 1 ?_) h)⟩
  filter_upwards [eventually_add_mem_and_sub_mem hs] with v hv
  have h1 := hp _ hv.1
  have h2 := hp _ hv.2
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel_left, map_neg] at h2
  rw [one_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  linarith

/-- The second difference of a convex function in the direction `∑ j, c j • b j` is at most the mean
of the second differences in the `n` directions `(n * c j) • b j`. -/
theorem ConvexOn.add_sub_two_mul_le_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [Nonempty ι] {s : Set V} {f : V → ℝ} (hf : ConvexOn ℝ s f) {x : V} (w : ι → V)
    (hw : ∀ j, x + (Fintype.card ι : ℝ) • w j ∈ s ∧ x - (Fintype.card ι : ℝ) • w j ∈ s) :
    f (x + ∑ j, w j) + f (x - ∑ j, w j) - 2 * f x ≤ ∑ j, (Fintype.card ι : ℝ)⁻¹ *
      (f (x + (Fintype.card ι : ℝ) • w j) + f (x - (Fintype.card ι : ℝ) • w j) - 2 * f x) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have hcard : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp
  have h1 := hf.map_sum_le (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (fun _ _ => by positivity) hcard fun j _ => (hw j).1
  have h2 := hf.map_sum_le (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (fun _ _ => by positivity) hcard fun j _ => (hw j).2
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hcard, one_smul, inv_smul_smul₀ hn, smul_eq_mul] at h1 h2
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hcard, one_mul]
  linarith

/-- **A convex function on a finite-dimensional space that is differentiable along every line
through `x` is Fréchet differentiable at `x`.** -/
theorem ConvexOn.differentiableAt_of_forall_line [FiniteDimensional ℝ E] (hf : ConvexOn ℝ s f)
    (hs : s ∈ 𝓝 x) (h : ∀ v, DifferentiableAt ℝ (fun t : ℝ => f (x + t • v)) 0) :
    DifferentiableAt ℝ f x := by
  let b := Module.finBasis ℝ E
  set n := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.1 hn
    exact (hasFDerivAt_of_subsingleton f x).differentiableAt
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiff (v : E) : (fun t : ℝ => f (x + t • v) + f (x - t • v) - 2 * f x) =o[𝓝 0]
      fun t => t := by
    have h1 := hasDerivAt_iff_isLittleO_nhds_zero.1 (h v).hasDerivAt
    have h2 := (h1.comp_tendsto (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)).trans_isBigO
      (isBigO_refl (fun t : ℝ => t) _).neg_left
    refine (h1.add h2).congr_left fun t => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, neg_smul, smul_eq_mul,
      ← sub_eq_add_neg]
    ring
  have hcoord (j : Fin n) : (fun v => (n : ℝ) * b.repr v j) =O[𝓝 0] fun v : E => v :=
    ((LinearMap.toContinuousLinearMap (b.coord j)).isBigO_id _).const_mul_left _
  have hsum : (fun v : E => ∑ j, (n : ℝ)⁻¹ * (f (x + ((n : ℝ) * b.repr v j) • b j) +
      f (x - ((n : ℝ) * b.repr v j) • b j) - 2 * f x)) =o[𝓝 0] fun v => v :=
    IsLittleO.fun_sum fun j _ => (((hdiff (b j)).comp_tendsto
      ((hcoord j).trans_tendsto tendsto_id)).trans_isBigO (hcoord j)).const_mul_left _
  refine hf.differentiableAt_of_isLittleO hs (hf.continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hs)))
    (IsBigO.trans_isLittleO (.of_bound 1 ?_) hsum)
  have hmem : ∀ᶠ v in 𝓝 (0 : E), ∀ j, x + ((n : ℝ) * b.repr v j) • b j ∈ s ∧
      x - ((n : ℝ) * b.repr v j) • b j ∈ s := eventually_all.2 fun j => by
    have h0 := ((hcoord j).trans_tendsto tendsto_id).smul_const (b j)
    rw [zero_smul] at h0
    exact h0.eventually (eventually_add_mem_and_sub_mem hs)
  filter_upwards [eventually_add_mem_and_sub_mem hs, hmem] with v hv hv'
  have h := hf.add_sub_two_mul_le_sum (x := x) (fun j => b.repr v j • b j)
    fun j => by simpa only [Fintype.card_fin, smul_smul] using hv' j
  simp only [b.sum_repr, Fintype.card_fin, smul_smul] at h
  have h0 := hf.two_mul_le_add_sub hv.1 hv.2
  rwa [one_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
