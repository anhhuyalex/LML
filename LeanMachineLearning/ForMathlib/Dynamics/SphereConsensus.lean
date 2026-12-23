/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Dynamics.Consensus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic

/-!
# Clustering of self-attention dynamics on the sphere

In the model of Geshkovski, Letrouit, Polyanskiy and Rigollet the tokens of a transformer are unit
vectors `x_i` which move by `x_i' = V_i - ⟪V_i, x_i⟫ x_i`, where `V_i = ∑ j, a_ij x_j` is an average
of the tokens with attention weights `a_ij`. This file proves that the tokens converge to one point
at an exponential rate if they start in an open hemisphere.

Only two properties of the weights are used: they are nonnegative, and two different tokens always
share a total weight of at least `ρ > 0`. The weights may depend on time and on the tokens in any
way, they need not be symmetric, and the inner product space is arbitrary.

The proof uses the gnomonic projection `y_i = x_i / ⟪w, x_i⟫`, which turns the equation into the
linear consensus dynamics `y_i' = ∑ j, a_ij (⟪w, x_j⟫ / ⟪w, x_i⟫) (y_j - y_i)`.

## Main statements

* `le_inner_of_sphere_consensus`: the hemisphere is preserved.
* `exists_forall_norm_sub_le_of_sphere_consensus`: convergence to one point, with a rate.
* `exists_forall_norm_sub_le_of_softmax_attention`: softmax weights with bounded scores.

## References

* B. Geshkovski, C. Letrouit, Y. Polyanskiy, P. Rigollet, *A mathematical perspective on
  transformers*, arXiv:2312.10794, Lemma 6.4.
-/

@[expose] public section

open Set NormedSpace
open scoped RealInnerProductSpace

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : ℝ → ι → ι → ℝ} {x : ℝ → ι → H} {w : H} {s c ρ : ℝ}
  (hx : ∀ t ∈ Ici s, ∀ i, HasDerivWithinAt (x · i)
    (∑ j, a t i j • x t j - ⟪∑ j, a t i j • x t j, x t i⟫ • x t i) (Ici s) t)
  (hx1 : ∀ t ∈ Ici s, ∀ i, ‖x t i‖ = 1) (ha : ∀ t ∈ Ici s, ∀ i j, 0 ≤ a t i j)
  (hc : 0 < c) (hw : ∀ i, c ≤ ⟪w, x s i⟫)

include hx hx1 ha hc hw

/-- **The hemisphere is preserved.** If all points have an inner product at least `c > 0` with `w`
at the initial time, then they keep this property. -/
theorem le_inner_of_sphere_consensus {t : ℝ} (ht : t ∈ Ici s) (i : ι) : c ≤ ⟪w, x t i⟫ := by
  have key (ε : ℝ) (hε : 0 < ε) (hεc : ε * (1 + (t - s)) < c) :
      -⟪w, x t i⟫ ≤ -c + ε * (1 + (t - s)) := by
    refine forall_le_of_deriv_right_lt_deriv_boundary (a := s) (b := t)
      (w := fun t i => -⟪w, x t i⟫) (B := fun t => -c + ε * (1 + (t - s))) (B' := fun _ => ε)
      (w' := fun t i => -⟪w, ∑ j, a t i j • x t j - ⟪∑ j, a t i j • x t j, x t i⟫ • x t i⟫)
      (fun i r hr => ?_) (fun r hr i => ?_) (fun i => ?_) (by fun_prop) (fun r _ => ?_)
      (fun r hr i hi hB => ?_) ⟨ht, le_rfl⟩ i
    · exact ((innerSL ℝ w).continuous.continuousAt.comp_continuousWithinAt
        (hx r hr.1 i).continuousWithinAt).neg.mono Icc_subset_Ici_self
    · exact ((innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt r
        ((hx r hr.1 i).mono (Ici_subset_Ici.2 hr.1))).neg
    · have := hw i
      simp only [sub_self, add_zero, mul_one]
      linarith
    · simpa using (((hasDerivAt_id r).sub_const s).const_add 1 |>.const_mul ε
        |>.const_add (-c)).hasDerivWithinAt
    · have hm : 0 < ⟪w, x r i⟫ := by
        have : ε * (1 + (r - s)) ≤ ε * (1 + (t - s)) := by
          have := hr.2.le
          gcongr
        linarith
      refine lt_of_le_of_lt (neg_nonpos.2 ?_) hε
      rw [inner_sub_right, inner_sum, sum_inner, inner_smul_right, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [inner_smul_right, real_inner_smul_left, mul_assoc, ← mul_sub]
      refine mul_nonneg (ha r hr.1 i j) (sub_nonneg.2 ?_)
      have h1 : ⟪x r j, x r i⟫ ≤ 1 := by
        simpa [hx1 r hr.1] using real_inner_le_norm (x r j) (x r i)
      calc ⟪x r j, x r i⟫ * ⟪w, x r i⟫ ≤ 1 * ⟪w, x r i⟫ := by gcongr
        _ ≤ ⟪w, x r j⟫ := by linarith [hi j]
  have h1 : 0 < 1 + (t - s) := by linarith [mem_Ici.1 ht]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hmin : 0 < min c δ / 2 := by positivity
  have h2 : min c δ / 2 / (1 + (t - s)) * (1 + (t - s)) = min c δ / 2 :=
    div_mul_cancel₀ _ h1.ne'
  have := key (min c δ / 2 / (1 + (t - s))) (by positivity)
    (by rw [h2]; linarith [min_le_left c δ])
  rw [h2] at this
  linarith [min_le_right c δ]

/-- The gnomonic projection turns the dynamics on the sphere into the linear consensus dynamics. -/
theorem hasDerivWithinAt_gnomonic {t : ℝ} (ht : t ∈ Ici s) (i : ι) :
    HasDerivWithinAt (fun t => (⟪w, x t i⟫)⁻¹ • x t i)
      (∑ j, (a t i j * (⟪w, x t j⟫ / ⟪w, x t i⟫)) •
        ((⟪w, x t j⟫)⁻¹ • x t j - (⟪w, x t i⟫)⁻¹ • x t i)) (Ici s) t := by
  have hm (j : ι) : ⟪w, x t j⟫ ≠ 0 :=
    (hc.trans_le (le_inner_of_sphere_consensus hx hx1 ha hc hw ht j)).ne'
  have hd : HasDerivWithinAt (fun t => ⟪w, x t i⟫) _ (Ici s) t :=
    (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht i)
  have hrhs : ∑ j, (a t i j * (⟪w, x t j⟫ / ⟪w, x t i⟫)) •
      ((⟪w, x t j⟫)⁻¹ • x t j - (⟪w, x t i⟫)⁻¹ • x t i) = (⟪w, x t i⟫)⁻¹ • ∑ j, a t i j • x t j -
        (⟪w, ∑ j, a t i j • x t j⟫ / ⟪w, x t i⟫ ^ 2) • x t i := by
    rw [Finset.smul_sum, inner_sum, Finset.sum_div, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hm i
    have hj := hm j
    rw [real_inner_smul_right]
    match_scalars <;> field_simp
  refine ((hd.inv (hm i)).smul (hx t ht i)).congr_deriv ?_
  have hi := hm i
  rw [hrhs, innerSL_apply_apply, inner_sub_right, real_inner_smul_right]
  simp only [Pi.inv_apply]
  match_scalars <;> field_simp
  ring

/-- **Clustering in a hemisphere.** Let the unit vectors `x_i` move by
`x_i' = V_i - ⟪V_i, x_i⟫ x_i` with `V_i = ∑ j, a_ij x_j` and nonnegative weights. Suppose that two
different points always share a total weight of at least `ρ > 0`, and that `c ≤ ⟪w, x_i⟫` at the
initial time for a unit vector `w` and `c > 0`. Then all points converge to one point of the
sphere at the rate `c ρ`. -/
theorem exists_forall_norm_sub_le_of_sphere_consensus [Nonempty ι] (hw1 : ‖w‖ = 1) (hρ0 : 0 < ρ)
    (hρ : ∀ t ∈ Ici s, ∀ i k, i ≠ k → ρ ≤ ∑ j, min (a t i j) (a t k j)) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ t ∈ Ici s, ∀ i,
      ‖x t i - z‖ ≤ 4 / c * Real.exp (-(c * ρ) * (t - s)) := by
  have hm := fun t (ht : t ∈ Ici s) => le_inner_of_sphere_consensus hx hx1 ha hc hw ht
  have hm0 := fun t (ht : t ∈ Ici s) i => hc.trans_le (hm t ht i)
  have hm1 (t : ℝ) (ht : t ∈ Ici s) (i : ι) : ⟪w, x t i⟫ ≤ 1 := by
    simpa [hw1, hx1 t ht] using real_inner_le_norm w (x t i)
  have hy := fun t (ht : t ∈ Ici s) => hasDerivWithinAt_gnomonic hx hx1 ha hc hw ht
  have hnorm (i : ι) : ‖(⟪w, x s i⟫)⁻¹ • x s i‖ ≤ c⁻¹ := by
    rw [norm_smul, hx1 s self_mem_Ici, mul_one, norm_inv, Real.norm_of_nonneg
      (hm0 s self_mem_Ici i).le]
    exact inv_anti₀ hc (hw i)
  have hover (t : ℝ) (ht : t ∈ Ici s) (i k : ι) (hik : i ≠ k) : c * ρ ≤
      ∑ j, min (a t i j * (⟪w, x t j⟫ / ⟪w, x t i⟫)) (a t k j * (⟪w, x t j⟫ / ⟪w, x t k⟫)) := by
    refine (mul_le_mul_of_nonneg_left (hρ t ht i k hik) hc.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle (i' : ι) : c * a t i' j ≤ a t i' j * (⟪w, x t j⟫ / ⟪w, x t i'⟫) := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (hm0 t ht i')).2 ?_) (ha t ht i' j)
      exact (mul_le_of_le_one_right hc.le (hm1 t ht i')).trans (hm t ht j)
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le).trans (hle i))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans (hle k))
  have hinit (i k : ι) : ‖(⟪w, x s i⟫)⁻¹ • x s i - (⟪w, x s k⟫)⁻¹ • x s k‖ ≤ 2 / c :=
    (norm_sub_le _ _).trans ((add_le_add (hnorm i) (hnorm k)).trans_eq (by ring))
  obtain ⟨z, hz, hzy⟩ := exists_forall_norm_sub_le_of_consensus (δ := 2 / c) (ρ := c * ρ)
    (fun i t ht => (hy t ht i).continuousWithinAt)
    (fun t ht i => (hy t ht i).mono (Ici_subset_Ici.2 ht))
    (fun t ht i j => mul_nonneg (ha t ht i j)
      (div_nonneg (hm0 t ht j).le (hm0 t ht i).le)) (by positivity) hover hinit
  have hwz : ⟪w, z⟫ = 1 := by
    refine convexHull_min (t := {v | ⟪w, v⟫ = 1}) ?_
      (convex_hyperplane (innerSL ℝ w).toLinearMap.isLinear 1) hz
    rintro _ ⟨i, rfl⟩
    rw [mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ (hm0 s self_mem_Ici i).ne']
  have hz0 : z ≠ 0 := fun h => by simp [h] at hwz
  refine ⟨normalize z, norm_normalize hz0, fun t ht i => ?_⟩
  have hmi := hm0 t ht i
  have hxz : x t i - ⟪w, x t i⟫ • z = ⟪w, x t i⟫ • ((⟪w, x t i⟫)⁻¹ • x t i - z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hmi.ne', one_smul]
  rw [← normalize_smul_of_pos hmi z, ← dist_eq_norm]
  calc dist (x t i) (normalize (⟪w, x t i⟫ • z))
    _ ≤ 2 * dist (x t i) (⟪w, x t i⟫ • z) := dist_normalize_le_two_mul_dist (hx1 t ht i) _
    _ = 2 * (⟪w, x t i⟫ * ‖(⟪w, x t i⟫)⁻¹ • x t i - z‖) := by
      rw [dist_eq_norm, hxz, norm_smul, Real.norm_of_nonneg hmi.le]
    _ ≤ 2 * (1 * (2 / c * Real.exp (-(c * ρ) * (t - s)))) := by
      gcongr
      · exact hm1 t ht i
      · exact hzy t ht i
    _ = 4 / c * Real.exp (-(c * ρ) * (t - s)) := by ring

omit hx hx1 ha hc hw in
/-- Softmax weights of scores bounded by `R` are at least `exp (-2 R)` divided by the number of
points. -/
theorem exp_neg_two_mul_div_card_le_softmax {z : ι → ℝ} {R : ℝ} (hz : ∀ j, |z j| ≤ R) (i : ι) :
    Real.exp (-(2 * R)) / Fintype.card ι ≤ TauCeti.softmax z i := by
  have hsum : 0 < ∑ j, Real.exp (z j) := Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hle : ∑ j, Real.exp (z j) ≤ Fintype.card ι * Real.exp R := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Real.exp_le_exp.2 ((le_abs_self _).trans (hz j))
  rw [TauCeti.softmax_apply, div_le_div_iff₀ hcard hsum]
  calc Real.exp (-(2 * R)) * ∑ j, Real.exp (z j)
    _ ≤ Real.exp (-(2 * R)) * (Fintype.card ι * Real.exp R) := by gcongr
    _ = Real.exp (-R) * Fintype.card ι := by
      rw [mul_left_comm, ← Real.exp_add, mul_comm]
      ring_nf
    _ ≤ Real.exp (z i) * Fintype.card ι := by
      gcongr
      exact neg_le_of_abs_le (hz i)

omit hx ha in
/-- **Clustering for softmax attention.** If the attention weights are the softmax of scores
`S_ij(t)` bounded by `R`, then unit vectors which start in the open hemisphere around `w` converge
to one point at the rate `c exp (-2 R)`. The scores may be `⟪Q x_i, K x_j⟫` for any bounded maps `Q`
and `K`. -/
theorem exists_forall_norm_sub_le_of_softmax_attention [Nonempty ι] {S : ℝ → ι → ι → ℝ} {R : ℝ}
    (hx : ∀ t ∈ Ici s, ∀ i, HasDerivWithinAt (x · i)
      (∑ j, TauCeti.softmax (S t i) j • x t j -
        ⟪∑ j, TauCeti.softmax (S t i) j • x t j, x t i⟫ • x t i) (Ici s) t)
    (hS : ∀ t ∈ Ici s, ∀ i j, |S t i j| ≤ R) (hw1 : ‖w‖ = 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ t ∈ Ici s, ∀ i,
      ‖x t i - z‖ ≤ 4 / c * Real.exp (-(c * Real.exp (-(2 * R))) * (t - s)) := by
  refine exists_forall_norm_sub_le_of_sphere_consensus (a := fun t i => TauCeti.softmax (S t i))
    hx hx1 (fun t _ i j => (TauCeti.softmax_pos _ j).le) hc hw hw1 (Real.exp_pos _)
    fun t ht i k _ => ?_
  calc Real.exp (-(2 * R))
    _ = ∑ _j : ι, Real.exp (-(2 * R)) / Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      le_min (exp_neg_two_mul_div_card_le_softmax (hS t ht i) j)
        (exp_neg_two_mul_div_card_le_softmax (hS t ht k) j)

omit hx ha in
/-- **Clustering of the self-attention dynamics in a hemisphere.** This is the case of the scores
`β ⟪x_i, x_j⟫`, with an explicit rate `c exp (-2 |β|)`, for every real `β`. -/
theorem exists_forall_norm_sub_le_of_selfAttention [Nonempty ι] {β : ℝ}
    (hx : ∀ t ∈ Ici s, ∀ i, HasDerivWithinAt (x · i)
      (∑ j, TauCeti.softmax (fun j => β * ⟪x t i, x t j⟫) j • x t j -
        ⟪∑ j, TauCeti.softmax (fun j => β * ⟪x t i, x t j⟫) j • x t j, x t i⟫ • x t i) (Ici s) t)
    (hw1 : ‖w‖ = 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ t ∈ Ici s, ∀ i,
      ‖x t i - z‖ ≤ 4 / c * Real.exp (-(c * Real.exp (-(2 * |β|))) * (t - s)) :=
  exists_forall_norm_sub_le_of_softmax_attention (S := fun t i j => β * ⟪x t i, x t j⟫) hx1 hc hw hx
    (fun t ht i j => by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      simpa [hx1 t ht] using abs_real_inner_le_norm (x t i) (x t j)) hw1
