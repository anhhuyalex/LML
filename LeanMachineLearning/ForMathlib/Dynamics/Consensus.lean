/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Dynamics.MaximumPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Complex.Exponential

/-!
# Exponential convergence to consensus

A finite family of points of a normed space moves by `y_i' = ∑ j, a_ij (y_j - y_i)` with nonnegative
weights which may depend on time. If two different points always share a total weight of at least
`ρ`, that is `ρ ≤ ∑ j, min a_ij a_kj`, then the diameter of the family decays like `exp (-ρ t)`, and
all points converge to one point. The weights need not be symmetric, continuous or bounded, and the
space need not be complete.

## Main statements

* `norm_sub_le_mul_exp_of_consensus`: exponential decay of the diameter.
* `mem_convexHull_of_consensus`: the points stay in the convex hull of their initial positions.
* `exists_forall_norm_sub_le_of_consensus`: exponential convergence to one point.

## References

* S. Motsch, E. Tadmor, *Heterophilious dynamics enhances consensus*, arXiv:1301.4123,
  Proposition 2.1 and Theorem 2.2.
-/

@[expose] public section

open Filter Set
open scoped Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ℝ → ι → ι → ℝ} {y : ℝ → ι → E} {s ρ : ℝ}

/-- The contraction at a pair of points where a linear functional has its largest difference. -/
theorem sum_mul_sub_sub_sum_mul_sub_le {b b' u : ι → ℝ} {m M : ℝ} (hm : ∀ j, m ≤ u j)
    (hM : ∀ j, u j ≤ M) :
    ∑ j, b j * (u j - M) - ∑ j, b' j * (u j - m) ≤ -(∑ j, min (b j) (b' j)) * (M - m) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (b j) (b' j)) (sub_nonneg.2 (hM j))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (b j) (b' j)) (sub_nonneg.2 (hm j))
  linarith

variable (hc : ∀ i, ContinuousOn (y · i) (Ici s))
  (hy : ∀ t ∈ Ici s, ∀ i, HasDerivWithinAt (y · i) (∑ j, a t i j • (y t j - y t i)) (Ici t) t)
  (ha : ∀ t ∈ Ici s, ∀ i j, 0 ≤ a t i j)

include hc hy

include ha in
/-- Along the consensus dynamics an upper bound for a linear functional is preserved. -/
theorem apply_le_of_consensus (f : StrongDual ℝ E) {δ : ℝ} (hδ : ∀ i, f (y s i) ≤ δ) {t : ℝ}
    (ht : t ∈ Ici s) (i : ι) : f (y t i) ≤ δ := by
  have h := forall_le_mul_exp_of_deriv_right_le (K := 0) (w := fun t i => f (y t i))
    (fun i => f.continuous.comp_continuousOn (hc i))
    (fun t ht i => f.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht i)) hδ (fun t ht i hi => ?_) ht i
  · simpa using h
  · rw [zero_mul, map_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [map_smul, map_sub, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (ha t ht i j) (sub_nonpos.2 (hi j))

/-- **Exponential decay of the diameter.** If two different points always share a total weight of at
least `ρ`, then their distances decay at the rate `ρ`. The weights may be negative. -/
theorem norm_sub_le_mul_exp_of_consensus
    (hρ : ∀ t ∈ Ici s, ∀ i k, i ≠ k → ρ ≤ ∑ j, min (a t i j) (a t k j)) {δ : ℝ}
    (hδ : ∀ i k, ‖y s i - y s k‖ ≤ δ) {t : ℝ} (ht : t ∈ Ici s) (i k : ι) :
    ‖y t i - y t k‖ ≤ δ * Real.exp (-ρ * (t - s)) := by
  obtain ⟨f, hf, hfy⟩ := exists_dual_vector'' ℝ (y t i - y t k)
  have h := forall_le_mul_exp_of_deriv_right_le (K := -ρ) (δ := δ)
    (w := fun t (p : ι × ι) => f (y t p.1) - f (y t p.2))
    (fun p => (f.continuous.comp_continuousOn (hc p.1)).sub
      (f.continuous.comp_continuousOn (hc p.2)))
    (fun t ht p => (f.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht p.1)).sub
      (f.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht p.2)))
    (fun p => ?_) (fun t ht p hp => ?_) ht (i, k)
  · rw [map_sub] at hfy
    exact hfy.symm.trans_le h
  · rw [← map_sub]
    exact (le_abs_self _).trans ((f.le_of_opNorm_le hf _).trans (by simpa using hδ p.1 p.2))
  · obtain ⟨i, k⟩ := p
    rcases eq_or_ne i k with rfl | hik
    · simp
    simp only [map_sum, map_smul, map_sub, smul_eq_mul]
    refine (sum_mul_sub_sub_sum_mul_sub_le (fun j => ?_) fun j => ?_).trans ?_
    · have := hp (i, j)
      linarith
    · have := hp (j, k)
      linarith
    · have := hp (k, i)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (hρ t ht i k hik)) (by linarith)

include ha in
/-- The points stay in the convex hull of their initial positions. -/
theorem mem_convexHull_of_consensus {t : ℝ} (ht : t ∈ Ici s) (i : ι) :
    y t i ∈ convexHull ℝ (range (y s)) := by
  by_contra h
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((finite_range (y s)).isCompact_convexHull (𝕜 := ℝ)).isClosed h
  exact hu.not_ge (apply_le_of_consensus hc hy ha f
    (fun j => (hf _ (subset_convexHull ℝ _ (mem_range_self j))).le) ht i)

include ha in
/-- **Exponential convergence to consensus.** If two different points always share a total weight of
at least `ρ > 0`, then all points converge to one point of the convex hull of the initial positions,
at the rate `ρ`. -/
theorem exists_forall_norm_sub_le_of_consensus [Nonempty ι] (hρ0 : 0 < ρ)
    (hρ : ∀ t ∈ Ici s, ∀ i k, i ≠ k → ρ ≤ ∑ j, min (a t i j) (a t k j)) {δ : ℝ}
    (hδ : ∀ i k, ‖y s i - y s k‖ ≤ δ) :
    ∃ z ∈ convexHull ℝ (range (y s)), ∀ t ∈ Ici s, ∀ i,
      ‖y t i - z‖ ≤ δ * Real.exp (-ρ * (t - s)) := by
  have hdiam := fun t (ht : t ∈ Ici s) => norm_sub_le_mul_exp_of_consensus hc hy hρ hδ ht
  have hpair (r : ℝ) (hr : r ∈ Ici s) (t : ℝ) (ht : t ∈ Ici r) (i k : ι) :
      ‖y t k - y r i‖ ≤ δ * Real.exp (-ρ * (r - s)) := by
    have hsub : Ici r ⊆ Ici s := Ici_subset_Ici.2 hr
    have hmem := mem_convexHull_of_consensus (fun i => (hc i).mono hsub)
      (fun t ht => hy t (hsub ht)) (fun t ht => ha t (hsub ht)) ht k
    have hball : convexHull ℝ (range (y r)) ⊆
        Metric.closedBall (y r i) (δ * Real.exp (-ρ * (r - s))) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨j, rfl⟩
      rw [mem_closedBall_iff_norm]
      exact hdiam r hr j i
    exact mem_closedBall_iff_norm.1 (hball hmem)
  have hlim : Tendsto (fun r => δ * Real.exp (-ρ * (r - s))) atTop (𝓝 0) := by
    have h : Tendsto (fun r => -ρ * (r - s)) atTop atBot :=
      (tendsto_atTop_add_const_right _ (-s) tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hρ0)
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul δ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hK := (finite_range (y s)).isCompact_convexHull (𝕜 := ℝ)
  have hcauchy : CauchySeq (y · i₀) := Metric.cauchySeq_iff'.2 fun ε hε => by
    obtain ⟨r, hrs, hr⟩ := ((eventually_ge_atTop s).and (hlim.eventually_lt_const hε)).exists
    exact ⟨r, fun t ht => (dist_eq_norm (y t i₀) _).trans_lt ((hpair r hrs t ht i₀ i₀).trans_lt hr)⟩
  obtain ⟨z, hz, hyz⟩ := hK.isComplete _ hcauchy (le_principal_iff.2 (mem_map.2
    ((eventually_ge_atTop s).mono fun t ht => mem_convexHull_of_consensus hc hy ha ht i₀)))
  refine ⟨z, hz, fun t ht i => ?_⟩
  rw [norm_sub_rev]
  exact le_of_tendsto ((Tendsto.sub_const hyz (y t i)).norm)
    ((eventually_ge_atTop t).mono fun r hr => hpair t ht r hr i i₀)
