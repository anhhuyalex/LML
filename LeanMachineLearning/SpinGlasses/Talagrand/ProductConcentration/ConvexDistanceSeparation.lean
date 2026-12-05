/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ProductConcentration.ConvexDistanceReindex

/-!
# Separation of sets in a product from Talagrand's convex distance

Talagrand, *A new look at independence*, proof of Theorem 6.8. Suppose that each coordinate `j` has
a real value `v j a` for each `a : Ω`, with oscillation at most `D`. For `x : J → Ω` write
`valVec v x ∈ ℝ^J` for the vector of values.

* `SpinGlasses.infDist_valVec_le`: the Euclidean distance from `valVec v x` to the convex hull of
  `valVec v '' A` is at most `D * d (A, x)`, where `d` is the convex distance.
* `SpinGlasses.prodMass_mul_prodMass_le`: if `B` stays at Euclidean distance at least `s` from the
  convex hull of the values of `A`, then `P (A) * P (B) ≤ exp (-s² / (4 D²))`.
-/

@[expose] public section

open Finset Metric

namespace SpinGlasses

variable {J Ω : Type*} [Fintype J] [DecidableEq Ω]

/-- The vector of real coordinate values `j ↦ v j (x j)` of a point `x` of a product. -/
noncomputable def valVec (v : J → Ω → ℝ) (x : J → Ω) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => v j (x j)

omit [Fintype J] [DecidableEq Ω] in
/-- The defining formula of `valVec`, for rewriting. -/
theorem valVec_apply (v : J → Ω → ℝ) (x : J → Ω) (j : J) : valVec v x j = v j (x j) := rfl

omit [DecidableEq Ω] in
/-- A vector with coordinates bounded by `D` times those of `z` has norm at most `D ‖z‖`. -/
theorem norm_le_mul_norm_of_abs_le {D : ℝ} (hD : 0 ≤ D) {a z : EuclideanSpace ℝ J}
    (h : ∀ j, |a j| ≤ D * z j) : ‖a‖ ≤ D * ‖z‖ := by
  have h2 : ‖a‖ ^ 2 ≤ (D * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : |a j| ≤ D * |z j| := (h j).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hD)
    have := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, mul_pow, sq_abs] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  exact le_of_sq_le_sq h2 (by positivity)


omit [Fintype J] [DecidableEq Ω] in
/-- The set of pairs `(z, q)` with `|c j - q j| ≤ D * z j` for all `j` is convex. -/
theorem convex_abs_sub_le_mul (c : EuclideanSpace ℝ J) (D : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ J × EuclideanSpace ℝ J | ∀ j, |c j - p.2 j| ≤ D * p.1 j} := by
  intro p hp q hq a b ha hb hab j
  have h1 := hp j
  have h2 := hq j
  have : c j - (a • p + b • q).2 j = a * (c j - p.2 j) + b * (c j - q.2 j) := by
    simp only [Prod.smul_snd, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(c j)) * hab
  rw [this]
  calc |a * (c j - p.2 j) + b * (c j - q.2 j)|
      ≤ |a * (c j - p.2 j)| + |b * (c j - q.2 j)| := abs_add_le _ _
    _ = a * |c j - p.2 j| + b * |c j - q.2 j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (D * p.1 j) + b * (D * q.1 j) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = D * (a • p + b • q).1 j := by
        simp only [Prod.smul_fst, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring

/-- **Comparison of the Euclidean and the convex distance.** If the coordinate values have
oscillation at most `D`, the Euclidean distance from `valVec v x` to the convex hull of the values
of a nonempty finite set `A` is at most `D` times the convex distance `d (A, x)`. -/
theorem infDist_valVec_le (v : J → Ω → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ j a b, |v j a - v j b| ≤ D) {A : Finset (J → Ω)} (hA : A.Nonempty) (x : J → Ω) :
    Metric.infDist (valVec v x) (convexHull ℝ (valVec v '' (A : Set (J → Ω)))) ≤
      D * convexDist (A : Set (J → Ω)) x := by
  obtain ⟨z₀, hz₀, hz₀n⟩ :=
    exists_mem_convexHull_norm_eq_convexDist A.finite_toSet (by exact_mod_cast hA) x
  set Q : (J → Ω) → EuclideanSpace ℝ J × EuclideanSpace ℝ J :=
    fun y => (mismatchVec x y, valVec v y) with hQ
  have h1 : (LinearMap.fst ℝ (EuclideanSpace ℝ J) (EuclideanSpace ℝ J)) ''
      convexHull ℝ (Q '' (A : Set (J → Ω))) =
        convexHull ℝ (mismatchVec x '' (A : Set (J → Ω))) := by
    rw [LinearMap.image_convexHull, ← Set.image_comp]; rfl
  have h2 : (LinearMap.snd ℝ (EuclideanSpace ℝ J) (EuclideanSpace ℝ J)) ''
      convexHull ℝ (Q '' (A : Set (J → Ω))) = convexHull ℝ (valVec v '' (A : Set (J → Ω))) := by
    rw [LinearMap.image_convexHull, ← Set.image_comp]; rfl
  rw [← h1] at hz₀
  obtain ⟨⟨z, q⟩, hzq, hzq1⟩ := hz₀
  have hz : z = z₀ := hzq1
  have hq : q ∈ convexHull ℝ (valVec v '' (A : Set (J → Ω))) := by
    rw [← h2]; exact ⟨(z, q), hzq, rfl⟩
  have hS : convexHull ℝ (Q '' (A : Set (J → Ω))) ⊆
      {p : EuclideanSpace ℝ J × EuclideanSpace ℝ J | ∀ j, |valVec v x j - p.2 j| ≤ D * p.1 j} := by
    refine convexHull_min ?_ (convex_abs_sub_le_mul (valVec v x) D)
    rintro _ ⟨y, -, rfl⟩ j
    simp only [hQ, valVec_apply, mismatchVec_apply]
    split_ifs with hxy
    · simp [hxy]
    · simpa using hv j (x j) (y j)
  have hb := norm_le_mul_norm_of_abs_le hD (a := valVec v x - q) (z := z) fun j => by
    simpa using hS hzq j
  calc Metric.infDist (valVec v x) (convexHull ℝ (valVec v '' (A : Set (J → Ω))))
      ≤ dist (valVec v x) q := Metric.infDist_le_dist_of_mem hq
    _ = ‖valVec v x - q‖ := dist_eq_norm _ _
    _ ≤ D * ‖z‖ := hb
    _ = D * convexDist (A : Set (J → Ω)) x := by rw [hz, hz₀n]

section Separation

variable [Fintype Ω] [DecidableEq J]

omit [DecidableEq Ω] [DecidableEq J] in
/-- **Separation inequality** (Talagrand, *A new look at independence*, Theorem 6.8). For
product weights `p`, coordinate values of oscillation at most `D`, and finite sets `A, B` of the
product such that `B` stays at Euclidean distance at least `s` from the convex hull of the values
of `A`, we have `P (A) * P (B) ≤ exp (-s² / (4 D²))`. -/
theorem prodMass_mul_prodMass_le (p : J → Ω → ℝ) (hp0 : ∀ j ω, 0 ≤ p j ω)
    (hp1 : ∀ j, ∑ ω, p j ω = 1) (v : J → Ω → ℝ) {D s : ℝ} (hD : 0 < D)
    (hs : 0 ≤ s) (hv : ∀ j a b, |v j a - v j b| ≤ D) {A B : Finset (J → Ω)} (hA : 0 < prodMass p A)
    (hsep : ∀ y ∈ B, s ≤
      Metric.infDist (valVec v y) (convexHull ℝ (valVec v '' (A : Set (J → Ω))))) :
    prodMass p A * prodMass p B ≤ Real.exp (-(s ^ 2 / (4 * D ^ 2))) := by
  classical
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [prodMass_def, h] at hA
  set c := s ^ 2 / (4 * D ^ 2) with hc
  have hw0 : ∀ y : J → Ω, 0 ≤ ∏ j, p j (y j) := fun y =>
    Finset.prod_nonneg fun j _ => hp0 j (y j)
  have hterm : ∀ y ∈ B, Real.exp c * ∏ j, p j (y j) ≤
      (∏ j, p j (y j)) * Real.exp (convexDist (A : Set (J → Ω)) y ^ 2 / 4) := by
    intro y hy
    have h1 := (hsep y hy).trans (infDist_valVec_le v hD.le hv hAne y)
    have h2 : s / D ≤ convexDist (A : Set (J → Ω)) y := by
      rw [div_le_iff₀ hD]; linarith
    have h3 : c ≤ convexDist (A : Set (J → Ω)) y ^ 2 / 4 := by
      have := pow_le_pow_left₀ (div_nonneg hs hD.le) h2 2
      rw [div_pow] at this
      rw [hc]
      calc s ^ 2 / (4 * D ^ 2) = (s ^ 2 / D ^ 2) / 4 := by field_simp
        _ ≤ _ := by linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (hw0 y)
  have hsum : Real.exp c * prodMass p B ≤ (prodMass p A)⁻¹ := by
    rw [prodMass_def, Finset.mul_sum]
    calc ∑ y ∈ B, Real.exp c * ∏ j, p j (y j)
        ≤ ∑ y ∈ B, (∏ j, p j (y j)) * Real.exp (convexDist (A : Set (J → Ω)) y ^ 2 / 4) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ y, (∏ j, p j (y j)) * Real.exp (convexDist (A : Set (J → Ω)) y ^ 2 / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
            mul_nonneg (hw0 y) (Real.exp_pos _).le
      _ ≤ (prodMass p A)⁻¹ := sum_mul_exp_convexDist_sq_le_of_fintype p hp0 hp1 A hA
  have hexp : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  calc prodMass p A * prodMass p B
      = prodMass p A * (Real.exp (-c) * (Real.exp c * prodMass p B)) := by
        rw [← mul_assoc (Real.exp (-c)), hexp, one_mul]
    _ ≤ prodMass p A * (Real.exp (-c) * (prodMass p A)⁻¹) := by gcongr
    _ = Real.exp (-c) := by field_simp

end Separation

end SpinGlasses
