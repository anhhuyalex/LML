/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinatewise Lipschitz maps between `ℓ^p` products

## Main statements

* `PiLp.lipschitzWith_toLp_comp`: applying a `K`-Lipschitz map to every coordinate is
  `K`-Lipschitz for the `ℓ^p` distance.
* `PiLp.norm_le_norm_of_forall_norm_le`: the `ℓ^p` norm is monotone in the norms of the
  coordinates.
* `PiLp.norm_le_mul_sum_norm`: a vector dominated coordinatewise by a multiple of a sum of vectors
  has norm at most that multiple of the sum of their norms.
* `EuclideanSpace.sqrt_inv_mul_sum_sq_eq_norm_div`: the root mean square of the coordinates
  is the norm divided by `√N`.
* `EuclideanSpace.norm_toLp_le_of_average_sq_le`: a vector with mean square at most `B²` has norm
  at most `B √N`.
-/

@[expose] public section

open scoped ENNReal NNReal

/-- Applying a `K`-Lipschitz map to every coordinate is `K`-Lipschitz for the `ℓ^p` distance. -/
theorem PiLp.lipschitzWith_toLp_comp {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {β γ : ι → Type*} [∀ i, PseudoMetricSpace (β i)] [∀ i, PseudoMetricSpace (γ i)] {K : ℝ≥0}
    {φ : ∀ i, β i → γ i} (hφ : ∀ i, LipschitzWith K (φ i)) :
    LipschitzWith K fun x : PiLp p β => WithLp.toLp p fun i => φ i (x i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases p.dichotomy with rfl | h
  · rw [PiLp.dist_eq_iSup]
    exact Real.iSup_le (fun i => ((hφ i).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y i) K.val_nonneg)) (by positivity)
  · have hp : 0 < p.toReal := lt_of_lt_of_le one_pos h
    have hsum : 0 ≤ ∑ i, dist (x i) (y i) ^ p.toReal :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _
    rw [PiLp.dist_eq_sum hp, PiLp.dist_eq_sum hp]
    calc (∑ i, dist (φ i (x i)) (φ i (y i)) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ i, ((K : ℝ) * dist (x i) (y i)) ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _)
            (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow dist_nonneg
              ((hφ i).dist_le_mul _ _) hp.le) (by positivity)
      _ = K * (∑ i, dist (x i) (y i) ^ p.toReal) ^ (1 / p.toReal) := by
          have e : ∀ i, ((K : ℝ) * dist (x i) (y i)) ^ p.toReal =
              (K : ℝ) ^ p.toReal * dist (x i) (y i) ^ p.toReal := fun i =>
            Real.mul_rpow K.coe_nonneg dist_nonneg
          simp only [e]
          rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg K.coe_nonneg _) hsum,
            ← Real.rpow_mul K.coe_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **The `ℓ^p` norm is monotone in the coordinate norms:** if `‖x i‖ ≤ ‖y i‖` for every `i`, then
`‖x‖ ≤ ‖y‖`. -/
theorem PiLp.norm_le_norm_of_forall_norm_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {β γ : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)] [∀ i, SeminormedAddCommGroup (γ i)]
    {x : PiLp p β} {y : PiLp p γ} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i => (h i).trans
      (le_ciSup (f := fun i => ‖y i‖) (Finite.bddAbove_range _) i))
      (Real.iSup_nonneg fun _ => norm_nonneg _)
  · have hp0 : 0 < p.toReal := lt_of_lt_of_le one_pos hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp0.le)
      (by positivity)

/-- A vector whose coordinate norms are at most `L` times the sum of those of the vectors `w a` has
norm at most `L * ∑ a, ‖w a‖`. -/
theorem PiLp.norm_le_mul_sum_norm {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {β γ : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]
    [∀ i, SeminormedAddCommGroup (γ i)] {x : PiLp p β} {w : κ → PiLp p γ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, ‖x i‖ ≤ L * ∑ a, ‖w a i‖) : ‖x‖ ≤ L * ∑ a, ‖w a‖ := by
  set z : κ → PiLp p fun _ : ι => ℝ := fun a => WithLp.toLp p fun i => ‖w a i‖
  have hz (a : κ) : ‖z a‖ ≤ ‖w a‖ :=
    PiLp.norm_le_norm_of_forall_norm_le fun i => (norm_norm (w a i)).le
  have h1 : ‖x‖ ≤ ‖L • ∑ a, z a‖ := by
    refine PiLp.norm_le_norm_of_forall_norm_le fun i => (h i).trans ?_
    have h2 : (L • ∑ a, z a) i = L * ∑ a, ‖w a i‖ := by simp [z, WithLp.ofLp_sum]
    rw [h2]
    exact le_abs_self _
  rw [norm_smul, Real.norm_of_nonneg hL] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hz a)) hL)

/-- The root mean square of the coordinates is the norm divided by the square root of the
dimension. -/
theorem EuclideanSpace.sqrt_inv_mul_sum_sq_eq_norm_div {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℝ ι) :
    √((Fintype.card ι : ℝ)⁻¹ * ∑ i, y i ^ 2) = ‖y‖ / √(Fintype.card ι) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg _), inv_mul_eq_div]

/-- A vector with entries of mean square at most `B²` has norm at most `B √N`. -/
theorem EuclideanSpace.norm_toLp_le_of_average_sq_le {ι : Type*} [Fintype ι] {u : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i ^ 2 ≤ B ^ 2) :
    ‖WithLp.toLp 2 u‖ ≤ B * √(Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim u 0]
  rw [← div_le_iff₀ (by simp [Fintype.card_pos]),
    ← EuclideanSpace.sqrt_inv_mul_sum_sq_eq_norm_div]
  exact (Real.sqrt_le_left hB).2 h
