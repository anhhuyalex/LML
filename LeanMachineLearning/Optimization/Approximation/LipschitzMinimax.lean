/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RegressionLowerBound
public import TauCeti.InformationTheory.KullbackLeibler.Gaussian

/-!
# The curse of dimensionality for Lipschitz regression

Let `x` be uniform on the cube `[0, 1]^d` and `y = f x + ε` with `ε` centred Gaussian of variance
`v`. For every estimator `g` from `n` samples with `v ≤ n L²` there is an `L`-Lipschitz function
`f` (for the sup norm, hence also for the Euclidean norm) with
`E ∫ (g - f)² ≥ L² (v / (n L²))^(2 / (d + 2)) / 2^(d + 10)`.

The noise cannot be dropped: from noiseless samples one estimates a Lipschitz function at the
faster rate `n^(-2/d)`.

## Main results

* `LipschitzRegression.exists_lipschitzWith_le_lintegral_sq_sub`

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Section 2.6 and
  Theorem 2.12; C. J. Stone, *Optimal global rates of convergence for nonparametric regression*,
  Annals of Statistics 10 (1982).
* B. Loureiro, habilitation thesis, Theorem 1.2.1 (stated there informally).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Function Metric
open scoped ENNReal NNReal

namespace LipschitzRegression

variable {d m : ℕ}

/-- The centre of the cube of side `1 / m` with index `k`. -/
local notation "𝐜[" m ", " k "]" => fun i => (((k i : Fin m) : ℕ) + 1 / 2 : ℝ) / (m : ℝ)

/-- The bump of height `L r` and radius `r` around the centre of the cube `k`. -/
local notation "𝛗[" L ", " r ", " m ", " k "]" =>
  fun x => L * max (r - dist x 𝐜[m, k]) 0

section Bumps

variable {L r : ℝ} {k j : Fin d → Fin m}

/-- Two bumps of radius `1 / (2 m)` have disjoint supports. -/
private lemma bump_disjoint (hm : 0 < m) (hjk : j ≠ k) (x : Fin d → ℝ) :
    𝛗[L, 1 / (2 * m), m, j] x = 0 ∨ 𝛗[L, 1 / (2 * m), m, k] x = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  by_contra h
  push Not at h
  have hlt (k : Fin d → Fin m) (hk : L * max (1 / (2 * m) - dist x 𝐜[m, k]) 0 ≠ 0) :
      dist x 𝐜[m, k] < 1 / (2 * m) := by
    by_contra hc
    exact hk (by rw [max_eq_right (by linarith), mul_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjk
  have h1 : dist (𝐜[m, j] i) (𝐜[m, k] i) < 1 / m := by
    refine (dist_le_pi_dist 𝐜[m, j] 𝐜[m, k] i).trans_lt ?_
    refine (dist_triangle_left _ _ x).trans_lt ?_
    refine (add_lt_add (hlt j h.1) (hlt k h.2)).trans_eq ?_
    field_simp
    norm_num
  have h2 : (1 : ℝ) ≤ |((j i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)| := by
    have : ((j i : ℕ) : ℤ) - (k i : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun h => hi (Fin.ext (by exact_mod_cast h))
    exact_mod_cast Int.one_le_abs this
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm', div_lt_div_iff_of_pos_right hm',
    add_sub_add_right_eq_sub] at h1
  exact h1.not_ge h2

/-- A sum of bumps with disjoint supports is `L`-Lipschitz. -/
private lemma lipschitzWith_sum_bump (hm : 0 < m) (hL : 0 ≤ L) (ω : (Fin d → Fin m) → Bool) :
    LipschitzWith L.toNNReal
      fun x => ∑ k, if ω k then 𝛗[L, 1 / (2 * m), m, k] x else 0 := by
  have h0 (k : Fin d → Fin m) (x : Fin d → ℝ) : 0 ≤ 𝛗[L, 1 / (2 * m), m, k] x :=
    mul_nonneg hL (le_max_right _ _)
  have hb (k : Fin d → Fin m) (x y : Fin d → ℝ) :
      𝛗[L, 1 / (2 * m), m, k] x ≤ 𝛗[L, 1 / (2 * m), m, k] y + L * dist x y := by
    dsimp only
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) hL
    have := dist_triangle y x 𝐜[m, k]
    rw [dist_comm y x] at this
    linarith [le_max_left (1 / (2 * (m : ℝ)) - dist y 𝐜[m, k]) 0]
  have hnn (ω : (Fin d → Fin m) → Bool) (x : Fin d → ℝ) (k : Fin d → Fin m) :
      0 ≤ if ω k then 𝛗[L, 1 / (2 * m), m, k] x else 0 := by
    split_ifs
    exacts [h0 k x, le_rfl]
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  rw [Real.coe_toNNReal L hL]
  by_cases hx : ∀ k, (if ω k then 𝛗[L, 1 / (2 * m), m, k] x else 0) = 0
  · rw [Finset.sum_eq_zero fun k _ => hx k]
    exact add_nonneg (Finset.sum_nonneg fun k _ => hnn ω y k) (by positivity)
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  have hω : ω k = true := by
    by_contra h
    exact hk (ite_eq_right h)
  rw [ite_eq_left hω] at hk
  rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), ite_eq_left hω]
  · refine (hb k x y).trans (add_le_add ?_ le_rfl)
    refine le_of_eq_of_le (ite_eq_left hω).symm
      (Finset.single_le_sum (fun j _ => hnn ω y j) (Finset.mem_univ k))
  · rw [(bump_disjoint (L := L) hm hj x).resolve_right hk, ite_self]

/-- The ball of radius `1 / (2 m)` around a centre lies in the unit cube. -/
private lemma closedBall_subset_Icc (hm : 0 < m) (k : Fin d → Fin m) :
    closedBall 𝐜[m, k] (1 / (2 * m)) ⊆ Set.Icc 0 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  intro x hx
  have h (i : Fin d) : 0 ≤ x i ∧ x i ≤ 1 := by
    have hi := (dist_le_pi_dist x 𝐜[m, k] i).trans (mem_closedBall.1 hx)
    rw [Real.dist_eq, abs_le] at hi
    have hk : ((k i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (k i).isLt
    have e1 : (((k i : ℕ) : ℝ) + 1 / 2) / m - 1 / (2 * m) = (k i : ℕ) / m := by field_simp; ring
    have e2 : (((k i : ℕ) : ℝ) + 1 / 2) / m + 1 / (2 * m) = ((k i : ℕ) + 1) / m := by
      field_simp; ring
    have h1 : (0 : ℝ) ≤ (k i : ℕ) / m := by positivity
    have h2 : (((k i : ℕ) : ℝ) + 1) / m ≤ 1 := (div_le_one hm').2 hk
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- The second moment of a bump is at most its squared height times the volume of its support,
and at least a quarter of it times the volume of the ball of half the radius. -/
private lemma lintegral_sq_bump (hm : 0 < m) (hL : 0 ≤ L) (k : Fin d → Fin m) :
    let r : ℝ := 1 / (2 * m)
    let μ : Measure (Fin d → ℝ) := volume.restrict (Set.Icc 0 1)
    ENNReal.ofReal ((L * (r / 2)) ^ 2 * r ^ d) ≤
        ∫⁻ x, ENNReal.ofReal (𝛗[L, r, m, k] x ^ 2) ∂μ ∧
      ∫⁻ x, ENNReal.ofReal (𝛗[L, r, m, k] x ^ 2) ∂μ ≤
        ENNReal.ofReal ((L * r) ^ 2 * (2 * r) ^ d) := by
  intro r μ
  have hr : 0 < r := by have : (0 : ℝ) < m := Nat.cast_pos.2 hm; positivity
  have hsub : closedBall 𝐜[m, k] r ⊆ Set.Icc 0 1 := closedBall_subset_Icc hm k
  have hvol {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
      μ (closedBall 𝐜[m, k] t) = ENNReal.ofReal ((2 * t) ^ d) := by
    rw [Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left ((closedBall_subset_closedBall htr).trans hsub),
      Real.volume_pi_closedBall _ ht, Fintype.card_fin]
  constructor
  · calc ENNReal.ofReal ((L * (r / 2)) ^ 2 * r ^ d)
        = ∫⁻ _ in closedBall 𝐜[m, k] (r / 2), ENNReal.ofReal ((L * (r / 2)) ^ 2) ∂μ := by
          rw [setLIntegral_const, hvol (by positivity) (by linarith),
            ← ENNReal.ofReal_mul (sq_nonneg _), mul_div_cancel₀ r two_ne_zero]
      _ ≤ ∫⁻ x in closedBall 𝐜[m, k] (r / 2), ENNReal.ofReal (𝛗[L, r, m, k] x ^ 2) ∂μ := by
          refine setLIntegral_mono (by fun_prop) fun x hx => ENNReal.ofReal_le_ofReal ?_
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hL) 2
          exact le_max_of_le_left (by linarith [mem_closedBall.1 hx])
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · calc ∫⁻ x, ENNReal.ofReal (𝛗[L, r, m, k] x ^ 2) ∂μ
        ≤ ∫⁻ x, (closedBall 𝐜[m, k] r).indicator
            (fun _ => ENNReal.ofReal ((L * r) ^ 2)) x ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ closedBall 𝐜[m, k] r
          · rw [Set.indicator_of_mem hx]
            refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
              (mul_nonneg hL (le_max_right _ _)) (mul_le_mul_of_nonneg_left
                (max_le (by linarith [dist_nonneg (x := x) (y := 𝐜[m, k])]) hr.le) hL) 2)
          · rw [mem_closedBall, not_le] at hx
            dsimp only
            rw [max_eq_right (by linarith : r - dist x 𝐜[m, k] ≤ 0)]
            simp
      _ = ENNReal.ofReal ((L * r) ^ 2 * (2 * r) ^ d) := by
          rw [lintegral_indicator_const measurableSet_closedBall, hvol hr.le le_rfl,
            ← ENNReal.ofReal_mul (sq_nonneg _)]

end Bumps

/-- The number of cubes per side. -/
private lemma grid_size {d m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (hm : m = ⌈Q ^ ((1 : ℝ) / (d + 2))⌉₊) :
    0 < m ∧ Q ≤ (m : ℝ) ^ (d + 2) ∧ (m : ℝ) ≤ 2 * Q ^ ((1 : ℝ) / (d + 2)) := by
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have h1 : (1 : ℝ) ≤ Q ^ ((1 : ℝ) / (d + 2)) := Real.one_le_rpow hQ (by positivity)
  have hle : Q ^ ((1 : ℝ) / (d + 2)) ≤ m := hm ▸ Nat.le_ceil _
  refine ⟨hm ▸ Nat.ceil_pos.2 (one_pos.trans_le h1), ?_, ?_⟩
  · have h := pow_le_pow_left₀ (zero_le_one.trans h1) hle (d + 2)
    have e : (Q ^ ((1 : ℝ) / (d + 2))) ^ (d + 2) = Q := by
      rw [one_div]
      exact_mod_cast Real.rpow_inv_natCast_pow hQ0 (n := d + 2) (by omega)
    rwa [e] at h
  · have h := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    rw [← hm] at h
    linarith

/-- The arithmetic of the rate: the Assouad bound for `m` cubes per side. -/
private lemma rate_le {d m n : ℕ} {L v Q : ℝ} (hv : 0 < v) (hQ : Q = n * L ^ 2 / v)
    (hQ1 : 1 ≤ Q) (hm : 0 < m) (hmQ : Q ≤ (m : ℝ) ^ (d + 2))
    (hmle : (m : ℝ) ≤ 2 * Q ^ ((1 : ℝ) / (d + 2))) :
    L ^ 2 * Q⁻¹ ^ ((2 : ℝ) / (d + 2)) / 2 ^ (d + 10) ≤
      (L * (1 / (2 * m) / 2)) ^ 2 * (1 / (2 * m)) ^ d / 4 *
        ((m : ℝ) ^ d / 2 * (1 - √(n * (2 * v)⁻¹ *
          ((L * (1 / (2 * m))) ^ 2 * (2 * (1 / (2 * m))) ^ d) / 2))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  have hα : n * (2 * v)⁻¹ * ((L * (1 / (2 * m))) ^ 2 * (2 * (1 / (2 * m))) ^ d) / 2
      ≤ (1 / 4) ^ 2 := by
    have e : n * (2 * v)⁻¹ * ((L * (1 / (2 * m))) ^ 2 * (2 * (1 / (2 * m))) ^ d) / 2
        = Q / (m : ℝ) ^ (d + 2) / 16 := by
      rw [hQ, show 2 * (1 / (2 * (m : ℝ))) = 1 / m by ring, div_pow, one_pow, pow_add]
      field_simp
      ring
    rw [e]
    have := (div_le_one (pow_pos hm' (d + 2))).2 hmQ
    linarith
  have hsqrt := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 hα
  have hrate : Q⁻¹ ^ ((2 : ℝ) / (d + 2)) ≤ 4 / (m : ℝ) ^ 2 := by
    have e : Q⁻¹ ^ ((2 : ℝ) / (d + 2)) = ((Q ^ ((1 : ℝ) / (d + 2))) ^ 2)⁻¹ := by
      rw [Real.inv_rpow hQ0.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hQ0.le]
      congr 2
      push_cast
      ring
    have h := pow_le_pow_left₀ hm'.le hmle 2
    rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : (L * (1 / (2 * m) / 2)) ^ 2 * (1 / (2 * m)) ^ d / 4 * ((m : ℝ) ^ d / 2 * (3 / 4))
      = L ^ 2 * (4 / (m : ℝ) ^ 2) * (3 / 2048) / 2 ^ d := by
    rw [show (1 / (2 * (m : ℝ))) ^ d = 1 / (2 ^ d * m ^ d) by rw [div_pow, one_pow, mul_pow]]
    field_simp
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith : (3 : ℝ) / 4 ≤ 1 - _) (by positivity)) (by positivity))
  rw [e, pow_add, mul_comm ((2 : ℝ) ^ d), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := mul_le_mul_of_nonneg_left hrate (sq_nonneg L)
  have h0 : 0 ≤ L ^ 2 * (4 / (m : ℝ) ^ 2) := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The curse of dimensionality:** the minimax rate of Lipschitz regression on `[0, 1]^d` is at
least `n^(-2 / (d + 2))`. -/
theorem exists_lipschitzWith_le_lintegral_sq_sub (d n : ℕ) {L : ℝ} {v : ℝ≥0} (hL : 0 < L)
    (hv : v ≠ 0) (hn : (v : ℝ) ≤ n * L ^ 2)
    {g : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ} (hg : Measurable (uncurry g)) :
    ∃ f : (Fin d → ℝ) → ℝ, LipschitzWith L.toNNReal f ∧
      ENNReal.ofReal (L ^ 2 * (v / (n * L ^ 2)) ^ ((2 : ℝ) / (d + 2)) / 2 ^ (d + 10)) ≤
        ∫⁻ D, (∫⁻ x in Set.Icc 0 1, ENNReal.ofReal ((g D x - f x) ^ 2))
          ∂Measure.pi fun _ : Fin n =>
            ((volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)).prod (gaussianReal 0 v)).map
              fun p => (p.1, f p.1 + p.2) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set Q : ℝ := n * L ^ 2 / v with hQ
  have hQ1 : 1 ≤ Q := (one_le_div hv').2 hn
  set m := ⌈Q ^ ((1 : ℝ) / (d + 2))⌉₊ with hm
  obtain ⟨hm0, hmQ, hmle⟩ := grid_size (d := d) hQ1 hm
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc_pi]⟩
  set r : ℝ := 1 / (2 * m) with hr
  have hKL (a b : ℝ) : klDiv ((gaussianReal 0 v).map (a + ·)) ((gaussianReal 0 v).map (b + ·))
      ≤ ENNReal.ofReal ((2 * (v : ℝ))⁻¹ * (a - b) ^ 2) := by
    rw [gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add,
      Real.klDiv_gaussianReal _ _ hv]
    exact (congrArg _ (by ring)).le
  obtain ⟨ω, hω⟩ := exists_le_lintegral_sq_sub_of_disjoint_bumps
    (μ := volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)) (ρ := gaussianReal 0 v)
    (φ := fun k : Fin d → Fin m => 𝛗[L, r, m, k]) (by positivity) hKL (fun k => by fun_prop)
    (fun j k hjk x => bump_disjoint hm0 hjk x) (by positivity)
    (fun k => (lintegral_sq_bump hm0 hL.le k).1) (fun k => (lintegral_sq_bump hm0 hL.le k).2) hg
  refine ⟨_, lipschitzWith_sum_bump hm0 hL.le ω, le_trans ?_ hω⟩
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_div_of_pos four_pos,
    ← ENNReal.ofReal_mul (by positivity), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (v : ℝ) / (n * L ^ 2) = Q⁻¹ := by rw [hQ, inv_div]
  rw [e]
  push_cast
  exact rate_le (d := d) hv' hQ hQ1 hm0 hmQ hmle

end LipschitzRegression
