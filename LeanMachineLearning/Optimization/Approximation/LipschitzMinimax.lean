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

section Cubes

/-- Two distinct centres are at distance at least `1 / m`. -/
private lemma le_dist_centre (hm : 0 < m) {k j : Fin d → Fin m} (hjk : j ≠ k) :
    2 * (1 / (2 * (m : ℝ))) ≤ dist 𝐜[m, j] 𝐜[m, k] := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjk
  have h : (1 : ℝ) ≤ |((j i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)| := by
    have : ((j i : ℕ) : ℤ) - (k i : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun h => hi (Fin.ext (by exact_mod_cast h))
    exact_mod_cast Int.one_le_abs this
  refine le_trans ?_ (dist_le_pi_dist 𝐜[m, j] 𝐜[m, k] i)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm', add_sub_add_right_eq_sub,
    mul_one_div, div_mul_cancel_left₀ two_ne_zero, inv_eq_one_div]
  exact div_le_div_of_nonneg_right h hm'.le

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

/-- The volume of a ball around a centre, for the uniform law on the unit cube. -/
private lemma volume_closedBall_centre (hm : 0 < m) (k : Fin d → Fin m) {t : ℝ} (ht : 0 ≤ t)
    (htm : t ≤ 1 / (2 * m)) :
    volume.restrict (Set.Icc 0 1) (closedBall 𝐜[m, k] t) = ENNReal.ofReal ((2 * t) ^ d) := by
  rw [Measure.restrict_apply measurableSet_closedBall,
    Set.inter_eq_self_of_subset_left
      ((closedBall_subset_closedBall htm).trans (closedBall_subset_Icc hm k)),
    Real.volume_pi_closedBall _ ht, Fintype.card_fin]

end Cubes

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
      ≤ ENNReal.ofReal ((2 * (v : ℝ))⁻¹ * ‖a - b‖ ^ 2) := by
    rw [gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add,
      Real.klDiv_gaussianReal _ _ hv]
    rw [Real.norm_eq_abs, sq_abs]
    exact (congrArg _ (by ring)).le
  have hr0 : 0 < r := by have : (0 : ℝ) < m := Nat.cast_pos.2 hm0; positivity
  obtain ⟨f, hf, hle⟩ := exists_lipschitzWith_le_lintegral_sq_sub_of_separated
    (μ := volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)) (ρ := gaussianReal 0 v)
    (ι := Fin d → Fin m) (c := fun k => 𝐜[m, k]) (r := r) (w := r ^ d) (W := (2 * r) ^ d)
    (by positivity) hKL hr0.le hL.le (by positivity) (fun j k hjk => le_dist_centre hm0 hjk)
    (fun k => by
      rw [volume_closedBall_centre hm0 k (by positivity) (by linarith),
        mul_div_cancel₀ r two_ne_zero])
    (fun k => (volume_closedBall_centre hm0 k hr0.le le_rfl).le) hg
  simp only [Real.norm_eq_abs, sq_abs] at hle
  refine ⟨f, hf, le_trans ?_ hle⟩
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_div_of_pos four_pos,
    ← ENNReal.ofReal_mul (by positivity), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (v : ℝ) / (n * L ^ 2) = Q⁻¹ := by rw [hQ, inv_div]
  rw [e]
  push_cast
  exact rate_le (d := d) hv' hQ hQ1 hm0 hmQ hmle

end LipschitzRegression
