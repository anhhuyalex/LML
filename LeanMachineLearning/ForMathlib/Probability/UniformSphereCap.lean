/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.PolarAngle
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex

/-!
# The mass of spherical caps

The coordinate `⟪u, x⟫` of a uniform point `x` of the unit sphere in dimension `n` has a density
proportional to `(1 - t²) ^ ((n - 3) / 2)`. Explicit antiderivatives above and below this density
give bounds of the correct order for the mass of a spherical cap.

## Main results

* `TauCeti.Probability.sqrt_le_polarConstant` and `TauCeti.Probability.polarConstant_le_sqrt`: the
  normalization of the density is between `√((n - 2) / (2 π))` and `√((n - 1) / (2 π))`.
* `TauCeti.Probability.measureReal_uniformSphereMeasure_cap_bounds`: the mass of a cap.
* `TauCeti.Probability.measureReal_uniformSphereMeasure_cap_bounds_of_two_div_le`: simpler
  constants.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 7.9.
* A. Brieden, P. Gritzmann, R. Kannan, V. Klee, L. Lovász and M. Simonovits, *Deterministic and
  randomized polynomial-time approximation of radii*, Mathematika 48 (2001).
-/

open MeasureTheory Metric Module Real Set

public section

namespace TauCeti.Probability

/-- The normalization of the polar angle density is at most `√((n - 1) / (2 π))`. -/
theorem polarConstant_le_sqrt {n : ℕ} (hn : 2 ≤ n) : polarConstant n ≤ √((n - 1) / (2 * π)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have h1 := Gamma_add_le_rpow_mul_Gamma h0 (a := 1 / 2) (by norm_num) (by norm_num)
  have h2 : ((n : ℝ) - 1) / 2 + 1 / 2 = n / 2 := by ring
  have h3 : ((n : ℝ) - 1) / (2 * π) = ((n : ℝ) - 1) / 2 / π := by field
  have hG := Gamma_pos_of_pos h0
  rw [h2, ← sqrt_eq_rpow] at h1
  rw [polarConstant_def, div_le_iff₀ (by positivity), h3, sqrt_div h0.le]
  exact h1.trans_eq (by field)

/-- The normalization of the polar angle density is at least `√((n - 2) / (2 π))`. -/
theorem sqrt_le_polarConstant {n : ℕ} (hn : 2 ≤ n) : √((n - 2) / (2 * π)) ≤ polarConstant n := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using pi_pos.le
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < ((n : ℝ) - 2) / 2 := by linarith
  have h1 := Gamma_add_le_rpow_mul_Gamma h0 (a := 1 / 2) (by norm_num) (by norm_num)
  have h2 : ((n : ℝ) - 2) / 2 + 1 / 2 = ((n : ℝ) - 1) / 2 := by ring
  have h3 : ((n : ℝ) - 2) / (2 * π) = ((n : ℝ) - 2) / 2 / π := by field
  have h4 : Gamma ((n : ℝ) / 2) = ((n : ℝ) - 2) / 2 * Gamma (((n : ℝ) - 2) / 2) := by
    rw [← Gamma_add_one h0.ne']
    ring_nf
  have hG : 0 < Gamma (((n : ℝ) - 1) / 2) := Gamma_pos_of_pos (by linarith)
  rw [h2, ← sqrt_eq_rpow] at h1
  rw [h3, sqrt_div h0.le, polarConstant_def, le_div_iff₀ (by positivity)]
  rw [h4]
  calc √(((n : ℝ) - 2) / 2) / √π * (√π * Gamma (((n : ℝ) - 1) / 2))
      = √(((n : ℝ) - 2) / 2) * Gamma (((n : ℝ) - 1) / 2) := by field
    _ ≤ √(((n : ℝ) - 2) / 2) * (√(((n : ℝ) - 2) / 2) * Gamma (((n : ℝ) - 2) / 2)) := by gcongr
    _ = ((n : ℝ) - 2) / 2 * Gamma (((n : ℝ) - 2) / 2) := by rw [← mul_assoc, mul_self_sqrt h0.le]

/-- **The mass of a spherical cap** as an integral over the polar angle density. -/
theorem measureReal_uniformSphereMeasure_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : -1 < s) :
    (uniformSphereMeasure E).real {x | s ≤ inner ℝ u (x : E)} =
      polarConstant (finrank ℝ E) *
        ∫ t in Ioo s 1, (1 - t ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2) := by
  have hm : MeasurableSet (Ici s) := measurableSet_Ici
  have h := integral_comp_inner_uniformSphereMeasure hd hu (f := (Ici s).indicator fun _ ↦ (1 : ℝ))
    (measurable_const.indicator hm).aestronglyMeasurable
  have h1 : ∫ x : sphere (0 : E) 1, (Ici s).indicator (fun _ ↦ (1 : ℝ)) (inner ℝ u (x : E))
      ∂uniformSphereMeasure E = (uniformSphereMeasure E).real {x | s ≤ inner ℝ u (x : E)} := by
    rw [← integral_indicator_one (measurableSet_le measurable_const (by fun_prop))]
    rfl
  rw [← h1, h, smul_eq_mul]
  congr 1
  have h2 (t : ℝ) : (1 - t ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2) •
      (Ici s).indicator (fun _ ↦ (1 : ℝ)) t =
      (Ici s).indicator (fun t ↦ (1 - t ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2)) t := by
    by_cases ht : t ∈ Ici s <;> simp [ht]
  simp_rw [h2]
  rw [setIntegral_indicator hm]
  have h3 : Ioo (-1 : ℝ) 1 ∩ Ici s = Ico s 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [h3, integral_Ico_eq_integral_Ioo]

/-- The polar angle density is integrable. -/
private theorem integrableOn_one_sub_sq_rpow {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Icc s 1) := by
  have h := polarConstant_mul_integral_one_sub_sq_rpow hn
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1) 1) := by
    by_contra h2
    rw [integral_undef h2, mul_zero] at h
    exact zero_ne_one h
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  exact h1.mono_set (Ioo_subset_Ioo_left (by linarith))

private theorem hasDerivAt_one_sub_sq_rpow {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2))
      (-((n - 1) * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))) t := by
  have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 := by ring
  refine (((hasDerivAt_pow 2 t).const_sub 1).rpow_const (p := ((n : ℝ) - 1) / 2)
    (.inl h0.ne')).congr_deriv ?_
  rw [h1]
  push_cast
  ring

private theorem continuousOn_one_sub_sq_rpow {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2)) (Icc s 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ .inr (by linarith)

/-- The mass of the density `(1 - t²) ^ ((n - 3) / 2)` above `s` is at most
`(1 - s²) ^ ((n - 1) / 2) / ((n - 1) s)`. -/
theorem integral_one_sub_sq_rpow_le {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫ t in Ioo s 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
      (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) / ((n - 1) * s) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hs1
    (g := fun t : ℝ ↦ -((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / ((n - 1) * s)))
    (g' := fun t ↦ t / s * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    (φ := fun t ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    ((continuousOn_one_sub_sq_rpow hn s).div_const _).fun_neg (fun t ht ↦ ?_)
    (integrableOn_one_sub_sq_rpow hn hs)
    fun t ht ↦ ?_
  · rw [intervalIntegral.integral_of_le hs1, integral_Ioc_eq_integral_Ioo] at h
    refine h.trans_eq ?_
    rw [one_pow, sub_self, zero_rpow (by linarith)]
    ring
  · have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    refine (((hasDerivAt_one_sub_sq_rpow ⟨hs.trans ht.1, ht.2⟩).div_const _).fun_neg.congr_deriv
      ?_).hasDerivWithinAt
    generalize (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = q
    field_simp
  · exact le_mul_of_one_le_left (rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      ((one_le_div hs).2 ht.1.le)

/-- The mass of the density `(1 - t²) ^ ((n - 3) / 2)` above `s` is at least
`s / ((n - 2) s² + 1) (1 - s²) ^ ((n - 1) / 2)`. -/
theorem le_integral_one_sub_sq_rpow {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s / ((n - 2) * s ^ 2 + 1) * (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) ≤
      ∫ t in Ioo s 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq (t : ℝ) : 0 < ((n : ℝ) - 2) * t ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg t)) one_pos
  set c := s ^ 2 / ((n - 2) * s ^ 2 + 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ -(c * ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / t)))
      (Icc s 1) :=
    (continuousOn_const.mul ((continuousOn_one_sub_sq_rpow hn s).div continuousOn_id
      fun t ht ↦ (hs.trans_le ht.1).ne')).fun_neg
  have hderiv (t : ℝ) (ht : t ∈ Ioo s 1) :
      HasDerivWithinAt (fun t : ℝ ↦ -(c * ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / t)))
        (c * (((n - 2) * t ^ 2 + 1) / t ^ 2) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioi t) t := by
    have ht0 := hs.trans ht.1
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have h2 : (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) =
        (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * (1 - t ^ 2) := by
      rw [← rpow_add_one h0.ne']
      ring_nf
    refine ((((hasDerivAt_one_sub_sq_rpow ⟨ht0, ht.2⟩).fun_div (hasDerivAt_id' t)
      ht0.ne').const_mul c).fun_neg.congr_deriv ?_).hasDerivWithinAt
    rw [h2]
    generalize (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = q
    field_simp
    ring
  have hle (t : ℝ) (ht : t ∈ Ioo s 1) :
      c * (((n - 2) * t ^ 2 + 1) / t ^ 2) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    have ht0 := hs.trans ht.1
    refine mul_le_of_le_one_left (rpow_nonneg (by nlinarith [ht.2]) _) ?_
    rw [div_mul_div_comm, div_le_one (mul_pos (hq s) (by positivity))]
    nlinarith [mul_self_le_mul_self hs.le ht.1.le]
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs1 hcont hderiv
    (integrableOn_one_sub_sq_rpow hn hs) hle
  rw [intervalIntegral.integral_of_le hs1, integral_Ioc_eq_integral_Ioo] at h
  refine Eq.trans_le ?_ h
  rw [one_pow, sub_self, zero_rpow (by linarith)]
  simp only [c]
  generalize (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) = q
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The mass of a spherical cap** of the unit sphere in dimension `n`, at the distance `s > 0`
from the centre, divided by `(1 - s²) ^ ((n - 1) / 2)`, is at least
`√((n - 2) / (2 π)) s / ((n - 2) s² + 1)` and at most `1 / (s √(2 π (n - 1)))`. Both bounds have the
same limit, relative to each other, if `n s²` tends to infinity. -/
theorem measureReal_uniformSphereMeasure_cap_bounds (hd : 2 ≤ finrank ℝ E) {u : E} (hu : ‖u‖ = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    √((finrank ℝ E - 2) / (2 * π)) * (s / ((finrank ℝ E - 2) * s ^ 2 + 1)) *
        (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) ≤
        (uniformSphereMeasure E).real {x | s ≤ inner ℝ u (x : E)} ∧
      (uniformSphereMeasure E).real {x | s ≤ inner ℝ u (x : E)} ≤
        (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) / (s * √(2 * π * (finrank ℝ E - 1))) := by
  have hn' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have h0 : 0 ≤ (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) := rpow_nonneg (by nlinarith) _
  have hc := polarConstant_pos hd
  rw [measureReal_uniformSphereMeasure_le_inner hd hu (by linarith)]
  constructor
  · rw [mul_assoc]
    have : 0 ≤ s / (((finrank ℝ E : ℝ) - 2) * s ^ 2 + 1) :=
      div_nonneg hs.le (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) zero_le_one)
    exact mul_le_mul (sqrt_le_polarConstant hd) (le_integral_one_sub_sq_rpow hd hs hs1)
      (mul_nonneg this h0) hc.le
  · refine (mul_le_mul (polarConstant_le_sqrt hd) (integral_one_sub_sq_rpow_le hd hs hs1)
      (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      (sqrt_nonneg _)).trans_eq ?_
    have h1 : (0 : ℝ) < finrank ℝ E - 1 := by linarith
    have h4 : √(2 * π * ((finrank ℝ E : ℝ) - 1)) = √(2 * π) * √((finrank ℝ E : ℝ) - 1) :=
      sqrt_mul (by positivity) _
    rw [sqrt_div h1.le, h4]
    have h2 := mul_self_sqrt h1.le
    have h3 : 0 < √((finrank ℝ E : ℝ) - 1) := sqrt_pos.2 h1
    have h5 : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
    generalize (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) = q at *
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination q * s * √(2 * π) * h2

/-- **The mass of a spherical cap** at a distance `s` between `√(2 / n)` and `1` from the centre is
between `(1 - s²) ^ ((n - 1) / 2) / (6 s √n)` and `(1 - s²) ^ ((n - 1) / 2) / (2 s √n)`. -/
theorem measureReal_uniformSphereMeasure_cap_bounds_of_two_div_le (hd : 2 ≤ finrank ℝ E) {u : E}
    (hu : ‖u‖ = 1) {s : ℝ} (hs : √(2 / finrank ℝ E) ≤ s) (hs1 : s ≤ 1) :
    (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) / (6 * s * √(finrank ℝ E)) ≤
        (uniformSphereMeasure E).real {x | s ≤ inner ℝ u (x : E)} ∧
      (uniformSphereMeasure E).real {x | s ≤ inner ℝ u (x : E)} ≤
        (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) / (2 * s * √(finrank ℝ E)) := by
  have hn0 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hs0 : 0 < s := (sqrt_pos.2 (by positivity)).trans_le hs
  obtain ⟨h1, h2⟩ := measureReal_uniformSphereMeasure_cap_bounds hd hu hs0 hs1
  have h0 : 0 ≤ (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) := rpow_nonneg (by nlinarith) _
  rcases hd.eq_or_lt with hn | hn
  · have h3 : s = 1 := hs1.antisymm (by simpa [← hn] using hs)
    have h4 : (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2) = 0 := by
      rw [h3, one_pow, sub_self, zero_rpow (by linarith)]
    rw [h4, zero_div] at h2
    rw [h4, zero_div, zero_div]
    exact ⟨measureReal_nonneg, h2⟩
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set n : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  have hsq : 2 ≤ n * s ^ 2 := by
    have := (sqrt_le_left hs0.le).1 hs
    rwa [div_le_iff₀' (by linarith)] at this
  constructor
  · refine le_trans ?_ h1
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h5 : (n - 2) * s ^ 2 + 1 ≤ (3 / 2 * n - 2) * s ^ 2 := by linarith
    have h6 : 0 < (n - 2) * s ^ 2 + 1 := by nlinarith [sq_nonneg s]
    have h7 : 3 / 2 * n - 2 ≤ 6 * √n * √((n - 2) / (2 * π)) := by
      rw [mul_assoc, ← sqrt_mul (by linarith)]
      refine le_trans (le_of_eq (by ring : _ = 6 * ((3 / 2 * n - 2) / 6)))
        (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (by norm_num))
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have h8 : ((3 / 2 * n - 2) / 6) ^ 2 * (2 * π) ≤ ((3 / 2 * n - 2) / 6) ^ 2 * (2 * 3.15) := by
        gcongr
        exact pi_lt_d2.le
      nlinarith
    rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ (by positivity) h6]
    calc 1 * ((n - 2) * s ^ 2 + 1) ≤ 6 * √n * √((n - 2) / (2 * π)) * s ^ 2 := by
          rw [one_mul]; exact h5.trans (mul_le_mul_of_nonneg_right h7 (sq_nonneg s))
      _ = _ := by ring
  · refine h2.trans (div_le_div_of_nonneg_left h0 (by positivity) ?_)
    have h5 : 2 * √n ≤ √(2 * π * (n - 1)) := by
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_sqrt (by linarith)]
      nlinarith [pi_gt_three]
    calc 2 * s * √n = s * (2 * √n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hs0.le
end TauCeti.Probability
