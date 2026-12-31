/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
import LeanMachineLearning.ForMathlib.Analysis.Calculus.NegQuadraticBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ShiftedGaussian
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The objective `log cosh (β z + h) - β z² / 2`

The function `Φ z = log cosh (β z + h) - β z² / 2` is the exponent in the Gaussian representation
of the Curie--Weiss partition function (Talagrand, Section 4.1, proof of Lemma 4.1.2). Its
derivative is `β (tanh (β z + h) - z)`, so its critical points are the solutions of
`z = tanh (β z + h)`.

For `β > 0`, `h ≥ 0` and a positive root `m` of that equation:

* `log_cosh_sub_sq_lt_of_root`: `Φ z < Φ m` for `z ≥ 0`, `z ≠ m`;
* `log_cosh_sub_sq_lt_neg`: for `h > 0`, `Φ z < Φ (-z)` if `z < 0` (reflection);
* `exists_pos_forall_log_cosh_sub_sq_le`: the uniform bound (4.30), with the squared distance to
  the nearer of `m` and `-m` (the two maximizers when `h = 0`).

Without a field, `log_cosh_lt_half_sq` is the strict bound `log cosh x < x² / 2`, and
`exists_lt_sq_forall_log_cosh_mul_le` improves its constant on compact sets that do not contain `0`.
-/

@[expose] public section

open MeasureTheory Set

namespace Real

variable {β h m : ℝ}

/-- The derivative of `z ↦ log cosh (β z + h) - β z² / 2` is `β (tanh (β z + h) - z)`. -/
theorem hasDerivAt_log_cosh_sub_sq (β h z : ℝ) :
    HasDerivAt (fun z => Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2)
      (β * (Real.tanh (β * z + h) - z)) z := by
  have h1 : HasDerivAt (fun z => β * z + h) β z := by
    simpa using ((hasDerivAt_id z).const_mul β).add_const h
  have h2 := (Real.hasDerivAt_log_cosh (β * z + h)).comp z h1
  have h3 : HasDerivAt (fun z => β * z ^ 2 / 2) (β * z) z := by
    have := (((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul β).div_const 2
    convert this using 1
    · ext s; simp [pow_two]
    · simp; ring
  exact (h2.sub h3).congr_deriv (by ring)

/-- `log cosh x < x² / 2` for `x ≠ 0`, the strict form of `Real.cosh_le_exp_half_sq`. -/
theorem log_cosh_lt_half_sq {x : ℝ} (hx : x ≠ 0) : Real.log (Real.cosh x) < x ^ 2 / 2 := by
  rw [Real.log_lt_iff_lt_exp (Real.cosh_pos _)]
  have h1 := Real.cosh_le_exp_half_sq (x / 2)
  have h2 : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
    have := Real.cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.sinh_sq] at this
    linarith
  have h3 : Real.exp (x ^ 2 / 2) = (Real.exp ((x / 2) ^ 2 / 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : 1 < Real.exp ((x / 2) ^ 2 / 2) ^ 2 :=
    one_lt_pow₀ (Real.one_lt_exp_iff.2 (by positivity)) two_ne_zero
  have h5 := pow_le_pow_left₀ (Real.cosh_pos _).le h1 2
  rw [h2, h3]
  nlinarith

/-- **A smaller quadratic bound for `log cosh` away from zero.** For `b ≠ 0` and a compact set `K`
that does not contain `0` there is a constant `κ < b²` with `log cosh (b r) ≤ κ r² / 2` on `K`. -/
theorem exists_lt_sq_forall_log_cosh_mul_le {b : ℝ} (hb : b ≠ 0) {K : Set ℝ} (hK : IsCompact K)
    (h0 : 0 ∉ K) : ∃ κ < b ^ 2, ∀ r ∈ K, Real.log (Real.cosh (b * r)) ≤ κ * r ^ 2 / 2 := by
  have hr0 {r : ℝ} (hr : r ∈ K) : r ≠ 0 := fun h => h0 (h ▸ hr)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨b ^ 2 - 1, by linarith, by simp⟩
  have hc : ContinuousOn (fun r => 2 * Real.log (Real.cosh (b * r)) / r ^ 2) K := by
    have h1 : Continuous fun r => 2 * Real.log (Real.cosh (b * r)) :=
      ((Real.continuous_cosh.comp (continuous_const_mul b)).log
        fun r => (Real.cosh_pos _).ne').const_mul 2
    exact h1.continuousOn.div (by fun_prop) fun r hr => pow_ne_zero 2 (hr0 hr)
  obtain ⟨r₀, hr₀, hmax⟩ := hK.exists_isMaxOn hne hc
  refine ⟨2 * Real.log (Real.cosh (b * r₀)) / r₀ ^ 2, ?_, fun r hr => ?_⟩
  · have h1 := log_cosh_lt_half_sq (mul_ne_zero hb (hr0 hr₀))
    have h2 : 0 < r₀ ^ 2 := by have := hr0 hr₀; positivity
    rw [div_lt_iff₀ h2]
    linarith [mul_pow b r₀ 2]
  · have h1 := hmax hr
    have h2 : 0 < r ^ 2 := by have := hr0 hr; positivity
    rw [mem_ofPred_eq, div_le_iff₀ h2] at h1
    linarith

/-- Reflection: for `h > 0` and `z < 0`, `Φ z < Φ (-z)` where
`Φ z = log cosh (β z + h) - β z² / 2`. -/
theorem log_cosh_sub_sq_lt_neg (hβ : 0 < β) (hh : 0 < h) {z : ℝ} (hz : z < 0) :
    Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 <
      Real.log (Real.cosh (β * (-z) + h)) - β * (-z) ^ 2 / 2 := by
  have : Real.cosh (β * z + h) < Real.cosh (β * (-z) + h) := by
    refine Real.cosh_lt_cosh.2 ?_
    rw [abs_of_pos (by nlinarith : 0 < β * (-z) + h)]
    rw [abs_lt]
    constructor <;> nlinarith
  have := Real.log_lt_log (Real.cosh_pos _) this
  nlinarith

/-- On `[0, ∞)` the objective is strictly below its value at the positive root. -/
theorem log_cosh_sub_sq_lt_of_root (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) {z : ℝ} (hz : 0 ≤ z) (hne : z ≠ m) :
    Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 <
      Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 := by
  have hd := hasDerivAt_log_cosh_sub_sq β h
  have hcont : Continuous fun z => Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  rcases lt_or_gt_of_ne hne with hzm | hzm
  · have hmono : StrictMonoOn (fun z => Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2)
        (Icc 0 m) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 m) hcont.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      have := Real.tanh_mul_add_sub_self_pos_of_lt_of_root hh hroot ht.1 ht.2
      exact mul_pos hβ this
    exact hmono (mem_Icc.2 ⟨hz, hzm.le⟩) (mem_Icc.2 ⟨hm.le, le_rfl⟩) hzm
  · have hanti : StrictAntiOn (fun z => Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2)
        (Ici m) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici m) hcont.continuousOn fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have := Real.tanh_mul_add_sub_self_neg_of_root_lt hh hm hroot ht
      exact mul_neg_of_pos_of_neg hβ this
    exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hzm.le) hzm

/-- Quadratic tail bound for the objective. -/
theorem log_cosh_sub_sq_sub_le_neg_mul_sq_of_le_abs (hβ : 0 < β) (M : ℝ) {z : ℝ}
    (hz : 8 + (|h| + |M|) / β ≤ |z|) :
    Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 - M ≤ -(β / 4) * z ^ 2 := by
  have h1 := Real.log_cosh_le_abs (β * z + h)
  have h2 : |β * z + h| ≤ β * |z| + |h| := by
    calc |β * z + h| ≤ |β * z| + |h| := abs_add_le _ _
      _ = β * |z| + |h| := by rw [abs_mul, abs_of_pos hβ]
  have h3 : |h| + |M| ≤ β * |z| := by
    have := (div_le_iff₀ hβ).1 (show (|h| + |M|) / β ≤ |z| - 8 by linarith)
    nlinarith
  have h4 : 8 ≤ |z| := by
    have : 0 ≤ (|h| + |M|) / β := by positivity
    linarith
  have h5 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  have h6 : -M ≤ |M| := neg_le_abs M
  have h7 : β * (8 * |z|) ≤ β * |z| ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
  nlinarith

/-- **Uniform quadratic bound (4.30).** For `β > 0`, `h ≥ 0` and a positive root `m` of
`m = tanh (β m + h)`, `Φ z - Φ m ≤ -c (z - m)²` or `≤ -c (z + m)²` for every `z`. -/
theorem exists_pos_forall_log_cosh_sub_sq_le (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) :
    ∃ c > 0, ∀ z : ℝ,
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -c * (z - m) ^ 2 ∨
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -c * (z + m) ^ 2 := by
  set Φ : ℝ → ℝ := fun z => Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 with hΦ
  have hd := hasDerivAt_log_cosh_sub_sq β h
  have hcont : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  -- it suffices to bound the even function `z ↦ Φ |z| - Φ m`, whose zeros are `m` and `-m`
  have hle (z : ℝ) : Φ z ≤ Φ |z| := by
    have h1 : |β * z + h| ≤ |β * |z| + h| := by
      rw [abs_of_nonneg (by positivity : 0 ≤ β * |z| + h)]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hβ, abs_of_nonneg hh])
    simp only [hΦ, sq_abs]
    exact sub_le_sub_right (Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.2 h1)) _
  obtain ⟨cm, hcm, δ, hδ, hloc⟩ := exists_pos_forall_abs_sub_lt_le_neg_mul_sq
    (ψ := Φ) (ψ' := fun z => β * (Real.tanh (β * z + h) - z)) (a := m)
    (ψ'' := β * (β * (1 - Real.tanh (β * m + h) ^ 2) - 1)) (Filter.Eventually.of_forall hd)
    (by simp [hroot])
    ((Real.hasDerivAt_tanh_mul_add_sub_self β h m).const_mul β)
    (mul_neg_of_pos_of_neg hβ (Real.mul_one_sub_tanh_sq_sub_one_neg_of_root hh hm hroot))
  have hlocm (z : ℝ) (hz : ‖z - m‖ < min δ m) : Φ |z| - Φ m ≤ -cm * ‖z - m‖ ^ 2 := by
    rw [lt_min_iff, Real.norm_eq_abs] at hz
    rw [abs_of_pos (by linarith [(abs_lt.1 hz.2).1] : 0 < z), Real.norm_eq_abs, sq_abs]
    linarith [hloc z hz.1]
  obtain ⟨c, hc, hQ⟩ := exists_pos_forall_exists_mem_le_neg_mul_sq (E := ℝ) {m, -m}
    ⟨m, by simp⟩ ((hcont.comp continuous_abs).sub (continuous_const (y := Φ m)))
    (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact sub_neg.2 (log_cosh_sub_sq_lt_of_root hβ hh hm hroot (abs_nonneg z) fun h =>
        (eq_or_eq_neg_of_abs_eq h).elim hz.1 hz.2))
    (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨cm, hcm, _, lt_min hδ hm, hlocm⟩
      · refine ⟨cm, hcm, _, lt_min hδ hm, fun z hz => ?_⟩
        have e : ‖-z - m‖ = ‖z - -m‖ := by rw [show -z - m = -(z - -m) by ring, norm_neg]
        simpa [e] using hlocm (-z) (e ▸ hz))
    ⟨β / 4, by positivity, 8 + (|h| + |Φ m|) / β, fun z hz => by
      have := log_cosh_sub_sq_sub_le_neg_mul_sq_of_le_abs hβ (Φ m) (hz.trans (abs_abs z).ge)
      rw [Real.norm_eq_abs]
      exact this⟩
  refine ⟨c, hc, fun z => ?_⟩
  obtain ⟨a, ha, hz⟩ := hQ z
  have hz' := (sub_le_sub_right (hle z) (Φ m)).trans hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact .inl (by simpa [Real.norm_eq_abs, sq_abs] using hz')
  · exact .inr (by simpa [Real.norm_eq_abs, sq_abs, sub_neg_eq_add] using hz')

/-- Tangent lower bound: at a root `m = tanh (β m + h)`, `Φ z ≥ Φ m - β (z - m)² / 2`. -/
theorem log_cosh_sub_sq_ge_of_root {β h m : ℝ} (hroot : Real.tanh (β * m + h) = m) (z : ℝ) :
    Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 - β * (z - m) ^ 2 / 2 ≤
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 := by
  have := Real.log_cosh_add_tanh_mul_sub_le_log_cosh (β * m + h) (β * z + h)
  rw [hroot] at this
  nlinarith


/-- Algebra for the Gaussian normalization. -/
private theorem sqrt_mul_sqrt_div_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    √(x / (2 * Real.pi)) * √(Real.pi / y) = √(x / (2 * y)) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- **Two-sided bound on `A_N` in the proof of Lemma 4.1.2.** Let `β > 0` and let `m` be a root of
`m = tanh (β m + h)`. If `Φ z - Φ m ≤ -c (z ∓ m)²` for every `z` (one of the two signs), where
`Φ z = log cosh (β z + h) - β z² / 2`, then there is `U` such that for every `N ≥ 1`
`1 ≤ √(N β / (2π)) ∫ exp (N (Φ z - Φ m)) dz ≤ U`. -/
theorem exists_forall_one_le_and_le_sqrt_mul_integral_exp_mul {β h m : ℝ} (hβ : 0 < β)
    (hroot : Real.tanh (β * m + h) = m)
    (hq : ∃ c > 0, ∀ z : ℝ,
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -c * (z - m) ^ 2 ∨
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -c * (z + m) ^ 2) :
    ∃ U : ℝ, ∀ N : ℕ, 0 < N →
      1 ≤ √(N * β / (2 * Real.pi)) * ∫ z : ℝ, Real.exp (N *
          (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
            (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) ∧
      √(N * β / (2 * Real.pi)) * ∫ z : ℝ, Real.exp (N *
          (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
            (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) ≤ U := by
  obtain ⟨c, hc, hq⟩ := hq
  refine ⟨2 * √(β / (2 * c)), fun N hN => ?_⟩
  set q : ℝ → ℝ := fun z => Real.exp (N *
    (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
      (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) with hqdef
  have hqc : Continuous q := by
    simp only [hqdef]
    fun_prop
  have hlo : ∀ z, Real.exp (-(N * β / 2) * (z - m) ^ 2) ≤ q z := fun z => by
    simp only [hqdef]
    refine Real.exp_le_exp.2 ?_
    have := log_cosh_sub_sq_ge_of_root hroot z
    nlinarith
  have hup : ∀ z, q z ≤ Real.exp (-(N * c) * (z - m) ^ 2) + Real.exp (-(N * c) * (z - -m) ^ 2) :=
    fun z => by
    simp only [hqdef]
    rcases hq z with h1 | h1
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      nlinarith
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      rw [sub_neg_eq_add]
      nlinarith
  have hint_up : Integrable (fun z : ℝ => Real.exp (-(N * c) * (z - m) ^ 2) +
      Real.exp (-(N * c) * (z - -m) ^ 2)) :=
    (integrable_exp_neg_mul_sq_sub (by positivity) m).add
      (integrable_exp_neg_mul_sq_sub (by positivity) (-m))
  have hint_q : Integrable q :=
    hint_up.mono' hqc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hup z)
  have hsq : 0 < √(N * β / (2 * Real.pi)) := Real.sqrt_pos.2 (by positivity)
  constructor
  · have h1 : ∫ z, Real.exp (-(N * β / 2) * (z - m) ^ 2) ≤ ∫ z, q z :=
      integral_mono (integrable_exp_neg_mul_sq_sub (by positivity) m) hint_q hlo
    rw [integral_exp_neg_mul_sq_sub] at h1
    have h2 := sqrt_mul_sqrt_div_eq (x := N * β) (y := N * β / 2) (by positivity) (by positivity)
    have h3 : N * β / (2 * (N * β / 2)) = 1 := by field_simp
    rw [h3, Real.sqrt_one] at h2
    calc (1 : ℝ) = √(N * β / (2 * Real.pi)) * √(Real.pi / (N * β / 2)) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hsq.le
  · have h1 : ∫ z, q z ≤ ∫ z, (Real.exp (-(N * c) * (z - m) ^ 2) +
        Real.exp (-(N * c) * (z - -m) ^ 2)) := integral_mono hint_q hint_up hup
    rw [integral_add (integrable_exp_neg_mul_sq_sub (by positivity) m)
      (integrable_exp_neg_mul_sq_sub (by positivity) (-m)),
      integral_exp_neg_mul_sq_sub, integral_exp_neg_mul_sq_sub] at h1
    have h2 := sqrt_mul_sqrt_div_eq (x := N * β) (y := N * c) (by positivity) (by positivity)
    have h3 : N * β / (2 * (N * c)) = β / (2 * c) := by field_simp
    rw [h3] at h2
    calc _ ≤ √(N * β / (2 * Real.pi)) * (√(Real.pi / (N * c)) + √(Real.pi / (N * c))) :=
          mul_le_mul_of_nonneg_left h1 hsq.le
      _ = 2 * √(β / (2 * c)) := by rw [← h2]; ring

/-- **Quadratic upper bound for any root.** For `β > 0` and any root `m` of `m = tanh (β m + h)`,
`Φ z - Φ m ≤ -(β (1 - β) / 2) (z - m)²` where `Φ z = log cosh (β z + h) - β z² / 2`. It is
informative for `β < 1` (subcritical), where the coefficient is positive. -/
theorem log_cosh_sub_sq_sub_le_of_root {β h m : ℝ} (hβ : 0 < β)
    (hroot : Real.tanh (β * m + h) = m) (z : ℝ) :
    Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
        (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -(β * (1 - β) / 2) * (z - m) ^ 2 := by
  have h := le_sub_mul_sq_of_hasDerivAt (m := m) (z := z) (κ := β * (1 - β))
    (fun t _ => hasDerivAt_log_cosh_sub_sq β h t) fun t _ => by
      have h1 := Real.abs_tanh_sub_tanh_le (β * t + h) (β * m + h)
      rw [hroot, show β * t + h - (β * m + h) = β * (t - m) by ring, abs_mul, abs_of_pos hβ] at h1
      have h2 : (Real.tanh (β * t + h) - m) * (t - m) ≤ β * (t - m) ^ 2 := by
        calc (Real.tanh (β * t + h) - m) * (t - m)
            ≤ |Real.tanh (β * t + h) - m| * |t - m| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ β * |t - m| * |t - m| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = β * (t - m) ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]
      linear_combination β * h2
  linarith

/-- **One-sided quadratic bound at a nonnegative root (Talagrand, proof of Proposition 4.3.6).**
For `β > 0`, `h ≥ 0`, a root `m = tanh (β m + h)` and `z ≥ m`, with
`Φ z = log cosh (β z + h) - β z² / 2`,
`Φ z - Φ m ≤ -(β (1 - β (1 - m²)) / 2) (z - m)²`. The coefficient `β (1 - β (1 - m²)) = -Φ''(m)` is
sharper than `β (1 - β)` of `log_cosh_sub_sq_sub_le_of_root` since `m < 1`. -/
theorem log_cosh_sub_sq_sub_le_of_root_of_le {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hroot : Real.tanh (β * m + h) = m) {z : ℝ} (hz : m ≤ z) :
    Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
        (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤
      -(β * (1 - β * (1 - m ^ 2)) / 2) * (z - m) ^ 2 := by
  have h := le_sub_mul_sq_of_hasDerivAt (m := m) (z := z) (κ := β * (1 - β * (1 - m ^ 2)))
    (fun t _ => hasDerivAt_log_cosh_sub_sq β h t) fun t ht => by
      have ht : m ≤ t := (uIcc_of_le hz ▸ ht).1
      have hc := ConcaveOn.le_add_mul_sub_of_hasDerivAt
        (strictConcaveOn_tanh_mul_add_sub_self hβ hh).concaveOn (mem_Ici.2 hm)
        (hasDerivAt_tanh_mul_add_sub_self β h m) (mem_Ici.2 (hm.trans ht))
      rw [hroot, sub_self, zero_add] at hc
      linear_combination β * (t - m) * hc
  linarith

end Real
