/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.NegQuadraticBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ShiftedGaussian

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
      have := Real.tanh_mul_add_sub_self_pos_of_lt_of_root hβ hh hm hroot ht.1 ht.2
      exact mul_pos hβ this
    exact hmono (mem_Icc.2 ⟨hz, hzm.le⟩) (mem_Icc.2 ⟨hm.le, le_rfl⟩) hzm
  · have hanti : StrictAntiOn (fun z => Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2)
        (Ici m) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici m) hcont.continuousOn fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have := Real.tanh_mul_add_sub_self_neg_of_root_lt hβ hh hm hroot ht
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
  -- local bound at `m`
  obtain ⟨cm, hcm, δ, hδ, hloc⟩ := exists_pos_forall_abs_sub_lt_le_neg_mul_sq
    (ψ := Φ) (ψ' := fun z => β * (Real.tanh (β * z + h) - z)) (a := m)
    (ψ'' := β * (β * (1 - Real.tanh (β * m + h) ^ 2) - 1)) hd (by simp [hroot])
    ((Real.hasDerivAt_tanh_mul_add_sub_self β h m).const_mul β)
    (mul_neg_of_pos_of_neg hβ (Real.mul_one_sub_tanh_sq_sub_one_neg_of_root hβ hh hm hroot))
  obtain ⟨ct, hct, R, hR⟩ : ∃ c > 0, ∃ R : ℝ, ∀ z, R ≤ |z| → Φ z - Φ m ≤ -c * z ^ 2 :=
    ⟨β / 4, by positivity, 8 + (|h| + |Φ m|) / β, fun z hz =>
      log_cosh_sub_sq_sub_le_neg_mul_sq_of_le_abs hβ (Φ m) hz⟩
  have hmax : ∀ z, 0 ≤ z → z ≠ m → Φ z < Φ m := fun z hz hne =>
    log_cosh_sub_sq_lt_of_root hβ hh hm hroot hz hne
  have hψc : Continuous fun z => Φ z - Φ m := hcont.sub continuous_const
  have htail : ∃ c > 0, ∃ R : ℝ, ∀ z : ℝ, R ≤ ‖z‖ → Φ z - Φ m ≤ -c * ‖z‖ ^ 2 := by
    obtain ⟨c, hc, R, hR'⟩ := (⟨ct, hct, R, hR⟩ : ∃ c > 0, ∃ R : ℝ, ∀ z, R ≤ |z| →
      Φ z - Φ m ≤ -c * z ^ 2)
    exact ⟨c, hc, R, fun z hz => by
      simpa only [Real.norm_eq_abs, sq_abs] using hR' z (by simpa using hz)⟩
  have hlocm : ∀ z : ℝ, ‖z - m‖ < δ → Φ z - Φ m ≤ -cm * ‖z - m‖ ^ 2 := fun z hz => by
    simp only [Real.norm_eq_abs, sq_abs] at hz ⊢
    linarith [hloc z hz]
  rcases hh.eq_or_lt with hh0 | hhpos
  · -- zero field: two wells
    have hev : ∀ z, Φ (-z) = Φ z := fun z => by simp [hΦ, ← hh0]
    obtain ⟨c, hc, hQ⟩ := exists_pos_forall_exists_mem_le_neg_mul_sq (E := ℝ) {m, -m}
      ⟨m, by simp⟩ hψc
      (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rcases le_or_gt 0 z with hz0 | hz0
        · exact sub_neg.2 (hmax z hz0 hz.1)
        · have := hmax (-z) (by linarith) (fun h => hz.2 (by linarith))
          rw [hev] at this
          exact sub_neg.2 this)
      (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact ⟨cm, hcm, δ, hδ, hlocm⟩
        · refine ⟨cm, hcm, δ, hδ, fun z hz => ?_⟩
          have e : ‖-z - m‖ = ‖z - -m‖ := by
            rw [show -z - m = -(z - -m) by ring, norm_neg]
          have := hlocm (-z) (by rw [e]; exact hz)
          rw [hev, e] at this
          exact this)
      htail
    refine ⟨c, hc, fun z => ?_⟩
    obtain ⟨a, ha, hz⟩ := hQ z
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · left; simpa [Real.norm_eq_abs, sq_abs] using hz
    · right; simpa [Real.norm_eq_abs, sq_abs, sub_neg_eq_add] using hz
  · -- positive field: one well
    obtain ⟨c, hc, hQ⟩ := exists_pos_forall_exists_mem_le_neg_mul_sq (E := ℝ) {m}
      ⟨m, by simp⟩ hψc
      (fun z hz => by
        simp only [Finset.mem_singleton] at hz
        rcases le_or_gt 0 z with hz0 | hz0
        · exact sub_neg.2 (hmax z hz0 hz)
        · have h1 := log_cosh_sub_sq_lt_neg hβ hhpos hz0
          have h2 : Φ (-z) ≤ Φ m := by
            rcases eq_or_ne (-z) m with h | h
            · rw [h]
            · exact (hmax (-z) (by linarith) h).le
          exact sub_neg.2 (lt_of_lt_of_le h1 h2))
      (fun a ha => by
        simp only [Finset.mem_singleton] at ha
        subst ha
        exact ⟨cm, hcm, δ, hδ, hlocm⟩)
      htail
    refine ⟨c, hc, fun z => ?_⟩
    obtain ⟨a, ha, hz⟩ := hQ z
    simp only [Finset.mem_singleton] at ha
    subst ha
    left; simpa [Real.norm_eq_abs, sq_abs] using hz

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
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set q : ℝ → ℝ := fun z => Real.exp (N *
    (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
      (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) with hqdef
  have hqc : Continuous q := by
    simp only [hqdef]
    have : Continuous fun z : ℝ => Real.log (Real.cosh (β * z + h)) := by
      refine Continuous.log (by fun_prop) fun z => (Real.cosh_pos _).ne'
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
  set κ : ℝ := β * (1 - β) with hκ
  let u : ℝ → ℝ := fun t => Real.log (Real.cosh (β * t + h)) - β * t ^ 2 / 2 +
    κ / 2 * (t - m) ^ 2
  have hud : ∀ t, HasDerivAt u (β * (Real.tanh (β * t + h) - t) + κ * (t - m)) t := fun t => by
    have h0 := (((hasDerivAt_id t).sub_const m).mul ((hasDerivAt_id t).sub_const m)).const_mul
      (κ / 2)
    have h1 : HasDerivAt (fun t => κ / 2 * (t - m) ^ 2) (κ * (t - m)) t := by
      convert h0 using 1
      · ext s; simp [pow_two]
      · simp; ring
    exact (hasDerivAt_log_cosh_sub_sq β h t).add h1
  have hucont : Continuous u := continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have hlip : ∀ t, |Real.tanh (β * t + h) - m| ≤ β * |t - m| := fun t => by
    have := Real.abs_tanh_sub_tanh_le (β * t + h) (β * m + h)
    rw [hroot] at this
    calc |Real.tanh (β * t + h) - m| ≤ |β * t + h - (β * m + h)| := this
      _ = β * |t - m| := by
        rw [show β * t + h - (β * m + h) = β * (t - m) by ring, abs_mul, abs_of_pos hβ]
  have key : u z ≤ u m := by
    rcases le_total m z with hmz | hzm
    · refine antitoneOn_of_deriv_nonpos (convex_Ici m) hucont.continuousOn
        (fun t _ => (hud t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
        (mem_Ici.2 le_rfl) (mem_Ici.2 hmz) hmz
      rw [(hud t).deriv]
      rw [interior_Ici] at ht
      have ht : m < t := ht
      have h1 := (abs_le.1 (hlip t)).2
      rw [abs_of_pos (sub_pos.2 ht)] at h1
      nlinarith [sub_pos.2 ht]
    · refine monotoneOn_of_deriv_nonneg (convex_Iic m) hucont.continuousOn
        (fun t _ => (hud t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
        (mem_Iic.2 hzm) (mem_Iic.2 le_rfl) hzm
      rw [(hud t).deriv]
      rw [interior_Iic] at ht
      have ht : t < m := ht
      have h1 := (abs_le.1 (hlip t)).1
      rw [abs_of_neg (sub_neg.2 ht)] at h1
      nlinarith [sub_neg.2 ht]
  simp only [u, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at key
  nlinarith [key]

/-- **One-sided quadratic bound at a positive root (Talagrand, proof of Proposition 4.3.6).** For
`β > 0`, `h ≥ 0`, a positive root `m = tanh (β m + h)` and `z ≥ m`, with
`Φ z = log cosh (β z + h) - β z² / 2`,
`Φ z - Φ m ≤ -(β (1 - β (1 - m²)) / 2) (z - m)²`. The coefficient `β (1 - β (1 - m²)) = -Φ''(m)` is
sharper than `β (1 - β)` of `log_cosh_sub_sq_sub_le_of_root` since `m < 1`. -/
theorem log_cosh_sub_sq_sub_le_of_root_of_le {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) {z : ℝ} (hz : m ≤ z) :
    Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
        (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤
      -(β * (1 - β * (1 - m ^ 2)) / 2) * (z - m) ^ 2 := by
  set κ : ℝ := β * (1 - β * (1 - m ^ 2)) with hκ
  let u : ℝ → ℝ := fun t => Real.log (Real.cosh (β * t + h)) - β * t ^ 2 / 2 +
    κ / 2 * (t - m) ^ 2
  have hud : ∀ t, HasDerivAt u (β * (Real.tanh (β * t + h) - t) + κ * (t - m)) t := fun t => by
    have h0 := (((hasDerivAt_id t).sub_const m).mul ((hasDerivAt_id t).sub_const m)).const_mul
      (κ / 2)
    have h1 : HasDerivAt (fun t => κ / 2 * (t - m) ^ 2) (κ * (t - m)) t := by
      convert h0 using 1
      · ext s; simp [pow_two]
      · simp; ring
    exact (hasDerivAt_log_cosh_sub_sq β h t).add h1
  have hucont : Continuous u := continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have htan : ∀ t, m ≤ t → Real.tanh (β * t + h) - m ≤ β * (1 - m ^ 2) * (t - m) := fun t ht => by
    have hc := ConcaveOn.le_add_mul_sub_of_hasDerivAt
      (strictConcaveOn_tanh_mul_add_sub_self hβ hh).concaveOn (mem_Ici.2 hm.le)
      (hasDerivAt_tanh_mul_add_sub_self β h m) (mem_Ici.2 (hm.le.trans ht))
    rw [hroot, sub_self, zero_add] at hc
    nlinarith [hc]
  have key : u z ≤ u m := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici m) hucont.continuousOn
      (fun t _ => (hud t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
    rw [(hud t).deriv]
    rw [interior_Ici] at ht
    have ht : m < t := ht
    nlinarith [htan t ht.le]
  simp only [u, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at key
  nlinarith [key]

end Real
