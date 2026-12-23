/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianTiltedAbsMonotone
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual

/-!
# The Almeida-Thouless line is approximated from the replica-symmetric region

For the Sherrington-Kirkpatrick model let `q = 𝔼 tanh² (β √q Z + h)` and
`α = β² 𝔼 (1 - tanh² (β √q Z + h))² = β² 𝔼 sech⁴ (β √q Z + h)`. This file proves that every point
`(β, h)` with `h ≥ 0` and `α ≤ 1` is a limit of points with a larger field and `α < 1`. So a
statement that is closed under limits needs a proof only in the open region `α < 1`.

If `q > 0`, the proof keeps the standard deviation `w = β √q` of the Gaussian variable fixed and
increases `h`. For every `h'` the numbers `q' = 𝔼 tanh² (w Z + h')` and `β' = w / √q'` solve the
fixed-point equation at `h'`, because `β' √q' = w`. Here `q'` is strictly increasing in `h'`, and
`𝔼 (1 - tanh² (w Z + h'))²` is strictly decreasing, so `α'` is strictly decreasing. If `q = 0`,
then `h = 0` and `β² ≤ 1`, and the proof uses `β' = β / (1 + h')`.

## Main results

* `SpinGlasses.integral_tanh_sq_lt_of_abs_lt` and
  `SpinGlasses.integral_one_sub_tanh_sq_sq_lt_of_abs_lt`: the two Gaussian means are strictly
  monotone in the absolute value of the field.
* `SpinGlasses.fixedPoint_mul_one_sub_sq_le`: `q (1 - β²) ≤ h²` for every solution `q`.
* `SpinGlasses.exists_tendsto_almeidaThouless_lt_one`: the approximation.
* `SpinGlasses.exists_forall_sq_mul_integral_one_sub_tanh_sq_sq_lt`: for a large field the strict
  condition holds for all `w` in a bounded set.

## References

* P. Lopatto, *Replica symmetry up to the de Almeida-Thouless line in the Sherrington-Kirkpatrick
  model*, arXiv:2604.11921, Proposition 1.2. The paper parametrizes the line by the implicit
  function theorem, which is not needed here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {β h h' q w : ℝ}

private theorem integrable_exp_mul_mul_of_bound {A : ℝ → ℝ} (hA : Continuous A)
    (hC : ∀ y, |A y| ≤ 1) (w x a : ℝ) :
    Integrable (fun y => Real.exp (a * y) * A (x + w * y)) (gaussianReal 0 1) :=
  (integrable_exp_mul_gaussianReal a).mul_bdd (c := 1) (hA.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun y => hC _)

/-- The mean `𝔼 tanh² (w Z + h)` is strictly increasing in `|h|`. -/
theorem integral_tanh_sq_lt_of_abs_lt (hw : w ≠ 0) (hh : |h| < |h'|) :
    ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1 <
      ∫ z, Real.tanh (w * z + h') ^ 2 ∂gaussianReal 0 1 := by
  simpa only [add_comm] using integral_comp_add_mul_gaussianReal_lt_of_abs_lt
    (A := fun x => Real.tanh x ^ 2) (fun x => by simp only [Real.tanh_neg, neg_sq])
    (fun x y hxy => sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 hxy)) hw
    (integrable_exp_mul_mul_of_bound (A := fun x => Real.tanh x ^ 2) (by fun_prop)
      Real.abs_tanh_sq_le_one w) hh

/-- The mean `𝔼 (1 - tanh² (w Z + h))² = 𝔼 sech⁴ (w Z + h)` is strictly decreasing in `|h|`. -/
theorem integral_one_sub_tanh_sq_sq_lt_of_abs_lt (hw : w ≠ 0) (hh : |h| < |h'|) :
    ∫ z, (1 - Real.tanh (w * z + h') ^ 2) ^ 2 ∂gaussianReal 0 1 <
      ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have key := integral_comp_add_mul_gaussianReal_lt_of_abs_lt
    (A := fun x => -(1 - Real.tanh x ^ 2) ^ 2) (fun x => by simp only [Real.tanh_neg, neg_sq])
    (fun x y hxy => neg_lt_neg (pow_lt_pow_left₀
      (sub_lt_sub_left (sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 hxy)) 1)
      (sub_nonneg.2 (Real.tanh_sq_lt_one y).le) two_ne_zero)) hw
    (integrable_exp_mul_mul_of_bound (A := fun x => -(1 - Real.tanh x ^ 2) ^ 2) (by fun_prop)
      (fun y => by
      have h1 := Real.tanh_sq_lt_one y
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (sub_nonneg.2 h1.le) (by linarith [sq_nonneg (Real.tanh y)])) w) hh
  simp only [integral_neg, neg_lt_neg_iff] at key
  simpa only [add_comm] using key

/-- `𝔼 (1 - tanh² (w Z + h))² ≤ 1`. So the Almeida-Thouless number is at most `β²`. -/
theorem integral_one_sub_tanh_sq_sq_le_one (w h : ℝ) :
    ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 1)
    (f := fun z => (1 - Real.tanh (w * z + h) ^ 2) ^ 2) (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_one_sub_tanh_sq_le _))
  rw [probReal_univ, mul_one] at h1
  exact (le_abs_self _).trans h1

/-- The variance factor `𝔼 (1 - tanh² Y)²` of the de Almeida–Thouless condition in terms of the
second and fourth moments of `tanh Y`. -/
theorem integral_one_sub_tanh_sq_sq_eq (w h : ℝ) :
    ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 =
      1 - 2 * ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1 +
        ∫ z, Real.tanh (w * z + h) ^ 4 ∂gaussianReal 0 1 := by
  have hi (k : ℕ) : Integrable (fun z => Real.tanh (w * z + h) ^ k) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (.of_forall fun z => by
      simpa using pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one (w * z + h)).le)
  simp_rw [show ∀ x : ℝ, (1 - x ^ 2) ^ 2 = 1 - 2 * x ^ 2 + x ^ 4 from fun x => by ring]
  rw [integral_add (f := fun z => 1 - 2 * Real.tanh (w * z + h) ^ 2)
      ((integrable_const _).sub ((hi 2).const_mul 2)) (hi 4),
    integral_sub (integrable_const _) ((hi 2).const_mul 2), integral_const_mul]
  simp

/-- **The overlap is small for a small field and `|β| < 1`:** a solution `q` of the fixed-point
equation satisfies `q (1 - β²) ≤ h²`, since `tanh² x ≤ x²`. -/
theorem fixedPoint_mul_one_sub_sq_le
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q) :
    q * (1 - β ^ 2) ≤ h ^ 2 := by
  have hq : 0 ≤ q := (fixedPoint_mem_Icc hfix).1
  have i1 := (IsGaussian.integrable_id (μ := gaussianReal 0 1)).const_mul (2 * (β * √q) * h)
  have i2 := ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).const_mul ((β * √q) ^ 2)
  have key := integral_mono (integrable_tanh_sq_affine (β * √q) h)
    ((i2.add i1).add (integrable_const (h ^ 2))) fun z => by
      have := sq_le_sq.2 (Real.abs_tanh_le_abs (β * √q * z + h))
      simp only [Pi.add_apply, id]
      linarith
  rw [hfix, integral_add' (i2.add i1) (integrable_const _), integral_add' i2 i1,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ] at key
  have e2 : ∫ z, id z ^ 2 ∂gaussianReal 0 1 = 1 := integral_sq_gaussianReal_zero_one
  have e1 : ∫ z, id z ∂gaussianReal 0 1 = 0 := by simp
  rw [e1, e2, mul_pow, Real.sq_sqrt hq] at key
  simp only [mul_one, mul_zero, add_zero, one_smul] at key
  linarith

/-- **Every point of the closed Almeida-Thouless region is a limit of points of the open region.**
Let `h ≥ 0` and `q = 𝔼 tanh² (β √q Z + h)`, and let `β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. Then there
are functions `β'` and `q'` of the field `h' > h` that tend to `β` and `q` as `h' → h`, such that
`q' h'` is a solution of the fixed-point equation at `(β' h', h')` and the Almeida-Thouless number
at this point is smaller than `1`.

For `q > 0` the product `β √q` is kept fixed. The case `q = 0` is `h = 0`, `β² ≤ 1`; there one takes
`β' = β / (1 + h')`. -/
theorem exists_tendsto_almeidaThouless_lt_one (hh : 0 ≤ h)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1) :
    ∃ β' q' : ℝ → ℝ, Tendsto β' (𝓝[>] h) (𝓝 β) ∧ Tendsto q' (𝓝[>] h) (𝓝 q) ∧
      ∀ h' > h,
        ∫ z, Real.tanh (β' h' * √(q' h') * z + h') ^ 2 ∂gaussianReal 0 1 = q' h' ∧
        β' h' ^ 2 * ∫ z, (1 - Real.tanh (β' h' * √(q' h') * z + h') ^ 2) ^ 2 ∂gaussianReal 0 1 <
          1 := by
  rcases (hfix ▸ integral_nonneg fun _ => sq_nonneg _ : 0 ≤ q).eq_or_lt with rfl | hq
  · -- `q = 0` forces `h = 0` and `β² ≤ 1`; approach from a smaller inverse temperature
    have h0 : h = 0 := Real.tanh_strictMono.injective
      (by simpa using hfix : Real.tanh h = Real.tanh 0)
    subst h0
    have hβ : β ^ 2 ≤ 1 := by simpa using hAT
    choose Q hQ hQfix using fun h' : ℝ => exists_fixedPoint (β / (1 + h')) h'
    refine ⟨fun h' => β / (1 + h'), Q, ?_, ?_, fun h' h1 => ⟨(hQfix h').symm, ?_⟩⟩
    · have h2 : Tendsto (fun h' : ℝ => β / (1 + h')) (𝓝 0) (𝓝 (β / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
      simpa using h2.mono_left nhdsWithin_le_nhds
    · have h2 : Tendsto (fun h' : ℝ => h' * (1 + h') ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun h' : ℝ => h' * (1 + h') ^ 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (.of_forall fun h' => (hQ h').1) ?_ h2
      filter_upwards [self_mem_nhdsWithin] with h' h1
      rw [Set.mem_Ioi] at h1
      have h3 := fixedPoint_mul_one_sub_sq_le (hQfix h').symm
      have h5 : 0 < (1 + h') ^ 2 := by positivity
      have h6 : Q h' * (1 - (β / (1 + h')) ^ 2) * (1 + h') ^ 2 =
        Q h' * ((1 + h') ^ 2 - β ^ 2) := by field_simp
      have h7 := mul_le_mul_of_nonneg_left
        (by nlinarith : h' ≤ (1 + h') ^ 2 - β ^ 2) (hQ h').1
      have h8 := mul_le_mul_of_nonneg_right h3 h5.le
      rw [h6] at h8
      exact le_of_mul_le_mul_right (h7.trans (h8.trans_eq (by ring))) h1
    · have h2 : (β / (1 + h')) ^ 2 < 1 := by
        have h3 : (0 : ℝ) < h' := h1
        rw [div_pow, div_lt_one (by positivity)]
        nlinarith
      exact (mul_le_of_le_one_right (sq_nonneg _) (integral_one_sub_tanh_sq_sq_le_one _ _)).trans_lt
        h2
  rcases eq_or_ne β 0 with rfl | hβ
  · refine ⟨fun _ => 0, fun h' => Real.tanh h' ^ 2, tendsto_const_nhds, ?_, fun h' _ => by simp⟩
    have h1 : Real.tanh h ^ 2 = q := by simpa using hfix
    rw [← h1]
    exact ((by fun_prop : Continuous fun x => Real.tanh x ^ 2).tendsto h).mono_left
      nhdsWithin_le_nhds
  have hq0 : 0 < √q := Real.sqrt_pos.2 hq
  have hw : β * √q ≠ 0 := mul_ne_zero hβ hq0.ne'
  set w := β * √q with hwdef
  set Q : ℝ → ℝ := fun h' => ∫ z, Real.tanh (w * z + h') ^ 2 ∂gaussianReal 0 1 with hQ
  have hQlt {h' : ℝ} (h1 : h < h') : q < Q h' := hfix.symm.trans_lt
    (integral_tanh_sq_lt_of_abs_lt hw (by rwa [abs_of_nonneg hh, abs_of_pos (hh.trans_lt h1)]))
  have hQc : Continuous Q := continuous_of_dominated (bound := fun _ => 1)
    (fun h' => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun h' => .of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (Real.tanh_sq_lt_one _).le)
    (integrable_const 1) (.of_forall fun z => by fun_prop)
  have hlim : Tendsto Q (𝓝[>] h) (𝓝 q) := by
    have := hQc.tendsto h
    rw [show Q h = q from hfix] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨fun h' => w / √(Q h'), Q, ?_, hlim, fun h' h1 => ?_⟩
  · have := (tendsto_const_nhds (x := w)).div hlim.sqrt hq0.ne'
    rwa [hwdef, mul_div_cancel_right₀ _ hq0.ne'] at this
  · have hQ0 : 0 < Q h' := hq.trans (hQlt h1)
    have hs : 0 < √(Q h') := Real.sqrt_pos.2 hQ0
    have e : w / √(Q h') * √(Q h') = w := div_mul_cancel₀ _ hs.ne'
    refine ⟨by dsimp only; rw [e], ?_⟩
    dsimp only
    rw [e, div_pow, Real.sq_sqrt hQ0.le]
    have hlt := integral_one_sub_tanh_sq_sq_lt_of_abs_lt hw
      (h := h) (h' := h') (by rwa [abs_of_nonneg hh, abs_of_pos (hh.trans_lt h1)])
    have hw2 : w ^ 2 = β ^ 2 * q := by rw [hwdef, mul_pow, Real.sq_sqrt hq.le]
    rw [div_mul_eq_mul_div, div_lt_one hQ0]
    calc w ^ 2 * ∫ z, (1 - Real.tanh (w * z + h') ^ 2) ^ 2 ∂gaussianReal 0 1
        < w ^ 2 * ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = q * (β ^ 2 * ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1) := by
          rw [hw2]; ring
      _ ≤ q := mul_le_of_le_one_right hq.le hAT
      _ < Q h' := hQlt h1

/-- For every `w₀` there is a field `H ≥ h` such that the de Almeida–Thouless condition holds at
`(w, H)` for all `|w| ≤ |w₀|`. -/
theorem exists_forall_sq_mul_integral_one_sub_tanh_sq_sq_lt (w₀ h : ℝ) :
    ∃ H ≥ h, ∀ w, |w| ≤ |w₀| →
      w ^ 2 * ∫ z, (1 - Real.tanh (w * z + H) ^ 2) ^ 2 ∂gaussianReal 0 1 <
        ∫ z, Real.tanh (w * z + H) ^ 2 ∂gaussianReal 0 1 := by
  have h1 : Tendsto (fun H : ℝ => (w₀ ^ 2 + 1) * (4 * Real.exp (2 * w₀ ^ 2 - 2 * H))) atTop
      (𝓝 ((w₀ ^ 2 + 1) * (4 * 0))) := by
    refine ((Real.tendsto_exp_atBot.comp ?_).const_mul 4).const_mul _
    exact tendsto_atBot_add_const_left _ _
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  rw [mul_zero, mul_zero] at h1
  obtain ⟨H, hH, hH1⟩ := ((h1.eventually_lt_const one_pos).and (eventually_ge_atTop h)).exists
  refine ⟨H, hH1, fun w hw => ?_⟩
  have h2 : w ^ 2 ≤ w₀ ^ 2 := sq_le_sq.2 hw
  have h3 := one_sub_integral_tanh_sq_le w H
  have h4 : 4 * Real.exp (2 * w ^ 2 - 2 * H) ≤ 4 * Real.exp (2 * w₀ ^ 2 - 2 * H) := by gcongr
  have h5 : ∫ z, (1 - Real.tanh (w * z + H) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤
      1 - ∫ z, Real.tanh (w * z + H) ^ 2 ∂gaussianReal 0 1 := by
    rw [← integral_one_sub_tanh_sq]
    refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      ((integrable_const (1 : ℝ)).sub (integrable_tanh_sq_affine w H)) (.of_forall fun z => ?_)
    exact pow_le_of_le_one (sub_nonneg.2 (Real.tanh_sq_lt_one _).le)
      (sub_le_self _ (sq_nonneg _)) two_ne_zero
  have h6 := mul_le_mul h2 h5 (integral_nonneg fun z => sq_nonneg _) (sq_nonneg w₀)
  have h7 := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : 0 ≤ w₀ ^ 2 + 1)
  linarith

end SpinGlasses
