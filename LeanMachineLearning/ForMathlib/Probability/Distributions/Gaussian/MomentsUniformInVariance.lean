/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.CutoffApproximation

/-!
# Comparing centered Gaussian laws of different variances

A function integrable against the centered Gaussian law of variance `b` and bounded on `[-1, 1]`
is integrable against every centered Gaussian law of variance `w ≤ b / 2`, with a bound uniform
in `w`.  Away from `[-1, 1]` the density of `𝒩(0, w)` is at most `2 √b` times that of `𝒩(0, b)`;
on `[-1, 1]` the function itself is bounded.  This is how a moment condition "for every Gaussian
random variable" (Talagrand's condition (1.196)) gives moment bounds uniform over a bounded range
of variances.

## Main declarations

* `ProbabilityTheory.gaussianPDFReal_le_two_mul_sqrt_mul`: the density comparison off `[-1, 1]`.
* `ProbabilityTheory.lintegral_gaussianReal_le_of_two_mul_le`: the comparison of lower integrals.
* `ProbabilityTheory.exists_integral_gaussianReal_le`: a bound on `∫ f d𝒩(0, w)` uniform in
  `w ≤ B`, for continuous `f ≥ 0` that is integrable against `𝒩(0, 2B)`.
* `ProbabilityTheory.integrable_and_integral_pow_le_of_abs_le_exp`: Gaussian moments of an
  exponentially bounded function.
* `ProbabilityTheory.exists_integral_abs_iterate_deriv_cutoff_pow_le`: Gaussian moments of the
  derivatives of the cut-offs `χ (c x) U x - c₀` of a function `U` satisfying (1.196), uniform in
  the cut-off, in `|c| ≤ 1`, `|c₀| ≤ K` and in the variance `w ≤ B`.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- `√t ≤ exp t` for every real `t`. -/
theorem sqrt_le_exp (t : ℝ) : √t ≤ exp t := by
  rcases le_total t 0 with ht | ht
  · rw [Real.sqrt_eq_zero'.2 ht]
    exact (exp_pos t).le
  · calc √t ≤ √((t + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = t + 1 := Real.sqrt_sq (by linarith)
      _ ≤ exp t := add_one_le_exp t

/-- If `g` is integrable against `𝒩(0, v²)`, then `t ↦ g (v t)` is integrable against the standard
Gaussian. -/
theorem integrable_comp_mul_gaussianReal_of_integrable {g : ℝ → ℝ} (v : ℝ)
    (h : Integrable g (gaussianReal 0 ⟨v ^ 2, sq_nonneg v⟩)) :
    Integrable (fun t => g (v * t)) (gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (v * ·) = gaussianReal 0 ⟨v ^ 2, sq_nonneg v⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  rw [← hmap] at h
  exact (integrable_map_measure h.1 (measurable_const_mul v).aemeasurable).1 h

/-- **Density comparison.**  If `0 < w` and `2 w ≤ b`, then for `|x| ≥ 1` the density of
`𝒩(0, w)` at `x` is at most `2 √b` times the density of `𝒩(0, b)` at `x`. -/
theorem gaussianPDFReal_le_two_mul_sqrt_mul {w b : ℝ≥0} (hw : 0 < w) (hwb : 2 * w ≤ b) {x : ℝ}
    (hx : 1 ≤ |x|) : gaussianPDFReal 0 w x ≤ 2 * √b * gaussianPDFReal 0 b x := by
  have hw' : (0 : ℝ) < w := hw
  have hb' : (0 : ℝ) < b := by
    have : (2 : ℝ) * w ≤ b := by exact_mod_cast hwb
    linarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  simp only [gaussianPDFReal, sub_zero]
  -- the exponent of the ratio is at most `-x² / (4 w) ≤ -1 / (4 w)`
  have hexp : exp (-x ^ 2 / (2 * w)) ≤ exp (-1 / (4 * w)) * exp (-x ^ 2 / (2 * b)) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h1 : x ^ 2 / (2 * b) ≤ x ^ 2 / (4 * w) := by
      have : (2 : ℝ) * w ≤ b := by exact_mod_cast hwb
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : 1 / (4 * w) ≤ x ^ 2 / (4 * w) := div_le_div_of_nonneg_right hx2 (by positivity)
    have h3 : x ^ 2 / (2 * w) = x ^ 2 / (4 * w) + x ^ 2 / (4 * w) := by field_simp; ring
    rw [neg_div, neg_div, neg_div, h3]
    linarith
  -- `exp (-1 / (4 w)) ≤ 2 √w`, from `√t ≤ exp t` at `t = 1 / (4 w)`
  have hsmall : exp (-1 / (4 * w)) ≤ 2 * √(w : ℝ) := by
    have hsw : 0 < √(w : ℝ) := Real.sqrt_pos.2 hw'
    have hs : √(1 / (4 * (w : ℝ))) = 1 / (2 * √(w : ℝ)) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h := sqrt_le_exp (1 / (4 * w))
    rw [hs, div_le_iff₀ (by positivity)] at h
    rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  have hnorm : (√(2 * π * w))⁻¹ * (2 * √(w : ℝ)) = 2 * √(b : ℝ) * (√(2 * π * b))⁻¹ := by
    rw [Real.sqrt_mul' _ hw'.le, Real.sqrt_mul' _ hb'.le]
    have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have : 0 < √(w : ℝ) := Real.sqrt_pos.2 hw'
    have : 0 < √(b : ℝ) := Real.sqrt_pos.2 hb'
    field_simp
  calc (√(2 * π * w))⁻¹ * exp (-x ^ 2 / (2 * w))
      ≤ (√(2 * π * w))⁻¹ * (2 * √(w : ℝ) * exp (-x ^ 2 / (2 * b))) := by
        refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hsmall (exp_pos _).le
    _ = 2 * √(b : ℝ) * ((√(2 * π * b))⁻¹ * exp (-x ^ 2 / (2 * b))) := by
        rw [← mul_assoc, hnorm, mul_assoc]

/-- **Comparison of lower integrals.**  If `2 w ≤ b` and `f ≤ S` on `[-1, 1]`, then
`∫⁻ f d𝒩(0, w) ≤ S + 2 √b ∫⁻ f d𝒩(0, b)`. -/
theorem lintegral_gaussianReal_le_of_two_mul_le {w b : ℝ≥0} (hwb : 2 * w ≤ b) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) {S : ℝ≥0∞} (hS : ∀ x, |x| ≤ 1 → f x ≤ S) :
    ∫⁻ x, f x ∂gaussianReal 0 w ≤
      S + ENNReal.ofReal (2 * √b) * ∫⁻ x, f x ∂gaussianReal 0 b := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [gaussianReal_zero_var, lintegral_dirac]
    exact (hS 0 (by simp)).trans le_self_add
  have hw : 0 < w := pos_iff_ne_zero.2 hw0
  have hb0 : b ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2 * w) hwb).ne'
  rw [gaussianReal_of_var_ne_zero _ hw0, gaussianReal_of_var_ne_zero _ hb0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  calc ∫⁻ x, (gaussianPDF 0 w * f) x
      ≤ ∫⁻ x, (S * gaussianPDF 0 w x +
          ENNReal.ofReal (2 * √b) * (gaussianPDF 0 b * f) x) := by
        refine lintegral_mono fun x => ?_
        simp only [Pi.mul_apply]
        rcases le_or_gt |x| 1 with hx | hx
        · calc gaussianPDF 0 w x * f x ≤ S * gaussianPDF 0 w x := by
                rw [mul_comm]; gcongr; exact hS x hx
            _ ≤ _ := le_self_add
        · calc gaussianPDF 0 w x * f x ≤ ENNReal.ofReal (2 * √b) * gaussianPDF 0 b x * f x := by
                gcongr
                rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal
                  (gaussianPDFReal_le_two_mul_sqrt_mul hw hwb hx.le)
            _ ≤ _ := by rw [mul_assoc]; exact le_add_self
    _ = S + ENNReal.ofReal (2 * √b) * ∫⁻ x, (gaussianPDF 0 b * f) x := by
        rw [lintegral_add_left ((measurable_gaussianPDF _ _).const_mul S), lintegral_const_mul _
          (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hw0, mul_one,
          lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hf)]

/-- **Moments uniform in the variance.**  If `f ≥ 0` is continuous and integrable against
`𝒩(0, 2B)`, then `f` is integrable against every `𝒩(0, w)` with `w ≤ B`, and these integrals are
bounded uniformly in `w`. -/
theorem exists_integral_gaussianReal_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (B : ℝ≥0) (hi : Integrable f (gaussianReal 0 (2 * B))) :
    ∃ M : ℝ, ∀ w : ℝ≥0, w ≤ B →
      Integrable f (gaussianReal 0 w) ∧ ∫ x, f x ∂gaussianReal 0 w ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  set M : ℝ := C + 2 * √(2 * B : ℝ≥0) * ∫ x, f x ∂gaussianReal 0 (2 * B) with hM
  have hS : ∀ x, |x| ≤ 1 → ENNReal.ofReal (f x) ≤ ENNReal.ofReal C := fun x hx =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hC x (abs_le.1 hx)))
  have hmeas : Measurable fun x => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  have hb : ∫⁻ x, ENNReal.ofReal (f x) ∂gaussianReal 0 (2 * B) =
      ENNReal.ofReal (∫ x, f x ∂gaussianReal 0 (2 * B)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)).symm
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by norm_num, by norm_num⟩)
  have hI0 : 0 ≤ ∫ x, f x ∂gaussianReal 0 (2 * B) := integral_nonneg hf0
  have hle : ∀ w : ℝ≥0, w ≤ B →
      ∫⁻ x, ENNReal.ofReal (f x) ∂gaussianReal 0 w ≤ ENNReal.ofReal M := fun w hw => by
    refine (lintegral_gaussianReal_le_of_two_mul_le (b := 2 * B) (by gcongr) hmeas hS).trans_eq ?_
    rw [hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hC0 (by positivity)]
  have hint : ∀ w : ℝ≥0, w ≤ B → Integrable f (gaussianReal 0 w) := fun w hw => by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact (hle w hw).trans_lt ENNReal.ofReal_lt_top
  refine ⟨M, fun w hw => ⟨hint w hw, ?_⟩⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
    (hint w hw) (ae_of_all _ hf0)]
  exact hle w hw

/-- A centered real Gaussian of variance `w` has a sub-Gaussian moment generating function with
parameter `w`. -/
theorem hasSubgaussianMGF_id_gaussianReal (w : ℝ≥0) :
    HasSubgaussianMGF id w (gaussianReal 0 w) where
  integrable_exp_mul _ := integrable_exp_mul_gaussianReal _
  mgf_le t := by rw [mgf_id_gaussianReal]; simp

/-- **Moments of an exponentially bounded function.**  If `|g x| ≤ C exp (c |x|)`, then
`|g|^m` is integrable against `𝒩(0, w)` with integral at most `C^m · 2 exp (w (m c)² / 2)`. -/
theorem integrable_and_integral_pow_le_of_abs_le_exp {g : ℝ → ℝ} (hg : Continuous g) {C c : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C * exp (c * |x|)) (m : ℕ) (w : ℝ≥0) :
    Integrable (fun x => |g x| ^ m) (gaussianReal 0 w) ∧
      ∫ x, |g x| ^ m ∂gaussianReal 0 w ≤ C ^ m * (2 * exp (w * (m * c) ^ 2 / 2)) := by
  obtain ⟨hi, hle⟩ := (hasSubgaussianMGF_id_gaussianReal w).integral_exp_abs_mul_le (m * c)
  have hpt : ∀ x, |g x| ^ m ≤ C ^ m * exp (m * c * |x|) := fun x => by
    calc |g x| ^ m ≤ (C * exp (c * |x|)) ^ m := pow_le_pow_left₀ (abs_nonneg _) (hb x) m
      _ = C ^ m * exp (m * c * |x|) := by rw [mul_pow, ← exp_nat_mul]; ring_nf
  have hi' : Integrable (fun x => C ^ m * exp (m * c * |x|)) (gaussianReal 0 w) :=
    hi.const_mul _
  refine ⟨hi'.mono' ((continuous_abs.comp hg).pow m).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x), ?_⟩
  calc ∫ x, |g x| ^ m ∂gaussianReal 0 w ≤ ∫ x, C ^ m * exp (m * c * |x|) ∂gaussianReal 0 w :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi' (ae_of_all _ hpt)
    _ ≤ C ^ m * (2 * exp (w * (m * c) ^ 2 / 2)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using hle) (by positivity)

open scoped ContDiff in
/-- **Gaussian moments of cut-offs, uniformly in the cut-off.**  Let `U` be smooth with every
absolute moment of every derivative finite against every centered Gaussian (Talagrand's condition
(1.196)), and let `χ` be smooth with `|χ^{(i)}| ≤ A i`.  For `J`, `p ≠ 0`, `B` and `K` there is `M`
such that for all `|c| ≤ 1`, `|c₀| ≤ K`, `j ≤ J` and variances `w ≤ B`, the function
`|(χ (c ·) U - c₀)^{(j)}|^p` is integrable against `𝒩(0, w)`, with integral at most `M`. -/
theorem exists_integral_abs_iterate_deriv_cutoff_pow_le {U χ : ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hχ : ContDiff ℝ ∞ χ) {A : ℕ → ℝ} (hA : ∀ i x, |iteratedDeriv i χ x| ≤ A i)
    (hmom : ∀ j p : ℕ, ∀ w : ℝ≥0, Integrable (fun x => |deriv^[j] U x| ^ p) (gaussianReal 0 w))
    (J : ℕ) {p : ℕ} (hp : p ≠ 0) (B : ℝ≥0) (K : ℝ) :
    ∃ M : ℝ, ∀ c c₀ : ℝ, |c| ≤ 1 → |c₀| ≤ K → ∀ j ≤ J, ∀ w : ℝ≥0, w ≤ B →
      Integrable (fun x => |deriv^[j] (fun y => χ (c * y) * U y - c₀) x| ^ p)
        (gaussianReal 0 w) ∧
      ∫ x, |deriv^[j] (fun y => χ (c * y) * U y - c₀) x| ^ p ∂gaussianReal 0 w ≤ M := by
  have hA0 : ∀ i, 0 ≤ A i := fun i => (abs_nonneg _).trans (hA i 0)
  have hcU : ∀ n, Continuous (deriv^[n] U) := fun n => by
    rw [← iteratedDeriv_eq_iterate]
    exact hU.continuous_iteratedDeriv n (by simp)
  -- the dominating functions `G j = ∑_{i ≤ j} (j choose i) A i |U^{(j - i)}| + |K|`
  set G : ℕ → ℝ → ℝ := fun j x =>
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * |deriv^[j - i] U x| + |K| with hG
  have hG0 : ∀ j x, 0 ≤ G j x := fun j x => by
    simp only [hG]
    exact add_nonneg (Finset.sum_nonneg fun i _ => by have := hA0 i; positivity) (abs_nonneg _)
  have hGc : ∀ j, Continuous (G j) := fun j => by
    simp only [hG]
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hcU _).abs).add
      continuous_const
  have hpt : ∀ c c₀ : ℝ, |c| ≤ 1 → |c₀| ≤ K → ∀ j x,
      |deriv^[j] (fun y => χ (c * y) * U y - c₀) x| ≤ G j x := fun c c₀ hc hc₀ j x => by
    refine (abs_iterate_deriv_sub_const_le_add _ c₀ j x).trans (add_le_add ?_
      (hc₀.trans (le_abs_self K)))
    have h := abs_iteratedDeriv_comp_mul_mul_le hχ hU hA hc j x
    simp only [iteratedDeriv_eq_iterate] at h
    exact h
  have hGp : ∀ j, Integrable (fun x => G j x ^ p) (gaussianReal 0 (2 * B)) := fun j => by
    have hL : ∀ n, MemLp (deriv^[n] U) p (gaussianReal 0 (2 * B)) := fun n =>
      (integrable_norm_rpow_iff (hcU n).aestronglyMeasurable (by simpa using hp) (by simp)).1
        (by simpa [Real.norm_eq_abs] using hmom n p (2 * B))
    have hGL : MemLp (G j) p (gaussianReal 0 (2 * B)) := by
      have h1 : MemLp (fun x => ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * A i * |deriv^[j - i] U x|) p (gaussianReal 0 (2 * B)) :=
        memLp_finsetSum _ fun i _ => by
          simpa [Real.norm_eq_abs] using (hL (j - i)).norm.const_mul ((j.choose i : ℝ) * A i)
      exact h1.add (memLp_const |K|)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hG0 j _)] using hGL.integrable_norm_pow hp
  choose M hM using fun j => exists_integral_gaussianReal_le (f := fun x => G j x ^ p)
    ((hGc j).pow p) (fun x => pow_nonneg (hG0 j x) p) B (hGp j)
  refine ⟨∑ j ∈ Finset.range (J + 1), |M j|, fun c c₀ hc hc₀ j hj w hw => ?_⟩
  obtain ⟨hi, hle⟩ := hM j w hw
  have hcont : Continuous (deriv^[j] (fun y => χ (c * y) * U y - c₀)) := by
    rw [← iteratedDeriv_eq_iterate]
    exact ((hχ.comp (contDiff_const.mul contDiff_id)).mul hU |>.sub contDiff_const)
      |>.continuous_iteratedDeriv j (by simp)
  have hdom : ∀ x, |deriv^[j] (fun y => χ (c * y) * U y - c₀) x| ^ p ≤ G j x ^ p := fun x =>
    pow_le_pow_left₀ (abs_nonneg _) (hpt c c₀ hc hc₀ j x) p
  refine ⟨hi.mono' (hcont.abs.pow p).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom x), ?_⟩
  calc _ ≤ ∫ x, G j x ^ p ∂gaussianReal 0 w :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi (ae_of_all _ hdom)
    _ ≤ M j := hle
    _ ≤ |M j| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

end ProbabilityTheory
