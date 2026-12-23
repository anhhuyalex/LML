/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSumGaussianComparison

/-!
# Gaussian means as functions of the shift and of the variance

For a function `f` with bounded derivatives and a standard Gaussian variable `g`, the function
`(u, s) ↦ 𝔼 f (u + √s g)` on `ℝ × [0, ∞)` has a first-order Taylor expansion with a remainder of
order two, also at the boundary `s = 0`. The coefficient of `s` is `𝔼 f'' (u + √s g) / 2`, by the
heat equation; the proof does not differentiate in `s`, it adds an independent Gaussian variable.

Consequently, if `U` and `S ≥ 0` are random variables, then `𝔼 f (U + √S g)` is
`𝔼 f (𝔼 U + √(𝔼 S) g)` up to a constant times `Var U + Var S`.

## Main results

* `ProbabilityTheory.abs_integral_comp_sqrt_sub_le`: Lipschitz dependence on the variance.
* `ProbabilityTheory.abs_integral_comp_sqrt_sub_sub_le`: the expansion in the variance.
* `ProbabilityTheory.abs_integral_gaussianReal_comp_add_sub_sub_le`: the expansion in the shift.
* `ProbabilityTheory.abs_integral_comp_add_sqrt_sub_sub_le`: the expansion in both variables.
* `ProbabilityTheory.abs_integral_integral_comp_add_sqrt_sub_le`: random shift and variance.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- Iterated derivatives of iterated derivatives. -/
private theorem iteratedDeriv_iteratedDeriv_add (f : ℝ → ℝ) (i j : ℕ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

/-- An iterated derivative of a smooth function is smooth. -/
private theorem contDiff_iteratedDeriv {f : ℝ → ℝ} {n k : ℕ} (hf : ContDiff ℝ (n + k : ℕ) f) :
    ContDiff ℝ n (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv' n k

variable {f : ℝ → ℝ} {K : ℝ}

/-- A bounded continuous function of a continuous function is integrable. -/
private theorem integrable_comp_gaussianReal (hf : Continuous f) (hK : ∀ y, |f y| ≤ K) {h : ℝ → ℝ}
    (hh : Continuous h) : Integrable (fun g => f (h g)) (gaussianReal 0 1) :=
  .of_bound (hf.comp hh).aestronglyMeasurable K (.of_forall fun _ => hK _)

/-- Adding a small independent centred Gaussian variable. -/
private theorem abs_integral_comp_add_mul_sub_le (hf : ContDiff ℝ 2 f)
    (hK : ∀ i ≤ 2, ∀ y, |iteratedDeriv i f y| ≤ K) (x a : ℝ) :
    |∫ g, f (x + a * g) ∂gaussianReal 0 1 - f x| ≤ K / 2 * a ^ 2 := by
  have hd : ∀ i < 2, ∀ z, HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f z) z :=
    fun i hi z => by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv i (by exact_mod_cast hi)) z).hasDerivAt
  obtain ⟨i1, j1⟩ := integral_quartic_gaussianReal (f x) (a * iteratedDeriv 1 f x) 0 0 0
  obtain ⟨i2, j2⟩ := integral_quartic_gaussianReal 0 0 (K / 2 * a ^ 2) 0 0
  have i3 := integrable_comp_gaussianReal hf.continuous (hK 0 (by norm_num))
    (h := fun g => x + a * g) (by fun_prop)
  have e1 : f x = f x + 0 + 3 * 0 := by ring
  rw [e1, ← j1, ← integral_sub i3 i1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i2 (.of_forall fun g => ?_)).trans_eq (j2.trans (by ring))
  have h := norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (f := f) (L := K)
    (f' := iteratedDeriv 1 f) (x₀ := x) (x := x + a * g)
    (fun t _ => by simpa using (hd 0 (by norm_num) t).hasDerivWithinAt) fun t _ => by
      simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
        (fun z _ => (hd 1 (by norm_num) z).hasDerivWithinAt) (fun z _ => hK 2 (by norm_num) z)
        convex_univ (mem_univ x) (mem_univ t)
  simp only [add_sub_cancel_left, smul_eq_mul, sq_abs] at h
  convert h using 1 <;> ring_nf

/-- Adding a small independent centred Gaussian variable, up to order four. -/
private theorem abs_integral_comp_add_mul_sub_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) (x a : ℝ) :
    |∫ g, f (x + a * g) ∂gaussianReal 0 1 - f x - a ^ 2 / 2 * iteratedDeriv 2 f x| ≤
      K / 8 * (a ^ 2) ^ 2 := by
  obtain ⟨i1, j1⟩ := integral_quartic_gaussianReal (f x) (a * iteratedDeriv 1 f x)
    (a ^ 2 / 2 * iteratedDeriv 2 f x) (a ^ 3 / 6 * iteratedDeriv 3 f x) 0
  obtain ⟨i2, j2⟩ := integral_quartic_gaussianReal 0 0 0 0 (K / 24 * a ^ 4)
  have i3 := integrable_comp_gaussianReal hf.continuous (hK 0 (by norm_num))
    (h := fun g => x + a * g) (by fun_prop)
  have e1 : ∫ g, f (x + a * g) ∂gaussianReal 0 1 - f x - a ^ 2 / 2 * iteratedDeriv 2 f x =
      ∫ g, f (x + a * g) ∂gaussianReal 0 1 -
        (f x + a ^ 2 / 2 * iteratedDeriv 2 f x + 3 * 0) := by ring
  rw [e1, ← j1, ← integral_sub i3 i1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i2 (.of_forall fun g => ?_)).trans_eq (j2.trans (by ring))
  have h := abs_sub_taylor_three_le hf (hK 4 le_rfl) x (a * g)
  rw [Real.norm_eq_abs]
  convert h using 1 <;> ring_nf

/-- Adding an independent centred Gaussian variable adds the variances. -/
private theorem integral_comp_sqrt_eq (hf : Continuous f) (hK : ∀ y, |f y| ≤ K) (u : ℝ) {s₀ s : ℝ}
    (h0 : 0 ≤ s₀) (hs : s₀ ≤ s) :
    Integrable (fun y => ∫ g, f (u + √s₀ * y + √(s - s₀) * g) ∂gaussianReal 0 1)
        (gaussianReal 0 1) ∧
      ∫ y, ∫ g, f (u + √s₀ * y + √(s - s₀) * g) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
        ∫ g, f (u + √s * g) ∂gaussianReal 0 1 := by
  obtain ⟨h1, h2⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal hf.measurable (x := u)
    (a := √s₀) (b := √(s - s₀)) (c := √s) (by
      rw [Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.2 hs), Real.sq_sqrt (h0.trans hs)]
      ring) (integrable_comp_gaussianReal hf hK (by fun_prop))
  exact ⟨h1.integral_prod_left, h2⟩

/-- **Lipschitz dependence on the variance.** -/
theorem abs_integral_comp_sqrt_sub_le (hf : ContDiff ℝ 2 f)
    (hK : ∀ i ≤ 2, ∀ y, |iteratedDeriv i f y| ≤ K) (u : ℝ) {s₀ s : ℝ} (h0 : 0 ≤ s₀) (hs : 0 ≤ s) :
    |∫ g, f (u + √s * g) ∂gaussianReal 0 1 - ∫ g, f (u + √s₀ * g) ∂gaussianReal 0 1| ≤
      K / 2 * |s - s₀| := by
  wlog h : s₀ ≤ s generalizing s₀ s
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this hs h0 (le_of_not_ge h)
  have hKf := hK 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hKf
  obtain ⟨h1, h2⟩ := integral_comp_sqrt_eq hf.continuous hKf u h0 h
  have i3 := integrable_comp_gaussianReal hf.continuous hKf (h := fun g => u + √s₀ * g)
    (by fun_prop)
  rw [← h2, ← integral_sub h1 i3, ← Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun y => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  have h3 := abs_integral_comp_add_mul_sub_le hf hK (u + √s₀ * y) (√(s - s₀))
  rwa [Real.sq_sqrt (sub_nonneg.2 h)] at h3

/-- **Expansion in the variance**, at `s₀ ≥ 0` (one-sided if `s₀ = 0`). -/
theorem abs_integral_comp_sqrt_sub_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) (u : ℝ) {s₀ s : ℝ} (h0 : 0 ≤ s₀) (hs : 0 ≤ s) :
    |∫ g, f (u + √s * g) ∂gaussianReal 0 1 - ∫ g, f (u + √s₀ * g) ∂gaussianReal 0 1 -
        (s - s₀) / 2 * ∫ g, iteratedDeriv 2 f (u + √s₀ * g) ∂gaussianReal 0 1| ≤
      K / 2 * (s - s₀) ^ 2 := by
  have hKf := hK 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hKf
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKf 0)
  have hf2 : ContDiff ℝ 2 (iteratedDeriv 2 f) := contDiff_iteratedDeriv (by exact_mod_cast hf)
  have hK2 : ∀ i ≤ 2, ∀ y, |iteratedDeriv i (iteratedDeriv 2 f) y| ≤ K := fun i hi y => by
    rw [iteratedDeriv_iteratedDeriv_add]
    exact hK _ (by lia) y
  -- the expansion at the smaller variance
  have key {s₀ s : ℝ} (h0 : 0 ≤ s₀) (h : s₀ ≤ s) :
      |∫ g, f (u + √s * g) ∂gaussianReal 0 1 - ∫ g, f (u + √s₀ * g) ∂gaussianReal 0 1 -
        (s - s₀) / 2 * ∫ g, iteratedDeriv 2 f (u + √s₀ * g) ∂gaussianReal 0 1| ≤
      K / 8 * (s - s₀) ^ 2 := by
    obtain ⟨h1, h2⟩ := integral_comp_sqrt_eq hf.continuous hKf u h0 h
    have i3 := integrable_comp_gaussianReal hf.continuous hKf (h := fun g => u + √s₀ * g)
      (by fun_prop)
    have i4 := integrable_comp_gaussianReal hf2.continuous (hK 2 (by norm_num))
      (h := fun g => u + √s₀ * g) (by fun_prop)
    have e1 := integral_sub (h1.sub i3) (i4.const_mul ((s - s₀) / 2))
    rw [integral_sub' h1 i3, integral_const_mul] at e1
    rw [← h2, ← e1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun y => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    have h3 := abs_integral_comp_add_mul_sub_sub_le hf hK (u + √s₀ * y) (√(s - s₀))
    rwa [Real.sq_sqrt (sub_nonneg.2 h)] at h3
  have hsq := sq_nonneg (s - s₀)
  rcases le_total s₀ s with h | h
  · exact (key h0 h).trans (by gcongr; norm_num)
  · have h1 := abs_le.1 (key hs h)
    have h2 := abs_integral_comp_sqrt_sub_le hf2 hK2 u h0 hs
    set I := ∫ g, iteratedDeriv 2 f (u + √s * g) ∂gaussianReal 0 1
    set I₀ := ∫ g, iteratedDeriv 2 f (u + √s₀ * g) ∂gaussianReal 0 1
    have h3 : |(s - s₀) / 2 * (I - I₀)| ≤ K / 4 * (s - s₀) ^ 2 := by
      rw [abs_mul, abs_div, abs_two, ← sq_abs (s - s₀)]
      calc _ ≤ |s - s₀| / 2 * (K / 2 * |s - s₀|) := by gcongr
        _ = _ := by ring
    have h4 := abs_le.1 h3
    have h5 := mul_nonneg hK0 hsq
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Expansion in the shift.** -/
theorem abs_integral_gaussianReal_comp_add_sub_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) (y s u : ℝ) :
    |∫ g, f (y + u + s * g) ∂gaussianReal 0 1 - ∫ g, f (y + s * g) ∂gaussianReal 0 1 -
      u * ∫ g, iteratedDeriv 1 f (y + s * g) ∂gaussianReal 0 1| ≤ K / 2 * u ^ 2 := by
  have hfi : ∀ i ≤ 4, ∀ z, Integrable (fun g => iteratedDeriv i f (z + s * g))
      (gaussianReal 0 1) := fun i hi z =>
    .of_bound ((hf.continuous_iteratedDeriv i (by exact_mod_cast hi)).comp
      (by fun_prop)).aestronglyMeasurable K (.of_forall fun g => hK i hi _)
  have hfi0 := hfi 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hfi0
  have e1 := integral_sub ((hfi0 (y + u)).sub (hfi0 y)) ((hfi 1 (by norm_num) y).const_mul u)
  simp only [Pi.sub_apply] at e1
  rw [integral_sub (hfi0 _) (hfi0 _), integral_const_mul] at e1
  rw [← e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun g => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  have hd : ∀ i < 4, ∀ z, HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f z) z :=
    fun i hi z => by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv i (by exact_mod_cast hi)) z).hasDerivAt
  have h := norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (f := f) (L := K)
    (f' := iteratedDeriv 1 f) (x₀ := y + s * g) (x := y + s * g + u)
    (fun t _ => by simpa using (hd 0 (by norm_num) t).hasDerivWithinAt) fun t _ => by
      simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
        (fun z _ => (hd 1 (by norm_num) z).hasDerivWithinAt) (fun z _ => hK 2 (by norm_num) z)
        convex_univ (mem_univ (y + s * g)) (mem_univ t)
  simpa [add_right_comm] using h

/-- **First-order expansion in the shift and in the variance**, with an error of order two. -/
theorem abs_integral_comp_add_sqrt_sub_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) (u₀ u : ℝ) {s₀ s : ℝ} (h0 : 0 ≤ s₀)
    (hs : 0 ≤ s) :
    |∫ g, f (u + √s * g) ∂gaussianReal 0 1 - ∫ g, f (u₀ + √s₀ * g) ∂gaussianReal 0 1 -
        (u - u₀) * ∫ g, iteratedDeriv 1 f (u₀ + √s₀ * g) ∂gaussianReal 0 1 -
        (s - s₀) / 2 * ∫ g, iteratedDeriv 2 f (u₀ + √s₀ * g) ∂gaussianReal 0 1| ≤
      K * ((u - u₀) ^ 2 + (s - s₀) ^ 2) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by norm_num) 0)
  have h1 := abs_le.1 (abs_integral_comp_sqrt_sub_sub_le hf hK u₀ h0 hs)
  have h2 := abs_integral_comp_sqrt_sub_le (f := iteratedDeriv 1 f)
    (contDiff_iteratedDeriv (hf.of_le (by norm_num))) (fun i hi y => by
      rw [iteratedDeriv_iteratedDeriv_add]
      exact hK _ (by lia) y) u₀ h0 hs
  have h3 := abs_integral_gaussianReal_comp_add_sub_sub_le hf hK u₀ (√s) (u - u₀)
  rw [add_sub_cancel] at h3
  set I := ∫ g, iteratedDeriv 1 f (u₀ + √s * g) ∂gaussianReal 0 1
  set I₀ := ∫ g, iteratedDeriv 1 f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  have h4 : |(u - u₀) * (I - I₀)| ≤ K / 2 * ((u - u₀) ^ 2 + (s - s₀) ^ 2) := by
    rw [abs_mul, ← sq_abs (u - u₀), ← sq_abs (s - s₀)]
    calc _ ≤ |u - u₀| * (K / 2 * |s - s₀|) := by gcongr
      _ = K / 2 * (|u - u₀| * |s - s₀|) := by ring
      _ ≤ _ := by
        gcongr
        linarith [sq_nonneg (|u - u₀| - |s - s₀|), sq_nonneg |u - u₀|, sq_nonneg |s - s₀|]
  have h5 := abs_le.1 h3
  have h6 := abs_le.1 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The Gaussian mean of a continuous function is measurable in a random shift and variance. -/
theorem aestronglyMeasurable_integral_comp_add_sqrt {f : ℝ → ℝ} (hf : Continuous f) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {U S : Ω → ℝ} (hU : AEStronglyMeasurable U P)
    (hS : AEStronglyMeasurable S P) :
    AEStronglyMeasurable (fun ω => ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1) P :=
  AEStronglyMeasurable.integral_prod_right' (f := fun p : Ω × ℝ => f (U p.1 + √(S p.1) * p.2))
    (hf.comp_aestronglyMeasurable (hU.comp_fst.add
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hS).comp_fst.mul
        measurable_snd.aestronglyMeasurable)))

/-- **Random shift and variance.** If `U` and `S ≥ 0` are square integrable, the mean of
`𝔼 f (U + √S g)` is `𝔼 f (u₀ + √s₀ g)` up to `K` times the distances of the means `𝔼 U` and `𝔼 S` to
`u₀` and `s₀` plus the mean square distances. So for `u₀ = 𝔼 U` and `s₀ = 𝔼 S` the error is `K`
times the sum of the variances. -/
theorem abs_integral_integral_comp_add_sqrt_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U S : Ω → ℝ} (hU : MemLp U 2 P) (hS : MemLp S 2 P)
    (hS0 : ∀ ω, 0 ≤ S ω) (u₀ : ℝ) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    |∫ ω, ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1 ∂P -
        ∫ g, f (u₀ + √s₀ * g) ∂gaussianReal 0 1| ≤
      K * (|∫ ω, U ω ∂P - u₀| + |∫ ω, S ω ∂P - s₀| +
        ∫ ω, (U ω - u₀) ^ 2 ∂P + ∫ ω, (S ω - s₀) ^ 2 ∂P) := by
  have hKf := hK 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hKf
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKf 0)
  have hbd {F : ℝ → ℝ} (hF : ∀ y, |F y| ≤ K) (v t : ℝ) :
      |∫ g, F (v + t * g) ∂gaussianReal 0 1| ≤ K := by
    simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun g => F (v + t * g)) (.of_forall fun g => hF _)
  have ha := hbd (hK 1 (by norm_num)) u₀ (√s₀)
  have hb := hbd (hK 2 (by norm_num)) u₀ (√s₀)
  have hexp := fun ω => abs_integral_comp_add_sqrt_sub_sub_le hf hK u₀ (U ω) hs₀ (hS0 ω)
  set a := ∫ g, iteratedDeriv 1 f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  set b := ∫ g, iteratedDeriv 2 f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  set c := ∫ g, f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  have iU := hU.integrable one_le_two
  have iS := hS.integrable one_le_two
  have iU2 := (hU.sub (memLp_const u₀)).integrable_sq
  have iS2 := (hS.sub (memLp_const s₀)).integrable_sq
  simp only [Pi.sub_apply] at iU2 iS2
  have iF : Integrable (fun ω => ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1) P := by
    exact .of_bound (aestronglyMeasurable_integral_comp_add_sqrt hf.continuous
      hU.aestronglyMeasurable hS.aestronglyMeasurable) K (.of_forall fun ω => hbd hKf _ _)
  have i1 : Integrable (fun ω => (U ω - u₀) * a) P := (iU.sub (integrable_const _)).mul_const a
  have i2 : Integrable (fun ω => (S ω - s₀) / 2 * b) P :=
    ((iS.sub (integrable_const _)).div_const 2).mul_const b
  have i3 : Integrable (fun ω => c + (U ω - u₀) * a) P := (integrable_const c).add i1
  have i4 : Integrable (fun ω => c + (U ω - u₀) * a + (S ω - s₀) / 2 * b) P := i3.add i2
  have e1 : ∫ ω, (c + (U ω - u₀) * a + (S ω - s₀) / 2 * b) ∂P =
      c + (∫ ω, U ω ∂P - u₀) * a + (∫ ω, S ω ∂P - s₀) / 2 * b := by
    rw [integral_add i3 i2, integral_add (integrable_const c) i1, integral_mul_const,
      integral_mul_const, integral_div, integral_sub iU (integrable_const _),
      integral_sub iS (integrable_const _)]
    simp
  have h1 : |∫ ω, ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1 ∂P -
      (c + (∫ ω, U ω ∂P - u₀) * a + (∫ ω, S ω ∂P - s₀) / 2 * b)| ≤
      K * (∫ ω, (U ω - u₀) ^ 2 ∂P + ∫ ω, (S ω - s₀) ^ 2 ∂P) := by
    rw [← e1, ← integral_sub iF i4, ← integral_add iU2 iS2, ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iU2.add iS2).const_mul K) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    convert hexp ω using 2
    ring
  have h2 : |(∫ ω, U ω ∂P - u₀) * a| ≤ |∫ ω, U ω ∂P - u₀| * K := by
    rw [abs_mul]
    gcongr
  have h3 : |(∫ ω, S ω ∂P - s₀) / 2 * b| ≤ |∫ ω, S ω ∂P - s₀| / 2 * K := by
    rw [abs_mul, abs_div, abs_two]
    gcongr
  have h4 := mul_nonneg hK0 (abs_nonneg (∫ ω, S ω ∂P - s₀))
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

end ProbabilityTheory
