/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.QuadraticTilt
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcaveConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussianSymmetrization

/-!
# Gaussian concentration from a convex set of large measure

A function which is Lipschitz only on a convex set carrying most of the standard Gaussian mass
concentrates: Maurey's inequality applies to the Gaussian measure conditioned on the set, and the
complement is controlled by the Cauchy--Schwarz inequality.

## Main statements

* `ProbabilityTheory.exists_integral_stdGaussian_sub_pow_le_of_lipschitzOn`.
* `ProbabilityTheory.integrable_and_integral_sub_integral_pow_le_of_lipschitzOn_comp`: the same
  for a function of a random variable which is a Gaussian vector pushed forward by a map `T`,
  centred at its mean.
-/

@[expose] public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- **Concentration from a convex set of large Gaussian mass.** Let `C` be a convex measurable set
of positive standard Gaussian measure `γ` with `γ Cᶜ ≤ α²`, and let `f` be `A`-Lipschitz on `C`
with `|f| ≤ B` there. Suppose that `∫ (f - m) ^ (4 k) dγ ≤ β²` whenever `|m| ≤ B`. Then some `m`
with `|m| ≤ B` (the mean of `f` conditioned on `C`) satisfies
`∫ (f - m) ^ (2 k) dγ ≤ 4 (16 k A²) ^ k + α β`. -/
theorem exists_integral_stdGaussian_sub_pow_le_of_lipschitzOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {C : Set E} (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hCpos : 0 < (stdGaussian E).real C) {f : E → ℝ} (hf : Measurable f) {A B : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ A * ‖x - y‖) (hB : ∀ x ∈ C, |f x| ≤ B)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (htail : (stdGaussian E).real Cᶜ ≤ α ^ 2) {k : ℕ}
    (h4 : ∀ m : ℝ, |m| ≤ B → Integrable (fun x => (f x - m) ^ (4 * k)) (stdGaussian E) ∧
      ∫ x, (f x - m) ^ (4 * k) ∂(stdGaussian E) ≤ β ^ 2) :
    ∃ m : ℝ, |m| ≤ B ∧ Integrable (fun x => (f x - m) ^ (2 * k)) (stdGaussian E) ∧
      ∫ x, (f x - m) ^ (2 * k) ∂(stdGaussian E) ≤ 4 * (16 * k * A ^ 2) ^ k + α * β := by
  set γ := stdGaussian E with hγ
  have hCvol : volume C ≠ 0 := fun h0 => by
    have hac : γ ≪ volume := by
      rw [hγ, stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    rw [measureReal_def, hac h0] at hCpos
    simp at hCpos
  set γ' := (volume.restrict C).tilted (fun x : E => -(‖x‖ ^ 2 / 2)) with hγ'
  have hint : IntegrableOn (fun x : E => Real.exp (-(‖x‖ ^ 2 / 2))) C volume := by
    have h := integrable_exp_neg_mul_sq_norm_add_inner (E := E)
      (by norm_num : (0 : ℝ) < 1 / 2) 0
    refine (h.congr (ae_of_all _ fun x => ?_)).integrableOn
    simp only [inner_zero_left, add_zero]
    congr 1; ring
  have hmid : ∀ x ∈ C, ∀ y ∈ C, (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤
      (‖x‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2) / 2 - ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 / 2 := fun x _ y _ => by
    have := parallelogram_law_with_norm ℝ x y
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    nlinarith
  have hMau := integral_sub_integral_pow_le_of_lipschitz (μ₀ := volume) (C := C)
    (H := fun x => ‖x‖ ^ 2 / 2) (κ := 1 / 2) hC hCm hCvol
    ((measurable_norm.pow_const 2).div_const 2) hint hmid (by norm_num) hA hlip k
  rw [← hγ'] at hMau
  have hprob' : IsProbabilityMeasure γ' :=
    isProbabilityMeasure_tilted_restrict (H := fun x => ‖x‖ ^ 2 / 2) hCvol hint
  set m : ℝ := ∫ x, f x ∂γ' with hm
  have hmb : |m| ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := γ') (f := f) (C := B)
      ((ae_mem_of_tilted_restrict (μ₀ := volume) (H := fun x => ‖x‖ ^ 2 / 2) hCm).mono
        fun x hx => by simpa only [Real.norm_eq_abs] using hB x hx)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  obtain ⟨hi4, hI4⟩ := h4 m hmb
  have heven : Even (2 * k) := even_two_mul k
  have hpow : ∀ x, ((f x - m) ^ (2 * k)) ^ 2 = (f x - m) ^ (4 * k) := fun x => by
    rw [← pow_mul]
    congr 1
    ring
  have h2L : MemLp (fun x => (f x - m) ^ (2 * k)) 2 γ := by
    refine (memLp_two_iff_integrable_sq ((hf.sub_const m).pow_const _).aestronglyMeasurable).2
      ?_
    simpa only [hpow] using hi4
  have hi2 : Integrable (fun x => (f x - m) ^ (2 * k)) γ := h2L.integrable one_le_two
  refine ⟨m, hmb, hi2, ?_⟩
  have hgood : ∫ x in C, (f x - m) ^ (2 * k) ∂γ ≤ 4 * (16 * k * A ^ 2) ^ k := by
    have h := integral_tilted_restrict_neg_half_sq_norm hCm (fun x : E => (f x - m) ^ (2 * k))
    rw [← hγ', ← hγ] at h
    have h1 : ∫ x in C, (f x - m) ^ (2 * k) ∂γ =
        γ.real C * ∫ x, (f x - m) ^ (2 * k) ∂γ' := by
      rw [h, mul_div_cancel₀ _ hCpos.ne']
    rw [h1]
    refine (mul_le_of_le_one_left (integral_nonneg fun _ => heven.pow_nonneg _)
      measureReal_le_one).trans (hMau.2.trans_eq ?_)
    congr 2
    ring
  have hfar : ∫ x in Cᶜ, (f x - m) ^ (2 * k) ∂γ ≤ α * β :=
    (Real.le_norm_self _).trans (norm_setIntegral_le_mul_of_integral_sq_le hCm.compl
      (measure_ne_top _ _) h2L hα hβ htail
      (by simpa only [Real.norm_eq_abs, sq_abs, hpow] using hI4))
  rw [← integral_add_compl hCm hi2]
  exact add_le_add hgood hfar

/-- **Concentration of a function of a Gaussian image, centred at its mean.** Let `T` push the
standard Gaussian `γ` of `E` forward to the probability measure `μ`, and let `C ⊆ E` be convex
measurable with `0 < γ C` and `γ Cᶜ ≤ 3 e ^ (-2 n)`. If `f ∘ T` is `A`-Lipschitz on `C` with
`A ^ 2 ≤ K / n` and `|f ∘ T| ≤ B` there, and `∫ (f - m) ^ (4 k) dμ ≤ (Q ^ (2 k)) ^ 2` whenever
`|m| ≤ B`, then `∫ (f - ∫ f) ^ (2 k) dμ ≤ (4 (64 K + 2 Q ^ 2) k / n) ^ k`. -/
theorem integrable_and_integral_sub_integral_pow_le_of_lipschitzOn_comp {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : E → X}
    (hmp : MeasurePreserving T (stdGaussian E) μ) {f : X → ℝ} (hf : Measurable f) {C : Set E}
    (hC : Convex ℝ C) (hCm : MeasurableSet C) (hCpos : 0 < (stdGaussian E).real C)
    {n K Q A B : ℝ} {k : ℕ} (hk : k ≠ 0) (hn : 0 < n) (hA : 0 ≤ A)
    (hA2 : A ^ 2 ≤ K / n) (hbad : (stdGaussian E).real Cᶜ ≤ 3 * Real.exp (-(2 * n)))
    (hlip : ∀ x ∈ C, ∀ y ∈ C, |f (T x) - f (T y)| ≤ A * ‖x - y‖) (hB : ∀ x ∈ C, |f (T x)| ≤ B)
    (h4 : ∀ m : ℝ, |m| ≤ B → Integrable (fun d => (f d - m) ^ (4 * k)) μ ∧
      ∫ d, (f d - m) ^ (4 * k) ∂μ ≤ (Q ^ (2 * k)) ^ 2) :
    Integrable (fun d => (f d - ∫ e, f e ∂μ) ^ (2 * k)) μ ∧
      ∫ d, (f d - ∫ e, f e ∂μ) ^ (2 * k) ∂μ ≤ (4 * (64 * K + 2 * Q ^ 2) * k / n) ^ k := by
  have htrans : ∀ F : X → ℝ, Measurable F → ∫ ω, F (T ω) ∂(stdGaussian E) = ∫ d, F d ∂μ :=
    fun F hF => by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable]
  have hmeas : ∀ (m : ℝ) (j : ℕ), Measurable fun d => (f d - m) ^ j := fun m j =>
    (hf.sub_const m).pow_const _
  have h4mom : ∀ m : ℝ, |m| ≤ B →
      Integrable (fun ω => (f (T ω) - m) ^ (4 * k)) (stdGaussian E) ∧
        ∫ ω, (f (T ω) - m) ^ (4 * k) ∂(stdGaussian E) ≤ (Q ^ (2 * k)) ^ 2 := fun m hmb => by
    obtain ⟨hi4, hI4⟩ := h4 m hmb
    refine ⟨(hmp.integrable_comp (hmeas m _).aestronglyMeasurable).2 hi4, ?_⟩
    rwa [htrans _ (hmeas m _)]
  have hbad2 : (stdGaussian E).real Cᶜ ≤ (2 * Real.exp (-n)) ^ 2 := by
    refine hbad.trans ?_
    have e : Real.exp (-(2 * n)) = Real.exp (-n) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, e]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  obtain ⟨m, -, hiγ, hγle⟩ := exists_integral_stdGaussian_sub_pow_le_of_lipschitzOn hC hCm
    hCpos (hf.comp hmp.measurable) hA hlip hB (by positivity) ((even_two_mul k).pow_nonneg Q)
    hbad2 h4mom
  have hi2 : Integrable (fun d => (f d - m) ^ (2 * k)) μ :=
    (hmp.integrable_comp (hmeas m _).aestronglyMeasurable).1 hiγ
  have hmed : ∫ d, (f d - m) ^ (2 * k) ∂μ ≤ ((64 * K + 2 * Q ^ 2) * k / n) ^ k := by
    rw [← htrans _ (hmeas m _)]
    refine hγle.trans ?_
    set x : ℝ := 16 * k * A ^ 2 with hx
    set y : ℝ := Q ^ 2 * k / n with hy
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 ≤ y := by positivity
    have h1 : 2 * Real.exp (-n) * Q ^ (2 * k) ≤ 2 * y ^ k := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine (mul_le_mul_of_nonneg_right (Real.exp_neg_le_natCast_div_pow hn k)
        ((even_two_mul k).pow_nonneg Q)).trans_eq ?_
      rw [pow_mul, ← mul_pow, hy]
      congr 1
      ring
    have h4 : 4 * x ^ k ≤ (4 * x) ^ k := by
      rw [mul_pow (4 : ℝ) x]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 4) hk)
        (pow_nonneg hx0 _)
    have h2 : 2 * y ^ k ≤ (2 * y) ^ k := by
      rw [mul_pow (2 : ℝ) y]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two hk) (pow_nonneg hy0 _)
    refine (add_le_add h4 (h1.trans h2)).trans ?_
    refine (pow_add_pow_le (by positivity) (by positivity) hk).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)
    have hxA : x ≤ 16 * k * (K / n) := by
      rw [hx]
      gcongr
    calc 4 * x + 2 * y ≤ 4 * (16 * k * (K / n)) + 2 * (Q ^ 2 * k / n) := by gcongr
      _ = (64 * K + 2 * Q ^ 2) * k / n := by ring
  have hsym := integral_sub_integral_pow_two_mul_le (μ := μ) (f := f) (m := m) (k := k)
    hf.aestronglyMeasurable hi2
  refine ⟨hsym.1, hsym.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hmed (by positivity)).trans_eq ?_
  rw [pow_mul, ← mul_pow]
  congr 1
  ring

end ProbabilityTheory
