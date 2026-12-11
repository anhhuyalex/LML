/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.DerivativeFluctuationCGF

/-!
# Fluctuations of the Gibbs mean of a tilted Gibbs family

The Bovier--Gayrard argument of Talagrand's Section 4.5 for a random Gibbs measure
`ν ω = μ₀.tilted (E ω)` and a bounded observable `X`:
`integral_sq_sub_integral_gibbs_mean_le`. If the variance of `X` under `ν ω` tilted by `t X` is at
most `V` for `t ∈ [0, lam₀]` (curvature of the free energy, from concavity) and the free energy
`w log ∫ exp (x X) dν ω` fluctuates at most `C₂` around its mean, then the Gibbs mean `w ⟨X⟩`
satisfies `E (w ⟨X⟩ - E w ⟨X⟩)² ≤ 9 w V √C₂`. It is Lemma 4.5.2 (`DerivativeFluctuationData.of_cgf`
and `integral_pow_sub_le`) with `δ = 0`: the good event is everything, because the variance bound
holds for every realization. The measurability of the Gibbs averages in the disorder is
`measurable_integral_tilted_disorder` and `measurable_cgf_tilted_disorder`.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {μ₀ : Measure α} [IsFiniteMeasure μ₀] [NeZero μ₀]

omit [NeZero μ₀] in
/-- The Gibbs average of a measurable function is a measurable function of the disorder when the
energy is jointly measurable. -/
theorem measurable_integral_tilted_disorder {E : Ω → α → ℝ} (hE : Measurable (Function.uncurry E))
    {g : α → ℝ} (hg : Measurable g) :
    Measurable fun ω => ∫ a, g a ∂(μ₀.tilted (E ω)) := by
  have h1 : ∀ k : α → ℝ, Measurable k →
      Measurable fun ω => ∫ a, Real.exp (E ω a) * k a ∂μ₀ := fun k hk =>
    (((hE.exp).mul (hk.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := μ₀)).measurable
  simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  refine (h1 g hg).div ?_
  simpa using h1 (fun _ => 1) measurable_const

omit [NeZero μ₀] in
/-- The log-partition ratio `log ∫ exp (t X) d(μ₀.tilted (E ω))` is a measurable function of the
disorder. -/
theorem measurable_cgf_tilted_disorder {E : Ω → α → ℝ} (hE : Measurable (Function.uncurry E))
    {X : α → ℝ} (hX : Measurable X) (t : ℝ) :
    Measurable fun ω => cgf X (μ₀.tilted (E ω)) t :=
  Real.measurable_log.comp (measurable_integral_tilted_disorder hE
    (Real.measurable_exp.comp (hX.const_mul t)))

/-- **Bovier-Gayrard for a tilted Gibbs family (Talagrand, proof of Lemma 6.7.7).** Let
`ν ω = μ₀.tilted (E ω)` be Gibbs probability measures with a jointly measurable energy bounded
above, `X` a bounded observable, and suppose that the variance of `X` under `ν ω` tilted by `t X`
is at most `V` for `t ∈ [0, lam₀]` (the variance bound coming from concavity). If the free energy
`φ ω x = w log ∫ exp (x X) dν ω` fluctuates at most `C₂` around its mean for `x ∈ [0, lam₀]`
(`C₂ ≤ lam₀⁴ (w V)²`), then the Gibbs mean `w ⟨X⟩` fluctuates by
`E (w ⟨X⟩ - E w ⟨X⟩)² ≤ 9 w V √C₂`: Lemma 4.5.2 for `k = 1`, `δ = 0`. -/
theorem integral_sq_sub_integral_gibbs_mean_le {E : Ω → α → ℝ}
    (hE : Measurable (Function.uncurry E)) {B : ℝ} (hEB : ∀ ω a, E ω a ≤ B) {X : α → ℝ}
    (hX : Measurable X) {C : ℝ} (hC : ∀ a, |X a| ≤ C) {w lam₀ V C₂ : ℝ} (hw : 0 ≤ w)
    (hlam : 0 < lam₀) (hV0 : 0 ≤ V)
    (hV : ∀ ω, ∀ t ∈ Icc 0 lam₀, ∫ a, (X a - ∫ b, X b ∂((μ₀.tilted (E ω)).tilted
        fun b => t * X b)) ^ 2 ∂((μ₀.tilted (E ω)).tilted fun a => t * X a) ≤ V)
    (hC₂0 : 0 ≤ C₂)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, (w * cgf X (μ₀.tilted (E ω)) x -
      ∫ ω', w * cgf X (μ₀.tilted (E ω')) x ∂P) ^ 2 ∂P ≤ C₂)
    (hC₂ : C₂ ≤ lam₀ ^ 4 * (w * V) ^ 2) :
    ∫ ω, (w * ∫ a, X a ∂(μ₀.tilted (E ω)) -
        ∫ ω', w * ∫ a, X a ∂(μ₀.tilted (E ω')) ∂P) ^ 2 ∂P ≤ 3 ^ 2 * ((w * V) * √C₂) := by
  have hEm : ∀ ω, Measurable (E ω) := fun ω => hE.comp (measurable_const.prodMk measurable_id)
  have hprob : ∀ ω, IsProbabilityMeasure (μ₀.tilted (E ω)) := fun ω =>
    isProbabilityMeasure_tilted_of_ae_le (hEm ω).aemeasurable (ae_of_all _ (hEB ω))
  have hC' : ∀ ω, ∀ᵐ a ∂(μ₀.tilted (E ω)), |X a| ≤ C := fun ω => ae_of_all _ hC
  have hint : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ₀ := fun ω =>
    integrable_exp_of_ae_le (hEm ω).aemeasurable (ae_of_all _ (hEB ω))
  have hmeas' : ∀ t, AEStronglyMeasurable (fun ω => ∫ a, X a ∂((μ₀.tilted (E ω)).tilted
      fun a => t * X a)) P := fun t => by
    have h := measurable_integral_tilted_disorder (μ₀ := μ₀)
      (E := fun ω a => E ω a + t * X a) (by
        have : Measurable fun z : Ω × α => E z.1 z.2 + t * X z.2 :=
          hE.add ((hX.comp measurable_snd).const_mul t)
        exact this) hX
    refine h.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_)
    simp only [tilted_tilted (hint ω)]
    rfl
  have := hprob
  have hmeas : ∀ t, AEStronglyMeasurable (fun ω => cgf X (μ₀.tilted (E ω)) t) P := fun t =>
    (measurable_cgf_tilted_disorder hE hX t).aestronglyMeasurable
  have hz : ∀ ω, (μ₀.tilted (E ω)).tilted (fun a => 0 * X a) = μ₀.tilted (E ω) := fun ω => by
    have : (fun a => 0 * X a) = (0 : α → ℝ) := by funext a; simp
    rw [this, tilted_zero]
  have hbd : ∀ ω t, |∫ a, X a ∂((μ₀.tilted (E ω)).tilted fun a => t * X a)| ≤ C := fun ω t => by
    have htX : ∀ᵐ a ∂(μ₀.tilted (E ω)), |t * X a| ≤ |t| * C := (hC' ω).mono fun a ha => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg t)
    simpa only [Real.norm_eq_abs] using norm_integral_tilted_le_of_ae_norm_le (Y := X) (M := C)
      (integrable_exp_of_ae_le (hX.aemeasurable.const_mul t)
        (htX.mono fun a ha => (le_abs_self _).trans ha))
      ((hC' ω).mono fun a ha => by simpa only [Real.norm_eq_abs] using ha)
  have hI : ∀ t, Integrable (fun ω => w * ∫ a, X a ∂((μ₀.tilted (E ω)).tilted
      fun a => t * X a)) P := fun t =>
    Integrable.of_bound ((hmeas' t).const_mul w) (w * C) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hbd ω t) hw)
  have hpt : ∀ ω, ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      w * ∫ a, X a ∂((μ₀.tilted (E ω)).tilted fun a => y * X a) -
        w * ∫ a, X a ∂((μ₀.tilted (E ω)).tilted fun a => x * X a) ≤ w * V * (y - x) :=
    fun ω x hx y hy hxy => by
      have := integral_tilted_mul_sub_le_of_integral_sq_le (μ := μ₀.tilted (E ω)) (X := X)
        hX.aemeasurable (hC' ω) hxy (fun t ht => hV ω t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
      nlinarith [mul_le_mul_of_nonneg_left this hw]
  have hdata := DerivativeFluctuationData.of_cgf (P := P) (ν := fun ω => μ₀.tilted (E ω))
    hX hw hlam hC' hmeas hmeas' (G := Set.univ) MeasurableSet.univ (C₁ := w * V)
    (fun x hx y hy hxy => by
      rw [← integral_sub (hI y) (hI x)]
      calc ∫ ω, (w * ∫ a, X a ∂((μ₀.tilted (E ω)).tilted fun a => y * X a) -
            w * ∫ a, X a ∂((μ₀.tilted (E ω)).tilted fun a => x * X a)) ∂P
          ≤ ∫ ω, w * V * (y - x) ∂P :=
            integral_mono ((hI y).sub (hI x)) (integrable_const _)
              fun ω => hpt ω x hx y hy hxy
        _ = w * V * (y - x) := by simp)
    (fun ω _ x hx y hy hxy => hpt ω x hx y hy hxy)
  have hφ : ∀ x, Integrable (fun ω => w * cgf X (μ₀.tilted (E ω)) x) P := fun x =>
    Integrable.of_bound ((hmeas x).const_mul w) (|w| * (|x| * C)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_log_integral_exp_le_of_ae_abs_le
        (hX.aemeasurable.const_mul x) ((hC' ω).mono fun a ha => ?_)) (abs_nonneg w)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg x))
  have hφb : ∀ x, ∀ ω, |w * cgf X (μ₀.tilted (E ω)) x| ≤ |w| * (|x| * C) := fun x ω => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_log_integral_exp_le_of_ae_abs_le
      (hX.aemeasurable.const_mul x) ((hC' ω).mono fun a ha => ?_)) (abs_nonneg w)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg x)
  have hmem : ∀ x, MemLp (fun ω => w * cgf X (μ₀.tilted (E ω)) x -
      ∫ ω', w * cgf X (μ₀.tilted (E ω')) x ∂P) 2 P := fun x => by
    refine MemLp.of_bound (((hφ x).sub (integrable_const _)).aestronglyMeasurable)
      (2 * (|w| * (|x| * C))) (ae_of_all _ fun ω => ?_)
    have h1 := hφb x ω
    have h2 : |∫ ω', w * cgf X (μ₀.tilted (E ω')) x ∂P| ≤ |w| * (|x| * C) := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := P)
          (f := fun ω' => w * cgf X (μ₀.tilted (E ω')) x) (C := |w| * (|x| * C))
          (ae_of_all _ fun ω' => by simpa only [Real.norm_eq_abs] using hφb x ω')
    rw [Real.norm_eq_abs]
    calc _ ≤ |w * cgf X (μ₀.tilted (E ω)) x| +
          |∫ ω', w * cgf X (μ₀.tilted (E ω')) x ∂P| := abs_sub _ _
      _ ≤ 2 * (|w| * (|x| * C)) := by linarith
  have hint : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => (w * cgf X (μ₀.tilted (E ω)) x -
      ∫ ω', w * cgf X (μ₀.tilted (E ω')) x ∂P) ^ (2 * 1)) P := fun x _ => by
    simpa using (hmem x).integrable_sq
  have hC₁ : 0 ≤ w * V := mul_nonneg hw hV0
  have key := hdata.integral_pow_sub_le hlam hC₁ hC₂0 (k := 1) le_rfl (δ := 0) (by simp) hint
    (fun x hx => by simpa using hmom x hx) hC₂
  have hdw0 : ∀ ω, derivWithin (fun s => w * cgf X (μ₀.tilted (E ω)) s) (Icc 0 lam₀) 0 =
      w * ∫ a, X a ∂(μ₀.tilted (E ω)) := fun ω => by
    have h := hasDerivAt_mul_cgf hX.aemeasurable (hC' ω) w 0
    rw [hz ω] at h
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam 0 ⟨le_rfl, hlam.le⟩)
  simp only [hdw0, hz] at key
  simpa using key

end ProbabilityTheory
