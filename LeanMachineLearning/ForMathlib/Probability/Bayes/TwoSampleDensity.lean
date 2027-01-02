/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The density of two samples from a posterior law

Let an observation `ω` have the likelihood `L ω ξ` with respect to a reference measure `ρ`, when the
hidden variable is `ξ`, and let `ξ` have the prior `μ`. The posterior law of `ξ` has the density
`L ω ξ / Z ω` with respect to `μ`, where `Z ω = ∫ L ω ξ ∂μ`. The observation and two independent
samples of the posterior law have the density `L ω ξ * L ω ξ' / Z ω` with respect to
`ρ ⊗ μ ⊗ μ`. This density is symmetric in the two samples, and this is the Nishimori identity: the
hidden variable itself can take the place of one of the samples.

In contrast to `ProbabilityTheory.integral_posterior_pair_eq_integral_prod`, no standard Borel
space is needed here, since the posterior law is given by a density. The reference measures can be
infinite.

## Main results

* `ProbabilityTheory.twoSampleDensity`: the density.
* `ProbabilityTheory.integrable_and_integral_mul_twoSampleDensity`: the law of the observation is a
  marginal.
* `ProbabilityTheory.isProbabilityMeasure_withDensity_twoSampleDensity`: it is a probability
  density.
* `ProbabilityTheory.integral_integral_tilted_log_eq`: the Nishimori identity.
* `ProbabilityTheory.integrable_and_integral_mul_sq_integral_div_eq`: the mean square of
  the optimal prediction as a mean over two samples.
* `ProbabilityTheory.integral_twoSampleDensity_mul_fst_and_snd`: the law of each sample is the
  prior.
* `ProbabilityTheory.integral_sq_sub_integral_tilted_log_eq`: the optimal mean square error.
* `ProbabilityTheory.sq_integral_integral_mul_div_le`: a Cauchy–Schwarz inequality.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Theorem 13.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {ρ : Measure Ω} [SFinite ρ]
  {μ : Measure Ξ} [SFinite μ] {L : Ω → Ξ → ℝ}

/-- The density of an observation and two independent samples of the posterior law, with respect to
the product of the reference measure and two copies of the prior `μ`: `L ω ξ * L ω ξ' / Z ω` for the
likelihood `L` and `Z ω = ∫ L ω ξ ∂μ`. -/
noncomputable def twoSampleDensity (μ : Measure Ξ) (L : Ω → Ξ → ℝ) (p : Ω × (Ξ × Ξ)) : ℝ :=
  L p.1 p.2.1 * L p.1 p.2.2 / ∫ ξ, L p.1 ξ ∂μ

omit [MeasurableSpace Ω] in
theorem twoSampleDensity_def (μ : Measure Ξ) (L : Ω → Ξ → ℝ) (p : Ω × (Ξ × Ξ)) :
    twoSampleDensity μ L p = L p.1 p.2.1 * L p.1 p.2.2 / ∫ ξ, L p.1 ξ ∂μ := (rfl)

omit [MeasurableSpace Ω] [SFinite μ] in
theorem twoSampleDensity_nonneg (hL : ∀ ω ξ, 0 ≤ L ω ξ) (p : Ω × (Ξ × Ξ)) :
    0 ≤ twoSampleDensity μ L p :=
  div_nonneg (mul_nonneg (hL _ _) (hL _ _)) (integral_nonneg fun _ => hL _ _)

theorem measurable_twoSampleDensity (hLm : Measurable (Function.uncurry L)) :
    Measurable (twoSampleDensity μ L) := by
  rw [funext (twoSampleDensity_def μ L)]
  exact ((hLm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hLm.comp (measurable_fst.prodMk measurable_snd.snd))).div
      (hLm.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)

omit [MeasurableSpace Ω] in
/-- The integral over the two samples is the partition function. -/
theorem integral_twoSampleDensity (ω : Ω) :
    ∫ v, twoSampleDensity μ L (ω, v) ∂μ.prod μ = ∫ ξ, L ω ξ ∂μ := by
  simp only [twoSampleDensity_def]
  rw [integral_div, integral_prod_mul, mul_self_div_self]

/-- A function `Ψ` of the observation times the density of two samples is integrable if `Ψ * Z` is.
The integral over the samples gives the partition function. -/
theorem integrable_and_integral_mul_twoSampleDensity (hLm : Measurable (Function.uncurry L))
    (hL : ∀ ω ξ, 0 ≤ L ω ξ) (hLi : ∀ᵐ ω ∂ρ, Integrable (L ω) μ) {Ψ : Ω → ℝ}
    (hΨ : AEStronglyMeasurable Ψ ρ) (hi : Integrable (fun ω => Ψ ω * ∫ ξ, L ω ξ ∂μ) ρ) :
    Integrable (fun p => Ψ p.1 * twoSampleDensity μ L p) (ρ.prod (μ.prod μ)) ∧
      ∫ p, Ψ p.1 * twoSampleDensity μ L p ∂ρ.prod (μ.prod μ) =
        ∫ ω, Ψ ω * ∫ ξ, L ω ξ ∂μ ∂ρ := by
  have h0 : ∀ᵐ ω ∂ρ, Integrable (fun v => Ψ ω * twoSampleDensity μ L (ω, v)) (μ.prod μ) :=
    hLi.mono fun ω h => ((h.mul_prod h).div_const (∫ ξ, L ω ξ ∂μ)).const_mul (Ψ ω)
  have h1 : Integrable (fun p => Ψ p.1 * twoSampleDensity μ L p) (ρ.prod (μ.prod μ)) := by
    refine (integrable_prod_iff (hΨ.comp_fst.mul
      (measurable_twoSampleDensity hLm).aestronglyMeasurable)).2
        ⟨h0, hi.norm.congr (.of_forall fun ω => ?_)⟩
    simp only [Pi.mul_apply, norm_mul, norm_of_nonneg (twoSampleDensity_nonneg hL _),
      integral_const_mul, integral_twoSampleDensity,
      norm_of_nonneg (integral_nonneg fun _ => hL _ _)]
  refine ⟨h1, ?_⟩
  rw [integral_prod _ h1]
  simp only [integral_const_mul, integral_twoSampleDensity]

/-- If the likelihood is a probability density, then so is the density of two samples. The
likelihood can be zero. -/
theorem isProbabilityMeasure_withDensity_twoSampleDensity (hLm : Measurable (Function.uncurry L))
    (hL : ∀ ω ξ, 0 ≤ L ω ξ)
    (h : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (L p.1 p.2))) :
    IsProbabilityMeasure ((ρ.prod (μ.prod μ)).withDensity fun p =>
      ENNReal.ofReal (twoSampleDensity μ L p)) := by
  have h1 : ∫⁻ p : Ω × Ξ, ENNReal.ofReal (L p.1 p.2) ∂ρ.prod μ = 1 := by
    rw [← h.measure_univ, withDensity_apply _ .univ, Measure.restrict_univ]
  have hi : Integrable (Function.uncurry L) (ρ.prod μ) :=
    (lintegral_ofReal_ne_top_iff_integrable hLm.aestronglyMeasurable
      (.of_forall fun p => hL _ _)).1 (by simp [Function.uncurry_def, h1])
  have h2 := integrable_and_integral_mul_twoSampleDensity (Ψ := fun _ => (1 : ℝ)) hLm hL
    hi.prod_right_ae aestronglyMeasurable_const (by simpa using hi.integral_prod_left)
  simp only [one_mul] at h2
  have h3 := integral_prod _ hi
  simp only [Function.uncurry_apply_pair] at h3
  refine ⟨(withDensity_apply _ .univ).trans ?_⟩
  rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h2.1
    (.of_forall fun p => twoSampleDensity_nonneg hL p), h2.2, ← h3]
  exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p => hL _ _)).trans h1

/-- **The hidden variable is a sample of the posterior law.** Let `(ω, ξ)` have the density `L` and
let `ξ'` be a sample of the posterior law `μ.tilted (log (L ω))`. Then `(ω, (ξ, ξ'))` has the
density `L ω ξ * L ω ξ' / Z ω`, which is symmetric in the two samples. This is the Nishimori
identity. -/
theorem integral_integral_tilted_log_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hLm : Measurable (Function.uncurry L)) (hL : ∀ ω ξ, 0 < L ω ξ) {F : Ω × (Ξ × Ξ) → E}
    (hi : Integrable (fun p => twoSampleDensity μ L p • F p) (ρ.prod (μ.prod μ))) :
    ∫ p : Ω × Ξ, ∫ ξ, F (p.1, (p.2, ξ)) ∂μ.tilted (fun ξ => log (L p.1 ξ))
        ∂(ρ.prod μ).withDensity (fun p => ENNReal.ofReal (L p.1 p.2)) =
      ∫ p, twoSampleDensity μ L p • F p ∂ρ.prod (μ.prod μ) := by
  have h1 := (measurePreserving_prodAssoc ρ μ μ).integral_comp' (fun p =>
    twoSampleDensity μ L p • F p)
  have h2 := (measurePreserving_prodAssoc ρ μ μ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) |>.2 hi
  simp only [Function.comp_def] at h2
  have hLm' : Measurable fun p : Ω × Ξ => ENNReal.ofReal (L p.1 p.2) := hLm.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hLm' (by simp), ← h1, integral_prod _ h2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [integral_tilted, exp_log (hL _ _), ENNReal.toReal_ofReal (hL _ _).le]
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [smul_smul, twoSampleDensity_def, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
    Equiv.prodAssoc_apply, mul_div_assoc]

omit [MeasurableSpace Ω] in
/-- **A product of two posterior means is a mean over two samples of the posterior law.** -/
theorem integral_twoSampleDensity_mul_mul (g h : Ξ → ℝ) (ω : Ω) :
    ∫ v, twoSampleDensity μ L (ω, v) * (g v.1 * h v.2) ∂μ.prod μ =
      (∫ ξ, L ω ξ ∂μ) * (((∫ ξ, g ξ * L ω ξ ∂μ) / ∫ ξ, L ω ξ ∂μ) *
        ((∫ ξ, h ξ * L ω ξ ∂μ) / ∫ ξ, L ω ξ ∂μ)) := by
  have h1 (v : Ξ × Ξ) : twoSampleDensity μ L (ω, v) * (g v.1 * h v.2) =
      g v.1 * L ω v.1 * (h v.2 * L ω v.2) / ∫ ξ, L ω ξ ∂μ := by
    rw [twoSampleDensity_def]
    ring
  simp only [h1]
  rw [integral_div, integral_prod_mul (fun ξ => g ξ * L ω ξ) fun ξ => h ξ * L ω ξ]
  rcases eq_or_ne (∫ ξ, L ω ξ ∂μ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **The mean square of the optimal prediction.** Let `k u ξ` be a bounded quantity that depends on
the hidden variable `ξ` and on a parameter `u` that is independent of the observation. The mean
square of its posterior mean is the mean of `∫ k u ξ * k u ξ' ∂τ` over two samples `ξ`, `ξ'` of the
posterior law. -/
theorem integrable_and_integral_mul_sq_integral_div_eq {U : Type*} [MeasurableSpace U]
    {τ : Measure U} [IsFiniteMeasure τ]
    (hi : Integrable (twoSampleDensity μ L) (ρ.prod (μ.prod μ))) {k : U → Ξ → ℝ}
    (hk : Measurable (Function.uncurry k)) {K : ℝ} (hK : ∀ u ξ, |k u ξ| ≤ K) :
    Integrable (fun z : U × Ω => (∫ ξ, L z.2 ξ ∂μ) *
      ((∫ ξ, k z.1 ξ * L z.2 ξ ∂μ) / ∫ ξ, L z.2 ξ ∂μ) ^ 2) (τ.prod ρ) ∧
    ∫ z : U × Ω, (∫ ξ, L z.2 ξ ∂μ) *
        ((∫ ξ, k z.1 ξ * L z.2 ξ ∂μ) / ∫ ξ, L z.2 ξ ∂μ) ^ 2 ∂τ.prod ρ =
      ∫ p, twoSampleDensity μ L p * ∫ u, k u p.2.1 * k u p.2.2 ∂τ ∂ρ.prod (μ.prod μ) := by
  have hb : ∀ᵐ z ∂τ.prod (ρ.prod (μ.prod μ)), ‖k z.1 z.2.2.1 * k z.1 z.2.2.2‖ ≤ K * K :=
    .of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hK _ _) (hK _ _) (abs_nonneg _) ((abs_nonneg _).trans (hK z.1 z.2.2.1))
  have hkm : Measurable fun z : U × (Ω × (Ξ × Ξ)) => k z.1 z.2.2.1 * k z.1 z.2.2.2 :=
    (hk.comp (by fun_prop : Measurable fun z : U × (Ω × (Ξ × Ξ)) => (z.1, z.2.2.1))).mul
      (hk.comp (by fun_prop : Measurable fun z : U × (Ω × (Ξ × Ξ)) => (z.1, z.2.2.2)))
  have h1 : Integrable (fun z : U × (Ω × (Ξ × Ξ)) =>
      twoSampleDensity μ L z.2 * (k z.1 z.2.2.1 * k z.1 z.2.2.2)) (τ.prod (ρ.prod (μ.prod μ))) :=
    (hi.comp_snd τ).mul_bdd hkm.aestronglyMeasurable hb
  have hT := measurePreserving_prodAssoc τ ρ (μ.prod μ)
  have h2 := (hT.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
  have h3 := hT.integral_comp' fun z : U × (Ω × (Ξ × Ξ)) =>
    twoSampleDensity μ L z.2 * (k z.1 z.2.2.1 * k z.1 z.2.2.2)
  simp only [Function.comp_def, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
    Equiv.prodAssoc_apply] at h2 h3
  have h4 (z : U × Ω) := integral_twoSampleDensity_mul_mul (μ := μ) (L := L) (k z.1) (k z.1) z.2
  simp only [sq, ← h4, ← integral_const_mul]
  refine ⟨h2.integral_prod_left, ?_⟩
  rw [← integral_prod _ h2, h3, integral_prod_symm _ h1]

omit [MeasurableSpace Ω] [SFinite μ] in
/-- The density of two samples is symmetric in the samples. -/
theorem twoSampleDensity_swap (ω : Ω) (v : Ξ × Ξ) :
    twoSampleDensity μ L (ω, v.swap) = twoSampleDensity μ L (ω, v) := by
  simp only [twoSampleDensity_def, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- **Each of two samples of the posterior law has the prior as its law.** Here the likelihood
`L · ξ` is a probability density for every `ξ`, and `g` is a bounded function. -/
theorem integral_twoSampleDensity_mul_fst_and_snd [IsFiniteMeasure μ]
    (hLm : Measurable (Function.uncurry L)) (hL : ∀ ω ξ, 0 ≤ L ω ξ)
    (hL1 : ∀ ξ, ∫ ω, L ω ξ ∂ρ = 1)
    (hi : Integrable (twoSampleDensity μ L) (ρ.prod (μ.prod μ))) {g : Ξ → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : ∀ ξ, |g ξ| ≤ K) :
    ∫ p, twoSampleDensity μ L p * g p.2.1 ∂ρ.prod (μ.prod μ) = ∫ ξ, g ξ ∂μ ∧
      ∫ p, twoSampleDensity μ L p * g p.2.2 ∂ρ.prod (μ.prod μ) = ∫ ξ, g ξ ∂μ := by
  have h1 : Integrable (fun p : Ω × (Ξ × Ξ) => twoSampleDensity μ L p * g p.2.1)
      (ρ.prod (μ.prod μ)) :=
    hi.mul_bdd (hg.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => hK _)
  have h2 : Integrable (fun p : Ω × (Ξ × Ξ) => twoSampleDensity μ L p * g p.2.2)
      (ρ.prod (μ.prod μ)) :=
    hi.mul_bdd (hg.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => hK _)
  have h3 : ∫ p, twoSampleDensity μ L p * g p.2.1 ∂ρ.prod (μ.prod μ) = ∫ ξ, g ξ ∂μ := by
    have hLi : Integrable (fun p : Ω × Ξ => L p.1 p.2) (ρ.prod μ) :=
      integrable_uncurry_of_integral_eq_one hLm hL hL1
    rw [integral_prod _ h1]
    have h4 : ∀ᵐ ω ∂ρ, ∫ v, twoSampleDensity μ L (ω, v) * g v.1 ∂μ.prod μ =
        ∫ ξ, L ω ξ * g ξ ∂μ := by
      filter_upwards [hLi.prod_right_ae] with ω hω
      have h := integral_twoSampleDensity_mul_mul (μ := μ) (L := L) g (fun _ => 1) ω
      simp only [one_mul, mul_comm (g _)] at h
      rw [h]
      rcases eq_or_ne (∫ ξ, L ω ξ ∂μ) 0 with h0 | h0
      · have h5 := (integral_eq_zero_iff_of_nonneg (hL ω) hω).1 h0
        rw [h0, zero_mul]
        exact (integral_eq_zero_of_ae (h5.mono fun ξ hξ => by simp [hξ])).symm
      · rw [div_self h0, mul_one, mul_div_cancel₀ _ h0]
    rw [integral_congr_ae h4]
    rw [integral_integral_swap (f := fun ω ξ => L ω ξ * g ξ)
      (hLi.mul_bdd (hg.comp measurable_snd).aestronglyMeasurable (.of_forall fun p => hK _))]
    simp only [integral_mul_const, hL1, one_mul]
  refine ⟨h3, ?_⟩
  rw [← h3, integral_prod _ h1, integral_prod _ h2]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  refine (integral_prod_swap (μ := μ) (ν := μ)
    fun v => twoSampleDensity μ L (ω, v) * g v.2).symm.trans ?_
  simp only [twoSampleDensity_swap, Prod.snd_swap]

omit [SFinite μ] in
/-- The variance of a bounded function under a finite measure with the density `w`, multiplied by
the total mass. -/
private theorem integral_mul_sub_div_sq {w g : Ξ → ℝ} (hw : Integrable w μ) (hw0 : ∀ ξ, 0 ≤ w ξ)
    (hg : Measurable g) {K : ℝ} (hK : ∀ᵐ ξ ∂μ, |g ξ| ≤ K) :
    ∫ ξ, w ξ * (g ξ - (∫ ξ, g ξ * w ξ ∂μ) / ∫ ξ, w ξ ∂μ) ^ 2 ∂μ =
      ∫ ξ, w ξ * g ξ ^ 2 ∂μ -
        (∫ ξ, w ξ ∂μ) * (((∫ ξ, g ξ * w ξ ∂μ) / ∫ ξ, w ξ ∂μ) *
          ((∫ ξ, g ξ * w ξ ∂μ) / ∫ ξ, w ξ ∂μ)) := by
  have h0 : (∫ ξ, g ξ * w ξ ∂μ) =
      (∫ ξ, w ξ ∂μ) * ((∫ ξ, g ξ * w ξ ∂μ) / ∫ ξ, w ξ ∂μ) := by
    rcases eq_or_ne (∫ ξ, w ξ ∂μ) 0 with h | h
    · rw [h, zero_mul]
      exact integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg hw0 hw).1 h).mono
        fun ξ hξ => by simp [hξ])
    · rw [mul_div_cancel₀ _ h]
  generalize (∫ ξ, g ξ * w ξ ∂μ) / ∫ ξ, w ξ ∂μ = m at *
  have h1 : Integrable (fun ξ => g ξ * w ξ) μ := hw.bdd_mul (c := K) hg.aestronglyMeasurable hK
  have h2 : Integrable (fun ξ => w ξ * g ξ ^ 2) μ :=
    hw.mul_bdd (c := K ^ 2) (hg.pow_const 2).aestronglyMeasurable (hK.mono fun ξ hξ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hξ 2)
  have h3 : Integrable (fun ξ => w ξ * g ξ ^ 2 - 2 * m * (g ξ * w ξ)) μ :=
    h2.sub (h1.const_mul _)
  calc ∫ ξ, w ξ * (g ξ - m) ^ 2 ∂μ
      = ∫ ξ, (w ξ * g ξ ^ 2 - 2 * m * (g ξ * w ξ) + m ^ 2 * w ξ) ∂μ :=
        integral_congr_ae (.of_forall fun ξ => by ring)
    _ = ∫ ξ, w ξ * g ξ ^ 2 ∂μ - 2 * m * ∫ ξ, g ξ * w ξ ∂μ + m ^ 2 * ∫ ξ, w ξ ∂μ := by
        rw [integral_add h3 (hw.const_mul _), integral_sub h2 (h1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = _ := by
        rw [h0]
        ring

omit [SFinite μ] in
/-- A weighted mean of a function bounded by `K` is bounded by `|K|`. -/
private theorem abs_integral_mul_div_le {w g : Ξ → ℝ} (hw : Integrable w μ) (hw0 : ∀ ξ, 0 ≤ w ξ)
    {K : ℝ} (hK : ∀ᵐ ξ ∂μ, |g ξ| ≤ K) :
    |(∫ ξ, g ξ * w ξ ∂μ) / ∫ ξ, w ξ ∂μ| ≤ |K| := by
  have hZ : 0 ≤ ∫ ξ, w ξ ∂μ := integral_nonneg hw0
  rw [abs_div, abs_of_nonneg hZ]
  refine div_le_of_le_mul₀ hZ (abs_nonneg K) ?_
  rw [← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.const_mul _) (hK.mono fun ξ hξ => ?_)
  rw [norm_mul, norm_of_nonneg (hw0 ξ)]
  exact mul_le_mul_of_nonneg_right (hξ.trans (le_abs_self K)) (hw0 ξ)

/-- **The optimal mean square error.** Let the likelihood `L · ξ` be a probability density for
every `ξ`, and let the function `g` of the unknown be almost surely bounded. The mean square error
of the posterior mean of `g` is the second moment of `g` under the prior, minus the mean of
`g ξ₁ * g ξ₂` for two samples `ξ₁`, `ξ₂` of the posterior law. -/
theorem integral_sq_sub_integral_tilted_log_eq [IsFiniteMeasure μ]
    (hLm : Measurable (Function.uncurry L))
    (hL : ∀ ω ξ, 0 < L ω ξ) (hL1 : ∀ ξ, ∫ ω, L ω ξ ∂ρ = 1)
    (hi : Integrable (twoSampleDensity μ L) (ρ.prod (μ.prod μ))) {g : Ξ → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : ∀ᵐ ξ ∂μ, |g ξ| ≤ K) :
    ∫ p : Ω × Ξ, (g p.2 - ∫ ξ, g ξ ∂μ.tilted fun ξ => log (L p.1 ξ)) ^ 2
        ∂(ρ.prod μ).withDensity (fun p => ENNReal.ofReal (L p.1 p.2)) =
      ∫ ξ, g ξ ^ 2 ∂μ -
        ∫ p, twoSampleDensity μ L p * (g p.2.1 * g p.2.2) ∂ρ.prod (μ.prod μ) := by
  have hL0 (ω ξ) := (hL ω ξ).le
  have hLi : Integrable (fun p : Ω × Ξ => L p.1 p.2) (ρ.prod μ) :=
    integrable_uncurry_of_integral_eq_one hLm hL0 hL1
  have hm (ω : Ω) : ∫ ξ, g ξ ∂μ.tilted (fun ξ => log (L ω ξ)) =
      (∫ ξ, g ξ * L ω ξ ∂μ) / ∫ ξ, L ω ξ ∂μ := by
    rw [integral_tilted]
    simp only [exp_log (hL _ _), smul_eq_mul]
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun ξ => by ring)
  have hK2 : ∀ᵐ p ∂ρ.prod μ, ‖g p.2 ^ 2‖ ≤ K ^ 2 :=
    (Measure.quasiMeasurePreserving_snd.ae hK).mono fun p hp => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
  have i1 : Integrable (fun p : Ω × Ξ => L p.1 p.2 * g p.2 ^ 2) (ρ.prod μ) :=
    hLi.mul_bdd ((hg.comp measurable_snd).pow_const 2).aestronglyMeasurable hK2
  have i2 : Integrable (fun p : Ω × (Ξ × Ξ) => twoSampleDensity μ L p * (g p.2.1 * g p.2.2))
      (ρ.prod (μ.prod μ)) := by
    refine hi.mul_bdd (c := K * K) (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae hK), Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hK)] with p h1 h2
    exact norm_mul_le_of_le h1 h2
  have hmK (ω : Ω) (hω : Integrable (L ω) μ) :=
    abs_integral_mul_div_le hω (hL0 ω) hK
  have hmm : Measurable fun ω => (∫ ξ, g ξ * L ω ξ ∂μ) / ∫ ξ, L ω ξ ∂μ :=
    ((hg.comp measurable_snd).mul hLm).integral_prod_right'.div hLm.integral_prod_right'
  have i3 : Integrable (fun p : Ω × Ξ => L p.1 p.2 * (g p.2 - (∫ ξ, g ξ * L p.1 ξ ∂μ) /
      ∫ ξ, L p.1 ξ ∂μ) ^ 2) (ρ.prod μ) := by
    refine hLi.mul_bdd (c := (|K| + |K|) ^ 2) (((hg.comp measurable_snd).sub
      (hmm.comp measurable_fst)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hK,
      Measure.quasiMeasurePreserving_fst.ae hLi.prod_right_ae] with p h1 h2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (h1.trans (le_abs_self K)) (hmK _ h2))) 2
  have h1 : ∫ p : Ω × Ξ, L p.1 p.2 * g p.2 ^ 2 ∂ρ.prod μ = ∫ ξ, g ξ ^ 2 ∂μ := by
    rw [integral_prod_symm _ i1]
    simp only [integral_mul_const, hL1, one_mul]
  simp only [hm]
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
    (ρ := fun p : Ω × Ξ => L p.1 p.2) hLm.aemeasurable (.of_forall fun p => hL0 _ _)]
  simp only [smul_eq_mul]
  rw [← h1, integral_prod _ i1, integral_prod _ i2, ← integral_sub i1.integral_prod_left
    i2.integral_prod_left]
  refine (integral_prod _ i3).trans ?_
  refine integral_congr_ae (hLi.prod_right_ae.mono fun ω hω => ?_)
  refine (integral_mul_sub_div_sq hω (hL0 ω) hg hK).trans ?_
  rw [← integral_twoSampleDensity_mul_mul]

/-- **Functions of two samples that are close outside an exceptional set.** Let `F` and `G` be
bounded by `R`, and let them differ by at most `ε` at two samples outside the set `A`. Then their
means under the law of two samples of the posterior law differ by at most `ε + 4 R μ(A)`, where `μ`
is the prior. -/
theorem abs_integral_twoSampleDensity_mul_sub_le [IsProbabilityMeasure μ]
    (hLm : Measurable (Function.uncurry L)) (hL : ∀ ω ξ, 0 ≤ L ω ξ)
    (hL1 : ∀ ξ, ∫ ω, L ω ξ ∂ρ = 1)
    (hi : Integrable (twoSampleDensity μ L) (ρ.prod (μ.prod μ))) {F G : Ξ × Ξ → ℝ}
    (hF : Measurable F) (hG : Measurable G) {R ε : ℝ} (hFR : ∀ v, ‖F v‖ ≤ R)
    (hGR : ∀ v, ‖G v‖ ≤ R) (hε : 0 ≤ ε) {A : Set Ξ} (hA : MeasurableSet A)
    (h : ∀ v, v.1 ∉ A → v.2 ∉ A → |F v - G v| ≤ ε) :
    |∫ p, twoSampleDensity μ L p * F p.2 ∂ρ.prod (μ.prod μ) -
      ∫ p, twoSampleDensity μ L p * G p.2 ∂ρ.prod (μ.prod μ)| ≤ ε + 4 * R * μ.real A := by
  have hb {H : Ξ × Ξ → ℝ} (hH : Measurable H) {K : ℝ} (hK : ∀ v, ‖H v‖ ≤ K) :
      Integrable (fun p : Ω × (Ξ × Ξ) => twoSampleDensity μ L p * H p.2) (ρ.prod (μ.prod μ)) :=
    hi.mul_bdd (hH.comp measurable_snd).aestronglyMeasurable (.of_forall fun p => hK _)
  have hgm : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hg1 (ξ : Ξ) : ‖A.indicator (fun _ => (1 : ℝ)) ξ‖ ≤ 1 := by
    by_cases hξ : ξ ∈ A <;> simp [hξ]
  obtain ⟨h1, h2⟩ := integral_twoSampleDensity_mul_fst_and_snd hLm hL hL1 hi hgm hg1
  have h3 := (integral_twoSampleDensity_mul_fst_and_snd hLm hL hL1 hi (g := fun _ => 1)
    measurable_const (K := 1) (by simp)).1
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one] at h1 h2
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h3
  have i1 := hb (hgm.comp measurable_fst) fun v => hg1 v.1
  have i2 := hb (hgm.comp measurable_snd) fun v => hg1 v.2
  have i3 := (hi.const_mul ε).add ((i1.add i2).const_mul (2 * R))
  rw [← integral_sub (hb hF hFR) (hb hG hGR), ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 (.of_forall fun p => ?_)).trans_eq ?_
  · have h0 := twoSampleDensity_nonneg (μ := μ) hL p
    rw [← mul_sub, norm_mul, norm_of_nonneg h0]
    have h4 : |F p.2 - G p.2| ≤ ε + 2 * R * (A.indicator (fun _ => (1 : ℝ)) p.2.1 +
        A.indicator (fun _ => (1 : ℝ)) p.2.2) := by
      have hR := (norm_nonneg _).trans (hFR p.2)
      have h5 : |F p.2 - G p.2| ≤ 2 * R :=
        (norm_sub_le (F p.2) (G p.2)).trans
          ((add_le_add (hFR p.2) (hGR p.2)).trans_eq (two_mul R).symm)
      by_cases h6 : p.2.1 ∈ A <;> by_cases h7 : p.2.2 ∈ A <;>
        simp only [h6, h7, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;>
        grind
    refine (mul_le_mul_of_nonneg_left h4 h0).trans_eq ?_
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  · have h6 := integral_add i1 i2
    simp only [Function.comp_apply] at h6
    refine (integral_add (hi.const_mul ε) ((i1.add i2).const_mul (2 * R))).trans ?_
    simp only [integral_const_mul, Pi.add_apply, Function.comp_apply]
    rw [h6, h1, h2, h3]
    ring

/-- **Cauchy–Schwarz for two samples of the posterior law.** If `|D| ≤ |W ω| * (L ω ξ * L ω ξ')`,
then the square of `∫ (∫ X * D) / Z` is at most the second moment of `X` under the law of two
samples times the mean of `W ^ 2` under the law of the observation. -/
theorem sq_integral_integral_mul_div_le (hLm : Measurable (Function.uncurry L))
    (hL : ∀ ω ξ, 0 ≤ L ω ξ) (hLi : ∀ ω, Integrable (L ω) μ) {X D : Ω × (Ξ × Ξ) → ℝ} {W : Ω → ℝ}
    (hX : AEStronglyMeasurable X (ρ.prod (μ.prod μ)))
    (hDm : AEStronglyMeasurable D (ρ.prod (μ.prod μ))) (hW : AEStronglyMeasurable W ρ)
    (hD : ∀ᵐ p ∂ρ.prod (μ.prod μ), |D p| ≤ |W p.1| * (L p.1 p.2.1 * L p.1 p.2.2))
    (hXi : Integrable (fun p => X p ^ 2 * twoSampleDensity μ L p) (ρ.prod (μ.prod μ)))
    (hWi : Integrable (fun ω => W ω ^ 2 * ∫ ξ, L ω ξ ∂μ) ρ) :
    Integrable (fun ω => (∫ v, X (ω, v) * D (ω, v) ∂μ.prod μ) / ∫ ξ, L ω ξ ∂μ) ρ ∧
    (∫ ω, (∫ v, X (ω, v) * D (ω, v) ∂μ.prod μ) / ∫ ξ, L ω ξ ∂μ ∂ρ) ^ 2 ≤
      (∫ p, X p ^ 2 * twoSampleDensity μ L p ∂ρ.prod (μ.prod μ)) *
        ∫ ω, W ω ^ 2 * ∫ ξ, L ω ξ ∂μ ∂ρ := by
  have hZm : Measurable fun p : Ω × (Ξ × Ξ) => ∫ ξ, L p.1 ξ ∂μ :=
    hLm.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst
  have h0 := twoSampleDensity_nonneg (μ := μ) hL
  obtain ⟨h1, h2⟩ := integrable_and_integral_mul_twoSampleDensity hLm hL (.of_forall hLi)
    (hW.pow 2) hWi
  obtain ⟨h3, h4⟩ := integrable_and_norm_integral_sq_le_of_ae_norm_sq_le_mul
    (D := fun p => X p * D p / ∫ ξ, L p.1 ξ ∂μ)
    ((hX.mul hDm).aemeasurable.div hZm.aemeasurable).aestronglyMeasurable hXi h1
    (.of_forall fun p => mul_nonneg (sq_nonneg _) (h0 p))
    (.of_forall fun p => mul_nonneg (sq_nonneg _) (h0 p)) (hD.mono fun p h => by
      have h5 : |D p / ∫ ξ, L p.1 ξ ∂μ| ≤ |W p.1| * twoSampleDensity μ L p := by
        rw [abs_div, abs_of_nonneg (integral_nonneg fun _ => hL _ _), twoSampleDensity_def,
          ← mul_div_assoc]
        exact div_le_div_of_nonneg_right h (integral_nonneg fun _ => hL _ _)
      calc ‖X p * D p / ∫ ξ, L p.1 ξ ∂μ‖ ^ 2
          = X p ^ 2 * |D p / ∫ ξ, L p.1 ξ ∂μ| ^ 2 := by
            simp only [mul_div_assoc, norm_eq_abs, sq_abs, mul_pow]
        _ ≤ X p ^ 2 * (|W p.1| * twoSampleDensity μ L p) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h5 2) (sq_nonneg _)
        _ = _ := by
            rw [mul_pow, sq_abs, Pi.pow_apply]
            ring)
  simp only [Pi.pow_apply] at h2 h4
  rw [h2, norm_eq_abs, sq_abs, integral_prod _ h3] at h4
  have h5 := h3.integral_prod_left
  simp only [integral_div] at h4 h5
  exact ⟨h5, h4⟩

end ProbabilityTheory
