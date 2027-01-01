/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz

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
* `ProbabilityTheory.integral_integral_tilted_log_eq`: the Nishimori identity.
* `ProbabilityTheory.integrable_and_integral_mul_sq_integral_div_eq`: the mean square of
  the optimal prediction as a mean over two samples.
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
    (hL : ∀ ω ξ, 0 ≤ L ω ξ) (hLi : ∀ ω, Integrable (L ω) μ) {Ψ : Ω → ℝ}
    (hΨ : AEStronglyMeasurable Ψ ρ) (hi : Integrable (fun ω => Ψ ω * ∫ ξ, L ω ξ ∂μ) ρ) :
    Integrable (fun p => Ψ p.1 * twoSampleDensity μ L p) (ρ.prod (μ.prod μ)) ∧
      ∫ p, Ψ p.1 * twoSampleDensity μ L p ∂ρ.prod (μ.prod μ) =
        ∫ ω, Ψ ω * ∫ ξ, L ω ξ ∂μ ∂ρ := by
  have h0 (ω : Ω) : Integrable (fun v => Ψ ω * twoSampleDensity μ L (ω, v)) (μ.prod μ) :=
    (((hLi ω).mul_prod (hLi ω)).div_const (∫ ξ, L ω ξ ∂μ)).const_mul (Ψ ω)
  have h1 : Integrable (fun p => Ψ p.1 * twoSampleDensity μ L p) (ρ.prod (μ.prod μ)) := by
    refine (integrable_prod_iff (hΨ.comp_fst.mul
      (measurable_twoSampleDensity hLm).aestronglyMeasurable)).2
        ⟨.of_forall h0,
          hi.norm.congr (.of_forall fun ω => ?_)⟩
    simp only [Pi.mul_apply, norm_mul, norm_of_nonneg (twoSampleDensity_nonneg hL _),
      integral_const_mul, integral_twoSampleDensity,
      norm_of_nonneg (integral_nonneg fun _ => hL _ _)]
  refine ⟨h1, ?_⟩
  rw [integral_prod _ h1]
  simp only [integral_const_mul, integral_twoSampleDensity]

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
  obtain ⟨h1, h2⟩ := integrable_and_integral_mul_twoSampleDensity hLm hL hLi (hW.pow 2) hWi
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
