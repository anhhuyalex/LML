/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Expected Gibbs averages: product form, Fubini and variational bounds

For a bounded random energy `E ω` on `α`, the expected Gibbs average
`∫ ω, ∫ a, Y ω a ∂(μ.tilted (E ω)) ∂P` is the integral of `Y` against `P ⊗ μ` with the normalized
density `exp (E ω a) / ∫ exp (E ω ·) dμ`.  Consequences: the expected Gibbs averages of two
independent systems may be integrated in either order (Fubini), and the expected Gibbs average is
additive in bounded observables.  The expected log partition functions of two energies are
compared through the Gibbs variational inequality, and the expected Gibbs averages of a bounded
observable for two close energies through the perturbation bound of a tilt.

## Main declarations

* `MeasureTheory.integral_integral_tilted_eq_integral_prod_smul`: the density form;
* `MeasureTheory.integral_integral_tilted_sub`: additivity for bounded observables;
* `MeasureTheory.integral_integral_tilted_integral_integral_tilted_comm`: Fubini for two
  independent expected Gibbs averages;
* `MeasureTheory.integrable_log_integral_exp_of_abs_le`: a bounded energy has an integrable log
  partition function;
* `MeasureTheory.abs_integral_log_integral_exp_sub_le`: the expected log partition function is
  `1`-Lipschitz in the sup norm of the energy;
* `MeasureTheory.integral_integral_tilted_sub_le_and_le`: the Gibbs variational sandwich
  `E ⟨E₁ - E₂⟩_{E₂} ≤ E log Z(E₁) - E log Z(E₂) ≤ E ⟨E₁ - E₂⟩_{E₁}`;
* `MeasureTheory.abs_integral_integral_tilted_sub_le`: if `|E₁ - E₂| ≤ δ` and `|Y| ≤ M`, the
  expected Gibbs averages of `Y` differ by at most `M (exp (2δ) - 1)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {μ : Measure α}
  {E : Ω → α → ℝ}

/-- **The density form of an expected Gibbs average.**  If the product integrand is integrable,
`∫ ω, ∫ a, Y ω a ∂(μ.tilted (E ω)) ∂P` is the integral of `Y` against `P ⊗ μ` with density
`exp (E ω a) / ∫ exp (E ω ·) dμ`. -/
theorem integral_integral_tilted_eq_integral_prod_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [SFinite P] [SFinite μ] {Y : Ω → α → V}
    (hint : Integrable (fun p : Ω × α =>
      (Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ) • Y p.1 p.2) (P.prod μ)) :
    ∫ ω, ∫ a, Y ω a ∂(μ.tilted (E ω)) ∂P =
      ∫ p : Ω × α, (Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ) • Y p.1 p.2
        ∂(P.prod μ) := by
  rw [integral_prod _ hint]
  simp only [integral_tilted]

/-- The normalized Gibbs density of a jointly measurable energy is measurable. -/
theorem measurable_tilted_density [SFinite μ] (hE : Measurable fun p : Ω × α => E p.1 p.2) :
    Measurable fun p : Ω × α => Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ :=
  hE.exp.div ((hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.comp
    measurable_fst)

/-- For an energy with `|E| ≤ B` and a nonzero finite measure `μ`, the normalized Gibbs density
lies in `[0, exp (2 B) / μ univ]`. -/
theorem tilted_density_mem_Icc [IsFiniteMeasure μ] [NeZero μ]
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {B : ℝ} (hB : ∀ ω a, |E ω a| ≤ B) (ω : Ω)
    (a : α) :
    Real.exp (E ω a) / ∫ a, Real.exp (E ω a) ∂μ ∈
      Set.Icc 0 (Real.exp (2 * B) / μ.real Set.univ) := by
  have h := exp_le_exp_div_mul_integral_exp (hE.comp measurable_prodMk_left).aemeasurable
    (ae_of_all μ (hB ω))
  have hpos : 0 < ∫ a, Real.exp (E ω a) ∂μ := integral_exp_pos_of_ae_le
    (hE.comp measurable_prodMk_left).aemeasurable (ae_of_all μ fun a => le_of_abs_le (hB ω a))
  exact ⟨by positivity,
    (div_le_iff₀ hpos).2 ((Real.exp_le_exp.2 (le_of_abs_le (hB ω a))).trans h)⟩

/-- An integrable observable times the normalized Gibbs density of a bounded energy is integrable
on `P ⊗ μ`. -/
theorem integrable_tilted_density_smul [IsFiniteMeasure μ] [NeZero μ] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {B : ℝ} (hB : ∀ ω a, |E ω a| ≤ B) {Y : Ω → α → V}
    (hY : Integrable (fun p : Ω × α => Y p.1 p.2) (P.prod μ)) :
    Integrable (fun p : Ω × α =>
      (Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ) • Y p.1 p.2) (P.prod μ) :=
  hY.bdd_smul (Real.exp (2 * B) / μ.real Set.univ)
    (measurable_tilted_density hE).aestronglyMeasurable (ae_of_all _ fun p => by
      obtain ⟨h0, h1⟩ := tilted_density_mem_Icc (μ := μ) hE hB p.1 p.2
      rwa [Real.norm_eq_abs, abs_of_nonneg h0])

/-- **Additivity of the expected Gibbs average** for bounded jointly measurable observables. -/
theorem integral_integral_tilted_sub [IsFiniteMeasure P]
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {F G : Ω → α → ℝ}
    (hF : Measurable fun p : Ω × α => F p.1 p.2) (hG : Measurable fun p : Ω × α => G p.1 p.2)
    {MF MG : ℝ} (hFb : ∀ ω a, |F ω a| ≤ MF) (hGb : ∀ ω a, |G ω a| ≤ MG) :
    ∫ ω, ∫ a, (F ω a - G ω a) ∂(μ.tilted (E ω)) ∂P =
      ∫ ω, ∫ a, F ω a ∂(μ.tilted (E ω)) ∂P - ∫ ω, ∫ a, G ω a ∂(μ.tilted (E ω)) ∂P := by
  have hint {H : Ω → α → ℝ} (hH : Measurable fun p : Ω × α => H p.1 p.2) {M : ℝ}
      (hb : ∀ ω a, |H ω a| ≤ M) (ω : Ω) : Integrable (H ω) (μ.tilted (E ω)) :=
    Integrable.of_bound (hH.comp measurable_prodMk_left).aestronglyMeasurable M
      (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hb ω a))
  simp_rw [integral_sub (hint hF hFb _) (hint hG hGb _)]
  exact integral_sub (integrable_integral_tilted_of_abs_le hE hF hFb)
    (integrable_integral_tilted_of_abs_le hE hG hGb)

/-- **The averaging measure of an expected Gibbs average**: on bounded measurable observables,
`Y ↦ ∫ ω, ∫ a, Y (ω, a) ∂(μ.tilted (E ω)) ∂P` is the integral against a finite measure, the one
with density `exp (E ω a) / ∫ exp (E ω ·) dμ` with respect to `P ⊗ μ`. -/
private theorem exists_integral_integral_tilted_eq_integral [IsFiniteMeasure P]
    [IsFiniteMeasure μ] [NeZero μ] (hE : Measurable fun p : Ω × α => E p.1 p.2) {B : ℝ}
    (hB : ∀ ω a, |E ω a| ≤ B) :
    ∃ m : Measure (Ω × α), IsFiniteMeasure m ∧ ∀ (Y : Ω × α → ℝ) (C : ℝ), Measurable Y →
      (∀ p, ‖Y p‖ ≤ C) → ∫ ω, ∫ a, Y (ω, a) ∂(μ.tilted (E ω)) ∂P = ∫ p, Y p ∂m := by
  have hρ := measurable_tilted_density (μ := μ) hE
  have hρ0 := fun p : Ω × α => (tilted_density_mem_Icc (μ := μ) hE hB p.1 p.2).1
  refine ⟨(P.prod μ).withDensity fun p =>
    ENNReal.ofReal (Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ),
    isFiniteMeasure_withDensity_ofReal ?_, fun Y C hY hYC => ?_⟩
  · simpa using (integrable_tilted_density_smul hE hB (Y := fun _ _ => (1 : ℝ))
      (integrable_const (μ := P.prod μ) 1)).2
  · rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_integral_tilted_eq_integral_prod_smul (Y := fun ω a => Y (ω, a))
        (integrable_tilted_density_smul hE hB (Y := fun ω a => Y (ω, a))
          (.of_bound hY.aestronglyMeasurable C (ae_of_all _ hYC)))]
    simp only [ENNReal.toReal_ofReal (hρ0 _)]

/-- **Fubini for two independent expected Gibbs averages.**  For bounded jointly measurable
energies `E`, `E'` and a bounded jointly measurable kernel `K`, the two expected Gibbs averages
may be taken in either order. -/
theorem integral_integral_tilted_integral_integral_tilted_comm {Ω' α' : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace α'] {P' : Measure Ω'} {μ' : Measure α'}
    [IsFiniteMeasure P] [IsProbabilityMeasure μ] [IsFiniteMeasure P'] [IsProbabilityMeasure μ']
    {E' : Ω' → α' → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hE' : Measurable fun p : Ω' × α' => E' p.1 p.2) {B : ℝ} (hB : ∀ ω a, |E ω a| ≤ B)
    (hB' : ∀ ω a, |E' ω a| ≤ B) {K : Ω × α → Ω' × α' → ℝ}
    (hK : Measurable (Function.uncurry K)) {C : ℝ} (hKC : ∀ p p', |K p p'| ≤ C) :
    ∫ ω, ∫ a, (∫ ω', ∫ a', K (ω, a) (ω', a') ∂(μ'.tilted (E' ω')) ∂P') ∂(μ.tilted (E ω)) ∂P =
      ∫ ω', ∫ a', (∫ ω, ∫ a, K (ω, a) (ω', a') ∂(μ.tilted (E ω)) ∂P)
        ∂(μ'.tilted (E' ω')) ∂P' := by
  obtain ⟨m, _, hm⟩ := exists_integral_integral_tilted_eq_integral (P := P) (μ := μ) hE hB
  obtain ⟨m', _, hm'⟩ := exists_integral_integral_tilted_eq_integral (P := P') (μ := μ') hE' hB'
  have hKC (p p') : ‖K p p'‖ ≤ C := (Real.norm_eq_abs _).trans_le (hKC p p')
  have hin (p) := hm' (K p) C (hK.comp measurable_prodMk_left) (hKC p)
  have hin' (p') := hm (fun p => K p p') C (hK.comp measurable_prodMk_right) (hKC · p')
  simp only [hin, hin']
  rw [hm (fun p => ∫ p', K p p' ∂m') (C * m'.real Set.univ)
      hK.stronglyMeasurable.integral_prod_right.measurable
      fun p => norm_integral_le_of_norm_le_const (ae_of_all _ (hKC p)),
    hm' (fun p' => ∫ p, K p p' ∂m) (C * m.real Set.univ)
      hK.stronglyMeasurable.integral_prod_left.measurable
      fun p' => norm_integral_le_of_norm_le_const (ae_of_all _ (hKC · p'))]
  exact integral_integral_swap (.of_bound hK.aestronglyMeasurable C (ae_of_all _ fun q => hKC _ _))

section Variational

variable [IsProbabilityMeasure μ]

/-- Each section of a bounded jointly measurable energy has an integrable exponential. -/
private theorem integrable_exp_section (hE : Measurable fun p : Ω × α => E p.1 p.2) {B : ℝ}
    (hB : ∀ ω a, |E ω a| ≤ B) (ω : Ω) : Integrable (fun a => Real.exp (E ω a)) μ :=
  integrable_exp_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun a => le_of_abs_le (hB ω a))

/-- **A bounded energy has an integrable log partition function**: if `E` is jointly measurable
and `|E| ≤ B`, then `ω ↦ log ∫ exp (E ω ·) dμ` is integrable for every finite `P`. -/
theorem integrable_log_integral_exp_of_abs_le [IsFiniteMeasure P]
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {B : ℝ} (hB : ∀ ω a, |E ω a| ≤ B) :
    Integrable (fun ω => Real.log (∫ a, Real.exp (E ω a) ∂μ)) P :=
  Integrable.of_bound
    (hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log.aestronglyMeasurable
    B (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le
      (abs_log_integral_exp_le_of_ae_abs_le (hE.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ (hB ω))))

/-- **Gibbs variational sandwich.**  For bounded jointly measurable energies `E₁`, `E₂`, the
change of the expected log partition function lies between the expected Gibbs averages of
`E₁ - E₂` under the two energies:
`E ⟨E₁ - E₂⟩_{E₂} ≤ E log Z(E₁) - E log Z(E₂) ≤ E ⟨E₁ - E₂⟩_{E₁}` (Jensen for `exp` under each
Gibbs measure). -/
theorem integral_integral_tilted_sub_le_and_le [IsFiniteMeasure P] {E₁ E₂ : Ω → α → ℝ}
    (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2) (hE₂ : Measurable fun p : Ω × α => E₂ p.1 p.2)
    {B : ℝ} (hB₁ : ∀ ω a, |E₁ ω a| ≤ B) (hB₂ : ∀ ω a, |E₂ ω a| ≤ B) :
    ∫ ω, ∫ a, (E₁ ω a - E₂ ω a) ∂(μ.tilted (E₂ ω)) ∂P ≤
        ∫ ω, Real.log (∫ a, Real.exp (E₁ ω a) ∂μ) ∂P -
          ∫ ω, Real.log (∫ a, Real.exp (E₂ ω a) ∂μ) ∂P ∧
      ∫ ω, Real.log (∫ a, Real.exp (E₁ ω a) ∂μ) ∂P -
          ∫ ω, Real.log (∫ a, Real.exp (E₂ ω a) ∂μ) ∂P ≤
        ∫ ω, ∫ a, (E₁ ω a - E₂ ω a) ∂(μ.tilted (E₁ ω)) ∂P := by
  have hle {F G : Ω → α → ℝ} (hF : Measurable fun p : Ω × α => F p.1 p.2)
      (hG : Measurable fun p : Ω × α => G p.1 p.2) (hFB : ∀ ω a, |F ω a| ≤ B)
      (hGB : ∀ ω a, |G ω a| ≤ B) :
      ∫ ω, ∫ a, (F ω a - G ω a) ∂(μ.tilted (G ω)) ∂P ≤
        ∫ ω, Real.log (∫ a, Real.exp (F ω a) ∂μ) ∂P -
          ∫ ω, Real.log (∫ a, Real.exp (G ω a) ∂μ) ∂P := by
    rw [← integral_sub (integrable_log_integral_exp_of_abs_le hF hFB)
      (integrable_log_integral_exp_of_abs_le hG hGB)]
    refine integral_mono (integrable_integral_tilted_of_abs_le hG (hF.sub hG)
      (M := B + B) fun ω a => (abs_sub _ _).trans (add_le_add (hFB ω a) (hGB ω a)))
      ((integrable_log_integral_exp_of_abs_le hF hFB).sub
        (integrable_log_integral_exp_of_abs_le hG hGB)) fun ω => ?_
    have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (μ := μ)
      (e := G ω) (a := fun a => F ω a - G ω a) (integrable_exp_section hG hGB ω)
      (by simpa only [add_sub_cancel] using integrable_exp_section hF hFB ω)
      (have := isProbabilityMeasure_tilted (integrable_exp_section (μ := μ) hG hGB ω)
       integrable_of_measurable_bound ((hF.sub hG).comp measurable_prodMk_left)
        fun a => (abs_sub _ _).trans (add_le_add (hFB ω a) (hGB ω a)))
    simpa only [add_sub_cancel] using h
  refine ⟨hle hE₁ hE₂ hB₁ hB₂, ?_⟩
  have h := hle hE₂ hE₁ hB₂ hB₁
  simp only [← neg_sub (E₁ _ _), integral_neg] at h
  linarith

/-- **The expected log partition function is `1`-Lipschitz in the sup norm of the energy**: for
bounded jointly measurable energies with `|E₁ - E₂| ≤ δ`,
`|E log Z(E₁) - E log Z(E₂)| ≤ δ`. -/
theorem abs_integral_log_integral_exp_sub_le [IsProbabilityMeasure P] {E₁ E₂ : Ω → α → ℝ}
    (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2) (hE₂ : Measurable fun p : Ω × α => E₂ p.1 p.2)
    {B : ℝ} (hB₁ : ∀ ω a, |E₁ ω a| ≤ B) (hB₂ : ∀ ω a, |E₂ ω a| ≤ B) {δ : ℝ}
    (hδ : ∀ ω a, |E₁ ω a - E₂ ω a| ≤ δ) :
    |∫ ω, Real.log (∫ a, Real.exp (E₁ ω a) ∂μ) ∂P -
      ∫ ω, Real.log (∫ a, Real.exp (E₂ ω a) ∂μ) ∂P| ≤ δ := by
  rw [← integral_sub (integrable_log_integral_exp_of_abs_le hE₁ hB₁)
    (integrable_log_integral_exp_of_abs_le hE₂ hB₂)]
  obtain ⟨⟨ω₀, a₀⟩⟩ : Nonempty (Ω × α) := nonempty_of_isProbabilityMeasure (P.prod μ)
  refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_forall_norm_le
    ((abs_nonneg _).trans (hδ ω₀ a₀)) fun ω => (Real.norm_eq_abs _).trans_le ?_)
  exact abs_log_integral_exp_sub_le (integrable_exp_section hE₁ hB₁ ω)
    (integrable_exp_section hE₂ hB₂ ω) (ae_of_all _ (hδ ω))

end Variational

section Perturbation

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

/-- **Perturbation of an expected Gibbs average.**  If the energies satisfy
`|E₁ - E₂| ≤ δ`, `E₂` is bounded above and `|Y| ≤ M`, then the expected Gibbs averages of `Y`
differ by at most `M (exp (2δ) - 1)`. -/
theorem abs_integral_integral_tilted_sub_le {E₁ E₂ Y : Ω → α → ℝ}
    (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2) (hE₂ : Measurable fun p : Ω × α => E₂ p.1 p.2)
    (hY : Measurable fun p : Ω × α => Y p.1 p.2) {B : ℝ} (hB : ∀ ω a, E₂ ω a ≤ B) {δ M : ℝ}
    (hδ : ∀ ω a, |E₁ ω a - E₂ ω a| ≤ δ) (hM : ∀ ω a, |Y ω a| ≤ M) :
    |∫ ω, ∫ a, Y ω a ∂(μ.tilted (E₁ ω)) ∂P - ∫ ω, ∫ a, Y ω a ∂(μ.tilted (E₂ ω)) ∂P| ≤
      M * (Real.exp (2 * δ) - 1) := by
  rw [← integral_sub (integrable_integral_tilted_of_abs_le hE₁ hY hM)
    (integrable_integral_tilted_of_abs_le hE₂ hY hM)]
  obtain ⟨⟨ω₀, a₀⟩⟩ : Nonempty (Ω × α) := nonempty_of_isProbabilityMeasure (P.prod μ)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ ω₀ a₀)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω₀ a₀)
  refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_forall_norm_le
    (mul_nonneg hM0 (sub_nonneg.2 (Real.one_le_exp (by positivity)))) fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_integral_tilted_sub_integral_tilted_le (hE₁.comp measurable_prodMk_left)
    (hE₂.comp measurable_prodMk_left) (integrable_exp_of_ae_le
      (hE₂.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hB ω)))
    (hY.comp measurable_prodMk_left).aestronglyMeasurable (hδ ω) (hM ω)

end Perturbation

end MeasureTheory
