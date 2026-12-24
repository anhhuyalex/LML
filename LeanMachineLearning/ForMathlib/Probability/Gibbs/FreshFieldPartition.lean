/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedFreshCoordinate

/-!
# Environment average of a log partition function with a fresh field

* `MeasureTheory.abs_integral_integral_log_sub_le`: if `F ω a z ξ` is a field bounded by `B` and
  `G z ξ` another one, then
  `|𝔼_ω 𝔼_z log 𝔼_ξ ⟨exp F⟩_ω - 𝔼_z log 𝔼_ξ exp G| ≤ exp (2 B) S`, where `S` bounds the
  environment-averaged Gibbs first moment `𝔼_ω ⟨|F - G|⟩_ω` for every `(z, ξ)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α Z Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Z]
  [MeasurableSpace Ξ]

/-- The log partition function `log 𝔼_ξ ⟨exp F(ω, ·, z, ξ)⟩_ω` of a jointly measurable field bounded
by `B` is jointly measurable in `(ω, z)` and bounded by `B`. -/
theorem measurable_and_abs_log_integral_integral_exp_tilted_le {μ : Measure α} {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {F : Ω → α → Z → Ξ → ℝ}
    (hF : Measurable fun p : ((Ω × α) × Z) × Ξ => F p.1.1.1 p.1.1.2 p.1.2 p.2) {B : ℝ}
    (hFb : ∀ ω a z ξ, |F ω a z ξ| ≤ B) :
    (Measurable fun q : Ω × Z =>
      Real.log (∫ ξ, ∫ a, Real.exp (F q.1 a q.2 ξ) ∂(μ.tilted (E q.1)) ∂ν)) ∧
      ∀ ω z, |Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂(μ.tilted (E ω)) ∂ν)| ≤ B := by
  refine ⟨?_, fun ω z => ?_⟩
  · have h := measurable_integral_tilted_dep (μ := μ)
      (e := fun (q : (Ω × Z) × Ξ) a => E q.1.1 a)
      (Y := fun (q : (Ω × Z) × Ξ) a => Real.exp (F q.1.1 a q.1.2 q.2))
      (hE.comp (by fun_prop : Measurable fun p : ((Ω × Z) × Ξ) × α => (p.1.1.1, p.2)))
      (hF.exp.comp (by fun_prop :
        Measurable fun p : ((Ω × Z) × Ξ) × α => (((p.1.1.1, p.2), p.1.1.2), p.1.2)))
    exact Real.measurable_log.comp h.stronglyMeasurable.integral_prod_right'.measurable
  · have hFm : Measurable fun p : α × Ξ => F ω p.1 z p.2 :=
      hF.comp (by fun_prop : Measurable fun p : α × Ξ => (((ω, p.1), z), p.2))
    have hi : Integrable (fun x : α × Ξ => Real.exp (F ω x.1 z x.2)) ((μ.tilted (E ω)).prod ν) :=
      integrable_exp_of_ae_le hFm.aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    rw [← integral_prod_symm _ hi]
    exact abs_log_integral_exp_le_of_ae_abs_le hFm.aemeasurable
      (ae_of_all _ fun x => hFb _ _ _ _)

/-- **Average of a log partition function with a fresh field against its reference.** Let
`μ.tilted (E ω)` be probability Gibbs laws on `α` depending measurably on a probability
environment `ω ∼ P`, `ρ` and `ν` probability laws of a quenched variable `z` and an annealed
variable `ξ`, `F ω a z ξ` and `G z ξ` jointly measurable fields bounded by `B`. If the Gibbs
first moment `𝔼_ω ⟨|F ω · z ξ - G z ξ|⟩_ω` is at most `S` for every `(z, ξ)`, then
`|𝔼_ω 𝔼_z log 𝔼_ξ ⟨exp F⟩_ω - 𝔼_z log 𝔼_ξ exp G| ≤ exp (2 B) S`. The bound holds for the
average over `ω` at every fixed `z`: it is `abs_log_integral_integral_exp_sub_log_integral_exp_le`
followed by `integral_integral_integral_tilted_comm`. -/
theorem abs_integral_integral_log_sub_le {μ : Measure α} {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Measure Z} [IsProbabilityMeasure ρ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {F : Ω → α → Z → Ξ → ℝ} {G : Z → Ξ → ℝ}
    (hF : Measurable fun p : ((Ω × α) × Z) × Ξ => F p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hG : Measurable fun p : Z × Ξ => G p.1 p.2) {B : ℝ}
    (hFb : ∀ ω a z ξ, |F ω a z ξ| ≤ B) (hGb : ∀ z ξ, |G z ξ| ≤ B) {S : ℝ}
    (hS : ∀ z ξ, ∫ ω, ∫ a, |F ω a z ξ - G z ξ| ∂(μ.tilted (E ω)) ∂P ≤ S) :
    |(∫ ω, ∫ z, Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂(μ.tilted (E ω)) ∂ν) ∂ρ ∂P) -
      ∫ z, Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) ∂ρ| ≤ Real.exp (2 * B) * S := by
  have hFz (z : Z) : Measurable fun p : (Ω × α) × Ξ => F p.1.1 p.1.2 z p.2 :=
    hF.comp (by fun_prop : Measurable fun p : (Ω × α) × Ξ => ((p.1, z), p.2))
  have hFs (ω : Ω) (z : Z) : Measurable fun p : α × Ξ => F ω p.1 z p.2 :=
    (hFz z).comp (by fun_prop : Measurable fun p : α × Ξ => ((ω, p.1), p.2))
  have hGs (z : Z) : Measurable (G z) := hG.comp measurable_prodMk_left
  have hdb (ω a z ξ) : |(|F ω a z ξ - G z ξ|)| ≤ B + B := by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hFb _ _ _ _) (hGb _ _))
  -- the log partition functions `A` of `F` and `L` of `G` are bounded and measurable
  obtain ⟨A, hA⟩ : ∃ A : Ω → Z → ℝ, ∀ ω z, A ω z =
      Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂(μ.tilted (E ω)) ∂ν) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Z → ℝ, ∀ z, L z = Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hAm, hAb⟩ : (Measurable fun q : Ω × Z => A q.1 q.2) ∧ ∀ ω z, |A ω z| ≤ B := by
    simpa only [hA] using measurable_and_abs_log_integral_integral_exp_tilted_le (ν := ν) hE hprob
      hF hFb
  have hLi : Integrable L ρ := by
    refine integrable_of_measurable_bound (M := B) ?_ fun z => ?_
    · rw [show L = fun z => Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) from funext hL]
      exact Real.measurable_log.comp
        (hG.exp.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    · rw [hL]
      exact abs_log_integral_exp_le_of_ae_abs_le (hGs z).aemeasurable (ae_of_all _ (hGb z))
  have hAi : Integrable (fun q : Ω × Z => A q.1 q.2) (P.prod ρ) :=
    integrable_of_measurable_bound hAm fun q => hAb q.1 q.2
  simp only [← hA, ← hL]
  -- average over `ω` first, for a fixed `z`
  rw [integral_integral_swap (f := A) hAi, ← integral_sub hAi.integral_prod_right hLi]
  refine abs_integral_le_of_forall_abs_le ρ fun z => ?_
  have hAz : Integrable (fun ω => A ω z) P :=
    integrable_of_measurable_bound (hAm.comp measurable_prodMk_right) fun ω => hAb ω z
  have hD : Measurable fun p : (Ω × α) × Ξ => |F p.1.1 p.1.2 z p.2 - G z p.2| :=
    ((hFz z).sub ((hGs z).comp measurable_snd)).norm
  have hKi : Integrable (fun ω => ∫ a, ∫ ξ, |F ω a z ξ - G z ξ| ∂ν ∂(μ.tilted (E ω))) P := by
    refine integrable_of_measurable_bound (measurable_integral_tilted_dep hE
      (Y := fun ω a => ∫ ξ, |F ω a z ξ - G z ξ| ∂ν)
      (hD.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable) (M := B + B) fun ω => ?_
    have := hprob ω
    exact abs_integral_le_of_forall_abs_le _ fun a =>
      abs_integral_le_of_forall_abs_le _ fun ξ => hdb ω a z ξ
  have hpt (ω : Ω) : |A ω z - L z| ≤
      Real.exp (2 * B) * ∫ a, ∫ ξ, |F ω a z ξ - G z ξ| ∂ν ∂(μ.tilted (E ω)) := by
    rw [hA, hL]
    exact abs_log_integral_integral_exp_sub_log_integral_exp_le (μ := μ.tilted (E ω)) (ν := ν)
      (F := fun a ξ => F ω a z ξ) (hFs ω z) (hGs z) (fun a ξ => hFb _ _ _ _) (hGb z)
  have hsub : (∫ ω, A ω z ∂P) - L z = ∫ ω, (A ω z - L z) ∂P := by
    rw [integral_sub hAz (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsub]
  refine (abs_integral_le_const_mul_integral P hKi (ae_of_all _ hpt)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [integral_integral_integral_tilted_comm (g := fun ω a ξ => |F ω a z ξ - G z ξ|) hE hprob hD
    fun ω a ξ => hdb ω a z ξ]
  refine (le_abs_self _).trans (abs_integral_le_of_forall_abs_le ν fun ξ => ?_)
  rw [abs_of_nonneg (integral_nonneg fun ω => integral_nonneg fun a => abs_nonneg _)]
  exact hS z ξ

end MeasureTheory
