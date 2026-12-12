/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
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

/-- **Average of a log partition function with a fresh field against its reference.** Let
`μ.tilted (E ω)` be probability Gibbs laws on `α` depending measurably on a probability
environment `ω ∼ P`, `ρ` and `ν` probability laws of a quenched variable `z` and an annealed
variable `ξ`, `F ω a z ξ` and `G z ξ` jointly measurable fields bounded by `B`. If the Gibbs
first moment `𝔼_ω ⟨|F ω · z ξ - G z ξ|⟩_ω` is at most `S` for every `(z, ξ)`, then
`|𝔼_ω 𝔼_z log 𝔼_ξ ⟨exp F⟩_ω - 𝔼_z log 𝔼_ξ exp G| ≤ exp (2 B) S`. The bound is
`abs_log_integral_integral_exp_sub_log_integral_exp_le` followed by
`integral_integral_integral_tilted_comm`. -/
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
  have hB : 0 ≤ B := by
    obtain ⟨z⟩ : Nonempty Z := ρ.nonempty_of_neZero
    obtain ⟨ξ⟩ : Nonempty Ξ := ν.nonempty_of_neZero
    exact (abs_nonneg _).trans (hGb z ξ)
  have hrearr : Measurable fun p : (Ω × α) × (Z × Ξ) => (((p.1.1, p.1.2), p.2.1), p.2.2) := by
    fun_prop
  have hF' : Measurable fun p : (Ω × α) × (Z × Ξ) => F p.1.1 p.1.2 p.2.1 p.2.2 := hF.comp hrearr
  have hG' : Measurable fun p : (Ω × α) × (Z × Ξ) => G p.2.1 p.2.2 := hG.comp measurable_snd
  have hgm : Measurable fun p : (Ω × α) × (Z × Ξ) =>
      |F p.1.1 p.1.2 p.2.1 p.2.2 - G p.2.1 p.2.2| := (hF'.sub hG').norm
  -- measurability of the Gibbs averages of jointly measurable fields
  have hmeas : ∀ W : Ω → α → Z → Ξ → ℝ,
      (Measurable fun p : ((Ω × α) × Z) × Ξ => W p.1.1.1 p.1.1.2 p.1.2 p.2) →
      Measurable fun q : Ω × Z => ∫ a, ∫ ξ, W q.1 a q.2 ξ ∂ν ∂(μ.tilted (E q.1)) := by
    intro W hW
    have hr : Measurable fun p : ((Ω × Z) × α) × Ξ => (((p.1.1.1, p.1.2), p.1.1.2), p.2) := by
      fun_prop
    have hW' : Measurable fun p : ((Ω × Z) × α) × Ξ => W p.1.1.1 p.1.2 p.1.1.2 p.2 := hW.comp hr
    have hY : Measurable fun p : (Ω × Z) × α => ∫ ξ, W p.1.1 p.2 p.1.2 ξ ∂ν :=
      hW'.stronglyMeasurable.integral_prod_right'.measurable
    have hE' : Measurable fun p : (Ω × Z) × α => E p.1.1 p.2 :=
      hE.comp (measurable_fst.fst.prodMk measurable_snd)
    exact measurable_integral_tilted_dep (μ := μ) (e := fun (q : Ω × Z) a => E q.1 a)
      (Y := fun (q : Ω × Z) a => ∫ ξ, W q.1 a q.2 ξ ∂ν) hE' hY
  obtain ⟨A, hA⟩ : ∃ A : Ω → Z → ℝ, ∀ ω z, A ω z =
      Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂(μ.tilted (E ω)) ∂ν) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Z → ℝ, ∀ z, L z = Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Ω → Z → ℝ, ∀ ω z,
      K ω z = ∫ a, ∫ ξ, |F ω a z ξ - G z ξ| ∂ν ∂(μ.tilted (E ω)) := ⟨_, fun _ _ => rfl⟩
  simp only [← hA, ← hL]
  have hFs (ω : Ω) (z : Z) : Measurable fun p : α × Ξ => F ω p.1 z p.2 :=
    hF.comp (by fun_prop : Measurable fun p : α × Ξ => (((ω, p.1), z), p.2))
  have hGs (z : Z) : Measurable fun ξ => G z ξ := hG.comp (measurable_const.prodMk measurable_id)
  -- the log partition functions are bounded by `B`
  have hAb (ω : Ω) (z : Z) : |A ω z| ≤ B := by
    have := hprob ω
    have hi : Integrable (fun x : α × Ξ => Real.exp (F ω x.1 z x.2)) ((μ.tilted (E ω)).prod ν) :=
      integrable_exp_of_ae_le (hFs ω z).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    rw [hA, ← integral_prod_symm _ hi]
    exact abs_log_integral_exp_le_of_ae_abs_le (hFs ω z).aemeasurable
      (ae_of_all _ fun x => hFb _ _ _ _)
  have hLb (z : Z) : |L z| ≤ B := by
    rw [hL]
    exact abs_log_integral_exp_le_of_ae_abs_le (hGs z).aemeasurable (ae_of_all _ fun ξ => hGb _ _)
  have hKb (ω : Ω) (z : Z) : 0 ≤ K ω z ∧ K ω z ≤ B + B := by
    have := hprob ω
    have hb (a : α) (ξ : Ξ) : |F ω a z ξ - G z ξ| ≤ B + B :=
      (abs_sub _ _).trans (add_le_add (hFb _ _ _ _) (hGb _ _))
    have hbs (a : α) : ∫ ξ, |F ω a z ξ - G z ξ| ∂ν ≤ B + B := by
      simpa using integral_mono_of_nonneg (μ := ν) (f := fun ξ => |F ω a z ξ - G z ξ|)
        (g := fun _ => B + B) (ae_of_all _ fun ξ => abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun ξ => hb a ξ)
    rw [hK]
    refine ⟨integral_nonneg fun a => integral_nonneg fun ξ => abs_nonneg _, ?_⟩
    simpa using integral_mono_of_nonneg (μ := μ.tilted (E ω))
      (f := fun a => ∫ ξ, |F ω a z ξ - G z ξ| ∂ν) (g := fun _ => B + B)
      (ae_of_all _ fun a => integral_nonneg fun ξ => abs_nonneg _) (integrable_const _)
      (ae_of_all _ hbs)
  -- measurability
  have hAeq (ω : Ω) (z : Z) : A ω z =
      Real.log (∫ a, ∫ ξ, Real.exp (F ω a z ξ) ∂ν ∂(μ.tilted (E ω))) := by
    have := hprob ω
    have hi : Integrable (fun x : Ξ × α => Real.exp (F ω x.2 z x.1)) (ν.prod (μ.tilted (E ω))) :=
      integrable_exp_of_ae_le ((hFs ω z).comp measurable_swap).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    rw [hA, integral_integral_swap (f := fun ξ a => Real.exp (F ω a z ξ)) hi]
  have hAm : Measurable fun q : Ω × Z => A q.1 q.2 := by
    simp only [hAeq]
    exact Real.measurable_log.comp (hmeas (fun ω a z ξ => Real.exp (F ω a z ξ)) hF.exp)
  have hLm : Measurable L := by
    rw [show L = fun z => Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) from funext hL]
    exact Real.measurable_log.comp
      (hG.exp.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hKm : Measurable fun q : Ω × Z => K q.1 q.2 := by
    simp only [hK]
    refine hmeas (fun ω a z ξ => |F ω a z ξ - G z ξ|) ?_
    exact hgm.comp (by fun_prop : Measurable fun p : ((Ω × α) × Z) × Ξ =>
      ((p.1.1.1, p.1.1.2), (p.1.2, p.2)))
  -- the pointwise comparison of log partition functions
  have hpt (ω : Ω) (z : Z) : |A ω z - L z| ≤ Real.exp (2 * B) * K ω z := by
    have := hprob ω
    rw [hA, hL, hK]
    exact abs_log_integral_integral_exp_sub_log_integral_exp_le (μ := μ.tilted (E ω)) (ν := ν)
      (F := fun a ξ => F ω a z ξ) (G := fun ξ => G z ξ) (hFs ω z) (hGs z)
      (fun a ξ => hFb _ _ _ _) (fun ξ => hGb _ _)
  -- integrability
  have hAi (ω : Ω) : Integrable (A ω) ρ :=
    integrable_of_measurable_bound (hAm.comp (measurable_const.prodMk measurable_id)) (hAb ω)
  have hLi : Integrable L ρ := integrable_of_measurable_bound hLm hLb
  have hKi (ω : Ω) : Integrable (K ω) ρ :=
    integrable_of_measurable_bound (G := K ω) (M := B + B)
      (hKm.comp (measurable_const.prodMk measurable_id)) fun z => by
        rw [abs_of_nonneg (hKb ω z).1]
        exact (hKb ω z).2
  have hAIm : Measurable fun ω => ∫ z, A ω z ∂ρ :=
    hAm.stronglyMeasurable.integral_prod_right'.measurable
  have hkm : Measurable fun ω => ∫ z, K ω z ∂ρ :=
    hKm.stronglyMeasurable.integral_prod_right'.measurable
  have hkb (ω : Ω) : 0 ≤ ∫ z, K ω z ∂ρ ∧ ∫ z, K ω z ∂ρ ≤ B + B := by
    refine ⟨integral_nonneg fun z => (hKb ω z).1, ?_⟩
    simpa using integral_mono_of_nonneg (μ := ρ) (f := K ω) (g := fun _ => B + B)
      (ae_of_all _ fun z => (hKb ω z).1) (integrable_const _)
      (ae_of_all _ fun z => (hKb ω z).2)
  have hAIi : Integrable (fun ω => ∫ z, A ω z ∂ρ) P :=
    integrable_of_measurable_bound hAIm fun ω => abs_integral_le_of_forall_abs_le ρ (hAb ω)
  have hkI : Integrable (fun ω => ∫ z, K ω z ∂ρ) P :=
    integrable_of_measurable_bound (M := B + B) hkm fun ω => by
      rw [abs_of_nonneg (hkb ω).1]
      exact (hkb ω).2
  have e1 : (∫ ω, ∫ z, A ω z ∂ρ ∂P) - ∫ z, L z ∂ρ =
      ∫ ω, ((∫ z, A ω z ∂ρ) - ∫ z, L z ∂ρ) ∂P := by
    rw [integral_sub hAIi (integrable_const _), integral_const]
    simp
  have hlev (ω : Ω) : ‖(∫ z, A ω z ∂ρ) - ∫ z, L z ∂ρ‖ ≤
      Real.exp (2 * B) * ∫ z, K ω z ∂ρ := by
    rw [← integral_sub (hAi ω) hLi, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hKi ω).const_mul _) (ae_of_all _ fun z => hpt ω z)
  have hsum : (∫ ω, ∫ z, K ω z ∂ρ ∂P) ≤ S := by
    obtain ⟨g, hg⟩ : ∃ g : Ω → α → Z × Ξ → ℝ,
        ∀ ω a t, g ω a t = |F ω a t.1 t.2 - G t.1 t.2| := ⟨_, fun _ _ _ => rfl⟩
    have hgm' : Measurable fun p : (Ω × α) × (Z × Ξ) => g p.1.1 p.1.2 p.2 := by
      simp only [hg]
      exact hgm
    have hg0 (ω a t) : 0 ≤ g ω a t := by
      rw [hg]
      exact abs_nonneg _
    have hgC (ω a t) : g ω a t ≤ B + B := by
      rw [hg]
      exact (abs_sub _ _).trans (add_le_add (hFb _ _ _ _) (hGb _ _))
    have hper (ω : Ω) : ∫ z, K ω z ∂ρ = ∫ a, ∫ t, g ω a t ∂(ρ.prod ν) ∂(μ.tilted (E ω)) := by
      have := hprob ω
      have hgω : Measurable fun p : α × (Z × Ξ) => g ω p.1 p.2 :=
        hgm'.comp (by fun_prop : Measurable fun p : α × (Z × Ξ) => ((ω, p.1), p.2))
      have hHm : Measurable fun p : Z × α => ∫ ξ, g ω p.2 (p.1, ξ) ∂ν :=
        (hgω.comp (by fun_prop : Measurable fun p : (Z × α) × Ξ => (p.1.2, (p.1.1, p.2)))
          ).stronglyMeasurable.integral_prod_right'.measurable
      have hHb (p : Z × α) : |∫ ξ, g ω p.2 (p.1, ξ) ∂ν| ≤ B + B := by
        rw [abs_of_nonneg (integral_nonneg fun ξ => hg0 _ _ _)]
        simpa using integral_mono_of_nonneg (μ := ν) (f := fun ξ => g ω p.2 (p.1, ξ))
          (g := fun _ => B + B) (ae_of_all _ fun ξ => hg0 _ _ _) (integrable_const _)
          (ae_of_all _ fun ξ => hgC _ _ _)
      have hKH (z : Z) : K ω z = ∫ a, ∫ ξ, g ω a (z, ξ) ∂ν ∂(μ.tilted (E ω)) := by
        simp only [hK, hg]
      have hi : Integrable (fun p : Z × α => ∫ ξ, g ω p.2 (p.1, ξ) ∂ν)
          (ρ.prod (μ.tilted (E ω))) := integrable_of_measurable_bound hHm hHb
      simp_rw [hKH]
      rw [integral_integral_swap (f := fun z a => ∫ ξ, g ω a (z, ξ) ∂ν) hi]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      refine (integral_prod _ ?_).symm
      exact integrable_of_measurable_bound (hgω.comp (measurable_const.prodMk measurable_id))
        (M := B + B) fun t => by
          rw [abs_of_nonneg (hg0 _ _ _)]
          exact hgC _ _ _
    simp_rw [hper]
    rw [integral_integral_integral_tilted_comm (ρ := ρ.prod ν) hE hprob hgm'
      fun ω a t => (abs_of_nonneg (hg0 ω a t)).trans_le (hgC ω a t)]
    have hle := integral_mono_of_nonneg (μ := ρ.prod ν)
      (f := fun t : Z × Ξ => ∫ ω, ∫ a, g ω a t ∂(μ.tilted (E ω)) ∂P) (g := fun _ => S)
      (ae_of_all _ fun t => integral_nonneg fun ω => integral_nonneg fun a => hg0 _ _ _)
      (integrable_const S) (ae_of_all _ fun t => by simpa only [hg] using hS t.1 t.2)
    simpa using hle
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hkI.const_mul _) (ae_of_all _ hlev)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end MeasureTheory
