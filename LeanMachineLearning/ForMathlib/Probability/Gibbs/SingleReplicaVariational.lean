/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp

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

/-- For an energy with `|E| ≤ B` and a probability measure `μ`, the normalized Gibbs density lies
in `[0, exp (2 B)]`. -/
theorem tilted_density_mem_Icc [IsProbabilityMeasure μ]
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {B : ℝ} (hB : ∀ ω a, |E ω a| ≤ B) (ω : Ω)
    (a : α) : Real.exp (E ω a) / ∫ a, Real.exp (E ω a) ∂μ ∈ Set.Icc 0 (Real.exp (2 * B)) := by
  have hlow : Real.exp (-B) ≤ ∫ a, Real.exp (E ω a) ∂μ := by
    have hm : Measurable (E ω) := hE.comp measurable_prodMk_left
    have hi : Integrable (fun a => Real.exp (E ω a)) μ :=
      Integrable.of_bound hm.exp.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hB ω a)))
    simpa using integral_mono (integrable_const _) hi fun a =>
      Real.exp_le_exp.2 (neg_le_of_abs_le (hB ω a))
  have hpos : 0 < ∫ a, Real.exp (E ω a) ∂μ := (Real.exp_pos _).trans_le hlow
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpos]
  calc Real.exp (E ω a) ≤ Real.exp B := Real.exp_le_exp.2 (le_of_abs_le (hB ω a))
    _ = Real.exp (2 * B) * Real.exp (-B) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr

/-- A bounded observable times the normalized Gibbs density of a bounded energy is integrable on
`P ⊗ μ`. -/
theorem integrable_tilted_density_smul [IsFiniteMeasure P] [IsProbabilityMeasure μ] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {B : ℝ} (hB : ∀ ω a, |E ω a| ≤ B) {Y : Ω → α → V}
    (hY : AEStronglyMeasurable (fun p : Ω × α => Y p.1 p.2) (P.prod μ)) {C : ℝ}
    (hYC : ∀ ω a, ‖Y ω a‖ ≤ C) :
    Integrable (fun p : Ω × α =>
      (Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ) • Y p.1 p.2) (P.prod μ) :=
  Integrable.of_bound ((measurable_tilted_density hE).aestronglyMeasurable.smul hY)
    (Real.exp (2 * B) * C) (ae_of_all _ fun p => by
      obtain ⟨h0, h1⟩ := tilted_density_mem_Icc (μ := μ) hE hB p.1 p.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul h1 (hYC p.1 p.2) (norm_nonneg _) (Real.exp_pos _).le)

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
  set ρ := fun p : Ω × α => Real.exp (E p.1 p.2) / ∫ a, Real.exp (E p.1 a) ∂μ
  set ρ' := fun p : Ω' × α' => Real.exp (E' p.1 p.2) / ∫ a, Real.exp (E' p.1 a) ∂μ'
  have hρ : Measurable ρ := measurable_tilted_density hE
  have hρ' : Measurable ρ' := measurable_tilted_density hE'
  have hρb : ∀ p, ρ p ∈ Set.Icc 0 (Real.exp (2 * B)) := fun p =>
    tilted_density_mem_Icc hE hB p.1 p.2
  have hρb' : ∀ p, ρ' p ∈ Set.Icc 0 (Real.exp (2 * B)) := fun p =>
    tilted_density_mem_Icc hE' hB' p.1 p.2
  have hKs : ∀ p, Measurable (K p) := fun p => hK.comp measurable_prodMk_left
  have hKs' : ∀ p', Measurable fun p => K p p' := fun p' => hK.comp measurable_prodMk_right
  have hin : ∀ p, ∫ ω', ∫ a', K p (ω', a') ∂(μ'.tilted (E' ω')) ∂P' =
      ∫ p', ρ' p' • K p p' ∂(P'.prod μ') := fun p =>
    integral_integral_tilted_eq_integral_prod_smul (integrable_tilted_density_smul hE' hB'
      (Y := fun ω' a' => K p (ω', a')) (hKs p).aestronglyMeasurable (C := C)
      fun ω' a' => (Real.norm_eq_abs _).trans_le (hKC _ _))
  have hin' : ∀ p', ∫ ω, ∫ a, K (ω, a) p' ∂(μ.tilted (E ω)) ∂P =
      ∫ p, ρ p • K p p' ∂(P.prod μ) := fun p' =>
    integral_integral_tilted_eq_integral_prod_smul (integrable_tilted_density_smul hE hB
      (Y := fun ω a => K (ω, a) p') (hKs' p').aestronglyMeasurable (C := C)
      fun ω a => (Real.norm_eq_abs _).trans_le (hKC _ _))
  have hFm : Measurable fun p => ∫ p', ρ' p' • K p p' ∂(P'.prod μ') :=
    ((hρ'.comp measurable_snd).smul hK).stronglyMeasurable.integral_prod_right'.measurable
  have hGm : Measurable fun p' => ∫ p, ρ p • K p p' ∂(P.prod μ) :=
    ((hρ.comp measurable_fst).smul hK).stronglyMeasurable.integral_prod_left'.measurable
  have hdk : ∀ p p', ‖ρ p • K p p'‖ ≤ Real.exp (2 * B) * C := fun p p' => by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρb p).1]
    exact mul_le_mul (hρb p).2 (hKC p p') (abs_nonneg _) (Real.exp_pos _).le
  have hdk' : ∀ p p', ‖ρ' p' • K p p'‖ ≤ Real.exp (2 * B) * C := fun p p' => by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρb' p').1]
    exact mul_le_mul (hρb' p').2 (hKC p p') (abs_nonneg _) (Real.exp_pos _).le
  have hint : Integrable (Function.uncurry fun p p' => ρ p • ρ' p' • K p p')
      ((P.prod μ).prod (P'.prod μ')) := by
    refine Integrable.of_bound (((hρ.comp measurable_fst).smul
      ((hρ'.comp measurable_snd).smul hK)).aestronglyMeasurable)
      (Real.exp (2 * B) * (Real.exp (2 * B) * C)) (ae_of_all _ fun q => ?_)
    change ‖ρ q.1 • ρ' q.2 • K q.1 q.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρb q.1).1]
    exact mul_le_mul (hρb q.1).2 (hdk' q.1 q.2) (norm_nonneg _) (Real.exp_pos _).le
  rw [integral_integral_tilted_eq_integral_prod_smul (P := P) (μ := μ)
    (Y := fun ω a => ∫ ω', ∫ a', K (ω, a) (ω', a') ∂(μ'.tilted (E' ω')) ∂P')
    (by
      simp only [hin]
      exact integrable_tilted_density_smul hE hB hFm.aestronglyMeasurable fun ω a =>
        norm_integral_le_of_norm_le_const (ae_of_all _ fun p' => hdk' (ω, a) p'))]
  rw [integral_integral_tilted_eq_integral_prod_smul (P := P') (μ := μ')
    (Y := fun ω' a' => ∫ ω, ∫ a, K (ω, a) (ω', a') ∂(μ.tilted (E ω)) ∂P)
    (by
      simp only [hin']
      exact integrable_tilted_density_smul hE' hB' hGm.aestronglyMeasurable fun ω' a' =>
        norm_integral_le_of_norm_le_const (ae_of_all _ fun p => hdk p (ω', a')))]
  simp only [hin, hin', ← integral_smul]
  exact integral_integral_swap hint |>.trans (by
    congr 1; ext p'; congr 1; ext p; rw [smul_comm])

section Variational

variable [IsProbabilityMeasure μ]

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
    have hexp {H : Ω → α → ℝ} (hH : Measurable fun p : Ω × α => H p.1 p.2)
        (hHB : ∀ ω a, |H ω a| ≤ B) (ω : Ω) : Integrable (fun a => Real.exp (H ω a)) μ :=
      integrable_exp_of_ae_le (hH.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun a => le_of_abs_le (hHB ω a))
    rw [← integral_sub (integrable_log_integral_exp_of_abs_le hF hFB)
      (integrable_log_integral_exp_of_abs_le hG hGB)]
    refine integral_mono (integrable_integral_tilted_of_abs_le hG (hF.sub hG)
      (M := B + B) fun ω a => (abs_sub _ _).trans (add_le_add (hFB ω a) (hGB ω a)))
      ((integrable_log_integral_exp_of_abs_le hF hFB).sub
        (integrable_log_integral_exp_of_abs_le hG hGB)) fun ω => ?_
    have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (μ := μ)
      (e := G ω) (a := fun a => F ω a - G ω a) (hexp hG hGB ω)
      (by simpa only [add_sub_cancel] using hexp hF hFB ω)
      (have := isProbabilityMeasure_tilted (hexp hG hGB ω)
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
  have hexp {H : Ω → α → ℝ} (hH : Measurable fun p : Ω × α => H p.1 p.2)
      (hHB : ∀ ω a, |H ω a| ≤ B) (ω : Ω) : Integrable (fun a => Real.exp (H ω a)) μ :=
    integrable_exp_of_ae_le (hH.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun a => le_of_abs_le (hHB ω a))
  refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_forall_norm_le
    ((abs_nonneg _).trans (hδ ω₀ a₀)) fun ω => (Real.norm_eq_abs _).trans_le ?_)
  exact abs_log_integral_exp_sub_le (hexp hE₁ hB₁ ω) (hexp hE₂ hB₂ ω) (ae_of_all _ (hδ ω))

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
