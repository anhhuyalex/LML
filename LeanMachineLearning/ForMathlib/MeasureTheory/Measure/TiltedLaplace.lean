/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LaplaceLogLimit

/-!
# Ratio limit for Laplace integrals and Boltzmann measures

Let `(X, μ)` be a topological measure space, `f : X → ℝ` measurable, and `g : X → E` valued in a
real normed space `E`. If `x₀` lies in the support of `μ`, `f` and `g` are continuous at `x₀`,
`f ≤ f x₀` almost everywhere, `f` is well-separated at `x₀` (every neighbourhood `U` of `x₀` has a
uniform gap `δ > 0` with `f ≤ f x₀ - δ` a.e. outside `U`), and both `exp (β₀ f)` and
`exp (β₀ f) • g` are integrable for some `β₀`, then the tilted average of `g` converges to `g x₀`:
`∫ g d(μ.tilted (β f)) → g x₀`, and equivalently
`(∫ exp (β f) • g dμ) / (∫ exp (β f) dμ) → g x₀` as `β → ∞`.

In particular, on a compact set `K` with a continuous function `f` having a unique maximizer `x₀`,
the well-separation property holds automatically, giving the classical Laplace ratio limit (1.13) on
compact intervals `[a, b]` (Krzakala--Zdeborova, Chapter 1, Section 1.2.2) without differentiability
of `f`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

section CompactSeparation

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x₀ : X}

/-- On a compact set `K`, a continuous function `f` with a unique maximizer `x₀` is uniformly
separated below `f x₀` outside every neighbourhood `U` of `x₀`. -/
theorem exists_pos_forall_le_sub_of_isCompact {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hmax : IsMaxOn f K x₀)
    (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    ∃ δ > 0, ∀ x ∈ K, x ∉ U → f x ≤ f x₀ - δ := by
  obtain ⟨V, hVU, hVopen, hx₀V⟩ := mem_nhds_iff.1 hU
  set C : Set X := K \ V
  have hC : IsCompact C := hK.inter_right hVopen.isClosed_compl
  by_cases hne : C.Nonempty
  · obtain ⟨y, hy, hymax⟩ := hC.exists_isMaxOn hne (hf.mono sdiff_subset)
    have hlt : f y < f x₀ := lt_of_le_of_ne (hmax hy.1) fun heq =>
      hy.2 (huniq y hy.1 heq ▸ hx₀V)
    refine ⟨f x₀ - f y, sub_pos.2 hlt, fun x hxK hxU => ?_⟩
    have hxC : x ∈ C := ⟨hxK, fun hxV => hxU (hVU hxV)⟩
    have hxy : f x ≤ f y := hymax hxC
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun x hxK hxU => ?_⟩
    exfalso
    have hxC : x ∈ C := ⟨hxK, fun hxV => hxU (hVU hxV)⟩
    rw [hne] at hxC
    exact hxC

/-- **Approximate maximizers converge to the unique maximizer.** Let `f` be continuous on a compact
set `K` with the unique maximizer `x₀`. If `u i ∈ K` and `f (u i) ≥ f x₀ - ε i` with `ε i → 0`, then
`u i → x₀`. -/
theorem IsCompact.tendsto_of_isMaxOn_of_le {ι : Type*} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hmax : IsMaxOn f K x₀) (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀)
    {l : Filter ι} {u : ι → X} {ε : ι → ℝ} (hu : ∀ᶠ i in l, u i ∈ K) (hε : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, f x₀ - ε i ≤ f (u i)) : Tendsto u l (𝓝 x₀) := fun U hU => by
  change ∀ᶠ i in l, u i ∈ U
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_le_sub_of_isCompact hK hf hmax huniq hU
  filter_upwards [hu, h, hε.eventually_lt_const hδ] with i h1 h2 h3
  by_contra h4
  linarith [hδU (u i) h1 h4]

/-- Measure-theoretic version of `exists_pos_forall_le_sub_of_isCompact` for a measure
concentrated on a compact set `K`. -/
theorem exists_pos_ae_le_sub_of_isCompact {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {f : X → ℝ} {x₀ : X} {K : Set X} (hμK : ∀ᵐ x ∂μ, x ∈ K)
    (hK : IsCompact K) (hf : ContinuousOn f K) (hmax : IsMaxOn f K x₀)
    (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le_sub_of_isCompact hK hf hmax huniq hU
  exact ⟨δ, hδ, hμK.mono fun x hxK hxU => h x hxK hxU⟩

end CompactSeparation

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {f : X → ℝ} {x₀ : X} {β₀ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : X → E}

omit [CompleteSpace E] in
/-- A point of continuity of `f` which is well separated from the rest (`f ≤ f x₀ - δ` a.e. off
every neighbourhood of `x₀`) is an almost everywhere maximum. -/
theorem ae_le_of_continuousAt_of_ae_separated (hf_cont : ContinuousAt f x₀)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ) :
    ∀ᵐ x ∂μ, f x ≤ f x₀ := by
  have h : ∀ n : ℕ, ∀ᵐ x ∂μ, f x < f x₀ + 1 / (n + 1) := fun n => by
    have hpos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨δ, hδ, hae⟩ := hsep {x | f x < f x₀ + 1 / (n + 1)}
      (hf_cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hpos)))
    filter_upwards [hae] with x hx
    by_contra hc
    have := hx hc
    linarith [not_lt.1 (show ¬ f x < f x₀ + 1 / (n + 1) from hc)]
  filter_upwards [ae_all_iff.2 h] with x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  linarith [hx n]

/-- **Laplace concentration of a Boltzmann measure at a well-separated maximizer.** Let `f` be
measurable, continuous at `x₀ ∈ μ.support`, well-separated outside every
neighbourhood of `x₀`, and `exp (β₀ f)` and `exp (β₀ f) • g` integrable for some `β₀`. If `g` is
a.e. strongly measurable and continuous at `x₀`, then `∫ g d(μ.tilted (β f)) → g x₀` as `β → ∞`. -/
theorem tendsto_integral_tilted_mul_atTop (hfm : Measurable f)
    (hgm : AEStronglyMeasurable g μ)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => Real.exp (β₀ * f x) • g x) μ) :
    Tendsto (fun β : ℝ => ∫ x, g x ∂(μ.tilted fun x => β * f x)) atTop (𝓝 (g x₀)) := by
  have hNeZero : NeZero μ := ⟨fun h => by simp [h] at hx₀⟩
  have hf_top := ae_le_of_continuousAt_of_ae_separated hf_cont hsep
  set d : X → ℝ := fun x => f x₀ - f x with hd_def
  have hdm : Measurable d := measurable_const.sub hfm
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ d x := hf_top.mono fun x hx => sub_nonneg.2 hx
  have hint_d0 : Integrable (fun x => Real.exp (-(β₀ * d x))) μ := by
    refine (hint_f.mul_const (Real.exp (-(β₀ * f x₀)))).congr (ae_of_all _ fun x => ?_)
    change Real.exp (β₀ * f x) * Real.exp (-(β₀ * f x₀)) = Real.exp (-(β₀ * d x))
    rw [← Real.exp_add]
    congr 1
    simp only [d]
    ring
  set β₁ : ℝ := max β₀ 0 with hβ₁_def
  have hβ₁_ge : β₀ ≤ β₁ := le_max_left _ _
  have hβ₁_nonneg : 0 ≤ β₁ := le_max_right _ _
  have hint_d1 : Integrable (fun x => Real.exp (-(β₁ * d x))) μ :=
    integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint_d0 hβ₁_ge
  have hint_dg1 : Integrable (fun x => Real.exp (-(β₁ * d x)) • g x) μ := by
    have hnorm : Integrable (fun x => Real.exp (-(β₀ * f x₀)) * ‖Real.exp (β₀ * f x) • g x‖) μ :=
      hint_g.norm.const_mul _
    refine hnorm.mono
      (((Real.measurable_exp.comp (measurable_const.mul hdm).neg).aestronglyMeasurable).smul hgm)
      ?_
    filter_upwards [hd0] with x hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
    have hle : Real.exp (-(β₁ * d x)) ≤ Real.exp (-(β₀ * f x₀)) * Real.exp (β₀ * f x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have heq : -(β₀ * f x₀) + β₀ * f x = -(β₀ * d x) := by simp only [hd_def]; ring
      rw [heq]
      nlinarith
    calc Real.exp (-(β₁ * d x)) * ‖g x‖
        ≤ (Real.exp (-(β₀ * f x₀)) * Real.exp (β₀ * f x)) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = Real.exp (-(β₀ * f x₀)) * ‖Real.exp (β₀ * f x) • g x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  have hint_f_ge : ∀ {β : ℝ}, β₀ ≤ β → Integrable (fun x => Real.exp (β * f x)) μ := by
    intro β hβ
    simpa using integrable_exp_neg_mul_of_le_of_ae_ge (E := fun x => -f x) (e₀ := -f x₀)
      hfm.neg.aemeasurable (hf_top.mono fun x hx => neg_le_neg hx) (by simpa using hint_f) hβ
  have hpos_d : ∀ ε > 0, 0 < μ {x | d x < ε} := fun ε hε => by
    have hset : {x | d x < ε} = {x | f x₀ - ε < f x} := by
      ext x
      simp [hd_def, sub_lt_comm]
    rw [hset]
    refine (Measure.mem_support_iff_forall x₀).1 hx₀ _ ?_
    exact hf_cont.eventually (lt_mem_nhds (by linarith : f x₀ - ε < f x₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hU : {x | ‖g x - g x₀‖ < ε'} ∈ 𝓝 x₀ :=
    Filter.mem_of_superset (hg_cont.eventually (Metric.ball_mem_nhds (g x₀) hε'))
      fun _ h => by simpa [dist_eq_norm] using h
  obtain ⟨δ, hδ0, hδ⟩ := hsep _ hU
  set S : Set X := {x | d x < δ}
  have hSm : MeasurableSet S := measurableSet_lt hdm measurable_const
  have hS_ae : ∀ᵐ x ∂μ, x ∈ S → ‖g x - g x₀‖ < ε' := hδ.mono fun x hx hxS => by
    by_contra hnot
    have := hx hnot
    change f x₀ - f x < δ at hxS
    linarith
  set T : Set X := {x | d x < δ / 2}
  have hTm : MeasurableSet T := measurableSet_lt hdm measurable_const
  have hTfin : μ T < ⊤ := measure_lt_top_sublevel hβ₁_nonneg hint_d1 (δ / 2)
  have hmT0 : 0 < μ.real T :=
    ENNReal.toReal_pos (hpos_d (δ / 2) (half_pos hδ0)).ne' hTfin.ne
  set C : ℝ := ∫ x, Real.exp (-(β₁ * d x)) * (‖g x‖ + ‖g x₀‖) ∂μ
  have hC_int : Integrable (fun x => Real.exp (-(β₁ * d x)) * (‖g x‖ + ‖g x₀‖)) μ := by
    have h1 : Integrable (fun x => Real.exp (-(β₁ * d x)) * ‖g x‖) μ := by
      simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using hint_dg1.norm
    have h2 : Integrable (fun x => Real.exp (-(β₁ * d x)) * ‖g x₀‖) μ :=
      hint_d1.mul_const _
    exact (h1.add h2).congr (ae_of_all _ fun x => by simp [mul_add])
  have hC_nonneg : 0 ≤ C :=
    integral_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  set K : ℝ := Real.exp (β₁ * δ) * C / μ.real T with hK
  have hKt : Tendsto (fun β : ℝ => K * Real.exp (-(β * (δ / 2)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => -(β * (δ / 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (half_pos hδ0))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K
  filter_upwards [hKt.eventually (gt_mem_nhds hε'), eventually_ge_atTop β₁] with β hβK hβ
  have hβ0 : β₀ ≤ β := hβ₁_ge.trans hβ
  have hZf : Integrable (fun x => Real.exp (β * f x)) μ := hint_f_ge hβ0
  have hZd : Integrable (fun x => Real.exp (-(β * d x))) μ :=
    integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint_d1 hβ
  have hZf_eq : ∀ x, Real.exp (β * f x) =
      Real.exp (β * f x₀) * Real.exp (-(β * d x)) := fun x => by
    rw [← Real.exp_add]; congr 1; simp only [hd_def]; ring
  have hZ_eq : ∫ x, Real.exp (β * f x) ∂μ =
      Real.exp (β * f x₀) * ∫ x, Real.exp (-(β * d x)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hZf_eq)
  have hZd_low : μ.real T * Real.exp (-(β * (δ / 2))) ≤ ∫ x, Real.exp (-(β * d x)) ∂μ :=
    measureReal_mul_exp_neg_le_integral hTm hTfin.ne (hβ₁_nonneg.trans hβ) (fun _ hx => hx) hZd
  have hZd_pos : 0 < ∫ x, Real.exp (-(β * d x)) ∂μ := lt_of_lt_of_le (by positivity) hZd_low
  have hZdg : Integrable (fun x => Real.exp (-(β * d x)) • (g x - g x₀)) μ := by
    refine hC_int.mono
      (((Real.measurable_exp.comp (measurable_const.mul hdm).neg).aestronglyMeasurable).smul
        (hgm.sub aestronglyMeasurable_const)) ?_
    filter_upwards [hd0] with x hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (norm_sub_le _ _) (norm_nonneg _)
      (Real.exp_pos _).le
  have : IsProbabilityMeasure (μ.tilted fun x => β * f x) := isProbabilityMeasure_tilted hZf
  have hg_tilted : Integrable g (μ.tilted fun x => β * f x) := by
    rw [integrable_tilted_iff hZf]
    have h1 : Integrable (fun x => Real.exp (β * f x) • (g x - g x₀)) μ := by
      refine (hZdg.smul (Real.exp (β * f x₀))).congr ?_
      filter_upwards with x
      simp only [Pi.smul_apply]
      rw [hZf_eq x, smul_smul]
    have h2 : Integrable (fun x => Real.exp (β * f x) • g x₀) μ := hZf.smul_const (g x₀)
    refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
    simp [smul_sub]
  have hsub : ∫ x, g x ∂(μ.tilted fun x => β * f x) - g x₀ =
      ∫ x, (g x - g x₀) ∂(μ.tilted fun x => β * f x) := by
    rw [integral_sub hg_tilted (integrable_const (g x₀)), integral_const, probReal_univ, one_smul]
  have hnorm_int : Integrable (fun x => ‖g x - g x₀‖) (μ.tilted fun x => β * f x) :=
    (hg_tilted.sub (integrable_const (g x₀))).norm
  have hsplit := integral_add_compl hSm hnorm_int
  have hS_bound : ∫ x in S, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) ≤ ε' := by
    have h1 : ∫ x in S, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) ≤
        ∫ _ in S, ε' ∂(μ.tilted fun x => β * f x) := by
      refine integral_mono_ae hnorm_int.integrableOn (integrableOn_const (measure_ne_top _ _)) ?_
      exact (ae_restrict_iff' hSm).2 <|
        Filter.Eventually.mono ((tilted_absolutelyContinuous _ _).ae_le hS_ae)
          fun x hx hxS => (hx hxS).le
    refine h1.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    calc (μ.tilted fun x => β * f x).real S * ε' ≤ 1 * ε' := by
          gcongr
          simp
      _ = ε' := one_mul _
  have hSc_eq : ∫ x in Sᶜ, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) =
      (∫ x in Sᶜ, Real.exp (-(β * d x)) * ‖g x - g x₀‖ ∂μ) /
        ∫ x, Real.exp (-(β * d x)) ∂μ := by
    rw [setIntegral_tilted' _ _ hSm.compl, ← integral_div]
    refine setIntegral_congr_fun hSm.compl fun x _ => ?_
    rw [smul_eq_mul, hZf_eq x, hZ_eq]
    have hexp : Real.exp (β * f x₀) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp, hZd_pos.ne']
  have hSc_num : ∫ x in Sᶜ, Real.exp (-(β * d x)) * ‖g x - g x₀‖ ∂μ ≤
      Real.exp (-((β - β₁) * δ)) * C := by
    rw [← integral_const_mul]
    refine le_trans (setIntegral_mono_on ?_ (hC_int.const_mul _).integrableOn hSm.compl
        fun x hx => ?_) (setIntegral_le_integral (hC_int.const_mul _) (ae_of_all _ fun x => ?_))
    · refine hZdg.norm.integrableOn.congr_fun (fun x _ => ?_) hSm.compl
      simp [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    · have hdx : δ ≤ d x := not_lt.1 hx
      have hexp : Real.exp (-(β * d x)) ≤ Real.exp (-((β - β₁) * δ)) * Real.exp (-(β₁ * d x)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      calc Real.exp (-(β * d x)) * ‖g x - g x₀‖
          ≤ (Real.exp (-((β - β₁) * δ)) * Real.exp (-(β₁ * d x))) * (‖g x‖ + ‖g x₀‖) :=
            mul_le_mul hexp (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ = Real.exp (-((β - β₁) * δ)) * (Real.exp (-(β₁ * d x)) * (‖g x‖ + ‖g x₀‖)) := by ring
    · exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hSc_bound : ∫ x in Sᶜ, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) < ε' := by
    rw [hSc_eq, div_lt_iff₀ hZd_pos]
    have hK_mul : Real.exp (-((β - β₁) * δ)) * C ≤
        K * Real.exp (-(β * (δ / 2))) * ∫ x, Real.exp (-(β * d x)) ∂μ := by
      have h1 : Real.exp (-((β - β₁) * δ)) * C =
          K * Real.exp (-(β * (δ / 2))) * (μ.real T * Real.exp (-(β * (δ / 2)))) := by
        have hE : Real.exp (-((β - β₁) * δ)) =
            Real.exp (β₁ * δ) * Real.exp (-(β * (δ / 2))) * Real.exp (-(β * (δ / 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hK, hE]
        field_simp [hmT0.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hZd_low
        (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hC_nonneg) hmT0.le)
          (Real.exp_pos _).le)
    exact hSc_num.trans_lt (hK_mul.trans_lt (mul_lt_mul_of_pos_right hβK hZd_pos))
  rw [dist_eq_norm, hsub]
  calc ‖∫ x, (g x - g x₀) ∂(μ.tilted fun x => β * f x)‖
      ≤ ∫ x, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) := norm_integral_le_integral_norm _
    _ = ∫ x in S, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) +
          ∫ x in Sᶜ, ‖g x - g x₀‖ ∂(μ.tilted fun x => β * f x) := hsplit.symm
    _ < ε' + ε' := add_lt_add_of_le_of_lt hS_bound hSc_bound
    _ = ε := add_halves ε

/-- **Ratio form of Laplace's method** on a general topological measure space, for a vector-valued
observable `g : X → E`: `(∫ exp (β f) • g dμ) / (∫ exp (β f) dμ) → g x₀` as `β → ∞`. -/
theorem tendsto_integral_exp_mul_smul_div_integral_exp_mul_atTop (hfm : Measurable f)
    (hgm : AEStronglyMeasurable g μ)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => Real.exp (β₀ * f x) • g x) μ) :
    Tendsto (fun β : ℝ =>
        (∫ x, Real.exp (β * f x) ∂μ)⁻¹ • ∫ x, Real.exp (β * f x) • g x ∂μ)
      atTop (𝓝 (g x₀)) := by
  refine (tendsto_integral_tilted_mul_atTop hfm hgm hf_cont hg_cont hx₀ hsep hint_f
    hint_g).congr' ?_
  filter_upwards [eventually_ge_atTop β₀] with β _
  rw [integral_tilted]
  simp_rw [div_eq_inv_mul, mul_smul, integral_smul]

/-- **Ratio form of Laplace's method (1.13) for a real observable** as `β → ∞`:
`(∫ g exp (β f) dμ) / (∫ exp (β f) dμ) → g x₀`. -/
theorem tendsto_integral_mul_exp_div_integral_exp_atTop {g : X → ℝ} (hfm : Measurable f)
    (hgm : AEStronglyMeasurable g μ)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => g x * Real.exp (β₀ * f x)) μ) :
    Tendsto (fun β : ℝ => (∫ x, g x * Real.exp (β * f x) ∂μ) / ∫ x, Real.exp (β * f x) ∂μ)
      atTop (𝓝 (g x₀)) := by
  have hint_g' : Integrable (fun x => Real.exp (β₀ * f x) • g x) μ := by
    simpa [smul_eq_mul, mul_comm] using hint_g
  refine (tendsto_integral_exp_mul_smul_div_integral_exp_mul_atTop hfm hgm hf_cont hg_cont
    hx₀ hsep hint_f hint_g').congr fun β => ?_
  simp only [smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp_rw [mul_comm]

/-- **Ratio form (1.13) along `n : ℕ`** on a general topological measure space. -/
theorem tendsto_integral_mul_exp_natCast_div_integral_exp_atTop {g : X → ℝ} (hfm : Measurable f)
    (hgm : AEStronglyMeasurable g μ)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => g x * Real.exp (β₀ * f x)) μ) :
    Tendsto (fun n : ℕ =>
        (∫ x, g x * Real.exp (n * f x) ∂μ) / ∫ x, Real.exp (n * f x) ∂μ)
      atTop (𝓝 (g x₀)) :=
  (tendsto_integral_mul_exp_div_integral_exp_atTop hfm hgm hf_cont hg_cont hx₀ hsep hint_f
    hint_g).comp tendsto_natCast_atTop_atTop

/-- **Compact-domain specialization of the Laplace ratio limit (1.13)** for a finite measure `μ`
concentrated on a compact set `K`: if `f` is continuous on `K`, `x₀ ∈ K ∩ μ.support` is the unique
maximizer of `f` on `K`, `K ∈ 𝓝 x₀` (so `ContinuousOn f K` gives `ContinuousAt f x₀`), `g` is
continuous at `x₀` and `μ`-integrable, then `(∫ g exp (β f) dμ) / (∫ exp (β f) dμ) → g x₀`. -/
theorem tendsto_integral_mul_exp_div_of_isCompact [IsFiniteMeasure μ] {g : X → ℝ}
    {K : Set X} (hμK : ∀ᵐ x ∂μ, x ∈ K) (hK : IsCompact K) (hfm : Measurable f)
    (hf : ContinuousOn f K) (hKN : K ∈ 𝓝 x₀) (hx₀ : x₀ ∈ μ.support)
    (hmax : IsMaxOn f K x₀) (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀)
    (hg_int : Integrable g μ) (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun β : ℝ => (∫ x, g x * Real.exp (β * f x) ∂μ) / ∫ x, Real.exp (β * f x) ∂μ)
      atTop (𝓝 (g x₀)) :=
  tendsto_integral_mul_exp_div_integral_exp_atTop (β₀ := 0) hfm hg_int.aestronglyMeasurable
    (hf.continuousAt hKN) hg_cont hx₀
    (fun _ hU => exists_pos_ae_le_sub_of_isCompact hμK hK hf hmax huniq hU)
    (by simp)
    (by simpa using hg_int)

end MeasureTheory
