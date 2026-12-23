/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Topology.UniformSpace.CompactFactor

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintStability
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSExistence

/-!
# The Shcherbina--Tirozzi model: existence and stability of hard RS critical points

This module completes **Talagrand, Theorem 3.3.1** (existence and uniqueness of the hard-constraint
replica-symmetric critical point for `0 ≤ α < 2`, `κ > 0`, `τ ≥ 0`, `h : ℝ`) and deduces the
unconditional form of **Corollary 3.3.4** as well as uniform continuity of the hard critical point
in `(α, κ, h)`.

## Main declarations

* `SpinGlasses.exists_shcherbinaTirozziHardFunctional_critical`: existence in Theorem 3.3.1.
* `SpinGlasses.existsUnique_shcherbinaTirozziHardFunctional_critical`: full existence and
  uniqueness in Theorem 3.3.1.
* `SpinGlasses.exists_soft_rs_close_to_hard_unconditional`: unconditional Corollary 3.3.4.
* `SpinGlasses.uniform_close_shcherbinaTirozziHardFunctional_critical`: uniform stability of hard
  critical points under perturbations of `(α, κ, h)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

/-- For every tolerance `1 / (n + 1)` there are a smooth cutoff potential and a soft
replica-symmetric solution for it. -/
private theorem exists_shcherbinaTirozzi_cutoff_soft_solution {α κ : ℝ} (h τ : ℝ) (hα0 : 0 ≤ α)
    (hα10 : α ≤ 10) (hκ : 0 < κ) (n : ℕ) :
    ∃ (u : ℝ → ℝ) (D₀ q ρ : ℝ),
      0 ≤ D₀ ∧ ConcaveOn ℝ univ u ∧ (∀ x, u x ≤ 0) ∧ (∀ x, τ ≤ x → u x = 0) ∧
      Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
      Differentiable ℝ (deriv (deriv u)) ∧ Differentiable ℝ (deriv (deriv (deriv u))) ∧
      (∀ x, |deriv u x| ≤ D₀ * (1 + |τ|)) ∧
      (∀ x, |deriv (deriv u) x| ≤ D₀ * (1 + |τ|)) ∧
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D₀ * (1 + |τ|)) ∧
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D₀ * (1 + |τ|)) ∧
      Real.exp (u (τ - ((n : ℝ) + 1)⁻¹)) ≤ ((n : ℝ) + 1)⁻¹ ∧
      0 ≤ q ∧ q < ρ ∧
      let r : ℝ := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar : ℝ := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
      0 < 2 * κ + r - rBar ∧
        ρ = (2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 ∧
        q = (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 := by
  obtain ⟨u, D₀, hcd, huc, hu0, huτ, huε, hD₀0, hder⟩ :=
    exists_contDiff_concaveOn_nonpos_eq_zero_of_ge τ (ε := ((n : ℝ) + 1)⁻¹) (by positivity) 4
  have hτ1 : 1 ≤ 1 + |τ| := le_add_of_nonneg_right (abs_nonneg τ)
  have hid_le : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D₀ * (1 + |τ|) :=
    fun j hj1 hj4 x => (hder j hj1 hj4 x).trans (le_mul_of_one_le_right hD₀0 hτ1)
  have h4 : ContDiff ℝ 4 u := contDiff_infty.1 hcd 4
  have hdiff (m : ℕ) (hm : m < 4) : Differentiable ℝ (iteratedDeriv m u) :=
    h4.differentiable_iteratedDeriv m (by exact_mod_cast hm)
  have hu1 : Differentiable ℝ u := by
    simpa only [iteratedDeriv_zero] using hdiff 0 (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hdiff 1 (by norm_num)
  have hu3 : Differentiable ℝ (deriv (deriv u)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hdiff 2 (by norm_num)
  have hu4 : Differentiable ℝ (deriv (deriv (deriv u))) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hdiff 3 (by norm_num)
  have hD1 : ∀ x, |deriv u x| ≤ D₀ * (1 + |τ|) := fun x => by
    simpa only [iteratedDeriv_one] using hid_le 1 le_rfl (by norm_num) x
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D₀ * (1 + |τ|) := fun x => by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      hid_le 2 (by norm_num) (by norm_num) x
  have hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D₀ * (1 + |τ|) := fun x => by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      hid_le 3 (by norm_num) (by norm_num) x
  have hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D₀ * (1 + |τ|) := fun x => by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hid_le 4 (by norm_num) le_rfl x
  obtain ⟨q, ρ, hq0, hqρ, ha, hρ, hq⟩ := exists_shcherbinaTirozzi_rsEquations_solution
    hα0 hα10 hκ huc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
  exact ⟨u, D₀, q, ρ, hD₀0, huc, hu0, huτ, hu1, hu2, hu3, hu4, hD1, hD2, hD3, hD4,
    huε, hq0, hqρ, ha, hρ, hq⟩

/-- **Existence in Talagrand, Theorem 3.3.1:** for `0 ≤ α < 2`, `κ > 0`, `τ ≥ 0`, and `h : ℝ`,
there exists `(q₀, ρ₀)` with `0 ≤ q₀ < ρ₀` that is a critical point of the hard-constraint
replica-symmetric functional `shcherbinaTirozziHardFunctional α κ h τ` (one-sided in `q` at
`q = 0`). -/
theorem exists_shcherbinaTirozziHardFunctional_critical {α κ h τ : ℝ} (hα0 : 0 ≤ α)
    (hα2 : α < 2) (hκ : 0 < κ) (hτ : 0 ≤ τ) :
    ∃ q₀ ρ₀ : ℝ, 0 ≤ q₀ ∧ q₀ < ρ₀ ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ := by
  have hα10 : α ≤ 10 := hα2.le.trans (by norm_num)
  have hseq (n : ℕ) :=
    exists_shcherbinaTirozzi_cutoff_soft_solution h τ hα0 hα10 hκ n
  choose u D₀ q ρ hD₀0 huc hu0 huτ hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huε hq0 hqρ
    ha hρ_eq hq_eq using hseq
  let r : ℕ → ℝ := fun n => shcherbinaTirozziR (u n) α (q n) (Real.sqrt (ρ n - q n))
  let rBar : ℕ → ℝ := fun n => shcherbinaTirozziRBar (u n) α (q n) (Real.sqrt (ρ n - q n))
  -- Uniform bounds independent of `n` from Proposition 3.3.3
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozzi_replicaSymmetric_equations
    κ κ α |h| τ hκ hα2 hτ
  have hbd : ∀ n, q n ≤ C ∧ ρ n ≤ C ∧ (ρ n - q n)⁻¹ ≤ C := fun n => by
    obtain ⟨_, _, hqC, hρC, hgapC⟩ := hC α κ h (q n) (ρ n) (r n) (rBar n) (u n)
      (D₀ n * (1 + |τ|)) (D₀ n * (1 + |τ|)) hα0 le_rfl le_rfl le_rfl (huc n)
      (huτ n) (hu1 n) (hu2 n) (hD1 n) (hD2 n) rfl rfl (hρ_eq n) (hq_eq n)
    exact ⟨hqC, hρC, hgapC le_rfl⟩
  -- Extract a converging subsequence of `(q n, ρ n)` in `[0, C] × [0, C]`
  have hK_comp : IsCompact (Icc (0 : ℝ) C ×ˢ Icc (0 : ℝ) C) := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ n, (q n, ρ n) ∈ Icc (0 : ℝ) C ×ˢ Icc (0 : ℝ) C := fun n =>
    ⟨⟨hq0 n, (hbd n).1⟩, ⟨(hq0 n).trans (hqρ n).le, (hbd n).2.1⟩⟩
  obtain ⟨⟨q₀, ρ₀⟩, hlim_mem, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem
  have hq_l : Tendsto (q ∘ φ) atTop (𝓝 q₀) := (continuous_fst.tendsto _).comp hφ_lim
  have hρ_l : Tendsto (ρ ∘ φ) atTop (𝓝 ρ₀) := (continuous_snd.tendsto _).comp hφ_lim
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.2 (sub_pos.2 (hqρ 0))) (hbd 0).2.2
  have hgap : C⁻¹ ≤ ρ₀ - q₀ :=
    ge_of_tendsto' (hρ_l.sub hq_l) fun k =>
      inv_le_of_inv_le₀ (sub_pos.2 (hqρ (φ k))) (hbd (φ k)).2.2
  have hqρ₀ : q₀ < ρ₀ := by linarith [inv_pos.2 hC_pos]
  have hε_l : Tendsto (fun k => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  obtain ⟨hcq, hcρ⟩ := isCritical_shcherbinaTirozziHardFunctional_of_tendsto_soft
    hqρ₀ (fun _ => hα0) (fun k => huc (φ k)) (fun k => hu0 (φ k)) (fun k => huτ (φ k))
    (fun k => hu1 (φ k)) (fun k => hu2 (φ k)) (fun k => hD1 (φ k)) (fun k => hD2 (φ k))
    (fun k => huε (φ k)) hε_l tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hq_l hρ_l
    (fun _ => rfl) (fun _ => rfl) (fun k => hρ_eq (φ k)) (fun k => hq_eq (φ k))
  exact ⟨q₀, ρ₀, hlim_mem.1.1, hqρ₀, hcq, hcρ⟩

/-- **Talagrand, Theorem 3.3.1 (full existence and uniqueness):** for `0 ≤ α < 2`, `κ > 0`,
`τ ≥ 0`, and `h : ℝ`, there exists a unique `(q₀, ρ₀)` with `0 ≤ q₀ < ρ₀` at which
`shcherbinaTirozziHardFunctional α κ h τ` is critical (one-sided in `q` at `q = 0`). -/
theorem existsUnique_shcherbinaTirozziHardFunctional_critical {α κ h τ : ℝ} (hα0 : 0 ≤ α)
    (hα2 : α < 2) (hκ : 0 < κ) (hτ : 0 ≤ τ) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ p.1 < p.2 ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' p.2) 0 (Ici 0) p.1 ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ p.1 ρ') 0 p.2 := by
  obtain ⟨q₀, ρ₀, hq₀, hqρ₀, hcq₀, hcρ₀⟩ :=
    exists_shcherbinaTirozziHardFunctional_critical hα0 hα2 hκ hτ
  refine ⟨(q₀, ρ₀), ⟨hq₀, hqρ₀, hcq₀, hcρ₀⟩, ?_⟩
  rintro ⟨q₁, ρ₁⟩ ⟨hq₁, hqρ₁, hcq₁, hcρ₁⟩
  obtain ⟨hq, hρ⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero
    κ h hα0 hτ hq₁ hqρ₁ hq₀ hqρ₀ hcq₁ hcρ₁ hcq₀ hcρ₀
  exact Prod.ext hq hρ

/-- **Talagrand, Corollary 3.3.4 (unconditional):** given `0 < κ₀`, `α₀ < 2`, `h₀`, `τ ≥ 0`,
and `ε > 0`, there exists `ε' > 0` such that whenever `u ≤ 0` is smooth and concave, vanishes on
`[τ, ∞)`, and satisfies `exp (u (τ - ε')) ≤ ε'`, and whenever `0 ≤ α ≤ α₀`, `κ₀ ≤ κ ≤ κ₁`,
`|h| ≤ h₀`, and `(q, ρ)` solves the soft RS equations for `u`, the unique hard critical point
`(q₀, ρ₀)` exists and satisfies `|q - q₀| ≤ ε` and `|ρ - ρ₀| ≤ ε`. -/
theorem exists_soft_rs_close_to_hard_unconditional (κ₀ κ₁ α₀ h₀ τ ε : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ (α κ h q ρ r rBar : ℝ) (u : ℝ → ℝ) (D D₂ : ℝ),
      0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ConcaveOn ℝ univ u → (∀ x, τ ≤ x → u x = 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      Real.exp (u (τ - ε')) ≤ ε' →
      r = shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) →
      ρ = (2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 →
      q = (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 →
      ∃ q₀ ρ₀ : ℝ, 0 ≤ q₀ ∧ q₀ < ρ₀ ∧
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ ∧
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ ∧
        |q - q₀| ≤ ε ∧ |ρ - ρ₀| ≤ ε := by
  obtain ⟨ε', hε', hstab⟩ := exists_soft_rs_close_to_hard κ₀ κ₁ α₀ h₀ τ ε hκ₀ hα₀ hτ hε
  refine ⟨ε', hε', fun α κ h q ρ r rBar u D D₂ hα0 hα1 hκ0 hκ1 hh huc huτ hu1 hu2
      hD hD₂ huε hr hrBar hρ hq => ?_⟩
  obtain ⟨q₀, ρ₀, hq₀, hqρ₀, hcq₀, hcρ₀⟩ := exists_shcherbinaTirozziHardFunctional_critical
    hα0 (hα1.trans_lt hα₀) (hκ₀.trans_le hκ0) hτ
  obtain ⟨hq_close, hρ_close⟩ := hstab α κ h q ρ r rBar q₀ ρ₀ u D D₂ hα0 hα1 hκ0 hκ1 hh
    huc huτ hu1 hu2 hD hD₂ huε hr hrBar hρ hq hq₀ hqρ₀ hcq₀ hcρ₀
  exact ⟨q₀, ρ₀, hq₀, hqρ₀, hcq₀, hcρ₀, hq_close, hρ_close⟩

/-- **Uniform continuity of the hard RS critical point `(q₀, ρ₀)` in `(α, κ, h)`** on the compact
box `[0, α₀] × [κ₀, κ₁] × [-h₀, h₀]` (`α₀ < 2`, `0 < κ₀`). -/
theorem uniform_close_shcherbinaTirozziHardFunctional_critical
    (κ₀ κ₁ α₀ h₀ τ ε : ℝ) (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α₁ α₂ κ₁' κ₂' h₁ h₂ q₁ ρ₁ q₂ ρ₂ : ℝ,
      0 ≤ α₁ → α₁ ≤ α₀ → 0 ≤ α₂ → α₂ ≤ α₀ →
      κ₀ ≤ κ₁' → κ₁' ≤ κ₁ → κ₀ ≤ κ₂' → κ₂' ≤ κ₁ →
      |h₁| ≤ h₀ → |h₂| ≤ h₀ →
      |α₁ - α₂| ≤ δ → |κ₁' - κ₂'| ≤ δ → |h₁ - h₂| ≤ δ →
      0 ≤ q₁ → q₁ < ρ₁ →
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α₁ κ₁' h₁ τ q' ρ₁) 0 (Ici 0) q₁ →
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α₁ κ₁' h₁ τ q₁ ρ') 0 ρ₁ →
      0 ≤ q₂ → q₂ < ρ₂ →
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α₂ κ₂' h₂ τ q' ρ₂) 0 (Ici 0) q₂ →
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α₂ κ₂' h₂ τ q₂ ρ') 0 ρ₂ →
      |q₁ - q₂| ≤ ε ∧ |ρ₁ - ρ₂| ≤ ε := by
  obtain ⟨C₀, hC₀⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical
    κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ
  set C := max C₀ 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  let box : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
    (Icc 0 α₀ ×ˢ (Icc κ₀ κ₁ ×ˢ Icc (-h₀) h₀)) ×ˢ (Icc 0 C ×ˢ Icc 0 C)
  let S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) := {p | p ∈ box ∧ C⁻¹ ≤ p.2.2 - p.2.1 ∧
    HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional p.1.1 p.1.2.1 p.1.2.2 τ q' p.2.2)
      0 (Ici 0) p.2.1 ∧
    HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional p.1.1 p.1.2.1 p.1.2.2 τ p.2.1 ρ')
      0 p.2.2}
  have hbox : IsCompact box :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)
  have hgap_lt : ∀ p ∈ S, p.2.1 < p.2.2 := fun p hp => by
    linarith [hp.2.1, inv_pos.2 hC]
  have hS : IsCompact S := by
    refine hbox.of_isClosed_subset (IsSeqClosed.isClosed fun x p hx hlim => ?_) fun _ hp => hp.1
    have hp : p ∈ box := hbox.isClosed.isSeqClosed (fun n => (hx n).1) hlim
    have hgap : C⁻¹ ≤ p.2.2 - p.2.1 :=
      ge_of_tendsto' (hlim.snd_nhds.snd_nhds.sub hlim.snd_nhds.fst_nhds) fun n => (hx n).2.1
    obtain ⟨hq, hρ⟩ := isCritical_shcherbinaTirozziHardFunctional_of_tendsto_hard
      hp.2.1.1 (by linarith [inv_pos.2 hC]) (fun n => (hx n).1.2.1.1)
      (fun n => hgap_lt _ (hx n)) hlim.fst_nhds.fst_nhds hlim.fst_nhds.snd_nhds.fst_nhds
      hlim.fst_nhds.snd_nhds.snd_nhds hlim.snd_nhds.fst_nhds hlim.snd_nhds.snd_nhds
      (fun n => (hx n).2.2.1) (fun n => (hx n).2.2.2)
    exact ⟨hp, hgap, hq, hρ⟩
  have huniq : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2 = b.2 := by
    rintro ⟨x, a⟩ ha ⟨y, b⟩ hb (rfl : x = y)
    obtain ⟨hq, hρ⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero
      x.2.1 x.2.2 ha.1.1.1.1 hτ ha.1.2.1.1 (hgap_lt _ ha) hb.1.2.1.1 (hgap_lt _ hb)
      ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2
    exact Prod.ext hq hρ
  obtain ⟨δ, hδ, huc⟩ := hS.exists_forall_dist_snd_le_of_dist_fst_le huniq hε
  refine ⟨δ, hδ, fun α₁ α₂ κ₁' κ₂' h₁ h₂ q₁ ρ₁ q₂ ρ₂ ha10 ha11 ha20 ha21 hk10 hk11 hk20 hk21
    hh1 hh2 hdα hdκ hdh hq1 hqρ1 hcq1 hcρ1 hq2 hqρ2 hcq2 hcρ2 => ?_⟩
  have mem : ∀ α κ h q ρ : ℝ, 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q → q < ρ →
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ) 0 (Ici 0) q →
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q ρ') 0 ρ →
      ((α, κ, h), (q, ρ)) ∈ S := fun α κ h q ρ a0 a1 k0 k1 hh q0 qρ cq cρ => by
    obtain ⟨hqC, hρC, hgC⟩ := hC₀ α κ h q ρ a0 a1 k0 k1 hh q0 qρ cq cρ
    refine ⟨⟨⟨⟨a0, a1⟩, ⟨k0, k1⟩, abs_le.1 hh⟩, ⟨q0, hqC.trans (le_max_left _ _)⟩,
      q0.trans qρ.le, hρC.trans (le_max_left _ _)⟩, ?_, cq, cρ⟩
    exact inv_le_of_inv_le₀ (sub_pos.2 qρ) (hgC.trans (le_max_left _ _))
  have h := huc _ (mem α₁ κ₁' h₁ q₁ ρ₁ ha10 ha11 hk10 hk11 hh1 hq1 hqρ1 hcq1 hcρ1)
    _ (mem α₂ κ₂' h₂ q₂ ρ₂ ha20 ha21 hk20 hk21 hh2 hq2 hqρ2 hcq2 hcρ2)
    (by simp only [Prod.dist_eq, Real.dist_eq]; exact max_le hdα (max_le hdκ hdh))
  simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using h

/-- In the proof of Talagrand's Theorem 3.3.2, the empirical overlap means for a
fixed smooth cutoff approach the hard critical point to within a prescribed tolerance,
uniformly on the load and parameter box when the cutoff is sufficiently narrow. -/
theorem exists_abs_shcherbinaTirozzi_overlapMeans_sub_hard_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), N₀ ≤ N →
        let α := (M : ℝ) / ((N : ℝ) + 1)
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        let γ := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (Measure.pi fun _ : Fin M => γ).prod γ
        let G (d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
          (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).tilted
            fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
        let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P
        let ρ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂P
        |q - q₀| ≤ ε ∧ |ρ - ρ₀| ≤ ε := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hstab⟩ := exists_soft_rs_close_to_hard_unconditional κ₀ κ₁ α₀ h₀ τ _
    hκ₀ hα₀ hτ hε'
  obtain ⟨η, hη, huc⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ _
    hκ₀ hα₀ hτ hε'
  refine ⟨δ, hδ, ?_⟩
  intro u D hconc hut hcut hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
  have hu0 : ∀ x, u x ≤ 0 := hconc.le_of_forall_ge_eq hut
  obtain ⟨N₀, hnear⟩ := exists_shcherbinaTirozzi_rsEquations_near_of_large (κ₁ := κ₁) (h₀ := h₀)
    hκ₀ (hα₀.le.trans (by norm_num)) (lt_min hη hε') hconc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
  refine ⟨N₀, ?_⟩
  intro N M κ h q₀ ρ₀ hN α ha hk0 hk1 hh hq0 hqρ hcq hcρ γ P G q ρ
  have ha0 : 0 ≤ α := by dsimp only [α]; positivity
  obtain ⟨a', k', h', q', ρ', ha'0, ha'1, hk'0, hk'1, hh', -, -, ⟨-, hρ', hq'⟩,
    da, dk, dh, dq, dρ⟩ := hnear N M κ h hN ha hk0 hk1 hh
  obtain ⟨q₁, ρ₁, hq₁, hqρ₁, hcq₁, hcρ₁, hq₁', hρ₁'⟩ :=
    hstab a' k' h' q' ρ' _ _ u D D ha'0 ha'1 hk'0 hk'1 hh' hconc hut hu1 hu2 hD1 hD2 hcut
      rfl rfl hρ' hq'
  obtain ⟨hq01, hρ01⟩ := huc α a' κ k' h h' q₀ ρ₀ q₁ ρ₁ ha0 ha ha'0 ha'1 hk0 hk1 hk'0 hk'1 hh hh'
    (da.trans (min_le_left _ _)) (dk.trans (min_le_left _ _)) (dh.trans (min_le_left _ _))
    hq0 hqρ hcq hcρ hq₁ hqρ₁ hcq₁ hcρ₁
  rw [abs_sub_comm] at hq01 hρ01
  have hsum {a b c d : ℝ} (hab : |a - b| ≤ min η (ε / 3))
      (hbc : |b - c| ≤ ε / 3) (hcd : |c - d| ≤ ε / 3) : |a - d| ≤ ε :=
    (dist_triangle4 a b c d).trans
      (by simp only [Real.dist_eq]; linarith [hab.trans (min_le_right η (ε / 3))])
  exact ⟨hsum dq hq₁' hq01, hsum dρ hρ₁' hρ01⟩

/-- A branch of hard critical points over continuous parameters in a box is continuous,
including points where the overlap vanishes. -/
theorem continuousOn_shcherbinaTirozziHardFunctional_critical_branch {X : Type*}
    [TopologicalSpace X] {s : Set X} {α κ h q ρ : X → ℝ} {κ₀ κ₁ α₀ h₀ τ : ℝ} (hκ₀ : 0 < κ₀)
    (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hα : ContinuousOn α s) (hκ : ContinuousOn κ s)
    (hh : ContinuousOn h s)
    (hbox : ∀ x ∈ s, 0 ≤ α x ∧ α x ≤ α₀ ∧ κ₀ ≤ κ x ∧ κ x ≤ κ₁ ∧ |h x| ≤ h₀)
    (hcrit : ∀ x ∈ s, 0 ≤ q x ∧ q x < ρ x ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional (α x) (κ x) (h x) τ q' (ρ x))
        0 (Ici 0) (q x) ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional (α x) (κ x) (h x) τ (q x) ρ')
        0 (ρ x)) :
    ContinuousOn (fun x => (q x, ρ x)) s := by
  intro x hx
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨d, hd, hcl⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical
    κ₀ κ₁ α₀ h₀ τ (e / 2) hκ₀ hα₀ hτ (half_pos he)
  filter_upwards [self_mem_nhdsWithin, (hα x hx).eventually (Metric.closedBall_mem_nhds _ hd),
    (hκ x hx).eventually (Metric.closedBall_mem_nhds _ hd),
    (hh x hx).eventually (Metric.closedBall_mem_nhds _ hd)] with y hy ha hk hh'
  obtain ⟨ay, ay', ky, ky', hy''⟩ := hbox y hy
  obtain ⟨ax, ax', kx, kx', hx''⟩ := hbox x hx
  obtain ⟨qy, qρy, cqy, cρy⟩ := hcrit y hy
  obtain ⟨qx, qρx, cqx, cρx⟩ := hcrit x hx
  obtain ⟨h1, h2⟩ := hcl _ _ _ _ _ _ _ _ _ _ ay ay' ax ax' ky ky' kx kx' hy'' hx''
    (by simpa only [Metric.mem_closedBall, Real.dist_eq] using ha)
    (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hk)
    (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hh')
    qy qρy cqy cρy qx qρx cqx cρx
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (max_le h1 h2).trans_lt (half_lt_self he)

/-- Any function continuous on `q < ρ` varies uniformly little around the hard critical points
of a parameter box. Nearby overlaps also keep a uniform gap and a uniform upper bound. -/
theorem exists_forall_dist_le_of_shcherbinaTirozziHardFunctional_critical {E : Type*}
    [PseudoMetricSpace E] {f : ℝ × ℝ → E} (hf : ContinuousOn f {p | p.1 < p.2})
    (κ₀ κ₁ α₀ h₀ τ : ℝ) (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ g > 0, ∃ Q : ℝ, ∀ α κ h q₀ ρ₀ : ℝ, 0 ≤ α → α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ →
      |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
      ∀ p : ℝ × ℝ, dist p (q₀, ρ₀) ≤ η →
        g ≤ p.2 - p.1 ∧ p.1 ≤ Q ∧ dist (f p) (f (q₀, ρ₀)) ≤ ε := by
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  set B := max C 1
  have hB0 : 0 < B := one_pos.trans_le (le_max_right _ _)
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
  have hK : IsCompact ((Icc 0 B ×ˢ Icc 0 B) ∩ {p : ℝ × ℝ | B⁻¹ ≤ p.2 - p.1}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hu := hK.uniformContinuousAt_of_continuousAt f
    (fun p hp => hf.continuousAt (hopen.mem_nhds (sub_pos.1 ((inv_pos.2 hB0).trans_le hp.2))))
    (Metric.dist_mem_uniformity hε)
  obtain ⟨d, hd, hcl⟩ := Metric.mem_uniformity_dist.1 hu
  have hg : 0 < B⁻¹ / 2 := half_pos (inv_pos.2 hB0)
  refine ⟨min (d / 2) (min 1 (B⁻¹ / 4)), lt_min (half_pos hd) (lt_min one_pos (by positivity)),
    B⁻¹ / 2, hg, B + 1, ?_⟩
  intro α κ h q₀ ρ₀ ha ha' hk0 hk1 hh hq hqρ hcq hcρ p hp
  obtain ⟨hqC, hρC, hgapC⟩ := hC α κ h q₀ ρ₀ ha ha' hk0 hk1 hh hq hqρ hcq hcρ
  have hgap : B⁻¹ ≤ ρ₀ - q₀ := inv_le_of_inv_le₀ (sub_pos.2 hqρ) (hgapC.trans (le_max_left _ _))
  have hmem : (q₀, ρ₀) ∈ (Icc 0 B ×ˢ Icc 0 B) ∩ {p : ℝ × ℝ | B⁻¹ ≤ p.2 - p.1} :=
    ⟨⟨⟨hq, hqC.trans (le_max_left _ _)⟩, ⟨hq.trans hqρ.le, hρC.trans (le_max_left _ _)⟩⟩, hgap⟩
  have h12 := hp
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h12
  have h1 := h12.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := h12.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := h12.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨by linarith [(abs_le.1 h2).2, (abs_le.1 h3).1],
    by linarith [(abs_le.1 h1).2, hqC.trans (le_max_left C 1)], ?_⟩
  rw [dist_comm]
  refine le_of_lt (hcl (a := (q₀, ρ₀)) (b := p) ?_ hmem)
  rw [dist_comm]
  exact (hp.trans (min_le_left _ _)).trans_lt (half_lt_self hd)

/-- The critical branch of Theorem 3.3.1 exists and satisfies (3.130) at every load in
`(0, 2)`. -/
theorem exists_branch_hasDerivAt_shcherbinaTirozziHardFunctional {κ τ : ℝ} (hκ : 0 < κ)
    (h : ℝ) (hτ : 0 ≤ τ) :
    ∃ q ρ : ℝ → ℝ,
      (∀ a ∈ Ico (0 : ℝ) 2, 0 ≤ q a ∧ q a < ρ a ∧
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a)) 0
          (Ici 0) (q a) ∧
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ') 0 (ρ a)) ∧
      ∀ a ∈ Ioo (0 : ℝ) 2,
        HasDerivAt (fun b => shcherbinaTirozziHardFunctional b κ h τ (q b) (ρ b))
          (∫ z, Real.log ((gaussianReal 0 1).real
            (Ici ((τ - Real.sqrt (q a) * z) / Real.sqrt (ρ a - q a)))) ∂(gaussianReal 0 1)) a := by
  have hex (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 2) := exists_shcherbinaTirozziHardFunctional_critical
    (h := h) ha.1 ha.2 hκ hτ
  choose! q ρ hcrit using hex
  refine ⟨q, ρ, hcrit, fun a ha => ?_⟩
  refine hasDerivAt_shcherbinaTirozziHardFunctional_of_critical ha.1 hτ ?_
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
  exact hcrit b (Ioo_subset_Ico_self hb)

end SpinGlasses
