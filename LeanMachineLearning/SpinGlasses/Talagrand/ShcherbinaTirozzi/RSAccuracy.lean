/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaOverlaps

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapRate

/-!
# The Shcherbina--Tirozzi model: RS equation accuracy at rate `K / √N` (Proposition 3.2.12)

This file proves **Proposition 3.2.12** (Eq. (3.115)): combining Proposition 3.2.10
(`CavityLastSpinMoments.lean`) with Eq. (3.111) (`CavityConcentration.lean`) and Lemma 3.2.11
(`CavityOverlapRate.lean`), the physical overlaps `(q, ρ)` satisfy the replica-symmetric equations
(3.69), (3.76), (3.77) with accuracy `K / √(N + 1)`, for every `N`:
```
|ρ - (1 / a + (r + h²) / a²)| ≤ K / √(N + 1),
|q - (r + h²) / a²| ≤ K / √(N + 1),
```
where `a = 2 κ + r - r̄` and `(r, r̄)` are the RS parameters (3.69) at `α = M / (N + 1)`.

## Main declarations

* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_of_rsParameters`: Lemma
  3.2.11 at the parameters (3.69), for every size.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_accuracy`: Proposition 3.2.12 (Eq. (3.115))
  at the physical parameters `(q, ρ, r, r̄)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

section Proposition3212

/-- The replica-symmetric residuals are bounded when the parameters are. This covers the finitely
many small sizes in Proposition 3.2.12. -/
lemma abs_sub_rsEquations_le_of_bounds {κ₀ h₀ κ h q ρ r rBar Q R : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀) (hq : 0 ≤ q) (hqρ : q ≤ ρ) (hρ : ρ ≤ Q) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hrr : rBar ≤ r) :
    |ρ - ((2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2)| ≤
        Q + (2 * κ₀)⁻¹ + (R + h₀ ^ 2) / (2 * κ₀) ^ 2 ∧
      |q - (r + h ^ 2) / (2 * κ + r - rBar) ^ 2| ≤
        Q + (2 * κ₀)⁻¹ + (R + h₀ ^ 2) / (2 * κ₀) ^ 2 := by
  set a : ℝ := 2 * κ + r - rBar
  have ha : 2 * κ₀ ≤ a := by dsimp only [a]; linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hinv : a⁻¹ ≤ (2 * κ₀)⁻¹ := inv_anti₀ (by positivity) ha
  have hh2 : h ^ 2 ≤ h₀ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hX : (r + h ^ 2) / a ^ 2 ≤ (R + h₀ ^ 2) / (2 * κ₀) ^ 2 :=
    div_le_div₀ (add_nonneg (hr.trans hrR) (sq_nonneg _)) (add_le_add hrR hh2) (by positivity)
      (pow_le_pow_left₀ (by positivity) ha 2)
  have hX0 : 0 ≤ (r + h ^ 2) / a ^ 2 := div_nonneg (add_nonneg hr (sq_nonneg _)) (sq_nonneg _)
  have hinv0 : 0 ≤ a⁻¹ := inv_nonneg.2 ha0.le
  constructor <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

/-- The quenched average of the overlap of two replicas on the cavity path is an average over one
replica or over two replicas. -/
theorem integral_shcherbinaTirozziCavity_overlap_eq_ite {N M : ℕ} {J : Type*} [Fintype J]
    {κ h : ℝ} (hκ : 0 < κ) {r : ℝ≥0} {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht : t ≤ 1) {u : ℝ → ℝ}
    (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) (i j : J) [Decidable (i = j)] :
    (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]) =
      if i = j then ∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
          ∂(cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]
      else ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M, r] := by
  have h1 (d : CavDis[N, M]) := by
    have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := d.1) hκ hrr ht
      (fun _ => hu) (fun _ => hu0) d.2.1 d.2.2
    exact integral_pi_comp_eval_pair_eq_ite cavGibbs[N, M, κ, h, r, rBar, t, u, d] i j
      (fun x y : ℝ^(N + 1) => ((N : ℝ) + 1)⁻¹ * ⟪x, y⟫) (by fun_prop) (by fun_prop)
  simp only [real_inner_self_eq_norm_sq] at h1
  simp_rw [h1]
  split_ifs <;> rfl

/-- The center comes out of the quenched average of a centered overlap. -/
theorem integral_shcherbinaTirozziCavity_overlap_sub {N M : ℕ} {J : Type*} [Fintype J]
    {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u) {D : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (i j : J) (m : ℝ) :
    (∫ d, ∫ σ : J → ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - m)
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]) =
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M, r]) - m := by
  have hum := hu1.continuous.measurable
  have hm : Measurable fun σ : J → ℝ^(N + 1) => ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ := by fun_prop
  have hb (σ : J → ℝ^(N + 1)) := abs_scaled_inner_sub_le_prod_one_add_norm (X := id)
    (fun _ => le_rfl) ((N : ℝ) + 1)⁻¹ 0 i j σ
  simp only [sub_zero, id] at hb
  have h1 (d : CavDis[N, M]) := by
    have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := d.1) hκ hrr ht.2
      (fun _ => hum) (fun _ => hu0) d.2.1 d.2.2
    exact integral_sub_const_of_isProbabilityMeasure
      (Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) _ m
      (integrable_pi_shcherbinaTirozziCavity hκ hrr ht hum hu0 hm hb d)
  simp_rw [h1]
  exact integral_sub_const_of_isProbabilityMeasure _ _ m
    (integrable_integral_pi_shcherbinaTirozziCavity hκ r hrr ht hu0 hu1 hD (fun _ => hb)
      (hm.comp measurable_snd))

/-- **The physical parameters.** At the centers `ρ` and `q` of the physical system with `M + 1`
constraints and at the parameters (3.69), the bounds needed along the cavity path hold, and `ρ`
and `q` are the averages of the overlaps at `t = 1`. -/
theorem exists_shcherbinaTirozziCavity_rsParameters_bounds (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (ρ q r rBar : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      -D ≤ u 0 → Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) →
      ρ = ∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
          ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x)
          ∂((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) =>
            gaussianReal 0 1).prod (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x)) ^ 2
          ∂((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) =>
            gaussianReal 0 1).prod (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      (0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q) ∧
      ((r.toNNReal : ℝ) = r ∧ rBar ≤ r.toNNReal ∧ (r.toNNReal : ℝ) ≤ 10 * D ^ 2 ∧
        (r.toNNReal : ℝ) - rBar ≤ 10 * (2 * D ^ 2 + D)) ∧
      (∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
        ∂(cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d]) ∂cavLaw[N, M + 1, r.toNNReal]) = ρ ∧
      (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r.toNNReal]) = q := by
  obtain ⟨Q, hQ, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  refine ⟨Q, hQ, fun N M κ h u ρ q r rBar hκ hh hM hconc hu0 huD hu1 hu2 hD1 hD2 hρ hq hr hrBar =>
    ?_⟩
  have hκpos := hκ₀.trans_le hκ
  have hum := hu1.continuous.measurable
  have hp := hphys N (M + 1) κ h D u hκ hh hM hconc hu0
    (neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD) hu1 hu2 hD1 hD2
  rw [Nat.cast_add_one] at hp
  obtain ⟨hq0, hqρ, hρQ, hr0, hrR, hrr, hdiff⟩ : 0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ 10 * D ^ 2 ∧
      rBar ≤ r ∧ r - rBar ≤ 10 * (2 * D ^ 2 + D) := by
    subst hρ hq hr hrBar
    exact hp
  have hcoe := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := hrr.trans_eq hcoe.symm
  refine ⟨⟨hq0, hqρ, hρQ⟩, ⟨hcoe, hrr', hcoe.trans_le hrR,
    (congrArg (· - _) hcoe).trans_le hdiff⟩, ?_, ?_⟩
  · rw [hρ]
    exact integral_apply_shcherbinaTirozziCavity_one κ h _ rBar _ _ _
      fun μ => ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂μ
  · rw [hq]
    exact (integral_integral_pi_overlap_shcherbinaTirozziCavity_one hκpos (fun _ => hum)
      (fun _ => hu0) (0 : Fin 2) 1 _ _).trans (ite_eq_right (by decide))

/-- **The error term of Proposition 3.2.10** is of order `(N + 1)^{-1/2}` on the whole cavity path,
if `ρ` and `q` are the averages of the overlaps at `t = 1`. -/
theorem exists_shcherbinaTirozziCavity_error_le (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ E : ℝ, 0 < E ∧ ∀ (N M : ℕ) (κ h t q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      ∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(cavGibbs[N, M, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M, r] = ρ →
      ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M, r] = q →
      cavError[N, M, κ, h, r, rBar, t, u, q, ρ] ≤ E / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le κ₀ h₀ D R R_diff hκ₀
  refine ⟨√K + √K + 1, by positivity, fun N M κ h t q ρ rBar r u hκ hh ht hrr hrR hdiff hM
    hN huc hu0 hgrow hu1 hu2 hD1 hD2 hρ hq => ?_⟩
  have hκ0 := hκ₀.trans_le hκ
  have hp (s : ℝ) (hs : s ≤ 1) (d : CavDis[N, M]) :
      IsProbabilityMeasure cavGibbs[N, M, κ, h, r, rBar, s, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr hs
      (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
  have key (i j : Fin 2) := (hmom i j N M 1 κ h t rBar r u hκ hh ht hrr hrR hdiff hM
    (by omega) huc hu0 (by simpa using hgrow 0) hu1 hu2 hD1 hD2 (fun _ _ => rfl) rfl).2
  have h1 := key 0 1
  have h2 := key 0 0
  simp only [hq, mul_one, Nat.cast_one, pow_one] at h1
  -- the self-overlap is a function of one replica
  have hself (s : ℝ) (hs : s ≤ 1) (φ : ℝ → ℝ) (hφ : Measurable φ) (d : CavDis[N, M]) :=
    have := hp s hs d
    integral_pi_eval cavGibbs[N, M, κ, h, r, rBar, s, u, d] (0 : Fin 2)
      (fun x => φ (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2)) (hφ.comp (by fun_prop)).aestronglyMeasurable
  simp only [real_inner_self_eq_norm_sq, hself 1 le_rfl (fun x => x) measurable_id, hρ, mul_one,
    Nat.cast_one, pow_one, hself t ht.2 (fun x => (x - ρ) ^ 2) (by fun_prop)] at h2
  have h3 : ((N : ℝ) + 1)⁻¹ ≤ 1 / √((N : ℝ) + 1) := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
  rw [add_div, add_div, ← Real.sqrt_div hK.le]
  exact add_le_add (add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)) h3

/-- **Eq. (3.115) along the path:** with `M + 1` constraints at the parameters (3.69), and
`(q, ρ)` the overlaps at `t = 1`, the averages of `ε₁²` and `ε₁ ε₂` change by at most
`K / √(N + 1)` between `t = 0` and `t = 1`. -/
private theorem exists_abs_shcherbinaTirozziCavity_last_one_sub_zero_le (κ₀ h₀ D Q : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h q ρ r rBar : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ q → q ≤ ρ → ρ ≤ Q → M + 1 ≤ 10 * (N + 1) → 4 ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      ∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
        ∂(cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d]) ∂cavLaw[N, M + 1, r.toNNReal] = ρ →
      ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r.toNNReal] = q →
      ∀ i j : Fin 2,
      |(∫ d, ∫ σ : Fin 2 → ℝ^(N + 1), (σ i) (Fin.last N) * (σ j) (Fin.last N)
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]) -
          ∫ d, ∫ σ : Fin 2 → ℝ^(N + 1), (σ i) (Fin.last N) * (σ j) (Fin.last N)
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 0, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]| ≤ K / Real.sqrt ((N : ℝ) + 1) := by
  choose K hK hder using fun p : Fin 2 × Fin 2 =>
    exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le_of_indices p.1 p.2 κ₀ h₀ D Q hκ₀
  obtain ⟨E, hE, hErr⟩ := exists_shcherbinaTirozziCavity_error_le κ₀ h₀ D (10 * D ^ 2)
    (10 * (D + 2 * D ^ 2)) hκ₀
  refine ⟨(∑ p, K p) * E, mul_pos (Finset.sum_pos (fun p _ => hK p) Finset.univ_nonempty) hE,
    fun N M κ h q ρ r rBar u hκ hh hq0 hqρ hρQ hM hN4 huc hu0 hgrow hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
    hr hrBar hρ hq i j => ?_⟩
  obtain ⟨hr0, hrR, hrr, hdiff⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds huc hu1 hu2 hD1 hD2
    (show 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) by positivity) (α₀ := 10) (by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hM) q (Real.sqrt (ρ - q))
  rw [← hr] at hr0 hrR
  rw [← hr, ← hrBar] at hrr hdiff
  have hcoe := Real.coe_toNNReal r hr0
  have hrr' := hrr.trans_eq hcoe.symm
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    (C := (∑ p, K p) * (E / Real.sqrt ((N : ℝ) + 1)))
    (continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (h := h)
      (hκ₀.trans_le hκ) r.toNNReal hrr' hu0 hu1 hD1
      (f := fun σ : Fin 2 → ℝ^(N + 1) => (σ i) (Fin.last N) * (σ j) (Fin.last N)) (by fun_prop)
      (C := 1) (m := 2) fun σ => by simpa [Fin.prod_univ_two] using
        abs_prod_apply_le_prod_one_add_norm_pow σ (j := Fin.last N) ![i, j])
    (fun t ht => by
      obtain ⟨d, hd, hb⟩ := hder (i, j) N M κ h t q ρ r rBar u hκ hh ht.1 ht.2 hq0 hqρ hρQ
        (by omega) huc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 (by simpa using hgrow 0) hr hrBar
      exact ⟨d, hd, hb.trans (mul_le_mul
        (Finset.single_le_sum (fun p _ => (hK p).le) (Finset.mem_univ (i, j)))
        (hErr N (M + 1) κ h t q ρ rBar r.toNNReal u hκ hh (Ioo_subset_Icc_self ht) hrr'
          (hcoe.trans_le hrR) (by rwa [hcoe]) hM hN4 huc hu0 hgrow hu1 hu2 hD1 hD2 hρ hq)
        (by positivity) (Finset.sum_nonneg fun p _ => (hK p).le))⟩)
    (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rwa [sub_zero, abs_one, mul_one, ← mul_div_assoc] at hmv

/-- **Lemma 3.2.11 at the parameters (3.69):** for `0 ≤ α ≤ α₀` and any `q`, smoothing scale
`c` and size, with `r, r̄` given by (3.69), the two overlap means move by at most
`K / √(N + 1)` along the cavity path. The bounds on `r, r̄` are derived from concavity. -/
theorem exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_of_rsParameters
    (κ₀ h₀ D α₀ : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t α q c : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ α → α ≤ α₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      let r : ℝ := shcherbinaTirozziR u α q c
      let rBar : ℝ := shcherbinaTirozziRBar u α q c
      let G (s : ℝ) (d : CavDis[N, M]) : Measure (ℝ^(N + 1)) :=
        volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
      |(∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G t d)
            ∂cavLaw[N, M, r.toNNReal]) -
          ∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G 1 d)
            ∂cavLaw[N, M, r.toNNReal]| ≤ K / Real.sqrt ((N : ℝ) + 1) ∧
        |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
              ∂(Measure.pi fun _ : Fin 2 => G t d) ∂cavLaw[N, M, r.toNNReal]) -
            ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
              ∂(Measure.pi fun _ : Fin 2 => G 1 d) ∂cavLaw[N, M, r.toNNReal]| ≤
          K / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_abs_shcherbinaTirozziCavity_selfOverlap_sub_le κ₀ h₀ D
    (α₀ * D ^ 2) (α₀ * (|D| + 2 * D ^ 2)) hκ₀
  obtain ⟨K₂, hK₂, h2⟩ := exists_abs_shcherbinaTirozziCavity_overlap_sub_le κ₀ h₀ D
    (α₀ * D ^ 2) (α₀ * (|D| + 2 * D ^ 2)) hκ₀
  refine ⟨K₁ + K₂, by positivity, fun N M κ h t α q c u hκ hh ht0 ht1 hα hα1 hM huc hu0 hgrow
    hu1 hu2 hD1 hD2 => ?_⟩
  intro r rBar G
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD1 0)
  obtain ⟨hr0, hrR, hrr, hdiff⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds huc hu1
    hu2 hD1 hD2 hα hα1 q c
  change 0 ≤ r at hr0
  change r ≤ α₀ * D ^ 2 at hrR
  change rBar ≤ r at hrr
  change r - rBar ≤ α₀ * (D + 2 * D ^ 2) at hdiff
  rw [abs_of_nonneg hD0] at h1 h2
  have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hsq : 0 ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_nonneg _
  refine ⟨(h1 N M κ h t rBar r.toNNReal u hκ hh ht0 ht1 (by rw [hcoe]; exact hrr)
      (by rw [hcoe]; exact hrR) (by rw [hcoe]; exact hdiff) hM huc hu0 hgrow hu1 hu2 hD1
      hD2 fun _ _ => rfl).trans (div_le_div_of_nonneg_right (by linarith) hsq),
    (h2 N M κ h t rBar r.toNNReal u hκ hh ht0 ht1 (by rw [hcoe]; exact hrr)
      (by rw [hcoe]; exact hrR) (by rw [hcoe]; exact hdiff) hM huc hu0 hgrow hu1 hu2 hD1
      hD2 fun _ _ => rfl).trans (div_le_div_of_nonneg_right (by linarith) hsq)⟩

/-- Without constraints and with vanishing replica-symmetric parameters the cavity path is
constant: any function of the Gibbs measure has the same mean at all times. -/
theorem integral_apply_shcherbinaTirozziCavity_sub_eq_zero_of_no_constraint {N : ℕ}
    (κ h : ℝ) (u : ℝ → ℝ) {r : ℝ≥0} (hr : r = 0) {rBar : ℝ} (hrBar : rBar = 0) (s t : ℝ)
    (Φ : Measure (ℝ^(N + 1)) → ℝ) :
    (∫ d, Φ ((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ)
      ∂cavLaw[N, 0, r]) -
      ∫ d, Φ ((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ)
      ∂cavLaw[N, 0, r] = 0 := by
  have hae : ∀ᵐ d ∂cavLaw[N, 0, r], d.1 = 0 := by
    have hy : ∀ᵐ y ∂gaussianReal 0 r, y = 0 := by
      rw [hr, gaussianReal_zero_var]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact Measure.quasiMeasurePreserving_fst.ae hy
  refine sub_eq_zero.2 (integral_congr_ae (hae.mono fun d hd => ?_))
  refine congrArg Φ (congrArg _ (funext fun σ => ?_))
  simp only [shcherbinaTirozziCavityHamiltonian, hd, hr, hrBar, NNReal.coe_zero,
    Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_self, zero_mul, zero_div]

/-- **From cavity increments to the replica-symmetric equations.** If, at the parameters
(3.69), the second moment of the last spin and the product of two last spins change by at most
`ε` between `t = 0` and `t = 1`, then the replica-symmetric equations (3.69), (3.76), (3.77) hold
with accuracy `ε`. The increments are needed only when there is a constraint, and may use that
the quenched overlaps at `t = 1` are `ρ` and `q`. -/
theorem abs_sub_rsEquations_le_of_cavity_increment_le {N M : ℕ} {κ h D ε : ℝ} (hκ0 : 0 < κ)
    (hM : M ≤ 10 * (N + 1)) {u : ℝ → ℝ} (huc : ConcaveOn ℝ Set.univ u) (hu0 : ∀ x, u x ≤ 0)
    (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (hD1 : ∀ x, |deriv u x| ≤ D) {D₂ : ℝ}
    (hD2 : ∀ x, |deriv (deriv u) x| ≤ D₂) (hε : 0 ≤ ε) :
    let P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) → Measure (ℝ^(N + 1)) := fun d =>
      volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
    let ρ : ℝ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂P
    let q : ℝ := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P
    let r : ℝ := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
    let rBar : ℝ := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
    let a : ℝ := 2 * κ + r - rBar
    (0 < M →
      ∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
        ∂(cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d]) ∂cavLaw[N, M, r.toNNReal] = ρ →
      ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d])
        ∂cavLaw[N, M, r.toNNReal] = q →
      ∀ i j : Fin 2,
      |(∫ d, ∫ σ : Fin 2 → ℝ^(N + 1), (σ i) (Fin.last N) * (σ j) (Fin.last N)
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d])
            ∂cavLaw[N, M, r.toNNReal]) -
          ∫ d, ∫ σ : Fin 2 → ℝ^(N + 1), (σ i) (Fin.last N) * (σ j) (Fin.last N)
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r.toNNReal, rBar, 0, u, d])
            ∂cavLaw[N, M, r.toNNReal]| ≤ ε) →
    0 < a ∧ |ρ - (a⁻¹ + (r + h ^ 2) / a ^ 2)| ≤ ε ∧ |q - (r + h ^ 2) / a ^ 2| ≤ ε := by
  intro P G ρ q r rBar a hinc
  have hum : Measurable u := hu1.continuous.measurable
  obtain ⟨hr0, -, hrr, -⟩ : 0 ≤ r ∧ _ ∧ rBar ≤ r ∧ _ :=
    shcherbinaTirozzi_rsParameters_bounds huc hu1 hu2 hD1 hD2
      (show (0 : ℝ) ≤ M / (N + 1) by positivity) q (Real.sqrt (ρ - q))
  have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := hrr.trans_eq hcoe.symm
  -- Proposition 3.2.4: the residuals are increments between `t = 0` and `t = 1`
  obtain ⟨ha_pos, hres_ρ, hres_q⟩ :=
    shcherbinaTirozzi_overlaps_sub_decoupled (N := N) (M := M) (κ := κ) (h := h) (D := D)
      (D₂ := D₂) hκ0 hM huc hu0 hu1 hu2 hD1 hD2
  refine ⟨ha_pos, ?_⟩
  set law := cavLaw[N, M, r.toNNReal] with hlaw
  let Gc (s : ℝ) (d : CavDis[N, M]) := cavGibbs[N, M, κ, h, r.toNNReal, rBar, s, u, d]
  let pair (i j : Fin 2) (ν : Measure (ℝ^(N + 1))) :=
    ∫ σ : Fin 2 → ℝ^(N + 1), (σ i) (Fin.last N) * (σ j) (Fin.last N) ∂(Measure.pi fun _ => ν)
  have hself (ν : Measure (ℝ^(N + 1))) [IsProbabilityMeasure ν] :
      pair 0 0 ν = ∫ x, x (Fin.last N) ^ 2 ∂ν := by
    simp only [pair, ← sq]
    exact integral_pi_eval ν (0 : Fin 2) (fun x : ℝ^(N + 1) => x (Fin.last N) ^ 2) (by fun_prop)
  have hmul (ν : Measure (ℝ^(N + 1))) [IsProbabilityMeasure ν] :
      pair 0 1 ν = (∫ x, x (Fin.last N) ∂ν) ^ 2 :=
    (integral_pi_fin_two_mul_fun ν (fun x => x (Fin.last N)) fun x => x (Fin.last N)).trans
      (sq _).symm
  have hG (e) : IsProbabilityMeasure (G e) :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 (fun _ => hum) (fun _ => hu0) _ _
  have hG₀ (y) (e : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
      IsProbabilityMeasure (Gc 0 (y, e)) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr' zero_le_one (fun _ => hum)
      (fun _ => hu0) _ _
  have hone (Φ : Measure (ℝ^(N + 1)) → ℝ) : ∫ d, Φ (Gc 1 d) ∂law = ∫ e, Φ (G e) ∂P :=
    integral_apply_shcherbinaTirozziCavity_one κ h r.toNNReal rBar (fun _ => u)
      (gaussianReal 0 r.toNNReal) P Φ
  have hzero (i j : Fin 2) : ∫ d, pair i j (Gc 0 d) ∂law =
      ∫ y, ∫ e, pair i j (Gc 0 (y, e)) ∂P ∂(gaussianReal 0 r.toNNReal) :=
    integral_prod _ (integrable_integral_pi_shcherbinaTirozziCavity (R := Fin 2) (N := N) (M := M)
      (h := h) hκ0 r.toNNReal hrr' ⟨le_rfl, zero_le_one⟩ hu0 hu1 hD1
      (f := fun _ σ => (σ i) (Fin.last N) * (σ j) (Fin.last N)) (C := 1) (m := 2)
      (fun _ σ => by simpa [Fin.prod_univ_two] using
        abs_prod_apply_le_prod_one_add_norm_pow σ (j := Fin.last N) ![i, j]) (by fun_prop))
  have hinc' (i j : Fin 2) :
      |(∫ d, pair i j (Gc 1 d) ∂law) - ∫ d, pair i j (Gc 0 d) ∂law| ≤ ε := by
    rcases Nat.eq_zero_or_pos M with hM0 | hM0
    · -- without constraints the cavity path is constant
      subst hM0
      refine (congrArg abs (integral_apply_shcherbinaTirozziCavity_sub_eq_zero_of_no_constraint
        κ h u ?_ ?_ 1 0 (pair i j))).trans_le (abs_zero.trans_le hε)
      · simp [r, shcherbinaTirozziR]
      · simp [rBar, shcherbinaTirozziRBar]
    · exact hinc hM0 (hone fun μ => ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂μ)
        ((integral_integral_pi_overlap_shcherbinaTirozziCavity_one hκ0 (fun _ => hum)
          (fun _ => hu0) (0 : Fin 2) 1 P _).trans (ite_eq_right (by decide))) i j
  have hρ := hinc' 0 0
  have hq := hinc' 0 1
  rw [hone, hzero] at hρ hq
  simp only [hself, hmul] at hρ hq
  simp only [Gc, hcoe] at hρ hq
  exact ⟨(congrArg abs hres_ρ).trans_le hρ, (congrArg abs hres_q).trans_le hq⟩

/-- **Talagrand, Proposition 3.2.12 (Eq. (3.115)):** at the physical parameters `(q, ρ, r, r̄)`
for the Shcherbina--Tirozzi model on `ℝ^(N+1)` with `M` constraints (`M ≤ 10 (N + 1)`), the
replica-symmetric equations (3.69), (3.76), (3.77) hold with accuracy `K / √(N + 1)`:
```
|ρ - (1 / a + (r + h²) / a²)| ≤ K / √(N + 1),
|q - (r + h²) / a²| ≤ K / √(N + 1),
```
where `a = 2 κ + r - r̄ > 0`, and `K > 0` depends only on `κ₀, h₀, D`. -/
theorem exists_shcherbinaTirozzi_rsEquations_accuracy (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) →
      let P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) → Measure (ℝ^(N + 1)) := fun d =>
        volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
      let ρ : ℝ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂P
      let q : ℝ := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P
      let c : ℝ := Real.sqrt (ρ - q)
      let r : ℝ := shcherbinaTirozziR u (M / (N + 1)) q c
      let rBar : ℝ := shcherbinaTirozziRBar u (M / (N + 1)) q c
      let a : ℝ := 2 * κ + r - rBar
      0 < a ∧
        |ρ - (a⁻¹ + (r + h ^ 2) / a ^ 2)| ≤ K / Real.sqrt ((N : ℝ) + 1) ∧
        |q - (r + h ^ 2) / a ^ 2| ≤ K / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨Q, hQ0, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_inc, hK_inc, hinc⟩ :=
    exists_abs_shcherbinaTirozziCavity_last_one_sub_zero_le κ₀ h₀ D Q hκ₀
  set B : ℝ := Q + (2 * κ₀)⁻¹ + (10 * D ^ 2 + h₀ ^ 2) / (2 * κ₀) ^ 2
  have hB0 : 0 ≤ B := by positivity
  set K : ℝ := K_inc + 2 * B with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, hK0, fun N M κ h u hκ hh hM huc hu0 hgrow hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 => ?_⟩
  intro P G ρ q c r rBar a
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  -- Physical parameter bounds
  obtain ⟨hq0, hqρ, hρQ, hr0, hrR, hrr, hrr_diff0⟩ :=
    hphys N M κ h D u hκ hh hM huc hu0 hgrow hu1 hu2 hD1 hD2
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have ha_pos : 0 < a := by
    have h : rBar ≤ r := hrr
    change 0 < 2 * κ + r - rBar
    linarith
  refine ⟨ha_pos, ?_⟩
  by_cases hN4 : 4 ≤ N + 1
  swap
  -- For `N + 1 < 4` it is enough that the residuals are bounded.
  · have hsqrt : Real.sqrt ((N : ℝ) + 1) ≤ 2 := by
      have hN : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
      exact Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩
    have hBK : B ≤ K / Real.sqrt ((N : ℝ) + 1) := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      have h2 := mul_le_mul_of_nonneg_left hsqrt hB0
      linarith
    have hres := abs_sub_rsEquations_le_of_bounds hκ₀ hκ hh hq0 hqρ hρQ hr0 hrR hrr
    exact ⟨hres.1.trans hBK, hres.2.trans hBK⟩
  have hKK : K_inc / Real.sqrt ((N : ℝ) + 1) ≤ K / Real.sqrt ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  refine (abs_sub_rsEquations_le_of_cavity_increment_le (N := N) (M := M) (κ := κ) (h := h)
    (D := D) (D₂ := D) (ε := K / Real.sqrt ((N : ℝ) + 1)) hκ0 hM huc hu0 hu1 hu2 hD1 hD2
    (by positivity) ?_).2
  intro hM0
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hM0.ne'
  exact fun hρ1 hq1 i j => (hinc N M κ h q ρ r rBar u hκ hh hq0 hqρ hρQ hM hN4 huc hu0 hgrow hu1 hu2
    hu3 hu4 hD1 hD2 hD3 hD4 (by simp only [r, c, Nat.cast_add_one])
    (by simp only [rBar, c, Nat.cast_add_one]) hρ1 hq1 i j).trans hKK

end Proposition3212

end SpinGlasses
