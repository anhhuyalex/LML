/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinAssembly

/-!
# The Shcherbina--Tirozzi model: Proposition 3.2.10 for `ε₁²` and `ε₁ ε₂`

This file specializes `exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le`
(`CavityLastSpinAssembly.lean`) to `f(σ) = ε₁²` (1 replica) and `f(σ) = ε₁ ε₂` (2 replicas),
obtaining **Talagrand, Proposition 3.2.10** (Eq. (3.107)):
```
|ν_t'(f)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)
```
uniformly in `N, M, t`, with `K` depending only on `κ₀, h₀, D, Q, R, R_diff`.

The uniform second moment of a product of last spins along `ν_{t,s}` is in
`AuxiliaryCavityLastSpinMoments.lean`.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_sq_last_abs_le`: Proposition 3.2.10 for
  `f = ε₁²`.
* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le`: Proposition 3.2.10 for
  `f = ε₁ ε₂`.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_mul_last_pair_sq_le`: a fourth moment
  controls the squared product of an observable and two last spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- **Talagrand, Proposition 3.2.10 (Eq. (3.107)) for a product of two last spins**, with the
replica indices `i` and `j`, which can coincide: along the cavity path `ν_t` on `ℝ^(N+1)` with
`M + 1` constraints (`M ≤ 10 (N + 1)`) at the RS parameters `(r, r̄)` of Eq. (3.69) with
`α = (M + 1) / (N + 1)`,
`|d/dt ν_t(ε_i ε_j)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`,
where `K > 0` depends only on `κ₀, h₀, D, Q` and the number of replicas. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le_of_indices
    {R_rep : Type} [Fintype R_rep] [LinearOrder R_rep] (i j : R_rep) (κ₀ h₀ D Q : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ r rBar : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      ∃ D_val : ℝ, HasDerivAt
          (fun s => ∫ d, ∫ σ : R_rep → ℝ^(N + 1), (σ i) (Fin.last N) * (σ j) (Fin.last N)
            ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, s, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]) D_val t ∧
        |D_val| ≤ K * cavError[N, M + 1, κ, h, r.toNNReal, rBar, t, u, q, ρ] := by
  let R : ℝ := 11 * D ^ 2
  let R_diff : ℝ := 11 * (2 * D ^ 2 + |D|)
  obtain ⟨K₀, hK₀_pos, hmain⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := R_rep)
      κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K_last, hK_last_pos, hK_last_ge, h3100⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  set A : ℝ := Real.sqrt (24 * K_last ^ 5)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set K : ℝ := K₀ * A + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun N M κ h t q ρ r rBar u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1 hu2 hu3
    hu4 hD1 hD2 hD3 hD4 huD hr hrBar => ?_⟩
  have hum : Measurable u := hu1.continuous.measurable
  have hα_le : ((M : ℝ) + 1) / ((N : ℝ) + 1) ≤ 11 := by
    rw [div_le_iff₀ (by positivity)]
    have hM_le : (M : ℝ) ≤ 10 * ((N : ℝ) + 1) := by exact_mod_cast hM
    linarith only [hM_le, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨hr0, hrR, hrr, hdiff⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds huc hu1 hu2 hD1 hD2
    (by positivity) hα_le q (Real.sqrt (ρ - q))
  rw [← hr] at hr0 hrR
  rw [← hr, ← hrBar] at hrr hdiff
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := hrr.trans (Real.le_coe_toNNReal r)
  have hrR' : (r.toNNReal : ℝ) ≤ R := (Real.coe_toNNReal r hr0).trans_le hrR
  -- the squares of products of four last spins have bounded means along the auxiliary path
  have hfour {J : Type} [Fintype J] (k l a b : J) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) := by
    obtain ⟨hi, hb⟩ := h3100 N M κ h t s q ρ rBar r.toNNReal u D hκ hh ht0.le ht1.le
      hs.1.le hs.2.le hrr' hrR' hM huc hu0 hu1 hu2 hD1 hD2
    exact integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq
      ht0.le ht1.le hrr' hum hu0 hK_last_pos
      (inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hK_last_ge) k l a b hi hb
  have hA_sq : A ^ 2 = 24 * K_last ^ 5 := Real.sq_sqrt (by positivity)
  obtain ⟨D_val, hderiv, hbd⟩ := hmain N M κ h t q ρ r rBar u
    (f := fun σ => (σ i) (Fin.last N) * (σ j) (Fin.last N)) hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0
    hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD (by fun_prop)
    (C := 1) (m := 2) (fun σ => by simpa [Fin.prod_univ_two] using
      abs_prod_apply_le_prod_one_add_norm_pow σ (j := Fin.last N) ![i, j])
    hA0 hr hrBar hrR (hdiff.trans (mul_le_mul_of_nonneg_left
      (by linarith only [le_abs_self D]) (by norm_num)))
    (fun o s hs => by
      simpa only [hA_sq, sq (_ : ℝ), mul_assoc] using hfour (some i) (some j) o o s hs)
    (fun a b s hs => by
      simpa only [hA_sq, mul_assoc] using hfour (some (some i)) (some (some j)) a b s hs)
  exact ⟨D_val, hderiv, hbd.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
    (by positivity))⟩

/-- **Talagrand, Proposition 3.2.10 (Eq. (3.107)) for `f = ε₁²`:**
along the cavity path `ν_t` on `ℝ^(N+1)` with `M + 1` constraints (`M ≤ 10 (N + 1)`) at the RS
parameters `(r, r̄)` of Eq. (3.69) with `α = (M + 1) / (N + 1)`,
`|d/dt ν_t(ε₁²)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`,
where `K > 0` depends only on `κ₀, h₀, D, Q`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_sq_last_abs_le
    (κ₀ h₀ D Q : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ r rBar : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      ∃ D_val : ℝ, HasDerivAt
          (fun s => ∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2
            ∂(cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, s, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]) D_val t ∧
        |D_val| ≤ K * cavError[N, M + 1, κ, h, r.toNNReal, rBar, t, u, q, ρ] := by
  obtain ⟨K, hK, hmain⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le_of_indices (0 : Fin 1) 0 κ₀ h₀ D Q hκ₀
  refine ⟨K, hK, fun N M κ h t q ρ r rBar u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1 hu2 hu3 hu4
    hD1 hD2 hD3 hD4 huD hr hrBar => ?_⟩
  obtain ⟨-, -, hrr, -⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds huc hu1 hu2 hD1 hD2
    (show 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) by positivity) le_rfl q (Real.sqrt (ρ - q))
  rw [← hr, ← hrBar] at hrr
  obtain ⟨D_val, hderiv, hbd⟩ := hmain N M κ h t q ρ r rBar u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0
    hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD hr hrBar
  refine ⟨D_val, hderiv.congr_of_eventuallyEq ?_, hbd⟩
  filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := d.1) (hκ₀.trans_le hκ)
    (hrr.trans (Real.le_coe_toNNReal r)) hs.2.le (fun _ => hu1.continuous.measurable)
    (fun _ => hu0) d.2.1 d.2.2
  simp only [← sq]
  exact (integral_pi_eval _ (0 : Fin 1) (fun x : ℝ^(N + 1) => x (Fin.last N) ^ 2)
    (by fun_prop)).symm

/-- **Talagrand, Proposition 3.2.10 (Eq. (3.107)) for `f = ε₁ ε₂`:**
along the cavity path `ν_t` on `ℝ^(N+1)` with `M + 1` constraints (`M ≤ 10 (N + 1)`) at the RS
parameters `(r, r̄)` of Eq. (3.69) with `α = (M + 1) / (N + 1)`,
`|d/dt ν_t(ε₁ ε₂)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`,
where `K > 0` depends only on `κ₀, h₀, D, Q`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le
    (κ₀ h₀ D Q : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ r rBar : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      ∃ D_val : ℝ, HasDerivAt
          (fun s => ∫ d, ∫ σ : Fin 2 → ℝ^(N + 1), (σ 0) (Fin.last N) * (σ 1) (Fin.last N)
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, s, u, d])
            ∂cavLaw[N, M + 1, r.toNNReal]) D_val t ∧
        |D_val| ≤ K * cavError[N, M + 1, κ, h, r.toNNReal, rBar, t, u, q, ρ] :=
  exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le_of_indices (0 : Fin 2) 1 κ₀ h₀ D Q hκ₀

/-- The square of a spin observable times two last spins is bounded by the square root of
the observable's fourth moment along the auxiliary path. The replica labels can coincide. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_mul_last_pair_sq_le
    (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J]
      (N M : ℕ) (κ h t s q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a b : J)
      {F : (J → ℝ^(N + 1) × ℝ) → ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → rBar ≤ r →
      (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) → Measurable F →
      (∀ w : AuxDis[N, M], MemLp F 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)) →
      Integrable (fun w => ∫ σ, F σ ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] →
      Integrable (fun w => ∫ σ, (F σ * ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (F σ * ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
        ∂auxLaw[N, M, r] ≤
        K * Real.sqrt (∫ w, ∫ σ, F σ ^ 4
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
          ∂auxLaw[N, M, r]) := by
  obtain ⟨B, hB, hBκ, hlast⟩ := exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le
    κ₀ h₀ D R hκ₀
  let K := Real.sqrt (24 * B ^ 5)
  refine ⟨K, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro J _ N M κ h t s q ρ rBar r u D₂ a b F hκ hh ht hs hrr hrR hM hconc hu0 hu1 hu2
    hD₁ hD₂ hF hFLp hF₄
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w
  let Y (σ : J → ℝ^(N + 1) × ℝ) := (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)
  have hum := hu1.continuous.measurable
  have hκpos := hκ₀.trans_le hκ
  have hB_lt : B⁻¹ < κ := inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hBκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := s) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hum hu0 hB_lt
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hcoord : Measurable fun p : ℝ^(N + 1) × ℝ => p.1 (Fin.last N) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
      measurable_fst
  have hY : Measurable Y :=
    (hcoord.comp (measurable_pi_apply a)).mul (hcoord.comp (measurable_pi_apply b))
  have hYs (w : AuxDis[N, M]) : MemLp Y 4 (Measure.pi fun _ : J => G w) := by
    have hW : AEStronglyMeasurable (fun p : ℝ^(N + 1) × ℝ => p.1) (G w) :=
      measurable_fst.aestronglyMeasurable
    simpa only [Y, ContinuousLinearMap.mul_apply', sub_zero, Nat.cast_ofNat] using
      memLp_bilin_sub_pi_of_integrable_exp_sq_norm (G w) (ContinuousLinearMap.mul ℝ ℝ) hW hB
        (hstate.2.1 w) hcoord.aestronglyMeasurable hcoord.aestronglyMeasurable
        (fun p => PiLp.norm_apply_le p.1 _) (fun p => PiLp.norm_apply_le p.1 _) 0 a b 4
  obtain ⟨h8i, h8b⟩ :=
    hlast N M κ h t s q ρ rBar r u D₂ hκ hh ht.1 ht.2 hs.1 hs.2 hrr hrR hM hconc hu0
      hu1 hu2 hD₁ hD₂
  have h8 := integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq (R_big := J)
    (N := N) (M := M) (s := s) (q := q) (ρ := ρ) ht.1 ht.2 hrr hum hu0 hB hB_lt
    a b a b h8i h8b
  have h₄Y (σ : J → ℝ^(N + 1) × ℝ) :
      ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N) *
        (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)) ^ 2 = Y σ ^ 4 := by
    dsimp only [Y]
    ring
  simp_rw [h₄Y] at h8
  have hmem_sq (f : (J → ℝ^(N + 1) × ℝ) → ℝ) {μ : Measure (J → ℝ^(N + 1) × ℝ)}
      (hf : MemLp f 4 μ) : MemLp (fun σ => f σ ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).2 ?_
    change Integrable (fun σ => (f σ ^ 2) ^ 2) μ
    simpa only [← pow_mul, Nat.reduceMul, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
      using hf.integrable_norm_pow (by decide)
  let A := Real.sqrt (∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r])
  have hF_nn : 0 ≤ ∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r] :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hmul := abs_integral_integral_mul_le_of_integral_sq_le
    (U := fun _ σ => F σ ^ 2) (V := fun _ σ => Y σ ^ 2)
    (fun w => hmem_sq F (hFLp w)) (fun w => hmem_sq Y (hYs w))
    (hstate.2.2 _ ((hF.pow_const 2).mul (hY.pow_const 2))).aestronglyMeasurable
    (by simpa only [← pow_mul] using hF₄) (by simpa only [← pow_mul] using h8.1)
    (show 0 ≤ A from Real.sqrt_nonneg _) (show 0 ≤ K from Real.sqrt_nonneg _)
    (by
      rw [Real.sq_sqrt hF_nn]
      simp only [← pow_mul, Nat.reduceMul]
      exact le_rfl)
    (by simpa only [K, Real.sq_sqrt (by positivity : 0 ≤ (24 : ℝ) * B ^ 5), ← pow_mul] using h8.2)
  refine ⟨?_, ?_⟩
  · simpa only [mul_pow, Y] using hmul.1
  · simpa only [mul_pow, mul_comm A K, A, G, Y] using (le_abs_self _).trans hmul.2

end SpinGlasses
