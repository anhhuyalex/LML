/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinAssembly
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityLastSpinMoments
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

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
  obtain ⟨K_last, hK_last_pos, hprod⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le (Fin 4) κ₀ h₀ D R hκ₀
  set A : ℝ := Real.sqrt K_last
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
  have hfour {J : Type} [Fintype J] (k l a b : J) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :=
    (hprod N M κ h t s q ρ rBar r.toNNReal u D ![k, l, a, b] hκ hh ⟨ht0.le, ht1.le⟩
      (Ioo_subset_Icc_self hs) hrr' hrR' hM huc hu0 hu1 hu2 hD1 hD2).2
  simp only [Fin.prod_univ_four, Matrix.cons_val] at hfour
  have hA_sq : A ^ 2 = K_last := Real.sq_sqrt hK_last_pos.le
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

end SpinGlasses
