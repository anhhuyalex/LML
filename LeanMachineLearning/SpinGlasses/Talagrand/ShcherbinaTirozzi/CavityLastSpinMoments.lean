/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ReplicaExpMomentTail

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

The uniform second moment of a product of last spins along `ν_{t,s}` is derived from Eq. (3.100)
(`exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le`) through the model-free bound
`MeasureTheory.integrable_and_integral_pi_prod_sq_le_of_exp_sq`.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_sq_last_abs_le`: Proposition 3.2.10 for
  `f = ε₁²`.
* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le`: Proposition 3.2.10 for
  `f = ε₁ ε₂`.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_mul_last_pair_sq_le`: a fourth moment
  controls the squared product of an observable and two last spins.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le`: uniform second
  moment of a product of any finite number of last spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The disorder `((y, (g, g₀)), z)` of the auxiliary cavity system with `M + 1` constraints and
shared Gaussian `z`. -/
local notation "AuxDis[" N ", " M "]" =>
  (ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ

/-- The law of `AuxDis` with `y ~ 𝒩(0, r)` and standard Gaussian `g, g₀, z`. -/
local notation "auxLaw[" N ", " M ", " r "]" =>
  Measure.prod
    (Measure.prod (gaussianReal 0 r)
      (Measure.prod
        (Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    (gaussianReal 0 1)

/-- The cavity field `S_{k,t}` on `ℝ^(N+1)`. -/
local notation "cfield[" N ", " t ", " g ", " k ", " σ "]" =>
  (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k (Fin.castSucc i) * σ (Fin.castSucc i)) +
    Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))

/-- Under `ν_{t,s}`, the second moment of a product of last spins, read on any nonempty finite
family of replicas with repetitions allowed, is bounded in terms of the constant of Eq. (3.100)
and the number of factors only. -/
theorem integral_shcherbinaTirozziAuxCavity_prod_last_sq_le_of_exp_sq
    {R_big I : Type*} [Fintype R_big] [Fintype I] [Nonempty I] {N M : ℕ} {κ h t s q ρ rBar K_last : ℝ} {r : ℝ≥0}
    {u : ℝ → ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrr : rBar ≤ r) (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (hK_last_pos : 0 < K_last) (ha_last : K_last⁻¹ < κ)
    (a : I → R_big) :
    let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 u
        (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
    let S_v : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
      Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
        Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
    let G_aux : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => E_old w p.1 + u (S_v w p)
    Integrable (fun w => ∫ p : ℝ^(N + 1) × ℝ, Real.exp (p.1 (Fin.last N) ^ 2 / K_last)
      ∂(G_aux w)) auxLaw[N, M, r] →
    (∫ w, ∫ p : ℝ^(N + 1) × ℝ, Real.exp (p.1 (Fin.last N) ^ 2 / K_last)
      ∂(G_aux w) ∂auxLaw[N, M, r] ≤ K_last) →
    Integrable (fun w => ∫ σ : R_big → ℝ^(N + 1) × ℝ,
        (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : R_big => G_aux w)) auxLaw[N, M, r] ∧
      ∫ w, ∫ σ : R_big → ℝ^(N + 1) × ℝ,
        (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : R_big => G_aux w) ∂auxLaw[N, M, r] ≤
          (Fintype.card I).factorial * K_last ^ (Fintype.card I + 1) := by
  intro E_old S_v G_aux hlast_i hlast_le
  have hκ0 : 0 < κ := (inv_pos.mpr hK_last_pos).trans ha_last
  have hstate := shcherbinaTirozziAuxCavity_state_properties (R_rep := R_big) (N := N) (M := M)
    (h := h) hκ0 hrr ht0 ht1 hum hu0 ha_last (r := r) (v := s) (q := q) (ρ := ρ)
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G_aux w) := hstate.1 w
  have hcoord : Measurable fun p : ℝ^(N + 1) × ℝ => p.1 (Fin.last N) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      measurable_fst
  have hexp (w : AuxDis[N, M]) : Integrable (fun p : ℝ^(N + 1) × ℝ =>
      Real.exp (p.1 (Fin.last N) ^ 2 / K_last)) (G_aux w) := by
    refine (hstate.2.1 w).mono'
      ((hcoord.pow_const 2).div_const K_last).exp.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine div_le_div_of_nonneg_right ?_ hK_last_pos.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le p.1 (Fin.last N)) 2
  set m := Fintype.card I with hm
  let C : ℝ := (m - 1).factorial * K_last ^ m * m
  have hC : C = m.factorial * K_last ^ m := by
    dsimp only [C]
    rw [← Nat.mul_factorial_pred (n := m) Fintype.card_ne_zero, Nat.cast_mul]
    ring
  have hmom (w : AuxDis[N, M]) :
      ∫ σ : R_big → ℝ^(N + 1) × ℝ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
          ∂(Measure.pi fun _ : R_big => G_aux w) ≤
        C * ∫ p : ℝ^(N + 1) × ℝ, Real.exp (p.1 (Fin.last N) ^ 2 / K_last) ∂(G_aux w) := by
    have h := (integrable_and_integral_pi_prod_sq_le_of_exp_sq (fun _ : R_big => G_aux w) a
      (X := fun _ p => p.1 (Fin.last N)) (fun _ => hcoord) hK_last_pos fun _ => hexp w).2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm] at h
    exact h.trans_eq (by dsimp only [C]; ring)
  have hprodm : Measurable fun σ : R_big → ℝ^(N + 1) × ℝ =>
      (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2 :=
    (Finset.measurable_prod _ fun z _ => hcoord.comp (measurable_pi_apply (a z))).pow_const 2
  have hdom := hlast_i.const_mul C
  have hint : Integrable (fun w => ∫ σ : R_big → ℝ^(N + 1) × ℝ,
      (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2 ∂(Measure.pi fun _ : R_big => G_aux w))
      auxLaw[N, M, r] :=
    hdom.mono' (hstate.2.2 _ hprodm).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hmom w)
  refine ⟨hint, (integral_mono hint hdom hmom).trans ?_⟩
  rw [integral_const_mul, pow_succ, ← mul_assoc, ← hC]
  exact mul_le_mul_of_nonneg_left hlast_le (by dsimp only [C]; positivity)

/-- Under `ν_{t,s}`, the second moment of any 4-fold product of last spins
`ε_{i₁} ε_{i₂} ε_{i₃} ε_{i₄}` is uniformly bounded by `24 * K_last ^ 5` via Eq. (3.100). -/
theorem integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq
    {R_big : Type*} [Fintype R_big] {N M : ℕ} {κ h t s q ρ rBar K_last : ℝ} {r : ℝ≥0}
    {u : ℝ → ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrr : rBar ≤ r) (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (hK_last_pos : 0 < K_last) (ha_last : K_last⁻¹ < κ)
    (i₁ i₂ i₃ i₄ : R_big) :
    let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 u
        (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
    let S_v : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
      Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
        Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
    let G_aux : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => E_old w p.1 + u (S_v w p)
    Integrable (fun w => ∫ p : ℝ^(N + 1) × ℝ, Real.exp (p.1 (Fin.last N) ^ 2 / K_last)
      ∂(G_aux w)) auxLaw[N, M, r] →
    (∫ w, ∫ p : ℝ^(N + 1) × ℝ, Real.exp (p.1 (Fin.last N) ^ 2 / K_last)
      ∂(G_aux w) ∂auxLaw[N, M, r] ≤ K_last) →
    Integrable (fun w => ∫ σ : R_big → ℝ^(N + 1) × ℝ,
        ((σ i₁).1 (Fin.last N) * (σ i₂).1 (Fin.last N) *
          (σ i₃).1 (Fin.last N) * (σ i₄).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : R_big => G_aux w)) auxLaw[N, M, r] ∧
      ∫ w, ∫ σ : R_big → ℝ^(N + 1) × ℝ,
        ((σ i₁).1 (Fin.last N) * (σ i₂).1 (Fin.last N) *
          (σ i₃).1 (Fin.last N) * (σ i₄).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : R_big => G_aux w) ∂auxLaw[N, M, r] ≤ 24 * K_last ^ 5 := by
  intro E_old S_v G_aux hlast_i hlast_le
  have h := integral_shcherbinaTirozziAuxCavity_prod_last_sq_le_of_exp_sq (N := N) (M := M)
    (h := h) (s := s) (q := q) (ρ := ρ) ht0 ht1 hrr hum hu0 hK_last_pos ha_last
    ![i₁, i₂, i₃, i₄] hlast_i hlast_le
  simpa only [Fin.prod_univ_four, Fintype.card_fin, Matrix.cons_val, Nat.reduceAdd,
    show (4 : ℕ).factorial = 24 by rfl, Nat.cast_ofNat] using h

/-- **Talagrand, Proposition 3.2.10 (Eq. (3.107)) for `f = ε₁²`:**
along the cavity path `ν_t` on `ℝ^(N+1)` with `M + 1` constraints (`M ≤ 10 (N + 1)`) at the RS
parameters `(r, r̄)` of Eq. (3.69) with `α = (M + 1) / (N + 1)`,
`|d/dt ν_t(ε₁²)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`,
where `K > 0` depends only on `κ₀, h₀, D, Q`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_sq_last_abs_le
    (κ₀ h₀ D Q : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let c : ℝ := Real.sqrt (ρ - q)
      let Z : ℝ → ℝ := fun y => ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
      let V : ℝ → ℝ := fun y =>
        (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let W : ℝ → ℝ := fun y => (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
        Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let r : ℝ := α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1)
      let rBar : ℝ := α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1)
      let P_full := ((gaussianReal 0 r.toNNReal).prod
        ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      let G_full (s : ℝ) (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :
          Measure (ℝ^(N + 1)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 σ
      ∃ D_val : ℝ, HasDerivAt
          (fun s => ∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(G_full s d) ∂P_full) D_val t ∧
        |D_val| ≤ K *
          (Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1),
              (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => G_full t d) ∂P_full) +
            Real.sqrt (∫ d, ∫ x : ℝ^(N + 1),
              (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full t d) ∂P_full) +
            ((N : ℝ) + 1)⁻¹) := by
  let R : ℝ := 11 * D ^ 2
  let R_diff : ℝ := 11 * (2 * D ^ 2 + |D|)
  obtain ⟨K₀, hK₀_pos, hmain⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := Fin 1)
      κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K_last, hK_last_pos, hK_last_ge, h3100⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  set A : ℝ := Real.sqrt (24 * K_last ^ 5)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set K : ℝ := K₀ * A + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun N M κ h t q ρ u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1 hu2 hu3 hu4
    hD1 hD2 hD3 hD4 huD => ?_⟩
  intro α c Z V W r rBar P_full G_full
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hK_last_lt : K_last⁻¹ < κ :=
    inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hK_last_ge
  have hum : Measurable u := hu1.continuous.measurable
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  obtain ⟨hr0, hrD, hrr, hrBar⟩ :=
    shcherbinaTirozzi_rsParameters_bounds huc hu0 hu1 hu2 hD1 hD2 hα0 q c
  have hα_le : α ≤ 11 := by
    dsimp only [α]
    rw [div_le_iff₀ (by positivity)]
    have hM_le : (M : ℝ) ≤ 10 * ((N : ℝ) + 1) := by exact_mod_cast hM
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hrR : r ≤ R := hrD.trans (mul_le_mul_of_nonneg_right hα_le (sq_nonneg D))
  have hrr_diff : r - rBar ≤ R_diff := by
    calc
      _ ≤ α * (2 * D ^ 2 + D) := by linarith [hrD, hrBar]
      _ ≤ α * (2 * D ^ 2 + |D|) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_abs_self D)) hα0
      _ ≤ R_diff := mul_le_mul_of_nonneg_right hα_le (by positivity)
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rw [hr_coe]; exact hrr
  have hrR' : (r.toNNReal : ℝ) ≤ R := by rw [hr_coe]; exact hrR
  set f : (Fin 1 → ℝ^(N + 1)) → ℝ := fun σ => (σ 0) (Fin.last N) ^ 2
  have hfm : Measurable f :=
    (((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
      (measurable_pi_apply (0 : Fin 1))).pow_const 2
  have hfb : ∀ σ, |f σ| ≤ 1 * ∏ l : Fin 1, (1 + ‖σ l‖) ^ 2 := fun σ => by
    rw [one_mul, Fin.prod_univ_one]
    dsimp only [f]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((show |(σ 0) (Fin.last N)| ≤ ‖σ 0‖ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (σ 0) (Fin.last N)).trans
        (by linarith)) 2
  have hA_sq : A ^ 2 = 24 * K_last ^ 5 := Real.sq_sqrt (by positivity)
  have hA1 : ∀ (o : Option (Fin 1)) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      Integrable (fun w : AuxDis[N, M] => ∫ σ : Option (Fin 1) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2
          ∂(Measure.pi fun _ : Option (Fin 1) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2))))
          auxLaw[N, M, r.toNNReal] ∧
        ∫ w : AuxDis[N, M], ∫ σ : Option (Fin 1) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2
          ∂(Measure.pi fun _ : Option (Fin 1) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)))
          ∂auxLaw[N, M, r.toNNReal] ≤ A ^ 2 := by
    intro o s hs
    obtain ⟨hl_i, hl_le⟩ := h3100 N M κ h t s q ρ rBar r.toNNReal u D hκ hh ht0.le ht1.le
      hs.1.le hs.2.le hrr' hrR' hM huc hu0 hu1 hu2 hD1 hD2
    have h4 :=
      integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq (R_big := Option (Fin 1))
        ht0.le ht1.le hrr' hum hu0 hK_last_pos hK_last_lt (some 0) (some 0) o o hl_i hl_le
    rw [hA_sq]
    have heq : ∀ σ : Option (Fin 1) → ℝ^(N + 1) × ℝ,
        (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2 =
        ((σ (some 0)).1 (Fin.last N) * (σ (some 0)).1 (Fin.last N) *
          (σ o).1 (Fin.last N) * (σ o).1 (Fin.last N)) ^ 2 := fun σ => by
      dsimp only [f]; ring
    simp_rw [heq]
    exact h4
  have hA2 : ∀ (a b : Option (Option (Fin 1))) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      Integrable (fun w : AuxDis[N, M] => ∫ σ : Option (Option (Fin 1)) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some (some l))).1) *
            ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : Option (Option (Fin 1)) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2))))
          auxLaw[N, M, r.toNNReal] ∧
        ∫ w : AuxDis[N, M], ∫ σ : Option (Option (Fin 1)) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some (some l))).1) *
            ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : Option (Option (Fin 1)) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)))
          ∂auxLaw[N, M, r.toNNReal] ≤ A ^ 2 := by
    intro a b s hs
    obtain ⟨hl_i, hl_le⟩ := h3100 N M κ h t s q ρ rBar r.toNNReal u D hκ hh ht0.le ht1.le
      hs.1.le hs.2.le hrr' hrR' hM huc hu0 hu1 hu2 hD1 hD2
    have h4 :=
      integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq
        (R_big := Option (Option (Fin 1)))
        ht0.le ht1.le hrr' hum hu0 hK_last_pos hK_last_lt
        (some (some 0)) (some (some 0)) a b hl_i hl_le
    rw [hA_sq]
    have heq : ∀ σ : Option (Option (Fin 1)) → ℝ^(N + 1) × ℝ,
        (f (fun l => (σ (some (some l))).1) * ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2 =
        ((σ (some (some 0))).1 (Fin.last N) * (σ (some (some 0))).1 (Fin.last N) *
          (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)) ^ 2 := fun σ => by
      dsimp only [f]; ring
    simp_rw [heq]
    exact h4
  obtain ⟨D_val, hderiv, hbd⟩ := hmain N M κ h t q ρ u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1
    hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD hfm hfb hA0 hrR hrr_diff hA1 hA2
  -- Identify `Fin 1` integral with single-replica integral for all `s ∈ [0, 1]`
  have hfun_eq : (fun s => ∫ d, ∫ σ : Fin 1 → ℝ^(N + 1), f σ
        ∂(Measure.pi fun _ : Fin 1 => G_full s d) ∂P_full) =ᶠ[𝓝 t]
      (fun s => ∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(G_full s d) ∂P_full) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    have : IsProbabilityMeasure (G_full s d) :=
        isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr' hs.2.le hum hu0 d.2.1 d.2.2
    exact integral_pi_eval (G_full s d) (0 : Fin 1)
      (fun x : ℝ^(N + 1) => x (Fin.last N) ^ 2)
      (((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).pow_const
        2).aestronglyMeasurable
  refine ⟨D_val, hderiv.congr_of_eventuallyEq hfun_eq.symm, hbd.trans ?_⟩
  refine mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)

/-- **Talagrand, Proposition 3.2.10 (Eq. (3.107)) for `f = ε₁ ε₂`:**
along the cavity path `ν_t` on `ℝ^(N+1)` with `M + 1` constraints (`M ≤ 10 (N + 1)`) at the RS
parameters `(r, r̄)` of Eq. (3.69) with `α = (M + 1) / (N + 1)`,
`|d/dt ν_t(ε₁ ε₂)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`,
where `K > 0` depends only on `κ₀, h₀, D, Q`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le
    (κ₀ h₀ D Q : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let c : ℝ := Real.sqrt (ρ - q)
      let Z : ℝ → ℝ := fun y => ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
      let V : ℝ → ℝ := fun y =>
        (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let W : ℝ → ℝ := fun y => (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
        Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let r : ℝ := α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1)
      let rBar : ℝ := α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1)
      let P_full := ((gaussianReal 0 r.toNNReal).prod
        ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      let G_full (s : ℝ) (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :
          Measure (ℝ^(N + 1)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 σ
      ∃ D_val : ℝ, HasDerivAt
          (fun s => ∫ d, ∫ σ : Fin 2 → ℝ^(N + 1),
            (σ 0) (Fin.last N) * (σ 1) (Fin.last N)
            ∂(Measure.pi fun _ : Fin 2 => G_full s d) ∂P_full) D_val t ∧
        |D_val| ≤ K *
          (Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1),
              (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => G_full t d) ∂P_full) +
            Real.sqrt (∫ d, ∫ x : ℝ^(N + 1),
              (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full t d) ∂P_full) +
            ((N : ℝ) + 1)⁻¹) := by
  let R : ℝ := 11 * D ^ 2
  let R_diff : ℝ := 11 * (2 * D ^ 2 + |D|)
  obtain ⟨K₀, hK₀_pos, hmain⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := Fin 2)
      κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K_last, hK_last_pos, hK_last_ge, h3100⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  set A : ℝ := Real.sqrt (24 * K_last ^ 5)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set K : ℝ := K₀ * A + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun N M κ h t q ρ u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1 hu2 hu3 hu4
    hD1 hD2 hD3 hD4 huD => ?_⟩
  intro α c Z V W r rBar P_full G_full
  have hK_last_lt : K_last⁻¹ < κ :=
    inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hK_last_ge
  have hum : Measurable u := hu1.continuous.measurable
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  obtain ⟨hr0, hrD, hrr, hrBar⟩ :=
    shcherbinaTirozzi_rsParameters_bounds huc hu0 hu1 hu2 hD1 hD2 hα0 q c
  have hα_le : α ≤ 11 := by
    dsimp only [α]
    rw [div_le_iff₀ (by positivity)]
    have hM_le : (M : ℝ) ≤ 10 * ((N : ℝ) + 1) := by exact_mod_cast hM
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hrR : r ≤ R := hrD.trans (mul_le_mul_of_nonneg_right hα_le (sq_nonneg D))
  have hrr_diff : r - rBar ≤ R_diff := by
    calc
      _ ≤ α * (2 * D ^ 2 + D) := by linarith [hrD, hrBar]
      _ ≤ α * (2 * D ^ 2 + |D|) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_abs_self D)) hα0
      _ ≤ R_diff := mul_le_mul_of_nonneg_right hα_le (by positivity)
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rw [hr_coe]; exact hrr
  have hrR' : (r.toNNReal : ℝ) ≤ R := by rw [hr_coe]; exact hrR
  set f : (Fin 2 → ℝ^(N + 1)) → ℝ := fun σ => (σ 0) (Fin.last N) * (σ 1) (Fin.last N)
  have hfm : Measurable f :=
    (((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
      (measurable_pi_apply (0 : Fin 2))).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
        (measurable_pi_apply (1 : Fin 2)))
  have hfb : ∀ σ, |f σ| ≤ 1 * ∏ l : Fin 2, (1 + ‖σ l‖) ^ 1 := fun σ => by
    rw [one_mul, Fin.prod_univ_two, pow_one, pow_one]
    dsimp only [f]
    rw [abs_mul]
    have h0 : |(σ 0) (Fin.last N)| ≤ 1 + ‖σ 0‖ :=
      (show |(σ 0) (Fin.last N)| ≤ ‖σ 0‖ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (σ 0) (Fin.last N)).trans
        (by linarith)
    have h1 : |(σ 1) (Fin.last N)| ≤ 1 + ‖σ 1‖ :=
      (show |(σ 1) (Fin.last N)| ≤ ‖σ 1‖ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (σ 1) (Fin.last N)).trans
        (by linarith)
    exact mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
  have hA_sq : A ^ 2 = 24 * K_last ^ 5 := Real.sq_sqrt (by positivity)
  have hA1 : ∀ (o : Option (Fin 2)) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      Integrable (fun w : AuxDis[N, M] => ∫ σ : Option (Fin 2) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2
          ∂(Measure.pi fun _ : Option (Fin 2) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2))))
          auxLaw[N, M, r.toNNReal] ∧
        ∫ w : AuxDis[N, M], ∫ σ : Option (Fin 2) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2
          ∂(Measure.pi fun _ : Option (Fin 2) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)))
          ∂auxLaw[N, M, r.toNNReal] ≤ A ^ 2 := by
    intro o s hs
    obtain ⟨hl_i, hl_le⟩ := h3100 N M κ h t s q ρ rBar r.toNNReal u D hκ hh ht0.le ht1.le
      hs.1.le hs.2.le hrr' hrR' hM huc hu0 hu1 hu2 hD1 hD2
    have h4 :=
      integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq (R_big := Option (Fin 2))
        ht0.le ht1.le hrr' hum hu0 hK_last_pos hK_last_lt (some 0) (some 1) o o hl_i hl_le
    rw [hA_sq]
    have heq : ∀ σ : Option (Fin 2) → ℝ^(N + 1) × ℝ,
        (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2 =
        ((σ (some 0)).1 (Fin.last N) * (σ (some 1)).1 (Fin.last N) *
          (σ o).1 (Fin.last N) * (σ o).1 (Fin.last N)) ^ 2 := fun σ => by
      dsimp only [f]; ring
    simp_rw [heq]
    exact h4
  have hA2 : ∀ (a b : Option (Option (Fin 2))) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      Integrable (fun w : AuxDis[N, M] => ∫ σ : Option (Option (Fin 2)) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some (some l))).1) *
            ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : Option (Option (Fin 2)) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2))))
          auxLaw[N, M, r.toNNReal] ∧
        ∫ w : AuxDis[N, M], ∫ σ : Option (Option (Fin 2)) → ℝ^(N + 1) × ℝ,
          (f (fun l => (σ (some (some l))).1) *
            ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : Option (Option (Fin 2)) =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 u
                  (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                  Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)))
          ∂auxLaw[N, M, r.toNNReal] ≤ A ^ 2 := by
    intro a b s hs
    obtain ⟨hl_i, hl_le⟩ := h3100 N M κ h t s q ρ rBar r.toNNReal u D hκ hh ht0.le ht1.le
      hs.1.le hs.2.le hrr' hrR' hM huc hu0 hu1 hu2 hD1 hD2
    have h4 :=
      integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq
        (R_big := Option (Option (Fin 2)))
        ht0.le ht1.le hrr' hum hu0 hK_last_pos hK_last_lt
        (some (some 0)) (some (some 1)) a b hl_i hl_le
    rw [hA_sq]
    have heq : ∀ σ : Option (Option (Fin 2)) → ℝ^(N + 1) × ℝ,
        (f (fun l => (σ (some (some l))).1) * ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2 =
        ((σ (some (some 0))).1 (Fin.last N) * (σ (some (some 1))).1 (Fin.last N) *
          (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)) ^ 2 := fun σ => by
      dsimp only [f]; ring
    simp_rw [heq]
    exact h4
  obtain ⟨D_val, hderiv, hbd⟩ := hmain N M κ h t q ρ u hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1
    hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD hfm hfb hA0 hrR hrr_diff hA1 hA2
  refine ⟨D_val, hderiv, hbd.trans ?_⟩
  refine mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)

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
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 u
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
      let S : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
        Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let Y (σ : J → ℝ^(N + 1) × ℝ) := (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)
      (∀ w, MemLp F 4 (Measure.pi fun _ : J => G w)) →
      Integrable (fun w => ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] →
      Integrable (fun w => ∫ σ, (F σ * Y σ) ^ 2 ∂(Measure.pi fun _ : J => G w))
        auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, (F σ * Y σ) ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
        K * Real.sqrt (∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) := by
  obtain ⟨B, hB, hBκ, hlast⟩ := exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le
    κ₀ h₀ D R hκ₀
  let K := Real.sqrt (24 * B ^ 5)
  refine ⟨K, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro J _ N M κ h t s q ρ rBar r u D₂ a b F hκ hh ht hs hrr hrR hM hconc hu0 hu1 hu2
    hD₁ hD₂ hF E_old S G Y hFLp hF₄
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
    (by simp only [A, Real.sq_sqrt hF_nn, ← pow_mul, Nat.reduceMul, le_refl])
    (by simpa only [K, Real.sq_sqrt (by positivity : 0 ≤ (24 : ℝ) * B ^ 5), ← pow_mul] using h8.2)
  refine ⟨?_, ?_⟩
  · simpa only [mul_pow] using hmul.1
  · simpa only [mul_pow, mul_comm A K, A] using (le_abs_self _).trans hmul.2

/-- The second moment of a product of last spins is uniformly bounded along the auxiliary
path. The constant depends on the number of factors, and the labels can repeat. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J]
      (N M : ℕ) (κ h t s q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a : I → J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → rBar ≤ r →
      (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 u
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
      let S : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
        Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let Y (σ : J → ℝ^(N + 1) × ℝ) := ∏ z, (σ (a z)).1 (Fin.last N)
      (∀ w, MemLp Y 2 (Measure.pi fun _ : J => G w)) ∧
      Integrable (fun w => ∫ σ, Y σ ^ 2 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, Y σ ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤ K := by
  obtain ⟨L, hL, hLκ, hlast⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  let C : ℝ := (Fintype.card I).factorial * L ^ (Fintype.card I + 1)
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, ?_⟩
  intro J _ N M κ h t s q ρ rBar r u D₂ a hκ hh ht hs hrr hrR hM hconc hu0 hu1 hu2 hDu hD₂
    E_old S G Y
  have hκpos := hκ₀.trans_le hκ
  have hL_lt : L⁻¹ < κ := inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hLκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := s) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0 hL_lt
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hYm : Measurable Y := Finset.measurable_prod _ fun z _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      measurable_fst).comp (measurable_pi_apply (a z))
  have hsq : Integrable (fun w => ∫ σ, Y σ ^ 2 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
      (∫ w, ∫ σ, Y σ ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤ max 1 C := by
    rcases isEmpty_or_nonempty I with hI | hI
    · have h1 (σ : J → ℝ^(N + 1) × ℝ) : Y σ ^ 2 = 1 := by
        simp only [Y, Finset.univ_eq_empty, Finset.prod_empty, one_pow]
      simp only [h1, integral_const, probReal_univ, one_smul]
      exact ⟨integrable_const _, le_max_left _ _⟩
    obtain ⟨hEi, hEb⟩ := hlast N M κ h t s q ρ rBar r u D₂ hκ hh ht.1 ht.2 hs.1 hs.2 hrr hrR
      hM hconc hu0 hu1 hu2 hDu hD₂
    have h := integral_shcherbinaTirozziAuxCavity_prod_last_sq_le_of_exp_sq (N := N) (M := M)
      (h := h) (s := s) (q := q) (ρ := ρ) ht.1 ht.2 hrr hu1.continuous.measurable hu0 hL hL_lt a
      hEi hEb
    exact ⟨h.1, h.2.trans (le_max_right _ _)⟩
  have hYi (w : AuxDis[N, M]) : Integrable (fun σ => Y σ ^ 2) (Measure.pi fun _ : J => G w) := by
    rcases isEmpty_or_nonempty I with hI | hI
    · have h1 (σ : J → ℝ^(N + 1) × ℝ) : Y σ ^ 2 = 1 := by
        simp only [Y, Finset.univ_eq_empty, Finset.prod_empty, one_pow]
      simp only [h1]
      exact integrable_const _
    have hcoord : Measurable fun p : ℝ^(N + 1) × ℝ => p.1 (Fin.last N) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
        measurable_fst
    have hexp : Integrable (fun p : ℝ^(N + 1) × ℝ =>
        Real.exp (p.1 (Fin.last N) ^ 2 / L)) (G w) := by
      refine (hstate.2.1 w).mono' ((hcoord.pow_const 2).div_const L).exp.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine div_le_div_of_nonneg_right ?_ hL.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le p.1 (Fin.last N)) 2
    exact (integrable_and_integral_pi_prod_sq_le_of_exp_sq (fun _ : J => G w) a
      (X := fun _ p => p.1 (Fin.last N)) (fun _ => hcoord) hL fun _ => hexp).1
  exact ⟨fun w => (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 (hYi w), hsq⟩

end SpinGlasses
