/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianConvexConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint
import LeanMachineLearning.ForMathlib.Analysis.Convex.Measurable
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDrift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
import LeanMachineLearning.ForMathlib.Probability.Moments.SquaredNormConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail

/-!
# The Shcherbina--Tirozzi model: uniform-in-`t` overlap concentration along the cavity path

Along the cavity path `H_{N,M,t}` of Eq. (3.61) on `ℝ^(N+1)`, Talagrand's Section 3.1 overlap
concentration (Theorem 3.1.18) holds uniformly in `t ∈ [0, 1]`, giving Eq. (3.111):
```
ν_t ((R_{1,1} - ρ_t) ^ (2 k)) ≤ (K k / (N + 1)) ^ k,
ν_t ((R_{1,2} - q_t) ^ (2 k)) ≤ (K k / (N + 1)) ^ k,
```
for `4 k ≤ N + 1`, where `q_t = ν_t(R_{1,2})`, `ρ_t = ν_t(R_{1,1})`, and `K` depends only on
`κ₀, h₀, D, R, R_diff`.

The proof follows Section 3.1 word for word with the cavity radius
`B^*_{cav}(y, g, g₀) = (N + 1) + √(∑_{k,i} g_{k,i}²) + ∑_i g₀_i² + y²`:
1. Quenched exponential moment `⟨exp (κ ‖σ‖² / 2)⟩_t ≤ exp (K₁ B^*_{cav})` and `2k`-th norm
   moments `⟨‖σ‖^{2k}⟩_t ≤ (K₉ B^*_{cav})^k` for `k ≤ 4(N+1)`.
2. Quenched Maurey concentration for `R_{1,2} - ⟨R_{1,2}⟩_t` and `R_{1,1} - ⟨R_{1,1}⟩_t`.
3. Disorder gradient bound for `⟨R_{1,1}⟩_t` and `⟨R_{1,2}⟩_t` as functions of `(y, g, g₀)`.
4. Gaussian concentration on the convex good disorder set `{B^*_{cav} ≤ L(N+1), ‖g‖ ≤ √(L(N+1))}`
   for `(y/√r, g, g₀)` (or `(g, g₀)` when `r = 0`), combined with the quenched concentration.

Steps 1 and 2 are in this file, step 3 is in `CavityDisorderConcentration.lean`, and step 4 is in
`CavityConcentration.lean`.

## Main declarations

* `SpinGlasses.exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp` and
  `SpinGlasses.exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le`: step 1.
* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_overlap_sub_mean_pow_le` and
  `SpinGlasses.exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_mean_pow_le`: step 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Matrix
open scoped RealInnerProductSpace Real ENNReal NNReal Matrix.Norms.L2Operator Topology
  SpinGlasses.DisorderNotation

namespace SpinGlasses

local notation "B_cav[" N ", " M "]" d:arg =>
  ((N : ℝ) + 1) + Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), d.2.1 k i ^ 2) +
    (∑ i : Fin (N + 1), d.2.2 i ^ 2) + d.1 ^ 2

section QuenchedMoments

/-- Square integrability of the configuration under the cavity Gibbs measure. -/
theorem memLp_id_shcherbinaTirozziCavityGibbs {N M : ℕ}
    {κ h r rBar t y : ℝ} (hκ : 0 < κ) (hrr : rBar ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    MemLp (fun σ : ℝ^(N + 1) => σ) 2
      ((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ) := by
  have hconf : ∀ σ : ℝ^(N + 1),
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ ≤
        0 + (|h| * ∑ i, |g₀ i| + |y|) * ‖σ‖ - κ * ‖σ‖ ^ 2 := fun σ => by
    rw [zero_add]
    exact neg_shcherbinaTirozziCavityHamiltonian_le κ h y hrr ht0 ht1 (fun _ => hu0) g g₀ σ
  exact_mod_cast memLp_of_poly_bound_of_confining hκ
    (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r rBar t y (fun _ => hu) g
      g₀).neg.aestronglyMeasurable hconf
    (f := fun σ : ℝ^(N + 1) => σ) aestronglyMeasurable_id (C := 1) (m := 1) (fun σ => by simp) 2

/-- The negative cavity Hamiltonian is a ridge potential plus a quadratic and a linear term. -/
theorem neg_shcherbinaTirozziCavityHamiltonian_eq_ridge {N M : ℕ} (κ h r rBar t y : ℝ)
    (u : Fin M → ℝ → ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) (σ : ℝ^(N + 1)) :
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ =
      ((∑ k, u k ⟪(WithLp.toLp 2 fun i => (Real.sqrt (N + 1))⁻¹ *
          ((if i = Fin.last N then Real.sqrt t else 1) * g k i) : ℝ^(N + 1)), σ⟫) -
        (1 - t) * (r - rBar) / 2 * ⟪EuclideanSpace.single (Fin.last N) (1 : ℝ), σ⟫ ^ 2) -
      κ * ‖σ‖ ^ 2 + ⟪(WithLp.toLp 2 fun i =>
        h * g₀ i + if i = Fin.last N then Real.sqrt (1 - t) * y else 0 : ℝ^(N + 1)), σ⟫ := by
  have hv (k : Fin M) : ⟪(WithLp.toLp 2 fun i => (Real.sqrt (N + 1))⁻¹ *
      ((if i = Fin.last N then Real.sqrt t else 1) * g k i) : ℝ^(N + 1)), σ⟫ =
      cfield[N, t, g, k, σ] := by
    simp only [EuclideanSpace.inner_toLp_const_mul_eq, Fin.sum_univ_castSucc,
      (Fin.castSucc_lt_last _).ne, ite_true, ite_false, one_mul, mul_assoc]
  simp only [hv]
  have hlast : ⟪EuclideanSpace.single (Fin.last N) (1 : ℝ), σ⟫ = σ (Fin.last N) :=
    (EuclideanSpace.inner_single_left _ _ _).trans (by rw [map_one, one_mul])
  rw [shcherbinaTirozziCavityHamiltonian_def, EuclideanSpace.inner_toLp_mul_add_ite, hlast]
  ring

/-- The norms of the coefficient vectors of the cavity Hamiltonian, summed over the rows. -/
private theorem sum_norm_cavity_row_le {N M : ℕ} {t s κ₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hκ₀ : 0 < κ₀) (hs : s ^ 2 ≤ κ₀⁻¹) (hM : M ≤ 11 * (N + 1))
    (g : Fin M → Fin (N + 1) → ℝ) :
    s * ∑ k, ‖(WithLp.toLp 2 fun i => (Real.sqrt (N + 1))⁻¹ *
        ((if i = Fin.last N then Real.sqrt t else 1) * g k i) : ℝ^(N + 1))‖ ≤
      Real.sqrt (11 / κ₀) * Real.sqrt (∑ k, ∑ i, g k i ^ 2) := by
  set v : Fin M → ℝ^(N + 1) := fun k => WithLp.toLp 2 fun i => (Real.sqrt (N + 1))⁻¹ *
    ((if i = Fin.last N then Real.sqrt t else 1) * g k i) with hv
  have hn (k : Fin M) : ‖v k‖ ^ 2 ≤ ((N : ℝ) + 1)⁻¹ * ∑ i, g k i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hv, mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N + 1)]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) (by positivity)
    split
    · rwa [Real.sq_sqrt ht0]
    · rw [one_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖v k‖)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hM' : (M : ℝ) * ((N : ℝ) + 1)⁻¹ ≤ 11 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    exact_mod_cast hM
  have hS : 0 ≤ ∑ k, ∑ i, g k i ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ k, ‖v k‖) ^ 2 ≤ 11 * ∑ k, ∑ i, g k i ^ 2 := by
    refine (hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hn k)
      (Nat.cast_nonneg M))).trans ?_
    rw [← Finset.mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM' hS
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul hs h1 (sq_nonneg _) (by positivity)

/-- The norm of the linear coefficient of the cavity Hamiltonian. -/
private theorem norm_sq_cavity_drift_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h y : ℝ)
    (g₀ : Fin (N + 1) → ℝ) :
    ‖(WithLp.toLp 2 fun i => h * g₀ i + if i = Fin.last N then Real.sqrt (1 - t) * y else 0 :
        ℝ^(N + 1))‖ ^ 2 ≤ 2 * (h ^ 2 * ∑ i, g₀ i ^ 2 + y ^ 2) := by
  have h1 : (Real.sqrt (1 - t) * y) ^ 2 ≤ y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 ht1)]
    exact mul_le_of_le_one_left (sq_nonneg y) (sub_le_self 1 ht0)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => add_sq_le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_pow h, ← Finset.mul_sum, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  linarith only [h1]

/-- **Quenched exponential squared-norm bound along the cavity path, with one potential per
constraint:** if `-(A k + D |x|) ≤ u k x ≤ 0`, then
`⟨exp (κ ‖σ‖² / 2)⟩_t ≤ exp (K₁ * B_cav(y, g, g₀) + ∑ k, A k)` uniformly in `t ∈ [0, 1]`, with `K₁`
depending only on `κ₀, h₀, D, R_diff`. -/
theorem exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp_sum
    (κ₀ h₀ D R_diff : ℝ) (hκ₀ : 0 < κ₀) (hD : 0 ≤ D) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (N M : ℕ) (κ h r rBar t y : ℝ) (u : Fin M → ℝ → ℝ) (A : Fin M → ℝ)
      (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → r - rBar ≤ R_diff →
      M ≤ 11 * (N + 1) → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -(A k + D * |x|) ≤ u k x) →
      Integrable (fun σ : ℝ^(N + 1) => Real.exp (κ / 2 * ‖σ‖ ^ 2)) (volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) ∧
        ∫ σ : ℝ^(N + 1), Real.exp (κ / 2 * ‖σ‖ ^ 2) ∂(volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) ≤
          Real.exp (K₁ * (((N : ℝ) + 1) + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + (∑ i, g₀ i ^ 2) +
            y ^ 2) + ∑ k, A k) := by
  refine ⟨1 + D * Real.sqrt (11 / κ₀) + max R_diff 0 / (4 * κ₀) + (h₀ ^ 2 + 1) / κ₀,
    by positivity, fun N M κ h r rBar t y u A g g₀ hκ hh ht0 ht1 hrr hR hM hu hu0 hub => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hq : 0 ≤ (1 - t) * (r - rBar) := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)
  simp only [neg_shcherbinaTirozziCavityHamiltonian_eq_ridge]
  obtain ⟨h1, h2⟩ := integral_exp_half_sq_norm_tilted_ridge_le hκ0 hu hu0 hD hub
    (div_nonneg hq two_pos.le) (fun k => (WithLp.toLp 2 fun i => (Real.sqrt (N + 1))⁻¹ *
      ((if i = Fin.last N then Real.sqrt t else 1) * g k i) : ℝ^(N + 1)))
    (EuclideanSpace.single (Fin.last N) (1 : ℝ)) (WithLp.toLp 2 fun i =>
      h * g₀ i + if i = Fin.last N then Real.sqrt (1 - t) * y else 0)
  refine ⟨h1, h2.trans ?_⟩
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2pow : (2 : ℝ) ^ ((finrank ℝ (ℝ^(N + 1)) : ℝ) / 2) ≤ Real.exp ((N : ℝ) + 1) := by
    rw [finrank_euclideanSpace_fin, ← Real.exp_one_rpow]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (?_ : _ ≤ (N : ℝ) + 1)).trans
      (Real.rpow_le_rpow two_pos.le (by linarith only [Real.add_one_le_exp (1 : ℝ)])
        (by positivity))
    push_cast
    linarith only [hn]
  refine (mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le).trans ?_
  have he : ‖EuclideanSpace.single (Fin.last N) (1 : ℝ)‖ = 1 := by simp
  rw [← Real.exp_add, Real.exp_le_exp, he, one_pow]
  have hrow := mul_le_mul_of_nonneg_left (sum_norm_cavity_row_le ht0 ht1 hκ₀
    (s := (Real.sqrt (2 * κ))⁻¹) (by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      exact inv_anti₀ hκ₀ (by linarith only [hκ, hκ0])) hM g) hD
  set T : ℝ := ∑ i, g₀ i ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdrift : ‖(WithLp.toLp 2 fun i => h * g₀ i +
      if i = Fin.last N then Real.sqrt (1 - t) * y else 0 : ℝ^(N + 1))‖ ^ 2 / (2 * κ) ≤
      (h₀ ^ 2 + 1) / κ₀ * (T + y ^ 2) := by
    have hh2 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (neg_le_of_abs_le hh) (le_of_abs_le hh)
    rw [div_mul_eq_mul_div]
    refine (div_le_div₀ (by positivity) (norm_sq_cavity_drift_le ht0 ht1 h y g₀)
      (by positivity) (mul_le_mul_of_nonneg_left hκ two_pos.le)).trans ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
    refine div_le_div_of_nonneg_right ?_ hκ₀.le
    linarith only [mul_le_mul_of_nonneg_right hh2 hT, hT, mul_nonneg (sq_nonneg h₀) (sq_nonneg y)]
  have hlast : (1 - t) * (r - rBar) / 2 * (1 / (2 * κ)) ≤ max R_diff 0 / (4 * κ₀) := by
    rw [div_mul_div_comm, mul_one]
    exact div_le_div₀ (le_max_right _ _) (((mul_le_of_le_one_left (sub_nonneg.2 hrr)
      (sub_le_self 1 ht0)).trans hR).trans (le_max_left _ _)) (by positivity)
      (by linarith only [hκ])
  have hpos : 0 ≤ (Real.sqrt (∑ k, ∑ i, g k i ^ 2) + T + y ^ 2) +
      D * Real.sqrt (11 / κ₀) * ((N : ℝ) + 1 + T + y ^ 2) + max R_diff 0 / (4 * κ₀) *
        (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + T + y ^ 2) +
      (h₀ ^ 2 + 1) / κ₀ * ((N : ℝ) + 1 + Real.sqrt (∑ k, ∑ i, g k i ^ 2)) := by positivity
  linarith only [hrow, hdrift, hlast, hpos]

/-- **Quenched exponential squared-norm bound along the cavity path (uniform in `t ∈ [0, 1]`):**
`⟨exp (κ ‖σ‖² / 2)⟩_t ≤ exp (K₁ * B_cav(y, g, g₀))` with `K₁` depending only on
`κ₀, h₀, D, R_diff`. -/
theorem exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp
    (κ₀ h₀ D R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (N M : ℕ) (κ h r rBar t y : ℝ) (u : ℝ → ℝ)
      (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) {G : Measure (ℝ^(N + 1))},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → r - rBar ≤ R_diff →
      M ≤ 10 * (N + 1) → Measurable u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      (G = volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ) →
      Integrable (fun σ : ℝ^(N + 1) => Real.exp (κ / 2 * ‖σ‖ ^ 2)) G ∧
        ∫ σ, Real.exp (κ / 2 * ‖σ‖ ^ 2) ∂G ≤
          Real.exp (K₁ * (((N : ℝ) + 1) +
            Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), g k i ^ 2) +
            (∑ i : Fin (N + 1), g₀ i ^ 2) + y ^ 2)) := by
  obtain ⟨K, hK, hb⟩ := exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp_sum
    κ₀ h₀ |D| R_diff hκ₀ (abs_nonneg D)
  refine ⟨K + 10 * |D|, by positivity, fun N M κ h r rBar t y u g g₀ G hκ hh ht0 ht1 hrr hR hM hu
    hu0 hD hG => ?_⟩
  subst hG
  obtain ⟨h1, h2⟩ := hb N M κ h r rBar t y (fun _ => u) (fun _ => |D|) g g₀ hκ hh ht0 ht1 hrr hR
    (by omega) (fun _ => hu) (fun _ => hu0) fun _ x => le_trans (by
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self D)
        (by positivity : 0 ≤ 1 + |x|)]) (hD x)
  refine ⟨h1, h2.trans (Real.exp_le_exp.2 ?_)⟩
  rw [Fin.sum_const, nsmul_eq_mul, add_mul]
  have hM' : (M : ℝ) ≤ 10 * ((N : ℝ) + 1) := by exact_mod_cast hM
  have hT : 0 ≤ ∑ i, g₀ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 ≤ |D| * (Real.sqrt (∑ k, ∑ i, g k i ^ 2) + (∑ i, g₀ i ^ 2) + y ^ 2) := by
    positivity
  linarith only [mul_le_mul_of_nonneg_right hM' (abs_nonneg D), hpos]

/-- **Quenched `2k`-th norm moments along the cavity path (uniform in `t ∈ [0, 1]`):**
for `k ≤ 4 * (N + 1)`, `⟨‖σ‖^{2k}⟩_t ≤ (K₉ * B_cav(y, g, g₀))^k`, with `K₉` depending only on
`κ₀, h₀, D, R_diff`. -/
theorem exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le
    (κ₀ h₀ D R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K₉ : ℝ, 0 ≤ K₉ ∧ ∀ (N M k : ℕ) (κ h r rBar t y : ℝ) (u : ℝ → ℝ)
      (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) {G : Measure (ℝ^(N + 1))},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → r - rBar ≤ R_diff →
      M ≤ 10 * (N + 1) → k ≤ 4 * (N + 1) → Measurable u → (∀ x, u x ≤ 0) →
      (∀ x, -D * (1 + |x|) ≤ u x) →
      (G = volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ) →
      Integrable (fun σ : ℝ^(N + 1) => ‖σ‖ ^ (2 * k)) G ∧
        ∫ σ, ‖σ‖ ^ (2 * k) ∂G ≤
          (K₉ * (((N : ℝ) + 1) +
            Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), g k i ^ 2) +
            (∑ i : Fin (N + 1), g₀ i ^ 2) + y ^ 2)) ^ k := by
  obtain ⟨K₁, hK₁, h317⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp κ₀ h₀ D R_diff hκ₀
  refine ⟨4 / κ₀ * (4 + K₁), by positivity,
    fun N M k κ h r rBar t y u g g₀ G hκ hh ht0 ht1 hrr hrr_diff hM hk hu hu0 hD hG => ?_⟩
  subst hG
  have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := y)
    (hκ₀.trans_le hκ) hrr ht1 (fun _ => hu) (fun _ => hu0) g g₀
  obtain ⟨h1, h2⟩ := h317 N M κ h r rBar t y u g g₀ hκ hh ht0 ht1 hrr hrr_diff hM hu hu0 hD rfl
  obtain ⟨h3, h4⟩ := integrable_and_integral_exp_mul_le_of_le (s := κ₀ / 2) (by fun_prop)
    (ae_of_all _ fun σ : ℝ^(N + 1) => sq_nonneg ‖σ‖) (by linarith) h1
  refine integral_norm_pow_two_mul_le_of_integral_exp_le hκ₀ hK₁ h3
    (h4.trans h2) ?_
  have h5 : (k : ℝ) ≤ 4 * (N + 1) := by exact_mod_cast hk
  have h6 : 0 ≤ ∑ i : Fin (N + 1), g₀ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [Real.sqrt_nonneg (∑ k : Fin M, ∑ i : Fin (N + 1), g k i ^ 2), sq_nonneg y]

end QuenchedMoments

section QuenchedConcentration

/-- **Maurey's inequality for the cavity Gibbs measure:** for concave `u`, `rBar ≤ r`,
`t ≤ 1`, and an `A`-Lipschitz function `f` on `ℝ^(N+1)`,
`⟨(f - ⟨f⟩_t) ^ (2 k)⟩_t ≤ 4 (8 k A² / κ) ^ k`. -/
theorem integral_sub_integral_pow_shcherbinaTirozziCavityGibbs_le {N M : ℕ}
    {κ h r rBar t y : ℝ} (hκ : 0 < κ) (hrr : rBar ≤ r) (ht1 : t ≤ 1)
    {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) {G : Measure (ℝ^(N + 1))}
    (hG : G = volume.tilted
      fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ)
    {f : ℝ^(N + 1) → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ x z, |f x - f z| ≤ A * ‖x - z‖) (k : ℕ) :
    Integrable (fun σ => (f σ - ∫ τ, f τ ∂G) ^ (2 * k)) G ∧
      ∫ σ, (f σ - ∫ τ, f τ ∂G) ^ (2 * k) ∂G ≤ 4 * (8 * k * A ^ 2 / κ) ^ k := by
  subst hG
  have hq : 0 ≤ (1 - t) * (r - rBar) := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)
  have key := integral_sub_integral_pow_le_of_lipschitz (μ₀ := volume) (C := Set.univ)
    (H := shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀)
    convex_univ
    (fun x _ z _ => shcherbinaTirozziCavityHamiltonian_midpoint_gap κ h y hq (fun _ => hu) g g₀ x z)
    hκ hA (fun x _ z _ => hlip x z) k
  simpa only [Measure.restrict_univ] using key

/-- The hypotheses of the general concentration theorems for the cavity Gibbs measure. -/
private theorem concentration_shcherbinaTirozziCavityGibbs {N M : ℕ}
    {κ₀ κ h r rBar t y K₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hrr : rBar ≤ r) (ht1 : t ≤ 1)
    {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (hu0 : ∀ x, u x ≤ 0)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) {G : Measure (ℝ^(N + 1))}
    (hG : G = volume.tilted
      fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ) {k : ℕ}
    (hk : k ≤ N + 1) (hle : Integrable (fun σ : ℝ^(N + 1) => Real.exp (κ / 2 * ‖σ‖ ^ 2)) G ∧
        ∫ σ, Real.exp (κ / 2 * ‖σ‖ ^ 2) ∂G ≤ Real.exp (K₁ * (((N : ℝ) + 1) +
          √(∑ k, ∑ i, g k i ^ 2) + (∑ i, g₀ i ^ 2) + y ^ 2))) :
    IsProbabilityMeasure G ∧
      (k : ℝ) ≤ ((N : ℝ) + 1) + √(∑ k, ∑ i, g k i ^ 2) + (∑ i, g₀ i ^ 2) + y ^ 2 ∧
      (Integrable (fun x : ℝ^(N + 1) => Real.exp (κ₀ / 2 * ‖x‖ ^ 2)) G ∧
        ∫ x, Real.exp (κ₀ / 2 * ‖x‖ ^ 2) ∂G ≤ Real.exp (K₁ * (((N : ℝ) + 1) +
          √(∑ k, ∑ i, g k i ^ 2) + (∑ i, g₀ i ^ 2) + y ^ 2))) ∧
      ∀ {f : ℝ^(N + 1) → ℝ} {A : ℝ}, 0 ≤ A → (∀ x y, |f x - f y| ≤ A * ‖x - y‖) →
        Integrable (fun x => (f x - ∫ y, f y ∂G) ^ (2 * k)) G ∧
          ∫ x, (f x - ∫ y, f y ∂G) ^ (2 * k) ∂G ≤ 4 * (8 * k * A ^ 2 / κ₀) ^ k := by
  have hκ0 := hκ₀.trans_le hκ
  have hexp := integrable_and_integral_exp_mul_le_of_le (s := κ₀ / 2) (by fun_prop)
    (ae_of_all _ fun σ : ℝ^(N + 1) => sq_nonneg ‖σ‖) (by linarith) hle.1
  refine ⟨hG ▸ isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1
    (fun _ => hu.measurable_of_univ) (fun _ => hu0) g g₀, ?_,
    ⟨hexp.1, hexp.2.trans hle.2⟩, fun {f A} hA hf => ?_⟩
  · have h1 : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
    have h2 : 0 ≤ ∑ i, g₀ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [Real.sqrt_nonneg (∑ k, ∑ i, g k i ^ 2), sq_nonneg y]
  · obtain ⟨h1, h2⟩ := integral_sub_integral_pow_shcherbinaTirozziCavityGibbs_le (h := h)
      (y := y) hκ0 hrr ht1 hu g g₀ hG hA hf k
    exact ⟨h1, h2.trans (by gcongr)⟩

/-- **Quenched overlap concentration for `R_{1,2}` along the cavity path (uniform in `t`):**
for `k ≤ N + 1`, `⟨(R_{1,2} - ⟨R_{1,2}⟩_t) ^ (2 k)⟩_t ≤ (K k B_cav / (N + 1)²) ^ k`. -/
theorem exists_integral_shcherbinaTirozziCavity_overlap_sub_mean_pow_le
    (κ₀ h₀ D R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h r rBar t y : ℝ) (u : ℝ → ℝ)
      (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → r - rBar ≤ R_diff →
      M ≤ 10 * (N + 1) → k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      ∀ G : Measure (ℝ^(N + 1)),
        G = volume.tilted
          (fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ) →
        Integrable (fun p : ℝ^(N + 1) × ℝ^(N + 1) =>
            (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫ -
              ∫ q, ((N : ℝ) + 1)⁻¹ * ⟪q.1, q.2⟫ ∂(G.prod G)) ^ (2 * k))
            (G.prod G) ∧
          ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫ -
              ∫ q, ((N : ℝ) + 1)⁻¹ * ⟪q.1, q.2⟫ ∂(G.prod G)) ^ (2 * k)
              ∂(G.prod G) ≤
            (K * k * (((N : ℝ) + 1) +
              Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), g k i ^ 2) +
              (∑ i : Fin (N + 1), g₀ i ^ 2) + y ^ 2) / ((N : ℝ) + 1) ^ 2) ^ k := by
  obtain ⟨K₁, hK₁, h317⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp κ₀ h₀ D R_diff hκ₀
  refine ⟨128 * (4 / κ₀ * (4 + K₁)) / κ₀, by positivity,
    fun N M k κ h r rBar t y u g g₀ hκ hh ht0 ht1 hrr hrr_diff hM hk hu hu0 hD G hG => ?_⟩
  obtain ⟨_, h1, ⟨h2, h3⟩, h4⟩ := concentration_shcherbinaTirozziCavityGibbs hκ₀ hκ hrr ht1 hu
    hu0 g g₀ hG hk (h317 N M κ h r rBar t y u g g₀ hκ hh ht0 ht1 hrr hrr_diff hM
      hu.measurable_of_univ hu0 hD hG)
  have h := integral_inner_sub_integral_pow_le hκ₀ hK₁ h1 h2 h3 h4 ((N : ℝ) + 1)⁻¹
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]

/-- **Quenched self-overlap concentration for `R_{1,1}` along the cavity path (uniform in `t`):**
for `k ≤ N + 1`, `⟨(R_{1,1} - ⟨R_{1,1}⟩_t) ^ (2 k)⟩_t ≤ (K k B_cav / (N + 1)²) ^ k`. -/
theorem exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_mean_pow_le
    (κ₀ h₀ D R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h r rBar t y : ℝ) (u : ℝ → ℝ)
      (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → r - rBar ≤ R_diff →
      M ≤ 10 * (N + 1) → k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      ∀ G : Measure (ℝ^(N + 1)),
        G = volume.tilted
          (fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ) →
        Integrable (fun σ : ℝ^(N + 1) =>
            (((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 -
              ∫ τ, ((N : ℝ) + 1)⁻¹ * ‖τ‖ ^ 2 ∂G) ^ (2 * k)) G ∧
          ∫ σ, (((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 -
              ∫ τ, ((N : ℝ) + 1)⁻¹ * ‖τ‖ ^ 2 ∂G) ^ (2 * k) ∂G ≤
            (K * k * (((N : ℝ) + 1) +
              Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), g k i ^ 2) +
              (∑ i : Fin (N + 1), g₀ i ^ 2) + y ^ 2) / ((N : ℝ) + 1) ^ 2) ^ k := by
  obtain ⟨K₁, hK₁, h317⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp κ₀ h₀ D R_diff hκ₀
  refine ⟨512 * (K₁ + 2) / κ₀ ^ 2 + 16 * (4 / κ₀ * (4 + K₁)) ^ 2, by positivity,
    fun N M k κ h r rBar t y u g g₀ hκ hh ht0 ht1 hrr hrr_diff hM hk hu hu0 hD G hG => ?_⟩
  obtain ⟨_, h1, ⟨h2, h3⟩, h4⟩ := concentration_shcherbinaTirozziCavityGibbs hκ₀ hκ hrr ht1 hu
    hu0 g g₀ hG hk (h317 N M κ h r rBar t y u g g₀ hκ hh ht0 ht1 hrr hrr_diff hM
      hu.measurable_of_univ hu0 hD hG)
  have h := integral_norm_sq_sub_integral_pow_le hκ₀ hK₁ h1 h2 h3 h4 ((N : ℝ) + 1)⁻¹
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]

end QuenchedConcentration

end SpinGlasses
