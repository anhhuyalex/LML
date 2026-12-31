/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Moments.SquaredNormConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDrift

/-!
# The Shcherbina--Tirozzi model: the Gibbs measure lives on a ball of radius `√N`

The constants below depend only on `κ₀, h₀, D` and are chosen before `N, M, k` and the disorder.
Throughout, `B^*` denotes the expression of Eq. (3.27),
`N + √(∑_{i,k} g_{i,k}²) + ∑_i g_i²`, which is written out in the statements.

## Main declarations

* `SpinGlasses.exists_integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le_exp`:
  Corollary 3.1.7.
* `SpinGlasses.exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le`: Corollary 3.1.9.
* `SpinGlasses.integral_exp_shcherbinaTirozzi_radius_div_four_le`: Eq. (3.33).
* `SpinGlasses.integral_shcherbinaTirozzi_radius_pow_le`: Lemma 3.1.10, and
  `SpinGlasses.integral_le_of_le_shcherbinaTirozzi_radius_pow` for a function of the disorder that
  is at most a power of `B^*`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- **Corollary 3.1.7:** under (3.6) and (3.25), `⟨exp (κ ‖σ‖² / 2)⟩ ≤ exp (K B^*)`, where `K`
depends only on `κ₀, h₀, D`. -/
theorem exists_integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le_exp (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
      (g₀ : Fin N → ℝ), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ k, Measurable (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
        ∫ σ, Real.exp (κ / 2 * ‖σ‖ ^ 2)
            ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ≤
          Real.exp (K * (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2)) := by
  refine ⟨1 + 10 * |D| + |D| * √(10 / κ₀) + h₀ ^ 2 / (2 * κ₀), by positivity,
    fun N M κ h u g g₀ hκ hh hM hu hu0 hD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hMN : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
  let v (k : Fin M) : ℝ^N := WithLp.toLp 2 fun i => (√N)⁻¹ * g k i
  let a : ℝ^N := WithLp.toLp 2 fun i => h * g₀ i
  -- the opposite of the Hamiltonian is a ridge potential with directions `v k`
  have hD' (k : Fin M) (x : ℝ) : -(|D| + |D| * |x|) ≤ u k x := by
    have h0 := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity : 0 ≤ 1 + |x|)
    linarith only [h0, hD k x]
  have h1 := (integral_exp_half_sq_norm_tilted_ridge_le hκ0 hu hu0 (abs_nonneg D) hD' le_rfl
    v 0 a).2
  simp only [zero_mul, sub_zero, add_zero, finrank_euclideanSpace_fin, v, a,
    EuclideanSpace.inner_toLp_const_mul_eq (√N)⁻¹, ← neg_shcherbinaTirozziHamiltonian_eq] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right (?_ : _ ≤ Real.exp N) (Real.exp_pos _).le).trans ?_)
  · rw [← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (half_le_self N.cast_nonneg)).trans
      (Real.rpow_le_rpow two_pos.le (by linarith only [Real.add_one_le_exp (1 : ℝ)])
        N.cast_nonneg)
  rw [← Real.exp_add, Real.exp_le_exp, Fin.sum_const, nsmul_eq_mul]
  set S : ℝ := ∑ k, ∑ i, g k i ^ 2
  set T : ℝ := ∑ i, g₀ i ^ 2
  have hT0 : 0 ≤ T := by positivity
  have hrow : (√(2 * κ))⁻¹ * ∑ k, ‖v k‖ ≤ √(10 / κ₀) * √S := by
    have hv (k : Fin M) : ‖v k‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i, g k i ^ 2 := by
      simp only [v, EuclideanSpace.real_norm_sq_eq, mul_pow, inv_pow, Real.sq_sqrt N.cast_nonneg,
        Finset.mul_sum]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖v k‖)
    simp only [Finset.card_univ, Fintype.card_fin, hv, ← Finset.mul_sum, ← mul_assoc] at hcs
    rw [← Real.sqrt_mul (by positivity), div_eq_inv_mul, mul_assoc]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul (inv_anti₀ hκ₀ (by linarith only [hκ, hκ0])) (hcs.trans
      (mul_le_mul_of_nonneg_right (mul_inv_le_of_le_mul₀ N.cast_nonneg (by norm_num) hMN)
        (by positivity))) (sq_nonneg _) (by positivity)
  have hfield : ‖a‖ ^ 2 / (2 * κ) ≤ h₀ ^ 2 / (2 * κ₀) * T := by
    simp only [a, EuclideanSpace.real_norm_sq_eq, mul_pow, ← Finset.mul_sum]
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (sq_le_sq' (neg_le_of_abs_le hh) (le_of_abs_le hh)) hT0) (by positivity)
      (by linarith only [hκ])
  have hpos : 0 ≤ (1 + 10 * |D|) * (√S + T) + |D| * √(10 / κ₀) * (N + T) +
    h₀ ^ 2 / (2 * κ₀) * (N + √S) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hrow (abs_nonneg D), hfield, hpos,
    mul_le_mul_of_nonneg_right hMN (abs_nonneg D)]

/-- **Corollary 3.1.9:** for `k ≤ 4 N`, `⟨‖σ‖^{2k}⟩ ≤ (K B^*)^k`. Integrability is part of the
conclusion. -/
theorem exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
      (g₀ : Fin N → ℝ), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → k ≤ 4 * N → (∀ k, Measurable (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
        Integrable (fun σ : ℝ^N => ‖σ‖ ^ (2 * k))
            (volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ∧
          ∫ σ, ‖σ‖ ^ (2 * k)
              ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ≤
            (K * (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2)) ^ k := by
  obtain ⟨K₁, hK₁, h317⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le_exp κ₀ h₀ D hκ₀
  refine ⟨4 / κ₀ * (4 + K₁), by positivity,
    fun N M k κ h u g g₀ hκ hh hM hk hu hu0 hD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have := isProbabilityMeasure_shcherbinaTirozziGibbs (h := h) hκ0 hu hu0 g g₀
  have hT : 0 ≤ ∑ i, g₀ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨h1, h2⟩ := integrable_and_integral_exp_mul_le_of_le (s := κ₀ / 2) (by fun_prop)
    (ae_of_all _ fun σ : ℝ^N => sq_nonneg ‖σ‖) (by linarith)
    (integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le (h := h) hκ0 hu hu0 g g₀).1
  refine integral_norm_pow_two_mul_le_of_integral_exp_le hκ₀ hK₁ h1
    (h2.trans (h317 N M κ h u g g₀ hκ hh hM hu hu0 hD)) ?_
  have h3 : (k : ℝ) ≤ 4 * N := by exact_mod_cast hk
  linarith [Real.sqrt_nonneg (∑ k, ∑ i, g k i ^ 2)]

/-- **Eq. (3.33):** if `M ≤ 11 N`, then `𝔼 exp (B^* / 4) ≤ exp (4 N)` over the standard Gaussian
disorder. The book has `M ≤ 10 N`. -/
theorem integral_exp_shcherbinaTirozzi_radius_div_four_le (hM : M ≤ 11 * N) :
    Integrable (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
        Real.exp ((N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / 4))
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
      ∫ d : (Fin M → Fin N → ℝ) × (Fin N → ℝ),
          Real.exp ((N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / 4)
          ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤ Real.exp (4 * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : M = 0 := by omega
    simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  have ht : 1 / (8 * N : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hN1])
  obtain ⟨hmat, hmatI⟩ := integrable_exp_mul_sum_sum_sq_pi_pi_gaussianReal_and_le (κ := Fin M)
    (ι := Fin N) (by positivity) ht
  obtain ⟨hfld, hfldI⟩ := integrable_exp_mul_sum_sq_pi_gaussianReal_and_le (ι := Fin N)
    (t := 1 / 4) (by norm_num) le_rfl
  have hpt (d : Dis[N, M]) : Real.exp ((N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / 4) ≤
      Real.exp (3 * N / 8) * (Real.exp (1 / (8 * N) * ∑ k, ∑ i, d.1 k i ^ 2) *
        Real.exp (1 / 4 * ∑ i, d.2 i ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    set S : ℝ := ∑ k, ∑ i, d.1 k i ^ 2
    have hS : √S ^ 2 = S := Real.sq_sqrt (by positivity)
    have hsq : 0 ≤ (√S - N) ^ 2 / (8 * N) := by positivity
    have he : (√S - N) ^ 2 / (8 * N) = 1 / (8 * N) * S - √S / 4 + N / 8 := by
      rw [sub_sq, hS]
      field_simp
      ring
    linarith only [hsq, he]
  have hdom := (hmat.mul_prod hfld).const_mul (Real.exp (3 * N / 8))
  have hint := hdom.mono' (by fun_prop : Measurable fun d : Dis[N, M] =>
    Real.exp ((N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / 4)).aestronglyMeasurable
    (ae_of_all _ fun d => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hpt d))
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_prod_mul
    (fun g : Fin M → Fin N → ℝ => Real.exp (1 / (8 * N) * ∑ k, ∑ i, g k i ^ 2))
    (fun x : Fin N → ℝ => Real.exp (1 / 4 * ∑ i, x i ^ 2))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hmatI hfldI (by positivity) (by positivity))
    (by positivity)).trans ?_
  simp only [← Real.exp_add, Real.exp_le_exp, Fintype.card_fin]
  have h1 : 2 * (1 / (8 * (N : ℝ))) * (M * N) = M / 4 := by
    field_simp
    ring
  have hMN : (M : ℝ) ≤ 11 * N := by exact_mod_cast hM
  linarith only [h1, hMN]

/-- The Gaussian disorder radius has moments of every order under the load cap.
The bound keeps its dependence on the moment order, including when `N < k`. -/
theorem integral_shcherbinaTirozzi_radius_pow_le_of_load_le (hM : M ≤ 10 * N) (k : ℕ) :
    Integrable (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
        (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ k)
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
      ∫ d : (Fin M → Fin N → ℝ) × (Fin N → ℝ),
          (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ k
          ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤ (8 * (k + 4 * N)) ^ k := by
  set P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) with hP
  have h333 := integral_exp_shcherbinaTirozzi_radius_div_four_le (N := N) (M := M) (by omega)
  rw [← hP] at h333
  set B : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun d =>
    N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2 with hB
  have hX0 : 0 ≤ᵐ[P] fun d => B d / 4 := ae_of_all _ fun d => by
    have h2 : 0 ≤ ∑ i, d.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact div_nonneg (add_nonneg (by positivity) h2) (by norm_num)
  have hmom := integral_pow_le_of_integral_exp_le hX0 h333.1 h333.2 k
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hP]
  have e : ∀ d, B d ^ k = 4 ^ k * (B d / 4) ^ k := fun d => by
    rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  refine ⟨(hmom.1.const_mul (4 ^ k)).congr (ae_of_all _ fun d => (e d).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmom.2 (by positivity)).trans ?_
  calc (4 : ℝ) ^ k * (2 ^ k * ((k : ℝ) ^ k + (4 * N) ^ k))
      ≤ 4 ^ k * (2 ^ k * ((k : ℝ) + 4 * N) ^ k) := by
        gcongr
        exact pow_add_pow_le (Nat.cast_nonneg _) (by positivity) hk0
    _ = (8 * (k + 4 * N)) ^ k := by rw [← mul_pow, ← mul_pow]; ring

/-- A nonnegative function of the disorder that is at most `(A B^*) ^ k` has mean at most
`(8 A (k + 4 N)) ^ k`. -/
theorem integral_le_of_le_shcherbinaTirozzi_radius_pow (hM : M ≤ 10 * N) {k : ℕ} {A : ℝ}
    (hA : 0 ≤ A) {Φ : Dis[N, M] → ℝ} (hΦ : AEStronglyMeasurable Φ law[N, M]) (hΦ0 : ∀ d, 0 ≤ Φ d)
    (hle : ∀ d, Φ d ≤ (A * (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2)) ^ k) :
    Integrable Φ law[N, M] ∧ ∫ d, Φ d ∂law[N, M] ≤ (8 * A * (k + 4 * N)) ^ k := by
  obtain ⟨hBi, hBle⟩ := integral_shcherbinaTirozzi_radius_pow_le_of_load_le hM k
  simp only [mul_pow A] at hle
  have hi : Integrable Φ law[N, M] := (hBi.const_mul _).mono' hΦ
    (ae_of_all _ fun d => (Real.norm_of_nonneg (hΦ0 d)).trans_le (hle d))
  refine ⟨hi, (integral_mono hi (hBi.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hBle (by positivity)).trans_eq ?_
  rw [← mul_pow]
  ring

/-- **Lemma 3.1.10:** if `M ≤ 10 N` and `k ≤ N`, then `𝔼 (B^*)^k ≤ (40 N)^k` over the standard
Gaussian disorder. -/
theorem integral_shcherbinaTirozzi_radius_pow_le (hM : M ≤ 10 * N) {k : ℕ} (hk : k ≤ N) :
    Integrable (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
        (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ k)
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
      ∫ d : (Fin M → Fin N → ℝ) × (Fin N → ℝ),
          (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ k
          ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤ (40 * N) ^ k := by
  obtain ⟨hi, hb⟩ := integral_shcherbinaTirozzi_radius_pow_le_of_load_le hM k
  refine ⟨hi, hb.trans ?_⟩
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- Quenched spin-norm moments through order `8N` under the standard Gaussian disorder.
The moment of order four is available even with one spin. -/
theorem exists_integral_integral_sq_norm_pow_shcherbinaTirozziGibbs_le
    (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → k ≤ 4 * N → (∀ k, Measurable (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      ∀ G : Dis[N, M] → Measure (ℝ^N),
        (∀ d, G d = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) →
      Integrable (fun d => ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d)) law[N, M] ∧
        ∫ d, ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d) ∂law[N, M] ≤ (K * N) ^ k := by
  obtain ⟨K, hK, hmoment⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ D hκ₀
  refine ⟨64 * K, by positivity,
    fun N M k κ h u hκ hh hM hk hu hu0 huD G hG => ?_⟩
  simp only [hG]
  refine (integral_le_of_le_shcherbinaTirozzi_radius_pow hM hK (measurable_integral_tilted
    (measurable_shcherbinaTirozziHamiltonian κ h hu).neg
      (measurable_norm.pow_const _)).aestronglyMeasurable (fun d => by positivity)
    fun d => (hmoment N M k κ h u d.1 d.2 hκ hh hM hk hu hu0 huD).2).imp_right fun h1 =>
      h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
  have hk' : (k : ℝ) ≤ 4 * N := by exact_mod_cast hk
  exact (mul_le_mul_of_nonneg_left (by linarith only [hk'] : (k : ℝ) + 4 * N ≤ 8 * N)
    (by positivity)).trans_eq (by ring)

/-- **The mean overlap is nonnegative and at most the mean self-overlap**, for a family of
potentials `u k ≤ 0`, if the mean self-overlap at fixed disorder is integrable. -/
theorem shcherbinaTirozzi_overlap_nonneg_and_le {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    {P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ))}
    {G : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → Measure (EuclideanSpace ℝ (Fin N))}
    (hG : ∀ d, G d = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
    (hR : Integrable (fun d => ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂(G d)) P) :
    0 ≤ ∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P ∧
      ∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P ≤
        ∫ d, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂P := by
  have h0 (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :
      0 ≤ (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨integral_nonneg h0, integral_mono_of_nonneg (ae_of_all _ h0) hR (ae_of_all _ fun d => ?_)⟩
  simp only [hG]
  have : IsProbabilityMeasure (volume.tilted fun σ =>
      -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 _ _
  have hmem := memLp_id_shcherbinaTirozziGibbs (h := h) hκ hu hu0 d.1 d.2
  have hj := sq_norm_integral_le_integral_sq_norm hmem
  rw [EuclideanSpace.real_norm_sq_eq] at hj
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hj)
    (by positivity)
  exact congrArg (· ^ 2)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hmem.integrable one_le_two))

end SpinGlasses
