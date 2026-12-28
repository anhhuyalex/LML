/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogConcaveCavityMean
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.SoftConstraintViolation

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial

/-!
# Violations of the constraints in the soft Shcherbina-Tirozzi model for typical disorder

Let `g k`, `k < M`, be independent standard Gaussian vectors in `ℝ^N`, let `m` be a random vector
that is independent of them, and let `x` be a point of `ℝ^N` with the density
`exp (∑ k, u (S k x))` with respect to the standard Gaussian measure, up to normalization. Here
`S k x = N^{-1/2} ⟪g k, b (x + m)⟫`, and `u ≤ 0` is a concave nondecreasing penalty that is steep
below the level `τ`. For typical `g, m`, at least half of the mass of the Gibbs measure is carried
by points with `∑ k, (τ - S k x)₊² ≤ η N`, where `η` is small when `u` is steep.

The violations have fourth moments that are bounded uniformly in `u`: the constraint `k` raises the
mean of `S k`, and without the constraint `k` the mean of `S k` is a Gaussian variable, because the
Gibbs measure does not depend on `g k`.

## Main results

* `SpinGlasses.exists_measurableSet_half_mul_le_stdGaussian_real_sum_violation_sq_le`: the result.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The energy of the constraints in the finite set `J`. -/
local notation "energy[" u ", " b ", " J ", " g ", " m ", " x "]" =>
  Finset.sum J fun k => u k ((Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫)

/-- The energy is measurable in all the variables. -/
private theorem measurable_energy {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (b : ℝ)
    (J : Finset (Fin M)) :
    Measurable fun p : ((Fin M → ℝ^N) × ℝ^N) × ℝ^N => energy[u, b, J, p.1.1, p.1.2, p.2] := by
  refine Finset.measurable_sum _ fun k _ => (hu k).comp ?_
  have h1 : Measurable fun p : ((Fin M → ℝ^N) × ℝ^N) × ℝ^N => p.1.1 k := by fun_prop
  have h2 : Measurable fun p : ((Fin M → ℝ^N) × ℝ^N) × ℝ^N => b • (p.2 + p.1.2) := by fun_prop
  exact (h1.inner h2).const_mul _

/-- The energy is measurable in the configuration. -/
private theorem measurable_energy_right {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (b : ℝ)
    (J : Finset (Fin M)) (g : Fin M → ℝ^N) (m : ℝ^N) :
    Measurable fun x : ℝ^N => energy[u, b, J, g, m, x] :=
  Finset.measurable_sum _ fun k _ => (hu k).comp (by fun_prop)

/-- The energy is concave in the configuration. -/
private theorem concaveOn_energy {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ univ (u k)) (b : ℝ)
    (J : Finset (Fin M)) (g : Fin M → ℝ^N) (m : ℝ^N) :
    ConcaveOn ℝ univ fun x : ℝ^N => energy[u, b, J, g, m, x] := by
  refine ConcaveOn.sum convex_univ J fun k _ => ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
  refine ((hu k).2 (mem_univ _) (mem_univ _) hα hβ hαβ).trans_eq (congrArg (u k) ?_)
  simp only [smul_add, inner_add_right, inner_smul_right, smul_eq_mul]
  linear_combination ((Real.sqrt N)⁻¹ * (b * ⟪g k, m⟫)) * hαβ

/-- The mean of the configuration without the constraint `k`, moved by `m` and multiplied by `b`.
It is replaced by zero where the partition function is too small or `m` is too large. -/
private noncomputable def cavityMean (u : Fin M → ℝ → ℝ) (b C₀ A : ℝ) (k : Fin M)
    (p : (Fin M → ℝ^N) × ℝ^N) : ℝ^N :=
  {p : (Fin M → ℝ^N) × ℝ^N | Real.exp (-(C₀ * N)) ≤ ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, p.1, p.2, x] ∂stdGaussian (ℝ^N) ∧
      ‖p.2‖ ^ 2 ≤ A * N}.indicator
    (fun p => b • ((∫ x, Real.exp energy[u, b, Finset.univ.erase k, p.1, p.2, x]
      ∂stdGaussian (ℝ^N))⁻¹ • ∫ x, Real.exp energy[u, b, Finset.univ.erase k, p.1, p.2, x] • x
        ∂stdGaussian (ℝ^N) + p.2)) p

/-- The cavity mean is measurable in the disorder. -/
private theorem measurable_cavityMean {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k))
    (b C₀ A : ℝ) (k : Fin M) :
    Measurable (cavityMean (N := N) u b C₀ A k) := by
  have hE := (measurable_energy (N := N) hu b (Finset.univ.erase k)).exp
  have hZ : Measurable fun p : (Fin M → ℝ^N) × ℝ^N => ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, p.1, p.2, x] ∂stdGaussian (ℝ^N) :=
    hE.stronglyMeasurable.integral_prod_right.measurable
  have hX : Measurable fun p : (Fin M → ℝ^N) × ℝ^N => ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, p.1, p.2, x] • x ∂stdGaussian (ℝ^N) :=
    (hE.smul measurable_snd).stronglyMeasurable.integral_prod_right.measurable
  refine Measurable.indicator (((hZ.inv.smul hX).add measurable_snd).const_smul b) ?_
  have hm : Measurable fun p : (Fin M → ℝ^N) × ℝ^N => ‖p.2‖ ^ 2 := by fun_prop
  exact (measurableSet_le measurable_const hZ).inter (measurableSet_le hm measurable_const)

/-- The cavity mean does not depend on the vector `g k`. -/
private theorem cavityMean_update (u : Fin M → ℝ → ℝ) (b C₀ A : ℝ) (k : Fin M) (g : Fin M → ℝ^N)
    (v m : ℝ^N) :
    cavityMean u b C₀ A k (Function.update g k v, m) = cavityMean u b C₀ A k (g, m) := by
  have h (x : ℝ^N) : energy[u, b, Finset.univ.erase k, Function.update g k v, m, x] =
      energy[u, b, Finset.univ.erase k, g, m, x] :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [cavityMean, indicator, mem_ofPred_eq, h]

/-- Where the partition function is not too small, the cavity mean is `b (⟨x⟩ + m)` for the Gibbs
measure without the constraint `k`. -/
private theorem cavityMean_eq {u : Fin M → ℝ → ℝ} {b C₀ A : ℝ} {k : Fin M}
    {g : Fin M → ℝ^N} {m : ℝ^N} (h : Real.exp (-(C₀ * N)) ≤ ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, g, m, x] ∂stdGaussian (ℝ^N)) (hm : ‖m‖ ^ 2 ≤ A * N) :
    cavityMean u b C₀ A k (g, m) = b • (∫ x, x ∂((stdGaussian (ℝ^N)).tilted
      fun x => energy[u, b, Finset.univ.erase k, g, m, x]) + m) := by
  have hmem : (g, m) ∈ {p : (Fin M → ℝ^N) × ℝ^N | Real.exp (-(C₀ * N)) ≤ ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, p.1, p.2, x] ∂stdGaussian (ℝ^N) ∧
      ‖p.2‖ ^ 2 ≤ A * N} := ⟨h, hm⟩
  rw [cavityMean, indicator_of_mem hmem, integral_tilted]
  simp only [div_eq_inv_mul, mul_smul, integral_smul]

/-- The norm of `b (y + m)`. -/
private theorem norm_sq_smul_add_le {b B Y A n : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) {y m : ℝ^N}
    (hy : ‖y‖ ^ 2 ≤ Y * n) (hm : ‖m‖ ^ 2 ≤ A * n) :
    ‖b • (y + m)‖ ^ 2 ≤ 2 * B ^ 2 * (Y + A) * n := by
  have h3 : ‖y + m‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + ‖m‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y m) 2).trans ?_
    linarith only [sq_nonneg (‖y‖ - ‖m‖)]
  rw [norm_smul, mul_pow, Real.norm_of_nonneg hb]
  calc b ^ 2 * ‖y + m‖ ^ 2 ≤ B ^ 2 * (2 * ((Y + A) * n)) :=
        mul_le_mul (pow_le_pow_left₀ hb hbB 2) (by linarith only [h3, hy, hm])
          (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- The cavity mean has a norm of order `√N`. -/
private theorem norm_sq_cavityMean_le {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ univ (u k))
    (hum : ∀ k, Monotone (u k)) (hu0 : ∀ k x, u k x ≤ 0) {b B C₀ A : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B)
    (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (k : Fin M) (g : Fin M → ℝ^N) (m : ℝ^N) :
    ‖cavityMean u b C₀ A k (g, m)‖ ^ 2 ≤ 2 * B ^ 2 * (2 + 4 * C₀ + A) * N := by
  by_cases h : Real.exp (-(C₀ * N)) ≤ ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, g, m, x] ∂stdGaussian (ℝ^N) ∧ ‖m‖ ^ 2 ≤ A * N
  · rw [cavityMean_eq h.1 h.2]
    have h1 := norm_sq_integral_tilted_stdGaussian_le
      (concaveOn_energy hu b (Finset.univ.erase k) g m)
      (measurable_energy_right (fun k => (hum k).measurable) b (Finset.univ.erase k) g m)
      fun x => Finset.sum_nonpos fun j _ => hu0 j _
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h.1)).2 h.1
    exact norm_sq_smul_add_le hb hbB (by linarith only [h1, h2]) h.2
  · have h0 : cavityMean u b C₀ A k (g, m) = 0 := indicator_of_notMem h _
    rw [h0, norm_zero, zero_pow two_ne_zero]
    positivity

/-- The fourth moment of the norm of a standard Gaussian vector of dimension `N` is at most
`3 N ^ 2`. -/
private theorem lintegral_norm_pow_four_stdGaussian_le (N : ℕ) :
    ∫⁻ x : ℝ^N, ENNReal.ofReal (‖x‖ ^ 4) ∂stdGaussian (ℝ^N) ≤ ENNReal.ofReal (3 * N ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h (x : ℝ^0) : x = 0 := Subsingleton.elim _ _
    simp [h]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 := integrable_norm_sq_pow_stdGaussian (E := ℝ^N) 2
  have h2 := integral_norm_sq_pow_stdGaussian (E := ℝ^N) 2
  simp only [← pow_mul, finrank_euclideanSpace_fin, Finset.prod_range_succ, Finset.prod_range_zero]
    at h1 h2
  norm_num at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => by positivity), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith only [this]

/-- The bound of one fourth moment, split into three terms with the normalized cavity mean. -/
private theorem ofReal_moment_bound_le {b B r : ℝ} (hN : 0 < N) (hb : 0 ≤ b) (hbB : b ≤ B)
    (hr : 0 < r) (τ : ℝ) (g c : ℝ^N) :
    ENNReal.ofReal (27 * (max τ 0 ^ 4 + ((Real.sqrt N)⁻¹ * ⟪g, c⟫) ^ 4 +
      4096 * (b * (Real.sqrt N)⁻¹ * ‖g‖) ^ 4)) ≤ ENNReal.ofReal (27 * max τ 0 ^ 4) +
      ENNReal.ofReal (27 * r ^ 4) * ENNReal.ofReal (⟪(r * Real.sqrt N)⁻¹ • c, g⟫ ^ 4) +
      ENNReal.ofReal (27 * 4096 * B ^ 4 * ((N : ℝ) ^ 2)⁻¹) * ENNReal.ofReal (‖g‖ ^ 4) := by
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  have hB : 0 ≤ B := hb.trans hbB
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (Real.sqrt N)⁻¹ * ⟪g, c⟫ = r * ⟪(r * Real.sqrt N)⁻¹ • c, g⟫ := by
    rw [inner_smul_left, real_inner_comm, RCLike.conj_to_real]
    field_simp
  have e2 : (b * (Real.sqrt N)⁻¹ * ‖g‖) ^ 4 ≤ B ^ 4 * ((N : ℝ) ^ 2)⁻¹ * ‖g‖ ^ 4 := by
    rw [mul_pow, mul_pow, inv_pow, show Real.sqrt N ^ 4 = (N : ℝ) ^ 2 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt N.cast_nonneg]]
    gcongr
  rw [e1, mul_pow]
  linarith only [e2]

/-- **The mean bound of the fourth power of one violation.** For fixed `m`, the mean over the
patterns of `27 (τ₊ ^ 4 + p ^ 4 + 4096 ‖a‖ ^ 4)`, where `p = N^{-1/2} ⟪g k, y⟫` for the cavity mean
`y`, is bounded by a constant that does not depend on `u` and `N`. -/
private theorem lintegral_cavityMean_bound_le {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ univ (u k))
    (hum : ∀ k, Monotone (u k)) (hu0 : ∀ k x, u k x ≤ 0) {b B C₀ A : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B)
    (hB : 0 < B) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (τ : ℝ) (hN : 0 < N) (k : Fin M) (m : ℝ^N) :
    ∫⁻ g, ENNReal.ofReal (27 * (max τ 0 ^ 4 +
        ((Real.sqrt N)⁻¹ * ⟪g k, cavityMean u b C₀ A k (g, m)⟫) ^ 4 +
        4096 * (b * (Real.sqrt N)⁻¹ * ‖g k‖) ^ 4))
          ∂(Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)) ≤
      ENNReal.ofReal
        (27 * (max τ 0 ^ 4 + 3 * (2 * B ^ 2 * (2 + 4 * C₀ + A)) ^ 2 + 3 * 4096 * B ^ 4)) := by
  set r : ℝ := Real.sqrt (2 * B ^ 2 * (2 + 4 * C₀ + A)) with hr
  have hr2 : r ^ 2 = 2 * B ^ 2 * (2 + 4 * C₀ + A) := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt N.cast_nonneg
  set F : (Fin M → ℝ^N) → ℝ^N := fun g => (r * Real.sqrt N)⁻¹ • cavityMean u b C₀ A k (g, m)
    with hF
  have hFm0 : Measurable fun g : Fin M → ℝ^N => cavityMean u b C₀ A k (g, m) :=
    (measurable_cavityMean (fun k => (hum k).measurable) b C₀ A k).comp measurable_prodMk_right
  have hFm : Measurable F := hFm0.const_smul (r * Real.sqrt N)⁻¹
  have hF1 (g : Fin M → ℝ^N) : ‖F g‖ ≤ 1 := by
    have h1 := norm_sq_cavityMean_le hu hum hu0 hb hbB hC₀ hA k g m
    rw [← hr2, ← hs2, ← mul_pow] at h1
    have h2 := le_of_sq_le_sq h1 (by positivity)
    rw [hF, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_one₀ (by positivity)).2 h2
  have hinner := lintegral_inner_pow_four_pi_stdGaussian_le k hFm
    (fun g y => by simp only [hF, cavityMean_update]) hF1
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp] at hinner
  have hnorm : ∫⁻ g, ENNReal.ofReal (‖g k‖ ^ 4) ∂(Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)) ≤
      ENNReal.ofReal (3 * N ^ 2) := by
    refine le_trans (le_of_eq ?_) (lintegral_norm_pow_four_stdGaussian_le N)
    exact (measurePreserving_eval (fun _ : Fin M => stdGaussian (ℝ^N)) k).lintegral_comp
      (f := fun x => ENNReal.ofReal (‖x‖ ^ 4)) (by fun_prop)
  have hpt (g : Fin M → ℝ^N) := ofReal_moment_bound_le hN hb hbB hr0 τ (g k)
    (cavityMean u b C₀ A k (g, m))
  refine (lintegral_mono hpt).trans ?_
  have hm1 : Measurable fun g : Fin M → ℝ^N => ENNReal.ofReal (⟪F g, g k⟫ ^ 4) :=
    ((hFm.inner (measurable_pi_apply k)).pow_const 4).ennreal_ofReal
  have hm2 : Measurable fun g : Fin M → ℝ^N => ENNReal.ofReal (‖g k‖ ^ 4) :=
    ((measurable_pi_apply k).norm.pow_const 4).ennreal_ofReal
  rw [lintegral_add_right _ (hm2.const_mul _), lintegral_add_right _ (hm1.const_mul _),
    lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
  simp only [lintegral_const, measure_univ, mul_one]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_right hinner _))
    (mul_le_mul_right hnorm _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  rw [← hr2]
  field_simp

/-- The fourth moment of the violation of the constraint `k` under the Gibbs measure, in terms of
the cavity mean. -/
private theorem integral_violation_pow_four_le_cavityMean {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ univ (u k)) (hum : ∀ k, Monotone (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    {b C₀ A : ℝ} (hb : 0 ≤ b) (τ : ℝ) (k : Fin M) {g : Fin M → ℝ^N} {m : ℝ^N}
    (hm : ‖m‖ ^ 2 ≤ A * N) (hZ : Real.exp (-(C₀ * N)) ≤
      ∫ x, Real.exp energy[u, b, Finset.univ, g, m, x] ∂stdGaussian (ℝ^N)) :
    Integrable (fun x => max (τ - (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫) 0 ^ 4)
        ((stdGaussian (ℝ^N)).tilted fun x => energy[u, b, Finset.univ, g, m, x]) ∧
      ∫ x, max (τ - (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫) 0 ^ 4
          ∂((stdGaussian (ℝ^N)).tilted fun x => energy[u, b, Finset.univ, g, m, x]) ≤
        27 * (max τ 0 ^ 4 + ((Real.sqrt N)⁻¹ * ⟪g k, cavityMean u b C₀ A k (g, m)⟫) ^ 4 +
          4096 * (b * (Real.sqrt N)⁻¹ * ‖g k‖) ^ 4) := by
  have hsplit (x : ℝ^N) : energy[u, b, Finset.univ, g, m, x] =
      energy[u, b, Finset.univ.erase k, g, m, x] +
        u k (⟪(b * (Real.sqrt N)⁻¹) • g k, x⟫ + (Real.sqrt N)⁻¹ * ⟪g k, b • m⟫) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    congr 2
    rw [smul_add, inner_add_right, real_inner_smul_left, inner_smul_right]
    ring
  have hS (x : ℝ^N) : (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫ =
      ⟪(b * (Real.sqrt N)⁻¹) • g k, x⟫ + (Real.sqrt N)⁻¹ * ⟪g k, b • m⟫ := by
    rw [smul_add, inner_add_right, real_inner_smul_left, inner_smul_right]
    ring
  have hUm := measurable_energy_right (fun k => (hum k).measurable) b (Finset.univ.erase k) g m
  have hU0 (x : ℝ^N) : energy[u, b, Finset.univ.erase k, g, m, x] ≤ 0 :=
    Finset.sum_nonpos fun j _ => hu0 j _
  have hZk : Real.exp (-(C₀ * N)) ≤ ∫ x, Real.exp
      energy[u, b, Finset.univ.erase k, g, m, x] ∂stdGaussian (ℝ^N) := by
    refine hZ.trans (integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le) ?_
      (ae_of_all _ fun x => Real.exp_le_exp.2 ?_))
    · exact Integrable.of_bound hUm.exp.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (hU0 x))
    · rw [hsplit x]
      exact add_le_of_nonpos_right (hu0 k _)
  have h := integral_violation_pow_four_tilted_stdGaussian_le
    (concaveOn_energy hu b (Finset.univ.erase k) g m) hUm hU0 (hu k) (hum k) (hu0 k)
    ((b * (Real.sqrt N)⁻¹) • g k) ((Real.sqrt N)⁻¹ * ⟪g k, b • m⟫) τ
  rw [← hS, norm_smul, Real.norm_of_nonneg (by positivity), ← cavityMean_eq hZk hm] at h
  rw [show (fun x => energy[u, b, Finset.univ, g, m, x]) = _ from funext hsplit]
  simp only [hS]
  exact h

/-- The set of the disorder on which the sum of the fourth moments is not large, by Markov's
inequality. -/
private theorem measureReal_lt_sum_cavityMean_bound_le {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ univ (u k)) (hum : ∀ k, Monotone (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    {b B C₀ A α₀ T : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : 0 < B) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A)
    (hα₀ : 0 < α₀) (hT0 : 0 ≤ T) {τ : Fin M → ℝ} (hT : ∑ k, max (τ k) 0 ^ 4 ≤ T * N) (hN : 0 < N)
    (hM : (M : ℝ) ≤ α₀ * N) (ν : Measure (ℝ^N)) [IsProbabilityMeasure ν]
    {W : (Fin M → ℝ^N) × (ℝ^N) → ℝ} (hW : W = fun p => ∑ k, 27 * (max (τ k) 0 ^ 4 +
      ((Real.sqrt N)⁻¹ * ⟪p.1 k, cavityMean u b C₀ A k p⟫) ^ 4 +
      4096 * (b * (Real.sqrt N)⁻¹ * ‖p.1 k‖) ^ 4)) {C : ℝ}
    (hC : C = 27 * (T + α₀ * (3 * (2 * B ^ 2 * (2 + 4 * C₀ + A)) ^ 2 + 3 * 4096 * B ^ 4))) :
    MeasurableSet {p | W p ≤ 8 * C * N} ∧
      ((Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).prod ν).real
        {p | W p ≤ 8 * C * N}ᶜ ≤ 1 / 8 := by
  have hWk (k : Fin M) : Measurable fun p : (Fin M → ℝ^N) × ℝ^N => 27 * (max (τ k) 0 ^ 4 +
      ((Real.sqrt N)⁻¹ * ⟪p.1 k, cavityMean u b C₀ A k p⟫) ^ 4 +
      4096 * (b * (Real.sqrt N)⁻¹ * ‖p.1 k‖) ^ 4) := by
    have h1 : Measurable fun p : (Fin M → ℝ^N) × ℝ^N => p.1 k := by fun_prop
    have h2 := h1.inner (𝕜 := ℝ)
      (measurable_cavityMean (N := N) (fun k => (hum k).measurable) b C₀ A k)
    exact ((((h2.const_mul _).pow_const 4).const_add _).add
      (((h1.norm.const_mul _).pow_const 4).const_mul _)).const_mul _
  have hWm : Measurable W := by rw [hW]; exact Finset.measurable_sum _ fun k _ => hWk k
  refine ⟨measurableSet_le hWm measurable_const, ?_⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set P := (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).prod ν with hP
  have hmean : ∫⁻ p, ENNReal.ofReal (W p) ∂P ≤ ENNReal.ofReal (C * N) := by
    have h0 (p : (Fin M → ℝ^N) × ℝ^N) : ENNReal.ofReal (W p) = ∑ k, ENNReal.ofReal
        (27 * (max (τ k) 0 ^ 4 + ((Real.sqrt N)⁻¹ * ⟪p.1 k, cavityMean u b C₀ A k p⟫) ^ 4 +
          4096 * (b * (Real.sqrt N)⁻¹ * ‖p.1 k‖) ^ 4)) := by
      rw [hW]
      exact ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity
    simp only [h0]
    rw [lintegral_finsetSum _ fun k _ => (hWk k).ennreal_ofReal]
    have h1 (k : Fin M) : ∫⁻ p, ENNReal.ofReal (27 * (max (τ k) 0 ^ 4 +
        ((Real.sqrt N)⁻¹ * ⟪p.1 k, cavityMean u b C₀ A k p⟫) ^ 4 +
        4096 * (b * (Real.sqrt N)⁻¹ * ‖p.1 k‖) ^ 4)) ∂P ≤ ENNReal.ofReal
          (27 * (max (τ k) 0 ^ 4 + 3 * (2 * B ^ 2 * (2 + 4 * C₀ + A)) ^ 2 + 3 * 4096 * B ^ 4)) := by
      rw [hP, lintegral_prod_symm' _ (hWk k).ennreal_ofReal]
      refine (lintegral_mono fun m =>
        lintegral_cavityMean_bound_le hu hum hu0 hb hbB hB hC₀ hA (τ k) hN k m).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    simp only [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hC]
    linarith only [hT, mul_le_mul_of_nonneg_right hM
      (show 0 ≤ 3 * (2 * B ^ 2 * (2 + 4 * C₀ + A)) ^ 2 + 3 * 4096 * B ^ 4 by positivity)]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hWm.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (8 * C * N))
  have h2 : P {p | W p ≤ 8 * C * N}ᶜ ≤
      P {p | ENNReal.ofReal (8 * C * N) ≤ ENNReal.ofReal (W p)} :=
    measure_mono fun p hp => ENNReal.ofReal_le_ofReal (not_le.1 hp).le
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((mul_le_mul_right h2 (ENNReal.ofReal (8 * C * N))).trans (hmarkov.trans hmean))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h3
  refine le_of_mul_le_mul_left (a := 8 * (C * N)) ?_ (by positivity)
  rw [measureReal_def]
  linarith only [h3]

/-- **Typical violations are small in the sum of the squares.** Fix bounds `α₀, T, C₀, A, B` and
`η > 0`. There is `δ > 0`, depending only on them, with the following property. Let `u k ≤ 0` be
concave nondecreasing penalties with `τ k - y ≤ δ (1 - u k y)` for all `y`, where the thresholds
satisfy `∑ k, (τ k)₊ ^ 4 ≤ T N`. Let `M ≤ α₀ N` and `0 ≤ b ≤ B`, and let `(g, m)` have the law of
`M` independent standard Gaussian vectors and an independent vector `m` of any law. There is a
measurable set `G` of probability at least `7 / 8` such that for `(g, m) ∈ G` with a partition
function `Z ≥ exp (-C₀ N)` and `‖m‖² ≤ A N`, the points `x` with
`∑ k, (τ k - N^{-1/2} ⟪g k, b (x + m)⟫)₊² ≤ η N` have Gaussian measure at least `Z / 2`. -/
theorem exists_measurableSet_half_mul_le_stdGaussian_real_sum_violation_sq_le
    {α₀ T C₀ A B η : ℝ} (hT0 : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hB : 0 < B) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N M : ℕ) (τ : Fin M → ℝ) (u : Fin M → ℝ → ℝ),
      (∀ k, ConcaveOn ℝ univ (u k)) → (∀ k, Monotone (u k)) → (∀ k y, u k y ≤ 0) →
      (∀ k y, τ k - y ≤ δ * (1 - u k y)) → ∑ k, max (τ k) 0 ^ 4 ≤ T * N →
      ∀ (b : ℝ) (ν : Measure (ℝ^N)) [IsProbabilityMeasure ν], 0 < N →
      (M : ℝ) ≤ α₀ * N → 0 ≤ b → b ≤ B →
      ∃ G : Set ((Fin M → ℝ^N) × ℝ^N), MeasurableSet G ∧
        ((Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).prod ν).real Gᶜ ≤ 1 / 8 ∧
        ∀ g m, (g, m) ∈ G → ‖m‖ ^ 2 ≤ A * N →
          Real.exp (-(C₀ * N)) ≤ ∫ x, Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫))
            ∂stdGaussian (ℝ^N) →
          1 / 2 * ∫ x, Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫))
              ∂stdGaussian (ℝ^N) ≤
            (stdGaussian (ℝ^N)).real {x | ∑ k,
              max (τ k - (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫) 0 ^ 2 ≤ η * N} := by
  set a₀ : ℝ := max α₀ 1 with ha₀
  have ha₀0 : 0 < a₀ := lt_max_of_lt_right one_pos
  set K : ℝ := 8 * (27 * (T + a₀ * (3 * (2 * B ^ 2 * (2 + 4 * C₀ + A)) ^ 2 + 3 * 4096 * B ^ 4)))
    with hK
  have hK0 : 0 < K := by positivity
  set S : ℝ := Real.sqrt (4 * K / η) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : K / S ^ 2 = η / 4 := by rw [hS, Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨η / (4 * (S * (a₀ + C₀))), by positivity,
    fun N M τ u hu hum hu0 hpen hT b ν hν hN hM hb hbB => ?_⟩
  set δ := η / (4 * (S * (a₀ + C₀))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hM' : (M : ℝ) ≤ a₀ * N := hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN'.le)
  obtain ⟨hGm, hGP⟩ := measureReal_lt_sum_cavityMean_bound_le hu hum hu0 hb hbB hB hC₀ hA ha₀0 hT0
    hT hN hM' ν rfl rfl
  refine ⟨_, hGm, hGP, fun g m hgm hm hZ => ?_⟩
  have h4 (k : Fin M) := integral_violation_pow_four_le_cavityMean hu hum hu0 hb (τ k) k hm hZ
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hZ)).2 hZ
  refine half_mul_le_measureReal_sum_violation_sq_le (Q := K * N) (T := S)
    (S := fun k x => (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫) (fun k => by fun_prop)
    (fun k => (hum k).measurable) hu0 hδ0 hδ0 hS0 (by positivity)
    (fun k y => (hpen k y).trans_eq (by ring))
    (fun k => (h4 k).1)
    ((Finset.sum_le_sum fun k _ => (h4 k).2).trans hgm) ?_
  have h5 : δ * M ≤ δ * (a₀ * N) := mul_le_mul_of_nonneg_left hM' hδ0
  have h6 : δ * -Real.log (∫ x, Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫))
      ∂stdGaussian (ℝ^N)) ≤ δ * (C₀ * N) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog]) hδ0
  have h7 : S * (δ * (a₀ * N) + δ * (C₀ * N)) = η / 4 * N := by rw [hδ]; field_simp
  have h8 : K * N / S ^ 2 = η / 4 * N := by rw [mul_div_right_comm, hS2]
  have h9 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) hS0.le
  rw [h7] at h9
  rw [h8, Fintype.card_fin]
  linarith only [h9]

end SpinGlasses
