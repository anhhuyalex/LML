/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.ScalarChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The scalar Gaussian channel: free entropy, overlap and the overlap derivative

This file defines the quantities of Section 7.2.5 and proves a part of Exercise 7.3 of
Krzakala--Zdeborová, *Statistical physics of inference*, for a probability prior `μ` on `ℝ`.
With `Y = √lam * x₀ + z`, `z ∼ N(0, 1)`:

* `scalarChannelFreeEntropy μ lam = 𝔼 [log Z(lam, Y)]` is the free entropy `F`;
* `scalarChannelOverlap μ lam = 𝔼 [⟨x⟩²]` is the overlap `q`;
* `scalarChannelMMSE μ lam = 𝔼 [(x₀ - ⟨x⟩)²]` and
  `scalarChannelMutualInfo μ lam = lam 𝔼[X²] / 2 - F(lam)`.

The theorems of this file assume that the prior has a bounded support, `∀ᵐ x ∂μ, |x| ≤ R`. Every
expectation over `(x₀, z)` is transferred to a Gaussian integral over `y` with density `Z`
(`integral_prod_comp_add_eq_integral`). Stein's lemma in `y` then gives `q'`.

The I-MMSE theorem, the Nishimori identity and the convexity of `F` are in `IMMSEFiniteMoment.lean`.
They need only a finite second moment.

## Main results

* `ProbabilityTheory.scalarChannelFreeEntropy_eq_integral`: `F(lam) = ∫ Z log Z ∂N(0, 1)`.
* `ProbabilityTheory.hasDerivAt_scalarChannelOverlap_posteriorVar`:
  `q'(lam) = 𝔼 [Var(x | Y)²]` (Exercise 7.3).

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.5
  and Exercise 7.3.
* D. Guo, S. Shamai, and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory **51** (2005), 1261--1282.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R lam : ℝ}

/-- The free entropy `F(lam) = 𝔼_{x₀ ∼ μ, z ∼ N(0, 1)} [log Z(lam, √lam x₀ + z)]` of the scalar
Gaussian channel. -/
def scalarChannelFreeEntropy (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, log (Z[μ, lam, (√lam * p.1 + p.2)]) ∂μ.prod (gaussianReal 0 1)

theorem scalarChannelFreeEntropy_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelFreeEntropy μ lam =
      ∫ p : ℝ × ℝ, log (Z[μ, lam, (√lam * p.1 + p.2)]) ∂μ.prod (gaussianReal 0 1) :=
  (rfl)

section Entropy

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

theorem hasDerivAt_scalarChannelZ_y (lam y : ℝ) :
    HasDerivAt (fun t => Z[μ, lam, t])
      (√lam * Mom[1, μ, lam, y]) y := by
  simpa [scalarChannelZ_eq_moment] using hasDerivAt_scalarChannelMoment_pow_y hμ 0 lam y

theorem hasDerivAt_scalarChannelZ_lam (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun t => Z[μ, t, y])
      (y / (2 * √lam) * Mom[1, μ, lam, y] -
        Mom[2, μ, lam, y] / 2) lam := by
  simpa [scalarChannelZ_eq_moment] using hasDerivAt_scalarChannelMoment_pow_lam hμ 0 hlam y

/-- The free entropy in the observation coordinate: `F(lam) = ∫ Z log Z ∂N(0, 1)`. -/
theorem scalarChannelFreeEntropy_eq_integral (hlam : 0 ≤ lam) :
    scalarChannelFreeEntropy μ lam =
      ∫ y, Z[μ, lam, y] * log (Z[μ, lam, y]) ∂gaussianReal 0 1 := by
  obtain ⟨C, c, -, -, hb⟩ := isExpBdd_log_Z hμ hlam
  have h := integral_prod_comp_add_eq_integral hμ hlam (φ := fun _ => 1)
    (g := fun y => log (Z[μ, lam, y])) continuous_const
    (continuous_log_scalarChannelZ hμ hlam) (fun y => hb lam ⟨hlam, le_rfl⟩ y)
  simp only [one_mul] at h
  rw [scalarChannelFreeEntropy_def, h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [mul_comm]

/-- The integral of `Z * log Z` for the scalar Gaussian channel converges absolutely. -/
theorem integrable_scalarChannelZ_mul_log (hlam : 0 ≤ lam) :
    Integrable (fun y => Z[μ, lam, y] * log (Z[μ, lam, y])) (gaussianReal 0 1) := by
  obtain ⟨C, a, hC, ha, h⟩ := isExpBdd_Z (u := lam) hμ
  obtain ⟨C', a', hC', ha', h'⟩ := isExpBdd_log_Z hμ hlam
  have hl : lam ∈ Icc 0 lam := ⟨hlam, le_rfl⟩
  refine ((integrable_exp_mul_abs_gaussianReal (a + a')).const_mul (C * C')).mono'
    ((continuous_scalarChannelZ hμ lam).mul
      (continuous_log_scalarChannelZ hμ hlam)).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [norm_mul, add_mul, exp_add]
  exact (mul_le_mul (h _ hl y) (h' _ hl y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Entropy

/-! ### The posterior mean, the overlap, and the MMSE -/

/-- The overlap `q(lam) = 𝔼 [⟨x⟩²]` of the scalar Gaussian channel. -/
def scalarChannelOverlap (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, postMean[μ, lam, (√lam * p.1 + p.2)] ^ 2 ∂μ.prod (gaussianReal 0 1)

theorem scalarChannelOverlap_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelOverlap μ lam =
      ∫ p : ℝ × ℝ, postMean[μ, lam, (√lam * p.1 + p.2)] ^ 2
        ∂μ.prod (gaussianReal 0 1) := (rfl)

/-- The mutual information `I(lam) = lam 𝔼[X²] / 2 - F(lam)` of the scalar Gaussian channel. -/
def scalarChannelMutualInfo (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  lam * (∫ x, x ^ 2 ∂μ) / 2 - scalarChannelFreeEntropy μ lam

theorem scalarChannelMutualInfo_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelMutualInfo μ lam = lam * (∫ x, x ^ 2 ∂μ) / 2 - scalarChannelFreeEntropy μ lam :=
  (rfl)

/-- The minimum mean squared error `MMSE(lam) = 𝔼 [(x₀ - ⟨x⟩)²]`. -/
def scalarChannelMMSE (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (p.1 - postMean[μ, lam, (√lam * p.1 + p.2)]) ^ 2
    ∂μ.prod (gaussianReal 0 1)

theorem scalarChannelMMSE_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelMMSE μ lam =
      ∫ p : ℝ × ℝ, (p.1 - postMean[μ, lam, (√lam * p.1 + p.2)]) ^ 2
        ∂μ.prod (gaussianReal 0 1) := (rfl)

section Posterior

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

omit [IsProbabilityMeasure μ] hμ in
theorem scalarChannelPosteriorMean_eq (y : ℝ) :
    postMean[μ, lam, y] =
      Mom[1, μ, lam, y] / Z[μ, lam, y] := by
  rw [integral_tilted_eq_inv_smul, smul_eq_mul, div_eq_inv_mul]
  simp [mul_comm]

theorem isProbabilityMeasure_tilted_scalarChannelEnergy (hlam : 0 ≤ lam) (y : ℝ) :
    IsProbabilityMeasure (μ.tilted (fun x => √lam * x * y - lam * x ^ 2 / 2)) :=
  isProbabilityMeasure_tilted_of_ae_le (C := √lam * R * |y| + lam * R ^ 2 / 2)
    (by fun_prop)
    (hμ.mono fun x hx => (le_abs_self _).trans (abs_scalarChannelEnergy_le hlam hx y))

omit [IsProbabilityMeasure μ] in
theorem ae_abs_le_tilted_scalarChannelEnergy (lam y : ℝ) :
    ∀ᵐ x ∂μ.tilted (fun x => √lam * x * y - lam * x ^ 2 / 2), |x| ≤ R :=
  hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le

theorem abs_scalarChannelPosteriorMean_le (hlam : 0 ≤ lam) (y : ℝ) :
    |postMean[μ, lam, y]| ≤ R := by
  have : IsProbabilityMeasure (μ.tilted (fun x => √lam * x * y - lam * x ^ 2 / 2)) :=
    isProbabilityMeasure_tilted_scalarChannelEnergy hμ hlam y
  simpa [] using norm_integral_le_of_norm_le_const
    (f := fun x => x) (C := R)
    ((ae_abs_le_tilted_scalarChannelEnergy hμ lam y).mono fun x hx => by simpa using hx)

theorem continuous_scalarChannelPosteriorMean (hlam : 0 ≤ lam) :
    Continuous fun y => postMean[μ, lam, y] := by
  simp_rw [scalarChannelPosteriorMean_eq]
  exact (continuous_scalarChannelMoment_pow hμ 1 lam).div (continuous_scalarChannelZ hμ lam)
    fun y => (scalarChannelZ_pos hμ hlam y).ne'

/-- The overlap in the observation coordinate: `q(lam) = ∫ a² / Z ∂N(0, 1)`. -/
theorem scalarChannelOverlap_eq_integral (hlam : 0 ≤ lam) :
    scalarChannelOverlap μ lam =
      ∫ y, Mom[1, μ, lam, y] ^ 2 / Z[μ, lam, y] ∂gaussianReal 0 1 := by
  have h := integral_prod_comp_add_eq_integral hμ hlam (φ := fun _ => 1)
    (g := fun y => postMean[μ, lam, y] ^ 2) continuous_const
    ((continuous_scalarChannelPosteriorMean hμ hlam).pow 2) (C := R ^ 2) (c := 0)
    (fun y => by
      simpa [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_scalarChannelPosteriorMean_le hμ hlam y) 2)
  simp only [one_mul] at h
  rw [scalarChannelOverlap_def, h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hZ := (scalarChannelZ_pos hμ hlam y).ne'
  beta_reduce
  rw [scalarChannelPosteriorMean_eq y]
  generalize Z[μ, lam, y] = Z at *
  generalize Mom[1, μ, lam, y] = M1 at *
  field_simp

theorem scalarChannelPosteriorVar_eq (hlam : 0 ≤ lam) (y : ℝ) :
    postVar[μ, lam, y] = Mom[2, μ, lam, y] /
      Z[μ, lam, y] - (Mom[1, μ, lam, y] /
        Z[μ, lam, y]) ^ 2 := by
  have : IsProbabilityMeasure (μ.tilted (fun x => √lam * x * y - lam * x ^ 2 / 2)) :=
    isProbabilityMeasure_tilted_scalarChannelEnergy hμ hlam y
  have hL2 : MemLp id 2 (μ.tilted (fun x => √lam * x * y - lam * x ^ 2 / 2)) :=
    MemLp.of_bound aestronglyMeasurable_id R
      ((ae_abs_le_tilted_scalarChannelEnergy hμ lam y).mono fun x hx => by simpa using hx)
  rw [variance_eq_sub hL2]
  have h2 : ∫ x, x ^ 2 ∂μ.tilted (fun x => √lam * x * y - lam * x ^ 2 / 2) =
      Mom[2, μ, lam, y] / Z[μ, lam, y] := by
    rw [integral_tilted_eq_inv_smul, smul_eq_mul, div_eq_inv_mul]
    simp [mul_comm]
  have h1 := scalarChannelPosteriorMean_eq (μ := μ) (lam := lam) y
  simp only [Pi.pow_apply, id]
  rw [h2, ← h1]

end Posterior

/-! ### The overlap derivative (Exercise 7.3) -/

section Overlap

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

theorem hasDerivAt_scalarChannelMoment_sq_div_Z_lam (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun t => Mom[1, μ, t, y] ^ 2 / Z[μ, t, y])
      (2 * Mom[1, μ, lam, y] * (y * (√lam)⁻¹ / 2 *
          Mom[2, μ, lam, y] - Mom[3, μ, lam, y] / 2) *
          (Z[μ, lam, y])⁻¹ -
        Mom[1, μ, lam, y] ^ 2 * (y * (√lam)⁻¹ / 2 *
          Mom[1, μ, lam, y] - Mom[2, μ, lam, y] / 2) *
          ((Z[μ, lam, y])⁻¹) ^ 2) lam := by
  have hP : HasDerivAt (fun t => Mom[1, μ, t, y])
      (y / (2 * √lam) * Mom[2, μ, lam, y] -
        Mom[3, μ, lam, y] / 2) lam :=
    hasDerivAt_scalarChannelMoment_pow_lam hμ 1 hlam y
  have hZ := hasDerivAt_scalarChannelZ_lam hμ hlam y
  have hne := (scalarChannelZ_pos hμ hlam.le y).ne'
  refine ((hP.pow 2).div hZ hne).congr_deriv ?_
  simp only [Pi.pow_apply]
  generalize Z[μ, lam, y] = Z at *
  generalize Mom[1, μ, lam, y] = M1 at *
  generalize Mom[2, μ, lam, y] = M2 at *
  generalize Mom[3, μ, lam, y] = M3 at *
  field_simp
  ring

/-- The overlap derivative before Stein's lemma. -/
theorem hasDerivAt_scalarChannelOverlap_aux (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ y, (2 * Mom[1, μ, lam, y] * (y * (√lam)⁻¹ / 2 *
          Mom[2, μ, lam, y] - Mom[3, μ, lam, y] / 2) *
          (Z[μ, lam, y])⁻¹ -
        Mom[1, μ, lam, y] ^ 2 * (y * (√lam)⁻¹ / 2 *
          Mom[1, μ, lam, y] - Mom[2, μ, lam, y] / 2) *
          ((Z[μ, lam, y])⁻¹) ^ 2) ∂gaussianReal 0 1) lam := by
  have hu : 0 ≤ 2 * lam := by positivity
  have hsub : Icc (lam / 2) (2 * lam) ⊆ Icc 0 (2 * lam) := Icc_subset_Icc (by positivity) le_rfl
  have hP (k : ℕ) := (isExpBdd_moment_pow hμ k (u := 2 * lam)).mono hsub
  have hZi := (isExpBdd_Z_inv hμ (u := 2 * lam)).mono hsub
  have hq := (IsExpBdd.id_y (Λ := Icc (lam / 2) (2 * lam))).mul
    (isExpBdd_sqrt_inv (u := 2 * lam) (by positivity : 0 < lam / 2)) |>.div_const 2
  obtain ⟨C, c, -, -, hb⟩ := ((((IsExpBdd.const 2).mul (hP 1)).mul
    ((hq.mul (hP 2)).sub ((hP 3).div_const 2))).mul hZi).sub
    ((((hP 1).pow 2).mul ((hq.mul (hP 1)).sub ((hP 2).div_const 2))).mul (hZi.pow 2))
  obtain ⟨C', c', -, -, hb'⟩ := ((hP 1).pow 2).mul hZi
  have hball : Metric.ball lam (lam / 2) ⊆ Icc (lam / 2) (2 * lam) := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; constructor <;> linarith [ht.1, ht.2]
  have hcont (t : ℝ) (ht : 0 ≤ t) : Continuous fun y =>
      Mom[1, μ, t, y] ^ 2 / Z[μ, t, y] :=
    ((continuous_scalarChannelMoment_pow hμ 1 t).pow 2).div (continuous_scalarChannelZ hμ t)
      fun y => (scalarChannelZ_pos hμ ht y).ne'
  have h := hasDerivAt_integral_gaussianReal_of_le_exp_abs (m := 0) (v := 1) (t₀ := lam)
    (δ := lam / 2) (by positivity)
    (G := fun t y => Mom[1, μ, t, y] ^ 2 / Z[μ, t, y])
    (G' := fun t y => 2 * Mom[1, μ, t, y] * (y * (√t)⁻¹ / 2 *
          Mom[2, μ, t, y] - Mom[3, μ, t, y] / 2) *
          (Z[μ, t, y])⁻¹ -
        Mom[1, μ, t, y] ^ 2 * (y * (√t)⁻¹ / 2 *
          Mom[1, μ, t, y] - Mom[2, μ, t, y] / 2) *
          ((Z[μ, t, y])⁻¹) ^ 2)
    (fun t ht => (hcont t (by linarith [(hball ht).1])).aestronglyMeasurable) ?_
    (fun y t ht => hasDerivAt_scalarChannelMoment_sq_div_Z_lam hμ
      (by linarith [(hball ht).1]) y)
    (fun y t ht => hb t (hball ht) y)
  · refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlam] with t ht
    exact scalarChannelOverlap_eq_integral hμ (le_of_lt ht)
  · exact integrable_of_le_exp_abs_gaussianReal (C := C') (c := c')
      (hcont lam hlam.le).aestronglyMeasurable fun y => by
        simpa [div_eq_mul_inv] using hb' lam ⟨by linarith, by linarith⟩ y

theorem hasDerivAt_dOverlap_steinFn (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun y => (√lam)⁻¹ / 2 * (2 * Mom[1, μ, lam, y] *
      Mom[2, μ, lam, y] * (Z[μ, lam, y])⁻¹ -
      Mom[1, μ, lam, y] ^ 3 * ((Z[μ, lam, y])⁻¹) ^ 2))
    ((Mom[2, μ, lam, y] ^ 2 + Mom[1, μ, lam, y] *
        Mom[3, μ, lam, y]) * (Z[μ, lam, y])⁻¹ -
      5 / 2 * Mom[1, μ, lam, y] ^ 2 * Mom[2, μ, lam, y] *
        ((Z[μ, lam, y])⁻¹) ^ 2 +
      Mom[1, μ, lam, y] ^ 4 * ((Z[μ, lam, y])⁻¹) ^ 3) y := by
  have hP1 : HasDerivAt (fun t => Mom[1, μ, lam, t])
      (√lam * Mom[2, μ, lam, y]) y :=
    hasDerivAt_scalarChannelMoment_pow_y hμ 1 lam y
  have hP2 : HasDerivAt (fun t => Mom[2, μ, lam, t])
      (√lam * Mom[3, μ, lam, y]) y :=
    hasDerivAt_scalarChannelMoment_pow_y hμ 2 lam y
  have hZ := hasDerivAt_scalarChannelZ_y hμ lam y
  have hne := (scalarChannelZ_pos hμ hlam.le y).ne'
  refine (((((hP1.const_mul 2).mul hP2).mul (hZ.inv hne)).sub
    ((hP1.pow 3).mul ((hZ.inv hne).pow 2))).const_mul ((√lam)⁻¹ / 2)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.inv_apply]
  have hZZ : Z[μ, lam, y] * (Z[μ, lam, y])⁻¹ = 1 := mul_inv_cancel₀ hne
  generalize Z[μ, lam, y] = Z at *
  generalize Mom[1, μ, lam, y] = M1 at *
  generalize Mom[2, μ, lam, y] = M2 at *
  generalize Mom[3, μ, lam, y] = M3 at *
  field_simp
  linear_combination (2 * M1 ^ 4) * hZZ

/-- **Stein step for the overlap:** `q'(lam) = ∫ Z (b / Z - (a / Z)²)² ∂N(0,1)`, i.e. the posterior
variance squared averaged over the output law. -/
theorem integral_dOverlap_eq (hlam : 0 < lam) :
    ∫ y, (2 * Mom[1, μ, lam, y] * (y * (√lam)⁻¹ / 2 *
          Mom[2, μ, lam, y] - Mom[3, μ, lam, y] / 2) *
          (Z[μ, lam, y])⁻¹ -
        Mom[1, μ, lam, y] ^ 2 * (y * (√lam)⁻¹ / 2 *
          Mom[1, μ, lam, y] - Mom[2, μ, lam, y] / 2) *
          ((Z[μ, lam, y])⁻¹) ^ 2) ∂gaussianReal 0 1 =
      ∫ y, Z[μ, lam, y] * (Mom[2, μ, lam, y] /
        Z[μ, lam, y] - (Mom[1, μ, lam, y] /
          Z[μ, lam, y]) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have hs : √lam ≠ 0 := (sqrt_pos.2 hlam).ne'
  have hd := hasDerivAt_dOverlap_steinFn hμ hlam
  have hu : 0 ≤ 2 * lam := by positivity
  have hsub : Icc (lam / 2) (2 * lam) ⊆ Icc 0 (2 * lam) := Icc_subset_Icc (by positivity) le_rfl
  have hmem : lam ∈ Icc (lam / 2) (2 * lam) := ⟨by linarith, by linarith⟩
  have hP (k : ℕ) := (isExpBdd_moment_pow hμ k (u := 2 * lam)).mono hsub
  have hZi := (isExpBdd_Z_inv hμ (u := 2 * lam)).mono hsub
  have hc := (isExpBdd_sqrt_inv (u := 2 * lam) (by positivity : 0 < lam / 2)).div_const 2
  have hH := hc.mul ((((IsExpBdd.const 2).mul (hP 1)).mul (hP 2)).mul hZi |>.sub
    (((hP 1).pow 3).mul (hZi.pow 2)))
  have hH' := ((((hP 2).pow 2).add ((hP 1).mul (hP 3))).mul hZi).sub
    ((((IsExpBdd.const (5 / 2)).mul ((hP 1).pow 2)).mul (hP 2)).mul (hZi.pow 2)) |>.add
    (((hP 1).pow 4).mul (hZi.pow 3))
  have hK := ((hP 1).mul (hP 3)).mul hZi |>.sub
    ((((IsExpBdd.const (1 / 2)).mul ((hP 1).pow 2)).mul (hP 2)).mul (hZi.pow 2))
  obtain ⟨C₄, c₄, -, -, hb₄⟩ := IsExpBdd.id_y.mul hH
  obtain ⟨C₁, c₁, -, -, hb₁⟩ := hH
  obtain ⟨C₂, c₂, -, -, hb₂⟩ := hH'
  obtain ⟨C₃, c₃, -, -, hb₃⟩ := hK
  have c1 := continuous_scalarChannelMoment_pow hμ 1 lam
  have c2 := continuous_scalarChannelMoment_pow hμ 2 lam
  have c3 := continuous_scalarChannelMoment_pow hμ 3 lam
  have cZi : Continuous fun y => (Z[μ, lam, y])⁻¹ :=
    (continuous_scalarChannelZ hμ lam).inv₀ fun y => (scalarChannelZ_pos hμ hlam.le y).ne'
  have hne := fun y => (scalarChannelZ_pos hμ hlam.le y).ne'
  have hst := integral_id_mul_sub_gaussianReal_eq hd
    (K := fun y => Mom[1, μ, lam, y] * Mom[3, μ, lam, y] *
      (Z[μ, lam, y])⁻¹ - 1 / 2 * Mom[1, μ, lam, y] ^ 2 *
        Mom[2, μ, lam, y] * ((Z[μ, lam, y])⁻¹) ^ 2)
    (by fun_prop) (fun y => hb₁ lam hmem y) (fun y => hb₂ lam hmem y)
    (fun y => hb₃ lam hmem y)
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans
    (hst.trans (integral_congr_ae (.of_forall fun y => ?_)))
  · ring
  · have := hne y
    beta_reduce
    generalize Z[μ, lam, y] = Z at *
    generalize Mom[1, μ, lam, y] = M1 at *
    generalize Mom[2, μ, lam, y] = M2 at *
    generalize Mom[3, μ, lam, y] = M3 at *
    field_simp
    ring

/-- **The overlap derivative (Exercise 7.3):** `q'(lam) = ∫ Z (b / Z - (a / Z)²)² ∂N(0, 1)`, the
posterior variance squared averaged over the output law. -/
theorem hasDerivAt_scalarChannelOverlap (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ y, Z[μ, lam, y] * (Mom[2, μ, lam, y] /
        Z[μ, lam, y] - (Mom[1, μ, lam, y] /
          Z[μ, lam, y]) ^ 2) ^ 2 ∂gaussianReal 0 1) lam :=
  (hasDerivAt_scalarChannelOverlap_aux hμ hlam).congr_deriv (integral_dOverlap_eq hμ hlam)

theorem scalarChannelPosteriorVar_mem_Icc (hlam : 0 ≤ lam) (y : ℝ) :
    postVar[μ, lam, y] ∈ Icc 0 (R ^ 2) :=
  haveI := isProbabilityMeasure_tilted_scalarChannelEnergy hμ hlam y
  variance_mem_Icc_of_ae_abs_le aemeasurable_id (ae_abs_le_tilted_scalarChannelEnergy hμ lam y)

/-- **Exercise 7.3, in the form of the book:** `q'(lam) = 𝔼 [Var(x | Y)²]`. -/
theorem hasDerivAt_scalarChannelOverlap_posteriorVar (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ p : ℝ × ℝ, postVar[μ, lam, √lam * p.1 + p.2] ^ 2
        ∂μ.prod (gaussianReal 0 1)) lam := by
  refine (hasDerivAt_scalarChannelOverlap hμ hlam).congr_deriv ?_
  have hvc : Continuous fun y => postVar[μ, lam, y] := by
    simp_rw [scalarChannelPosteriorVar_eq hμ hlam.le]
    exact ((continuous_scalarChannelMoment_pow hμ 2 lam).div (continuous_scalarChannelZ hμ lam)
      fun y => (scalarChannelZ_pos hμ hlam.le y).ne').sub
      (((continuous_scalarChannelMoment_pow hμ 1 lam).div (continuous_scalarChannelZ hμ lam)
        fun y => (scalarChannelZ_pos hμ hlam.le y).ne').pow 2)
  have h := integral_prod_comp_add_eq_integral hμ hlam.le (φ := fun _ => 1)
    (g := fun y => postVar[μ, lam, y] ^ 2) continuous_const (hvc.pow 2)
    (C := R ^ 4) (c := 0) (fun y => by
      have := scalarChannelPosteriorVar_mem_Icc hμ hlam.le y
      rw [abs_of_nonneg (sq_nonneg _), zero_mul, exp_zero, mul_one]
      calc postVar[μ, lam, y] ^ 2 ≤ (R ^ 2) ^ 2 := by
            exact pow_le_pow_left₀ this.1 this.2 2
        _ = R ^ 4 := by ring)
  simp only [one_mul] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [scalarChannelPosteriorVar_eq hμ hlam.le y]
  ring

end Overlap

end ProbabilityTheory
