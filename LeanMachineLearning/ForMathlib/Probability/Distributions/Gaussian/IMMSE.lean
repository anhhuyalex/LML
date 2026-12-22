/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScalarChannel
public import Mathlib.Analysis.Convex.Deriv

/-!
# The I-MMSE theorem, the overlap derivative, and convexity of the Gaussian channel

This file formalizes Section 7.2.5 (Theorem 14, Eqs. (7.42)--(7.50)) and Exercise 7.3 of
Krzakala--Zdeborová, *Statistical physics of inference*, for a probability prior `μ` on `ℝ` with
bounded support. With `Y = √lam * x₀ + z`, `z ∼ N(0, 1)`:

* `scalarChannelFreeEntropy μ lam = 𝔼 [log Z(lam, Y)]` is the free entropy `F`;
* `scalarChannelOverlap μ lam = 𝔼 [⟨x⟩²]` is the overlap `q`;
* `scalarChannelMMSE μ lam = 𝔼 [(x₀ - ⟨x⟩)²]` and
  `scalarChannelMutualInfo μ lam = lam 𝔼[X²] / 2 - F(lam)`.

Every expectation over `(x₀, z)` is transferred to a Gaussian integral over `y` with density `Z`
(`integral_prod_comp_add_eq_integral`). Stein's lemma in `y` then makes the `log Z` terms cancel in
`F'`, and the same cancellation structure gives `q'`.

## Main results

* `ProbabilityTheory.hasDerivAt_scalarChannelFreeEntropy`: `F'(lam) = q(lam) / 2` (7.43).
* `ProbabilityTheory.integral_mul_scalarChannelPosteriorMean_eq_overlap`: the Nishimori identity
  `𝔼 [x₀ ⟨x⟩] = 𝔼 [⟨x⟩²]`.
* `ProbabilityTheory.scalarChannelMMSE_eq`: `MMSE(lam) = 𝔼 [X²] - q(lam)`.
* `ProbabilityTheory.hasDerivAt_scalarChannelMutualInfo`: the I-MMSE theorem
  `I'(lam) = MMSE(lam) / 2` (7.42).
* `ProbabilityTheory.hasDerivAt_scalarChannelOverlap_posteriorVar`:
  `q'(lam) = 𝔼 [Var(x | Y)²]` (Exercise 7.3).
* `ProbabilityTheory.convexOn_scalarChannelFreeEntropy`,
  `ProbabilityTheory.concaveOn_scalarChannelMutualInfo`: convexity of `F` and concavity of `I`
  on `(0, ∞)` (Exercise 7.3).

The book needs only a finite second moment; we assume `∀ᵐ x ∂μ, |x| ≤ R` so that every
differentiation under the integral sign is elementary (see the blueprint comparison remark).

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
  ∫ p : ℝ × ℝ, log (scalarChannelZ μ lam (√lam * p.1 + p.2)) ∂μ.prod (gaussianReal 0 1)

theorem scalarChannelFreeEntropy_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelFreeEntropy μ lam =
      ∫ p : ℝ × ℝ, log (scalarChannelZ μ lam (√lam * p.1 + p.2)) ∂μ.prod (gaussianReal 0 1) :=
  (rfl)

section Entropy

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

theorem hasDerivAt_scalarChannelZ_y (lam y : ℝ) :
    HasDerivAt (fun t => scalarChannelZ μ lam t)
      (√lam * scalarChannelMoment μ lam y (· ^ 1)) y := by
  simpa [scalarChannelZ_eq_moment] using hasDerivAt_scalarChannelMoment_pow_y hμ 0 lam y

theorem hasDerivAt_scalarChannelZ_lam (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun t => scalarChannelZ μ t y)
      (y / (2 * √lam) * scalarChannelMoment μ lam y (· ^ 1) -
        scalarChannelMoment μ lam y (· ^ 2) / 2) lam := by
  simpa [scalarChannelZ_eq_moment] using hasDerivAt_scalarChannelMoment_pow_lam hμ 0 hlam y

/-- The free entropy in the observation coordinate: `F(lam) = ∫ Z log Z ∂N(0, 1)`. -/
theorem scalarChannelFreeEntropy_eq_integral (hlam : 0 ≤ lam) :
    scalarChannelFreeEntropy μ lam =
      ∫ y, scalarChannelZ μ lam y * log (scalarChannelZ μ lam y) ∂gaussianReal 0 1 := by
  obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hμ hlam
  have h := integral_prod_comp_add_eq_integral hμ hlam (φ := fun _ => 1)
    (g := fun y => log (scalarChannelZ μ lam y)) continuous_const
    (continuous_log_scalarChannelZ hμ hlam) hc (fun y => hb lam ⟨hlam, le_rfl⟩ y)
  simp only [one_mul] at h
  rw [scalarChannelFreeEntropy_def, h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [mul_comm, scalarChannelMoment_def, scalarChannelZ_def]


theorem hasDerivAt_scalarChannelZ_mul_log_lam (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun t => scalarChannelZ μ t y * log (scalarChannelZ μ t y))
      ((log (scalarChannelZ μ lam y) + 1) *
        (y * (√lam)⁻¹ / 2 * scalarChannelMoment μ lam y (· ^ 1) -
          scalarChannelMoment μ lam y (· ^ 2) / 2)) lam := by
  have hZ := hasDerivAt_scalarChannelZ_lam hμ hlam y
  have hne := (scalarChannelZ_pos hμ hlam.le y).ne'
  refine (hZ.mul (hZ.log hne)).congr_deriv ?_
  field_simp

theorem isExpBdd_integrand_dFreeEntropy (hlam : 0 < lam) :
    IsExpBdd (Icc (lam / 2) (2 * lam)) (fun t y =>
      (log (scalarChannelZ μ t y) + 1) * (y * (√t)⁻¹ / 2 * scalarChannelMoment μ t y (· ^ 1) -
        scalarChannelMoment μ t y (· ^ 2) / 2)) := by
  have hsub : Icc (lam / 2) (2 * lam) ⊆ Icc 0 (2 * lam) := Icc_subset_Icc (by positivity) le_rfl
  have hu : 0 ≤ 2 * lam := by positivity
  have h1 := ((isExpBdd_log_Z hμ hu).mono hsub).add (.const 1)
  have h2 := (((IsExpBdd.id_y (Λ := Icc (lam / 2) (2 * lam))).mul
    (isExpBdd_sqrt_inv (u := 2 * lam) (by positivity))).div_const 2).mul
    ((isExpBdd_moment_pow hμ 1 (u := 2 * lam)).mono hsub)
  have h3 := (isExpBdd_moment_pow hμ 2 (u := 2 * lam)).mono hsub |>.div_const 2
  exact h1.mul (h2.sub h3)


/-- **Free entropy derivative before Stein's lemma:**
`F'(lam) = 𝔼_y [(log Z + 1) (y a / (2 √lam) - b / 2)]` with `a = ∫ x e^E`, `b = ∫ x² e^E`. -/
theorem hasDerivAt_scalarChannelFreeEntropy_aux (hlam : 0 < lam) :
    HasDerivAt (scalarChannelFreeEntropy μ)
      (∫ y, (log (scalarChannelZ μ lam y) + 1) *
        (y * (√lam)⁻¹ / 2 * scalarChannelMoment μ lam y (· ^ 1) -
          scalarChannelMoment μ lam y (· ^ 2) / 2) ∂gaussianReal 0 1) lam := by
  obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_integrand_dFreeEntropy hμ hlam
  have hu : 0 ≤ 2 * lam := by positivity
  have hball : Metric.ball lam (lam / 2) ⊆ Icc (lam / 2) (2 * lam) := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; constructor <;> linarith [ht.1, ht.2]
  have hΦ (t : ℝ) (ht : 0 ≤ t) : Continuous fun y =>
      scalarChannelZ μ t y * log (scalarChannelZ μ t y) :=
    (continuous_scalarChannelZ hμ t).mul (continuous_log_scalarChannelZ hμ ht)
  have h := hasDerivAt_integral_gaussianReal_of_le_exp_abs (m := 0) (v := 1) (t₀ := lam)
    (δ := lam / 2) (by positivity)
    (G := fun t y => scalarChannelZ μ t y * log (scalarChannelZ μ t y))
    (G' := fun t y => (log (scalarChannelZ μ t y) + 1) *
      (y * (√t)⁻¹ / 2 * scalarChannelMoment μ t y (· ^ 1) - scalarChannelMoment μ t y (· ^ 2) / 2))
    (fun t ht => (hΦ t (by linarith [(hball ht).1])).aestronglyMeasurable) ?_ ?_
    (fun y t ht => hasDerivAt_scalarChannelZ_mul_log_lam hμ (by linarith [(hball ht).1]) y)
    (fun y t ht => hb t (hball ht) y)
  · refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlam] with t ht
    exact scalarChannelFreeEntropy_eq_integral hμ (le_of_lt ht)
  · obtain ⟨C', c', hC', hc', hb'⟩ := (isExpBdd_Z hμ (u := lam)).mul (isExpBdd_log_Z hμ hlam.le)
    exact integrable_of_le_exp_abs_gaussianReal (hΦ lam hlam.le).aestronglyMeasurable
      fun y => hb' lam ⟨hlam.le, le_rfl⟩ y
  · exact (((continuous_log_scalarChannelZ hμ hlam.le).add continuous_const).mul
      ((((continuous_id.mul continuous_const).div_const 2).mul
        (continuous_scalarChannelMoment_pow hμ 1 lam)).sub
        ((continuous_scalarChannelMoment_pow hμ 2 lam).div_const 2))).aestronglyMeasurable


theorem hasDerivAt_dFreeEntropy_steinFn (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun y => (log (scalarChannelZ μ lam y) + 1) *
    ((√lam)⁻¹ / 2 * scalarChannelMoment μ lam y (· ^ 1)))
    (scalarChannelMoment μ lam y (· ^ 1) ^ 2 / (2 * scalarChannelZ μ lam y) +
      (log (scalarChannelZ μ lam y) + 1) * (scalarChannelMoment μ lam y (· ^ 2) / 2)) y := by
  have hZ := hasDerivAt_scalarChannelZ_y hμ lam y
  have hne := (scalarChannelZ_pos hμ hlam.le y).ne'
  have ha : HasDerivAt (fun t => scalarChannelMoment μ lam t (· ^ 1))
      (√lam * scalarChannelMoment μ lam y (· ^ 2)) y :=
    hasDerivAt_scalarChannelMoment_pow_y hμ 1 lam y
  refine (((hZ.log hne).add_const 1).mul (ha.const_mul ((√lam)⁻¹ / 2))).congr_deriv ?_
  have : √lam ≠ 0 := (sqrt_pos.2 hlam).ne'
  field_simp

/-- **Stein step for the free entropy:** the `log Z` terms cancel and
`∫ (log Z + 1) (y a / (2 √lam) - b / 2) ∂N(0,1) = ∫ a² / (2 Z) ∂N(0,1)`. -/
theorem integral_dFreeEntropy_eq (hlam : 0 < lam) :
    ∫ y, (log (scalarChannelZ μ lam y) + 1) *
        (y * (√lam)⁻¹ / 2 * scalarChannelMoment μ lam y (· ^ 1) -
          scalarChannelMoment μ lam y (· ^ 2) / 2) ∂gaussianReal 0 1 =
      ∫ y, scalarChannelMoment μ lam y (· ^ 1) ^ 2 / (2 * scalarChannelZ μ lam y)
        ∂gaussianReal 0 1 := by
  have hsub : Icc (lam / 2) (2 * lam) ⊆ Icc 0 (2 * lam) := Icc_subset_Icc (by positivity) le_rfl
  have hu : 0 ≤ 2 * lam := by positivity
  have hmem : lam ∈ Icc (lam / 2) (2 * lam) := ⟨by linarith, by linarith⟩
  have hs : (√lam)⁻¹ ≠ 0 := (inv_pos.2 (sqrt_pos.2 hlam)).ne'
  -- the Stein pair `h`, `h'`
  have hd := hasDerivAt_dFreeEntropy_steinFn hμ hlam
  have hH := ((isExpBdd_sqrt_inv (u := 2 * lam) (by positivity)).div_const 2).mul
    ((isExpBdd_moment_pow hμ 1 (u := 2 * lam)).mono hsub)
  have hlog := ((isExpBdd_log_Z hμ hu).mono hsub).add (.const 1)
  have hK := hlog.mul ((isExpBdd_moment_pow hμ 2 (u := 2 * lam)).mono hsub |>.div_const 2)
  have hA : IsExpBdd (Icc (lam / 2) (2 * lam)) (fun t y =>
      scalarChannelMoment μ t y (· ^ 1) ^ 2 / (2 * scalarChannelZ μ t y)) :=
    (((isExpBdd_moment_pow hμ 1 (u := 2 * lam)).mono hsub).mul
      ((isExpBdd_moment_pow hμ 1 (u := 2 * lam)).mono hsub) |>.mul
      ((isExpBdd_Z_inv hμ (u := 2 * lam)).mono hsub |>.div_const 2)).congr
      fun t y => by ring
  obtain ⟨C₁, c₁, -, -, hb₁⟩ := hlog.mul hH
  obtain ⟨C₂, c₂, -, -, hb₂⟩ := hA.add hK
  obtain ⟨C₃, c₃, -, -, hb₃⟩ := hK
  have cK : Continuous fun y => (log (scalarChannelZ μ lam y) + 1) *
      (scalarChannelMoment μ lam y (· ^ 2) / 2) :=
    ((continuous_log_scalarChannelZ hμ hlam.le).add continuous_const).mul
      ((continuous_scalarChannelMoment_pow hμ 2 lam).div_const 2)
  have hst := integral_id_mul_sub_gaussianReal_eq hd cK
    (fun y => by simpa using hb₁ lam hmem y) (fun y => hb₂ lam hmem y) (fun y => hb₃ lam hmem y)
  exact (integral_congr_ae (.of_forall fun y => by ring)).trans
    (hst.trans (integral_congr_ae (.of_forall fun y => by ring)))

end Entropy

/-! ### The posterior mean, the overlap, and the MMSE -/

/-- The overlap `q(lam) = 𝔼 [⟨x⟩²]` of the scalar Gaussian channel. -/
def scalarChannelOverlap (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2) ^ 2 ∂μ.prod (gaussianReal 0 1)

theorem scalarChannelOverlap_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelOverlap μ lam =
      ∫ p : ℝ × ℝ, scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2) ^ 2
        ∂μ.prod (gaussianReal 0 1) := (rfl)

/-- The mutual information `I(lam) = lam 𝔼[X²] / 2 - F(lam)` of the scalar Gaussian channel. -/
def scalarChannelMutualInfo (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  lam * (∫ x, x ^ 2 ∂μ) / 2 - scalarChannelFreeEntropy μ lam

theorem scalarChannelMutualInfo_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelMutualInfo μ lam = lam * (∫ x, x ^ 2 ∂μ) / 2 - scalarChannelFreeEntropy μ lam :=
  (rfl)

/-- The minimum mean squared error `MMSE(lam) = 𝔼 [(x₀ - ⟨x⟩)²]`. -/
def scalarChannelMMSE (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (p.1 - scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2)) ^ 2
    ∂μ.prod (gaussianReal 0 1)

theorem scalarChannelMMSE_def (μ : Measure ℝ) (lam : ℝ) :
    scalarChannelMMSE μ lam =
      ∫ p : ℝ × ℝ, (p.1 - scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2)) ^ 2
        ∂μ.prod (gaussianReal 0 1) := (rfl)

/-- The posterior variance `Var(x | y)`: the variance of the Gibbs measure. -/
def scalarChannelPosteriorVar (μ : Measure ℝ) (lam y : ℝ) : ℝ :=
  variance id (μ.tilted (scalarChannelEnergy lam y))

theorem scalarChannelPosteriorVar_def (μ : Measure ℝ) (lam y : ℝ) :
    scalarChannelPosteriorVar μ lam y = variance id (μ.tilted (scalarChannelEnergy lam y)) :=
  (rfl)

section Posterior

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

omit [IsProbabilityMeasure μ] hμ in
theorem scalarChannelPosteriorMean_eq (y : ℝ) :
    scalarChannelPosteriorMean μ lam y =
      scalarChannelMoment μ lam y (· ^ 1) / scalarChannelZ μ lam y := by
  rw [scalarChannelPosteriorMean_def, integral_tilted_eq_inv_smul, smul_eq_mul, div_eq_inv_mul]
  simp [scalarChannelMoment_def, scalarChannelZ_def, mul_comm]

theorem isProbabilityMeasure_tilted_scalarChannelEnergy (hlam : 0 ≤ lam) (y : ℝ) :
    IsProbabilityMeasure (μ.tilted (scalarChannelEnergy lam y)) :=
  isProbabilityMeasure_tilted_of_ae_le (C := √lam * R * |y| + lam * R ^ 2 / 2)
    (by unfold scalarChannelEnergy; fun_prop)
    (hμ.mono fun x hx => (le_abs_self _).trans (abs_scalarChannelEnergy_le hlam hx y))

omit [IsProbabilityMeasure μ] in
theorem ae_abs_le_tilted_scalarChannelEnergy (lam y : ℝ) :
    ∀ᵐ x ∂μ.tilted (scalarChannelEnergy lam y), |x| ≤ R :=
  hμ.filter_mono (tilted_absolutelyContinuous μ _).ae_le

theorem abs_scalarChannelPosteriorMean_le (hlam : 0 ≤ lam) (y : ℝ) :
    |scalarChannelPosteriorMean μ lam y| ≤ R := by
  have : IsProbabilityMeasure (μ.tilted (scalarChannelEnergy lam y)) :=
    isProbabilityMeasure_tilted_scalarChannelEnergy hμ hlam y
  simpa [scalarChannelPosteriorMean_def] using norm_integral_le_of_norm_le_const
    (f := fun x => x) (C := R)
    ((ae_abs_le_tilted_scalarChannelEnergy hμ lam y).mono fun x hx => by simpa using hx)

theorem continuous_scalarChannelPosteriorMean (hlam : 0 ≤ lam) :
    Continuous fun y => scalarChannelPosteriorMean μ lam y := by
  simp_rw [scalarChannelPosteriorMean_eq]
  exact (continuous_scalarChannelMoment_pow hμ 1 lam).div (continuous_scalarChannelZ hμ lam)
    fun y => (scalarChannelZ_pos hμ hlam y).ne'

/-- The overlap in the observation coordinate: `q(lam) = ∫ a² / Z ∂N(0, 1)`. -/
theorem scalarChannelOverlap_eq_integral (hlam : 0 ≤ lam) :
    scalarChannelOverlap μ lam =
      ∫ y, scalarChannelMoment μ lam y (· ^ 1) ^ 2 / scalarChannelZ μ lam y ∂gaussianReal 0 1 := by
  have h := integral_prod_comp_add_eq_integral hμ hlam (φ := fun _ => 1)
    (g := fun y => scalarChannelPosteriorMean μ lam y ^ 2) continuous_const
    ((continuous_scalarChannelPosteriorMean hμ hlam).pow 2) (C := R ^ 2) (c := 0) le_rfl
    (fun y => by
      simpa [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_scalarChannelPosteriorMean_le hμ hlam y) 2)
  simp only [one_mul] at h
  rw [scalarChannelOverlap_def, h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hZ := (scalarChannelZ_pos hμ hlam y).ne'
  have h1 : scalarChannelMoment μ lam y (fun _ => 1) = scalarChannelZ μ lam y := by
    simp [scalarChannelMoment_def, scalarChannelZ_def]
  beta_reduce
  rw [scalarChannelPosteriorMean_eq y, h1]
  field_simp


/-- **Free entropy derivative (7.43):** `F'(lam) = q(lam) / 2`. -/
theorem hasDerivAt_scalarChannelFreeEntropy (hlam : 0 < lam) :
    HasDerivAt (scalarChannelFreeEntropy μ) (scalarChannelOverlap μ lam / 2) lam := by
  refine (hasDerivAt_scalarChannelFreeEntropy_aux hμ hlam).congr_deriv ?_
  rw [integral_dFreeEntropy_eq hμ hlam, scalarChannelOverlap_eq_integral hμ hlam.le,
    ← integral_div]
  exact integral_congr_ae (.of_forall fun y => by ring)

theorem scalarChannelPosteriorVar_eq (hlam : 0 ≤ lam) (y : ℝ) :
    scalarChannelPosteriorVar μ lam y = scalarChannelMoment μ lam y (· ^ 2) /
      scalarChannelZ μ lam y - (scalarChannelMoment μ lam y (· ^ 1) /
        scalarChannelZ μ lam y) ^ 2 := by
  have : IsProbabilityMeasure (μ.tilted (scalarChannelEnergy lam y)) :=
    isProbabilityMeasure_tilted_scalarChannelEnergy hμ hlam y
  have hL2 : MemLp id 2 (μ.tilted (scalarChannelEnergy lam y)) :=
    MemLp.of_bound aestronglyMeasurable_id R
      ((ae_abs_le_tilted_scalarChannelEnergy hμ lam y).mono fun x hx => by simpa using hx)
  rw [scalarChannelPosteriorVar_def, variance_eq_sub hL2]
  have h2 : ∫ x, x ^ 2 ∂μ.tilted (scalarChannelEnergy lam y) =
      scalarChannelMoment μ lam y (· ^ 2) / scalarChannelZ μ lam y := by
    rw [integral_tilted_eq_inv_smul, smul_eq_mul, div_eq_inv_mul]
    simp [scalarChannelMoment_def, scalarChannelZ_def, mul_comm]
  have h1 := scalarChannelPosteriorMean_eq (μ := μ) (lam := lam) y
  simp only [Pi.pow_apply, id]
  rw [h2, ← h1, scalarChannelPosteriorMean_def]

/-- **Nishimori identity for the scalar Gaussian channel:** `𝔼 [x₀ ⟨x⟩] = 𝔼 [⟨x⟩²] = q(lam)`. -/
theorem integral_mul_scalarChannelPosteriorMean_eq_overlap (hlam : 0 ≤ lam) :
    ∫ p : ℝ × ℝ, p.1 * scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2)
      ∂μ.prod (gaussianReal 0 1) = scalarChannelOverlap μ lam := by
  have hm := abs_scalarChannelPosteriorMean_le hμ hlam
  have h := integral_prod_comp_add_eq_integral hμ hlam (φ := fun x => x)
    (g := fun y => scalarChannelPosteriorMean μ lam y) continuous_id
    (continuous_scalarChannelPosteriorMean hμ hlam) (C := R) (c := 0) le_rfl
    (fun y => by simpa using hm y)
  rw [h, scalarChannelOverlap_eq_integral hμ hlam]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [scalarChannelPosteriorMean_eq y]
  have : scalarChannelMoment μ lam y (fun x => x) = scalarChannelMoment μ lam y (· ^ 1) := by
    simp [scalarChannelMoment_def]
  rw [this]
  have hZ := (scalarChannelZ_pos hμ hlam y).ne'
  field_simp

/-- **Nishimori identity, MMSE form:** `MMSE(lam) = 𝔼[X²] - q(lam)`. -/
theorem scalarChannelMMSE_eq (hlam : 0 ≤ lam) :
    scalarChannelMMSE μ lam = (∫ x, x ^ 2 ∂μ) - scalarChannelOverlap μ lam := by
  have hR := nonneg_of_ae_abs_le hμ
  have hm := abs_scalarChannelPosteriorMean_le hμ hlam
  have hmc : Continuous fun p : ℝ × ℝ =>
      scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2) :=
    (continuous_scalarChannelPosteriorMean hμ hlam).comp (by fun_prop)
  have hp : ∀ᵐ p ∂μ.prod (gaussianReal 0 1), |p.1| ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  have iB : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ p, |p.1| ≤ R → |f p| ≤ R ^ 2) →
      Integrable f (μ.prod (gaussianReal 0 1)) := fun f hf hb =>
    (integrable_const (R ^ 2)).mono' hf.aestronglyMeasurable (hp.mono fun p hp => hb p hp)
  have i1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (μ.prod (gaussianReal 0 1)) :=
    iB _ (by fun_prop) fun p hp => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have i2 : Integrable (fun p : ℝ × ℝ => p.1 *
      scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2)) (μ.prod (gaussianReal 0 1)) :=
    iB _ (by fun_prop) fun p hp => by
      rw [abs_mul, sq]; exact mul_le_mul hp (hm _) (abs_nonneg _) hR
  have i3 : Integrable (fun p : ℝ × ℝ => scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2) ^ 2)
      (μ.prod (gaussianReal 0 1)) :=
    iB _ (by fun_prop) fun p _ => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hm _) 2
  have hx2 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ.prod (gaussianReal 0 1) = ∫ x, x ^ 2 ∂μ := by
    rw [integral_prod _ i1]; simp
  calc scalarChannelMMSE μ lam
      = ∫ p : ℝ × ℝ, (p.1 ^ 2 - 2 * (p.1 * scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2)) +
          scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2) ^ 2) ∂μ.prod (gaussianReal 0 1) :=
        integral_congr_ae (.of_forall fun p => by ring)
    _ = _ := by
        have iA : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 - 2 * (p.1 *
            scalarChannelPosteriorMean μ lam (√lam * p.1 + p.2))) (μ.prod (gaussianReal 0 1)) :=
          i1.sub (i2.const_mul 2)
        rw [integral_add iA i3, integral_sub i1 (i2.const_mul 2),
          integral_const_mul, hx2, integral_mul_scalarChannelPosteriorMean_eq_overlap hμ hlam,
          ← scalarChannelOverlap_def]
        ring


/-- **The I-MMSE theorem (7.42):** `I'(lam) = MMSE(lam) / 2`. -/
theorem hasDerivAt_scalarChannelMutualInfo (hlam : 0 < lam) :
    HasDerivAt (scalarChannelMutualInfo μ) (scalarChannelMMSE μ lam / 2) lam := by
  refine ((((hasDerivAt_id lam).mul_const (∫ x, x ^ 2 ∂μ)).div_const 2).sub
    (hasDerivAt_scalarChannelFreeEntropy hμ hlam)).congr_deriv ?_
  rw [scalarChannelMMSE_eq hμ hlam.le]
  ring

end Posterior


/-! ### The overlap derivative (Exercise 7.3) -/

section Overlap

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

theorem hasDerivAt_scalarChannelMoment_sq_div_Z_lam (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun t => scalarChannelMoment μ t y (· ^ 1) ^ 2 / scalarChannelZ μ t y)
      (2 * scalarChannelMoment μ lam y (· ^ 1) * (y * (√lam)⁻¹ / 2 *
          scalarChannelMoment μ lam y (· ^ 2) - scalarChannelMoment μ lam y (· ^ 3) / 2) *
          (scalarChannelZ μ lam y)⁻¹ -
        scalarChannelMoment μ lam y (· ^ 1) ^ 2 * (y * (√lam)⁻¹ / 2 *
          scalarChannelMoment μ lam y (· ^ 1) - scalarChannelMoment μ lam y (· ^ 2) / 2) *
          ((scalarChannelZ μ lam y)⁻¹) ^ 2) lam := by
  have hP : HasDerivAt (fun t => scalarChannelMoment μ t y (· ^ 1))
      (y / (2 * √lam) * scalarChannelMoment μ lam y (· ^ 2) -
        scalarChannelMoment μ lam y (· ^ 3) / 2) lam :=
    hasDerivAt_scalarChannelMoment_pow_lam hμ 1 hlam y
  have hZ := hasDerivAt_scalarChannelZ_lam hμ hlam y
  have hne := (scalarChannelZ_pos hμ hlam.le y).ne'
  refine ((hP.pow 2).div hZ hne).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring


/-- The overlap derivative before Stein's lemma. -/
theorem hasDerivAt_scalarChannelOverlap_aux (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ y, (2 * scalarChannelMoment μ lam y (· ^ 1) * (y * (√lam)⁻¹ / 2 *
          scalarChannelMoment μ lam y (· ^ 2) - scalarChannelMoment μ lam y (· ^ 3) / 2) *
          (scalarChannelZ μ lam y)⁻¹ -
        scalarChannelMoment μ lam y (· ^ 1) ^ 2 * (y * (√lam)⁻¹ / 2 *
          scalarChannelMoment μ lam y (· ^ 1) - scalarChannelMoment μ lam y (· ^ 2) / 2) *
          ((scalarChannelZ μ lam y)⁻¹) ^ 2) ∂gaussianReal 0 1) lam := by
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
      scalarChannelMoment μ t y (· ^ 1) ^ 2 / scalarChannelZ μ t y :=
    ((continuous_scalarChannelMoment_pow hμ 1 t).pow 2).div (continuous_scalarChannelZ hμ t)
      fun y => (scalarChannelZ_pos hμ ht y).ne'
  have c1 := continuous_scalarChannelMoment_pow hμ 1 lam
  have c2 := continuous_scalarChannelMoment_pow hμ 2 lam
  have c3 := continuous_scalarChannelMoment_pow hμ 3 lam
  have cZi : Continuous fun y => (scalarChannelZ μ lam y)⁻¹ :=
    (continuous_scalarChannelZ hμ lam).inv₀ fun y => (scalarChannelZ_pos hμ hlam.le y).ne'
  have h := hasDerivAt_integral_gaussianReal_of_le_exp_abs (m := 0) (v := 1) (t₀ := lam)
    (δ := lam / 2) (by positivity)
    (G := fun t y => scalarChannelMoment μ t y (· ^ 1) ^ 2 / scalarChannelZ μ t y)
    (G' := fun t y => 2 * scalarChannelMoment μ t y (· ^ 1) * (y * (√t)⁻¹ / 2 *
          scalarChannelMoment μ t y (· ^ 2) - scalarChannelMoment μ t y (· ^ 3) / 2) *
          (scalarChannelZ μ t y)⁻¹ -
        scalarChannelMoment μ t y (· ^ 1) ^ 2 * (y * (√t)⁻¹ / 2 *
          scalarChannelMoment μ t y (· ^ 1) - scalarChannelMoment μ t y (· ^ 2) / 2) *
          ((scalarChannelZ μ t y)⁻¹) ^ 2)
    (fun t ht => (hcont t (by linarith [(hball ht).1])).aestronglyMeasurable) ?_ ?_
    (fun y t ht => hasDerivAt_scalarChannelMoment_sq_div_Z_lam hμ
      (by linarith [(hball ht).1]) y)
    (fun y t ht => hb t (hball ht) y)
  · refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlam] with t ht
    exact scalarChannelOverlap_eq_integral hμ (le_of_lt ht)
  · exact integrable_of_le_exp_abs_gaussianReal (C := C') (c := c')
      (hcont lam hlam.le).aestronglyMeasurable fun y => by
        simpa [div_eq_mul_inv] using hb' lam ⟨by linarith, by linarith⟩ y
  · fun_prop


theorem hasDerivAt_dOverlap_steinFn (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun y => (√lam)⁻¹ / 2 * (2 * scalarChannelMoment μ lam y (· ^ 1) *
      scalarChannelMoment μ lam y (· ^ 2) * (scalarChannelZ μ lam y)⁻¹ -
      scalarChannelMoment μ lam y (· ^ 1) ^ 3 * ((scalarChannelZ μ lam y)⁻¹) ^ 2))
    ((scalarChannelMoment μ lam y (· ^ 2) ^ 2 + scalarChannelMoment μ lam y (· ^ 1) *
        scalarChannelMoment μ lam y (· ^ 3)) * (scalarChannelZ μ lam y)⁻¹ -
      5 / 2 * scalarChannelMoment μ lam y (· ^ 1) ^ 2 * scalarChannelMoment μ lam y (· ^ 2) *
        ((scalarChannelZ μ lam y)⁻¹) ^ 2 +
      scalarChannelMoment μ lam y (· ^ 1) ^ 4 * ((scalarChannelZ μ lam y)⁻¹) ^ 3) y := by
  have hP1 : HasDerivAt (fun t => scalarChannelMoment μ lam t (· ^ 1))
      (√lam * scalarChannelMoment μ lam y (· ^ 2)) y :=
    hasDerivAt_scalarChannelMoment_pow_y hμ 1 lam y
  have hP2 : HasDerivAt (fun t => scalarChannelMoment μ lam t (· ^ 2))
      (√lam * scalarChannelMoment μ lam y (· ^ 3)) y :=
    hasDerivAt_scalarChannelMoment_pow_y hμ 2 lam y
  have hZ := hasDerivAt_scalarChannelZ_y hμ lam y
  have hne := (scalarChannelZ_pos hμ hlam.le y).ne'
  refine (((((hP1.const_mul 2).mul hP2).mul (hZ.inv hne)).sub
    ((hP1.pow 3).mul ((hZ.inv hne).pow 2))).const_mul ((√lam)⁻¹ / 2)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.inv_apply]
  have hZZ : scalarChannelZ μ lam y * (scalarChannelZ μ lam y)⁻¹ = 1 := mul_inv_cancel₀ hne
  field_simp
  linear_combination (2 * scalarChannelMoment μ lam y (fun x => x) ^ 4) * hZZ

/-- **Stein step for the overlap:** `q'(lam) = ∫ Z (b / Z - (a / Z)²)² ∂N(0,1)`, i.e. the posterior
variance squared averaged over the output law. -/
theorem integral_dOverlap_eq (hlam : 0 < lam) :
    ∫ y, (2 * scalarChannelMoment μ lam y (· ^ 1) * (y * (√lam)⁻¹ / 2 *
          scalarChannelMoment μ lam y (· ^ 2) - scalarChannelMoment μ lam y (· ^ 3) / 2) *
          (scalarChannelZ μ lam y)⁻¹ -
        scalarChannelMoment μ lam y (· ^ 1) ^ 2 * (y * (√lam)⁻¹ / 2 *
          scalarChannelMoment μ lam y (· ^ 1) - scalarChannelMoment μ lam y (· ^ 2) / 2) *
          ((scalarChannelZ μ lam y)⁻¹) ^ 2) ∂gaussianReal 0 1 =
      ∫ y, scalarChannelZ μ lam y * (scalarChannelMoment μ lam y (· ^ 2) /
        scalarChannelZ μ lam y - (scalarChannelMoment μ lam y (· ^ 1) /
          scalarChannelZ μ lam y) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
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
  have cZi : Continuous fun y => (scalarChannelZ μ lam y)⁻¹ :=
    (continuous_scalarChannelZ hμ lam).inv₀ fun y => (scalarChannelZ_pos hμ hlam.le y).ne'
  have hne := fun y => (scalarChannelZ_pos hμ hlam.le y).ne'
  have hst := integral_id_mul_sub_gaussianReal_eq hd
    (K := fun y => scalarChannelMoment μ lam y (· ^ 1) * scalarChannelMoment μ lam y (· ^ 3) *
      (scalarChannelZ μ lam y)⁻¹ - 1 / 2 * scalarChannelMoment μ lam y (· ^ 1) ^ 2 *
        scalarChannelMoment μ lam y (· ^ 2) * ((scalarChannelZ μ lam y)⁻¹) ^ 2)
    (by fun_prop) (fun y => hb₁ lam hmem y) (fun y => hb₂ lam hmem y)
    (fun y => hb₃ lam hmem y)
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans
    (hst.trans (integral_congr_ae (.of_forall fun y => ?_)))
  · ring
  · have := hne y
    field_simp
    ring


/-- **The overlap derivative (Exercise 7.3):** `q'(lam) = ∫ Z (b / Z - (a / Z)²)² ∂N(0, 1)`, the
posterior variance squared averaged over the output law. -/
theorem hasDerivAt_scalarChannelOverlap (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ y, scalarChannelZ μ lam y * (scalarChannelMoment μ lam y (· ^ 2) /
        scalarChannelZ μ lam y - (scalarChannelMoment μ lam y (· ^ 1) /
          scalarChannelZ μ lam y) ^ 2) ^ 2 ∂gaussianReal 0 1) lam :=
  (hasDerivAt_scalarChannelOverlap_aux hμ hlam).congr_deriv (integral_dOverlap_eq hμ hlam)

theorem scalarChannelPosteriorVar_mem_Icc (hlam : 0 ≤ lam) (y : ℝ) :
    scalarChannelPosteriorVar μ lam y ∈ Icc 0 (R ^ 2) := by
  have : IsProbabilityMeasure (μ.tilted (scalarChannelEnergy lam y)) :=
    isProbabilityMeasure_tilted_scalarChannelEnergy hμ hlam y
  have hL2 : MemLp id 2 (μ.tilted (scalarChannelEnergy lam y)) :=
    MemLp.of_bound aestronglyMeasurable_id R
      ((ae_abs_le_tilted_scalarChannelEnergy hμ lam y).mono fun x hx => by simpa using hx)
  refine ⟨variance_nonneg _ _, (variance_le_expectation_sq aestronglyMeasurable_id).trans ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ.tilted (scalarChannelEnergy lam y))
    (f := fun x => x ^ 2) (C := R ^ 2)
    ((ae_abs_le_tilted_scalarChannelEnergy hμ lam y).mono fun x hx => by
      simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2)
  simpa using (le_abs_self _).trans h

/-- **Exercise 7.3, in the form of the book:** `q'(lam) = 𝔼 [Var(x | Y)²]`. -/
theorem hasDerivAt_scalarChannelOverlap_posteriorVar (hlam : 0 < lam) :
    HasDerivAt (scalarChannelOverlap μ)
      (∫ p : ℝ × ℝ, scalarChannelPosteriorVar μ lam (√lam * p.1 + p.2) ^ 2
        ∂μ.prod (gaussianReal 0 1)) lam := by
  refine (hasDerivAt_scalarChannelOverlap hμ hlam).congr_deriv ?_
  have hvc : Continuous fun y => scalarChannelPosteriorVar μ lam y := by
    simp_rw [scalarChannelPosteriorVar_eq hμ hlam.le]
    exact ((continuous_scalarChannelMoment_pow hμ 2 lam).div (continuous_scalarChannelZ hμ lam)
      fun y => (scalarChannelZ_pos hμ hlam.le y).ne').sub
      (((continuous_scalarChannelMoment_pow hμ 1 lam).div (continuous_scalarChannelZ hμ lam)
        fun y => (scalarChannelZ_pos hμ hlam.le y).ne').pow 2)
  have h := integral_prod_comp_add_eq_integral hμ hlam.le (φ := fun _ => 1)
    (g := fun y => scalarChannelPosteriorVar μ lam y ^ 2) continuous_const (hvc.pow 2)
    (C := R ^ 4) (c := 0) le_rfl (fun y => by
      have := scalarChannelPosteriorVar_mem_Icc hμ hlam.le y
      rw [abs_of_nonneg (sq_nonneg _), zero_mul, exp_zero, mul_one]
      calc scalarChannelPosteriorVar μ lam y ^ 2 ≤ (R ^ 2) ^ 2 := by
            exact pow_le_pow_left₀ this.1 this.2 2
        _ = R ^ 4 := by ring)
  simp only [one_mul] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 : scalarChannelMoment μ lam y (fun _ => 1) = scalarChannelZ μ lam y := by
    simp [scalarChannelMoment_def, scalarChannelZ_def]
  beta_reduce
  rw [h1, scalarChannelPosteriorVar_eq hμ hlam.le y]
  ring

theorem integral_overlap_deriv_nonneg (hlam : 0 ≤ lam) :
    0 ≤ ∫ y, scalarChannelZ μ lam y * (scalarChannelMoment μ lam y (· ^ 2) /
      scalarChannelZ μ lam y - (scalarChannelMoment μ lam y (· ^ 1) /
        scalarChannelZ μ lam y) ^ 2) ^ 2 ∂gaussianReal 0 1 :=
  integral_nonneg fun y => mul_nonneg (scalarChannelZ_pos hμ hlam y).le (sq_nonneg _)

/-- **Convexity of the free entropy (Exercise 7.3).** -/
theorem convexOn_scalarChannelFreeEntropy : ConvexOn ℝ (Ioi 0) (scalarChannelFreeEntropy μ) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := fun x => scalarChannelOverlap μ x / 2)
    (f'' := fun x => (∫ y, scalarChannelZ μ x y * (scalarChannelMoment μ x y (· ^ 2) /
      scalarChannelZ μ x y - (scalarChannelMoment μ x y (· ^ 1) /
        scalarChannelZ μ x y) ^ 2) ^ 2 ∂gaussianReal 0 1) / 2)
    (fun x hx => (hasDerivAt_scalarChannelFreeEntropy hμ hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx ⊢; exact (hasDerivAt_scalarChannelFreeEntropy hμ hx).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx ⊢
      exact ((hasDerivAt_scalarChannelOverlap hμ hx).div_const 2).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx
      exact div_nonneg (integral_overlap_deriv_nonneg hμ (le_of_lt hx)) zero_le_two)

/-- **Concavity of the mutual information (Exercise 7.3).** -/
theorem concaveOn_scalarChannelMutualInfo : ConcaveOn ℝ (Ioi 0) (scalarChannelMutualInfo μ) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0)
    (f' := fun x => scalarChannelMMSE μ x / 2)
    (f'' := fun x => -(∫ y, scalarChannelZ μ x y * (scalarChannelMoment μ x y (· ^ 2) /
      scalarChannelZ μ x y - (scalarChannelMoment μ x y (· ^ 1) /
        scalarChannelZ μ x y) ^ 2) ^ 2 ∂gaussianReal 0 1) / 2)
    (fun x hx => (hasDerivAt_scalarChannelMutualInfo hμ hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx ⊢; exact (hasDerivAt_scalarChannelMutualInfo hμ hx).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx ⊢
      have h := ((hasDerivAt_scalarChannelOverlap hμ hx).const_sub (∫ x, x ^ 2 ∂μ)).div_const 2
      refine (h.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Ioi_mem_nhds (mem_Ioi.1 hx)] with t ht
      rw [scalarChannelMMSE_eq hμ (le_of_lt ht)])
    (fun x hx => by
      rw [interior_Ioi] at hx
      have := integral_overlap_deriv_nonneg hμ (le_of_lt hx)
      linarith)

end Overlap

end ProbabilityTheory
