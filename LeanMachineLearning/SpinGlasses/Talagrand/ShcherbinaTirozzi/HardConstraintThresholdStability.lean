/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.HalfspaceVolumeLogConcave
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RandomHalfspaces
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.VolumeInBalls
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBallVolume
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
import Mathlib.Analysis.Real.Pi.Bounds

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Stability of the volume of the solutions of hard constraints in the thresholds

Let `g k` be independent standard Gaussian vectors in `ℝ^N`, `k ≤ M`, with `M ≤ a N` and `a < 1`.
The volume of the solutions `σ` of `⟪g k, σ⟫ / √N ≥ τ k` in the ball `‖σ‖² ≤ ρ N` changes little on
the exponential scale, if the thresholds change little in mean square. Only the positive parts of
the changes matter, and single thresholds may be large. The reason is that the volume is
log-concave in the thresholds and the squared radius together, and that it is not too small for a
large radius.

## Main results

* `SpinGlasses.exists_measureReal_volume_ball_lt_exp_le`: at one large radius the volume is at least
  `exp (-C N)`, outside an exponentially small event. The radius and `C` depend only on `a` and on a
  bound for the mean squared positive part of the thresholds.
* `SpinGlasses.exists_measureReal_not_volume_ball_rpow_mul_exp_le`: the comparison of the volumes
  for two families of thresholds.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SpinGlasses

open scoped ConstraintOverlaps

local notation "γ" => gaussianReal 0 1

/-- The Gaussian constraint matrix. -/
local notation "gaussianMatrix[" M ", " N "]" =>
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- The solutions of the constraints with thresholds `τ` in the ball of squared radius `ρ N`. -/
local macro "sol[" N:term ", " g:term ", " τ:term ", " ρ:term "]" : term =>
  `({σ : EuclideanSpace ℝ (Fin $N) |
    (∀ k, $τ k ≤ (√($N : ℝ))⁻¹ * ∑ i, $g k i * σ i) ∧ ‖σ‖ ^ 2 ≤ $ρ * ($N : ℝ)})

/-- The square of the positive part of a sum. -/
private theorem max_add_sq_le (x y : ℝ) :
    max (x + y) 0 ^ 2 ≤ 2 * max x 0 ^ 2 + 2 * max y 0 ^ 2 := by
  have h1 : max (x + y) 0 ≤ max x 0 + max y 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _)) (by positivity)
  have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  linarith only [h2, sq_nonneg (max x 0 - max y 0)]

/-- The mean squared positive part of thresholds that are increased by one. -/
private theorem sum_max_add_one_sq_le {N M : ℕ} {τ : Fin M → ℝ} {a T : ℝ} (hM : (M : ℝ) ≤ a * N)
    (hτ : ∑ k, max (τ k) 0 ^ 2 ≤ T * N) :
    ∑ k, max (τ k + 1) 0 ^ 2 ≤ (2 * T + 2 * a) * N := by
  refine (Finset.sum_le_sum fun k _ => max_add_sq_le (τ k) 1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [max_eq_left zero_le_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith only [hM, hτ]

/-- For the threshold `-1` and a load at most `a < 1` the functional is bounded below at every
radius, by a constant that depends on `a` and on the radius only. -/
private theorem le_thresholdLawHardFunctional_neg_one {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    {N M : ℕ} (hN : 0 < N) (hM : (M : ℝ) ≤ a * N) {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    Real.log ((1 - a) * ρ) / 2 - (1 + Real.log (2 * Real.pi) / 2) ≤
      thresholdLawHardFunctional ((N : ℝ≥0∞)⁻¹ • ∑ _k : Fin M, Measure.dirac (-1)) 0 0 q ρ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hρ : 0 < ρ := hq.trans_lt hqρ
  have hfin : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN.ne')
  set ν : Measure ℝ := (N : ℝ≥0∞)⁻¹ • ∑ _k : Fin M, Measure.dirac (-1) with hν'
  have : IsFiniteMeasure ν := Measure.smul_finite _ hfin
  have hint (f : ℝ → ℝ) : ∫ t, f t ∂ν = (N : ℝ)⁻¹ * (M * f (-1)) := by
    rw [hν', integral_inv_smul_sum_dirac N (fun _ : Fin M => (-1 : ℝ)) f]
    simp
  have hν : Integrable (fun t => max t 0 ^ 2) ν :=
    Integrable.smul_measure (integrable_finsetSum_measure.2 fun _ _ => integrable_dirac (by simp))
      hfin
  have hMN : (N : ℝ)⁻¹ * M ≤ a := (inv_mul_le_iff₀ hN').2 (by rwa [mul_comm] at hM)
  have hmass : ν.real univ ≤ a := by
    have := hint fun _ => 1
    rw [integral_const, smul_eq_mul, mul_one, mul_one] at this
    rwa [this]
  have he : ∫ t, ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ ∂ν ≤ a * (ρ / 2) := by
    rw [hint, ← mul_assoc]
    have h1 : ∫ z, max (-1 + √ρ * z) 0 ^ 2 ∂γ ≤ ρ / 2 := by
      have h2 : ∫ z, max (0 + √ρ * z) 0 ^ 2 ∂γ = ρ / 2 := by
        have (z : ℝ) : max (0 + √ρ * z) 0 ^ 2 = ρ * max z 0 ^ 2 := by
          rw [zero_add, ← mul_zero √ρ, ← mul_max_of_nonneg _ _ (Real.sqrt_nonneg ρ), mul_zero,
            mul_pow, Real.sq_sqrt hρ.le]
        simp only [this, integral_const_mul, integral_max_sq_gaussianReal]
        ring
      rw [← h2]
      refine integral_mono (integrable_max_add_mul_sq_gaussianReal _ _)
        (integrable_max_add_mul_sq_gaussianReal _ _) fun z => ?_
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max_right 0 (add_le_add_left (by norm_num) _)) 2
    exact mul_le_mul hMN h1 (integral_nonneg fun _ => sq_nonneg _) ha0
  refine le_trans ?_ (le_thresholdLawHardFunctional hν one_pos hq hqρ)
  have h3 := half_add_log_le_div_add_log (A := (1 - a) * ρ / 2)
    (by have := mul_pos (sub_pos.2 ha) hρ; positivity) (sub_pos.2 hqρ)
  have h4 : (1 - a) * ρ / 2 / (ρ - q) ≤
      (ρ - (1 + 1) * ∫ t, ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ ∂ν) / (2 * (ρ - q)) := by
    rw [div_div]
    exact div_le_div_of_nonneg_right (by linarith only [he])
      (mul_pos two_pos (sub_pos.2 hqρ)).le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
  have h5 := mul_le_of_le_one_left (by positivity : 0 ≤ (1 + (1 : ℝ)⁻¹) / 2 +
    Real.log (2 * Real.pi) / 2) (hmass.trans ha.le)
  rw [mul_div_cancel₀ _ two_ne_zero] at h3
  linarith only [h3, h4, h5]

/-- A translation maps solutions for the thresholds `-1` to solutions for the thresholds `τ`. -/
private theorem volume_ball_neg_one_le {N M : ℕ} {g : Fin M → Fin N → ℝ} {τ : Fin M → ℝ} {R : ℝ}
    (hR : 0 ≤ R) {y : ℝ^N} (hy : ‖y‖ ^ 2 ≤ R ^ 2 * N)
    (h : ∀ k, τ k + 1 ≤ (√N)⁻¹ * ∑ i, g k i * y i) :
    volume.real sol[N, g, (fun _ => (-1 : ℝ)), 1] ≤ volume.real sol[N, g, τ, (R + 1) ^ 2] := by
  rw [measureReal_def, measureReal_def, ← measure_preimage_add volume y
    {σ : ℝ^N | (∀ k, τ k ≤ (√(N : ℝ))⁻¹ * ∑ i, g k i * σ i) ∧ ‖σ‖ ^ 2 ≤ (R + 1) ^ 2 * (N : ℝ)}]
  refine ENNReal.toReal_mono ?_ (measure_mono fun σ hσ => ⟨fun k => ?_, ?_⟩)
  · rw [measure_preimage_add]
    exact volume_inter_sq_norm_le_ne_top
      {σ : ℝ^N | ∀ k, τ k ≤ (√(N : ℝ))⁻¹ * ∑ i, g k i * σ i} _
  · have h1 := h k
    have h2 := hσ.1 k
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    linarith only [h1, h2]
  · have hsq : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    have h1 : ‖y‖ ≤ R * √N := by
      rw [← abs_of_nonneg (norm_nonneg y)]
      exact abs_le_of_sq_le_sq (by rwa [mul_pow, hsq]) (by positivity)
    have h2 : ‖σ‖ ≤ √N := by
      rw [← abs_of_nonneg (norm_nonneg σ)]
      refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [hsq]
      simpa only [one_mul] using hσ.2
    calc ‖y + σ‖ ^ 2 ≤ ((R + 1) * √N) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le y σ).trans ?_) 2
          linarith only [h1, h2]
      _ = (R + 1) ^ 2 * N := by rw [mul_pow, hsq]

/-- The lower bound for the volume at one large radius, for one matrix in the two good events. -/
private theorem exp_le_volume_ball_of_solution {N M : ℕ} {g : Fin M → Fin N → ℝ} {τ : Fin M → ℝ}
    {a R B : ℝ} (hN : 0 < N) (ha0 : 0 ≤ a) (ha : a < 1) (hM : (M : ℝ) ≤ a * N) (hR : 0 ≤ R)
    (hB₁ : -B ≤ Real.log ((1 - a) * (1 - 1 / 2)) / 2 - (1 + Real.log (2 * Real.pi) / 2))
    (hB₂ : -B ≤ Real.log ((1 - a) * 1) / 2 - (1 + Real.log (2 * Real.pi) / 2))
    (g1 : ∃ y : Fin N → ℝ, ∑ i, y i ^ 2 ≤ R ^ 2 * N ∧
      ∀ k, τ k + 1 ≤ (√(N : ℝ))⁻¹ * ∑ i, g k i * y i)
    (g2 : (∀ q : ℝ, 0 ≤ q → q < 1 - 1 / 2 → -B ≤ thresholdLawHardFunctional
        ((N : ℝ≥0∞)⁻¹ • ∑ _k : Fin M, Measure.dirac (-1)) 0 0 q (1 - 1 / 2)) →
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ Real.exp (N * (thresholdLawHardFunctional
        ((N : ℝ≥0∞)⁻¹ • ∑ _k : Fin M, Measure.dirac (-1)) 0 0 q 1 +
          Real.log (2 * Real.pi * Real.exp 1) / 2 - 1)) ≤
        volume.real sol[N, g, (fun _ => (-1 : ℝ)), 1]) :
    Real.exp (-((B + 1) * N)) ≤ volume.real sol[N, g, τ, (R + 1) ^ 2] := by
  obtain ⟨y, hy, hyk⟩ := g1
  obtain ⟨q, hq, hq1, hv⟩ := g2 fun q hq hq' =>
    hB₁.trans (le_thresholdLawHardFunctional_neg_one ha0 ha hN hM hq hq')
  have h1 := hB₂.trans (le_thresholdLawHardFunctional_neg_one ha0 ha hN hM hq hq1)
  have h2 : 0 ≤ Real.log (2 * Real.pi * Real.exp 1) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three])
      (Real.one_le_exp zero_le_one))
  refine (Real.exp_le_exp.2 ?_).trans (hv.trans (volume_ball_neg_one_le hR
    (y := WithLp.toLp 2 y) (by simpa [EuclideanSpace.norm_sq_eq] using hy) hyk))
  have h3 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] : -(B + 1) ≤
    thresholdLawHardFunctional ((N : ℝ≥0∞)⁻¹ • ∑ _k : Fin M, Measure.dirac (-1)) 0 0 q 1 +
      Real.log (2 * Real.pi * Real.exp 1) / 2 - 1) (Nat.cast_nonneg (α := ℝ) N)
  linarith only [h3]

/-- **At one large radius the volume of the solutions is not too small.** Let `a < 1` and `T ≥ 0`.
There are a squared radius `R` and constants `C`, `K` such that the following holds for all `N`, all
`M ≤ a N` and all thresholds with `∑ k, (τ k)₊² ≤ T N`. The volume of the solutions with
`‖σ‖² ≤ R N` is at least `exp (-C N)`, outside an event of probability at most `K exp (-N / K)`. -/
theorem exists_measureReal_volume_ball_lt_exp_le {a T : ℝ} (ha : a < 1) (hT : 0 ≤ T) :
    ∃ R C K : ℝ, 0 < R ∧ 0 ≤ C ∧ 0 < K ∧ ∀ (N M : ℕ) (τ : Fin M → ℝ), (M : ℝ) ≤ a * N →
      ∑ k, max (τ k) 0 ^ 2 ≤ T * N →
      gaussianMatrix[M, N].real {g | volume.real sol[N, g, τ, R] < Real.exp (-(C * N))} ≤
        K * Real.exp (-N / K) := by
  set a' := max a 0
  have ha0 : 0 ≤ a' := le_max_right _ _
  have ha1 : a' < 1 := max_lt ha one_pos
  obtain ⟨R₀, hR₀, m, hm, hrad⟩ := exists_radius_forall_sum_integral_le ha0
    (ha1.trans one_lt_two) (by positivity : 0 ≤ 2 * T + 2 * a')
  obtain ⟨δ, hδ, c, hc, c', hc', H⟩ :=
    exists_forall_measureReal_pi_not_forall_exists_le_exp (α := a') (one_pos.trans_le hR₀) hm
  set B : ℝ := |Real.log ((1 - a') * (1 - 1 / 2)) / 2 - (1 + Real.log (2 * Real.pi) / 2)| +
    |Real.log ((1 - a') * 1) / 2 - (1 + Real.log (2 * Real.pi) / 2)|
  have hB₁ := (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _) : _ ≤ B)).trans (neg_abs_le _)
  have hB₂ := (neg_le_neg (le_add_of_nonneg_left (abs_nonneg _) : _ ≤ B)).trans (neg_abs_le _)
  obtain ⟨K₁, hK₁, hD⟩ := exists_measureReal_volume_ball_not_le (ρ₀ := 1) (ρ₁ := 1) (L := 1) B
    (half_pos one_pos) one_half_lt_one ha1 one_pos
  obtain ⟨K₂, hK₂, hsum⟩ := Real.exists_mul_exp_neg_div_ge_add (C₁ := 4) (by norm_num) hK₁.le hc'
    (inv_pos.2 hK₁)
  refine ⟨(R₀ + 1) ^ 2, B + 1, max K₂ (Real.exp 1), by positivity, by positivity, by positivity,
    fun N M τ hM hτ => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div (le_max_right _ _)
      (by simpa using (Real.exp_pos 1).le.trans (le_max_right K₂ _)))
  have hMa : (M : ℝ) ≤ a' * N := hM.trans (by gcongr; exact le_max_left _ _)
  have h1 := H (Fin M) (Fin N) (fun k => τ k + 1) (by simpa using hMa)
    (hrad (Fin M) _ N (by simpa using hMa) (sum_max_add_one_sq_le hMa hτ) |>.trans_eq (by simp))
  have h2 := hD N M (fun _ => -1) _ hMa (by simp) rfl
  refine (measureReal_mono (s₂ := _ ∪ _) (fun g hg => ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · by_contra hgood
    rw [mem_union, not_or] at hgood
    obtain ⟨y, hy, hyk⟩ := not_not.1 hgood.1 0 (by
      rw [Finset.sum_eq_zero fun k _ => by rw [Pi.zero_apply, zero_pow two_ne_zero]]
      positivity)
    refine (mem_ofPred.1 hg).not_ge (exp_le_volume_ball_of_solution hN ha0 ha1 hMa
      (zero_le_one.trans hR₀) hB₁ hB₂ ⟨y, by simpa using hy, fun k => ?_⟩
      fun h => (not_not.1 hgood.2 1 ⟨le_rfl, le_rfl⟩ h).1)
    have h3 := hyk k
    rw [Fintype.card_fin, Pi.zero_apply] at h3
    simp only [dotProduct] at h3
    linarith only [h3, hδ]
  · refine le_trans (le_of_eq ?_) ((hsum N (Nat.cast_nonneg N)).trans ?_)
    · simp only [Fintype.card_fin, neg_mul, mul_comm c', div_eq_mul_inv]
    · simpa only [neg_div] using Real.mul_exp_neg_div_le_mul_exp_neg_div hK₂
        (le_max_left K₂ (Real.exp 1)) (Nat.cast_nonneg N)

/-- The comparison of the volumes for one matrix. -/
private theorem volume_ball_rpow_mul_exp_le {N M : ℕ} (g : Fin M → Fin N → ℝ) (τ τ' : Fin M → ℝ)
    {s R C : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (h : Real.exp (-(C * N)) ≤
      volume.real sol[N, g, (fun k => τ' k + (τ k - τ' k) / s), R]) (ρ : ℝ) :
    volume.real sol[N, g, τ', ρ] ^ (1 - s) * Real.exp (-(s * C * N)) ≤
      volume.real sol[N, g, τ, ((1 - s) * ρ + s * R)] := by
  have hA (k : Fin M) : IsLinearMap ℝ fun σ : ℝ^N => (√(N : ℝ))⁻¹ * ∑ i, g k i * σ i :=
    ⟨fun x y => by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib],
      fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring⟩
  have h1 := volume_halfspaces_ball_rpow_mul_rpow_le (fun k => (hA k).mk' _) τ τ' hs hs1
    (R * N) (ρ * N)
  simp only [IsLinearMap.mk'_apply] at h1
  rw [show (1 - s) * (ρ * N) + s * (R * N) = ((1 - s) * ρ + s * R) * N by ring] at h1
  have h2 := ENNReal.toReal_mono (volume_inter_sq_norm_le_ne_top
    {σ : ℝ^N | ∀ k, τ k ≤ (√(N : ℝ))⁻¹ * ∑ i, g k i * σ i} _) h1
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg measureReal_nonneg _)) h2
  rw [show -(s * C * N) = -(C * N) * s by ring, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos _).le h hs.le

/-- **Stability of the volume in the thresholds.** Let `a < 1` and `T ≥ 0`. There are a squared
radius `R` and constants `C`, `K` such that the following holds for all `s ∈ (0, 1]`, all `N`, all
`M ≤ a N` and all thresholds `τ`, `τ'` with `∑ k, (τ' k)₊² ≤ T N` and
`∑ k, (τ k - τ' k)₊² ≤ s² N`. Outside an event of probability at most `K exp (-N / K)`, for all `ρ`
at the same time, the volume for `τ` at the squared radius `((1 - s) ρ + s R) N` is at least the
volume for `τ'` at `ρ N`, to the power `1 - s`, times `exp (-s C N)`. -/
theorem exists_measureReal_not_volume_ball_rpow_mul_exp_le {a T : ℝ} (ha : a < 1) (hT : 0 ≤ T) :
    ∃ R C K : ℝ, 0 < R ∧ 0 ≤ C ∧ 0 < K ∧ ∀ (s : ℝ) (N M : ℕ) (τ τ' : Fin M → ℝ), 0 < s → s ≤ 1 →
      (M : ℝ) ≤ a * N → ∑ k, max (τ' k) 0 ^ 2 ≤ T * N →
      ∑ k, max (τ k - τ' k) 0 ^ 2 ≤ s ^ 2 * N →
      gaussianMatrix[M, N].real {g | ¬∀ ρ : ℝ,
        volume.real sol[N, g, τ', ρ] ^ (1 - s) * Real.exp (-(s * C * N)) ≤
          volume.real sol[N, g, τ, ((1 - s) * ρ + s * R)]} ≤ K * Real.exp (-N / K) := by
  obtain ⟨R, C, K, hR, hC, hK, H⟩ := exists_measureReal_volume_ball_lt_exp_le ha
    (by positivity : 0 ≤ 2 * T + 2)
  refine ⟨R, C, K, hR, hC, hK, fun s N M τ τ' hs hs1 hM hτ' hττ => ?_⟩
  have h1 : ∑ k, max (τ' k + (τ k - τ' k) / s) 0 ^ 2 ≤ (2 * T + 2) * N := by
    have hle (k : Fin M) : max (τ' k + (τ k - τ' k) / s) 0 ^ 2 ≤
        2 * max (τ' k) 0 ^ 2 + 2 * (max (τ k - τ' k) 0 ^ 2 / s ^ 2) := by
      have e : max (τ k - τ' k) 0 ^ 2 / s ^ 2 = max ((τ k - τ' k) / s) 0 ^ 2 := by
        rw [← div_pow, ← max_div_div_right hs.le, zero_div]
      rw [e]
      exact max_add_sq_le _ _
    refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
    have h2 : (∑ k, max (τ k - τ' k) 0 ^ 2) / s ^ 2 ≤ N :=
      (div_le_iff₀ (by positivity)).2 (hττ.trans_eq (mul_comm _ _))
    linarith only [h2, hτ']
  refine (measureReal_mono fun g hg => ?_).trans (H N M _ hM h1)
  by_contra h2
  exact hg (volume_ball_rpow_mul_exp_le g τ τ' hs hs1 (not_lt.1 h2))

end SpinGlasses
