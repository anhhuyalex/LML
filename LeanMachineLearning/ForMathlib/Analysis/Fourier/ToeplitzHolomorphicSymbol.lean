/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ToeplitzWienerHopf
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Convergence of Toeplitz determinants with a holomorphically factorized symbol

Let `F` and `G` be holomorphic and nonvanishing on a disc of radius greater than `1`, with
`F 0 = G 0 = 1`. The Toeplitz determinants of the symbol `θ ↦ F(e^{iθ}) G(e^{-iθ})` converge.
This is the existence part of the strong Szegő limit theorem. The limit is not identified here.

## Main results

* `Complex.det_toeplitz_fourierCoeffOn_eq_taylorSeries`: the Fourier matrix through Taylor series.
* `Complex.exists_tendsto_det_toeplitz_fourierCoeffOn`: the determinants converge.

## References

* A. Böttcher, B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006),
  Chapter 10.
* G. Szegő, *On certain Hermitian forms associated with the Fourier series of a positive
  function*, Comm. Sém. Math. Univ. Lund (1952), 228–238.
-/

public section

open Complex Filter Finset Matrix Metric PowerSeries
open scoped Topology NNReal Real

namespace Complex

variable {F G : ℂ → ℂ} {R : ℝ}

/-- A function holomorphic on a disc of radius greater than `1` has its Cauchy power series on a
disc of radius greater than `1`. -/
private lemma exists_hasFPowerSeriesOnBall_of_one_lt (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) :
    ∃ r : ℝ≥0, (1 : ℝ) < r ∧ HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 r) 0 r := by
  obtain ⟨r, hr1, hrR⟩ := exists_between hR
  lift r to ℝ≥0 using zero_le_one.trans hr1.le
  exact ⟨r, hr1, (hF.mono (closedBall_subset_ball hrR)).hasFPowerSeriesOnBall
    (by exact_mod_cast zero_lt_one.trans hr1)⟩

/-- The Taylor coefficients of a function holomorphic on a disc of radius greater than `1` decay
geometrically. -/
private lemma exists_norm_coeff_taylorSeries_le (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, ‖coeff n (TauCeti.taylorSeries F 0)‖ ≤ C * ρ ^ n := by
  obtain ⟨r, hr1, hrR⟩ := exists_between hR
  have hr0 : 0 < r := zero_lt_one.trans hr1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hF.continuousOn.mono (closedBall_subset_ball hrR))
  refine ⟨M, r⁻¹, (norm_nonneg _).trans (hM 0 (mem_closedBall_self hr0.le)), by positivity,
    inv_lt_one_of_one_lt₀ hr1, fun n ↦ ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]
  exact (hF.mono (ball_subset_ball hrR.le)).norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le
    hr0 (fun z hz ↦ hM z (ball_subset_closedBall hz)) n

/-- The Taylor series at `0` sums to the function on the closed unit disc. -/
private lemma hasSum_coeff_taylorSeries (hR : 1 < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n ↦ coeff n (TauCeti.taylorSeries F 0) * z ^ n) (F z) := by
  obtain ⟨r, hr1, hp⟩ := exists_hasFPowerSeriesOnBall_of_one_lt hR hF
  have h := hp.hasSum (y := z) (by
    rw [Metric.eball_coe, mem_ball_zero_iff]
    exact hz.trans_lt hr1)
  rw [zero_add] at h
  refine h.congr_fun fun n ↦ ?_
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, mul_comm]

/-- The Taylor series of `F` and of `1 / F` are inverse power series. -/
private lemma taylorSeries_mul_taylorSeries_inv (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (h0 : ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0) :
    TauCeti.taylorSeries F 0 * TauCeti.taylorSeries F⁻¹ 0 = 1 := by
  have hn : ball (0 : ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ hR
  have hFa := hF.analyticAt hn
  rw [← TauCeti.taylorSeries_mul hFa (hFa.inv (h0 0 (mem_ball_self hR)))]
  have h1 : F * F⁻¹ =ᶠ[𝓝 0] fun _ ↦ 1 :=
    eventually_of_mem hn fun z hz ↦ mul_inv_cancel₀ (h0 z hz)
  rw [TauCeti.taylorSeries_congr h1, TauCeti.taylorSeries_const, map_one]

/-- A Fourier coefficient on `[0, 2π]` as an integral against a power of `e^{iθ}`. -/
private lemma fourierCoeffOn_two_pi_eq (h : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos h k =
      (2 * π : ℂ)⁻¹ * ∫ θ in 0..2 * π, circleMap 0 1 θ ^ (-k) * h θ := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, real_smul]
  push_cast
  rw [one_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [AddCircle.fourier_coe_apply, smul_eq_mul, circleMap_zero, ofReal_one, one_mul]
  rw [← exp_intCast_mul]
  congr 2
  push_cast
  field_simp

/-- The Fourier coefficients of `θ ↦ F(e^{iθ}) e^{-iqθ}`. -/
private lemma integral_circleMap_zpow_mul (hR : 1 < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    (m : ℤ) :
    ∫ θ in 0..2 * π, circleMap 0 1 θ ^ (-m) * F (circleMap 0 1 θ) =
      2 * π * if 0 ≤ m then coeff m.toNat (TauCeti.taylorSeries F 0) else 0 := by
  have hd : DiffContOnCl ℂ F (ball 0 1) :=
    ⟨hF.mono (ball_subset_ball hR.le),
      (hF.continuousOn.mono (closedBall_subset_ball hR)).mono closure_ball_subset_closedBall⟩
  split_ifs with hm
  · lift m to ℕ using hm
    have h := hd.fourierCoeffOn_circleMap_eq_of_hasSum
      (a := fun n ↦ coeff n (TauCeti.taylorSeries F 0)) (fun z hz ↦ by
        simp only [smul_eq_mul, mul_comm (z ^ _)]
        exact hasSum_coeff_taylorSeries hR hF (mem_ball_zero_iff.1 hz).le) m
    rw [fourierCoeffOn_two_pi_eq] at h
    have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [Int.toNat_natCast, ← h, mul_inv_cancel_left₀ hπ]
  · rw [mul_zero]
    exact hd.intervalIntegral_circleMap_zpow_smul_eq_zero zero_le_one (by omega)

/-- The Fourier coefficient of order `k` of `θ ↦ F(e^{iθ}) G(e^{-iθ})` is
`∑_q ψ_q φ_{k+q}`. -/
private lemma fourierCoeffOn_mul_neg (hR : 1 < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    (hG : DifferentiableOn ℂ G (ball 0 R)) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ F (circleMap 0 1 θ) * G (circleMap 0 1
      (-θ))) k =
      ∑' q : ℕ, coeff q (TauCeti.taylorSeries G 0) *
        if 0 ≤ k + q then coeff (k + q).toNat (TauCeti.taylorSeries F 0) else 0 := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hψ⟩ := exists_norm_coeff_taylorSeries_le hR hG
  have hcirc (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hcont : Continuous fun θ : ℝ ↦ F (circleMap 0 1 θ) :=
    (hF.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous (continuous_circleMap 0 1)
      fun θ ↦ by simp
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (hF.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR)))
  set f : ℕ → ℝ → ℂ := fun q θ ↦ coeff q (TauCeti.taylorSeries G 0) *
    (circleMap 0 1 θ ^ (-(k + q)) * F (circleMap 0 1 θ)) with hf
  have hsum (θ : ℝ) : HasSum (fun q ↦ f q θ)
      (circleMap 0 1 θ ^ (-k) * (F (circleMap 0 1 θ) * G (circleMap 0 1 (-θ)))) := by
    have h := (hasSum_coeff_taylorSeries hR hG (hcirc (-θ)).le).mul_left
      (circleMap 0 1 θ ^ (-k) * F (circleMap 0 1 θ))
    rw [mul_assoc] at h
    refine h.congr_fun fun q ↦ ?_
    have h1 : circleMap 0 1 (-θ) = (circleMap 0 1 θ)⁻¹ := by
      simp [circleMap_zero, ← exp_neg]
    rw [hf]
    dsimp only
    rw [h1, neg_add, zpow_add₀ (circleMap_ne_center one_ne_zero), _root_.zpow_neg _ (q : ℤ),
      zpow_natCast, inv_pow]
    ring
  have hint : ∫ θ in 0..2 * π, circleMap 0 1 θ ^ (-k) *
        (F (circleMap 0 1 θ) * G (circleMap 0 1 (-θ))) =
      ∑' q : ℕ, ∫ θ in 0..2 * π, f q θ := by
    refine (intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ C * ρ ^ q * M) (fun q ↦ ?_) (fun q ↦ .of_forall fun θ _ ↦ ?_)
      (.of_forall fun _ _ ↦ ?_) intervalIntegrable_const
      (.of_forall fun θ _ ↦ hsum θ)).tsum_eq.symm
    · exact (continuous_const.mul (((continuous_circleMap 0 1).zpow₀ _ fun θ ↦
        .inl (circleMap_ne_center one_ne_zero)).mul hcont)).aestronglyMeasurable
    · simp only [hf, norm_mul, norm_zpow, hcirc, _root_.one_zpow, one_mul]
      exact mul_le_mul (hψ q) (hM _ (by simp)) (norm_nonneg _) (by positivity)
    · exact ((summable_geometric_of_lt_one hρ hρ1).mul_left C).mul_right M
  rw [fourierCoeffOn_two_pi_eq, hint, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [hf]
  dsimp only
  rw [intervalIntegral.integral_const_mul, integral_circleMap_zpow_mul hR hF]
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_left_comm (coeff q _), inv_mul_cancel_left₀ hπ]

/-- The Toeplitz matrix of the Fourier coefficients of `θ ↦ F(e^{iθ}) G(e^{-iθ})` has the
determinant of the matrix built from the Taylor series of `F` and `G`. -/
theorem det_toeplitz_fourierCoeffOn_eq_taylorSeries (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (hG : DifferentiableOn ℂ G (ball 0 R)) (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) ↦ AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ F (circleMap 0 1 θ) * G (circleMap 0 1 (-θ))) ((i : ℤ) - j)).det =
    (Matrix.of fun i j : Fin (n + 1) ↦
      ∑' m : ℕ, coeff m (X ^ (i : ℕ) * TauCeti.taylorSeries G 0) *
        coeff m (X ^ (j : ℕ) * TauCeti.taylorSeries F 0)).det := by
  refine (congrArg det ?_).symm
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, fourierCoeffOn_mul_neg hR hF hG]
  have hsupp : Function.support (fun m ↦ coeff m (X ^ (i : ℕ) * TauCeti.taylorSeries G 0) *
      coeff m (X ^ (j : ℕ) * TauCeti.taylorSeries F 0)) ⊆ Set.range fun q : ℕ ↦ q + (i : ℕ) := by
    intro m hm
    rw [Function.mem_support, coeff_X_pow_mul'] at hm
    by_cases h : (i : ℕ) ≤ m
    · exact ⟨m - i, Nat.sub_add_cancel h⟩
    · exact absurd (by rw [ite_eq_right h, zero_mul]) hm
  refine ((add_left_injective (i : ℕ)).tsum_eq hsupp).symm.trans (tsum_congr fun q ↦ ?_)
  rw [coeff_X_pow_mul, coeff_X_pow_mul']
  congr 1
  by_cases h : (j : ℕ) ≤ q + i
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    congr 2
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **Toeplitz determinants of a holomorphically factorized symbol converge**: if `F` and `G` are
holomorphic and nonvanishing on a disc of radius `R > 1` and equal to `1` at `0`, then the
determinants of the Toeplitz matrices of `θ ↦ F(e^{iθ}) G(e^{-iθ})` converge. -/
theorem exists_tendsto_det_toeplitz_fourierCoeffOn (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (hG : DifferentiableOn ℂ G (ball 0 R))
    (hF0 : ∀ z ∈ ball (0 : ℂ) R, F z ≠ 0) (hG0 : ∀ z ∈ ball (0 : ℂ) R, G z ≠ 0)
    (hF1 : F 0 = 1) (hG1 : G 0 = 1) :
    ∃ l, Tendsto (fun n : ℕ ↦ (Matrix.of fun i j : Fin (n + 1) ↦
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ F (circleMap 0 1 θ) * G (circleMap 0 1 (-θ))) ((i : ℤ) - j)).det) atTop (𝓝 l) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hinv {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 R))
      (h0 : ∀ z ∈ ball (0 : ℂ) R, H z ≠ 0) : DifferentiableOn ℂ H⁻¹ (ball 0 R) :=
    hH.inv h0
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, hρ₁', h₁⟩ := exists_norm_coeff_taylorSeries_le hR hF
  obtain ⟨C₂, ρ₂, hC₂, hρ₂, hρ₂', h₂⟩ := exists_norm_coeff_taylorSeries_le hR (hinv hF hF0)
  obtain ⟨C₃, ρ₃, hC₃, hρ₃, hρ₃', h₃⟩ := exists_norm_coeff_taylorSeries_le hR hG
  obtain ⟨C₄, ρ₄, hC₄, hρ₄, hρ₄', h₄⟩ := exists_norm_coeff_taylorSeries_le hR (hinv hG hG0)
  set C := max (max C₁ C₂) (max C₃ C₄) with hC
  set ρ := max (max ρ₁ ρ₂) (max ρ₃ ρ₄) with hρ
  have hρ0 : 0 ≤ ρ := hρ₁.trans (le_max_of_le_left (le_max_left _ _))
  have hmono {c : ℕ → ℂ} {C' ρ' : ℝ} (h : ∀ n, ‖c n‖ ≤ C' * ρ' ^ n) (hC' : C' ≤ C)
      (hC0 : 0 ≤ C') (hρ' : ρ' ≤ ρ) (hρ'0 : 0 ≤ ρ') (n : ℕ) : ‖c n‖ ≤ C * ρ ^ n :=
    (h n).trans (mul_le_mul hC' (pow_le_pow_left₀ hρ'0 hρ' n) (by positivity) (hC0.trans hC'))
  have hc0 {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 R)) (h1 : H 0 = 1) :
      coeff 0 (TauCeti.taylorSeries H 0) = 1 := by
    rw [TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, h1]
  obtain ⟨l, hl⟩ := exists_tendsto_det_toeplitz_factorized (C := C) (ρ := ρ)
    (taylorSeries_mul_taylorSeries_inv hR0 hF hF0) (taylorSeries_mul_taylorSeries_inv hR0 hG hG0)
    (hc0 hF hF1) (hc0 hG hG1)
    (hmono h₁ (le_max_of_le_left (le_max_left _ _)) hC₁ (le_max_of_le_left (le_max_left _ _)) hρ₁)
    (hmono h₂ (le_max_of_le_left (le_max_right _ _)) hC₂ (le_max_of_le_left (le_max_right _ _)) hρ₂)
    (hmono h₃ (le_max_of_le_right (le_max_left _ _)) hC₃ (le_max_of_le_right (le_max_left _ _)) hρ₃)
    (hmono h₄ (le_max_of_le_right (le_max_right _ _)) hC₄ (le_max_of_le_right (le_max_right _ _))
      hρ₄) hρ0 (max_lt (max_lt hρ₁' hρ₂') (max_lt hρ₃' hρ₄'))
  exact ⟨l, hl.congr fun n ↦ (det_toeplitz_fourierCoeffOn_eq_taylorSeries hR hF hG n).symm⟩

end Complex
