/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnitBallVolumeRate
import LeanMachineLearning.ForMathlib.Probability.UniformSphereArea
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintSphereLimit

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintDataModels
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintRandomOverlaps
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The area of the interpolators on the sphere of radius `√d`

The exponential rate of the solutions of hard constraints on the sphere is proved for the uniform
probability measure on the unit sphere. The paper of Chen and El Alaoui uses the sphere of radius
`√d` in dimension `d` and its `(d - 1)`-dimensional area. The area of the whole sphere is
`exp (d (log (2 π e) / 2 + o(1)))`. So the rate of the area is the rate of the probability plus
`log (2 π e) / 2`.

The dimension is `d = N + 1`, and the area is the normalized Hausdorff measure `μHE[N]`.

## Main results

* `SpinGlasses.tendsto_log_sqrt_pow_mul_roundSphereVolume`: the area of the sphere of radius `√d`.
* `SpinGlasses.exists_measureReal_not_exp_le_area_le_exp`: the area of the solutions with an overlap
  in an interval, for general random rows.
* `SpinGlasses.gaussianMixture_area_interpolators`, `SpinGlasses.logistic_area_interpolators`: the
  area of the set of all interpolators in the two models of the paper.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace SpinGlasses

/-- The constant `log (2 π e) / 2`. -/
local notation "c₀" => (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ)

/-! ### The whole sphere -/

/-- The volume of the ball of radius `√N` in dimension `N + 1`, in terms of the area of the unit
sphere. -/
private theorem tendsto_log_ball :
    Tendsto (fun N : ℕ => Real.log (√N ^ N * (roundSphereVolume N / (N + 1))) / N) atTop
      (𝓝 c₀) := by
  have h := tendsto_log_volume_closedBall (l := atTop) (n := id)
    (E := fun N => EuclideanSpace ℝ (Fin (N + 1))) (fun N => finrank_euclideanSpace_fin) tendsto_id
  refine EReal.tendsto_coe.1 (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < √N ^ N := pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)) _
  have hb : volume (closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) =
      ENNReal.ofReal (roundSphereVolume N / (N + 1)) := by
    have h1 := finrank_mul_volume_real_ball_eq_roundSphereVolume
      (E := EuclideanSpace ℝ (Fin (N + 1)))
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel, Nat.cast_add_one] at h1
    rw [addHaar_closedBall_eq_addHaar_ball, ← h1, mul_div_cancel_left₀ _ (by positivity),
      ofReal_measureReal]
  have hpos : 0 < √N ^ N * (roundSphereVolume N / (N + 1)) :=
    mul_pos hN' (div_pos (roundSphereVolume_pos N) (by positivity))
  simp only [id_eq, hb, ← ENNReal.ofReal_mul hN'.le, ENNReal.log_ofReal_of_pos hpos, EReal.coe_div,
    EReal.coe_natCast]

/-- **The area of the sphere of radius `√d` in dimension `d = N + 1`** is
`exp (d (log (2 π e) / 2 + o(1)))`. -/
theorem tendsto_log_sqrt_pow_mul_roundSphereVolume :
    Tendsto (fun N : ℕ => Real.log (√(N + 1) ^ N * roundSphereVolume N) / (N + 1)) atTop
      (𝓝 c₀) := by
  have hq : Tendsto (fun N : ℕ => (N : ℝ) / (N + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hlog : Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_log_natCast_div_natCast.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) / (N + 1))) atTop (𝓝 0) := by
    simpa using hq.log one_ne_zero
  have h2 := ((tendsto_log_ball.mul hq).add hlog).sub ((hq.mul h1).div_const 2)
  simp only [mul_one, add_zero, mul_zero, zero_div, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hv := roundSphereVolume_pos N
  have hs (x : ℝ) (hx : 0 < x) : Real.log (√x ^ N) = N * (Real.log x / 2) := by
    rw [Real.log_pow, Real.log_sqrt hx.le]
  have hs1 (x : ℝ) (hx : 0 < x) {y : ℝ} (hy : 0 < y) :
      Real.log (√x ^ N * y) = N * (Real.log x / 2) + Real.log y := by
    rw [Real.log_mul (pow_pos (Real.sqrt_pos.2 hx) N).ne' hy.ne', hs x hx]
  rw [hs1 _ hN' (by positivity), hs1 _ (by positivity) hv, Real.log_div hv.ne' (by positivity),
    Real.log_div hN'.ne' (by positivity)]
  push_cast
  field_simp
  ring

/-! ### The solutions of the constraints -/

/-- The factor between the area and the uniform probability changes the exponential rate by
`log (2 π e) / 2`. -/
private theorem eventually_exp_le_mul_and_mul_le_exp (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp ((N + 1) * (L + c₀ - ε)) ≤
          √(N + 1) ^ N * roundSphereVolume N * Real.exp (N * (L - ε / 2)) ∧
        √(N + 1) ^ N * roundSphereVolume N * Real.exp (N * (L + ε / 2)) ≤
          Real.exp ((N + 1) * (L + c₀ + ε)) := by
  have hq : Tendsto (fun N : ℕ => (N : ℝ) / (N + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hlim (s : ℝ) := tendsto_log_sqrt_pow_mul_roundSphereVolume.add (hq.mul_const s)
  filter_upwards [(hlim (L - ε / 2)).eventually_const_le
      (by linarith only [hε] : L + c₀ - ε < c₀ + 1 * (L - ε / 2)),
    (hlim (L + ε / 2)).eventually_le_const
      (by linarith only [hε] : c₀ + 1 * (L + ε / 2) < L + c₀ + ε)] with N h1 h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have ha : 0 < √(N + 1 : ℝ) ^ N * roundSphereVolume N :=
    mul_pos (by positivity) (roundSphereVolume_pos N)
  rw [div_mul_eq_mul_div, ← add_div] at h1 h2
  rw [le_div_iff₀' hN] at h1
  rw [div_le_iff₀' hN] at h2
  constructor
  · calc _ ≤ Real.exp (Real.log (√(N + 1) ^ N * roundSphereVolume N) + N * (L - ε / 2)) :=
          Real.exp_le_exp.2 h1
      _ = _ := by rw [Real.exp_add, Real.exp_log ha]
  · calc _ = Real.exp (Real.log (√(N + 1) ^ N * roundSphereVolume N) + N * (L + ε / 2)) := by
          rw [Real.exp_add, Real.exp_log ha]
      _ ≤ _ := Real.exp_le_exp.2 h2

/-- The area of the solutions on the sphere of radius `√(N + 1)`. -/
private theorem area_solutions_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {N M : ℕ}
    (hF : Module.finrank ℝ F = N + 1) (e : F) (g : Fin M → F) (κ : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) :
    (μHE[N] : Measure F).real {θ | ‖θ‖ = √(N + 1) ∧ (∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫) ∧
        ⟪e, θ⟫ / √(N + 1) ∈ I} =
      √(N + 1) ^ N * roundSphereVolume N * (uniformSphereMeasure F).real
        {u : sphere (0 : F) 1 | (∀ k, κ ≤ ⟪g k, (u : F)⟫) ∧ ⟪e, (u : F)⟫ ∈ I} := by
  have hr : (0 : ℝ) < √(N + 1) := by positivity
  have hA : MeasurableSet {θ : F | (∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫) ∧ ⟪e, θ⟫ / √(N + 1) ∈ I} := by
    have h1 : MeasurableSet {θ : F | ∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫} := by
      rw [ofPred_forall]
      exact .iInter fun k => measurableSet_le measurable_const (by fun_prop)
    exact h1.inter ((by fun_prop : Measurable fun θ : F => ⟪e, θ⟫ / √(N + 1)) hI)
  have h := euclideanHausdorffMeasure_sphere_inter hr hA
  rw [hF, Nat.add_sub_cancel, euclideanHausdorffMeasure_sphere_eq_ofReal_pow_mul_roundSphereVolume
    hF 0 hr] at h
  have h2 : {θ : F | ‖θ‖ = √(N + 1) ∧ (∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫) ∧ ⟪e, θ⟫ / √(N + 1) ∈ I} =
      sphere 0 √(N + 1) ∩ {θ | (∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫) ∧ ⟪e, θ⟫ / √(N + 1) ∈ I} := by
    ext θ
    simp
  have h3 : 0 ≤ √((N : ℝ) + 1) ^ N * roundSphereVolume N :=
    (mul_pos (by positivity) (roundSphereVolume_pos N)).le
  simp only [h2, measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal h3]
  simp only [mem_ofPred_eq, real_inner_smul_right, mul_div_cancel_left₀ _ hr.ne', mul_comm κ,
    mul_le_mul_iff_right₀ hr]

section Explicit

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α : ℝ≥0} {E : ℕ → Type*}
  [∀ N, NormedAddCommGroup (E N)] [∀ N, InnerProductSpace ℝ (E N)]
  [∀ N, FiniteDimensional ℝ (E N)] [∀ N, MeasurableSpace (E N)] [∀ N, BorelSpace (E N)]
  {e : ∀ N, E N} {M : ℕ → ℕ}

/-- An exponentially small error probability for the uniform measure of the solutions gives one for
their area, with the rate increased by `log (2 π e) / 2`. -/
private theorem exists_measureReal_not_exp_le_area {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {Q : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (Q N)] {r : ∀ N, Ω N → E N}
    (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) {κ L : ℝ} {I : Set ℝ} (hI : MeasurableSet I) {ε : ℝ}
    (hε : 0 < ε)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp (N * (L - ε / 2)) ≤ (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} ∧
        (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} ≤
          Real.exp (N * (L + ε / 2)))} ≤ K * Real.exp (-N / K)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp ((N + 1) * (L + c₀ - ε)) ≤ (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            (∀ k, κ * √(N + 1) ≤ ⟪r N (ω k), θ⟫) ∧ ⟪e N, θ⟫ / √(N + 1) ∈ I} ∧
        (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            (∀ k, κ * √(N + 1) ≤ ⟪r N (ω k), θ⟫) ∧ ⟪e N, θ⟫ / √(N + 1) ∈ I} ≤
          Real.exp ((N + 1) * (L + c₀ + ε)))} ≤ K * Real.exp (-N / K) := by
  obtain ⟨K₀, hK₀, h⟩ := h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_exp_le_mul_and_mul_le_exp L hε)
  obtain ⟨K, hK, hK'⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ hK₀
  refine ⟨K, hK, fun N => hK' N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N (Nat.cast_lt.1 hN).le
  have ha : 0 ≤ √(N + 1 : ℝ) ^ N * roundSphereVolume N :=
    mul_nonneg (by positivity) (roundSphereVolume_pos N).le
  refine (measureReal_mono fun ω => mt fun hω => ?_).trans (h N)
  rw [area_solutions_eq (hE N) (e N) (fun k => r N (ω k)) κ hI]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hω.1 ha), (mul_le_mul_of_nonneg_left hω.2 ha).trans h2⟩

/-- The same statement for all solutions, without a condition for the overlap. -/
private theorem exists_measureReal_not_exp_le_area_univ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {Q : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (Q N)] {r : ∀ N, Ω N → E N}
    (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) (he : ∀ N, ‖e N‖ = 1) {κ L : ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp (N * (L - ε / 2)) ≤ (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ Icc (-1) 1} ∧
        (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ Icc (-1) 1} ≤
          Real.exp (N * (L + ε / 2)))} ≤ K * Real.exp (-N / K)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp ((N + 1) * (L + c₀ - ε)) ≤ (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            ∀ k, κ * √(N + 1) ≤ ⟪r N (ω k), θ⟫} ∧
        (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            ∀ k, κ * √(N + 1) ≤ ⟪r N (ω k), θ⟫} ≤
          Real.exp ((N + 1) * (L + c₀ + ε)))} ≤ K * Real.exp (-N / K) := by
  have h1 := exists_measureReal_not_exp_le_area hE measurableSet_Icc hε h
  have h2 (N : ℕ) (g : Fin (M N) → E N) : {θ : E N | ‖θ‖ = √(N + 1) ∧
      (∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫) ∧ ⟪e N, θ⟫ / √(N + 1) ∈ Icc (-1) 1} =
        {θ | ‖θ‖ = √(N + 1) ∧ ∀ k, κ * √(N + 1) ≤ ⟪g k, θ⟫} := by
    refine Set.ext fun θ => and_congr_right fun hθ => and_iff_left (abs_le.1 ?_)
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_one_of_le₀ ((abs_real_inner_le_norm _ _).trans ?_) (Real.sqrt_nonneg _)
    rw [he N, one_mul, hθ]
  simpa only [h2] using h1

variable (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) (he : ∀ N, ‖e N‖ = 1)
  (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 α)) (hα : α < 1)

include hE he hM hα

/-- **The area of the solutions, with explicit constants.** The setting is that of
`exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp`. The solutions are now the points `θ` of
the sphere of radius `√d`, `d = N + 1`, with `⟪r N (ω k), θ⟫ ≥ κ √d` for all `k` and with an overlap
`⟪e, θ⟫ / √d` in `I`. Outside an event of probability `K exp (-N / K)` their `(d - 1)`-dimensional
area is between `exp (d (L + log (2 π e) / 2 - ε))` and `exp (d (L + log (2 π e) / 2 + ε))`, where
`L` is the supremum of the rate over `I`. -/
theorem exists_measureReal_not_exp_le_area_le_exp {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {Q : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (Q N)] {r : ∀ N, Ω N → E N} {c : ℝ}
    (hc : 0 < c) (hρ : Integrable (fun s => Real.exp (c * s ^ 2)) ρ) (hr : ∀ N, Measurable (r N))
    (hQ : ∀ N, (Q N).map (r N) =
      (ρ.prod (stdGaussian (ℝ ∙ e N)ᗮ)).map fun p => p.1 • e N + (p.2 : E N))
    {κ : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hI' : I.Nontrivial) (hI1 : I ⊆ Icc (-1) 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2 ∂ρ.prod (gaussianReal 0 1) <
      1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp ((N + 1) * ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
            (1 - x ^ 2)).toReal + Real.log (2 * Real.pi * Real.exp 1) / 2 - ε)) ≤
          (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            (∀ k, κ * √(N + 1) ≤ ⟪r N (ω k), θ⟫) ∧ ⟪e N, θ⟫ / √(N + 1) ∈ I} ∧
        (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            (∀ k, κ * √(N + 1) ≤ ⟪r N (ω k), θ⟫) ∧ ⟪e N, θ⟫ / √(N + 1) ∈ I} ≤
          Real.exp ((N + 1) * ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
            (1 - x ^ 2)).toReal + Real.log (2 * Real.pi * Real.exp 1) / 2 + ε)))} ≤
      K * Real.exp (-N / K) :=
  exists_measureReal_not_exp_le_area hE hI.measurableSet hε
    (exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp hE he hM hα hc hρ hr hQ hI hI' hI1
      hx₀ h₀ (half_pos hε))

end Explicit

/-! ### The two models -/

section Models

/-- The law of `S` in the logistic model with the signal strength `m`. -/
local notation "logisticOverlap[" m "]" =>
  Measure.withDensity (gaussianReal 0 1) fun s : ℝ => 2 * ENNReal.ofReal (Real.sigmoid (m * s))

/-- The law of the pair `(X, y)` in the logistic model with the signal strength `m` and the
direction `e`: the vector `X` is standard Gaussian, and the label `y = ± 1` has the conditional
probability `sigmoid (m y ⟪e, X⟫)`. -/
local notation "logisticData[" m ", " e "]" =>
  Measure.withDensity (Measure.prod (stdGaussian _) (Measure.dirac 1 + Measure.dirac (-1)))
    fun p => ENNReal.ofReal (Real.sigmoid (m * (Prod.snd p * inner ℝ e (Prod.fst p))))

/-- The condition for a finite rate at the overlap zero does not depend on the law of `S`. -/
private theorem overlap_zero_condition {α : ℝ≥0} {κ : ℝ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h₀ : α * ∫ z, max (κ - z) 0 ^ 2 ∂gaussianReal 0 1 < 1) :
    α * ∫ ω, max (κ - 0 * ω.1 - √(1 - 0 ^ 2) * ω.2) 0 ^ 2 ∂ρ.prod (gaussianReal 0 1) <
      1 - 0 ^ 2 := by
  have h := integral_fun_snd (μ := ρ) (ν := gaussianReal 0 1) fun z : ℝ => max (κ - z) 0 ^ 2
  simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_one, one_mul]
  rwa [h, probReal_univ, one_smul]

variable {α : ℝ≥0} {κ : ℝ} {E : ℕ → Type*} [∀ N, NormedAddCommGroup (E N)]
  [∀ N, InnerProductSpace ℝ (E N)] [∀ N, FiniteDimensional ℝ (E N)] [∀ N, MeasurableSpace (E N)]
  [∀ N, BorelSpace (E N)] {e : ∀ N, E N} {M : ℕ → ℕ}
  (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) (he : ∀ N, ‖e N‖ = 1)
  (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 α)) (hα : α < 1)
  (h₀ : α * ∫ z, max (κ - z) 0 ^ 2 ∂gaussianReal 0 1 < 1)

include hE he hM hα h₀

/-- **The area of the interpolators of a Gaussian mixture.** The data are `M N` independent pairs
`(y, Z)` of a label with a law on `{-1, 1}` and a standard Gaussian vector in dimension `d = N + 1`,
the feature vector is `X = y m e + Z`, and `M N / N → α < 1` with `α 𝔼 (κ - Z)₊² < 1`. Outside an
event of probability `K exp (-N / K)` the `(d - 1)`-dimensional area of the set of all `θ` with
`‖θ‖ = √d` and `y_k ⟪X_k, θ⟫ ≥ κ √d` for all `k` is `exp (d (φ + log (2 π e) / 2 ± ε))`, where `φ`
is the supremum of the rate over all overlaps. -/
theorem gaussianMixture_area_interpolators (m : ℝ) {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : ∀ᵐ y ∂β, y = 1 ∨ y = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => β.prod (stdGaussian (E N))).real {ω |
      ¬(Real.exp ((N + 1) * ((⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf
            ((α • gaussianReal m 1).map fun s => κ - x * s) (1 - x ^ 2)).toReal +
              Real.log (2 * Real.pi * Real.exp 1) / 2 - ε)) ≤
          (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            ∀ k, κ * √(N + 1) ≤ ⟪(ω k).1 • (((ω k).1 * m) • e N + (ω k).2), θ⟫} ∧
        (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            ∀ k, κ * √(N + 1) ≤ ⟪(ω k).1 • (((ω k).1 * m) • e N + (ω k).2), θ⟫} ≤
          Real.exp ((N + 1) * ((⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf
            ((α • gaussianReal m 1).map fun s => κ - x * s) (1 - x ^ 2)).toReal +
              Real.log (2 * Real.pi * Real.exp 1) / 2 + ε)))} ≤ K * Real.exp (-N / K) :=
  exists_measureReal_not_exp_le_area_univ (Q := fun N => β.prod (stdGaussian (E N)))
    (r := fun N p => p.1 • ((p.1 * m) • e N + p.2)) hE he hε
    (gaussianMixture_measure_interpolators hE he hM hα ordConnected_Icc
      ⟨-1, by norm_num, 1, by norm_num, by norm_num⟩ subset_rfl m hβ
      (⟨by norm_num, zero_le_one⟩ : (0 : ℝ) ∈ Icc (-1) 1) (overlap_zero_condition _ h₀)
      (half_pos hε))

/-- **The area of the interpolators of the logistic model.** The data are `M N` independent pairs
`(X, y)` of a standard Gaussian vector in dimension `d = N + 1` and a label `y = ± 1` with the
conditional probability `sigmoid (m y ⟪e, X⟫)`, and `M N / N → α < 1` with `α 𝔼 (κ - Z)₊² < 1`.
Outside an event of probability `K exp (-N / K)` the `(d - 1)`-dimensional area of the set of all
`θ` with `‖θ‖ = √d` and `y_k ⟪X_k, θ⟫ ≥ κ √d` for all `k` is `exp (d (φ + log (2 π e) / 2 ± ε))`,
where `φ` is the supremum of the rate over all overlaps. -/
theorem logistic_area_interpolators (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => logisticData[m, e N]).real {ω |
      ¬(Real.exp ((N + 1) * ((⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf
            ((α • logisticOverlap[m]).map fun s => κ - x * s) (1 - x ^ 2)).toReal +
              Real.log (2 * Real.pi * Real.exp 1) / 2 - ε)) ≤
          (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            ∀ k, κ * √(N + 1) ≤ ⟪(ω k).2 • (ω k).1, θ⟫} ∧
        (μHE[N] : Measure (E N)).real {θ | ‖θ‖ = √(N + 1) ∧
            ∀ k, κ * √(N + 1) ≤ ⟪(ω k).2 • (ω k).1, θ⟫} ≤
          Real.exp ((N + 1) * ((⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf
            ((α • logisticOverlap[m]).map fun s => κ - x * s) (1 - x ^ 2)).toReal +
              Real.log (2 * Real.pi * Real.exp 1) / 2 + ε)))} ≤ K * Real.exp (-N / K) := by
  have hρ := isProbabilityMeasure_logisticOverlap m
  have hQ (N : ℕ) := isProbabilityMeasure_logisticData (he N) m
  exact exists_measureReal_not_exp_le_area_univ (Q := fun N => logisticData[m, e N])
    (r := fun N p => p.2 • p.1) hE he hε
    (logistic_measure_interpolators hE he hM hα ordConnected_Icc
      ⟨-1, by norm_num, 1, by norm_num, by norm_num⟩ subset_rfl m
      (⟨by norm_num, zero_le_one⟩ : (0 : ℝ) ∈ Icc (-1) 1) (overlap_zero_condition _ h₀)
      (half_pos hε))

end Models

end SpinGlasses
