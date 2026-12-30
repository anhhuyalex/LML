/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapSMulThreshold
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianNormTail
import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.ConfinementGap
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintConfinement

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# From the Gaussian confinement to the sphere

Let `x k`, `k < M`, be rows with `N` entries, with `M ≤ α₀ N`, where `α₀` is less than the critical
density of the threshold `τ ≥ 0`. This file compares two quantities at given rows: the Gardner
volume, which is the proportion of the unit sphere that satisfies the constraints, and the
partition function `Z κ` of the constraints under the Gaussian measure of variance `1 / (2 κ)`. If
`Z κ` has the replica-symmetric size at the needed confinements `κ`, then the Gardner volume has the
size given by the Gardner formula.

The result holds for any random rows. The law of the rows enters only through the probabilities that
`Z κ` is too small or too large. The Gaussian rows (`SphereUpperBound`, `SphereLowerBound`) and the
rows with other independent entries (`RandomPatternSphere`) are special cases.

*The upper bound.* At the confinement `κ` with critical squared radius one, a Gaussian vector is
outside the sphere of radius `√N` with a probability that is not too small. There the constraints
are easier than on the sphere, since `τ ≥ 0`.

*The lower bound.* At the slightly larger confinement `κ + 2 s`, the critical squared radius is a
little less than one. The partition functions at `κ + s` and `κ + 3 s` show that, under the
constraints, the points outside a thin shell inside the sphere of radius `√N` are exponentially
rarer than all the points. In the thin shell, the radial monotonicity of the constraints gives the
comparison with the sphere.

## Main results

* `SpinGlasses.gardnerVolume_mul_exp_le_stdGaussian`: comparison with the Gaussian confinement.
* `SpinGlasses.exists_forall_measureReal_gardnerVolume_le_of_confined`: from bounds in probability
  for the partition functions to bounds in probability for the Gardner volume.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- The law of the configuration with confinement `κ`. -/
local notation "confined[" κ ", " N "]" =>
  Measure.map (fun x => (Real.sqrt (2 * κ))⁻¹ • x) (stdGaussian (ℝ^N))

variable {N M : ℕ}

/-! ### The upper bound at given rows -/

/-- **Comparison of the Gardner volume with the Gaussian confinement.** For thresholds
`τ k ≥ 0` and `2 κ ≥ 1`, the Gardner volume is at most the probability that a standard Gaussian
vector satisfies the constraints with thresholds `√(2 κ N) τ k`, up to the factor
`exp (N (κ - 1 / 2 - log (2 κ) / 2 + 3 κ η))`. -/
theorem gardnerVolume_mul_exp_le_stdGaussian {ι : Type*} [Countable ι] {N : ℕ} {κ η : ℝ}
    (hκ : 1 / 2 ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) (hN : 120 ≤ (η / (1 + η)) ^ 4 * (N : ℝ) ^ 2)
    {τ : ι → ℝ} (hτ : 0 ≤ τ) (g : ι → ℝ^N) :
    gardnerVolume τ g *
        (1 / 2 * Real.exp (-(N * (κ - 1 / 2 - Real.log (2 * κ) / 2 + 3 * κ * η)))) ≤
      (stdGaussian (ℝ^N)).real {x | ∀ k, Real.sqrt (2 * κ * N) * τ k ≤ ⟪g k, x⟫} := by
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · norm_num at hN
    · exact h
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hr : 0 < Real.sqrt (2 * κ * N) := Real.sqrt_pos.2 (by positivity)
  have htail := half_mul_exp_neg_le_measureReal_norm_sq (E := ℝ^N) (s := 2 * κ)
    (by linarith only [hκ]) hη (by simpa using hN)
  rw [finrank_euclideanSpace_fin] at htail
  have hexp : -(N * (κ - 1 / 2 - Real.log (2 * κ) / 2 + 3 * κ * η)) ≤
      -(N * ((2 * κ * (1 + η) - 1) * (1 + η) - Real.log (2 * κ * (1 + η))) / 2) := by
    have h1 : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith only [hη])
    have h2 : κ * η * η ≤ κ * η * 1 := mul_le_mul_of_nonneg_left hη1 (by positivity)
    rw [Real.log_mul (x := 2 * κ) (by positivity) (by positivity), neg_le_neg_iff, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN0'.le
    linarith only [h1, h2, hη]
  have hset : {x : ℝ^N | 2 * κ * N ≤ ‖x‖ ^ 2} = {x | ‖x‖ ∈ Ici (Real.sqrt (2 * κ * N))} := by
    ext x
    exact (Real.sqrt_le_left (norm_nonneg x)).symm
  have hshell := gardnerVolume_div_mul_le (τ := fun k => Real.sqrt (2 * κ * N) * τ k)
    (fun k => mul_nonneg hr.le (hτ k)) g hr measurableSet_Ici Subset.rfl
  simp only [mul_div_cancel_left₀ _ hr.ne'] at hshell
  rw [hset] at htail
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ htail) (gardnerVolume_nonneg τ g)).trans
    (hshell.trans (measureReal_mono fun x hx => hx.1))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by norm_num)

/-- **The Gardner volume is large only if the partition function with Gaussian confinement is
large.** This is the comparison on the exponential scale, at given rows. -/
private theorem exp_le_confined_of_exp_le_gardnerVolume (hN : 0 < N)
    {κ η ε F : ℝ} (hκ : 1 / 2 ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) (hκη : 12 * κ * η ≤ ε)
    (hN1 : 120 ≤ (η / (1 + η)) ^ 4 * (N : ℝ) ^ 2) (hN2 : 4 ≤ ε * N)
    {τ : Fin M → ℝ} (hτ : 0 ≤ τ) (g : Fin M → ℝ^N)
    (h : Real.exp (N * (F + κ + ε)) ≤ gardnerVolume τ g) :
    Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 + ε / 2)) ≤
      confined[κ, N].real {σ | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} := by
  have h1 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  have hset : {x : ℝ^N | ∀ k, √(2 * κ) * τ k ≤ (√N)⁻¹ * ⟪g k, x⟫} =
      {x | ∀ k, √(2 * κ * N) * τ k ≤ ⟪g k, x⟫} := by
    ext x
    refine forall_congr' fun k => ?_
    rw [le_inv_mul_iff₀ h1, Real.sqrt_mul (x := 2 * κ) (by linarith only [hκ]), ← mul_assoc,
      mul_comm (√(N : ℝ))]
  rw [measureReal_map_inv_smul_setOf_forall_le _ (Real.sqrt_pos.2 (by linarith only [hκ]))
    (fun k x => by rw [inner_smul_right, mul_left_comm]), hset]
  refine le_trans ?_ (gardnerVolume_mul_exp_le_stdGaussian hκ hη hη1 hN1 hτ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h3 : (N : ℝ) * (12 * κ * η) ≤ N * ε := mul_le_mul_of_nonneg_left hκη N.cast_nonneg
  linarith only [h3, hN2]

/-- **The upper bound at given rows, with constants.** For large `N` there is a confinement in a
fixed interval, with critical squared radius one, at which the partition function is too large
whenever the Gardner volume is too large. -/
private theorem exists_forall_exp_le_confined {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ (κ₁ : ℝ) (N₀ : ℕ), ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) ≤ α₀ * N →
      ∃ κ q₀ : ℝ, 1 / 2 ≤ κ ∧ κ ≤ κ₁ ∧ 0 ≤ q₀ ∧ q₀ < 1 ∧
        HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q 1) 0
          (Ici 0) q₀ ∧
        HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 1 ∧
        ∀ g : Fin M → ℝ^N,
          Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤ gardnerVolume (fun _ => τ) g →
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ 1 +
            (1 + Real.log (2 * κ)) / 2 + ε / 2)) ≤
              confined[κ, N].real {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪g k, σ⟫} := by
  obtain ⟨κ₁, hcrit⟩ := exists_confinement_critical_of_lt_gardnerCriticalDensity hτ one_pos
    (by simpa using hα₀)
  set η : ℝ := min 1 (ε / (12 * max κ₁ 1)) with hηdef
  have hm1 : (0 : ℝ) < max κ₁ 1 := lt_max_of_lt_right one_pos
  have hη : 0 < η := lt_min one_pos (by positivity)
  set b : ℝ := (η / (1 + η)) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (4 / ε) (11 / b))
  refine ⟨κ₁, N₀ + 1, fun N M hN hM => ?_⟩
  have hN0 : 0 < N := N₀.succ_pos.trans_le hN
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hNN : (N₀ : ℝ) ≤ N := Nat.cast_le.2 (N₀.le_succ.trans hN)
  have hN2 : 4 ≤ ε * N := (div_le_iff₀' hε).1 (((le_max_left _ _).trans hN₀).trans hNN)
  have hN1 : 120 ≤ (η / (1 + η)) ^ 4 * (N : ℝ) ^ 2 := by
    have h1 : 11 ≤ b * N := (div_le_iff₀' hb0).1 (((le_max_right _ _).trans hN₀).trans hNN)
    calc (120 : ℝ) ≤ 11 ^ 2 := by norm_num
      _ ≤ (b * N) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = _ := by rw [hb]; ring
  obtain ⟨κ, q, hκ, hκ', hq, hq1, hcq, hcρ⟩ := hcrit (M / N) (by positivity)
    ((div_le_iff₀ hN0').2 hM)
  rw [mul_one] at hκ
  have hκη : 12 * κ * η ≤ ε := by
    have h1 : η * (12 * max κ₁ 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left (hκ'.trans (le_max_left κ₁ 1)) hη.le
    linarith only [h1, h2]
  refine ⟨κ, q, hκ, hκ', hq, hq1, hcq, hcρ, fun g hg => ?_⟩
  refine exp_le_confined_of_exp_le_gardnerVolume hN0 hκ hη (min_le_left _ _) hκη hN1 hN2
    (fun _ => hτ) g ?_
  rwa [← gardnerFormula_eq_of_critical (by positivity) hτ hq hq1 hcq]

/-! ### The lower bound at given rows -/

/-- **The thin shell inside the sphere.** The points with `s N < ‖σ‖² ≤ N` that satisfy the
constraints have at most the Gardner volume times a bound for the measure of the shell. -/
private theorem confined_real_inter_shell_le (hN : 0 < N) {κ s : ℝ} (hκ : 1 / 2 ≤ κ) (hs : 0 ≤ s)
    {τ : Fin M → ℝ} (hτ : 0 ≤ τ) (g : Fin M → ℝ^N) :
    confined[κ, N].real {σ | (∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫) ∧ s * N < ‖σ‖ ^ 2 ∧ ‖σ‖ ^ 2 ≤ N} ≤
      gardnerVolume τ g *
        ((2 * κ) ^ ((N : ℝ) / 2) * Real.exp (-((κ - 1 / 2) * (s * N)))) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hκ0 : 0 < 2 * κ := by linarith only [hκ]
  have ha : 0 < √(2 * κ) := Real.sqrt_pos.2 hκ0
  have hn : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  set S : Set ℝ := {t | 0 < t ∧ s * N < ((√(2 * κ))⁻¹ * t) ^ 2 ∧ ((√(2 * κ))⁻¹ * t) ^ 2 ≤ N} with hS
  have hSm : MeasurableSet S := by
    rw [hS, ofPred_and, ofPred_and]
    exact (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_le (by fun_prop) measurable_const))
  have hSr : S ⊆ Ioc 0 (√(2 * κ) * √N) := fun t ht => ⟨ht.1, by
    have h1 : (√(2 * κ))⁻¹ * t ≤ √N := Real.le_sqrt_of_sq_le ht.2.2
    exact (inv_mul_le_iff₀ ha).1 h1⟩
  have hnorm (x : ℝ^N) : ‖(√(2 * κ))⁻¹ • x‖ = (√(2 * κ))⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hshell := stdGaussian_real_inter_norm_le (τ := fun k => √(2 * κ) * √N * τ k)
    (fun k => mul_nonneg (by positivity) (hτ k)) g hSm hSr
  simp only [mul_div_cancel_left₀ _ (mul_pos ha hn).ne'] at hshell
  have hm : MeasurableSet {σ : ℝ^N | s * N < ‖σ‖ ^ 2 ∧ ‖σ‖ ^ 2 ≤ N} := by
    rw [ofPred_and]
    exact (measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hm' : MeasurableSet {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have hsize : (stdGaussian (ℝ^N)).real {x | ‖x‖ ∈ S} ≤
      (2 * κ) ^ ((N : ℝ) / 2) * Real.exp (-((κ - 1 / 2) * (s * N))) := by
    have h1 := measureReal_map_inv_sqrt_smul_stdGaussian_le_mul (E := ℝ^N) (a := 2 * κ) (b := 1)
      (R := (2 * κ - 1) * (s * N)) hκ0 one_pos hm fun σ hσ =>
        mul_le_mul_of_nonneg_left hσ.1.le (by linarith only [hκ])
    rw [finrank_euclideanSpace_fin, div_one, map_measureReal_apply (by fun_prop) hm] at h1
    refine (measureReal_mono fun x hx => ?_).trans (h1.trans ?_)
    · rw [mem_preimage, mem_ofPred_eq, hnorm]
      exact hx.2
    · refine (mul_le_of_le_one_right (by positivity) ?_).trans_eq (by ring_nf)
      simp only [Real.sqrt_one, inv_one, one_smul, Measure.map_id']
      exact measureReal_le_one
  rw [ofPred_and, map_measureReal_apply (by fun_prop) (hm'.inter hm)]
  refine le_trans (measureReal_mono fun x hx => ?_) (hshell.trans
    (mul_le_mul_of_nonneg_left hsize (gardnerVolume_nonneg τ g)))
  obtain ⟨h1, h2, h3⟩ := hx
  rw [hnorm] at h2 h3
  refine ⟨fun k => ?_, (norm_nonneg x).lt_of_ne fun h0 => ?_, h2, h3⟩
  · have h4 := h1 k
    rw [inner_smul_right] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos ha hn).le
    exact h5.trans_eq (by field_simp)
  · rw [← h0, mul_zero, zero_pow two_ne_zero] at h2
    exact absurd h2 (not_lt.2 (by positivity))

/-- **Decomposition of the partition function at the confinement `κ + 2 s`** into the points
outside the sphere, those far inside, and the thin shell. -/
private theorem confined_real_le_add (hN : 0 < N) {κ s r : ℝ} (hκ : 1 / 2 ≤ κ) (hs : 0 < s)
    (hr : 0 ≤ r) {τ : Fin M → ℝ} (hτ : 0 ≤ τ) (g : Fin M → ℝ^N) :
    confined[κ + 2 * s, N].real {σ | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} ≤
      (2 * (κ + 2 * s) / (2 * (κ + s))) ^ ((N : ℝ) / 2) * Real.exp (-(s * N)) *
          confined[κ + s, N].real {σ | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} +
        ((2 * (κ + 2 * s) / (2 * (κ + 3 * s))) ^ ((N : ℝ) / 2) * Real.exp (s * r * N) *
            confined[κ + 3 * s, N].real {σ | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} +
          gardnerVolume τ g * ((2 * (κ + 2 * s)) ^ ((N : ℝ) / 2) *
            Real.exp (-((κ + 2 * s - 1 / 2) * (r * N))))) := by
  have hm : MeasurableSet {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  set B := {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫} with hB
  have hκ0 : 0 < κ := one_half_pos.trans_le hκ
  have h1 := measureReal_map_inv_sqrt_smul_stdGaussian_le_mul (E := ℝ^N) (a := 2 * (κ + 2 * s))
    (b := 2 * (κ + s)) (R := 2 * s * N) (by positivity) (by positivity)
    (hm.inter (measurableSet_lt (measurable_const (a := (N : ℝ))) (by fun_prop :
      Measurable fun σ : ℝ^N => ‖σ‖ ^ 2))) fun σ hσ => by
        linarith only [mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ ‖σ‖ ^ 2 from hσ.2.le) hs.le]
  have h2 := measureReal_map_inv_sqrt_smul_stdGaussian_le_mul (E := ℝ^N) (a := 2 * (κ + 2 * s))
    (b := 2 * (κ + 3 * s)) (R := -(2 * s * (r * N))) (by positivity) (by positivity)
    (hm.inter (measurableSet_le (by fun_prop : Measurable fun σ : ℝ^N => ‖σ‖ ^ 2)
      (measurable_const (a := r * N)))) fun σ hσ => by
        linarith only [mul_le_mul_of_nonneg_left (show ‖σ‖ ^ 2 ≤ r * N from hσ.2) hs.le]
  have h3 := confined_real_inter_shell_le hN (κ := κ + 2 * s) (by linarith only [hκ, hs]) hr hτ g
  have hcover : B ⊆ (B ∩ {σ | (N : ℝ) < ‖σ‖ ^ 2}) ∪ ((B ∩ {σ | ‖σ‖ ^ 2 ≤ r * N}) ∪
      {σ | (∀ k, τ k ≤ (√N)⁻¹ * ⟪g k, σ⟫) ∧ r * N < ‖σ‖ ^ 2 ∧ ‖σ‖ ^ 2 ≤ N}) := fun σ hσ => by
    rcases lt_or_ge (N : ℝ) (‖σ‖ ^ 2) with h | h
    · exact Or.inl ⟨hσ, h⟩
    · rcases le_or_gt (‖σ‖ ^ 2) (r * N) with h' | h'
      · exact Or.inr (Or.inl ⟨hσ, h'⟩)
      · exact Or.inr (Or.inr ⟨hσ, h', h⟩)
  rw [finrank_euclideanSpace_fin] at h1 h2
  have e1 : Real.exp (-(2 * s * N / 2)) = Real.exp (-(s * N)) := by ring_nf
  have e2 : Real.exp (-(-(2 * s * (r * N)) / 2)) = Real.exp (s * r * N) := by ring_nf
  rw [e1] at h1
  rw [e2] at h2
  refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans (add_le_add
    (h1.trans ?_) ((measureReal_union_le _ _).trans (add_le_add (h2.trans ?_) h3))))
  · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)
  · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)

/-- A change of the variance in an exponential bound for a partition function. -/
private theorem rpow_mul_exp_mul_le {n a b p t Z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : Z ≤ Real.exp (n * (p + (1 + Real.log b) / 2))) :
    (a / b) ^ (n / 2) * Real.exp t * Z ≤ Real.exp (n * (p + (1 + Real.log a) / 2) + t) := by
  refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans_eq ?_
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div ha.ne' hb.ne', ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-- **The volume from the three partition functions.** If the points outside the sphere and those
far inside each carry at most a quarter of the partition function `Z`, then the thin shell carries
half of it, and this bounds the volume from below. -/
private theorem exp_le_of_le_add {n a p r V Z T₁ T₂ : ℝ} (ha : 0 < a)
    (hZ : Real.exp (n * (p + (1 + Real.log a) / 2)) ≤ Z)
    (h₁ : T₁ ≤ 1 / 4 * Real.exp (n * (p + (1 + Real.log a) / 2)))
    (h₂ : T₂ ≤ 1 / 4 * Real.exp (n * (p + (1 + Real.log a) / 2)))
    (h : Z ≤ T₁ + (T₂ + V * (a ^ (n / 2) * Real.exp (-((a / 2 - 1 / 2) * (r * n)))))) :
    1 / 2 * Real.exp (n * (p + 1 / 2 + (a / 2 - 1 / 2) * r)) ≤ V := by
  have h3 : 1 / 2 * Real.exp (n * (p + (1 + Real.log a) / 2)) ≤
      V * (a ^ (n / 2) * Real.exp (-((a / 2 - 1 / 2) * (r * n)))) := by
    linarith only [hZ, h₁, h₂, h]
  have h4 : a ^ (n / 2) * Real.exp (-((a / 2 - 1 / 2) * (r * n))) =
      Real.exp (Real.log a * (n / 2) - (a / 2 - 1 / 2) * (r * n)) := by
    rw [Real.rpow_def_of_pos ha, ← Real.exp_add, ← sub_eq_add_neg]
  rw [h4] at h3
  refine le_of_mul_le_mul_right (h3.trans_eq' ?_) (Real.exp_pos _)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- An exponent that is smaller by `2` gives at most a quarter. -/
private theorem le_quarter_mul_exp {x y T : ℝ} (hT : T ≤ Real.exp x) (hxy : x + 2 ≤ y) :
    T ≤ 1 / 4 * Real.exp y := by
  have h1 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith only [this]
  have h2 : 1 / 4 * Real.exp y = Real.exp (y - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
    ring
  rw [h2]
  exact hT.trans (Real.exp_le_exp.2 (by linarith only [hxy, h1]))

/-- **The lower bound at one disorder.** The Gardner volume is large if the partition functions at
the three confinements `κ + s`, `κ + 2 s`, `κ + 3 s` have the replica-symmetric size up to `e`. -/
private theorem exp_le_gardnerVolume_of_partitions (hN : 0 < N) {α τ κ s g η ε e w : ℝ}
    {q ρ : ℕ → ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hκ : 1 / 2 ≤ κ) (hs : 0 < s) (hη : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) (hρ0 : ρ 0 = 1) (hρ1 : ρ 1 ≤ 1 - g) (hρ3 : 1 - η ≤ ρ 3)
    (hcrit : ∀ j : ℕ, 0 ≤ q j ∧ q j < ρ j ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α (κ + j * s) 0 τ q' (ρ j)) 0
        (Ici 0) (q j) ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α (κ + j * s) 0 τ (q j) ρ') 0 (ρ j))
    (hwg : w ≤ g * s) (hwη : w ≤ η * s) (he : 4 * e ≤ w) (hwN : 4 ≤ w * N) (heε : 4 * e ≤ ε)
    (hεN : 2 ≤ ε * N) (hηε : 8 * ((κ + 2 * s) * η) ≤ ε) (g' : Fin M → ℝ^N)
    (h₁ : confined[κ + s, N].real {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪g' k, σ⟫} ≤ Real.exp (N *
      (shcherbinaTirozziHardFunctional α (κ + s) 0 τ (q 1) (ρ 1) + e +
        (1 + Real.log (2 * (κ + s))) / 2)))
    (h₂ : Real.exp (N * (shcherbinaTirozziHardFunctional α (κ + 2 * s) 0 τ (q 2) (ρ 2) - e +
        (1 + Real.log (2 * (κ + 2 * s))) / 2)) ≤
      confined[κ + 2 * s, N].real {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪g' k, σ⟫})
    (h₃ : confined[κ + 3 * s, N].real {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪g' k, σ⟫} ≤ Real.exp (N *
      (shcherbinaTirozziHardFunctional α (κ + 3 * s) 0 τ (q 3) (ρ 3) + e +
        (1 + Real.log (2 * (κ + 3 * s))) / 2))) :
    Real.exp (N * (gardnerFormula α τ - ε)) ≤ gardnerVolume (fun _ => τ) g' := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hκ0 : 0 < κ := one_half_pos.trans_le hκ
  obtain ⟨a1, a2, a3, a4⟩ := hcrit 0
  obtain ⟨b1, b2, b3, -⟩ := hcrit 1
  obtain ⟨c1, c2, c3, c4⟩ := hcrit 2
  obtain ⟨d1, d2, d3, -⟩ := hcrit 3
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero, hρ0] at *
  have p1 := shcherbinaTirozziHardFunctional_critical_sub_mul_le hα hτ c1 c2 b1 b2 c3 c4 b3
  have p3 := shcherbinaTirozziHardFunctional_critical_sub_mul_le hα hτ c1 c2 d1 d2 c3 c4 d3
  have p0 := shcherbinaTirozziHardFunctional_critical_sub_mul_le hα hτ c1 c2 a1 a2 c3 c4 a3
  have hG := gardnerFormula_eq_of_critical hα hτ a1 a2 a3
  set P0 := shcherbinaTirozziHardFunctional α κ 0 τ (q 0) 1
  set P1 := shcherbinaTirozziHardFunctional α (κ + s) 0 τ (q 1) (ρ 1)
  set P2 := shcherbinaTirozziHardFunctional α (κ + 2 * s) 0 τ (q 2) (ρ 2)
  set P3 := shcherbinaTirozziHardFunctional α (κ + 3 * s) 0 τ (q 3) (ρ 3)
  have hsplit := confined_real_le_add hN hκ hs (r := 1 - 2 * η) (by linarith only [hη1])
    (τ := fun _ => τ) (fun _ => hτ) g'
  have ha : 0 < 2 * (κ + 2 * s) := by positivity
  have hwe : 2 ≤ N * (w - 2 * e) := by
    linarith only [hwN, mul_le_mul_of_nonneg_right he hN'.le]
  have t1 := le_quarter_mul_exp (rpow_mul_exp_mul_le (t := -(s * N)) ha (by positivity) h₁)
    (y := N * (P2 - e + (1 + Real.log (2 * (κ + 2 * s))) / 2)) (by
      have i1 : P1 - s ≤ P2 - w := by
        linarith only [p1, mul_le_mul_of_nonneg_right hρ1 hs.le, hwg]
      linarith only [mul_le_mul_of_nonneg_left i1 hN'.le, hwe])
  have t3 := le_quarter_mul_exp (rpow_mul_exp_mul_le (t := s * (1 - 2 * η) * N) ha
    (by positivity) h₃) (y := N * (P2 - e + (1 + Real.log (2 * (κ + 2 * s))) / 2)) (by
      have i1 : P3 + s * (1 - 2 * η) ≤ P2 - w := by
        linarith only [p3, mul_le_mul_of_nonneg_right hρ3 hs.le, hwη]
      linarith only [mul_le_mul_of_nonneg_left i1 hN'.le, hwe])
  rw [show κ + 2 * s - 1 / 2 = 2 * (κ + 2 * s) / 2 - 1 / 2 by ring] at hsplit
  refine le_trans ?_ (exp_le_of_le_add ha h₂ t1 t3 hsplit)
  have hlog : 1 / 2 * Real.exp (N * (P2 - e + 1 / 2 + (2 * (κ + 2 * s) / 2 - 1 / 2) *
      (1 - 2 * η))) = Real.exp (N * (P2 - e + 1 / 2 + (2 * (κ + 2 * s) / 2 - 1 / 2) *
        (1 - 2 * η)) - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]
    ring
  rw [hlog, hG]
  refine Real.exp_le_exp.2 ?_
  have i1 : P0 + κ - ε / 2 ≤ P2 - e + 1 / 2 + (2 * (κ + 2 * s) / 2 - 1 / 2) * (1 - 2 * η) := by
    linarith only [p0, heε, hηε, hη]
  linarith only [mul_le_mul_of_nonneg_left i1 hN'.le, hεN, Real.log_two_lt_d9]

/-- The constants of the comparison at the confinements `κ + s`, `κ + 2 s`, `κ + 3 s`. -/
private theorem exists_shell_constants {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ κ₁ s g η w e : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < η ∧ η ≤ 1 / 2 ∧ 0 < w ∧ 0 < e ∧ w ≤ g * s ∧
      w ≤ η * s ∧ 4 * e ≤ w ∧ 4 * e ≤ ε ∧ (∀ κ ≤ κ₁, 8 * ((κ + 2 * s) * η) ≤ ε) ∧
      ∀ α, 0 ≤ α → α ≤ α₀ → ∃ κ : ℝ, 1 / 2 ≤ κ ∧ κ ≤ κ₁ ∧ ∃ q ρ : ℕ → ℝ,
        ρ 0 = 1 ∧ ρ 1 ≤ 1 - g ∧ 1 - η ≤ ρ 3 ∧ ∀ j : ℕ, 0 ≤ q j ∧ q j < ρ j ∧
          HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α (κ + j * s) 0 τ q' (ρ j)) 0
            (Ici 0) (q j) ∧
          HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α (κ + j * s) 0 τ (q j) ρ') 0
            (ρ j) := by
  obtain ⟨κ₁, hgap⟩ := exists_confinement_critical_radius_gap hτ hα₀
  set η : ℝ := min (1 / 2) (ε / (8 * (|κ₁| + 2))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨s, g, hs, hsη, hg, hcrit⟩ := hgap η hη0
  have hs1 : s ≤ 1 := hsη.trans (min_le_left _ _)
  set w : ℝ := min (g * s) (η * s) with hw
  have h1 : min (w / 4) (ε / 4) ≤ w / 4 := min_le_left _ _
  have h2 : min (w / 4) (ε / 4) ≤ ε / 4 := min_le_right _ _
  refine ⟨κ₁, s, g, η, w, min (w / 4) (ε / 4), hs, hs1, hη0, min_le_left _ _, by positivity,
    by positivity, min_le_left _ _, min_le_right _ _, by linarith only [h1], by linarith only [h2],
    fun κ hκ => ?_, hcrit⟩
  have h3 : η * (8 * (|κ₁| + 2)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h4 := mul_le_mul_of_nonneg_left
    (show κ + 2 * s ≤ |κ₁| + 2 by linarith only [hκ, le_abs_self κ₁, hs1]) hη0.le
  linarith only [h3, h4]

/-- **The lower bound at given rows, with constants.** For large `N` there are three confinements in
a fixed interval, with critical points, at which partition functions of the right size give a
Gardner volume of the right size. -/
private theorem exists_forall_exp_le_gardnerVolume {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ (κ₁ e : ℝ) (N₀ : ℕ), 0 < e ∧ 4 * e ≤ ε ∧ ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) ≤ α₀ * N →
      ∃ κ q ρ : ℕ → ℝ, (∀ j ∈ Icc 1 3, 1 / 2 ≤ κ j ∧ κ j ≤ κ₁ ∧ 0 ≤ q j ∧ q j < ρ j ∧
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional (M / N) (κ j) 0 τ q' (ρ j)) 0
          (Ici 0) (q j) ∧
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional (M / N) (κ j) 0 τ (q j) ρ') 0
          (ρ j)) ∧
        ∀ g : Fin M → ℝ^N,
          (∀ j ∈ ({1, 3} : Set ℕ), confined[κ j, N].real {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪g k, σ⟫} ≤
            Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) (κ j) 0 τ (q j) (ρ j) +
              (1 + Real.log (2 * κ j)) / 2 + e))) →
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) (κ 2) 0 τ (q 2) (ρ 2) +
              (1 + Real.log (2 * κ 2)) / 2 - e)) ≤
            confined[κ 2, N].real {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪g k, σ⟫} →
          Real.exp (N * (gardnerFormula (M / N) τ - ε)) ≤ gardnerVolume (fun _ => τ) g := by
  obtain ⟨κ₁, s, g, η, w, e, hs, hs1, hη0, hη2, hw0, he0, hwg, hwη, hew, heε, hηε, hcrit⟩ :=
    exists_shell_constants hτ hα₀ hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (4 / w) (2 / ε))
  refine ⟨κ₁ + 3, e, N₀ + 1, he0, heε, fun N M hN hM => ?_⟩
  have hN0 : 0 < N := N₀.succ_pos.trans_le hN
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hNN : (N₀ : ℝ) ≤ N := Nat.cast_le.2 (N₀.le_succ.trans hN)
  have hwN : 4 ≤ w * N := (div_le_iff₀' hw0).1 (((le_max_left _ _).trans hN₀).trans hNN)
  have hεN : 2 ≤ ε * N := (div_le_iff₀' hε).1 (((le_max_right _ _).trans hN₀).trans hNN)
  obtain ⟨κ, hκ, hκ', q, ρ, hρ0, hρ1, hρ3, hc⟩ := hcrit (M / N) (by positivity)
    ((div_le_iff₀ hN0').2 hM)
  refine ⟨fun j => κ + j * s, q, ρ, fun j hj => ⟨le_add_of_le_of_nonneg hκ (by positivity),
    add_le_add hκ' ((mul_le_of_le_one_right j.cast_nonneg hs1).trans (by exact_mod_cast hj.2)),
    hc j⟩, fun g' h₁₃ h₂ => ?_⟩
  have h₁ := h₁₃ 1 (by simp)
  have h₃ := h₁₃ 3 (by simp)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h₁ h₂ h₃
  refine exp_le_gardnerVolume_of_partitions (e := e) (w := w) hN0 (by positivity)
    hτ hκ hs hη0.le hη2 hρ0 hρ1 hρ3 hc hwg hwη hew hwN heε hεN (hηε κ hκ') g' ?_ ?_ ?_
  · exact h₁.trans_eq (by congr 1; ring)
  · exact h₂.trans_eq' (by congr 1; ring)
  · exact h₃.trans_eq (by congr 1; ring)

/-! ### Random rows -/

/-- **From the Gaussian confinement to the sphere, for random rows.** Let `0 ≤ τ`, let `α₀` be less
than the critical density of `τ`, and let `ε > 0`. There are `κ₁`, `ε' > 0` and `N₀`, which depend
only on `τ, α₀, ε`, with the following property for `N ≥ N₀`, `M ≤ α₀ N` and any random rows
`X ω k`. Suppose that at every confinement `κ` in `[1 / 2, κ₁]` with a critical point `(q₀, ρ₀)`,
the partition function of the constraints with threshold `τ` is less than
`exp (N (v - ε'))` with probability at most `p`, and at least `exp (N (v + ε'))` with probability at
most `p'`, where `v` is the replica-symmetric value. Then the Gardner volume is less than
`exp (N (gardnerFormula (M / N) τ - ε))` with probability at most `p + 2 p'` for thresholds
`τ' ≤ τ`, and at least `exp (N (gardnerFormula (M / N) τ + ε))` with probability at most `p'` for
thresholds `τ' ≥ τ`.

The rows do not have to be measurable or independent, and the measure only has to be finite. -/
theorem exists_forall_measureReal_gardnerVolume_le_of_confined {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ (κ₁ ε' : ℝ) (N₀ : ℕ), 0 < ε' ∧ ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) ≤ α₀ * N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
        {X : Ω → Fin M → Fin N → ℝ} {p p' : ℝ},
      (∀ κ q₀ ρ₀ : ℝ, 1 / 2 ≤ κ → κ ≤ κ₁ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
          (Ici 0) q₀ →
        HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
        P.real {ω | ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ ≤ (√N)⁻¹ * ∑ i, X ω k i * σ i} <
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 - ε'))} ≤ p ∧
        P.real {ω | Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 + ε')) ≤
          ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ ≤ (√N)⁻¹ * ∑ i, X ω k i * σ i}} ≤ p') →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) → P.real {ω | gardnerVolume τ' (fun k => WithLp.toLp 2 (X ω k)) <
        Real.exp (N * (gardnerFormula (M / N) τ - ε))} ≤ p + 2 * p') ∧
      ((∀ k, τ ≤ τ' k) → P.real {ω | Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤
        gardnerVolume τ' fun k => WithLp.toLp 2 (X ω k)} ≤ p') := by
  obtain ⟨κ₁, N₁, hup⟩ := exists_forall_exp_le_confined hτ hα₀ hε
  obtain ⟨κ₂, e, N₂, he, heε, hlow⟩ := exists_forall_exp_le_gardnerVolume hτ hα₀ hε
  refine ⟨max κ₁ κ₂, e, max N₁ N₂, he, ?_⟩
  intro N M hN hM Ω _ P _ X p p' h τ'
  have hset (x : Fin M → Fin N → ℝ) : {σ : ℝ^N | ∀ k, τ ≤ (√N)⁻¹ * ∑ i, x k i * σ i} =
      {σ | ∀ k, τ ≤ (√N)⁻¹ * ⟪WithLp.toLp 2 (x k), σ⟫} := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [hset] at h
  constructor
  · intro hτ'
    obtain ⟨κ, q, ρ, hc, hgood⟩ := hlow N M ((le_max_right _ _).trans hN) hM
    have hj (j : ℕ) (hj : j ∈ Icc 1 3) := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc j hj
      exact h (κ j) (q j) (ρ j) h1 (h2.trans (le_max_right _ _)) h3 h4 h5 h6
    refine (measureReal_mono (s₂ := _ ∪ (_ ∪ _)) fun ω hω => ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add (hj 2 (by simp)).1
        ((measureReal_union_le _ _).trans ((add_le_add (hj 1 (by simp)).2
          (hj 3 (by simp)).2).trans_eq (two_mul p').symm))))
    by_contra hω'
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hω'
    refine absurd (show gardnerVolume τ' _ < _ from hω) (not_lt.2 ?_)
    refine (hgood _ ?_ hω'.1).trans (gardnerVolume_anti _ (show τ' ≤ fun _ => τ from hτ'))
    rintro j (rfl | rfl)
    exacts [hω'.2.1.le, hω'.2.2.le]
  · intro hτ'
    obtain ⟨κ, q, hκ, hκ', hq, hq1, hcq, hcρ, hgood⟩ := hup N M ((le_max_left _ _).trans hN) hM
    refine (measureReal_mono fun ω hω => ?_).trans
      (h κ q 1 hκ (hκ'.trans (le_max_left _ _)) hq hq1 hcq hcρ).2
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
      (hgood _ (le_trans hω (gardnerVolume_anti _ (show (fun _ => τ) ≤ τ' from hτ'))))
    linarith only [heε, he]

end SpinGlasses
