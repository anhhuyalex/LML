/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussianComparison
import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.ConfinementGap
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintConfinement
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintLowerBound

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereUpperBound

/-!
# The Gardner formula on the sphere: the lower bound

Let `g k`, `k < M`, be independent standard Gaussian vectors in `ℝ^N` with `M ≤ α₀ N`, where `α₀`
is less than the critical density of the threshold `τ ≥ 0`. This file shows that the Gardner
volume, the proportion of the unit sphere with `τ k ≤ ⟪g k, u⟫` for all `k`, is at least
`exp (N (gardnerFormula (M / N) τ - ε))`, outside an event of probability `K exp (-N / K)`. With
the upper bound this proves Theorem 8.4.1 of Talagrand's book, the Gardner formula on the sphere.

The proof uses the hard constraints under a Gaussian confinement (Theorem 8.3.1) at three nearby
confinements. The confinement `κ` with critical squared radius one gives the right exponent. At the
slightly larger confinement `κ + 2 s`, the critical squared radius is a little less than one.
The partition functions at `κ + s` and `κ + 3 s` then show that, under the constraints, the points
outside a thin shell inside the sphere of radius `√N` are exponentially rarer than all the points.
In the thin shell, the radial monotonicity of the constraints gives the comparison with the sphere.

## Main results

* `SpinGlasses.exists_measureReal_gardnerVolume_lt_exp_le`: the lower bound.
* `SpinGlasses.exists_measureReal_gardnerVolume_notMem_Ico_le`: the Gardner formula, both bounds.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace SpinGlasses

/-- Notation for Euclidean space. -/
local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The law of the configuration with confinement `κ`. -/
local notation "confined[" κ ", " N "]" =>
  Measure.map (fun x => (Real.sqrt (2 * κ))⁻¹ • x) (stdGaussian (ℝ^N))

variable {N M : ℕ}

/-- The partition function of the hard constraints without external field, as a probability. -/
private theorem setIntegral_hardConstraint_eq_real (κ : ℝ) (τ : Fin M → ℝ)
    (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :
    ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, d.1 k i * σ i}, Real.exp (0 * ∑ i, d.2 i * σ i)
        ∂confined[κ, N] =
      confined[κ, N].real {σ | ∀ k, τ k ≤ (√N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k), σ⟫} := by
  simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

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
    refine h5.trans_eq ?_
    field_simp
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

/-- Three exponentially small quantities as one. -/
private theorem add_add_mul_exp_neg_div_le {K₁ K₂ K n : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK : K₁ + 2 * K₂ ≤ K) (hn : 0 ≤ n) :
    K₁ * Real.exp (-n / K₁) + (K₂ * Real.exp (-n / K₂) + K₂ * Real.exp (-n / K₂)) ≤
      K * Real.exp (-n / K) := by
  have key {L : ℝ} (hL : 0 < L) (hLK : L ≤ K) : L * Real.exp (-n / L) ≤ L * Real.exp (-n / K) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn hL hLK
  have h1 := key hK₁ (by linarith only [hK, hK₂])
  have h2 := key hK₂ (by linarith only [hK, hK₁, hK₂])
  have h3 := mul_le_mul_of_nonneg_right hK (Real.exp_pos (-n / K)).le
  linarith only [h1, h2, h3]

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

/-- **The lower bound of the Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3;
the lower half of Talagrand, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density, and
let `ε > 0`. If `M ≤ α₀ N` and all thresholds are at most `τ`, then the probability that the
Gardner volume of `M` independent standard Gaussian vectors in `ℝ^N` is less than
`exp (N (gardnerFormula (M / N) τ - ε))` is at most `K exp (-N / K)`, where `K` depends only on
`τ, α₀, ε`. -/
theorem exists_measureReal_gardnerVolume_lt_exp_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N → ∀ τ' : Fin M → ℝ, (∀ k, τ' k ≤ τ) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | gardnerVolume τ' g < Real.exp (N * (gardnerFormula (M / N) τ - ε))} ≤
        K * Real.exp (-N / K) := by
  have hα2 : α₀ < 2 := hα₀.trans_le (gardnerCriticalDensity_le_two hτ)
  obtain ⟨κ₁, s, g, η, w, e, hs, hs1, hη0, hη2, hw0, he0, hwg, hwη, hew, heε, hηε, hcrit⟩ :=
    exists_shell_constants hτ hα₀ hε
  obtain ⟨K₁, hK₁, hlow⟩ := exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le
    (κ₁ := κ₁ + 3) (h₀ := 0) one_half_pos hα2 hτ he0
  obtain ⟨K₂, hK₂, hup⟩ := exists_measureReal_exp_le_shcherbinaTirozzi_hardPartition_le
    (κ₁ := κ₁ + 3) (h₀ := 0) one_half_pos hα2 hτ he0
  refine ⟨max (K₁ + 2 * K₂) (max (Real.exp 1) (max (4 / w) (2 / ε))), by positivity,
    fun N M hM τ' hτ' => ?_⟩
  set K : ℝ := max (K₁ + 2 * K₂) (max (Real.exp 1) (max (4 / w) (2 / ε))) with hK
  rcases le_or_gt (N : ℝ) K with hNK | hNK
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div
      ((le_max_left _ _).trans (le_max_right _ _)) hNK)
  have hN0' : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNK
  have hwN : 4 ≤ w * N := (div_le_iff₀' hw0).1 (((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hNK.le)
  have hεN : 2 ≤ ε * N := (div_le_iff₀' hε).1 (((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hNK.le)
  obtain ⟨κ, hκ, hκ', q, ρ, hρ0, hρ1, hρ3, hc⟩ := hcrit (M / N) (by positivity)
    ((div_le_iff₀ hN0').2 hM)
  have hbox (j : ℕ) (hj : (j : ℝ) ≤ 3) : 1 / 2 ≤ κ + j * s ∧ κ + j * s ≤ κ₁ + 3 :=
    ⟨le_add_of_le_of_nonneg hκ (by positivity), add_le_add hκ'
      ((mul_le_of_le_one_right j.cast_nonneg hs1).trans hj)⟩
  have e1 := hup N M (κ + (1 : ℕ) * s) 0 _ _ (hbox 1 (by norm_num)).1 (hbox 1 (by norm_num)).2
    abs_zero.le hM (hc 1).1 (hc 1).2.1 (hc 1).2.2.1 (hc 1).2.2.2 (fun _ => τ)
    (fun _ => le_rfl) _ rfl
  have e2 := hlow N M (κ + (2 : ℕ) * s) 0 _ _ (hbox 2 (by norm_num)).1 (hbox 2 (by norm_num)).2
    abs_zero.le hM (hc 2).1 (hc 2).2.1 (hc 2).2.2.1 (hc 2).2.2.2 (fun _ => τ)
    (fun _ => le_rfl) _ rfl
  have e3 := hup N M (κ + (3 : ℕ) * s) 0 _ _ (hbox 3 (by norm_num)).1 (hbox 3 (by norm_num)).2
    abs_zero.le hM (hc 3).1 (hc 3).2.1 (hc 3).2.2.1 (hc 3).2.2.2 (fun _ => τ)
    (fun _ => le_rfl) _ rfl
  rw [← (measurePreserving_toLp_fst N M).measureReal_preimage
    (measurableSet_lt (measurable_gardnerVolume τ') measurable_const).nullMeasurableSet]
  refine (measureReal_mono (s₂ := _ ∪ (_ ∪ _)) fun d hd => ?_).trans
    ((measureReal_union_le _ _).trans
    ((add_le_add e2 ((measureReal_union_le _ _).trans (add_le_add e1 e3))).trans
      (add_add_mul_exp_neg_div_le hK₁ hK₂ (le_max_left _ _) hN0'.le)))
  by_contra hgood
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, setIntegral_hardConstraint_eq_real,
    Nat.cast_one, Nat.cast_ofNat, one_mul] at hgood
  obtain ⟨g2, g1, g3⟩ := hgood
  refine absurd (show gardnerVolume τ' _ < _ from hd) (not_lt.2 ?_)
  refine le_trans ?_ (gardnerVolume_anti _ (show τ' ≤ fun _ => τ from hτ'))
  refine exp_le_gardnerVolume_of_partitions (e := e) (w := w) (Nat.cast_pos.1 hN0') (by positivity)
    hτ hκ hs hη0.le hη2 hρ0 hρ1 hρ3 hc hwg hwη hew hwN heε hεN (hηε κ hκ')
    (fun k => WithLp.toLp 2 (d.1 k)) ?_ ?_ ?_
  · exact g1.le.trans_eq (by congr 1; ring)
  · exact g2.trans_eq' (by congr 1; ring)
  · exact g3.le.trans_eq (by congr 1; ring)

/-- **The Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3; Talagrand, Theorem
8.4.1, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density of `τ`, and let `ε > 0`.
For `M ≤ α₀ N` independent standard Gaussian vectors in `ℝ^N`, the Gardner volume `V` with the
threshold `τ` is positive, and `log V / N` differs from `gardnerFormula (M / N) τ` by at most `ε`,
outside an event of probability at most `K exp (-N / K)`. The constant `K` depends only on
`τ, α₀, ε`. The statement avoids the logarithm of zero by bounding `V` itself. -/
theorem exists_measureReal_gardnerVolume_notMem_Ico_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | gardnerVolume (fun _ => τ) g ∉
            Ico (Real.exp (N * (gardnerFormula (M / N) τ - ε)))
              (Real.exp (N * (gardnerFormula (M / N) τ + ε)))} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_measureReal_gardnerVolume_lt_exp_le hτ hα₀ hε
  obtain ⟨K₂, hK₂, h₂⟩ := exists_measureReal_exp_le_gardnerVolume_le hτ hα₀ hε
  refine ⟨K₁ + 2 * K₂, by positivity, fun N M hM => ?_⟩
  refine (measureReal_mono (s₂ := _ ∪ _) fun g hg => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h₁ N M hM (fun _ => τ) fun _ => le_rfl)
      (h₂ N M hM (fun _ => τ) fun _ => le_rfl)).trans ?_))
  · simpa only [mem_union, mem_ofPred_eq, mem_Ico, not_and_or, not_le, not_lt] using hg
  · refine le_trans (add_le_add le_rfl ?_)
      (add_add_mul_exp_neg_div_le hK₁ hK₂ le_rfl N.cast_nonneg)
    exact le_add_of_nonneg_right (by positivity)

end SpinGlasses
