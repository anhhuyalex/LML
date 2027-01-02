/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshQuadratic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticUniformField
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
import TauCeti.Topology.Order.Compact

/-!
# The formula with one uniform field: when `h = 0` is the only maximizer

For the Hopfield model with the coefficient `b > 0` and random signs as patterns, the limit `P` of
the free energy per spin is the supremum of `Q h - h² / (2 b)` over `h ∈ [-b, b]`. Here `Q h` is the
limit for Gaussian patterns in the uniform field `h`. This file studies the case in which `h = 0` is
the only maximizer.

* In this case a small increase of the coefficient for one pattern of signs has almost no effect:
  for every `κ > 0` there is `c > b` such that the limit with `c s² / 2` in the place of `b s² / 2`
  is at most `P + (c - b) κ`. In other words, the right derivative of the limit in this coefficient
  is `0`.
* A uniform field increases the limit by at most the amount for free spins,
  `Q h ≤ Q 0 + log (cosh h)`. The reason is that all directions of the field have the same limit for
  Gaussian patterns, and the mean over the directions is the one of free spins.
* So `h = 0` is the only maximizer for every `b ≤ 1` and every load, because
  `log (cosh h) < h² / 2` for `h ≠ 0`.

## Main results

* `SpinGlasses.exists_gt_tendsto_iSup_teacherParisiValue_le`: the limit for a larger coefficient.
* `SpinGlasses.le_add_log_cosh_of_tendsto_iSup_teacherParisiValue`: the effect of a uniform field.
* `SpinGlasses.sub_sq_div_lt_of_tendsto_iSup_teacherParisiValue`: `h = 0` is the only maximizer for
  `b ≤ 1`.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306: the formula with one uniform field. No source was found for the
  three results of this file.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {b α : ℝ}

/-- The limit in a uniform field `h` is a Lipschitz function of `h` with the constant `1`. -/
theorem lipschitzWith_of_tendsto_iSup_teacherParisiValue (hb : 0 ≤ b) (hα : 0 ≤ α) {Q : ℝ → ℝ}
    (hQ : ∀ h, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 (Q h))) :
    LipschitzWith 1 Q := by
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  refine LipschitzWith.of_le_add fun h h' => le_of_tendsto' (hQ h) fun K => ciSup_le fun s => ?_
  have h1 := teacherParisiValue_min_half_mul_sq_add_le hb hα (e := fun s => h' * s) (by fun_prop)
    (hQ h') K s.property
  have h2 : (h - h') * s ≤ |h - h'| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨s.property.1.le, s.property.2.le⟩))
  rw [Real.dist_eq]
  linarith

/-- If `h = 0` is the only maximizer of `Q h - h² / (2 b)` on `[-b, b]`, then the values outside a
neighbourhood of `0` are smaller than the maximum by a positive amount. -/
private theorem exists_pos_forall_sub_sq_div_le (hb : 0 ≤ b) (hα : 0 ≤ α) {P : ℝ} {Q : ℝ → ℝ}
    (hQ : ∀ h, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 (Q h)))
    (hlt : ∀ h ∈ Icc (-b) b, h ≠ 0 → Q h - h ^ 2 / (2 * b) < P) {r : ℝ} (hr : 0 < r) :
    ∃ γ > 0, ∀ h ∈ Icc (-b) b, r ≤ |h| → Q h - h ^ 2 / (2 * b) ≤ P - γ := by
  have hQc := (lipschitzWith_of_tendsto_iSup_teacherParisiValue hb hα hQ).continuous
  have hS : IsCompact (Icc (-b) b ∩ {h | r ≤ |h|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨B, hB, hlt'⟩ := hS.exists_mem_Ioo_forall_lt
    (by fun_prop : Continuous fun h => Q h - h ^ 2 / (2 * b)).continuousOn (sub_one_lt P)
    fun h hh => hlt h hh.1 (abs_pos.1 (hr.trans_le hh.2))
  exact ⟨P - B, sub_pos.2 hB.2, fun h hh hr => by linarith [hlt' h ⟨hh, hr⟩]⟩

/-- **The limit for a larger coefficient of one pattern.** Let `P` be the limit as `K → ∞` of the
suprema over `s ∈ (-1, 1)` of the variational value for `min (b y² / 2) K` plus `b s² / 2`, and let
`Q h` be the limit with `h s` in the place of `b s² / 2`. If `Q h - h² / (2 b) < P` for all `h ≠ 0`
in `[-b, b]`, then for every `κ > 0` there is `c > b` such that the limit with `c s² / 2` is at most
`P + (c - b) κ`. -/
theorem exists_gt_tendsto_iSup_teacherParisiValue_le (hb : 0 < b) (hα : 0 < α) {P : ℝ} {Q : ℝ → ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P))
    (hQ : ∀ h, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 (Q h)))
    (hlt : ∀ h ∈ Icc (-b) b, h ≠ 0 → Q h - h ^ 2 / (2 * b) < P) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c > b, ∃ P' ≤ P + (c - b) * κ, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1,
      (teacherParisiValue (Measure.dirac ()) (fun _ _ y => min (b / 2 * y ^ 2) K) α s +
        c / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P') := by
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨γ, hγ, hgap⟩ := exists_pos_forall_sub_sq_div_le hb.le hα.le hQ hlt
    (by positivity : 0 < b * √(2 * κ))
  obtain ⟨P', hP', -⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => (b + γ) / 2 * s ^ 2) b hα (by fun_prop)
  refine ⟨b + γ, lt_add_of_pos_right b hγ, P', ?_, hP'⟩
  rw [add_sub_cancel_left]
  refine le_of_tendsto' hP' fun K => ciSup_le fun s => ?_
  have hs1 : (s : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2
    (abs_le.2 ⟨s.property.1.le, s.property.2.le⟩)
  rcases le_total ((s : ℝ) ^ 2) (2 * κ) with hs | hs
  · have h1 := teacherParisiValue_min_half_mul_sq_add_le hb.le hα.le
      (e := fun s => b / 2 * s ^ 2) (by fun_prop) hP K s.property
    linarith [mul_le_mul_of_nonneg_left hs hγ.le]
  · have h1 := teacherParisiValue_min_half_mul_sq_add_le hb.le hα.le
      (e := fun s' => b * (s : ℝ) * s') (by fun_prop) (hQ (b * s)) K s.property
    have h2 := hgap (b * s) ⟨by nlinarith [s.property.1], by nlinarith [s.property.2]⟩ (by
      rw [abs_mul, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨abs_nonneg _, by rwa [sq_abs]⟩) hb.le)
    have e : (b * (s : ℝ)) ^ 2 / (2 * b) = b / 2 * (s : ℝ) ^ 2 := by field_simp
    have e' : b * (s : ℝ) * s = 2 * (b / 2 * (s : ℝ) ^ 2) := by ring
    linarith [mul_le_mul_of_nonneg_left hs1 hγ.le, mul_pos hγ hκ]

/-- **For finite `N` some direction of the field has at most the effect for free spins.** For every
`h` there is a configuration `τ` such that the field `h τ` increases the mean free energy of the
Hopfield model with Gaussian patterns by at most `N log (cosh h)`. -/
theorem exists_integral_log_sum_exp_add_overlap_le {N m : ℕ} (b h : ℝ) :
    ∃ τ : Fin N → ℤˣ, ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * (h * overlap[N, τ, σ]) + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2))
          ∂patternLaw[m, N] ≤
      ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) ∂patternLaw[m, N] +
          N * Real.log (Real.cosh h) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨1, by simp⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hsum (σ : Fin N → ℤˣ) : ∑ τ : Fin N → ℤˣ, Real.exp (N * (h * overlap[N, τ, σ])) =
      Fintype.card (Fin N → ℤˣ) * Real.cosh h ^ N := by
    have e := decoupled_partition_function_eq fun i => h * ((σ i : ℤ) : ℝ)
    have hc (i : Fin N) : Real.cosh (h * ((σ i : ℤ) : ℝ)) = Real.cosh h := by
      rcases Int.units_eq_one_or (σ i) with hi | hi <;> simp [hi]
    simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat,
      ← e]
    refine Finset.sum_congr rfl fun τ _ => congrArg _ ?_
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  obtain ⟨τ, hτ⟩ := exists_integral_log_sum_exp_add_le (fun σ => (hsum σ).le)
    (fun σ => integrable_energy_add_sum_sq (b := b) (m := m) (c := -Real.log (2 ^ N)) hN
      (fun _ => 0) σ)
  refine ⟨τ, ?_⟩
  simp only [log_inv_two_pow_mul_sum_exp]
  rw [Real.log_pow (Real.cosh h) N] at hτ
  simpa only [zero_add, add_left_comm] using hτ

/-- **A uniform field increases the limit by at most the amount for free spins.** For every `b`,
every load `α > 0` and every `h`, the limit in the uniform field `h` is at most the limit without a
field plus `log (cosh h)`. -/
theorem le_add_log_cosh_of_tendsto_iSup_teacherParisiValue (b h : ℝ) (hα : 0 < α) {Q₀ Q : ℝ}
    (hQ₀ : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + 0 * s)) atTop (𝓝 Q₀))
    (hQ : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 Q)) :
    Q ≤ Q₀ + Real.log (Real.cosh h) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) :=
    ⟨_, tendsto_natFloor_mul_natCast_div hα.le⟩
  choose τ hτ using fun N => exists_integral_log_sum_exp_add_overlap_le (N := N) (m := M N) b h
  have hmean (k : ℝ) {L : ℝ} (hL : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1,
      (teacherParisiValue (Measure.dirac ()) (fun _ _ y => min (b / 2 * y ^ 2) K) α s + k * s))
        atTop (𝓝 L)) : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (N * (k * overlap[N, τ N, σ]) +
            ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) ∂patternLaw[M N, N]) atTop (𝓝 L) := by
    obtain ⟨P, hP, hlim⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
      (e := fun s => k * s) b hα (by fun_prop)
    rw [tendsto_nhds_unique hL hP]
    simp only [← integral_const_mul]
    refine tendsto_integral_of_tendsto_integral_norm_sub
      ((eventually_ne_atTop 0).mono fun N hN => Integrable.const_mul ?_ _) (hlim M τ hM)
    simp only [log_inv_two_pow_mul_sum_exp]
    exact integrable_log_sum_exp fun σ => integrable_energy_add_sum_sq hN
      (fun σ => N * (k * overlap[N, τ N, σ])) σ
  refine le_of_tendsto_of_tendsto (hmean h hQ) ((hmean 0 hQ₀).add_const _) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  simp only [zero_mul, mul_zero, zero_add]
  rw [inv_mul_le_iff₀ hN0, mul_add, mul_inv_cancel_left₀ hN0.ne']
  exact hτ N

/-- **For `b ≤ 1` the field `h = 0` is the only maximizer, at every load:** the value
`Q h - h² / (2 b)` is less than `Q 0` for every `h ≠ 0`. -/
theorem sub_sq_div_lt_of_tendsto_iSup_teacherParisiValue (hb : 0 < b) (hb1 : b ≤ 1) (hα : 0 < α)
    {h Q₀ Q : ℝ} (hh : h ≠ 0)
    (hQ₀ : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + 0 * s)) atTop (𝓝 Q₀))
    (hQ : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 Q)) :
    Q - h ^ 2 / (2 * b) < Q₀ := by
  have h1 := le_add_log_cosh_of_tendsto_iSup_teacherParisiValue b h hα hQ₀ hQ
  have h2 : h ^ 2 / 2 ≤ h ^ 2 / (2 * b) :=
    div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
  linarith [Real.log_cosh_lt_half_sq hh]

end SpinGlasses
