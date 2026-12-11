/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Density dependence of the auxiliary V-statistics pressure (Talagrand (5.90), (5.92)) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

variable {u : ℝ → ℝ → ℝ} {D : ℝ}

local notation "γ" => gaussianReal 0 1

/-- The selected Gaussian field solves (5.46) and takes values in `[-1, 1]` under the
contraction condition of Lemma 5.4.2. Only boundedness and separate regularity of `u` are needed. -/
theorem fieldFixedPoint_spec (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x))
    (huc : ∀ t, Continuous (u t)) {α : ℝ} (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) (q : ℝ) :
    Measurable (fieldFixedPoint u α q) ∧ (∀ y, |fieldFixedPoint u α q y| ≤ 1) ∧
      ∀ y, fieldFixedPoint u α q y = tiltedFieldOperator γ γ
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u (fieldFixedPoint u α q) y := by
  have hθ : Measurable (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) := by fun_prop
  obtain ⟨f, hf, hfix, -⟩ := exists_tiltedFieldOperator_fixedPoint (μ := γ) (ν := γ)
    hθ hu hum huc hα hαD
  have hex : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y, |f y| ≤ 1) ∧
      ∀ y, f y = tiltedFieldOperator γ γ
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u f y :=
    ⟨f, f.continuous.measurable, fun y =>
      (Real.norm_eq_abs (f y)).symm.trans_le ((f.norm_coe_le_norm y).trans hf), hfix⟩
  simpa only [fieldFixedPoint, dite_eq_left hex] using hex.choose_spec

/-- At fixed `q`, the integrand of (5.90) is `2D`-Lipschitz in the density throughout the
contraction range. The estimate is uniform in `q` and does not use its range `[0, 1]`. -/
theorem abs_sub_log_fieldFixedPoint_partition_le (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    (hβD : 4 * Real.exp 4 * β * D ≤ 1) (q : ℝ) :
    |Epress[u, α, q] - Epress[u, β, q]| ≤ 2 * D * |α - β| := by
  let θ (p : ℝ × ℝ) := √q * p.1 + √(1 - q) * p.2
  have hθ : Measurable θ := by dsimp [θ]; fun_prop
  obtain ⟨hαm, hαb, hαfix⟩ := fieldFixedPoint_spec hu hum huc hα hαD q
  obtain ⟨hβm, hβb, hβfix⟩ := fieldFixedPoint_spec hu hum huc hβ hβD q
  let a (z ξ : ℝ) := fieldFixedPoint u α q (θ (z, ξ))
  let b (z ξ : ℝ) := fieldFixedPoint u β q (θ (z, ξ))
  let L (f : ℝ → ℝ → ℝ) (z : ℝ) := Real.log (∫ ξ, Real.exp (f z ξ) ∂γ)
  have hLi (f : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
      (hb : ∀ z ξ, |f z ξ| ≤ 1) : Integrable (L f) γ :=
    integrable_of_measurable_bound
      (Real.measurable_log.comp hm.exp.stronglyMeasurable.integral_prod_right'.measurable)
      (fun z => abs_log_integral_exp_le_of_ae_abs_le
        (μ := γ) (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all γ (hb z)))
  have hmₐ : Measurable (Function.uncurry a) := hαm.comp hθ
  have hm_b : Measurable (Function.uncurry b) := hβm.comp hθ
  change |(∫ z, L a z ∂γ) - ∫ z, L b z ∂γ| ≤ _
  rw [← integral_sub (hLi a hmₐ fun z ξ => hαb (θ (z, ξ)))
    (hLi b hm_b fun z ξ => hβb (θ (z, ξ)))]
  refine abs_integral_le_of_forall_abs_le γ fun z => ?_
  have hai : Integrable (fun ξ => Real.exp (a z ξ)) γ :=
    integrable_exp_of_ae_le (hmₐ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all γ fun ξ => (le_abs_self _).trans (hαb (θ (z, ξ))))
  have hbi : Integrable (fun ξ => Real.exp (b z ξ)) γ :=
    integrable_exp_of_ae_le (hm_b.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all γ fun ξ => (le_abs_self _).trans (hβb (θ (z, ξ))))
  refine abs_log_integral_exp_sub_le hai hbi (ae_of_all γ fun ξ => ?_)
  have h := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density hθ hu hum hα hαD
    hαm hβm hαb hβb hαfix hβfix (θ (z, ξ))
  exact h.trans_eq (by rw [abs_sub_comm β α]; ring)

/-- The integrand in (5.90) is continuous on every closed density interval contained in the
contraction range. -/
theorem continuousOn_log_fieldFixedPoint_partition (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) {A : ℝ}
    (hAD : 4 * Real.exp 4 * A * D ≤ 1) (q : ℝ) :
    ContinuousOn (fun α => Epress[u, α, q]) (Icc 0 A) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  let K : ℝ≥0 := ⟨2 * D, by positivity⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := K) (s := Icc 0 A) ?_).continuousOn
  intro α hα β hβ
  rw [Real.dist_eq, Real.dist_eq]
  have hsmall {x : ℝ} (hx : x ≤ A) : 4 * Real.exp 4 * x * D ≤ 1 :=
    (show 4 * Real.exp 4 * x * D ≤ 4 * Real.exp 4 * A * D by gcongr).trans hAD
  exact abs_sub_log_fieldFixedPoint_partition_le hu hum huc hα.1 hβ.1
    (hsmall hα.2) (hsmall hβ.2) q

/-- The auxiliary limiting pressure in (5.90) is zero at density zero. -/
theorem Wfun_zero (u : ℝ → ℝ → ℝ) (q : ℝ) : Wfun[u, 0, q] = 0 :=
  intervalIntegral.integral_same

/-- **Talagrand (5.92).** The density derivative at an interior point of the contraction
range is the expected log normalizer of the selected field. -/
theorem hasDerivAt_Wfun_density (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) {A α : ℝ}
    (hAD : 4 * Real.exp 4 * A * D ≤ 1) (hα : α ∈ Ioo 0 A) (q : ℝ) :
    HasDerivAt (fun a => Wfun[u, a, q]) Epress[u, α, q] α := by
  have hc := continuousOn_log_fieldFixedPoint_partition hu hum huc hAD q
  have hmem : Icc (0 : ℝ) A ∈ nhds α := Icc_mem_nhds hα.1 hα.2
  have hcont := (hc α ⟨hα.1.le, hα.2.le⟩).continuousAt hmem
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right hα.2.le)).intervalIntegrable_of_Icc hα.1.le)
    (⟨Icc 0 A, hmem, hc.aestronglyMeasurable measurableSet_Icc⟩) hcont

/-- The error in replacing a density increment of (5.90) by its left-endpoint slope is
quadratic in the step. Both densities can lie on the boundary of the contraction interval. -/
theorem abs_sub_Wfun_sub_mul_le (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) {A α β : ℝ}
    (hAD : 4 * Real.exp 4 * A * D ≤ 1) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ A) (q : ℝ) :
    |Wfun[u, β, q] - Wfun[u, α, q] - (β - α) * Epress[u, α, q]| ≤ 2 * D * (β - α) ^ 2 := by
  let L (x : ℝ) := Epress[u, x, q]
  have hc : ContinuousOn L (Icc 0 A) := continuousOn_log_fieldFixedPoint_partition hu hum huc hAD q
  have hi₀ : IntervalIntegrable L volume 0 α :=
    (hc.mono (Icc_subset_Icc_right (hαβ.trans hβ))).intervalIntegrable_of_Icc hα
  have hi₁ : IntervalIntegrable L volume α β :=
    (hc.mono (Icc_subset_Icc hα hβ)).intervalIntegrable_of_Icc hαβ
  have Δ : (∫ x in (0 : ℝ)..β, L x) - (∫ x in (0 : ℝ)..α, L x) = ∫ x in α..β, L x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁, add_sub_cancel_left]
  change |((∫ x in (0 : ℝ)..β, L x) - ∫ x in (0 : ℝ)..α, L x) -
    (β - α) * L α| ≤ _
  rw [Δ, ← smul_eq_mul, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub hi₁
    intervalIntegrable_const, ← Real.norm_eq_abs]
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hsmall {x : ℝ} (hx : x ≤ A) : 4 * Real.exp 4 * x * D ≤ 1 :=
    (show 4 * Real.exp 4 * x * D ≤ 4 * Real.exp 4 * A * D by gcongr).trans hAD
  calc
    _ ≤ (2 * D * (β - α)) * |β - α| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hαβ] at hx
      rw [Real.norm_eq_abs]
      have hb := abs_sub_log_fieldFixedPoint_partition_le hu hum huc
        (hα.trans hx.1.le) hα (hsmall (hx.2.trans hβ)) (hsmall (hαβ.trans hβ)) q
      rw [abs_of_nonneg (sub_nonneg.2 hx.1.le)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 α) (by positivity))
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.2 hαβ), pow_two, mul_assoc]

/-- `4 e⁴ ≥ 2`: the contraction constant `4 e⁴` of Lemma 5.4.2 is at least `2`. -/
theorem two_le_four_mul_exp_four : (2 : ℝ) ≤ 4 * Real.exp 4 := by
  have := Real.add_one_le_exp (4 : ℝ)
  linarith

/-- The book's `D ≥ 1` and `c₀ α D ≤ 1` with `c₀ ≥ 2` give `α ≤ 2` (even `α ≤ 1 / 2`). This is how
the book's standing hypothesis `D ≥ 1` bounds the density `α`. -/
theorem le_two_of_mul_mul_le_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {c α D : 𝕜} (hc : 2 ≤ c) (hα : 0 ≤ α) (hD : 1 ≤ D) (h : c * (α * D) ≤ 1) : α ≤ 2 := by
  have h1 : α ≤ α * D := le_mul_of_one_le_right hα hD
  have h2 : 2 * (α * D) ≤ c * (α * D) :=
    mul_le_mul_of_nonneg_right hc (hα.trans h1)
  linarith

end SpinGlasses
