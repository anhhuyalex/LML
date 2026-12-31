/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FreeEnergy
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogKernelIntegral
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LipschitzCompBilinProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLog
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.RandomWeightedSum
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoISupBot
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityEmpiricalComparison
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowSumNegativeMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalMeasures
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FreeEnergyTelescoping
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaIntegrateOut
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowRatioLimitLaw

/-!
# The energy limit and the corrected Theorem 7.1.4 (Talagrand, Section 7.6)

The printed formula (7.13) for the free energy of the assignment problem lacks the energy term
(`not_tendsto_freeEnergy_fixedPoint`). `FreeEnergy.lean` reduces the corrected formula to one limit:
`β` times the mean total cost converges at the weight scales `βN` and `β(N + 1)`. This file proves
that limit and the corrected theorem. The proof is in Section 9 of
`docs/SpinGlasses_Talagrand_AssignmentProblem_paper_notes.md`.

Add one independent row `x` of weights `exp (-γ c_j)` to a system with `n` rows and `m` columns,
whose column ratios are `u`. Under the Gibbs measure of the larger system the extra row is sent to
the column `j` with probability `x_j u_j / ∑_l x_l u_l`.

1. **Fixed `u`.** Integrating `x_j` first gives `E[h(x_j) x_j u_j / ∑ x_l u_l] ≈ γ⁻¹ E φ(u_j w)`,
   where `w = 1 / ∑ x_l u_l` and `φ(t) = ∫ y in 0..1, h y * (t / (1 + t y))`.
2. **Fixed `u`.** The mean over the columns of `E φ(u_j w)` is the integral of `φ(x w)` for the
   product of the empirical measure of `u` and the law of `w`. The relation `ν = A(μ)`
   compares it with `∫ φ(x v) dμ dν`.
3. The empirical measure of `u` converges to `μ`, by Theorem 7.5.1 and the deterministic comparison
   of `CavityEmpiricalComparison.lean`.

The weight `h = 1` gives the identity `E log(1 + U V) = β / (1 + α)` for `(U, V)` of law `μ ⊗ ν`.
The weight `h = -log` gives the energy, because `-log(x_j) = γ c_j`.

## Main declarations

* `SpinGlasses.tendsto_mul_integral_sum_colProb`: the limit for a weight `k` that is continuous on
  `(0, 1]` and integrable.
* `SpinGlasses.integral_log_one_add_mul_eq`: `E log(1 + U V) = β / (1 + α)`.
* `SpinGlasses.integral_weightMatrixLaw_sum_embedding_div_eq`, `SpinGlasses.mul_meanCost_succ_eq`:
  the expected Gibbs average of a sum over the rows, and the mean cost, through one extra row.
* `SpinGlasses.tendsto_mul_meanCost`: the energy limit.
* `SpinGlasses.exists_fixedPoint_tendsto_assignment_freeEnergy`: the corrected Theorem 7.1.4. The
  only hypotheses are `α > 0` and `0 < β ≤ β₀(α)`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6, Theorem 7.1.4.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

/-- `extraRowMean[h, a, γ]` is `E ∑_j h(x_j) x_j u_j / ∑_l x_l u_l`, where `u` is the vector of
column ratios of the matrix `a` and `x` is a row of i.i.d. weights at scale `γ`. The number
`x_j u_j / ∑_l x_l u_l` is the Gibbs probability of the column `j` for the row `x` added to `a`. -/
local notation "extraRowMean[" h ", " a ", " γ "]" =>
  ∫ x : _ → ℝ, ∑ j, h (x j) * (x j * colRatio[a](Finset.univ, Finset.univ, j) /
    ∑ l, x l * colRatio[a](Finset.univ, Finset.univ, l)) ∂(Measure.pi fun _ => weightLaw[γ])

/-- The mean over the columns of `E φ(u_j / ∑_l x_l u_l)`. -/
local notation "extraRowAvg[" φ ", " m ", " a ", " γ "]" =>
  ∫ x : Fin m → ℝ, (m : ℝ)⁻¹ * ∑ j, φ (colRatio[a](Finset.univ, Finset.univ, j) *
    (∑ l, x l * colRatio[a](Finset.univ, Finset.univ, l))⁻¹) ∂(Measure.pi fun _ => weightLaw[γ])

/-! ### Estimates for a fixed vector of column ratios -/

section FixedVector

variable {κ : Type*} [Fintype κ] {γ H B : ℝ} {h φ : ℝ → ℝ} {u : κ → ℝ}

/-- **Negative moments of the row sum without one column.** If `0 ≤ u ≤ 1` and `∑ u ≥ 8γ + 1`, then
`W = ∑_{l ≠ j} x_l u_l` is a.s. positive, `E W⁻¹ ≤ 2` and `E W⁻² ≤ 1`. The bounds do not depend on
`γ`, because the sum of the remaining `u_l` is at least `8γ` (Lemma 7.4.8 with `θs = 4`). -/
private theorem ae_pos_and_integral_inv_sum_update_zero_le [DecidableEq κ] (hγ : 1 ≤ γ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 8 * γ + 1 ≤ ∑ l, u l) (j : κ) :
    (∀ᵐ x ∂(Measure.pi fun _ : κ => weightLaw[γ]), 0 < ∑ l, Function.update u j 0 l * x l) ∧
      (Integrable (fun x => (∑ l, Function.update u j 0 l * x l)⁻¹)
          (Measure.pi fun _ : κ => weightLaw[γ]) ∧
        ∫ x, (∑ l, Function.update u j 0 l * x l)⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤ 2) ∧
      (Integrable (fun x => ((∑ l, Function.update u j 0 l * x l) ^ 2)⁻¹)
          (Measure.pi fun _ : κ => weightLaw[γ]) ∧
        ∫ x, ((∑ l, Function.update u j 0 l * x l) ^ 2)⁻¹
          ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤ 1) := by
  let W (x : κ → ℝ) : ℝ := ∑ l, Function.update u j 0 l * x l
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ h => ⟨h.1.le, h.2⟩
  obtain ⟨hv0, hv1, hvs⟩ := update_zero_bounds_and_sum hu0 hu1 hs j
  have hθs : (2 * γ)⁻¹ * (8 * γ) = 4 := by field_simp; norm_num
  have hneg {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) :=
    integral_rpow_neg_sum_mul_pi_le h01 (by positivity)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hv0 hv1 hvs hq
      (by rw [hθs]; linarith)
  have he : exp 1 / 4 ≤ 0.68 := by linarith [exp_one_lt_d9]
  obtain ⟨hpos, hi1, hl1⟩ := hneg one_pos one_le_two
  obtain ⟨-, hi2, hl2⟩ := hneg two_pos le_rfl
  rw [hθs] at hl1 hl2
  simp only [rpow_neg_one, rpow_one] at hi1 hl1
  have hsq (x : κ → ℝ) (hx : 0 < W x) : W x ^ (-2 : ℝ) = (W x ^ 2)⁻¹ := by
    rw [rpow_neg hx.le, rpow_two]
  refine ⟨hpos, ⟨hi1, hl1.trans (by linarith)⟩, hi2.congr (hpos.mono hsq), ?_⟩
  rw [← integral_congr_ae (hpos.mono hsq)]
  refine hl2.trans ?_
  rw [rpow_two]
  nlinarith [exp_pos 1]

/-- Let `W` be a function of a row of i.i.d. weights that does not depend on the weight `x_j`. If
`E W⁻² ≤ 1`, then `E[x_j W⁻²] ≤ 1 / γ`, because `x_j` and `W` are independent. -/
private theorem integrable_and_integral_apply_mul_inv_sq_le [DecidableEq κ] (hγ : 0 < γ) {j : κ}
    {W : (κ → ℝ) → ℝ} (hW : ∀ x t, W (Function.update x j t) = W x)
    (hi : Integrable (fun x => (W x ^ 2)⁻¹) (Measure.pi fun _ : κ => weightLaw[γ]))
    (hle : ∫ x, (W x ^ 2)⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤ 1) :
    Integrable (fun x => x j * (W x ^ 2)⁻¹) (Measure.pi fun _ : κ => weightLaw[γ]) ∧
      ∫ x, x j * (W x ^ 2)⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤ 1 / γ := by
  have hint : Integrable (fun x : κ → ℝ => x j * (W x ^ 2)⁻¹)
      (Measure.pi fun _ : κ => weightLaw[γ]) := by
    refine hi.bdd_mul (c := 1) (measurable_pi_apply j).aestronglyMeasurable ?_
    refine ((Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_map_exp_neg_mul hγ.le)).mono ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  refine ⟨hint, ?_⟩
  rw [integral_pi_mul_of_update_eq (fun _ => weightLaw[γ]) j (fun t => t) fun x t => by rw [hW]]
  exact (mul_le_mul (integral_map_exp_neg_mul_le hγ) hle (integral_nonneg fun x => by positivity)
    (by positivity)).trans_eq (mul_one _)

/-- **Integrating one weight first.** Let `W` be a.s. positive and independent of the weight `x_j`.
Then `E[h(x_j) x_j v / (W + x_j v)]` is the mean of `∫ h(t) t R / (1 + t R)` at `R = v / W`. -/
private theorem integrable_and_integral_mul_div_add_eq [DecidableEq κ] (hγ : 0 ≤ γ)
    (hh : Measurable h) (hB : ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B) {j : κ}
    {W : (κ → ℝ) → ℝ} (hWm : Measurable W) (hW : ∀ x t, W (Function.update x j t) = W x)
    (hpos : ∀ᵐ x ∂(Measure.pi fun _ : κ => weightLaw[γ]), 0 < W x) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun x => ∫ t, h t * (t * (v / W x) / (1 + t * (v / W x))) ∂weightLaw[γ])
        (Measure.pi fun _ : κ => weightLaw[γ]) ∧
      ∫ x, h (x j) * (x j * v / (W x + x j * v)) ∂(Measure.pi fun _ : κ => weightLaw[γ]) =
        ∫ x, (∫ t, h t * (t * (v / W x) / (1 + t * (v / W x))) ∂weightLaw[γ])
          ∂(Measure.pi fun _ : κ => weightLaw[γ]) := by
  let Φ (x : κ → ℝ) (t : ℝ) : ℝ := h t * (t * (v / W x) / (1 + t * (v / W x)))
  have hΦm : Measurable fun p : (κ → ℝ) × ℝ => Φ p.1 p.2 := by fun_prop
  have hB0 : 0 ≤ B := hB.exists.elim fun t ht => (abs_nonneg _).trans ht
  have hlaw : ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B ∧ 0 < t :=
    hB.and ((ae_map_exp_neg_mul hγ).mono fun _ ht => ht.1)
  have hbound {x : κ → ℝ} {t : ℝ} (hx : 0 < W x) (ht : |h t| ≤ B ∧ 0 < t) : ‖Φ x t‖ ≤ B := by
    have hR : 0 ≤ t * (v / W x) := mul_nonneg ht.2.le (div_nonneg hv hx.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hR (by linarith))]
    exact (mul_le_mul ht.1 (div_le_one_of_le₀ (by linarith) (by linarith)) (by positivity)
      hB0).trans_eq (mul_one B)
  have hcoord : ∀ᵐ x ∂(Measure.pi fun _ : κ => weightLaw[γ]), |h (x j)| ≤ B ∧ 0 < x j :=
    (Measure.tendsto_eval_ae_ae (i := j)).eventually (p := fun t => |h t| ≤ B ∧ 0 < t) hlaw
  refine ⟨Integrable.of_bound
    hΦm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B ?_, ?_⟩
  · filter_upwards [hpos] with x hx
    exact (norm_integral_le_of_norm_le_const (hlaw.mono fun t ht => hbound hx ht)).trans_eq
      (by simp)
  · rw [← integral_pi_integrate_out_coordinate (fun _ => weightLaw[γ]) j Φ
      (fun x s t => by simp only [Φ, hW]) (Integrable.of_bound
        (hΦm.comp (measurable_id.prodMk (measurable_pi_apply j))).aestronglyMeasurable B
        (by filter_upwards [hpos, hcoord] with x hx hxj using hbound hx hxj))]
    refine integral_congr_ae ?_
    filter_upwards [hpos, hcoord] with x hx hxj
    have h1 : 0 < W x + x j * v := by linarith [mul_nonneg hxj.2.le hv]
    have h2 : 1 + x j * (v / W x) = (W x + x j * v) / W x := by field_simp
    simp only [Φ, h2]
    field_simp

/-- **The pointwise comparison.** If `γ ∫ h(t) t R / (1 + t R)` is within `H R` of `φ R` for `R ≥ 0`
and `φ` is 1-Lipschitz, then its value at `R = v / W` is within `H / W + x / W²` of
`φ (v / (W + x v))`, for `v ∈ [0, 1]`, `W > 0` and `x ≥ 0`. -/
private theorem abs_mul_integral_sub_comp_inv_add_mul_le (hφ : LipschitzWith 1 φ)
    (hφh : ∀ R, 0 ≤ R →
      |γ * ∫ t, h t * (t * R / (1 + t * R)) ∂weightLaw[γ] - φ R| ≤ H * R)
    {W x v : ℝ} (hW : 0 < W) (hx : 0 ≤ x) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |γ * ∫ t, h t * (t * (v / W) / (1 + t * (v / W))) ∂weightLaw[γ] - φ (v * (W + x * v)⁻¹)| ≤
      H * W⁻¹ + x * (W ^ 2)⁻¹ := by
  have hH : 0 ≤ H := by simpa using (abs_nonneg _).trans (hφh 1 zero_le_one)
  have hxv : 0 ≤ x * v := mul_nonneg hx hv0
  have h1 : |v / W - v * (W + x * v)⁻¹| ≤ x * (W ^ 2)⁻¹ := by
    have he : v / W - v * (W + x * v)⁻¹ = x * v ^ 2 / (W * (W + x * v)) := by
      field_simp; ring
    rw [he, abs_of_nonneg (by positivity), ← div_eq_mul_inv]
    exact div_le_div₀ hx (mul_le_of_le_one_right hx (pow_le_one₀ hv0 hv1)) (by positivity)
      (by nlinarith)
  have h2 : |φ (v / W) - φ (v * (W + x * v)⁻¹)| ≤ |v / W - v * (W + x * v)⁻¹| := by
    simpa [Real.dist_eq] using hφ.dist_le_mul (v / W) (v * (W + x * v)⁻¹)
  calc _ ≤ _ := abs_sub_le _ (φ (v / W)) _
    _ ≤ H * (v / W) + x * (W ^ 2)⁻¹ :=
        add_le_add (hφh _ (div_nonneg hv0 hW.le)) (h2.trans h1)
    _ ≤ H * W⁻¹ + x * (W ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
        exact mul_le_of_le_one_left (inv_nonneg.2 hW.le) hv1

/-- **One column, for a fixed vector `u`.** Let `x` be a row of i.i.d. weights at scale `γ`. The
Gibbs probability of the column `j` is `x_j u_j / ∑ x_l u_l`. If
`γ ∫ h(t) t R / (1 + t R)` is within `H R` of `φ R` for every `R ≥ 0`, and `φ` is 1-Lipschitz, then
`γ E[h(x_j) x_j u_j / ∑ x_l u_l]` is within `2H + 1/γ` of `E φ(u_j / ∑ x_l u_l)`. -/
private theorem abs_mul_integral_colProb_sub_integral_le (hγ : 1 ≤ γ) (hh : Measurable h)
    (hB : ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B) (hφ : LipschitzWith 1 φ)
    (hφh : ∀ R, 0 ≤ R →
      |γ * ∫ t, h t * (t * R / (1 + t * R)) ∂weightLaw[γ] - φ R| ≤ H * R)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 8 * γ + 1 ≤ ∑ l, u l) (j : κ) :
    |γ * ∫ x, h (x j) * (x j * u j / ∑ l, x l * u l) ∂(Measure.pi fun _ : κ => weightLaw[γ]) -
        ∫ x, φ (u j * (∑ l, x l * u l)⁻¹) ∂(Measure.pi fun _ : κ => weightLaw[γ])| ≤
      2 * H + 1 / γ := by
  classical
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hH : 0 ≤ H := by simpa using (abs_nonneg _).trans (hφh 1 zero_le_one)
  set Q := Measure.pi fun _ : κ => weightLaw[γ]
  obtain ⟨hpos, ⟨hi1, hl1⟩, hi2, hl2⟩ :=
    ae_pos_and_integral_inv_sum_update_zero_le hγ hu0 hu1 hs j
  set W := fun x : κ → ℝ => ∑ l, Function.update u j 0 l * x l with hW
  have hWm : Measurable W := by fun_prop
  have hWupd (x : κ → ℝ) (t : ℝ) : W (Function.update x j t) = W x :=
    sum_mul_update_of_eq_zero (by simp) x t
  have hS (x : κ → ℝ) : ∑ l, x l * u l = W x + x j * u j := by
    simp only [hW, sum_update_zero_mul, mul_comm (x _)]; ring
  simp only [hS]
  obtain ⟨hIi, hout⟩ := integrable_and_integral_mul_div_add_eq hγ0.le hh hB hWm hWupd hpos (hu0 j)
  obtain ⟨hi3, hl3⟩ := integrable_and_integral_apply_mul_inv_sq_le hγ0 hWupd hi2 hl2
  have hmaj : Integrable (fun x => H * (W x)⁻¹ + x j * (W x ^ 2)⁻¹) Q := (hi1.const_mul H).add hi3
  have hpt := hpos.and ((Measure.tendsto_eval_ae_ae (i := j)).eventually
    (ae_map_exp_neg_mul hγ0.le)) |>.mono fun x hx =>
      abs_mul_integral_sub_comp_inv_add_mul_le hφ hφh hx.1 hx.2.1.le (hu0 j) (hu1 j)
  have hφm : Measurable fun x : κ → ℝ => φ (u j * (W x + x j * u j)⁻¹) :=
    hφ.continuous.measurable.comp (by fun_prop)
  have hdi := hmaj.mono' ((hIi.const_mul γ).aestronglyMeasurable.sub hφm.aestronglyMeasurable) hpt
  have hφi : Integrable (fun x => φ (u j * (W x + x j * u j)⁻¹)) Q :=
    ((hIi.const_mul γ).sub hdi).congr (ae_of_all _ fun x => sub_sub_cancel _ _)
  rw [hout, ← integral_const_mul, ← integral_sub (hIi.const_mul γ) hφi]
  calc _ ≤ ∫ x, (H * (W x)⁻¹ + x j * (W x ^ 2)⁻¹) ∂Q :=
        abs_integral_le_integral_abs.trans (integral_mono_ae hdi.abs hmaj hpt)
    _ = H * ∫ x, (W x)⁻¹ ∂Q + ∫ x, x j * (W x ^ 2)⁻¹ ∂Q := by
        rw [integral_add (hi1.const_mul H) hi3, integral_const_mul]
    _ ≤ H * 2 + 1 / γ := add_le_add (mul_le_mul_of_nonneg_left hl1 hH) hl3
    _ = _ := by ring

end FixedVector

/-- The mean over the columns of `E φ(u_j S)`, for one random variable `S`, is the integral of
`φ(x w)` for the product of the empirical measure of `u` and the law of `S`. -/
private theorem integral_avg_comp_mul_eq_integral_prod {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {m : ℕ} {φ : ℝ → ℝ}
    (hφ : LipschitzWith 1 φ) {S : Ω → ℝ} (hSm : Measurable S) (hS : Integrable S Q)
    (u : Fin m → ℝ) :
    ∫ x, (m : ℝ)⁻¹ * ∑ j, φ (u j * S x) ∂Q =
      ∫ p, φ (p.1 * p.2) ∂((empiricalFiniteMeasure u : Measure ℝ).prod (Q.map S)) := by
  have hi : Integrable (fun p : ℝ × ℝ => φ (p.1 * p.2))
      ((empiricalFiniteMeasure u : Measure ℝ).prod (Q.map S)) :=
    hφ.integrable_comp_bilin_prod (.mul ℝ ℝ) (integrable_empiricalFiniteMeasure (x := u) _)
      ((integrable_map_measure aestronglyMeasurable_id hSm.aemeasurable).2 hS)
  rw [integral_prod_symm _ hi, integral_map hSm.aemeasurable
    hi.integral_prod_right.aestronglyMeasurable]
  simp only [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin,
      smul_eq_mul]

/-- **Comparison with the limit law, for a fixed vector `u`.** Let `ν = A(μ)`, in the form (7.82),
and let `φ` be 1-Lipschitz. The mean over the columns of `E φ(u_j / ∑ x_l u_l)` is the integral of
`φ(x w)` for the product of the empirical measure of `u` and the law of `w = 1 / ∑ x_l u_l`, because
`w` is the same for every column. Its squared distance from `∫ φ(x v) dμ dν` is at most a
deterministic error plus a constant times `Δ(μ, μ_u)`. -/
private theorem ofReal_sq_integral_avg_comp_mul_inv_sub_le {α α₀ κ β K₁ L₁ L₂ : ℝ}
    (hL₂ : 0 ≤ L₂) (hβ0 : 0 < β) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    {N m : ℕ} (hN : 1 ≤ β * N) (hNm : N ≤ m) (hmN : (m : ℝ) ≤ κ * N) {u : Fin m → ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hmean : α₀ / 4 ≤ (m : ℝ)⁻¹ * ∑ l, u l)
    (hint : Integrable (fun x : Fin m → ℝ => (∑ l, x l * u l)⁻¹)
      (Measure.pi fun _ : Fin m => weightLaw[β * N])) :
    ENNReal.ofReal ((∫ x, (m : ℝ)⁻¹ * ∑ j, φ (u j * (∑ l, x l * u l)⁻¹)
        ∂(Measure.pi fun _ : Fin m => weightLaw[β * N]) -
        ∫ p, φ (p.1 * p.2) ∂(μ.prod ν)) ^ 2) ≤
      ENNReal.ofReal (2 * (K₁ * (1 / (N : ℝ) + |(m : ℝ) / N - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ - (m : ℝ)⁻¹ * ∑ l, u l) ^ 2)) +
        ENNReal.ofReal (2 * (L₂ * β ^ 3) + 2 * (∫ v, ‖v‖ ∂ν) ^ 2) *
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ (empiricalFiniteMeasure u) := by
  have hm : Nonempty (Fin m) := by
    refine Fin.pos_iff_nonempty.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero ?_) hNm)
    rintro rfl
    norm_num at hN
  have hSm : Measurable fun x : Fin m → ℝ => (∑ l, x l * u l)⁻¹ := by fun_prop
  have hη01 : ∀ᵐ x ∂(empiricalFiniteMeasure u : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    ae_empiricalMeasure_mem measurableSet_Icc fun j => ⟨hu0 j, hu1 j⟩
  have hη : Integrable (fun x => x) (empiricalFiniteMeasure u) :=
    Integrable.of_mem_Icc 0 1 aemeasurable_id hη01
  have hη1 : ∫ x, ‖x‖ ∂(empiricalFiniteMeasure u : Measure ℝ) ≤ 1 := by
    simpa [-empiricalFiniteMeasure_toMeasure] using
      integral_mono_ae hη.norm (integrable_const 1) (hη01.mono fun x hx => by
      exact (Real.norm_of_nonneg hx.1).trans_le hx.2)
  have hmain := ofReal_sq_integral_comp_bilin_prod_sub_le hφ (.mul ℝ ℝ) hμ hν hη
    ((integrable_map_measure aestronglyMeasurable_id hSm.aemeasurable).2 hint)
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNNNorm_mul, one_mul] at hmain
  have hAu := hA hN hNm hmN hu0 hu1 hmean
  set d := K₁ * (1 / (N : ℝ) + |(m : ℝ) / N - (1 + α)|) +
    L₁ * β ^ 2 * (∫ x, x ∂μ - (m : ℝ)⁻¹ * ∑ l, u l) ^ 2
  clear_value d
  have hν0 : 0 ≤ ∫ v, ‖v‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  rw [integral_avg_comp_mul_eq_integral_prod hφ hSm hint u]
  calc _ ≤ 2 * 1 * (ENNReal.ofReal d + ENNReal.ofReal (L₂ * β ^ 3) *
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ (empiricalFiniteMeasure u)) +
        2 * ENNReal.ofReal ((∫ v, ‖v‖ ∂ν) ^ 2) *
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ (empiricalFiniteMeasure u) := by
        refine hmain.trans ?_
        rw [ENNReal.ofReal_pow hν0]
        gcongr
        · exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 hη1)
        · exact le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- **The mean over the columns, for a fixed vector `u`**: the average over `j` of
`abs_mul_integral_colProb_sub_integral_le`. -/
private theorem abs_div_mul_integral_sum_colProb_sub_integral_avg_le {m : ℕ} {γ H B : ℝ}
    (hγ : 1 ≤ γ) {h φ : ℝ → ℝ} (hh : Measurable h) (hB : ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B)
    (hφ : LipschitzWith 1 φ)
    (hφh : ∀ R, 0 ≤ R →
      |γ * ∫ t, h t * (t * R / (1 + t * R)) ∂weightLaw[γ] - φ R| ≤ H * R)
    {u : Fin m → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 8 * γ + 1 ≤ ∑ l, u l) :
    |γ / m * ∫ x, ∑ j, h (x j) * (x j * u j / ∑ l, x l * u l)
          ∂(Measure.pi fun _ : Fin m => weightLaw[γ]) -
        ∫ x, (m : ℝ)⁻¹ * ∑ j, φ (u j * (∑ l, x l * u l)⁻¹)
          ∂(Measure.pi fun _ : Fin m => weightLaw[γ])| ≤ 2 * H + 1 / γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hH : 0 ≤ H := by simpa using (abs_nonneg _).trans (hφh 1 zero_le_one)
  set Q := Measure.pi fun _ : Fin m => weightLaw[γ]
  have h01 : ∀ᵐ x ∂Q, ∀ k, x k ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_all_iff.2 fun _ => Measure.tendsto_eval_ae_ae.eventually (ae_map_exp_neg_mul hγ0.le)
  have hB0 : 0 ≤ B := by
    obtain ⟨t, ht⟩ := hB.exists
    exact (abs_nonneg _).trans ht
  have hi1 (j : Fin m) : Integrable (fun x => h (x j) * (x j * u j / ∑ l, x l * u l)) Q := by
    refine Integrable.of_bound (by fun_prop) B ?_
    filter_upwards [h01, (Measure.tendsto_eval_ae_ae (i := j)).eventually
      (p := fun t => |h t| ≤ B) hB] with x hx hb
    have h0 (l : Fin m) : 0 ≤ x l * u l := mul_nonneg (hx l).1.le (hu0 l)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul hb ?_ (abs_nonneg _) hB0).trans_eq (mul_one B)
    rw [abs_of_nonneg (div_nonneg (h0 j) (Finset.sum_nonneg fun l _ => h0 l))]
    exact div_le_one_of_le₀ (Finset.single_le_sum (fun l _ => h0 l) (Finset.mem_univ j))
      (Finset.sum_nonneg fun l _ => h0 l)
  have hi2 (j : Fin m) : Integrable (fun x => φ (u j * (∑ l, x l * u l)⁻¹)) Q := by
    refine ((integrable_const |φ 0|).add ((ae_pos_and_integrable_inv_sum_mul_weightLaw hγ hu0 hu1
      (show (2 : ℝ) < 8 by norm_num) (by linarith)).2.norm)).mono'
      (hφ.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h1 := hφ.dist_le_mul (u j * (∑ l, x l * u l)⁻¹) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, abs_mul,
      abs_of_nonneg (hu0 j)] at h1
    have h2 := h1.trans (mul_le_of_le_one_left (abs_nonneg _) (hu1 j))
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (φ (u j * (∑ l, x l * u l)⁻¹)) (φ 0)]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [Nat.cast_zero, div_zero, zero_mul, inv_zero, integral_zero, sub_zero, abs_zero]
    positivity
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have havg : γ / m * ∫ x, ∑ j, h (x j) * (x j * u j / ∑ l, x l * u l) ∂Q -
        ∫ x, (m : ℝ)⁻¹ * ∑ j, φ (u j * (∑ l, x l * u l)⁻¹) ∂Q =
      (m : ℝ)⁻¹ * ∑ j, (γ * ∫ x, h (x j) * (x j * u j / ∑ l, x l * u l) ∂Q -
        ∫ x, φ (u j * (∑ l, x l * u l)⁻¹) ∂Q) := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hi1 j,
      integral_finsetSum _ fun j _ => hi2 j]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [havg, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hm0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    abs_mul_integral_colProb_sub_integral_le hγ hh hB hφ hφh hu0 hu1 hs j).trans_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Sizes of the systems -/

/-- The ratios of the sizes: `m = ⌊(n + 1)(1 + α)⌋` columns, `n` rows, weight scale `β(n + r)`. -/
private theorem tendsto_cavity_size_ratios {α : ℝ} (hα : 0 < α) (β : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ => (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) / ((n + r : ℕ) : ℝ)) atTop
        (𝓝 (1 + α)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) / ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) atTop (𝓝 (1 + α)⁻¹) ∧
      Tendsto (fun n : ℕ => β * ((n + r : ℕ) : ℝ) / ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) atTop
        (𝓝 (β / (1 + α))) := by
  have hdiv (s t : ℕ) : Tendsto (fun n : ℕ => ((n + s : ℕ) : ℝ) / ((n + t : ℕ) : ℝ)) atTop
      (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (s : ℝ) t 1 one_ne_zero
  have hM : Tendsto (fun n : ℕ => (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (1 + α)) :=
    (tendsto_natFloor_natCast_mul_div (by positivity : (0 : ℝ) ≤ 1 + α)).comp
      (tendsto_add_atTop_nat 1)
  have hMr (s : ℕ) : Tendsto (fun n : ℕ =>
      (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) / ((n + s : ℕ) : ℝ)) atTop (𝓝 (1 + α)) := by
    have h := hM.mul (hdiv 1 s)
    rw [mul_one] at h
    exact h.congr fun n => div_mul_div_cancel₀ (by positivity)
  have hinv (s : ℕ) : Tendsto (fun n : ℕ =>
      ((n + s : ℕ) : ℝ) / ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) atTop (𝓝 (1 + α)⁻¹) :=
    ((hMr s).inv₀ (by positivity)).congr fun n => inv_div _ _
  refine ⟨hMr r, by simpa using hinv 0, ?_⟩
  simpa only [mul_div_assoc, div_eq_mul_inv β] using (hinv r).const_mul β

/-- For large `n`, a system with `n` rows, `m = ⌊(n + 1)(1 + α)⌋` columns and weight scale
`β(n + r)` satisfies the conditions of the two comparisons for a fixed vector. -/
private theorem eventually_cavity_sizes {α β : ℝ} (hβ0 : 0 < β) (hβ : β < α / 8)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ β * ((n + r : ℕ) : ℝ) ∧ n + r ≤ ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ ∧
      (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) ≤ (1 + α) * ((n + r : ℕ) : ℝ) ∧
      8 * (β * ((n + r : ℕ) : ℝ)) + 1 ≤ ((⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - n : ℕ) : ℝ) ∧
      min α 1 / 4 ≤ (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ)⁻¹ *
        ((⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - n : ℕ) : ℝ) := by
  have hα : 0 < α := by linarith
  have hmean : min α 1 / 4 < 1 - (1 + α)⁻¹ := by
    rw [show 1 - (1 + α)⁻¹ = α / (1 + α) by field_simp; ring]
    exact min_one_div_four_lt_div_one_add hα
  have hlin {c : ℝ} (hc : 0 < c) (d : ℝ) : ∀ᶠ n : ℕ in atTop, d ≤ c * n :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc).eventually_ge_atTop d
  filter_upwards [hlin hβ0 1, hlin hα (r + 1), hlin (show 0 < α - 8 * β by linarith)
    (8 * β * r + 2), ((tendsto_cavity_size_ratios hα β r).2.1.const_sub 1).eventually_const_le
      hmean] with n h1 h2 h3 h4
  set m := ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hle : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 + α) := Nat.floor_le (by positivity)
  have hlt : ((n + 1 : ℕ) : ℝ) * (1 + α) < m + 1 := Nat.lt_floor_add_one _
  push_cast at hle hlt
  have hnr : n + r ≤ m := Nat.le_floor (by push_cast; nlinarith)
  have hm0 : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hsub : ((m - n : ℕ) : ℝ) = m - n := Nat.cast_sub (by omega)
  refine ⟨by push_cast; nlinarith, hnr, by push_cast; nlinarith, ?_, ?_⟩
  · rw [hsub]; push_cast; nlinarith
  · rw [hsub, mul_sub, inv_mul_cancel₀ hm0.ne', ← div_eq_inv_mul]; exact h4

/-! ### The limit for one extra row -/

/-- The column ratios of an `n × m` matrix of positive weights lie in `[0, 1]`, and their sum is
`m - n` (7.26). -/
private theorem colRatio_univ_mem_Icc_and_sum {n m : ℕ} (hnm : n ≤ m) {a : Fin n → Fin m → ℝ}
    (ha : ∀ i j, 0 < a i j) :
    0 ≤ (fun j => colRatio[a](Finset.univ, Finset.univ, j)) ∧
      (fun j => colRatio[a](Finset.univ, Finset.univ, j)) ≤ 1 ∧
      ∑ j, colRatio[a](Finset.univ, Finset.univ, j) = ((m - n : ℕ) : ℝ) := by
  refine ⟨fun j => (colRatio_mem_Icc ha _ _ j).1, fun j => (colRatio_mem_Icc ha _ _ j).2, ?_⟩
  simpa using sum_colRatio (S := Finset.univ) (T := Finset.univ) ha (by simpa using hnm)

/-- The sum `∑_j h(x_j) x_j u_j / ∑_l x_l u_l` is integrable over the row `x` and the matrix: it is
a.s. a weighted average of the bounded numbers `h(x_j)`. -/
private theorem integrable_sum_mul_colProb {n m : ℕ} (hnm : n ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) {h : ℝ → ℝ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B) :
    Integrable (fun p : (Fin m → ℝ) × (Fin n → Fin m → ℝ) =>
        ∑ j, h (p.1 j) * (p.1 j * colRatio[p.2](Finset.univ, Finset.univ, j) /
          ∑ l, p.1 l * colRatio[p.2](Finset.univ, Finset.univ, l)))
      ((Measure.pi fun _ : Fin m => weightLaw[γ]).prod weightMatrixLaw[Fin n, Fin m, γ]) := by
  have hlaw := ae_map_exp_neg_mul hγ
  have hB0 : 0 ≤ B := hB.exists.elim fun t ht => (abs_nonneg _).trans ht
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => weightLaw[γ]), ∀ j, |h (x j)| ≤ B ∧ 0 ≤ x j :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (i := j)).eventually
      (p := fun t => |h t| ≤ B ∧ 0 ≤ t) (hB.and (hlaw.mono fun _ ht => ht.1.le))
  have h2 : ∀ᵐ a ∂weightMatrixLaw[Fin n, Fin m, γ], ∀ i j, 0 < a i j :=
    ae_forall_forall_pi_pi (hlaw.mono fun _ ht => ht.1)
  refine Integrable.of_bound (by fun_prop) B ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with p hp hp'
  simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm] using
    Weights.norm_normalized_weighted_sum_le
      (w := fun j => p.1 j * colRatio[p.2](Finset.univ, Finset.univ, j)) (z := fun j => h (p.1 j))
      hB0 (fun j => mul_nonneg (hp j).2 ((colRatio_univ_mem_Icc_and_sum hnm hp').1 j))
      (fun j => (hp j).1)

/-- The mean over the columns is a measurable function of the matrix. -/
private theorem measurable_extraRowAvg {n m : ℕ} {γ : ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun a : Fin n → Fin m → ℝ => extraRowAvg[φ, m, a, γ] := by
  exact (Measurable.stronglyMeasurable (f := fun p : (Fin n → Fin m → ℝ) × (Fin m → ℝ) =>
    (m : ℝ)⁻¹ * ∑ j, φ (colRatio[p.1](Finset.univ, Finset.univ, j) *
      (∑ l, p.2 l * colRatio[p.1](Finset.univ, Finset.univ, l))⁻¹))
    (by fun_prop)).integral_prod_right'.measurable

/-- **One system size.** The comparison for a fixed vector, integrated over the matrix. -/
private theorem abs_mul_integral_extraRowMean_sub_le {n m : ℕ} (hnm : n ≤ m) {γ H : ℝ} (hγ : 1 ≤ γ)
    (hs : 8 * γ + 1 ≤ ((m - n : ℕ) : ℝ)) {h φ : ℝ → ℝ} (hh : Measurable h)
    (hB : ∃ B, ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B) (hφ : LipschitzWith 1 φ)
    (hφh : ∀ R, 0 ≤ R →
      |γ * ∫ t, h t * (t * R / (1 + t * R)) ∂weightLaw[γ] - φ R| ≤ H * R) (I : ℝ) :
    ‖γ / m * (∫ a, extraRowMean[h, a, γ] ∂weightMatrixLaw[Fin n, Fin m, γ]) - I -
      ∫ a, (extraRowAvg[φ, m, a, γ] - I) ∂weightMatrixLaw[Fin n, Fin m, γ]‖ ≤ 2 * H + 1 / γ := by
  obtain ⟨B, hB⟩ := hB
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  set P := weightMatrixLaw[Fin n, Fin m, γ]
  have hpos : ∀ᵐ a ∂P, ∀ i j, 0 < a i j :=
    ae_forall_forall_pi_pi ((ae_map_exp_neg_mul hγ0).mono fun _ ht => ht.1)
  have hcmp : ∀ᵐ a ∂P, |γ / m * extraRowMean[h, a, γ] - extraRowAvg[φ, m, a, γ]| ≤
      2 * H + 1 / γ := by
    filter_upwards [hpos] with a ha
    obtain ⟨hu0, hu1, hus⟩ := colRatio_univ_mem_Icc_and_sum hnm ha
    exact abs_div_mul_integral_sum_colProb_sub_integral_avg_le hγ hh hB hφ hφh hu0 hu1
      (by rw [hus]; exact hs)
  have hFi : Integrable (fun a => γ / m * extraRowMean[h, a, γ]) P :=
    (integrable_sum_mul_colProb hnm hγ0 hh hB).integral_prod_right.const_mul _
  have hdi : Integrable (fun a => γ / m * extraRowMean[h, a, γ] - extraRowAvg[φ, m, a, γ]) P :=
    Integrable.of_bound (hFi.aestronglyMeasurable.sub
      (measurable_extraRowAvg hφ.continuous.measurable).aestronglyMeasurable) _ hcmp
  have hXi : Integrable (fun a => extraRowAvg[φ, m, a, γ]) P :=
    (hFi.sub hdi).congr (ae_of_all _ fun a => sub_sub_cancel _ _)
  have heq : γ / m * (∫ a, extraRowMean[h, a, γ] ∂P) - I - ∫ a, (extraRowAvg[φ, m, a, γ] - I) ∂P =
      ∫ a, (γ / m * extraRowMean[h, a, γ] - extraRowAvg[φ, m, a, γ]) ∂P := by
    rw [integral_sub hXi (integrable_const I), integral_sub hFi hXi, integral_const_mul]
    simp
  rw [heq]
  refine (norm_integral_le_of_norm_le_const (μ := P) (C := 2 * H + 1 / γ) ?_).trans_eq (by simp)
  exact hcmp

section Limit

variable {α β K₁ L₁ L₂ : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {r : ℕ}

/-- The deterministic error in the comparison with the limit law tends to `0`: the mean of the
column ratios is `(m - n) / m → α / (1 + α)`. -/
private theorem tendsto_cavity_comparison_error (hα : 0 < α) (K₁ L₁ β : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ => 2 * (K₁ * (1 / ((n + r : ℕ) : ℝ) +
        |(⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) / ((n + r : ℕ) : ℝ) - (1 + α)|) +
      L₁ * β ^ 2 * (α / (1 + α) - (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ)⁻¹ *
        ((⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - n : ℕ) : ℝ)) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨r1, r2, -⟩ := tendsto_cavity_size_ratios hα β r
  have e1 : Tendsto (fun n : ℕ => 1 / ((n + r : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat r)
  have e2 := (r1.sub_const (1 + α)).abs
  rw [sub_self, abs_zero] at e2
  have e3 : Tendsto (fun n : ℕ => α / (1 + α) - (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ)⁻¹ *
      ((⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (r2.const_sub 1).const_sub (α / (1 + α))
    rw [show α / (1 + α) - (1 - (1 + α)⁻¹) = 0 by field_simp; ring] at h
    refine h.congr fun n => ?_
    have hn : n + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ :=
      Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
    have hm : (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) ≠ 0 := by
      exact_mod_cast (show ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ ≠ 0 by omega)
    rw [Nat.cast_sub (by omega), mul_sub, inv_mul_cancel₀ hm, div_eq_inv_mul (n : ℝ)]
  have h := (((e1.add e2).const_mul K₁).add ((e3.pow 2).const_mul (L₁ * β ^ 2))).const_mul 2
  simpa only [add_zero, mul_zero, zero_pow two_ne_zero] using h

/-- **The limit of the empirical measures of the column ratios.** If the empirical measures of the
column ratios of the `n × m` system converge to `μ` in `Δ`, in mean, then `μ` is carried by `[0, 1]`
and has the mean `lim (m - n) / m = α / (1 + α)`. -/
private theorem measure_Icc_eq_one_and_integral_eq_of_tendsto (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0)) : μ (Set.Icc 0 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) := by
  have hn (n : ℕ) : n + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hne (n : ℕ) : Nonempty (Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) :=
    Fin.pos_iff_nonempty.1 (n.succ_pos.trans_le (hn n))
  choose a ha hle using fun n : ℕ => exists_and_le_lintegral_add
    (ae_forall_forall_pos_weightMatrixLaw (ι := Fin n)
      (κ := Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) (show 0 ≤ β * ((n + r : ℕ) : ℝ) by positivity))
    (fun a => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ colRatioEmpirical[a])
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  have hlim : Tendsto (fun n => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      colRatioEmpirical[a n] μ) atTop (𝓝 0) := by
    simp only [transportCost_edist_sq_comm _ μ]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    simpa using hΔ.add ENNReal.tendsto_inv_nat_nhds_zero
  have h01 (n : ℕ) : colRatioEmpirical[a n] (Set.Icc 0 1) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).1
      (ae_empiricalMeasure_mem measurableSet_Icc fun j => colRatio_mem_Icc (ha n) _ _ j)
  have hμ := measure_eq_one_of_tendsto_transportCost_edist_sq hlim isClosed_Icc
    (Eventually.of_forall h01)
  refine ⟨hμ, tendsto_nhds_unique (tendsto_integral_of_tendsto_transportCost_edist_sq hlim
    LipschitzWith.id (fun n => integrable_id_of_measure_Icc (h01 n))
    (integrable_id_of_measure_Icc hμ)) ?_⟩
  have h := (tendsto_cavity_size_ratios hα β r).2.1.const_sub 1
  rw [show 1 - (1 + α)⁻¹ = α / (1 + α) by field_simp; ring] at h
  refine h.congr fun n => ?_
  have hm : (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (n.succ_pos.trans_le (hn n)).ne'
  rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    (colRatio_univ_mem_Icc_and_sum (by linarith [hn n]) (ha n)).2.2,
    Nat.cast_sub (by linarith [hn n])]
  simp only [Fintype.card_fin, smul_eq_mul]
  field_simp

/-- **The mean over the columns converges.** The squared distance of `E φ(u_j / ∑_l x_l u_l)`,
averaged over `j`, from `∫ φ(x v) dμ dν` is at most a deterministic error plus a constant
times `Δ(μ, μ_u)`. Both tend to `0` in mean. -/
private theorem tendsto_integral_extraRowAvg_sub (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (hr : 1 ≤ r)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0)) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    Tendsto (fun n : ℕ => ∫ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        (extraRowAvg[φ, ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, a, β * ((n + r : ℕ) : ℝ)] -
          ∫ p, φ (p.1 * p.2) ∂(μ.prod ν))
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  obtain ⟨hμs, hμm⟩ := measure_Icc_eq_one_and_integral_eq_of_tendsto hα hβ0.le hΔ
  obtain ⟨-, hν, -⟩ := ae_pos_and_integrable_of_isRowRatioLimitLaw hβ0 (by linarith)
    (min_one_div_four_lt_div_one_add hα) le_rfl hμs hμm hA
  have hA' : IsRowRatioLimitLaw α (min α 1) (1 + α) β (max K₁ 0) (max L₁ 0) (max L₂ 0) μ ν :=
    hA.mono hβ0.le (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  refine tendsto_integral_zero_of_lintegral_ofReal_sq (fun n =>
    ((measurable_extraRowAvg hφ.continuous.measurable).sub_const _).aemeasurable) ?_
  have hlim := (ENNReal.tendsto_ofReal (tendsto_cavity_comparison_error hα (max K₁ 0) (max L₁ 0) β
      r)).add
    (ENNReal.Tendsto.const_mul hΔ (Or.inr (ENNReal.ofReal_ne_top
      (r := 2 * (max L₂ 0 * β ^ 3) + 2 * (∫ v, ‖v‖ ∂ν) ^ 2))))
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_cavity_sizes hβ0 hβ hr] with n ⟨h1, h2, h3, h4, h5⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc (c : ℝ≥0∞) : c = ∫⁻ _, c ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
      β * ((n + r : ℕ) : ℝ)] := by simp
  rw [hc (ENNReal.ofReal _), ← lintegral_add_left measurable_const]
  have hpos : ∀ᵐ a ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
      β * ((n + r : ℕ) : ℝ)], ∀ i j, 0 < a i j :=
    ae_forall_forall_pi_pi ((ae_map_exp_neg_mul (zero_le_one.trans h1)).mono fun _ ht => ht.1)
  refine lintegral_mono_ae (hpos.mono fun a ha => ?_)
  obtain ⟨hu0, hu1, hus⟩ := colRatio_univ_mem_Icc_and_sum (by omega) ha
  have hint := (ae_pos_and_integrable_inv_sum_mul_weightLaw h1 hu0 hu1
    (show (2 : ℝ) < 8 by norm_num) (by rw [hus]; linarith)).2
  have := ofReal_sq_integral_avg_comp_mul_inv_sub_le (le_max_right _ _) hβ0
    (integrable_id_of_measure_Icc hμs) hν hA' hφ h1 h2 h3 hu0 hu1
    (by rw [hus]; exact h5) hint
  rwa [hus, hμm] at this

/-- **The limit for a 1-Lipschitz function.** Let `(μ, ν)` satisfy `ν = A(μ)`, and let the empirical
measures of the column ratios of the `n × m` system converge to `μ` in `Δ`, in mean. Add one
independent row `x` of weights. If `γ ∫ h(t) t R / (1 + t R)` is within `H(γ) R` of `φ R` and
`H(γ) → 0`, then `(γ / m) E[∑_j h(x_j) x_j u_j / ∑_l x_l u_l] → ∫ φ(x v) dμ dν`. -/
private theorem tendsto_mul_integral_sum_colProb_of_lipschitz (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (hr : 1 ≤ r)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0)) {h φ H : ℝ → ℝ} (hh : Measurable h)
    (hB : ∀ γ, 1 ≤ γ → ∃ B, ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B) (hφ : LipschitzWith 1 φ)
    (hH : Tendsto H atTop (𝓝 0))
    (hφh : ∀ γ, 1 ≤ γ → ∀ R, 0 ≤ R →
      |γ * ∫ t, h t * (t * R / (1 + t * R)) ∂weightLaw[γ] - φ R| ≤ H γ * R) :
    Tendsto (fun n : ℕ => β * ((n + r : ℕ) : ℝ) / ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ *
        ∫ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
          extraRowMean[h, a, β * ((n + r : ℕ) : ℝ)]
          ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 (∫ p, φ (p.1 * p.2) ∂(μ.prod ν))) := by
  have hγ : Tendsto (fun n : ℕ => β * ((n + r : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat r)).const_mul_atTop hβ0
  have herr := ((hH.comp hγ).const_mul 2).add
    (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hγ)
  rw [mul_zero, add_zero] at herr
  have hdiff := squeeze_zero_norm' ((eventually_cavity_sizes hβ0 hβ hr).mono
    fun n ⟨h1, h2, _, h4, _⟩ => abs_mul_integral_extraRowMean_sub_le (by omega) h1 h4 hh (hB _ h1)
      hφ (hφh _ h1) (∫ p, φ (p.1 * p.2) ∂(μ.prod ν))) herr
  have h := (hdiff.add (tendsto_integral_extraRowAvg_sub hβ0 hβ hA hr hΔ hφ)).add_const
    (∫ p, φ (p.1 * p.2) ∂(μ.prod ν))
  simpa only [sub_add_cancel, add_zero, zero_add] using h

end Limit

/-! ### The expected Gibbs average of a sum over the rows -/

/-- **A function of the column of one row.** The sum over the injections `σ` of the weight of `σ`
times `g(σ(i))` is `∑_j g(j) a(i, j) Z(a'; j removed)`, where `a'` is the matrix without row `i`. -/
theorem sum_embedding_prod_mul_apply_eq {n m : ℕ} (a : Fin (n + 1) → Fin m → ℝ) (i : Fin (n + 1))
    (g : Fin m → ℝ) :
    ∑ σ : Fin (n + 1) ↪ Fin m, (∏ k, a k (σ k)) * g (σ i) =
      ∑ j, g j * (a i j * Z[fun k => a (i.succAbove k)](Finset.univ, Finset.univ.erase j)) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Fin (n + 1) ↪ Fin m => σ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ σ : Fin (n + 1) ↪ Fin m with σ i = j, (∏ k, a k (σ k)) * g (σ i) =
      g j * ∑ σ : Fin (n + 1) ↪ Fin m with σ i = j, ∏ k, a k (σ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.1 hσ).2, mul_comm]
  rw [h1, Fintype.sum_embedding_apply_eq]
  congr 2
  exact (Fintype.sum_embedding_congr
    (a := fun (x : {x // x ∈ (Finset.univ : Finset (Fin n))})
      (y : {y // y ∈ (Finset.univ : Finset (Fin m)).erase j}) => a (i.succAbove x.val) y.val)
    (b := fun (x : {x // x ≠ i}) (y : {y // y ≠ j}) => a x.val y.val)
    ((Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x).trans (finSuccAboveEquiv i))
    (Equiv.subtypeEquivRight fun y => by simp) fun _ _ => rfl).symm

/-- **The Gibbs average of a function of one row.** The Gibbs probability that row `i` is sent to
the column `j` is `a(i, j) u_j / ∑_l a(i, l) u_l`, where `u` is the vector of column ratios of the
matrix without row `i`. -/
theorem sum_embedding_prod_mul_apply_div_eq {n m : ℕ} (hnm : n ≤ m) {a : Fin (n + 1) → Fin m → ℝ}
    (ha : ∀ i j, 0 < a i j) (i : Fin (n + 1)) (g : Fin m → ℝ) :
    (∑ σ : Fin (n + 1) ↪ Fin m, (∏ k, a k (σ k)) * g (σ i)) /
        ∑ σ : Fin (n + 1) ↪ Fin m, ∏ k, a k (σ k) =
      ∑ j, g j * (a i j * colRatio[fun k => a (i.succAbove k)](Finset.univ, Finset.univ, j) /
        ∑ l, a i l * colRatio[fun k => a (i.succAbove k)](Finset.univ, Finset.univ, l)) := by
  have hZ : Z[fun k => a (i.succAbove k)]((Finset.univ : Finset (Fin n)),
      (Finset.univ : Finset (Fin m))) ≠ 0 :=
    (Finset.embeddingSum_pos (a := fun k => a (i.succAbove k)) (S := Finset.univ)
      (T := Finset.univ) (fun x _ y _ => ha _ y) (by simpa using hnm)).ne'
  have h1 : ∑ σ : Fin (n + 1) ↪ Fin m, ∏ k, a k (σ k) =
      ∑ j, a i j * Z[fun k => a (i.succAbove k)](Finset.univ, Finset.univ.erase j) := by
    simpa using sum_embedding_prod_mul_apply_eq a i fun _ => 1
  have h2 : ∑ l, a i l * colRatio[fun k => a (i.succAbove k)](Finset.univ, Finset.univ, l) =
      (∑ l, a i l * Z[fun k => a (i.succAbove k)](Finset.univ, Finset.univ.erase l)) /
        Z[fun k => a (i.succAbove k)](Finset.univ, Finset.univ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => (mul_div_assoc _ _ _).symm
  rw [h1, sum_embedding_prod_mul_apply_eq, Finset.sum_div, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_div_assoc (a i j), div_div_div_cancel_right₀ hZ, mul_div_assoc]

/-- **The expected Gibbs average of a sum over the rows.** For `n + 1` rows and `m ≥ n` columns, the
expected Gibbs average of `∑_i h(a(i, σ(i)))` is `n + 1` times the same average for one row, written
with the column ratios `u` of an independent system with `n` rows. Each row gives the same value,
because a row and the matrix of the other rows have the same joint law for every row. -/
theorem integral_weightMatrixLaw_sum_embedding_div_eq {n m : ℕ} (hnm : n ≤ m) {γ : ℝ}
    (hγ : 0 ≤ γ) {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ᵐ t ∂weightLaw[γ], |h t| ≤ B) :
    ∫ a : Fin (n + 1) → Fin m → ℝ,
        (∑ σ : Fin (n + 1) ↪ Fin m, (∏ i, a i (σ i)) * ∑ i, h (a i (σ i))) /
          ∑ σ : Fin (n + 1) ↪ Fin m, ∏ i, a i (σ i) ∂weightMatrixLaw[Fin (n + 1), Fin m, γ] =
      ((n + 1 : ℕ) : ℝ) *
        ∫ a : Fin n → Fin m → ℝ, extraRowMean[h, a, γ] ∂weightMatrixLaw[Fin n, Fin m, γ] := by
  let Φ (p : (Fin m → ℝ) × (Fin n → Fin m → ℝ)) : ℝ :=
    ∑ j, h (p.1 j) * (p.1 j * colRatio[p.2](Finset.univ, Finset.univ, j) /
      ∑ l, p.1 l * colRatio[p.2](Finset.univ, Finset.univ, l))
  have hpos : ∀ᵐ a ∂weightMatrixLaw[Fin (n + 1), Fin m, γ], ∀ i j, 0 < a i j :=
    ae_forall_forall_pi_pi ((ae_map_exp_neg_mul hγ).mono fun _ ht => ht.1)
  have hΦi := integrable_sum_mul_colProb hnm hγ hh hB
  have hmp (i : Fin (n + 1)) := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => Measure.pi fun _ : Fin m => weightLaw[γ]) i
  have hrow (i : Fin (n + 1)) :
      ∫ a : Fin (n + 1) → Fin m → ℝ, Φ (a i, fun k => a (i.succAbove k))
        ∂weightMatrixLaw[Fin (n + 1), Fin m, γ] =
      ∫ a : Fin n → Fin m → ℝ, extraRowMean[h, a, γ] ∂weightMatrixLaw[Fin n, Fin m, γ] :=
    ((hmp i).integral_comp' Φ).trans (integral_prod_symm _ hΦi)
  calc _ = ∫ a : Fin (n + 1) → Fin m → ℝ, ∑ i, Φ (a i, fun k => a (i.succAbove k))
        ∂weightMatrixLaw[Fin (n + 1), Fin m, γ] := by
        refine integral_congr_ae (hpos.mono fun a ha => ?_)
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ =>
          sum_embedding_prod_mul_apply_div_eq hnm ha i fun j => h (a i j)
    _ = ∑ i : Fin (n + 1), ∫ a : Fin (n + 1) → Fin m → ℝ, Φ (a i, fun k => a (i.succAbove k))
          ∂weightMatrixLaw[Fin (n + 1), Fin m, γ] :=
        integral_finsetSum _ fun i _ => (hmp i).integrable_comp_of_integrable hΦi
    _ = _ := by
        simp_rw [hrow]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The mean cost and one extra row.** `γ` times the mean total cost of a system with `n + 1` rows
is `n + 1` times `E[∑_j -log(x_j) x_j u_j / ∑_l x_l u_l]`, where `u` is the vector of column
ratios of a system with `n` rows and `x` is an independent row. Here `-log(x_j) = γ c_j`. -/
theorem mul_meanCost_succ_eq {n m : ℕ} (hnm : n ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    γ * meanCost[n + 1, m, γ] =
      ((n + 1 : ℕ) : ℝ) * ∫ a : Fin n → Fin m → ℝ, extraRowMean[fun t => -log t, a, γ]
        ∂weightMatrixLaw[Fin n, Fin m, γ] := by
  have hB : ∀ᵐ t ∂weightLaw[γ], |-log t| ≤ γ := by
    refine (ae_map_exp_neg_mul_mem_Icc hγ).mono fun t ht => ?_
    have h0 := (exp_pos _).trans_le ht.1
    rw [abs_neg, abs_of_nonpos (log_nonpos h0.le ht.2), neg_le]
    exact (le_log_iff_exp_le h0).2 ht.1
  have hm : Measurable fun a : Fin (n + 1) → Fin m → ℝ =>
      (∑ σ : Fin (n + 1) ↪ Fin m, (∏ i, a i (σ i)) * ∑ i, -log (a i (σ i))) /
        ∑ σ : Fin (n + 1) ↪ Fin m, ∏ i, a i (σ i) := by
    have he (i : Fin (n + 1)) (j : Fin m) :
        Measurable fun a : Fin (n + 1) → Fin m → ℝ => a i j :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hp (σ : Fin (n + 1) ↪ Fin m) := Finset.measurable_fun_prod Finset.univ fun i _ =>
      he i (σ i)
    exact (Finset.measurable_fun_sum _ fun σ _ => (hp σ).mul
      (Finset.measurable_fun_sum _ fun i _ => (he i (σ i)).log.neg)).div
      (Finset.measurable_fun_sum _ fun σ _ => hp σ)
  have hlog : Measurable fun t : ℝ => -log t := by fun_prop
  have h1 := integral_weightMatrixLaw_sum_embedding_div_eq hnm hγ hlog hB
  have h2 := integral_weightMatrixLaw_eq_integral_costs γ hm.stronglyMeasurable
  rw [← h1, h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  have hprod (σ : Fin (n + 1) ↪ Fin m) :
      ∏ i, exp (-(γ * c i (σ i))) = exp (-(γ * ∑ i, c i (σ i))) := by
    rw [← exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [hprod, log_exp, neg_neg, ← Finset.mul_sum]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

/-! ### Weights on `(0, 1]` -/

section Weight

variable {k : ℝ → ℝ}

/-- The mass of an integrable weight on `[0, exp (-γ)]` tends to `0`. -/
private theorem tendsto_integral_zero_exp_neg (hki : IntervalIntegrable k volume 0 1) :
    Tendsto (fun γ : ℝ => ∫ y in (0 : ℝ)..exp (-γ), k y) atTop (𝓝 0) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' hki Set.left_mem_uIcc 0
    Set.left_mem_uIcc
  rw [ContinuousWithinAt, intervalIntegral.integral_same] at h1
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero, ?_⟩)
  filter_upwards [eventually_ge_atTop 0] with γ hγ
  rw [Set.uIcc_of_le zero_le_one]
  exact ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 hγ)⟩

/-- **One weight.** If `t` has the law of `exp (-γ X)`, then `γ E[k(t) t R / (1 + t R)]` is within
`R ∫ y in 0..exp (-γ), |k y|` of `∫ y in 0..1, k y * (R / (1 + R y))`. -/
private theorem abs_mul_integral_weightLaw_sub_integral_le (hkm : Measurable k)
    (hkc : ContinuousOn k (Set.Ioc 0 1)) (hki : IntervalIntegrable k volume 0 1) {γ R : ℝ}
    (hγ : 0 < γ) (hR : 0 ≤ R) :
    |γ * ∫ t, k t * (t * R / (1 + t * R)) ∂weightLaw[γ] -
      ∫ y in (0 : ℝ)..1, k y * (R / (1 + R * y))| ≤ (∫ y in (0 : ℝ)..exp (-γ), |k y|) * R := by
  have h0 := (exp_pos (-γ)).le
  have h1 : exp (-γ) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hγ.le)
  have hk₁ : IntervalIntegrable k volume 0 (exp (-γ)) := hki.mono_set (by
    rw [Set.uIcc_of_le h0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right h1)
  have hk₂ : IntervalIntegrable k volume (exp (-γ)) 1 := hki.mono_set (by
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left h0)
  have hsub : γ * ∫ t, k t * (t * R / (1 + t * R)) ∂weightLaw[γ] =
      ∫ y in exp (-γ)..1, k y * (R / (1 + R * y)) := by
    rw [integral_map_exp_neg_mul (g := fun t => k t * (t * R / (1 + t * R))) (by fun_prop),
      integral_comp_exp_neg_mul_div_one_add hγ hR
        (hkc.mono fun y hy => ⟨(exp_pos _).trans_le hy.1, hy.2⟩), mul_inv_cancel_left₀ hγ.ne']
  rw [hsub, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_div_one_add_mul hk₁ le_rfl h0 hR)
    (intervalIntegrable_mul_div_one_add_mul hk₂ h0 h1 hR), sub_add_cancel_right, abs_neg]
  simpa [abs_of_nonneg hR] using
    abs_integral_mul_div_one_add_mul_sub_le_integral_abs hk₁ le_rfl h0 le_rfl hR

/-- A function that is continuous on `(0, 1]` is a.s. bounded under the weight law at scale `γ`. -/
private theorem ae_weightLaw_abs_le_of_continuousOn (hkc : ContinuousOn k (Set.Ioc 0 1)) {γ : ℝ}
    (hγ : 0 ≤ γ) : ∃ B, ∀ᵐ t ∂weightLaw[γ], |k t| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := exp (-γ)) (b := 1)).exists_bound_of_continuousOn
    (hkc.mono fun y hy => ⟨(exp_pos _).trans_le hy.1, hy.2⟩)
  exact ⟨B, (ae_map_exp_neg_mul_mem_Icc hγ).mono fun t ht => hB t ht⟩

/-- For a weight `k` with `∫ y in 0..1, |k y| ≤ 1`, the function
`t ↦ ∫ y in 0..1, k y * (t⁺ / (1 + t⁺ y))` is 1-Lipschitz on `ℝ`. -/
private theorem lipschitzWith_integral_mul_div_one_add_mul_max
    (hki : IntervalIntegrable k volume 0 1) (hk1 : ∫ y in (0 : ℝ)..1, |k y| ≤ 1) :
    LipschitzWith 1 fun t : ℝ =>
      ∫ y in (0 : ℝ)..1, k y * (max t 0 / (1 + max t 0 * y)) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  calc _ ≤ (∫ y in (0 : ℝ)..1, |k y|) * |max s 0 - max t 0| :=
        abs_integral_mul_div_one_add_mul_sub_le_integral_abs hki le_rfl zero_le_one
          (le_max_right _ _) (le_max_right _ _)
    _ ≤ |max s 0 - max t 0| := mul_le_of_le_one_left (abs_nonneg _) hk1
    _ ≤ |s - t| := abs_max_sub_max_le_abs s t 0

end Weight

/-! ### The identity for the limit pair and the energy limit -/

section Energy

variable {α β K₁ L₁ L₂ : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {r : ℕ}

/-- Both laws of the limit pair are carried by `[0, ∞)`. -/
private theorem ae_prod_nonneg_of_isRowRatioLimitLaw (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ
          colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0)) : ∀ᵐ p ∂(μ.prod ν), 0 ≤ p.1 * p.2 := by
  have hα : 0 < α := by linarith
  obtain ⟨hμs, hμm⟩ := measure_Icc_eq_one_and_integral_eq_of_tendsto hα hβ0.le hΔ
  obtain ⟨hν0, -, -⟩ := ae_pos_and_integrable_of_isRowRatioLimitLaw hβ0 (by linarith)
    (min_one_div_four_lt_div_one_add hα) le_rfl hμs hμm hA
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμs),
    Measure.quasiMeasurePreserving_snd.ae hν0] with p hp1 hp2
  exact mul_nonneg (Set.mem_Icc.1 hp1).1 hp2.le

/-- The limit for a weight `k` on `(0, 1]` with `∫ y in 0..1, |k y| ≤ 1`. -/
private theorem tendsto_mul_integral_sum_colProb_of_integral_abs_le_one (hβ0 : 0 < β)
    (hβ : β < α / 8) (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (hr : 1 ≤ r)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ
          colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0))
    {k : ℝ → ℝ} (hkm : Measurable k) (hkc : ContinuousOn k (Set.Ioc 0 1))
    (hki : IntervalIntegrable k volume 0 1) (hk1 : ∫ y in (0 : ℝ)..1, |k y| ≤ 1) :
    Tendsto (fun n : ℕ => β * ((n + r : ℕ) : ℝ) / ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ *
        ∫ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
          extraRowMean[k, a, β * ((n + r : ℕ) : ℝ)]
          ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 (∫ p, (∫ y in (0 : ℝ)..1, k y * (p.1 * p.2 / (1 + p.1 * p.2 * y)))
        ∂(μ.prod ν))) := by
  have h := tendsto_mul_integral_sum_colProb_of_lipschitz hβ0 hβ hA hr hΔ hkm
    (fun γ hγ => ae_weightLaw_abs_le_of_continuousOn hkc (zero_le_one.trans hγ))
    (lipschitzWith_integral_mul_div_one_add_mul_max hki hk1)
    (tendsto_integral_zero_exp_neg hki.abs) fun γ hγ R hR => by
      rw [max_eq_left hR]
      exact abs_mul_integral_weightLaw_sub_integral_le hkm hkc hki (zero_lt_one.trans_le hγ) hR
  refine h.trans_eq (congrArg 𝓝 (integral_congr_ae ?_))
  filter_upwards [ae_prod_nonneg_of_isRowRatioLimitLaw hβ0 hβ hA hΔ] with p hp
  simp only [max_eq_left hp]

/-- **The limit for a weight on `(0, 1]`.** Let `k` be continuous on `(0, 1]` and integrable on
`[0, 1]`. Let `μ` and `ν = A(μ)` be two laws such that the empirical measures of the column ratios
`u` of the system with `n` rows, `m = ⌊(n + 1)(1 + α)⌋` columns and weight scale `γ = β(n + r)`
converge to `μ` in `Δ`, in mean. Add one independent row `x`. Then
`(γ / m) E[∑_j k(x_j) x_j u_j / ∑_l x_l u_l]` tends to
`∫∫ y in 0..1, k y * (x v / (1 + x v y)) dμ(x) dν(v)`. -/
theorem tendsto_mul_integral_sum_colProb (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (hr : 1 ≤ r)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ
          colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0))
    {k : ℝ → ℝ} (hkm : Measurable k) (hkc : ContinuousOn k (Set.Ioc 0 1))
    (hki : IntervalIntegrable k volume 0 1) :
    Tendsto (fun n : ℕ => β * ((n + r : ℕ) : ℝ) / ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ *
        ∫ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
          extraRowMean[k, a, β * ((n + r : ℕ) : ℝ)]
          ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 (∫ p, (∫ y in (0 : ℝ)..1, k y * (p.1 * p.2 / (1 + p.1 * p.2 * y)))
        ∂(μ.prod ν))) := by
  have hk0 : 0 ≤ ∫ y in (0 : ℝ)..1, |k y| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  obtain ⟨C, hC, hkC⟩ : ∃ C : ℝ, 0 < C ∧ ∫ y in (0 : ℝ)..1, |k y| ≤ C :=
    ⟨(∫ y in (0 : ℝ)..1, |k y|) + 1, by linarith, by linarith⟩
  have h := (tendsto_mul_integral_sum_colProb_of_integral_abs_le_one hβ0 hβ hA hr hΔ
    (hkm.const_mul C⁻¹) (hkc.const_smul C⁻¹) (hki.const_mul C⁻¹) (by
      simp only [abs_mul, abs_inv, abs_of_pos hC, intervalIntegral.integral_const_mul]
      exact inv_mul_le_one_of_le₀ hkC hC.le)).const_mul C
  simp only [mul_assoc C⁻¹, ← Finset.mul_sum, integral_const_mul,
    intervalIntegral.integral_const_mul, mul_inv_cancel_left₀ hC.ne', mul_left_comm _ C⁻¹] at h
  exact h

/-- **An exact identity for the limit pair:** if `(U, V)` has the law `μ ⊗ ν`, then
`E log(1 + U V) = β / (1 + α)`. This is the case `k = 1`: the Gibbs probabilities of the columns add
up to `1`, so the left side of `tendsto_mul_integral_sum_colProb` is `γ / m → β / (1 + α)`. -/
theorem integral_log_one_add_mul_eq (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (hr : 1 ≤ r)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ
          colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0)) :
    ∫ p, log (1 + p.1 * p.2) ∂(μ.prod ν) = β / (1 + α) := by
  have hα : 0 < α := by linarith
  have h := tendsto_mul_integral_sum_colProb hβ0 hβ hA hr hΔ (k := fun _ => 1) measurable_const
    continuousOn_const intervalIntegrable_const
  have heq : ∫ p, (∫ y in (0 : ℝ)..1, 1 * (p.1 * p.2 / (1 + p.1 * p.2 * y))) ∂(μ.prod ν) =
      ∫ p, log (1 + p.1 * p.2) ∂(μ.prod ν) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_prod_nonneg_of_isRowRatioLimitLaw hβ0 hβ hA hΔ] with p hp
    simpa using integral_div_one_add_mul le_rfl zero_le_one hp
  rw [heq] at h
  refine tendsto_nhds_unique h ((tendsto_cavity_size_ratios hα β r).2.2.congr' ?_)
  filter_upwards [eventually_cavity_sizes hβ0 hβ hr] with n ⟨h1, h2, _⟩
  have hnm : n + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ := by omega
  have h3 := integral_weightMatrixLaw_sum_embedding_div_eq (n := n)
    (m := ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) (by omega) (zero_le_one.trans h1) (h := fun _ => 1)
    measurable_const (B := 1) (ae_of_all _ fun _ => by simp)
  have h4 : ∫ a : Fin (n + 1) → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
      (∑ σ : Fin (n + 1) ↪ Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
        (∏ i, a i (σ i)) * ∑ _i : Fin (n + 1), (1 : ℝ)) /
        ∑ σ : Fin (n + 1) ↪ Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, ∏ i, a i (σ i)
      ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
        β * ((n + r : ℕ) : ℝ)] = ((n + 1 : ℕ) : ℝ) * 1 := by
    have h5 : ∀ᵐ a ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
        β * ((n + r : ℕ) : ℝ)], ∀ i j, 0 < a i j :=
      ae_forall_forall_pi_pi ((ae_map_exp_neg_mul (zero_le_one.trans h1)).mono fun _ ht => ht.1)
    rw [integral_congr_ae (g := fun _ => ((n + 1 : ℕ) : ℝ) * 1) (h5.mono fun a ha => ?_)]
    · simp
    · have h6 := (Fintype.sum_embedding_pos ha (by simpa using hnm)).ne'
      simp only [← Finset.sum_mul]
      rw [mul_div_cancel_left₀ _ h6]
      simp
  rw [h4] at h3
  rw [← mul_left_cancel₀ (by positivity) h3, mul_one]

/-- The energy limit for `n + 1` rows and the weight scale `β(n + r)`, `r ≥ 1`. -/
private theorem tendsto_mul_meanCost_succ (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (hr : 1 ≤ r)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ
          colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
        β * meanCost[n + 1, ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)]) atTop
      (𝓝 ((1 + α) / β *
        ∫ p, (∫ y in (0 : ℝ)..1, -log y * (p.1 * p.2 / (1 + p.1 * p.2 * y))) ∂(μ.prod ν))) := by
  have hα : 0 < α := by linarith
  have h := tendsto_mul_integral_sum_colProb hβ0 hβ hA hr hΔ (k := fun y => -log y)
    measurable_log.neg (continuousOn_log.mono fun y hy => (Set.mem_Ioc.1 hy).1.ne').neg
    intervalIntegral.intervalIntegrable_log'.neg
  have hn : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / ((n + r : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) r 1 one_ne_zero
  have h1 := (hn.mul ((tendsto_cavity_size_ratios hα β r).1.div_const β)).mul h
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_cavity_sizes hβ0 hβ hr] with n ⟨h2, h3, _⟩
  have hm : (⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ : ℝ) ≠ 0 := by
    have : 0 < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ := by omega
    exact_mod_cast this.ne'
  have hnr : ((n + r : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n + r := by omega
    exact_mod_cast this.ne'
  have key {D E m' n' N : ℝ} (hN : N ≠ 0) (hm' : m' ≠ 0) (hE : β * N * E = n' * D) :
      n' / N * (m' / N / β) * (β * N / m' * D) = β * E := by
    calc _ = n' * D / N := by field_simp
      _ = β * E := by rw [← hE]; field_simp
  exact key hnr hm (mul_meanCost_succ_eq (by omega) (zero_le_one.trans h2))

/-- **The energy limit.** For `N` rows, `⌊N(1 + α)⌋` columns and the weight scale `β(N + s)`, with a
fixed `s`, `β` times the mean total cost tends to
`((1 + α) / β) ∫∫ y in 0..1, -log y * (x v / (1 + x v y)) dμ(x) dν(v)`. The limit does not depend on
`s`. The last hypothesis is about the system without one row: its scale is `β(n + (1 + s))` for `n`
rows, and the empirical measures of its column ratios converge to `μ`. -/
theorem tendsto_mul_meanCost (hβ0 : 0 < β) (hβ : β < α / 8)
    (hA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν) (s : ℕ)
    (hΔ : Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ colRatioEmpirical[a]
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
          β * ((n + (1 + s) : ℕ) : ℝ)]) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => β * meanCost[N, ⌊(N : ℝ) * (1 + α)⌋₊, β * ((N + s : ℕ) : ℝ)]) atTop
      (𝓝 ((1 + α) / β *
        ∫ p, (∫ y in (0 : ℝ)..1, -log y * (p.1 * p.2 / (1 + p.1 * p.2 * y))) ∂(μ.prod ν))) := by
  have h := tendsto_mul_meanCost_succ hβ0 hβ hA (Nat.le_add_right 1 s) hΔ
  simp only [← Nat.add_assoc] at h
  exact (tendsto_add_atTop_iff_nat (f := fun N : ℕ =>
    β * meanCost[N, ⌊(N : ℝ) * (1 + α)⌋₊, β * ((N + s : ℕ) : ℝ)]) 1).1 h

end Energy

/-! ### The corrected Theorem 7.1.4 -/

/-- **Talagrand, Theorem 7.1.4, corrected.** For every `α > 0` there is `β₀ > 0` such that for every
`β ∈ (0, β₀]` the following holds. There is a pair `(μ, ν)` of laws that solves (7.11), it is the
only solution, both laws have positive values and integrable logarithms, and

`(1 / N) E log Z_N → -(1 + α) ∫ log dμ - ∫ log dν - e(β)`,

where `e(β) = ((1 + α) / β) ∫∫ y in 0..1, -log y * (x v / (1 + x v y)) dμ(x) dν(v)`. The number
`e(β)` is the limit of `β` times the mean total cost `E⟨∑ c(i, σ(i))⟩`. The printed formula (7.13)
lacks this term and is false (`not_tendsto_freeEnergy_fixedPoint`). The pair also satisfies
`E log(1 + U V) = β / (1 + α)` for `(U, V)` of law `μ ⊗ ν`.

The uniqueness has the same form as in `existsUnique_assignment_fixedPoint_and_tendsto`
(Theorem 7.1.2). -/
theorem exists_fixedPoint_tendsto_assignment_freeEnergy {α : ℝ} (hα : 0 < α) :
    ∃ K₁ L₁ L₂ : ℝ, ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀, ∃ μ ν : Measure ℝ,
      IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
      IsProbabilityMeasure ν ∧ ν (Set.Ici (0 : ℝ)) = 1 ∧
      IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν ∧
      IsColumnRatioLimitLaw β ν μ ∧
      (∀ (K L L' : ℝ) (μ₂ ν₂ : Measure ℝ), IsProbabilityMeasure μ₂ →
        μ₂ (Set.Icc (0 : ℝ) 1) = 1 → ∫ x, x ∂μ₂ = α / (1 + α) → IsProbabilityMeasure ν₂ →
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' μ₂ ν₂ →
        IsColumnRatioLimitLaw β ν₂ μ₂ → μ₂ = μ ∧ ν₂ = ν) ∧
      (∀ᵐ x ∂μ, 0 < x) ∧ Integrable (fun x : ℝ => log x) μ ∧
      (∀ᵐ x ∂ν, 0 < x) ∧ Integrable (fun x : ℝ => log x) ν ∧
      ∫ p, log (1 + p.1 * p.2) ∂(μ.prod ν) = β / (1 + α) ∧
      Tendsto (fun N : ℕ => β * meanCost[N, ⌊(N : ℝ) * (1 + α)⌋₊, β * N]) atTop
        (𝓝 ((1 + α) / β * ∫ p, (∫ y in (0 : ℝ)..1,
          -log y * (p.1 * p.2 / (1 + p.1 * p.2 * y))) ∂(μ.prod ν))) ∧
      Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]) atTop
        (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - (∫ x, log x ∂ν) -
          (1 + α) / β * ∫ p, (∫ y in (0 : ℝ)..1,
            -log y * (p.1 * p.2 / (1 + p.1 * p.2 * y))) ∂(μ.prod ν))) := by
  obtain ⟨K₁, L₁, L₂, -, -, -, β₁, hβ₁, H⟩ := existsUnique_assignment_fixedPoint_and_tendsto hα
  obtain ⟨β₂, hβ₂, Hemp⟩ := tendsto_lintegral_transportCost_empirical_u_and_w hα
  refine ⟨K₁, L₁, L₂, min (min β₁ β₂) (α / 32), lt_min (lt_min hβ₁ hβ₂) (div_pos hα (by simp)),
    fun β hβ' => ?_⟩
  obtain ⟨hβ0, hβ⟩ := hβ'
  have hβ32 : β ≤ α / 32 := hβ.trans (min_le_right _ _)
  have hβ8 : β < α / 8 := by linarith
  have hβ12 : β ≤ min β₁ β₂ := hβ.trans (min_le_left _ _)
  obtain ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, -, hA, hB, huniq, hμ', -, hu, hw⟩ :=
    H β ⟨hβ0, hβ12.trans (min_le_left _ _)⟩
  have hM (n : ℕ) : 0 < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ :=
    Nat.floor_pos.2 (one_le_mul_of_one_le_of_one_le (mod_cast n.succ_pos) (by linarith))
  have hu₁ := hu.apply_of_iSup_bot (tendsto_add_atTop_nat 1) fun n => ⟨0, hM n⟩
  obtain ⟨hμ_pos, hμ_log, hν_pos, hν_log, -⟩ := not_tendsto_freeEnergy_of_fixedPoint hβ0 hβ32
    (min_one_div_four_lt_div_one_add hα) le_rfl hμm hA hu₁
  have hΔ {r : ℕ} (hr : 1 ≤ r) := tendsto_lintegral_transportCost_empirical_colRatio_of_row_removed
    hα.le hβ0.le (Hemp β ⟨hβ0, hβ12.trans (min_le_right _ _)⟩ _
      (eventually_mul_add_three_le_natFloor_mul_one_add hα)
      ((eventually_natFloor_mul_one_add_sizes hα hβ0).mono fun _ h => h.2.2.2.1)).1 hμ' hr
  have hE (s : ℕ) := tendsto_mul_meanCost hβ0 hβ8 hA s (hΔ (Nat.le_add_right 1 s))
  have hE₀ := hE 0
  simp only [add_zero] at hE₀
  exact ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, hA, hB, huniq, hμ_pos, hμ_log, hν_pos, hν_log,
    integral_log_one_add_mul_eq hβ0 hβ8 hA le_rfl (hΔ le_rfl), hE₀,
    tendsto_assignment_freeEnergy_of_fixedPoint_and_energy_limit hβ0 hβ32 hu₁
      (hw.apply_of_iSup_bot (tendsto_add_atTop_nat 1) Fin.last) hE₀ (hE 1)⟩

end SpinGlasses
