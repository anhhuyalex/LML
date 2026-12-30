/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldSteinFirstMoment
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate

/-!
# Section 5.5: the `q`-derivative of the pressure `p*_{N,M}` (5.101)

For the V-statistics energy `V = pairFieldEnergy c u` and the interpolating pressure
`p*_{N,M}(q) = c E log E_ξ exp V(√q z + √(1-q) ξ)` of (5.89), this file proves the `q`-derivative
formula (5.101): Gaussian integration by parts in `z_k` and in `ξ_k` turns `dp*/dq` into minus
one half of the average of the two-replica pair product, the replicas sharing `z`.

## Main declarations

* `SpinGlasses.decoupledPairProduct`: the integrand of (5.101), with two replicas sharing `z`.
* `SpinGlasses.hasDerivAt_pStar_q`: (5.101), `∂_q p*_{N,M}(q) = -(1/2) 𝔼⟨pair product⟩`.
* `SpinGlasses.hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half`: the same for a
  general smooth field energy, `-(1/2) ∑_k E ⟨∂_kV⟩²`.
* `SpinGlasses.continuous_pStar_q`, `SpinGlasses.continuousOn_pStar_q`: continuity in `q`.

**Book correction.** (5.101) as printed omits the replica superscripts: the two factors of the
pair product are evaluated at two replicas that share `z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset Set Filter
open scoped NNReal Topology SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

section FieldPath

variable {M : ℕ} {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}

/-- The path derivative `∂_q V(√q z + √(1-q) ξ)`. -/
theorem hasDerivAt_field_path (hV : SmartPathFieldPotential V V' V'' B D D₂) (z ξ : Fin M → ℝ)
    {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    HasDerivAt (fun s : ℝ => V (fun k => √s * z k + √(1 - s) * ξ k))
      (∑ k, V' k (fun j => √r * z j + √(1 - r) * ξ j) *
        (z k / (2 * √r) - ξ k / (2 * √(1 - r)))) r := by
  have hθ : HasDerivAt (fun s : ℝ => fun k : Fin M => √s * z k + √(1 - s) * ξ k)
      (fun k => z k / (2 * √r) - ξ k / (2 * √(1 - r))) r :=
    hasDerivAt_pi.2 fun k => by
      simpa only [mul_comm] using hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul hr0 hr1 (z k) (ξ k)
  have h := (hV.hasFDerivAt (fun j => √r * z j + √(1 - r) * ξ j)).comp_hasDerivAt r hθ
  refine h.congr_deriv ?_
  simp

/-- **Stein in `ξ_k` inside the Gibbs average:** for the tilted law `ν_z` of `ξ` with energy
`V(√q z + √(1-q) ξ)`, `⟨ξ_k ∂_kV⟩ = √(1-q) ⟨∂_k²V + (∂_kV)²⟩`. -/
theorem integral_mul_partial_tilted_field_ξ (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q : ℝ) (z : Fin M → ℝ) (k : Fin M) :
    ∫ ξ, ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) =
      √(1 - q) * ∫ ξ, (V'' k (fun j => √q * z j + √(1 - q) * ξ j) +
        V' k (fun j => √q * z j + √(1 - q) * ξ j) ^ 2)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) := by
  have hθm : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
    fun_prop
  have hline {W W' : (Fin M → ℝ) → ℝ}
      (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (ξ : Fin M → ℝ) :
      HasDerivAt (fun τ => W fun j => √q * z j + √(1 - q) * update ξ k τ j)
        (√(1 - q) * W' fun j => √q * z j + √(1 - q) * ξ j) (ξ k) := by
    simpa only [update_eq_self, add_comm] using
      hasDerivAt_comp_mul_update_add hW (fun _ => √(1 - q)) ξ (fun j => √q * z j) (ξ k)
  have h := (IsStdGaussianCoord.pi (μ := fun _ : Fin M => γ) (j := k)
    isStdGaussianCoord_gaussianReal).integral_tilted_mul_mul
    (integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id)
    (update_eq_self k) (hV.measurable.comp hθm) ((hV.measurable_partial k).comp hθm)
    ((hV.measurable_partial₂ k).comp hθm) (measurable_const (a := √(1 - q)))
    (measurable_const (a := (1 : ℝ))) (fun _ => hV.le _) (fun _ => hV.abs_partial_le k _)
    (fun _ => hV.abs_partial₂_le k _) (fun _ => le_rfl) (fun _ => le_rfl)
    (hline (hV.hasDerivAt_comp_update · k ·)) (hline (hV.hasDerivAt_partial_comp_update · k ·))
    fun _ _ => rfl
  simpa only [one_mul, Function.comp_def, integral_const_mul, ← sq, id] using h

/-- The path derivative `∑_k (2√(1-r))⁻¹ ξ_k ∂_kV` of the averaged variable is bounded by
a multiple of `∑_k |ξ_k|`, uniformly for `1 - r ≥ δ`. -/
private theorem abs_sum_inv_mul_coord_mul_partial_le (hV : SmartPathFieldPotential V V' V'' B D D₂)
    {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ 1 - r) (S ξ : Fin M → ℝ) :
    |∑ k, (2 * √(1 - r))⁻¹ * (ξ k * V' k S)| ≤ (2 * √δ)⁻¹ * |D| * ∑ k, |ξ k| := by
  have h0 := Real.sqrt_pos.2 hδ
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_comm (ξ k), abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √(1 - r))⁻¹)]
  refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
  exact mul_le_mul (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr)
    zero_le_two)) (mul_le_mul_of_nonneg_right ((hV.abs_partial_le k _).trans (le_abs_self D))
      (abs_nonneg _)) (by positivity) (by positivity)

/-- The logarithm of the partition function of a bounded field energy is integrable in `z`. -/
private theorem integrable_log_integral_exp_field (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q : ℝ) : Integrable (fun z : Fin M → ℝ => Real.log (∫ ξ, Real.exp
      (V fun j => √q * z j + √(1 - q) * ξ j) ∂(Measure.pi fun _ : Fin M => γ)))
      (Measure.pi fun _ : Fin M => γ) := by
  have h : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      V fun j => √q * p.1 j + √(1 - q) * p.2 j := hV.measurable.comp (by fun_prop)
  exact integrable_of_measurable_bound
    h.exp.stronglyMeasurable.integral_prod_right'.measurable.log fun z =>
      abs_log_integral_exp_le_of_ae_abs_le (h.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun _ => hV.abs_le _)

/-- `C (1 + ∑_k |ξ_k|)` is integrable for the standard Gaussian law of `ξ`. -/
private theorem integrable_const_mul_one_add_sum_abs (M : ℕ) (C : ℝ) :
    Integrable (fun ξ : Fin M → ℝ => C * (1 + ∑ k, |ξ k|)) (Measure.pi fun _ => γ) :=
  ((integrable_const _).add (integrable_sum_comp_eval (f := fun _ x => |x|) fun _ =>
    IsGaussian.integrable_id.abs)).const_mul C

/-- One envelope `C (1 + ∑_k |ξ_k|)` for the derivatives of the energy `V(√q z + √(1-q) ξ)` that
occur in the path derivative, uniformly for `1 - r ≥ δ`. -/
private theorem exists_field_path_envelope (hV : SmartPathFieldPotential V V' V'' B D D₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ S ξ : Fin M → ℝ, 1 ≤ C * (1 + ∑ k, |ξ k|) ∧
      (∀ k, |V' k S| ≤ C * (1 + ∑ k, |ξ k|)) ∧ (∀ k, V' k S ^ 2 ≤ C * (1 + ∑ k, |ξ k|)) ∧
      (∀ k, |V'' k S| ≤ C * (1 + ∑ k, |ξ k|)) ∧ ∀ r, δ ≤ 1 - r →
        |-∑ k, (2 * √(1 - r))⁻¹ * (ξ k * V' k S)| ≤ C * (1 + ∑ k, |ξ k|) := by
  have h0 := Real.sqrt_pos.2 hδ
  have h1 : 0 ≤ (2 * √δ)⁻¹ * |D| := by positivity
  have h2 := sq_nonneg D
  have h3 := abs_nonneg D
  have h4 := abs_nonneg D₂
  have hC0 : 0 ≤ 1 + |D| + D ^ 2 + |D₂| + (2 * √δ)⁻¹ * |D| := by linarith only [h1, h2, h3, h4]
  refine ⟨1 + |D| + D ^ 2 + |D₂| + (2 * √δ)⁻¹ * |D|, fun S ξ => ?_⟩
  have hξ : 0 ≤ ∑ k, |ξ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hle {x : ℝ} (hx : x ≤ 1 + |D| + D ^ 2 + |D₂| + (2 * √δ)⁻¹ * |D|) :=
    hx.trans (le_mul_of_one_le_right hC0 (le_add_of_nonneg_right hξ))
  refine ⟨hle (by linarith only [h1, h2, h3, h4]), fun k => hle ?_, fun k => hle ?_,
    fun k => hle ?_, fun r hr => ?_⟩
  · linarith only [h1, h2, h4, (hV.abs_partial_le k S).trans (le_abs_self D)]
  · linarith only [h1, h3, h4, sq_le_sq.2 ((hV.abs_partial_le k S).trans (le_abs_self D))]
  · linarith only [h1, h2, h3, (hV.abs_partial₂_le k S).trans (le_abs_self D₂)]
  · rw [abs_neg]
    exact (abs_sum_inv_mul_coord_mul_partial_le hV hδ hr S ξ).trans (mul_le_mul
      (by linarith only [h2, h3, h4]) (le_add_of_nonneg_left zero_le_one) hξ hC0)

/-- **The `q`-derivative of the quenched pressure of a field energy `V(√q z + √(1-q) ξ)`.** The
variable `ξ` is averaged inside the partition function and contributes the Gibbs average of its
path derivative; Gaussian integration by parts in the quenched `z_k` gives
`(1/2) (⟨∂_k²V + (∂_kV)²⟩ - ⟨∂_kV⟩²)`. -/
theorem hasDerivAt_integral_log_integral_exp_field_q
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' : ℝ => ∫ z, Real.log (∫ ξ, Real.exp
        (V (fun k => √q' * z k + √(1 - q') * ξ k)) ∂(Measure.pi fun _ : Fin M => γ))
        ∂(Measure.pi fun _ : Fin M => γ))
      (∫ z, ((∫ ξ, -∑ k, (2 * √(1 - q))⁻¹ * (ξ k * V' k fun j => √q * z j + √(1 - q) * ξ j)
          ∂((Measure.pi fun _ : Fin M => γ).tilted
            fun ξ => V (fun k => √q * z k + √(1 - q) * ξ k))) +
        ∑ k, (2 * √q)⁻¹ * √q * ((∫ ξ, (V'' k (fun j => √q * z j + √(1 - q) * ξ j) +
            V' k (fun j => √q * z j + √(1 - q) * ξ j) ^ 2) ∂((Measure.pi fun _ : Fin M => γ).tilted
              fun ξ => V (fun k => √q * z k + √(1 - q) * ξ k))) -
          (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) ∂((Measure.pi fun _ : Fin M => γ).tilted
            fun ξ => V (fun k => √q * z k + √(1 - q) * ξ k))) ^ 2))
        ∂(Measure.pi fun _ : Fin M => γ)) q := by
  obtain ⟨δ, hδ, hδq⟩ := exists_Ioo_nhds_bound hq
  have hθ (r : ℝ) : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun j : Fin M => √r * p.1 j + √(1 - r) * p.2 j := by fun_prop
  obtain ⟨C, hC⟩ := exists_field_path_envelope hV hδ
  have hHi := integrable_const_mul_one_add_sum_abs M C
  have hexp (r : ℝ) (z ξ : Fin M → ℝ) : C * (1 + ∑ k, |ξ k|) *
      Real.exp (V fun j => √r * z j + √(1 - r) * ξ j) ≤ C * (1 + ∑ k, |ξ k|) * Real.exp B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hV.le _)) (zero_le_one.trans (hC 0 ξ).1)
  have hZ (r : ℝ) (z : Fin M → ℝ) := abs_integral_tilted_le_exp_mul_integral_abs
    (μ := Measure.pi fun _ : Fin M => γ) (e := fun ξ => V fun j => √r * z j + √(1 - r) * ξ j)
    (hV.measurable.comp (by fun_prop)).aemeasurable (ae_of_all _ fun _ => hV.abs_le _) hHi
  have hc (k : Fin M) := (integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k)
    IsGaussian.integrable_id).abs
  refine hasDerivAt_integral_log_integral_exp_of_gaussianCoord
    (P := Measure.pi fun _ : Fin M => γ) (μ := Measure.pi fun _ : Fin M => γ)
    (c := fun k z => z k) (upd := fun k z τ => update z k τ)
    (e := fun r z ξ => V fun j => √r * z j + √(1 - r) * ξ j)
    (v := fun r z ξ => -∑ k, (2 * √(1 - r))⁻¹ * (ξ k * V' k fun j => √r * z j + √(1 - r) * ξ j))
    (a := fun r k z ξ => V' k fun j => √r * z j + √(1 - r) * ξ j)
    (a' := fun k z ξ => V'' k fun j => √q * z j + √(1 - q) * ξ j) (b := fun _ => √q)
    (b' := fun r _ => (2 * √r)⁻¹) (B := (2 * √δ)⁻¹) (H := fun ξ => C * (1 + ∑ k, |ξ k|))
    (K := fun _ => Real.exp (2 * B) / (Measure.pi fun _ : Fin M => γ).real Set.univ *
      ∫ ξ, |C * (1 + ∑ k, |ξ k|)| ∂(Measure.pi fun _ : Fin M => γ))
    (fun k => IsStdGaussianCoord.pi (μ := fun _ : Fin M => γ) isStdGaussianCoord_gaussianReal)
    measurable_pi_apply (fun k => update_eq_self k)
    (Ioo_mem_nhds (sub_lt_self q hδ) (lt_add_of_pos_right q hδ))
    (fun r _ => hV.measurable.comp (hθ r))
    (fun r _ => (Finset.measurable_sum _ fun k _ => (((measurable_pi_apply k).comp
      measurable_snd).mul ((hV.measurable_partial k).comp (hθ r))).const_mul _).neg)
    (fun r _ k => (hV.measurable_partial k).comp (hθ r))
    (fun k => (hV.measurable_partial₂ k).comp (hθ q)) (fun z ξ r hr => ?_)
    (fun k z ξ τ => hasDerivAt_comp_mul_update_add (hV.hasDerivAt_comp_update · k ·)
      (fun _ => √q) z (fun j => √(1 - q) * ξ j) τ)
    (fun k z ξ τ => hasDerivAt_comp_mul_update_add (hV.hasDerivAt_partial_comp_update · k ·)
      (fun _ => √q) z (fun j => √(1 - q) * ξ j) τ)
    (fun r hr k => ?_) (by fun_prop) (fun ξ => (hC 0 ξ).1)
    (fun r hr z ξ => (hC _ ξ).2.2.2.2 r (hδq r hr).2) (fun r _ k z ξ => (hC _ ξ).2.1 k)
    (fun k z ξ => (hC _ ξ).2.2.1 k) (fun k z ξ => (hC _ ξ).2.2.2.1 k)
    (fun z => ⟨_, hHi.mul_const _, fun r _ ξ => hexp r z ξ⟩)
    (fun k z => ⟨_, hHi.mul_const _, .of_forall fun τ ξ => hexp q _ ξ⟩)
    (fun r _ z => (le_abs_self _).trans (hZ r z)) (integrable_const _)
    (fun k => (hc k).mul_const _) (integrable_log_integral_exp_field hV q)
  · obtain ⟨h1, h2⟩ := hδq r hr
    refine (hasDerivAt_field_path hV z ξ (hδ.trans_le h1).ne'
      (sub_pos.1 (hδ.trans_le h2)).ne).congr_deriv ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.2 hδ)) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hδq r hr).1) zero_le_two)

/-- Measurability in `z` of a Gibbs average of a measurable function of the field, for any law `ν`
of the coordinates `ξ_j` (the Gaussian is not used). -/
theorem measurable_integral_tilted_field {ν : Measure ℝ} (hV : Measurable V)
    {f : (Fin M → ℝ) → ℝ} (hf : Measurable f) (q : ℝ) :
    Measurable fun z : Fin M → ℝ => ∫ ξ, f (fun j => √q * z j + √(1 - q) * ξ j)
      ∂((Measure.pi fun _ : Fin M => ν).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
  measurable_integral_tilted_dep (hV.comp (by fun_prop)) (hf.comp (by fun_prop))

/-- A Gibbs average of a bounded function of the field is bounded by the same constant. A tilted
measure is zero or a probability measure, so no hypothesis on the energy `V` or on the law `ν` of
the coordinates `ξ_j` is needed. -/
theorem abs_integral_tilted_field_le {ν : Measure ℝ} {f : (Fin M → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ S, |f S| ≤ C) (q : ℝ) (z : Fin M → ℝ) :
    |∫ ξ, f (fun j => √q * z j + √(1 - q) * ξ j)
      ∂((Measure.pi fun _ : Fin M => ν).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))| ≤
      C :=
  abs_integral_tilted_le_of_forall_abs_le ((abs_nonneg _).trans (hf 0)) fun _ => hf _

/-- **The `q`-derivative of the quenched pressure is `-(1/2) ∑_k E ⟨∂_kV⟩²`** (Gaussian
integration by parts in `z_k` and in `ξ_k`; the book's (5.101) in the single-replica form, with
`⟨∂_kV⟩²` the square of the Gibbs average). -/
theorem hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' : ℝ => ∫ z, Real.log (∫ ξ, Real.exp
        (V (fun k => √q' * z k + √(1 - q') * ξ k)) ∂(Measure.pi fun _ : Fin M => γ))
        ∂(Measure.pi fun _ : Fin M => γ))
      (-(1 / 2) * ∑ k, ∫ z, (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) ^ 2
        ∂(Measure.pi fun _ : Fin M => γ)) q := by
  refine (hasDerivAt_integral_log_integral_exp_field_q hV hq).congr_deriv ?_
  have hq0 : √q ≠ 0 := (Real.sqrt_pos.2 hq.1).ne'
  have hq1 : √(1 - q) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hq.2)).ne'
  have hi (z : Fin M → ℝ) (k : Fin M) : Integrable (fun ξ : Fin M → ℝ =>
      ξ k * V' k fun j => √q * z j + √(1 - q) * ξ j) ((Measure.pi fun _ : Fin M => γ).tilted
        fun ξ => V fun j => √q * z j + √(1 - q) * ξ j) :=
    integrable_tilted_of_ae_le (hV.measurable.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun _ => hV.le _) ((integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k)
        IsGaussian.integrable_id).mul_bdd ((hV.measurable_partial k).comp
          (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ => hV.abs_partial_le k _))
  have hΦ (k : Fin M) : Integrable (fun z : Fin M → ℝ =>
      (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) ∂((Measure.pi fun _ : Fin M => γ).tilted
        fun ξ => V fun j => √q * z j + √(1 - q) * ξ j)) ^ 2) (Measure.pi fun _ => γ) :=
    integrable_of_measurable_bound ((measurable_integral_tilted_field hV.measurable
      (hV.measurable_partial k) q).pow_const 2) (M := D ^ 2) fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_integral_tilted_field_le (hV.abs_partial_le k) q z) 2
  rw [Finset.mul_sum]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => (hΦ k).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [integral_neg, integral_finsetSum _ fun k _ => (hi z k).const_mul _, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_mul_partial_tilted_field_ξ hV q z k]
  field_simp
  ring

end FieldPath

section PairPath

variable {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- **The two-replica pair product of (5.101)**: for two replicas `τ 0, τ 1` sharing `z`,
`c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁} w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})`, `c = 1/(N+1)`,
`θⁱ_k = √q z_k + √(1-q) τ i k`. -/
noncomputable def decoupledPairProduct (N M : ℕ) (w : ℝ → ℝ → ℝ) (q : ℝ) (z : Fin M → ℝ)
    (τ : Fin 2 → Fin M → ℝ) : ℝ :=
  (1 / ((N : ℝ) + 1)) ^ 3 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, ∑ k₃ ∈ Finset.univ.erase k₁,
    w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
      w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃)

/-- The pair product is `c ∑_k ∂_kV(θ¹) ∂_kV(θ²)` for the V-statistics energy. -/
theorem decoupledPairProduct_eq (N M : ℕ) (w : ℝ → ℝ → ℝ) (q : ℝ) (z : Fin M → ℝ)
    (τ : Fin 2 → Fin M → ℝ) :
    decoupledPairProduct N M w q z τ = (1 / ((N : ℝ) + 1)) * ∑ k,
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 0 j) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 1 j) := by
  simp only [decoupledPairProduct, pairFieldPartial_def]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  ring

/-- For fixed `z`, the two-replica Gibbs average of the pair product is `c ∑_k ⟨∂_kV⟩²`: the two
replicas are independent given `z`. -/
theorem integral_decoupledPairProduct (hu : PairPotential u w w₁ D) (N M : ℕ) (q : ℝ)
    (z : Fin M → ℝ) :
    ∫ τ : Fin 2 → Fin M → ℝ, decoupledPairProduct N M w q z τ
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => γ).tilted
        fun ξ => pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun j => √q * z j + √(1 - q) * ξ j)) =
      (1 / ((N : ℝ) + 1)) * ∑ k, (∫ ξ, pairFieldPartial (1 / ((N : ℝ) + 1)) w k
        (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun j => √q * z j + √(1 - q) * ξ j))) ^ 2 := by
  set c : ℝ := 1 / ((N : ℝ) + 1) with hc
  have hV := hu.toField (M := M) c
  have hθm : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
    fun_prop
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => γ).tilted
      fun ξ => pairFieldEnergy c u (fun j => √q * z j + √(1 - q) * ξ j)) :=
    isProbabilityMeasure_tilted_of_ae_le (hV.measurable.comp hθm).aemeasurable
      (ae_of_all _ fun _ => hV.le _)
  have hPm (k : Fin M) : Measurable fun ξ : Fin M → ℝ =>
      pairFieldPartial c w k (fun j => √q * z j + √(1 - q) * ξ j) :=
    (hV.measurable_partial k).comp hθm
  simp_rw [decoupledPairProduct_eq]
  rw [integral_const_mul]
  congr 1
  have hint (k : Fin M) : Integrable (fun τ : Fin 2 → Fin M → ℝ =>
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 0 j) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 1 j))
      (Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
        pairFieldEnergy c u (fun j => √q * z j + √(1 - q) * ξ j)) :=
    integrable_of_measurable_bound
      (M := (|c| * M * D) * (|c| * M * D))
      (((hPm k).comp (measurable_pi_apply 0)).mul ((hPm k).comp (measurable_pi_apply 1)))
      (fun τ =>
        abs_mul_le_mul_of_abs_le (hV.abs_partial_le k _) (hV.abs_partial_le k _))
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_pi_mul_of_ne (fun _ => (Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
    pairFieldEnergy c u fun j => √q * z j + √(1 - q) * ξ j) (zero_ne_one' (Fin 2))
    (fun ξ => pairFieldPartial c w k fun j => √q * z j + √(1 - q) * ξ j)
    (fun ξ => pairFieldPartial c w k fun j => √q * z j + √(1 - q) * ξ j), sq]

/-- **(5.101)** The `q`-derivative of the pressure `p*_{N,M}(q)` is
`-(1/2) 𝔼⟨(1/(N+1))³ ∑_{k₁} ∑_{k₂≠k₁} ∑_{k₃≠k₁} w(θ¹_{k₁},θ¹_{k₂}) w(θ²_{k₁},θ²_{k₃})⟩`, the
average over two replicas sharing `z` (Gaussian integration by parts in `z_k` and `ξ_k`). -/
theorem hasDerivAt_pStar_q (hu : PairPotential u w w₁ D) {N M : ℕ} {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' : ℝ => pStar[N, M, u, q'])
      (-(1 / 2) * 𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q]) q := by
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  refine ((hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half hV hq).const_mul
    (1 / ((N : ℝ) + 1))).congr_deriv ?_
  simp_rw [integral_decoupledPairProduct hu N M q]
  have hVm := hV.measurable
  have hi (k : Fin M) : Integrable (fun z : Fin M → ℝ =>
      (∫ ξ, pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun j => √q * z j + √(1 - q) * ξ j))) ^ 2)
      (Measure.pi fun _ : Fin M => γ) :=
    integrable_of_measurable_bound (M := (|1 / ((N : ℝ) + 1)| * M * D) ^ 2)
      ((measurable_integral_tilted_field hVm (hV.measurable_partial k) q).pow_const 2)
      (fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_integral_tilted_field_le
            (fun S => hV.abs_partial_le k S) q z) 2)
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
  ring

end PairPath

/-- `q ↦ p*_{N,M}(q)` is continuous, for a bounded continuous `u`. -/
theorem continuous_pStar_q {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (huc : Continuous (uncurry u)) :
    Continuous fun q : ℝ => pStar[N, M, u, q] := by
  let c := 1 / ((N : ℝ) + 1)
  let P := Measure.pi fun _ : Fin M => γ
  let B := |c| / 2 * (M : ℝ) ^ 2 * D
  let V : (Fin M → ℝ) → ℝ := pairFieldEnergy c u
  have hVc : Continuous V := by
    have hfun : V = fun S : Fin M → ℝ =>
        c / 2 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, u (S k₁) (S k₂) :=
      funext fun S => pairFieldEnergy_def c u S
    rw [hfun]
    fun_prop
  have hVb (S : Fin M → ℝ) : |V S| ≤ B := by
    simpa only [V, pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin M)) S
  have hθq (z ξ : Fin M → ℝ) : Continuous fun q : ℝ =>
      fun k : Fin M => √q * z k + √(1 - q) * ξ k := by fun_prop
  have hθξ (q : ℝ) (z : Fin M → ℝ) : Continuous fun ξ : Fin M → ℝ =>
      fun k : Fin M => √q * z k + √(1 - q) * ξ k := by fun_prop
  have hθp (q : ℝ) : Continuous fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun k : Fin M => √q * p.1 k + √(1 - q) * p.2 k := by fun_prop
  -- the inner partition function is continuous in `q`, uniformly bounded
  have hinner (z : Fin M → ℝ) : Continuous fun q : ℝ =>
      Real.log (∫ ξ, Real.exp (V (fun k => √q * z k + √(1 - q) * ξ k)) ∂P) := by
    refine Continuous.log ?_ fun q => ?_
    · refine continuous_of_dominated (bound := fun _ => Real.exp B) (fun q => ?_)
        (fun q => ae_of_all _ fun ξ => ?_) (integrable_const _) (ae_of_all _ fun ξ => ?_)
      · exact (Real.continuous_exp.comp (hVc.comp (hθξ q z))).measurable.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hVb _))
      · exact (Real.continuous_exp.comp (hVc.comp (hθq z ξ)))
    · exact (integral_exp_pos_of_ae_le (C := B)
        ((hVc.comp (hθξ q z)).measurable.aemeasurable)
        (ae_of_all _ fun ξ => (le_abs_self _).trans (hVb _))).ne'
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => B) (fun q => ?_)
    (fun q => ae_of_all _ fun z => ?_) (integrable_const _) (ae_of_all _ fun z => hinner z)
  · refine Real.measurable_log.comp_aemeasurable ?_ |>.aestronglyMeasurable
    have hm := (Real.continuous_exp.comp (hVc.comp (hθp q))).measurable.stronglyMeasurable
    exact (hm.integral_prod_right').measurable.aemeasurable
  · rw [Real.norm_eq_abs]
    exact abs_log_integral_exp_le_of_ae_abs_le
      ((hVc.comp (hθξ q z)).measurable.aemeasurable) (ae_of_all _ fun ξ => hVb _)

/-- `q ↦ p*_{N,M}(q)` is continuous on `[0, 1]`. -/
theorem continuousOn_pStar_q {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (huc : Continuous (uncurry u)) :
    ContinuousOn (fun q : ℝ => pStar[N, M, u, q]) (Set.Icc 0 1) :=
  (continuous_pStar_q hu huc).continuousOn

end SpinGlasses
