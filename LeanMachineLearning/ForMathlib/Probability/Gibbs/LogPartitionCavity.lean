/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartition

/-!
# The derivative of the expected log-partition function along an interpolation

The log-partition companion of `Gibbs/CavityPath.lean`: for the energy
`D + ∑ₖ sₖ(r) Zₖ Xₖ + ∑ⱼ cⱼ(r) X'ⱼ` with `Z` centered jointly Gaussian,
`d/dr 𝔼 log ∫ e^{energy} dμ = ∑ₖₗ sₖ' sₗ 𝔼[ZₖZₗ] 𝔼(⟨XₖXₗ⟩ - ⟨Xₖ⟩⟨Xₗ⟩) + ∑ⱼ cⱼ' 𝔼⟨X'ⱼ⟩`.
This is the computation behind Eq. (1.393) of Talagrand's book.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K Ks : Type*} [MeasurableSpace α] [Fintype K] [Fintype Ks]
  {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
  {D : α → ℝ} {X : K → α → ℝ} {Xs : Ks → α → ℝ} {Eb B : ℝ}

/-- The Gibbs law with energy `D + ∑ₗ zₗ X̃ₗ`, where `X̃ = X ⊕ Xs` collects the features. -/
local notation "ν[" z "]" =>
  μ.tilted fun a => D a + Finset.sum Finset.univ fun l => z l * Sum.elim X Xs l a

/-- **The derivative of the expected log-partition function along a Gaussian interpolation.**
The path of parameters is `(sₖ(r) Zₖ)ₖ ⊕ (cⱼ(r))ⱼ`. -/
theorem hasDerivAt_integral_log_partition_cavity_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    {Z : K → Ω → ℝ} (hZ : HasGaussianLaw (fun ω k => Z k ω) P)
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    {s s' : K → ℝ → ℝ} {c c' : Ks → ℝ → ℝ} {t δ C : ℝ} (hδ : 0 < δ)
    (hs : ∀ k, ∀ r ∈ Metric.ball t δ, HasDerivAt (s k) (s' k r) r)
    (hc : ∀ j, ∀ r ∈ Metric.ball t δ, HasDerivAt (c j) (c' j r) r)
    (hsC : ∀ k, ∀ r ∈ Metric.ball t δ, |s' k r| ≤ C)
    (hcC : ∀ j, ∀ r ∈ Metric.ball t δ, |c' j r| ≤ C) :
    HasDerivAt (fun r => ∫ ω, Real.log (∫ a, Real.exp (D a + ∑ l : K ⊕ Ks,
        Sum.elim (fun k => s k r * Z k ω) (fun j => c j r) l * Sum.elim X Xs l a) ∂μ) ∂P)
      (∑ k, ∑ l, s' k t * s l t * (∫ ω, Z k ω * Z l ω ∂P) *
          ∫ ω, (∫ a, X k a * X l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t] -
            (∫ a, X k a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) *
              ∫ a, X l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) ∂P +
        ∑ j, c' j t *
          ∫ ω, ∫ a, Xs j a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t] ∂P) t := by
  have := hZ.isProbabilityMeasure
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hXm : ∀ l, Measurable (Sum.elim X Xs l) := Sum.forall.2 ⟨hX, hXs⟩
  have hXb' : ∀ l a, |Sum.elim X Xs l a| ≤ B := Sum.forall.2 ⟨hXb, hXsb⟩
  have hzm (r : ℝ) := aemeasurable_cavity_path hZ.aemeasurable (fun k => s k r) fun j => c j r
  have hzi : ∀ l, Integrable (fun ω => Sum.elim (fun k => s k t * Z k ω) (fun j => c j t) l) P :=
    Sum.forall.2 ⟨fun k => (hZ.eval k).integrable.const_mul (s k t), fun j => integrable_const _⟩
  refine (hasDerivAt_integral_log_partition_path (μ := μ) hD hXm hDb hXb' hδ
    (fun ω r hr => hasDerivAt_cavity_path hs hc (fun k => Z k ω) hr) hzm hzi
    (integrable_cavity_path_bound (fun k => (hZ.eval k).integrable) C)
    (fun ω r hr => abs_cavity_path_deriv_le hsC hcC hr fun k => Z k ω)).congr_deriv ?_
  refine (integral_sum_elim_mul_eq (fun k => (hZ.eval k).integrable) (fun k => s' k t)
    (fun j => c' j t)
    (g := fun l ω =>
      ∫ a, Sum.elim X Xs l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t])
    (fun l => ((continuous_integral_tilted_linear (μ := μ) hD hXm (hXm l) hDb hXb'
      (hXb' l)).measurable.comp_aemeasurable (hzm t)).aestronglyMeasurable)
    fun l ω => abs_integral_tilted_le_of_forall_abs_le ((abs_nonneg _).trans (hXb' l a₀))
      (hXb' l)).trans ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_cavity_path_ibp hD hX hXs (hX k) hDb hXb hXsb (hXb k) hZ hmean,
    Finset.mul_sum]
  simp only [mul_assoc]

/-- **Continuity of the expected log-partition function along an interpolation.** If the
coefficients `sₖ`, `cⱼ` of the energy are continuous and the `Zₖ` are integrable, then
`r ↦ 𝔼 log ∫ e^{energy} dμ` is continuous. No differentiability of the coefficients is needed, so
this covers the endpoints of paths with coefficients `√t` and `√(1 - t)`. -/
theorem continuous_integral_log_partition_cavity_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hXb : ∀ k, ∃ B, ∀ a, |X k a| ≤ B) (hXsb : ∀ j, ∃ B, ∀ a, |Xs j a| ≤ B)
    {Z : K → Ω → ℝ} (hZ : ∀ k, Integrable (Z k) P) {s : K → ℝ → ℝ} {c : Ks → ℝ → ℝ}
    (hs : ∀ k, Continuous (s k)) (hc : ∀ j, Continuous (c j)) {E : ℝ → Ω → α → ℝ}
    (hE : ∀ r ω a, E r ω a = ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) :
    Continuous fun r => ∫ ω, Real.log (∫ a, Real.exp (E r ω a) ∂μ) ∂P := by
  choose BX hBX using hXb
  choose BXs hBXs using hXsb
  obtain ⟨B, hB⟩ := Finite.exists_le (Sum.elim BX BXs)
  have hXm : ∀ l, Measurable (Sum.elim X Xs l) := Sum.forall.2 ⟨hX, hXs⟩
  have hXb : ∀ l a, |Sum.elim X Xs l a| ≤ B := Sum.forall.2
    ⟨fun k a => (hBX k a).trans (hB (.inl k)), fun j a => (hBXs j a).trans (hB (.inr j))⟩
  have hD : Measurable fun _ : α => (0 : ℝ) := measurable_const
  have hDb : ∀ _ : α, |(0 : ℝ)| ≤ 0 := fun _ => abs_zero.le
  have hE' (r : ℝ) (ω : Ω) (a : α) : E r ω a = 0 + ∑ l,
      Sum.elim (fun k => s k r * Z k ω) (fun j => c j r) l * Sum.elim X Xs l a := by
    simp only [hE, zero_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hz (ω : Ω) : Continuous fun r => Sum.elim (fun k => s k r * Z k ω) fun j => c j r :=
    continuous_pi (Sum.forall.2 ⟨fun k => (hs k).mul continuous_const, hc⟩)
  have hzm (r : ℝ) := aemeasurable_cavity_path
    (aemeasurable_pi_iff.2 fun k => (hZ k).aemeasurable) (fun k => s k r) fun j => c j r
  simp only [hE']
  refine continuous_integral_log_partition_path hD hXm hDb hXb hz hzm fun r₀ =>
    ⟨fun ω => ∑ k, (|s k r₀| + 1) * |Z k ω| + ∑ j, (|c j r₀| + 1),
      (integrable_finsetSum _ fun k _ => (hZ k).abs.const_mul _).add (integrable_const _), ?_⟩
  filter_upwards [eventually_all.2 fun k => (hs k).abs.continuousAt.eventually_lt
    continuousAt_const (lt_add_one |s k r₀|), eventually_all.2 fun j =>
    (hc j).abs.continuousAt.eventually_lt continuousAt_const (lt_add_one |c j r₀|)] with r h1 h2 ω
  rintro (k | j)
  · refine ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h1 k).le (abs_nonneg _))).trans
      ((Finset.single_le_sum (f := fun k => (|s k r₀| + 1) * |Z k ω|) (fun _ _ => by positivity)
        (Finset.mem_univ k)).trans (le_add_of_nonneg_right (by positivity)))
  · exact (h2 j).le.trans ((Finset.single_le_sum (f := fun j => |c j r₀| + 1)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (by positivity)))

end MeasureTheory
