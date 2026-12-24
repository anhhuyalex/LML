/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPath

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

end MeasureTheory
