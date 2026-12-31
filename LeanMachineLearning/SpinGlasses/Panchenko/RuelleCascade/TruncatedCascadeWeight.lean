/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogTsum
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.BolthausenSznitman
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks

/-!
# Cascade weights restricted to finitely many leaves

The normalized weights `cascadeWeight(r, u; α)` of a depth-`r` Ruelle probability cascade form a
positive probability vector almost surely. This file restricts them to a finite nonempty set of
leaves `L ⊆ Fin r → ℕ` and renormalizes (`truncatedCascadeWeight`), and it controls the price of the
truncation: the mean of `-log ∑_{β ∈ L} cascadeWeight(r, u; β)` is finite and tends to `0` as `L`
exhausts the leaves.

## Main declarations

* `SpinGlasses.ae_cascadeWeight_pos_and_hasSum`,
  `SpinGlasses.ae_cascadeLaw_cascadeWeight_pos_and_hasSum`: the normalized cascade weights are a
  positive probability vector almost surely.
* `SpinGlasses.truncatedCascadeWeight`, `SpinGlasses.truncatedCascadeWeight_of_pos`: normalized
  restriction of `cascadeWeight(r, u; ·)` to a finite nonempty leaf set `L`.
* `SpinGlasses.integrable_log_cascadeWeight_zero` and
  `SpinGlasses.tendsto_integral_neg_log_sum_cascadeWeight`: the expected truncation penalty
  `𝔼[-log ∑_{β ∈ L} cascadeWeight(r, u; β)]` is finite and tends to `0` as `L → atTop`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace SpinGlasses

section AlmostSure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ} {ζ : ℕ → ℝ}
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}

/-- **The normalized weights of a cascade are a positive probability vector,** almost surely. -/
theorem ae_cascadeWeight_pos_and_hasSum (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P) :
    ∀ᵐ ω ∂P, (∀ α, 0 < cascadeWeight(r, u ω; α)) ∧
      HasSum (fun α => cascadeWeight(r, u ω; α)) 1 := by
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu] with ω ⟨h1, h2⟩
  have h0 : ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0 := fun h =>
    h1 _ (tsum_eq_zero_iff.1 h fun _ => 0)
  have hsum : ∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) = 1 := by
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel h0 h2.ne
  have hne (α : Fin r → ℕ) := ne_top_of_tsum_ne_top (hsum ▸ ENNReal.one_ne_top) α
  refine ⟨fun α => ENNReal.toReal_pos (ENNReal.div_pos (h1 α) h2.ne).ne' (hne α), ?_⟩
  have h := (ENNReal.summable_toReal (hsum ▸ ENNReal.one_ne_top)).hasSum
  rwa [← ENNReal.tsum_toReal_eq hne, hsum, ENNReal.toReal_one] at h

/-- `ae_cascadeWeight_pos_and_hasSum` for the cascade law itself, with the cascade as the
variable. -/
theorem ae_cascadeLaw_cascadeWeight_pos_and_hasSum (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) :
    ∀ᵐ u_c ∂cascadeLaw(ζ), (∀ α, 0 < cascadeWeight(r, u_c; α)) ∧
      HasSum (fun α => cascadeWeight(r, u_c; α)) 1 :=
  ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono HasLaw.id

end AlmostSure

/-- Normalized truncated cascade weights on a finite nonempty set of leaves `L ⊆ Fin r → ℕ`,
with a fallback uniform weight on the null event where the total weight on `L` is not positive. -/
noncomputable def truncatedCascadeWeight {r : ℕ} (L : Finset (Fin r → ℕ))
    (u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (α : L) : ℝ :=
  if 0 < ∑ β ∈ L, cascadeWeight(r, u; β) then
    cascadeWeight(r, u; α.val) / ∑ β ∈ L, cascadeWeight(r, u; β)
  else
    (L.card : ℝ)⁻¹

/-- When the weights in `L` have a positive total, `truncatedCascadeWeight` is their
normalization. -/
theorem truncatedCascadeWeight_of_pos {r : ℕ} {L : Finset (Fin r → ℕ)}
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β)) (α : L) :
    truncatedCascadeWeight L u α = cascadeWeight(r, u; α.val) / ∑ β ∈ L,
        cascadeWeight(r, u; β) := by
  simp only [truncatedCascadeWeight, hS, ↓reduceIte]

theorem truncatedCascadeWeight_pos {r : ℕ} {L : Finset (Fin r → ℕ)} [Nonempty L]
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α)) (α : L) :
    0 < truncatedCascadeWeight L u α := by
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β) := Finset.sum_pos (fun β _ => hpos β) hL
  rw [truncatedCascadeWeight_of_pos hS]
  exact div_pos (hpos α.val) hS

theorem sum_truncatedCascadeWeight {r : ℕ} {L : Finset (Fin r → ℕ)} [Nonempty L]
    (u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) :
    ∑ α : L, truncatedCascadeWeight L u α = 1 := by
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  by_cases hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β)
  · simp only [truncatedCascadeWeight_of_pos hS, ← Finset.sum_div]
    rw [Finset.sum_coe_sort L (fun α => cascadeWeight(r, u; α)), div_self hS.ne']
  · simp only [truncatedCascadeWeight, hS, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL.card_ne_zero)

theorem measurable_truncatedCascadeWeight {r : ℕ} (L : Finset (Fin r → ℕ)) (α : L) :
    Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ => truncatedCascadeWeight L u α := by
  simp only [truncatedCascadeWeight]
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

/-- **Integrability of `log (cascadeWeight(r, u; 0))`** for a depth-`r` Ruelle cascade. -/
theorem integrable_log_cascadeWeight_zero {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) :
    Integrable (fun u => Real.log (cascadeWeight(r, u; (fun _ : Fin r => (0 : ℕ)))))
      cascadeLaw(ζ) := by
  have htot := integrable_log_tsum_cascade hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))
  have hnum : Integrable (fun u =>
      ∑ i : Fin r, Real.log (leafLabel u (fun _ : Fin r => (0 : ℕ)) i).toReal) cascadeLaw(ζ) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hv := hasLaw_cascade_vertex (HasLaw.id (μ := cascadeLaw(ζ)))
      ⟨i.val, Fin.take i.val i.isLt.le (fun _ : Fin r => (0 : ℕ))⟩
    exact hv.integrable_log_zero (hζ0 i.val i.isLt) (hζ1 i.val i.isLt)
  refine (hnum.sub htot).congr ?_
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
    with u hu
  have h0_ne : (∏ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i) ≠ 0 := hu.1 _
  have hsum_ne0 : (∑' β : Fin r → ℕ, ∏ i, leafLabel u β i) ≠ 0 :=
    fun h => h0_ne (tsum_eq_zero_iff.1 h _)
  have hsum_top : (∑' β : Fin r → ℕ, ∏ i, leafLabel u β i) ≠ ∞ := hu.2.ne
  have hprod_top : (∏ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i) ≠ ∞ :=
    ne_top_of_le_ne_top hsum_top (le_tsum (fun β : Fin r → ℕ => ∏ i, leafLabel u β i) _)
  have hi_ne0 : ∀ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i ≠ 0 :=
    fun i hi => h0_ne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hi_top : ∀ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i ≠ ∞ := fun i hi =>
    hprod_top (by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
      exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ => hi_ne0 j))
  simp only [Pi.sub_apply]
  rw [ENNReal.toReal_div,
    Real.log_div (ENNReal.toReal_ne_zero.2 ⟨h0_ne, hprod_top⟩)
      (ENNReal.toReal_ne_zero.2 ⟨hsum_ne0, hsum_top⟩),
    ENNReal.toReal_prod,
    Real.log_prod fun i _ => ENNReal.toReal_ne_zero.2 ⟨hi_ne0 i, hi_top i⟩]
  rfl

/-- **Integrability of `-log ∑_{β ∈ L} cascadeWeight(r, u; β)`** whenever `(fun _ => 0) ∈ L`. -/
theorem integrable_neg_log_sum_cascadeWeight {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L) :
    Integrable (fun u => -Real.log (∑ β ∈ L, cascadeWeight(r, u; β))) cascadeLaw(ζ) := by
  have hae := ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono
  have hlog0 := integrable_log_cascadeWeight_zero hζ0 hζ1 hmono
  refine hlog0.abs.mono'
    (by fun_prop : Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      -Real.log (∑ β ∈ L, cascadeWeight(r, u; β))).aestronglyMeasurable ?_
  filter_upwards [hae] with u ⟨hpos, hsum⟩
  rw [Real.norm_eq_abs, abs_neg]
  exact Real.abs_log_sum_le_abs_log_of_tsum_le_one (fun i => (hpos i).le) hsum.summable
      hsum.tsum_eq.le h0L (hpos _)

/-- **The expected truncation penalty `𝔼[-log ∑_{β ∈ L} cascadeWeight(r, u; β)]` tends to `0`**
as `L → atTop` in `Finset (Fin r → ℕ)`. -/
theorem tendsto_integral_neg_log_sum_cascadeWeight {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u, -Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) ∂cascadeLaw(ζ))
      atTop (𝓝 0) := by
  have hae := ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono
  have h := (tendsto_integral_log_sum_of_hasSum_one (a₀ := fun _ : Fin r => (0 : ℕ))
    (fun β => (by fun_prop : Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      cascadeWeight(r, u; β)).aemeasurable)
    (hae.mono fun u h => ⟨fun β => (h.1 β).le, h.2⟩) (hae.mono fun u h => h.1 _)
    (integrable_log_cascadeWeight_zero hζ0 hζ1 hmono)).neg
  rw [neg_zero] at h
  exact h.congr fun L => (integral_neg _).symm


end SpinGlasses
