/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.FreeEntropyLimit
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Adding one spin to the random field Ising model

Krzakala--Zdeborová, Exercise 2.2 (1).  Summing out the last spin of the system of `N + 1` spins
with fields `(h, h')` (`MeasureTheory.sum_exp_fin_snoc_cavity`;
its logarithm is `log_rfimPartition_snoc_eq`, from
`MeasureTheory.log_sum_exp_fin_snoc_cavity`) gives exactly
`Z_{N+1} = ∑_ρ exp (A ρ) 2 cosh (L ρ)` with `A ρ = β S² / (2 (N + 1)) + β / (2 (N + 1)) + β ∑ ρᵢ hᵢ`
and `L ρ = β (h' + S / (N + 1))`, where `S = ∑ ρᵢ`.  Comparing with the Gibbs average of the book,
`log Z_{N+1} - log Z_N = log ⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩_N + o (1)`, the error is at most
`2 β / (N + 1)` for every field configuration (`abs_log_rfimPartition_snoc_sub_le`).
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {N : ℕ} (β : ℝ)

/-- The partition function of `N + 1` spins with fields `Fin.snoc h h'` is the full sum over
`Fin (N + 1) → ℤˣ` of `exp (A ρ + σ_last L ρ)`, with `ρ` the first `N` spins: the shape to which
the general cavity identities of `ForMathlib.Probability.Gibbs.IsingCavityIdentity` apply. -/
theorem rfimPartition_snoc_eq_sum (h : Fin N → ℝ) (h' : ℝ) :
    rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h') = ∑ σ : Fin (N + 1) → ℤˣ,
      Real.exp ((β / (2 * ((N : ℝ) + 1)) * (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) ^ 2 +
          β / (2 * ((N : ℝ) + 1)) + ∑ i : Fin N, β * ((σ i.castSucc : ℤ) : ℝ) * h i) +
        ((σ (Fin.last N) : ℤ) : ℝ) *
          (β * (h' + (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) / ((N : ℝ) + 1)))) := by
  have hsq : ∀ s : ℤˣ, ((s : ℤ) : ℝ) ^ 2 = 1 := Int.cast_units_sq
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one]
  have h1 := hsq (σ (Fin.last N))
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (β * 2⁻¹ * ((N : ℝ) + 1)⁻¹) * h1

/-- **One added spin: the partition function.** The partition function of `N + 1` spins with fields
`Fin.snoc h h'` is the sum over the old spins of `exp (A ρ) 2 cosh (L ρ)`. -/
theorem rfimPartition_snoc_eq (h : Fin N → ℝ) (h' : ℝ) :
    rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h') = ∑ ρ : Fin N → ℤˣ,
      Real.exp (β / (2 * ((N : ℝ) + 1)) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
        ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) *
      (2 * Real.cosh (β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1)))) := by
  rw [rfimPartition_snoc_eq_sum, MeasureTheory.sum_exp_fin_snoc_cavity N
    (fun ρ => β / (2 * ((N : ℝ) + 1)) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
      ∑ i, β * ((ρ i : ℤ) : ℝ) * h i)
    (fun ρ => β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

/-- **One added spin: the logarithmic cavity identity** (the random field Ising analogue of
Talagrand's Eq. (1.176), `MeasureTheory.log_sum_exp_fin_snoc_cavity`):
`log Z_{N+1} = log 2 + log Z' + log ⟨cosh L⟩'`, where `Z' = ∑_ρ exp (A ρ)` and `⟨·⟩'` is the Gibbs
average with energy `A`. -/
theorem log_rfimPartition_snoc_eq (h : Fin N → ℝ) (h' : ℝ) :
    Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h')) = Real.log 2 +
      Real.log (∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * ((N : ℝ) + 1)) *
          (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
          ∑ i, β * ((ρ i : ℤ) : ℝ) * h i)) +
      Real.log (∫ ρ : Fin N → ℤˣ, Real.cosh (β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1)))
        ∂MeasureTheory.Measure.count.tilted (fun ρ => β / (2 * ((N : ℝ) + 1)) *
          (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
          ∑ i, β * ((ρ i : ℤ) : ℝ) * h i)) := by
  rw [rfimPartition_snoc_eq_sum]
  exact MeasureTheory.log_sum_exp_fin_snoc_cavity N
    (fun ρ => β / (2 * ((N : ℝ) + 1)) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
      ∑ i, β * ((ρ i : ℤ) : ℝ) * h i)
    (fun ρ => β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1)))

/-- **One configuration of the old spins.** Replacing `N` by `N + 1` in the energy and in the local
field of a configuration with spin sum `s`, `|s| ≤ N`, changes the exponent of the cavity formula by
at most `2 β / (N + 1)`. -/
private theorem abs_cavity_exponent_sub_le {β : ℝ} (hβ : 0 ≤ β) (hN : N ≠ 0) {s : ℝ}
    (hs : |s / N| ≤ 1) (h' : ℝ) :
    |β / (2 * ((N : ℝ) + 1)) * s ^ 2 + β / (2 * ((N : ℝ) + 1)) +
          Real.log (2 * Real.cosh (β * (h' + s / ((N : ℝ) + 1)))) -
        (β / (2 * N) * s ^ 2 + -(β / 2) * (s / N) ^ 2 +
          Real.log (2 * Real.cosh (β * (s / N + h'))))| ≤ 2 * (β / ((N : ℝ) + 1)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hquad : β / (2 * ((N : ℝ) + 1)) * s ^ 2 + β / (2 * ((N : ℝ) + 1)) -
      (β / (2 * N) * s ^ 2 + -(β / 2) * (s / N) ^ 2) =
      β / ((N : ℝ) + 1) * (((s / N) ^ 2 + 1) / 2) := by
    field_simp
    ring
  have hcosh : |Real.log (2 * Real.cosh (β * (h' + s / ((N : ℝ) + 1)))) -
      Real.log (2 * Real.cosh (β * (s / N + h')))| ≤ β / ((N : ℝ) + 1) := by
    rw [Real.log_two_mul_cosh, Real.log_two_mul_cosh, add_sub_add_left_eq_sub]
    refine (Real.abs_log_cosh_sub_log_cosh_le _ _).trans ?_
    have e : β * (h' + s / ((N : ℝ) + 1)) - β * (s / N + h') =
        -(β / ((N : ℝ) + 1) * (s / N)) := by
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hs
  have hsq : |((s / N) ^ 2 + 1) / 2| ≤ 1 := by
    have := (sq_le_one_iff_abs_le_one _).2 hs
    rw [abs_of_nonneg (by positivity)]
    linarith
  rw [add_sub_add_comm, hquad, two_mul (β / ((N : ℝ) + 1))]
  refine (abs_add_le _ _).trans (add_le_add ?_ hcosh)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / ((N : ℝ) + 1))]
  exact mul_le_of_le_one_right (by positivity) hsq

/-- **The cavity formula for the free entropy increment, with its error** (Krzakala--Zdeborová,
Exercise 2.2 (1)). For `β ≥ 0`, `N ≥ 1` and all fields `h`, `h'`,
`log Z_{N+1} - log Z_N` differs from `log ⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩_N` by at most
`2 β / (N + 1)`, where `S̄ = ∑ ρᵢ / N` and `⟨·⟩_N` is the Gibbs average of the `N`-spin system, with
weights `rfimGibbsWeight β h`. -/
theorem abs_log_rfimPartition_snoc_sub_le {β : ℝ} (hβ : 0 ≤ β) (hN : N ≠ 0) (h : Fin N → ℝ)
    (h' : ℝ) :
    |Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h')) -
        Real.log (rfimPartition β h) - Real.log (∑ ρ, rfimGibbsWeight β h ρ *
        (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
          (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h')))))| ≤
      2 * (β / ((N : ℝ) + 1)) := by
  have hexp (y x : ℝ) :
      Real.exp y * (2 * Real.cosh x) = Real.exp (y + Real.log (2 * Real.cosh x)) := by
    rw [Real.exp_add, Real.exp_log (mul_pos two_pos (Real.cosh_pos x))]
  have hT : ∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
        ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) *
      (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
        (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h')))) =
      ∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
        -(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 +
        Real.log (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h'))) +
        ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) := Finset.sum_congr rfl fun ρ _ => by
    rw [hexp, ← Real.exp_add]
    congr 1
    ring
  have hU : rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h') =
      ∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * ((N : ℝ) + 1)) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
        β / (2 * ((N : ℝ) + 1)) +
        Real.log (2 * Real.cosh (β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1)))) +
        ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) := by
    rw [rfimPartition_snoc_eq]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hexp, add_right_comm]
  have hT0 : 0 < ∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
      -(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 +
      Real.log (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h'))) +
      ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := Real.log_div hT0.ne' (rfimPartition_pos β h).ne'
  rw [sum_rfimGibbsWeight_mul, hT, hlog, hU]
  refine (congrArg abs (sub_sub_sub_cancel_right _ _ _)).trans_le ?_
  exact abs_log_sum_exp_sub_le_of_forall _ _ _ fun ρ =>
    abs_cavity_exponent_sub_le hβ hN (abs_sum_units_div_le_one ρ) h'

section Expectation

open MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The logarithm of the cavity average is integrable for i.i.d. fields with a finite first
moment. -/
theorem integrable_log_rfim_cavity (hμ : Integrable id μ) {β : ℝ} (hβ : 0 ≤ β)
    (hN : N ≠ 0) :
    Integrable (fun p : (Fin N → ℝ) × ℝ => Real.log (∑ ρ, rfimGibbsWeight β p.1 ρ *
        (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
          (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + p.2))))))
      ((Measure.pi fun _ : Fin N => μ).prod μ) := by
  set P : Measure ((Fin N → ℝ) × ℝ) := (Measure.pi fun _ : Fin N => μ).prod μ with hP
  have hmp := (measurePreserving_finSuccProd μ N).symm
  set a : (Fin N → ℝ) × ℝ → ℝ := fun p =>
    Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) with ha
  set b : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (rfimPartition β p.1) with hb
  set c : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (∑ ρ, rfimGibbsWeight β p.1 ρ *
        (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
          (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + p.2))))) with hc
  have hcm : Measurable c := by
    refine Measurable.log ?_
    fun_prop
  have ha_int : Integrable a P := by
    have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (integrable_log_rfimPartition (β := β) hμ (N + 1))
    simpa [Function.comp_def, ha] using this
  have hb_int : Integrable b P :=
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin N => μ)
      (ν := μ)).integrable_comp_of_integrable (integrable_log_rfimPartition (β := β) hμ N)
  have hbound : ∀ p, |a p - b p - c p| ≤ 2 * (β / ((N : ℝ) + 1)) := fun p =>
    abs_log_rfimPartition_snoc_sub_le hβ hN p.1 p.2
  refine ((ha_int.abs.add hb_int.abs).add (integrable_const (2 * (β / ((N : ℝ) + 1))))).mono'
    hcm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h1 := abs_le.1 (hbound p)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le]
  constructor <;> cases abs_cases (a p) <;> cases abs_cases (b p) <;> linarith [h1.1, h1.2]

/-- **The cavity formula in expectation** (Krzakala--Zdeborová, Exercise 2.2 (1)): for i.i.d.
fields with a finite first moment, `E log Z_{N+1} - E log Z_N` differs from
`E log ⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩_N` by at most `2 β / (N + 1)`, where `h'` is an
independent field with the same law. -/
theorem abs_integral_log_rfimPartition_succ_sub_le (hμ : Integrable id μ) {β : ℝ} (hβ : 0 ≤ β)
    (hN : N ≠ 0) :
    |∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin (N + 1) => μ) -
        ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ) -
        ∫ p, Real.log (∑ ρ, rfimGibbsWeight β p.1 ρ *
          (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
            (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + p.2)))))
          ∂((Measure.pi fun _ : Fin N => μ).prod μ)| ≤ 2 * (β / ((N : ℝ) + 1)) := by
  set P : Measure ((Fin N → ℝ) × ℝ) := (Measure.pi fun _ : Fin N => μ).prod μ with hP
  have hmp := (measurePreserving_finSuccProd μ N).symm
  set a : (Fin N → ℝ) × ℝ → ℝ := fun p =>
    Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) with ha
  set b : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (rfimPartition β p.1) with hb
  set c : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (∑ ρ, rfimGibbsWeight β p.1 ρ *
      (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
        (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + p.2))))) with hc
  have ha_int : Integrable a P := by
    have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (integrable_log_rfimPartition (β := β) hμ (N + 1))
    simpa [Function.comp_def, ha] using this
  have hA : ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin (N + 1) => μ) =
      ∫ p, a p ∂P := by
    rw [← hmp.integral_comp' (fun h : Fin (N + 1) → ℝ => Real.log (rfimPartition β h))]
    simp only [MeasurableEquiv.finSuccProd_symm_apply, ha]
    rfl
  have hb_int : Integrable b P :=
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin N => μ)
      (ν := μ)).integrable_comp_of_integrable (integrable_log_rfimPartition (β := β) hμ N)
  have hB : ∫ h, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ) = ∫ p, b p ∂P := by
    rw [hb, hP, integral_fun_fst (fun h => Real.log (rfimPartition β h))]
    simp
  have hbound : ∀ p, |a p - b p - c p| ≤ 2 * (β / ((N : ℝ) + 1)) := fun p =>
    abs_log_rfimPartition_snoc_sub_le hβ hN p.1 p.2
  have hc_int : Integrable c P := integrable_log_rfim_cavity hμ hβ hN
  have hab : Integrable (fun p => a p - b p) P := ha_int.sub hb_int
  rw [hA, hB, ← integral_sub ha_int hb_int, ← integral_sub hab hc_int]
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun p => a p - b p - c p)
    (C := 2 * (β / ((N : ℝ) + 1))) (ae_of_all _ fun p => by simpa using hbound p)
  simpa using this

end Expectation

end SpinGlasses
