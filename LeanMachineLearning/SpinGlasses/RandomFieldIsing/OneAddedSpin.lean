/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Gibbs.CavityIdentity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.FreeEntropyLimit
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging

/-!
# Adding one spin to the random field Ising model

Krzakala--Zdeborová, Exercise 2.2 (1).  Summing out the last spin of the system of `N + 1` spins
with fields `(h, h')` (`SpinGlasses.sum_exp_fin_snoc_cavity`;
its logarithm is `log_rfimPartition_snoc_eq`, from
`SpinGlasses.log_sum_exp_fin_snoc_cavity`) gives exactly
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
the general cavity identities of `SpinGlasses.Gibbs.CavityIdentity` apply. -/
theorem rfimPartition_snoc_eq_sum (h : Fin N → ℝ) (h' : ℝ) :
    rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h') = ∑ σ : Fin (N + 1) → ℤˣ,
      Real.exp ((β / (2 * ((N : ℝ) + 1)) * (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) ^ 2 +
          β / (2 * ((N : ℝ) + 1)) + ∑ i : Fin N, β * ((σ i.castSucc : ℤ) : ℝ) * h i) +
        ((σ (Fin.last N) : ℤ) : ℝ) *
          (β * (h' + (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) / ((N : ℝ) + 1)))) := by
  have hsq : ∀ s : ℤˣ, ((s : ℤ) : ℝ) ^ 2 = 1 := fun s => by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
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
  rw [rfimPartition_snoc_eq_sum, sum_exp_fin_snoc_cavity N
    (fun ρ => β / (2 * ((N : ℝ) + 1)) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
      ∑ i, β * ((ρ i : ℤ) : ℝ) * h i)
    (fun ρ => β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

/-- **One added spin: the logarithmic cavity identity** (the random field Ising analogue of
Talagrand's Eq. (1.176), `SpinGlasses.log_sum_exp_fin_snoc_cavity`):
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
  exact log_sum_exp_fin_snoc_cavity N
    (fun ρ => β / (2 * ((N : ℝ) + 1)) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + β / (2 * ((N : ℝ) + 1)) +
      ∑ i, β * ((ρ i : ℤ) : ℝ) * h i)
    (fun ρ => β * (h' + (∑ i, ((ρ i : ℤ) : ℝ)) / ((N : ℝ) + 1)))

/-- **The cavity average** `⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩_N` of the random field Ising
model with `N` spins, `S̄ = ∑ ρᵢ / N`: the Gibbs average, in the system with fields `h`, of the
effect of one added spin in the field `h'` (Krzakala--Zdeborová, Exercise 2.2 (1)). -/
noncomputable def rfimCavityAverage (β : ℝ) (h : Fin N → ℝ) (h' : ℝ) : ℝ :=
  (∑ ρ : Fin N → ℤˣ,
      Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) *
        (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
          (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h'))))) / rfimPartition β h

/-- **The cavity formula for the free entropy increment, with its error** (Krzakala--Zdeborová,
Exercise 2.2 (1)). For `β ≥ 0`, `N ≥ 1` and all fields `h`, `h'`,
`log Z_{N+1} - log Z_N` differs from `log ⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩_N` by at most
`2 β / (N + 1)`, where `S̄ = ∑ ρᵢ / N` and `⟨·⟩_N` is the Gibbs average of the `N`-spin system. -/
theorem abs_log_rfimPartition_snoc_sub_le {β : ℝ} (hβ : 0 ≤ β) (hN : N ≠ 0) (h : Fin N → ℝ)
    (h' : ℝ) :
    |Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h')) -
        Real.log (rfimPartition β h) - Real.log (rfimCavityAverage β h h')| ≤
      2 * (β / ((N : ℝ) + 1)) := by
  unfold rfimCavityAverage
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set c : ℝ := β / ((N : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := div_nonneg hβ hN1.le
  set S : (Fin N → ℤˣ) → ℝ := fun ρ => ∑ i, ((ρ i : ℤ) : ℝ) with hS
  have habs : ∀ ρ, |S ρ / N| ≤ 1 := fun ρ => by
    rw [abs_div, abs_of_pos hN', div_le_one hN']
    calc |S ρ| ≤ ∑ i, |((ρ i : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = N := by
        have : ∀ i, |((ρ i : ℤ) : ℝ)| = 1 := fun i => by
          rcases Int.units_eq_one_or (ρ i) with h | h <;> simp [h]
        simp [this]
  set A : (Fin N → ℤˣ) → ℝ := fun ρ => β / (2 * N) * S ρ ^ 2 + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i
    with hA
  set T : (Fin N → ℤˣ) → ℝ := fun ρ => Real.exp (A ρ) *
    (Real.exp (-(β / 2) * (S ρ / N) ^ 2) * (2 * Real.cosh (β * (S ρ / N + h')))) with hT
  set U : (Fin N → ℤˣ) → ℝ := fun ρ => Real.exp (β / (2 * ((N : ℝ) + 1)) * S ρ ^ 2 +
    β / (2 * ((N : ℝ) + 1)) + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) *
      (2 * Real.cosh (β * (h' + S ρ / ((N : ℝ) + 1)))) with hU
  have hTpos : ∀ ρ, 0 < T ρ := fun ρ => by
    simp only [hT]; exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _)
      (mul_pos two_pos (Real.cosh_pos _)))
  have hUpos : ∀ ρ, 0 < U ρ := fun ρ => by
    simp only [hU]; exact mul_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))
  have hlog : ∀ ρ, -c ≤ Real.log (U ρ) - Real.log (T ρ) ∧
      Real.log (U ρ) - Real.log (T ρ) ≤ 2 * c := fun ρ => by
    have hcosh : ∀ x : ℝ, Real.log (2 * Real.cosh x) = Real.log 2 + Real.log (Real.cosh x) :=
      fun x => by rw [Real.log_mul two_ne_zero (Real.cosh_pos x).ne']
    have eU : Real.log (U ρ) = β / (2 * ((N : ℝ) + 1)) * S ρ ^ 2 + β / (2 * ((N : ℝ) + 1)) +
        ∑ i, β * ((ρ i : ℤ) : ℝ) * h i +
          Real.log (2 * Real.cosh (β * (h' + S ρ / ((N : ℝ) + 1)))) := by
      simp only [hU]
      rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos two_pos (Real.cosh_pos _)).ne',
        Real.log_exp]
    have eT : Real.log (T ρ) = A ρ + (-(β / 2) * (S ρ / N) ^ 2 +
        Real.log (2 * Real.cosh (β * (S ρ / N + h')))) := by
      simp only [hT]
      rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _)
        (mul_pos two_pos (Real.cosh_pos _))).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos _).ne' (mul_pos two_pos (Real.cosh_pos _)).ne', Real.log_exp]
    have hsq : (S ρ / N) ^ 2 ≤ 1 := by
      have := abs_le.1 (habs ρ)
      nlinarith
    have hsq0 : 0 ≤ (S ρ / N) ^ 2 := sq_nonneg _
    have d1 : β / (2 * ((N : ℝ) + 1)) * S ρ ^ 2 + β / (2 * ((N : ℝ) + 1)) -
        (β / (2 * N) * S ρ ^ 2 - β / 2 * (S ρ / N) ^ 2) =
        β / (2 * ((N : ℝ) + 1)) * ((S ρ / N) ^ 2 + 1) := by
      field_simp
      ring
    have d1' : β / (2 * ((N : ℝ) + 1)) * ((S ρ / N) ^ 2 + 1) ≤ c := by
      rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hN1]
      nlinarith [mul_nonneg (mul_nonneg hβ hN1.le) (sub_nonneg.2 hsq)]
    have d1'' : 0 ≤ β / (2 * ((N : ℝ) + 1)) * ((S ρ / N) ^ 2 + 1) :=
      mul_nonneg (div_nonneg hβ (by positivity)) (by positivity)
    have d2 : |Real.log (2 * Real.cosh (β * (h' + S ρ / ((N : ℝ) + 1)))) -
        Real.log (2 * Real.cosh (β * (S ρ / N + h')))| ≤ c := by
      rw [hcosh, hcosh, add_sub_add_left_eq_sub]
      refine (Real.abs_log_cosh_sub_log_cosh_le _ _).trans ?_
      have : β * (h' + S ρ / ((N : ℝ) + 1)) - β * (S ρ / N + h') =
          -(β * (S ρ / N) / ((N : ℝ) + 1)) := by
        field_simp
        ring
      rw [this, abs_neg, abs_div, abs_of_pos hN1, abs_mul, abs_of_nonneg hβ, hc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hβ (habs ρ)) hN1.le
    have hdA : A ρ = β / (2 * N) * S ρ ^ 2 + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i := rfl
    rw [eU, eT]
    have hd2 := abs_le.1 d2
    constructor <;> nlinarith [hd2.1, hd2.2, d1, d1', d1'']
  have hsumT : 0 < ∑ ρ, T ρ := Finset.sum_pos (fun ρ _ => hTpos ρ) Finset.univ_nonempty
  have hsumU : 0 < ∑ ρ, U ρ := Finset.sum_pos (fun ρ _ => hUpos ρ) Finset.univ_nonempty
  have hlo : Real.exp (-c) * ∑ ρ, T ρ ≤ ∑ ρ, U ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (hTpos ρ)) (hUpos ρ),
      Real.log_mul (Real.exp_pos _).ne' (hTpos ρ).ne', Real.log_exp]
    linarith [(hlog ρ).1]
  have hhi : ∑ ρ, U ρ ≤ Real.exp (2 * c) * ∑ ρ, T ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [← Real.log_le_log_iff (hUpos ρ) (mul_pos (Real.exp_pos _) (hTpos ρ)),
      Real.log_mul (Real.exp_pos _).ne' (hTpos ρ).ne', Real.log_exp]
    linarith [(hlog ρ).2]
  have hlo' : -c ≤ Real.log (∑ ρ, U ρ) - Real.log (∑ ρ, T ρ) := by
    have := Real.log_le_log (mul_pos (Real.exp_pos _) hsumT) hlo
    rw [Real.log_mul (Real.exp_pos _).ne' hsumT.ne', Real.log_exp] at this
    linarith
  have hhi' : Real.log (∑ ρ, U ρ) - Real.log (∑ ρ, T ρ) ≤ 2 * c := by
    have := Real.log_le_log hsumU hhi
    rw [Real.log_mul (Real.exp_pos _).ne' hsumT.ne', Real.log_exp] at this
    linarith
  have hZ : 0 < rfimPartition β h :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ1 : rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h') = ∑ ρ, U ρ :=
    rfimPartition_snoc_eq β h h'
  change |Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) h h')) -
    Real.log (rfimPartition β h) - Real.log ((∑ ρ, T ρ) / rfimPartition β h)| ≤ 2 * c
  rw [hZ1, Real.log_div hsumT.ne' hZ.ne', abs_le]
  constructor <;> linarith

section Expectation

open MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem measurable_rfimCavityAverage (β : ℝ) :
    Measurable fun p : (Fin N → ℝ) × ℝ => rfimCavityAverage β p.1 p.2 := by
  unfold rfimCavityAverage rfimPartition
  fun_prop

/-- The logarithm of the cavity average is integrable for i.i.d. fields with a finite first
moment. -/
theorem integrable_log_rfimCavityAverage (hμ : Integrable id μ) {β : ℝ} (hβ : 0 ≤ β)
    (hN : N ≠ 0) :
    Integrable (fun p : (Fin N → ℝ) × ℝ => Real.log (rfimCavityAverage β p.1 p.2))
      ((Measure.pi fun _ : Fin N => μ).prod μ) := by
  set P : Measure ((Fin N → ℝ) × ℝ) := (Measure.pi fun _ : Fin N => μ).prod μ with hP
  have hmp := (measurePreserving_finSuccProd μ N).symm
  set a : (Fin N → ℝ) × ℝ → ℝ := fun p =>
    Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) with ha
  set b : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (rfimPartition β p.1) with hb
  set c : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (rfimCavityAverage β p.1 p.2) with hc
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
    (measurable_rfimCavityAverage β).log.aestronglyMeasurable (ae_of_all _ fun p => ?_)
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
        ∫ p, Real.log (rfimCavityAverage β p.1 p.2)
          ∂((Measure.pi fun _ : Fin N => μ).prod μ)| ≤ 2 * (β / ((N : ℝ) + 1)) := by
  set P : Measure ((Fin N → ℝ) × ℝ) := (Measure.pi fun _ : Fin N => μ).prod μ with hP
  have hmp := (measurePreserving_finSuccProd μ N).symm
  set a : (Fin N → ℝ) × ℝ → ℝ := fun p =>
    Real.log (rfimPartition β (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) with ha
  set b : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (rfimPartition β p.1) with hb
  set c : (Fin N → ℝ) × ℝ → ℝ := fun p => Real.log (rfimCavityAverage β p.1 p.2) with hc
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
  have hc_int : Integrable c P := integrable_log_rfimCavityAverage hμ hβ hN
  have hab : Integrable (fun p => a p - b p) P := ha_int.sub hb_int
  rw [hA, hB, ← integral_sub ha_int hb_int, ← integral_sub hab hc_int]
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun p => a p - b p - c p)
    (C := 2 * (β / ((N : ℝ) + 1))) (ae_of_all _ fun p => by simpa using hbound p)
  simpa using this

end Expectation

end SpinGlasses
