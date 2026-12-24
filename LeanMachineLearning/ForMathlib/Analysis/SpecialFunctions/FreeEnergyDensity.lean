/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted

/-!
# Free energy, energy and entropy densities

Krzakala--Zdeborová, Appendix 1.A, (1.25)--(1.28). For a measure `μ` on the state space (the
counting measure for a finite spin system), an energy `H` and a size `n`, put
`Z(β) = ∫ exp (-β H) dμ`, so that `log Z(β) = cgf H μ (-β)`, `f(β) = -log Z(β) / (β n)` (the
free energy density, (1.26)) and `e(β) = ⟨H⟩_β / n` (the mean energy density), where `⟨·⟩_β` is
the mean under the Gibbs measure `μ.tilted (-β H)`.
Then `e = ∂_β (β f)`, and with `s(β) = β² f'(β)` (the entropy density, (1.27)) one has
`f = e - s / β` (1.28). The entropy density is the Gibbs entropy per site:
`s = (log Z + β ⟨H⟩) / n`.

The general statements assume only that `-β` is in the interior of `integrableExpSet H μ`. The
finite-state forms, with `Z(β) = ∑ₓ exp (-β H x)`, are their counting-measure cases.

* `hasDerivAt_neg_cgf_neg_div`, `hasDerivAt_neg_cgf_neg_div_mul`,
  `sq_mul_deriv_neg_cgf_neg_div_mul`: (1.27) and (1.28) for any measure.
* `hasDerivAt_free_energy_density`: `f' = (e - f) / β`, the differential form of (1.28).
* `free_energy_density_eq_energy_sub_entropy_div`: (1.28).
* `hasDerivAt_neg_log_partition_div`: (1.27), `e = ∂_β (β f)`.

The size `n` is any real number; no hypothesis `n ≠ 0` is needed (for `n = 0` all three
densities vanish in Lean).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace FreeEnergyDensity

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → ℝ} {β : ℝ}

/-- **(1.27) for any measure:** the mean energy density is `e = ∂_β (β f)`, where
`β f = -cgf H μ (-β) / n`. -/
theorem hasDerivAt_neg_cgf_neg_div (hβ : -β ∈ interior (integrableExpSet H μ)) (n : ℝ) :
    HasDerivAt (fun b : ℝ => -cgf H μ (-b) / n)
      ((∫ x, H x ∂μ.tilted fun x => -β * H x) / n) β := by
  have h : HasDerivAt (cgf H μ) (∫ x, H x ∂μ.tilted fun x => -β * H x) (-β) := by
    rw [integral_tilted_mul_self hβ]
    exact (analyticAt_cgf hβ).differentiableAt.hasDerivAt
  have h' := ((h.comp β (hasDerivAt_neg β)).neg).div_const n
  rw [mul_neg_one, neg_neg] at h'
  exact h'

/-- **Differential form of (1.28) for any measure:** `f' = (e - f) / β`. -/
theorem hasDerivAt_neg_cgf_neg_div_mul (hβ : -β ∈ interior (integrableExpSet H μ)) (n : ℝ)
    (hβ0 : β ≠ 0) :
    HasDerivAt (fun b : ℝ => -cgf H μ (-b) / (b * n))
      (((∫ x, H x ∂μ.tilted fun x => -β * H x) / n - -cgf H μ (-β) / (β * n)) / β) β := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hasDerivAt_const β (0 : ℝ)
  have hL := (hasDerivAt_neg_cgf_neg_div hβ 1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b => (div_one (-cgf H μ (-b))).symm)
  rw [div_one] at hL
  have hd : HasDerivAt (fun b : ℝ => b * n) n β := by simpa using (hasDerivAt_id β).mul_const n
  convert hL.div hd (mul_ne_zero hβ0 hn) using 1
  field_simp

/-- **The entropy density is the Gibbs entropy per site** ((1.27), any measure):
`s = β² f' = (log Z + β ⟨H⟩) / n`. -/
theorem sq_mul_deriv_neg_cgf_neg_div_mul (hβ : -β ∈ interior (integrableExpSet H μ)) (n : ℝ)
    (hβ0 : β ≠ 0) :
    β ^ 2 * deriv (fun b : ℝ => -cgf H μ (-b) / (b * n)) β =
      (cgf H μ (-β) + β * ∫ x, H x ∂μ.tilted fun x => -β * H x) / n := by
  rw [(hasDerivAt_neg_cgf_neg_div_mul hβ n hβ0).deriv]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp
    ring

end Measure

section Finite

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- For a finite state space the free energy is defined at every temperature. -/
private lemma mem_interior_integrableExpSet_count [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (H : α → ℝ) (t : ℝ) :
    t ∈ interior (integrableExpSet H Measure.count) := by
  have h : integrableExpSet H Measure.count = Set.univ :=
    Set.eq_univ_of_forall fun _ => Integrable.of_finite
  simp [h]

/-- The counting-measure forms of `log Z` and of the mean energy. -/
private lemma cgf_count_neg_and_integral [MeasurableSpace α] [MeasurableSingletonClass α]
    (H : α → ℝ) (β : ℝ) :
    cgf H Measure.count (-β) = Real.log (∑ x, Real.exp (-(β * H x))) ∧
      ∫ x, H x ∂(Measure.count.tilted fun x => -β * H x) =
        (∑ x, Real.exp (-(β * H x)) * H x) / ∑ x, Real.exp (-(β * H x)) := by
  refine ⟨by rw [cgf, mgf_count]; simp only [neg_mul], ?_⟩
  simp only [integral_count_tilted_smul, smul_eq_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by simp only [neg_mul]; rw [div_mul_eq_mul_div]

/-- **Differential form of (1.28)** (Krzakala--Zdeborová, Appendix 1.A): the free energy density
`f(b) = -log Z(b) / (b n)` has derivative `(e - f) / β` at `β ≠ 0`, where `e` is the mean energy
density. -/
theorem hasDerivAt_free_energy_density (H : α → ℝ) (n : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / (b * n))
      (((∑ x, Real.exp (-(β * H x)) * H x) / (∑ x, Real.exp (-(β * H x))) / n -
          -Real.log (∑ x, Real.exp (-(β * H x))) / (β * n)) / β) β := by
  let _ : MeasurableSpace α := ⊤
  have h := hasDerivAt_neg_cgf_neg_div_mul
    (mem_interior_integrableExpSet_count H (-β)) n hβ
  rw [(cgf_count_neg_and_integral H β).2] at h
  simpa only [(cgf_count_neg_and_integral H _).1] using h

/-- **(1.28)** (Krzakala--Zdeborová, Appendix 1.A): `f = e - s / β` with the entropy density
`s = β² f'`. -/
theorem free_energy_density_eq_energy_sub_entropy_div (H : α → ℝ) (n : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    -Real.log (∑ x, Real.exp (-(β * H x))) / (β * n) =
      (∑ x, Real.exp (-(β * H x)) * H x) / (∑ x, Real.exp (-(β * H x))) / n -
        β ^ 2 * deriv (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / (b * n)) β / β := by
  rw [(hasDerivAt_free_energy_density H n hβ).deriv]
  field_simp
  ring

/-- **The entropy density is the Gibbs entropy per site** (Krzakala--Zdeborová, Appendix 1.A,
(1.27)): `s = β² f' = (log Z + β ⟨H⟩) / n`. -/
theorem sq_mul_deriv_free_energy_density (H : α → ℝ) (n : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    β ^ 2 * deriv (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / (b * n)) β =
      (Real.log (∑ x, Real.exp (-(β * H x))) +
          β * ((∑ x, Real.exp (-(β * H x)) * H x) / ∑ x, Real.exp (-(β * H x)))) / n := by
  rw [(hasDerivAt_free_energy_density H n hβ).deriv]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp
    ring

/-- **(1.27)**: the mean energy density is `e = ∂_β (β f)`, where `β f = -log Z / n`. -/
theorem hasDerivAt_neg_log_partition_div (H : α → ℝ) (n : ℝ) (β : ℝ) :
    HasDerivAt (fun b : ℝ => -Real.log (∑ x, Real.exp (-(b * H x))) / n)
      ((∑ x, Real.exp (-(β * H x)) * H x) / (∑ x, Real.exp (-(β * H x))) / n) β := by
  let _ : MeasurableSpace α := ⊤
  have h := hasDerivAt_neg_cgf_neg_div (mem_interior_integrableExpSet_count H (-β)) n
  rw [(cgf_count_neg_and_integral H β).2] at h
  simpa only [(cgf_count_neg_and_integral H _).1] using h

end Finite

end FreeEnergyDensity
